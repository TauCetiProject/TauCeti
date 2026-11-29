/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Common inverse charts at a flat seam

A family of maps preserving a flat seam and converging in `Cⁿ` has a common inverse
neighbourhood on the closed side of the seam, provided the limit derivative is invertible
and its transverse component is positive. The ambient inverse jets converge on one common
target across the seam. Restriction gives homeomorphisms onto the exact common half-target.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem flatSeam_preserved_on_convex
    {ρ : E →L[ℝ] ℝ} {σ : F →L[ℝ] ℝ} {v x : E} (hv : ρ v = 1)
    {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s)
    {f : E → F} (hf : DifferentiableOn ℝ f s)
    (hseam : ∀ z ∈ s, ρ z = 0 → σ (f z) = 0)
    (hpos : ∀ z ∈ s, 0 < σ (fderiv ℝ f z v))
    (hx : x ∈ s) (hp : x - ρ x • v ∈ s) :
    (0 ≤ σ (f x) ↔ 0 ≤ ρ x) ∧ (σ (f x) = 0 ↔ ρ x = 0) := by
  by_cases h0 : ρ x = 0
  · simp [h0, hseam x hx h0]
  let p := x - ρ x • v
  have hp₀ : ρ p = 0 := by simp [p, map_sub, map_smul, hv]
  let path (t : ℝ) := p + t • (ρ x • v)
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ s := by
    intro t ht
    have heq : path t = AffineMap.lineMap p x t := by
      rw [AffineMap.lineMap_apply_module', show x - p = ρ x • v by dsimp [p]; abel]
      exact add_comm _ _
    exact heq ▸ hconv.segment_subset hp hx (lineMap_mem_segment ℝ p x ht)
  let g (t : ℝ) := ρ x * σ (f (path t))
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((ρ x) ^ 2 * σ (fderiv ℝ f (path t) v)) t := by
    have hdpath : HasDerivAt path (ρ x • v) t := by
      simpa only [path, id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const (ρ x • v)).const_add p
    have hdf : HasDerivAt (f ∘ path) (fderiv ℝ f (path t) (ρ x • v)) t :=
      ((hf (path t) (hpath t ht)).differentiableAt
      (hs.mem_nhds (hpath t ht))).hasFDerivAt.comp_hasDerivAt t hdpath
    have hdσ := (σ.hasFDerivAt.comp_hasDerivAt t hdf).const_mul (ρ x)
    simpa only [g, Function.comp_apply, map_smul, smul_eq_mul, pow_two, mul_assoc] using hdσ
  have hg : StrictMonoOn g (Icc (0 : ℝ) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hder t (interior_subset ht)).deriv]
      exact mul_pos (sq_pos_of_ne_zero h0) (hpos (path t) (hpath t (interior_subset ht)))
  have hg₀ : g 0 = 0 := by simp [g, path, hseam p hp hp₀]
  have hg₁ : g 1 = ρ x * σ (f x) := by simp [g, path, p]
  have hmul := hg (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one
  rw [hg₀, hg₁] at hmul
  rcases mul_pos_iff.mp hmul with ⟨hρ, hσ⟩ | ⟨hρ, hσ⟩
  · exact ⟨iff_of_true hσ.le hρ.le, iff_of_false hσ.ne' hρ.ne'⟩
  · exact ⟨iff_of_false hσ.not_ge hρ.not_ge, iff_of_false hσ.ne hρ.ne⟩

private theorem exists_common_open_flatSeam_preserved {ι : Type*} {l : Filter ι} {n : ℕ∞}
    {ρ : E →L[ℝ] ℝ} {σ : F →L[ℝ] ℝ} {v x₀ : E} (hv : ρ v = 1)
    {s : Set E} (hs : IsOpen s) (hx₀ : x₀ ∈ s) (hρ₀ : ρ x₀ = 0) (hn : 1 ≤ n)
    {Φ : ι → E → F} {Φ₀ : E → F}
    (hΦ : ∀ᶠ i in l, ContDiffOn ℝ n (Φ i) s) (hΦ₀ : ContDiffOn ℝ n Φ₀ s)
    (hseam : ∀ᶠ i in l, ∀ x ∈ s, ρ x = 0 → σ (Φ i x) = 0)
    (hseam₀ : ∀ x ∈ s, ρ x = 0 → σ (Φ₀ x) = 0)
    (hconv : TendstoContDiffAt ℝ n Φ Φ₀ l x₀)
    (hpos₀ : 0 < σ (fderiv ℝ Φ₀ x₀ v)) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ s ∧
      (∀ x ∈ U, (0 ≤ σ (Φ₀ x) ↔ 0 ≤ ρ x) ∧ (σ (Φ₀ x) = 0 ↔ ρ x = 0)) ∧
      ∀ᶠ i in l, ∀ x ∈ U, (0 ≤ σ (Φ i x) ↔ 0 ≤ ρ x) ∧ (σ (Φ i x) = 0 ↔ ρ x = 0) := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hEval : Continuous (fun A : E →L[ℝ] F => σ (A v)) :=
    σ.continuous.comp (ContinuousLinearMap.apply ℝ F v).continuous
  have hePos : ∀ᶠ p in l ×ˢ 𝓝 x₀, 0 < σ (fderiv ℝ (Φ p.1) p.2 v) :=
    (hEval.continuousAt.tendsto.comp (hconv.tendsto_fderiv hn)).eventually
      (isOpen_Ioi.mem_nhds hpos₀)
  have hePos₀ : ∀ᶠ x in 𝓝 x₀, 0 < σ (fderiv ℝ Φ₀ x v) :=
    (hEval.continuousAt.tendsto.comp
      ((hΦ₀.contDiffAt (hs.mem_nhds hx₀)).continuousAt_fderiv hn').tendsto).eventually
      (isOpen_Ioi.mem_nhds hpos₀)
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.mp hePos
  obtain ⟨r, hr, hrB⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hpb.and hePos₀).and (hs.mem_nhds hx₀))
  let p : E → E := fun x => x - ρ x • v
  let U := ball x₀ r ∩ p ⁻¹' ball x₀ r
  have hp : Continuous p := continuous_id.sub (ρ.continuous.smul continuous_const)
  have hOpen : IsOpen U := isOpen_ball.inter (isOpen_ball.preimage hp)
  have hxU : x₀ ∈ U := by simp [U, p, hρ₀, hr]
  have hBs : ball x₀ r ⊆ s := fun x hx => (hrB x hx).2
  have hUs : U ⊆ s := inter_subset_left.trans hBs
  have hxsign (f : E → F) (hd : ContDiffOn ℝ n f s)
      (hse : ∀ x ∈ s, ρ x = 0 → σ (f x) = 0)
      (hz : ∀ x ∈ ball x₀ r, 0 < σ (fderiv ℝ f x v)) :
      ∀ x ∈ U, (0 ≤ σ (f x) ↔ 0 ≤ ρ x) ∧ (σ (f x) = 0 ↔ ρ x = 0) :=
    fun x hx => flatSeam_preserved_on_convex hv isOpen_ball (convex_ball x₀ r)
      ((hd.mono hBs).differentiableOn hn') (fun z hz => hse z (hBs hz)) hz hx.1 hx.2
  refine ⟨U, hOpen, hxU, hUs, hxsign Φ₀ hΦ₀ hseam₀ (fun x hx => (hrB x hx).1.2), ?_⟩
  filter_upwards [hpa, hΦ, hseam] with i hi hc hse
  exact hxsign (Φ i) hc hse fun x hx => hpab hi (hrB x hx).1.1

/-- The inverse function theorem on the closed side of a flat seam. A common ambient source
preserves both the seam and the closed side, and one open target around the limit image admits
all eventual inverses. On the common target the inverse jets converge through order `n`, and
each inverse preserves both the seam and the closed side there. -/
theorem exists_openPartialHomeomorph_tendstoContDiffAt_symm_of_flatSeam [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {n : ℕ∞}
    {ρ : E →L[ℝ] ℝ} {σ : F →L[ℝ] ℝ} {v x₀ : E} (hv : ρ v = 1)
    {s : Set E} (hs : IsOpen s) (hx₀ : x₀ ∈ s) (hρ₀ : ρ x₀ = 0) (hn : 1 ≤ n)
    {Φ : ι → E → F} {Φ₀ : E → F}
    (hΦ : ∀ᶠ i in l, ContDiffOn ℝ n (Φ i) s) (hΦ₀ : ContDiffOn ℝ n Φ₀ s)
    (hseam : ∀ᶠ i in l, ∀ x ∈ s, ρ x = 0 → σ (Φ i x) = 0)
    (hseam₀ : ∀ x ∈ s, ρ x = 0 → σ (Φ₀ x) = 0)
    (hconv : ∀ x ∈ s, TendstoContDiffAt ℝ n Φ Φ₀ l x)
    (hinv : (fderiv ℝ Φ₀ x₀).IsInvertible)
    (hpos₀ : 0 < σ (fderiv ℝ Φ₀ x₀ v)) :
    ∃ (e₀ : OpenPartialHomeomorph E F) (e : ι → OpenPartialHomeomorph E F) (T : Set F),
      IsOpen T ∧ Φ₀ x₀ ∈ T ∧ σ (Φ₀ x₀) = 0 ∧ ⇑e₀ = Φ₀ ∧ x₀ ∈ e₀.source ∧ e₀.source ⊆ s ∧
      T ⊆ e₀.target ∧ ContDiffOn ℝ n e₀.symm e₀.target ∧
      (∀ x ∈ e₀.source, (0 ≤ σ (e₀ x) ↔ 0 ≤ ρ x) ∧ (σ (e₀ x) = 0 ↔ ρ x = 0)) ∧
      (∀ y ∈ T, (0 ≤ ρ (e₀.symm y) ↔ 0 ≤ σ y) ∧ (ρ (e₀.symm y) = 0 ↔ σ y = 0)) ∧
      (∀ᶠ i in l, ⇑(e i) = Φ i ∧ (e i).source = e₀.source ∧ T ⊆ (e i).target ∧
        Φ i x₀ ∈ T ∧ ContDiffOn ℝ n (e i).symm (e i).target ∧
        (∀ x ∈ (e i).source, (0 ≤ σ (e i x) ↔ 0 ≤ ρ x) ∧ (σ (e i x) = 0 ↔ ρ x = 0)) ∧
        ∀ y ∈ T, (0 ≤ ρ ((e i).symm y) ↔ 0 ≤ σ y) ∧ (ρ ((e i).symm y) = 0 ↔ σ y = 0)) ∧
      ∀ y ∈ T, TendstoContDiffAt ℝ n (fun i => ⇑(e i).symm) e₀.symm l y := by
  obtain ⟨U, hU, hxU, hUs, hs₀, hsF⟩ :=
    exists_common_open_flatSeam_preserved hv hs hx₀ hρ₀ hn hΦ hΦ₀ hseam hseam₀
      (hconv x₀ hx₀) hpos₀
  obtain ⟨e₀, e, T, hT, hy₀, he₀, hxE, hEU, hT₀, hc₀, hE, hInv⟩ :=
    exists_openPartialHomeomorph_tendstoContDiffAt_symm hU hxU hn
      (hΦ.mono fun _ hi => hi.mono hUs) (hΦ₀.mono hUs) (fun x hx => hconv x (hUs hx)) hinv
  have hback (q : OpenPartialHomeomorph E F) (hTq : T ⊆ q.target)
      (hq : ∀ x ∈ q.source, (0 ≤ σ (q x) ↔ 0 ≤ ρ x) ∧ (σ (q x) = 0 ↔ ρ x = 0)) :
      ∀ y ∈ T, (0 ≤ ρ (q.symm y) ↔ 0 ≤ σ y) ∧ (ρ (q.symm y) = 0 ↔ σ y = 0) := by
    intro y hy
    have hh := hq (q.symm y) (q.map_target (hTq hy))
    rw [q.right_inv (hTq hy)] at hh
    exact ⟨hh.1.symm, hh.2.symm⟩
  have hf₀ : ∀ x ∈ e₀.source, (0 ≤ σ (e₀ x) ↔ 0 ≤ ρ x) ∧ (σ (e₀ x) = 0 ↔ ρ x = 0) :=
    fun x hx => by rw [show e₀ x = Φ₀ x from congrFun he₀ x]; exact hs₀ x (hEU hx)
  refine ⟨e₀, e, T, hT, hy₀, hseam₀ x₀ hx₀ hρ₀, he₀, hxE, hEU.trans hUs, hT₀,
    hc₀, hf₀, hback e₀ hT₀ hf₀, ?_, hInv⟩
  have hcentres : ∀ᶠ i in l, Φ i x₀ ∈ T :=
    ((hconv x₀ hx₀).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)).eventually
      (hT.mem_nhds hy₀)
  filter_upwards [hE, hsF, hcentres] with i ⟨hei, his, hiT, hic⟩ hi hi₀
  have hfi : ∀ x ∈ (e i).source,
      (0 ≤ σ (e i x) ↔ 0 ≤ ρ x) ∧ (σ (e i x) = 0 ↔ ρ x = 0) :=
    fun x hx => by rw [show e i x = Φ i x from congrFun hei x]; exact hi x (hEU (his ▸ hx))
  exact ⟨hei, his, hiT, hi₀, hic, hfi, hback (e i) hiT hfi⟩

end TauCeti

namespace OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restrict an open partial homeomorphism preserving a closed half-space to the inverse
image of the closed side of a prescribed target. If that target is open, both subtypes
are relatively open in their respective closed half-spaces. -/
def closedHalfSpaceHomeomorph (e : OpenPartialHomeomorph E F)
    (ρ : E →L[ℝ] ℝ) (σ : F →L[ℝ] ℝ) {T : Set F} (hT : T ⊆ e.target)
    (hSide : ∀ x ∈ e.source, 0 ≤ σ (e x) ↔ 0 ≤ ρ x) :
    {x : E // x ∈ e.source ∧ e x ∈ T ∧ 0 ≤ ρ x} ≃ₜ {y : F // y ∈ T ∧ 0 ≤ σ y} where
  toFun x := ⟨e x, x.property.2.1, (hSide x x.property.1).2 x.property.2.2⟩
  invFun y := by
    have hy := hT y.property.1
    refine ⟨e.symm y, e.map_target hy, ?_⟩
    exact ⟨by rw [e.right_inv hy]; exact y.property.1,
      (hSide _ (e.map_target hy)).1 (by rw [e.right_inv hy]; exact y.property.2)⟩
  left_inv x := Subtype.ext (e.left_inv x.property.1)
  right_inv y := Subtype.ext (e.right_inv (hT y.property.1))
  continuous_toFun := by
    have hd : ContinuousOn e {x | x ∈ e.source ∧ e x ∈ T ∧ 0 ≤ ρ x} :=
      e.continuousOn.mono fun _ hx => hx.1
    exact hd.domRestrict.subtype_mk _
  continuous_invFun := by
    have hd : ContinuousOn e.symm {y | y ∈ T ∧ 0 ≤ σ y} :=
      e.symm.continuousOn.mono fun _ hy => hT hy.1
    exact hd.domRestrict.subtype_mk _

omit [NormedSpace ℝ F] in
/-- The source of the closed-side restriction is relatively open in the closed half-space
when the prescribed ambient target is open. -/
theorem isOpen_closedHalfSpace_preimage (e : OpenPartialHomeomorph E F)
    (ρ : E →L[ℝ] ℝ) {T : Set F} (hT : IsOpen T) :
    IsOpen ((Subtype.val : {x : E // 0 ≤ ρ x} → E) ⁻¹' (e.source ∩ e ⁻¹' T)) :=
  (e.isOpen_inter_preimage hT).preimage continuous_subtypeVal

end OpenPartialHomeomorph
