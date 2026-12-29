/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.Incidence.Open
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.LocalSlice
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.Analysis.Calculus.Sard.Approximation
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Transversality of immersions of finite regularity by a small diffeomorphism

Let `a : A → V` and `b : B → V` be `C^n` maps into a finite-dimensional real vector space, with
`1 ≤ n < ∞`, which are immersions where they meet over compact sets `K ⊆ A` and `L ⊆ B`. Then
`a` can be made transverse to `b` over `K × L` by composing it with a `C^n` diffeomorphism of `V`
which is `C^n`-close to the identity and equal to it outside a small neighbourhood of the
intersection (`TauCeti.exists_diffeomorph_range_fderiv_comp_sup_range_fderiv_eq_top`). The same
holds for all `C^n` maps in a `C¹`-neighbourhood of `a` which does not depend on the size of the
diffeomorphism
(`TauCeti.exists_pos_forall_exists_diffeomorph_range_fderiv_sup_range_fderiv_eq_top`).

The regularity `n` is not related to the dimensions. Moving `a` by a generic translation, or by a
generic member of a finite-dimensional family, needs Sard's theorem for a map which is only `C^n`,
and this is false when `n` is small. Here instead `b` is made linear by the chart
`(ξ, s) ↦ b (y₀ + ξ) + s`, with `s` in a complement `S` of the range of `Db(y₀)`. Only the component
of `a` along `S` matters for transversality to `b`. This component is a `C^n` map from `A` to `S`,
and it is replaced by a smooth map with regular value `0` which is `C^n`-close to it
(`ContDiffOn.exists_contDiff_norm_iteratedFDeriv_sub_le_and_surjective_fderiv`), so that Sard's
theorem is only applied to a smooth map. The difference `w : A → S` of the two is carried to
the target by a `C^n` left inverse `r` of `a`: the displacement is `χ • w ∘ r` for a cutoff `χ`.
Such a left inverse exists locally because `a` is an immersion; without this assumption `a + w`
need not be of the form `h ∘ a`.

This is a local construction near a pair of points. The product `K × L` is covered by finitely many
such pieces, which are treated one after the other. As transversality on a compact set is
`C¹`-open (`IsCompact.exists_pos_forall_range_fderiv_sup_range_fderiv_eq_top`), a small enough
displacement does not destroy what the previous ones have achieved.

For the graph of a map and a linear subspace, with `C¹`-small displacements realized by graph
cutoffs, see `TauCeti.Geometry.Manifold.Diffeomorph.GraphCutoff.Transverse`.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, §2.
* H. Whitney, *A function not constant on a connected set of critical points*, Duke Math. J. 1
  (1935), 514–517.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {A B V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {a : A → V} {b : B → V} {U N : Set A} {W : Set V}

/-- `C^n`-small displacements make every map which is `C¹`-close to `a` on `N` transverse to `b` at
the points of `Q`. -/
private def HasSmallTransverseDisplacement (n : ℕ) (a : A → V) (b : B → V) (U N : Set A)
    (W : Set V) (Q : Set (A × B)) : Prop :=
  ∃ η > 0, ∀ a' : A → V, ContDiffOn ℝ n a' U →
    (∀ x ∈ N, ‖a' x - a x‖ ≤ η ∧ ‖fderiv ℝ a' x - fderiv ℝ a x‖ ≤ η) → ∀ ε > 0,
    ∃ u : V → V, ContDiff ℝ n u ∧ HasCompactSupport u ∧ tsupport u ⊆ W ∧
      (∀ k ≤ n, ∀ v, ‖iteratedFDeriv ℝ k u v‖ ≤ ε) ∧
      ∀ p ∈ Q, a' p.1 + u (a' p.1) = b p.2 →
        (fderiv ℝ (fun x ↦ a' x + u (a' x)) p.1).range ⊔ (fderiv ℝ b p.2).range = ⊤

/-- The bound on the derivatives of a displacement `χ • w ∘ r` by those of `w`. -/
private theorem exists_norm_iteratedFDeriv_smul_comp_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {χ : V → ℝ} {r : V → A} {R : Set V} {D : Set A}
    (hχ : ContDiff ℝ n χ) (hc : HasCompactSupport χ) (hR : IsOpen R) (hr : ContDiffOn ℝ n r R)
    (hD : IsOpen D) (hrD : MapsTo r R D) (hχR : tsupport χ ⊆ R) :
    ∃ C, 0 ≤ C ∧ ∀ w : A → F, ContDiffOn ℝ n w D → ∀ ε : ℝ,
      (∀ k ≤ n, ∀ x ∈ r '' tsupport χ, ‖iteratedFDeriv ℝ k w x‖ ≤ ε) →
      ∀ k ≤ n, ∀ v, ‖iteratedFDeriv ℝ k (fun v ↦ χ v • w (r v)) v‖ ≤ C * max ε 0 := by
  obtain ⟨M, -, hM⟩ := hr.exists_nonneg_bound_iteratedFDeriv_of_isOpen hR hc hχR
  obtain ⟨L, hL0, hL⟩ := hχ.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    hc (subset_univ _)
  refine ⟨2 ^ n * L * (n.factorial * max 1 M ^ n), by positivity, fun w hw ε hwε k hk v ↦ ?_⟩
  by_cases hv : v ∈ tsupport χ
  · have hwr : ContDiffOn ℝ n (w ∘ r) R := hw.comp hr hrD
    refine (norm_iteratedFDeriv_smul_le_of_uniform_bounds hR (hχR hv) hχ.contDiffOn hwr
      (fun i hi ↦ hL i hi v hv) (B := n.factorial * max ε 0 * max 1 M ^ n) (fun i hi ↦ ?_) k
      hk).trans_eq (by ring)
    have hi' : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
    refine (norm_iteratedFDeriv_comp_le_of_contDiffAt (D := max 1 M)
      ((hw.contDiffAt (hD.mem_nhds (hrD (hχR hv)))).of_le hi')
      ((hr.contDiffAt (hR.mem_nhds (hχR hv))).of_le hi')
      (fun j hj ↦ (hwε j (hj.trans hi) _ (mem_image_of_mem r hv)).trans (le_max_left ε 0))
      fun j hj hji ↦ ((hM j (hji.trans hi) v hv).trans (le_max_right 1 M)).trans
        (le_self_pow₀ (le_max_left 1 M) (by omega))).trans ?_
    gcongr
    exact le_max_left 1 M
  · have h0 : v ∉ tsupport fun v ↦ χ v • w (r v) := fun h ↦ hv (tsupport_smul_subset_left χ _ h)
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ h0 (tsupport_iteratedFDeriv_subset k h), norm_zero]
    positivity

/-- The map `x ↦ b (y₀ + ξ x) + g x`, with `g` taking values in a complement `S` of the range of
`Db`, is transverse to `b` where `g` is a submersion onto `S`. -/
private theorem range_fderiv_add_sup_range_fderiv_eq_top {S : Submodule ℝ V} {ξ : A → B}
    {g : A → S} {x : A} {y₀ : B} (hξ : DifferentiableAt ℝ ξ x) (hg : DifferentiableAt ℝ g x)
    (hb : DifferentiableAt ℝ b (y₀ + ξ x)) (hs : Surjective (fderiv ℝ g x))
    (hS : Surjective ((fderiv ℝ b (y₀ + ξ x)).coprod S.subtypeL)) :
    (fderiv ℝ (fun x ↦ b (y₀ + ξ x) + (g x : V)) x).range ⊔ (fderiv ℝ b (y₀ + ξ x)).range = ⊤ := by
  have hd : HasFDerivAt (fun x ↦ b (y₀ + ξ x) + (g x : V))
      ((fderiv ℝ b (y₀ + ξ x)).comp (fderiv ℝ ξ x) + S.subtypeL.comp (fderiv ℝ g x)) x :=
    (hb.hasFDerivAt.comp x (hξ.hasFDerivAt.const_add y₀)).add
      (S.subtypeL.hasFDerivAt.comp x hg.hasFDerivAt)
  rw [hd.fderiv, ← ContinuousLinearMap.surjective_coprod_iff]
  intro v
  obtain ⟨⟨β, σ⟩, rfl⟩ := hS v
  obtain ⟨t, rfl⟩ := hs σ
  exact ⟨(t, β - fderiv ℝ ξ x t), by simp; abel⟩

/-- Near a pair of points with different images nothing has to be moved. -/
private theorem exists_hasSmallTransverseDisplacement_of_ne {x₀ : A} {y₀ : B}
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b y₀) (hne : a x₀ ≠ b y₀) :
    ∃ P ∈ 𝓝 x₀, ∃ P' ∈ 𝓝 y₀, HasSmallTransverseDisplacement n a b U N W ((P ∩ N) ×ˢ P') := by
  have hd : 0 < ‖a x₀ - b y₀‖ / 4 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  refine ⟨_, ha.preimage_mem_nhds (ball_mem_nhds _ hd), _,
    hb.preimage_mem_nhds (ball_mem_nhds _ hd), _, hd, fun a' _ ha' ε hε ↦
    ⟨0, contDiff_const, .zero, by simp, fun k _ v ↦ by simpa using hε.le, ?_⟩⟩
  rintro ⟨x, y⟩ ⟨⟨hx, hxN⟩, hy⟩ hxy
  simp only [Pi.zero_apply, add_zero, mem_preimage, mem_ball, dist_eq_norm] at hx hy hxy
  have h1 := (ha' x hxN).1
  have h2 : a x₀ - b y₀ = (b y - b y₀) - (a x - a x₀) - (a' x - a x) := by rw [hxy]; abel
  have h3 := (norm_sub_le (b y - b y₀ - (a x - a x₀)) (a' x - a x)).trans
    (add_le_add_left (norm_sub_le (b y - b y₀) (a x - a x₀)) _)
  rw [← h2] at h3
  linarith

/-- A complement `S` of the range of `Db(y₀)` is transverse to the ranges of the derivatives of `b`
near `y₀`. -/
private theorem eventually_surjective_coprod_subtypeL [FiniteDimensional ℝ V] {U' : Set B} {y₀ : B}
    (hb : ContDiffOn ℝ n b U') (hU' : IsOpen U') (hy₀ : y₀ ∈ U') (hn : 1 ≤ n) {S : Submodule ℝ V}
    (hS : (fderiv ℝ b y₀).range ⊔ S = ⊤) :
    ∀ᶠ ξ in 𝓝 (0 : B), y₀ + ξ ∈ U' ∧
      Surjective ((fderiv ℝ b (y₀ + ξ)).coprod S.subtypeL) := by
  have hcont : ContinuousAt (fun ξ ↦ (fderiv ℝ b (y₀ + ξ)).coprod S.subtypeL) 0 := by
    have h1 : ContinuousAt (fun ξ : B ↦ fderiv ℝ b (y₀ + ξ)) 0 := by
      refine ContinuousAt.comp (g := fderiv ℝ b) ?_ (by fun_prop)
      rw [add_zero]
      exact (hb.continuousOn_fderiv_of_isOpen hU' (by exact_mod_cast hn)).continuousAt
        (hU'.mem_nhds hy₀)
    have h2 : (fun ξ ↦ (fderiv ℝ b (y₀ + ξ)).coprod S.subtypeL) = fun ξ ↦
        (fderiv ℝ b (y₀ + ξ)).comp (.fst ℝ B S) + S.subtypeL.comp (.snd ℝ B S) := by
      funext ξ; ext <;> simp
    rw [h2]
    exact (h1.clm_comp continuousAt_const).add continuousAt_const
  have hsurj : Surjective ((fderiv ℝ b (y₀ + 0)).coprod S.subtypeL) := by
    rw [ContinuousLinearMap.surjective_coprod_iff, add_zero]
    simpa using hS
  exact ((continuous_const_add y₀).continuousAt.eventually_mem
    (hU'.mem_nhds (by simpa using hy₀))).and
    (hcont.eventually (isOpen_setOf_surjective.mem_nhds hsurj))

/-- A `C^n` immersion `b` becomes linear in a `C^n` chart `e` of the form
`(ξ, s) ↦ b (y₀ + ξ) + s`, with `s` in a complement `S` of the range of `Db(y₀)`. -/
private theorem exists_openPartialHomeomorph_add [FiniteDimensional ℝ V] {U' : Set B} {y₀ : B}
    (hb : ContDiffOn ℝ n b U') (hU' : IsOpen U') (hy₀ : y₀ ∈ U') (hn : 1 ≤ n)
    (hinj : Injective (fderiv ℝ b y₀)) :
    ∃ (S : Submodule ℝ V) (e : OpenPartialHomeomorph (B × S) V), ∃ ρ > 0, ball 0 ρ ⊆ e.source ∧
      (∀ p, e p = b (y₀ + p.1) + p.2) ∧ ContDiffOn ℝ n e.symm e.target ∧
      ∀ ξ ∈ ball 0 ρ, DifferentiableAt ℝ b (y₀ + ξ) ∧
        Surjective ((fderiv ℝ b (y₀ + ξ)).coprod S.subtypeL) := by
  have : FiniteDimensional ℝ B := .of_injective (fderiv ℝ b y₀).toLinearMap hinj
  have := FiniteDimensional.completeSpace ℝ B
  have := FiniteDimensional.completeSpace ℝ V
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (fderiv ℝ b y₀).range
  have hO : IsOpen {p : B × V | y₀ + p.1 ∈ U'} := hU'.preimage (by fun_prop)
  have hF : ContDiffOn ℝ n (fun p : B × V ↦ b (y₀ + p.1) + p.2) {p | y₀ + p.1 ∈ U'} :=
    (hb.comp (contDiff_const.add contDiff_fst).contDiffOn fun _ h ↦ h).add contDiff_snd.contDiffOn
  have hd (y : B) (hy : y ∈ U') : DifferentiableAt ℝ b y :=
    (hb.contDiffAt (hU'.mem_nhds hy)).differentiableAt hn'
  have hF' : HasFDerivAt (fun p : B × V ↦ b (y₀ + p.1) + p.2)
      ((fderiv ℝ b y₀).coprod (.id ℝ V)) (0, 0) := by
    have h1 : HasFDerivAt b (fderiv ℝ b y₀) (y₀ + (0 : B × V).1) := by
      simpa using (hd y₀ hy₀).hasFDerivAt
    refine ((h1.comp (0 : B × V) (hasFDerivAt_fst.const_add y₀)).add
      hasFDerivAt_snd).congr_fderiv ?_
    ext <;> simp
  obtain ⟨e, h0, he, -, he'⟩ := hF.exists_openPartialHomeomorph_slice_of_injective (S := S) hO
    (by simpa using hy₀) hn' hF' hinj
    (Submodule.IsCompl.isTopCompl_of_isClosed hS (Submodule.isClosed_of_finiteDimensional _)
      (Submodule.isClosed_of_finiteDimensional _))
  obtain ⟨ρ₁, hρ₁, h₁⟩ := Metric.mem_nhds_iff.1
    (eventually_surjective_coprod_subtypeL hb hU' hy₀ hn hS.sup_eq_top)
  obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds h0)
  refine ⟨S, e, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, (ball_subset_ball (min_le_right _ _)).trans h₂,
    fun p ↦ by simp [he], he', fun ξ hξ ↦ ?_⟩
  have := h₁ (ball_subset_ball (min_le_left _ _) hξ)
  exact ⟨hd _ this.1, this.2⟩

omit [NormedSpace ℝ B] in
/-- Points which the chart of `exists_openPartialHomeomorph_add` sends into the image of `b` have
vanishing second coordinate. -/
private theorem eq_add_fst_and_eq_zero_of_apply_eq {S : Submodule ℝ V}
    {e : OpenPartialHomeomorph (B × S) V} {ρ : ℝ} {y₀ y : B} {p : B × S} {s : S} (hρ : 0 < ρ)
    (hρe : ball 0 ρ ⊆ e.source) (he : ∀ p, e p = b (y₀ + p.1) + p.2) (hp : ‖p‖ < ρ / 2)
    (hs : ‖s - p.2‖ ≤ ρ / 2) (hy : y ∈ ball y₀ ρ) (h : b (y₀ + p.1) + s = b y) :
    y = y₀ + p.1 ∧ s = 0 ∧ p.1 ∈ ball 0 ρ := by
  have h1 : ‖p.1‖ < ρ := by linarith [norm_fst_le p]
  have h2 : ‖s‖ < ρ := by linarith [norm_snd_le p, norm_le_norm_add_norm_sub' s p.2]
  have heq : (p.1, s) = (y - y₀, (0 : S)) := by
    refine e.injOn (hρe ?_) (hρe ?_) ?_
    · simpa [Prod.norm_def] using ⟨h1, h2⟩
    · simpa [Prod.norm_def, hρ, dist_eq_norm] using hy
    · simpa [he] using h
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 heq
  exact ⟨eq_add_of_sub_eq' h3.symm, h4, mem_ball_zero_iff.2 h1⟩

/-- A `C^n` map on a ball whose composition with a linear map `π` has derivative close to the
identity has a `C^n` left inverse on an open neighbourhood of its image. -/
private theorem exists_contDiffOn_leftInverse [CompleteSpace A] {x₀ : A} {δ : ℝ}
    (ha : ContDiffOn ℝ n a (ball x₀ δ)) (hn : 1 ≤ n) (π : V →L[ℝ] A)
    (hπ : ∀ x ∈ ball x₀ δ, ‖π.comp (fderiv ℝ a x) - .id ℝ A‖ ≤ 1 / 2) :
    ∃ (R : Set V) (r : V → A), IsOpen R ∧ ContDiffOn ℝ n r R ∧ MapsTo r R (ball x₀ δ) ∧
      ∀ x ∈ ball x₀ δ, a x ∈ R ∧ r (a x) = x := by
  have hd (x) (hx : x ∈ ball x₀ δ) : HasFDerivAt (π ∘ a) (π.comp (fderiv ℝ a x)) x :=
    π.hasFDerivAt.comp x ((ha.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
      (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn)).hasFDerivAt
  have happ : ApproximatesLinearOn (π ∘ a)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) (ball x₀ δ) (1 / 2 : ℝ≥0) :=
    (convex_ball x₀ δ).approximatesLinearOn_of_nnnorm_fderiv_sub_le
      (fun x hx ↦ (hd x hx).differentiableAt) fun x hx ↦ by
        rw [(hd x hx).fderiv, ← NNReal.coe_le_coe]
        simpa using hπ x hx
  have hc : Subsingleton A ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ A).symm : A →L[ℝ] A)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial A with h | h
    · exact .inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ A).symm : A →L[ℝ] A)‖₊ = 1 := by
        ext; simp
      rw [this, inv_one]
      exact NNReal.half_lt_self one_ne_zero
  let E := happ.toOpenPartialHomeomorph (π ∘ a) (ball x₀ δ) hc isOpen_ball
  have hE : ContDiffOn ℝ n E.symm E.target :=
    happ.contDiffOn_toOpenPartialHomeomorph_symm hc isOpen_ball (π.contDiff.comp_contDiffOn ha)
  exact ⟨π ⁻¹' E.target, E.symm ∘ π, E.open_target.preimage π.continuous,
    hE.comp π.contDiff.contDiffOn fun _ h ↦ h, fun v hv ↦ E.map_target hv,
    fun x hx ↦ ⟨E.map_source hx, E.left_inv hx⟩⟩

/-- The displacement: given a map `σ` into `S` along an embedded piece `a` of source, there is a
`C^n`-small displacement `u` of the target with `σ + u ∘ a` smooth near `P` and with regular
value `0`. -/
private theorem exists_displacement [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
    {D P : Set A} {R T : Set V} {r : V → A} {S : Submodule ℝ V} {σ : A → S}
    (ha : ContinuousOn a D) (hD : IsOpen D) (hR : IsOpen R) (hr : ContDiffOn ℝ n r R)
    (hrD : MapsTo r R D) (hra : ∀ x ∈ D, a x ∈ R ∧ r (a x) = x) (hT : IsOpen T)
    (haT : MapsTo a D T) (hσ : ContDiffOn ℝ n σ D) (hP : IsCompact P) (hPD : P ⊆ D) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (g : A → S) (u : V → V), ContDiff ℝ ∞ g ∧ (∀ x, g x = 0 → Surjective (fderiv ℝ g x)) ∧
      (∀ x ∈ P, ‖g x - σ x‖ ≤ ε) ∧ ContDiff ℝ n u ∧ HasCompactSupport u ∧ tsupport u ⊆ T ∧
      (∀ k ≤ n, ∀ v, ‖iteratedFDeriv ℝ k u v‖ ≤ ε) ∧
      ∀ x ∈ P, ∀ᶠ x' in 𝓝 x, u (a x') = g x' - σ x' := by
  obtain ⟨χ, hχ, -, hχ1, hχc, hχT⟩ := (hP.image_of_continuousOn
    (ha.mono hPD)).exists_contDiff_cutoff_eventuallyEq_one (hR.inter hT)
    (image_subset_iff.2 fun x hx ↦ ⟨(hra x (hPD hx)).1, haT (hPD hx)⟩)
  have hχR : tsupport χ ⊆ R := fun v hv ↦ (hχT hv).1
  have hχn : ContDiff ℝ n χ := hχ.of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_smul_comp_le (F := V) hχn hχc hR hr hD hrD hχR
  have hK : IsCompact (r '' tsupport χ ∪ P) :=
    (hχc.isCompact.image_of_continuousOn (hr.continuousOn.mono hχR)).union hP
  have hKD : r '' tsupport χ ∪ P ⊆ D :=
    union_subset (image_subset_iff.2 fun v hv ↦ hrD (hχR hv)) hPD
  have hε' : 0 < min (ε / (C + 1)) ε := by positivity
  obtain ⟨g, hg, hgσ, hg0⟩ :=
    hσ.exists_contDiff_norm_iteratedFDeriv_sub_le_and_surjective_fderiv hD hK hKD hε' 0
  have hgn : ContDiff ℝ n g := hg.of_le (by exact_mod_cast le_top)
  have hw : ContDiffOn ℝ n (fun x ↦ g x - σ x) D := hgn.contDiffOn.sub hσ
  have hwV : ContDiffOn ℝ n (fun x ↦ ((g x - σ x : S) : V)) D :=
    S.subtypeL.contDiff.comp_contDiffOn hw
  have hwε (k) (hk : k ≤ n) (x) (hx : x ∈ r '' tsupport χ) :
      ‖iteratedFDeriv ℝ k (fun x ↦ ((g x - σ x : S) : V)) x‖ ≤ min (ε / (C + 1)) ε := by
    have hxD := hD.mem_nhds (hKD (.inl hx))
    have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
    have h1 := S.subtypeₗᵢ.norm_iteratedFDeriv_comp_left (hw.contDiffAt hxD) hk'
    refine h1.trans_le ?_
    rw [fun_iteratedFDeriv_sub_apply (hgn.contDiffAt.of_le hk') ((hσ.contDiffAt hxD).of_le hk')]
    exact hgσ k hk x (.inl hx)
  refine ⟨g, fun v ↦ χ v • ((g (r v) - σ (r v) : S) : V), hg, hg0, fun x hx ↦ ?_, ?_,
    hχc.smul_right, (tsupport_smul_subset_left χ _).trans fun v hv ↦ (hχT hv).2,
    fun k hk v ↦ (hC _ hwV _ hwε k hk v).trans ?_, fun x hx ↦ ?_⟩
  · have := hgσ 0 (Nat.zero_le n) x (.inr hx)
    rw [← fun_iteratedFDeriv_sub_apply (hgn.contDiffAt.of_le (by simp))
      ((hσ.contDiffAt (hD.mem_nhds (hPD hx))).of_le (by simp)), norm_iteratedFDeriv_zero] at this
    exact this.trans (min_le_right _ _)
  · rw [← contDiffOn_univ]
    exact contDiffOn_smul_of_tsupport_subset hχn.contDiffOn
      ((hwV.comp hr hrD).mono inter_subset_right) hR hχR
  · rw [max_eq_left hε'.le]
    calc C * min (ε / (C + 1)) ε ≤ (C + 1) * (ε / (C + 1)) := by
          gcongr
          · linarith
          · exact min_le_left _ _
      _ = ε := by field_simp
  · have hxD := hD.mem_nhds (hPD hx)
    filter_upwards [hxD, (ha.continuousAt hxD).eventually (hχ1 _ (mem_image_of_mem a hx))]
      with x' hx' h1
    simp only [h1, one_smul, (hra x' hx').2, Submodule.coe_sub]

/-- If `Da(x₀)` is injective, all maps which are `C¹`-close to `a` have `C^n` left inverses near
`x₀`, on a ball which does not depend on the map. -/
private theorem exists_ball_forall_exists_leftInverse [FiniteDimensional ℝ V] {x₀ : A}
    {T : Set V} (hN : N ∈ 𝓝 x₀) (ha : ContinuousAt a x₀)
    (ha' : ContinuousAt (fderiv ℝ a) x₀) (hn : 1 ≤ n) (hT : T ∈ 𝓝 (a x₀))
    (hai : Injective (fderiv ℝ a x₀)) :
    ∃ δ > 0, ∃ η > 0, ball x₀ δ ⊆ N ∧ ∀ a' : A → V, ContDiffOn ℝ n a' (ball x₀ δ) →
      (∀ x ∈ N, ‖a' x - a x‖ ≤ η ∧ ‖fderiv ℝ a' x - fderiv ℝ a x‖ ≤ η) →
      MapsTo a' (ball x₀ δ) T ∧
      ∃ (R : Set V) (r : V → A), IsOpen R ∧ ContDiffOn ℝ n r R ∧ MapsTo r R (ball x₀ δ) ∧
        ∀ x ∈ ball x₀ δ, a' x ∈ R ∧ r (a' x) = x := by
  have : FiniteDimensional ℝ A := .of_injective (fderiv ℝ a x₀).toLinearMap hai
  have := FiniteDimensional.completeSpace ℝ A
  obtain ⟨π, hπ⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hai
  obtain ⟨d, hd, hdT⟩ := Metric.mem_nhds_iff.1 hT
  have hc : 0 < (4 * (‖π‖ + 1))⁻¹ := by positivity
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (inter_mem
    (ha (ball_mem_nhds _ (half_pos hd))) (ha' (ball_mem_nhds _ hc))))
  refine ⟨δ, hδ, min (d / 2) (4 * (‖π‖ + 1))⁻¹, lt_min (half_pos hd) hc,
    fun x hx ↦ (hδN hx).1, fun a' ha'D hclose ↦ ⟨fun x hx ↦ hdT ?_,
    exists_contDiffOn_leftInverse ha'D hn π fun x hx ↦ ?_⟩⟩
  · have h1 := (hclose x (hδN hx).1).1.trans (min_le_left _ _)
    have h2 : ‖a x - a x₀‖ < d / 2 := by simpa [dist_eq_norm] using (hδN hx).2.1
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (a' x) (a x) (a x₀)]
  · have h1 := (hclose x (hδN hx).1).2.trans (min_le_right _ _)
    have h2 : ‖fderiv ℝ a x - fderiv ℝ a x₀‖ < (4 * (‖π‖ + 1))⁻¹ := by
      simpa [dist_eq_norm] using (hδN hx).2.2
    have h3 : π.comp (fderiv ℝ a' x) - .id ℝ A = π.comp (fderiv ℝ a' x - fderiv ℝ a x₀) := by
      ext t; simp [hπ t]
    rw [h3]
    calc _ ≤ ‖π‖ * ‖fderiv ℝ a' x - fderiv ℝ a x₀‖ := π.opNorm_comp_le _
      _ ≤ (‖π‖ + 1) * (2 * (4 * (‖π‖ + 1))⁻¹) := by
          gcongr
          · linarith
          · linarith [norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ a' x) (fderiv ℝ a x)
              (fderiv ℝ a x₀)]
      _ = 1 / 2 := by field_simp; norm_num

/-- **The local step.** Near an incident pair of points at which `a` and `b` are immersed, small
displacements make the maps near `a` transverse to `b`. -/
private theorem exists_hasSmallTransverseDisplacement_of_eq [FiniteDimensional ℝ V] {U' : Set B}
    {x₀ : A} {y₀ : B}
    (hNU : N ⊆ U) (hN : N ∈ 𝓝 x₀) (ha : ContinuousAt a x₀) (ha' : ContinuousAt (fderiv ℝ a) x₀)
    (hb : ContDiffOn ℝ n b U') (hU' : IsOpen U') (hy₀ : y₀ ∈ U') (hn : 1 ≤ n) (hW : IsOpen W)
    (hxy : a x₀ = b y₀) (hx₀W : a x₀ ∈ W) (hai : Injective (fderiv ℝ a x₀))
    (hbi : Injective (fderiv ℝ b y₀)) :
    ∃ P ∈ 𝓝 x₀, ∃ P' ∈ 𝓝 y₀, HasSmallTransverseDisplacement n a b U N W ((P ∩ N) ×ˢ P') := by
  have : FiniteDimensional ℝ A := .of_injective (fderiv ℝ a x₀).toLinearMap hai
  obtain ⟨S, e, ρ, hρ, hρe, he, he', hS⟩ := exists_openPartialHomeomorph_add hb hU' hy₀ hn hbi
  have h0 : (0 : B × S) ∈ e.source := hρe (mem_ball_self hρ)
  have he0 : e 0 = a x₀ := by simp [he, hxy]
  -- On `T`, the coordinates of the chart are small.
  let T : Set V := e.target ∩ e.symm ⁻¹' ball 0 (ρ / 2) ∩ W
  have hT : IsOpen T := (e.isOpen_inter_preimage_symm isOpen_ball).inter hW
  have hx₀T : a x₀ ∈ T := by
    refine ⟨⟨he0 ▸ e.map_source h0, ?_⟩, hx₀W⟩
    rw [mem_preimage, ← he0, e.left_inv h0]
    exact mem_ball_self (half_pos hρ)
  obtain ⟨δ, hδ, η, hη, hD, H⟩ := exists_ball_forall_exists_leftInverse hN ha ha' hn
    (hT.mem_nhds hx₀T) hai
  refine ⟨closedBall x₀ (δ / 2), closedBall_mem_nhds _ (half_pos hδ), ball y₀ ρ,
    ball_mem_nhds _ hρ, η, hη, fun a' ha'U hclose ε hε ↦ ?_⟩
  have ha'D : ContDiffOn ℝ n a' (ball x₀ δ) := ha'U.mono (hD.trans hNU)
  have hPD : closedBall x₀ (δ / 2) ⊆ ball x₀ δ := closedBall_subset_ball (half_lt_self hδ)
  obtain ⟨haT, R, r, hR, hr, hrD, hra⟩ := H a' ha'D hclose
  have hea : ContDiffOn ℝ n (fun x ↦ e.symm (a' x)) (ball x₀ δ) :=
    he'.comp ha'D fun x hx ↦ (haT hx).1.1
  obtain ⟨g, u, hg, hg0, hgσ, hu, huc, huT, huε, hug⟩ := exists_displacement
    ha'D.continuousOn isOpen_ball hR hr hrD hra hT haT hea.snd (isCompact_closedBall x₀ (δ / 2))
    hPD (lt_min hε (half_pos hρ))
  refine ⟨u, hu, huc, huT.trans inter_subset_right, fun k hk v ↦ (huε k hk v).trans
    (min_le_left _ _), ?_⟩
  rintro ⟨x, y⟩ ⟨⟨hx, -⟩, hy⟩ hxy'
  -- In the chart `e`, the displaced map is `x ↦ (ξ x, g x)`, and `b` is `y ↦ (y - y₀, 0)`.
  have hform : (fun x ↦ a' x + u (a' x)) =ᶠ[𝓝 x]
      fun x ↦ b (y₀ + (e.symm (a' x)).1) + (g x : V) := by
    filter_upwards [hug x hx, isOpen_ball.mem_nhds (hPD hx)] with x' h1 h2
    have h3 := e.right_inv (haT h2).1.1
    rw [he] at h3
    rw [h1, ← sub_eq_zero]
    nth_rewrite 1 [← h3]
    abel
  have hsmall : ‖e.symm (a' x)‖ < ρ / 2 := by simpa using (haT (hPD hx)).1.2
  obtain ⟨hy', hgx, hfst⟩ := eq_add_fst_and_eq_zero_of_apply_eq hρ hρe he hsmall
    ((hgσ x hx).trans (min_le_right _ _)) hy (hform.eq_of_nhds.symm.trans hxy')
  have hSx := hS _ hfst
  rw [hform.fderiv_eq, hy']
  exact range_fderiv_add_sup_range_fderiv_eq_top
    ((hea.contDiffAt (isOpen_ball.mem_nhds (hPD hx))).fst.differentiableAt
      (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn))
    (hg.differentiable (by simp) x) hSx.1 (hg0 x hgx) hSx.2

/-! ### Combining displacements -/

/-- Displacing the values of a map changes it, in the `C¹` sense, by at most the size of the
displacement times that of the map. -/
private theorem norm_add_comp_sub_le {u : V → V} {x : A} {ε M θ : ℝ} (hn : 1 ≤ n)
    (hu : ContDiff ℝ n u) (ha : DifferentiableAt ℝ a x)
    (hε : ∀ k ≤ n, ∀ v, ‖iteratedFDeriv ℝ k u v‖ ≤ ε) (hM : ‖fderiv ℝ a x‖ ≤ M)
    (hθ : ε * (M + 1) ≤ θ) :
    ‖a x + u (a x) - a x‖ ≤ θ ∧ ‖fderiv ℝ (fun x ↦ a x + u (a x)) x - fderiv ℝ a x‖ ≤ θ := by
  have hd := (hu.differentiable (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn) (a x)).hasFDerivAt
  have h0 : ‖u (a x)‖ ≤ ε := by simpa using hε 0 (Nat.zero_le n) (a x)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  constructor
  · rw [add_sub_cancel_left]
    nlinarith
  · have h : HasFDerivAt (fun x ↦ a x + u (a x)) _ x :=
      ha.hasFDerivAt.add (hd.comp x ha.hasFDerivAt)
    rw [h.fderiv, add_sub_cancel_left]
    have h1 : ‖fderiv ℝ u (a x)‖ ≤ ε := by
      rw [← norm_iteratedFDeriv_one]
      exact hε 1 hn _
    calc _ ≤ ‖fderiv ℝ u (a x)‖ * ‖fderiv ℝ a x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ε * M := by gcongr
      _ ≤ θ := by linarith

/-- The displacement of the composition of two displacements `v ↦ v + u₁ v` and `v ↦ v + u₂ v` is
`C^n`-small if `u₁` and `u₂` are. -/
private theorem norm_iteratedFDeriv_add_comp_le {u₁ u₂ : V → V} {ε₁ ε₂ : ℝ}
    (hu₁ : ContDiff ℝ n u₁) (hu₂ : ContDiff ℝ n u₂) (h1 : ε₁ ≤ 1)
    (h₁ : ∀ k ≤ n, ∀ v, ‖iteratedFDeriv ℝ k u₁ v‖ ≤ ε₁)
    (h₂ : ∀ k ≤ n, ∀ v, ‖iteratedFDeriv ℝ k u₂ v‖ ≤ ε₂) {k : ℕ} (hk : k ≤ n) (v : V) :
    ‖iteratedFDeriv ℝ k (fun v ↦ u₁ v + u₂ (v + u₁ v)) v‖ ≤ ε₁ + n.factorial * ε₂ * 2 ^ n := by
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hid : ContDiff ℝ n fun v ↦ v + u₁ v := contDiff_id.add hu₁
  have hcomp : ContDiff ℝ n fun v ↦ u₂ (v + u₁ v) := hu₂.comp hid
  rw [fun_iteratedFDeriv_add_apply (hu₁.contDiffAt.of_le hk') (hcomp.contDiffAt.of_le hk')]
  refine norm_add_le_of_le (h₁ k hk v) (norm_iteratedFDeriv_comp_le_factorial_mul_pow hu₂ hid hk v
    one_le_two (fun j hj ↦ h₂ j hj _) fun j hj hjn ↦ ?_)
  have hj' : (j : ℕ∞ω) ≤ n := by exact_mod_cast hjn
  rw [fun_iteratedFDeriv_add_apply contDiffAt_fun_id (hu₁.contDiffAt.of_le hj')]
  exact (norm_add_le_of_le (norm_iteratedFDeriv_id_le_one hj v) ((h₁ j hjn v).trans h1)).trans_eq
    one_add_one_eq_two

omit [NormedSpace ℝ V] in
private theorem tsupport_add_comp_subset (u₁ u₂ : V → V) :
    tsupport (fun v ↦ u₁ v + u₂ (v + u₁ v)) ⊆ tsupport u₁ ∪ tsupport u₂ := by
  refine closure_minimal (fun v hv ↦ ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
  by_contra h
  rw [mem_union, not_or] at h
  have h1 := image_eq_zero_of_notMem_tsupport h.1
  exact hv (by simp [h1, image_eq_zero_of_notMem_tsupport h.2])

/-- **The inductive step.** The first displacement achieves transversality on a compact set `Q₁`,
which persists under the second one if that is small enough. -/
private theorem HasSmallTransverseDisplacement.union [FiniteDimensional ℝ V] {Q₁ Q₂ : Set (A × B)}
    {M : ℝ} (h₁ : HasSmallTransverseDisplacement n a b U N W Q₁)
    (h₂ : HasSmallTransverseDisplacement n a b U N W Q₂) (hn : 1 ≤ n) (hU : IsOpen U)
    (hNU : N ⊆ U) (hM₀ : 0 ≤ M) (hM : ∀ x ∈ N, ‖fderiv ℝ a x‖ ≤ M) (hQ : IsCompact Q₁)
    (hQN : Prod.fst '' Q₁ ⊆ N) (hb : ContinuousOn b (Prod.snd '' Q₁))
    (hb' : ContinuousOn (fderiv ℝ b) (Prod.snd '' Q₁)) :
    HasSmallTransverseDisplacement n a b U N W (Q₁ ∪ Q₂) := by
  obtain ⟨η₁, hη₁, h₁⟩ := h₁
  obtain ⟨η₂, hη₂, h₂⟩ := h₂
  refine ⟨min η₁ (η₂ / 2), by positivity, fun a' ha' hclose ε hε ↦ ?_⟩
  have hd {f : A → V} (hf : ContDiffOn ℝ n f U) {x : A} (hx : x ∈ N) : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds (hNU hx))).differentiableAt
      (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn)
  -- The first displacement, after which the map is still close to `a`.
  obtain ⟨ε₁, hε₁0, hε₁⟩ : ∃ ε₁ > 0, ε₁ ≤ ε / 2 ∧ ε₁ ≤ 1 ∧ ε₁ * (M + η₂ + 1) ≤ η₂ / 2 :=
    ⟨min (ε / 2) (min 1 (η₂ / 2 / (M + η₂ + 1))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨u₁, hu₁, hc₁, hs₁, hu₁ε, ht₁⟩ := h₁ a' ha' (fun x hx ↦ (hclose x hx).imp
    (·.trans (min_le_left _ _)) (·.trans (min_le_left _ _))) ε₁ hε₁0
  set a₁ : A → V := fun x ↦ a' x + u₁ (a' x)
  have ha₁ : ContDiffOn ℝ n a₁ U := ha'.add (hu₁.comp_contDiffOn ha')
  have hclose₁ (x) (hx : x ∈ N) : ‖a₁ x - a x‖ ≤ η₂ ∧ ‖fderiv ℝ a₁ x - fderiv ℝ a x‖ ≤ η₂ := by
    have h5 := (hclose x hx).imp (·.trans (min_le_right _ _)) (·.trans (min_le_right _ _))
    have h6 := norm_add_comp_sub_le hn hu₁ (hd ha' hx) hu₁ε (M := M + η₂)
      (by linarith [norm_le_norm_add_norm_sub' (fderiv ℝ a' x) (fderiv ℝ a x), h5.2, hM x hx])
      hε₁.2.2
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ (a' x) _).trans (by linarith [h5.1, h6.1]),
      (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ a' x) _).trans (by linarith [h5.2, h6.2])⟩
  -- Transversality on `Q₁` is stable under a small second displacement.
  obtain ⟨δ, hδ, hstable⟩ := hQ.exists_pos_forall_range_fderiv_sup_range_fderiv_eq_top
    (ha₁.continuousOn.mono (hQN.trans hNU)) ((ha₁.continuousOn_fderiv_of_isOpen hU
      (by exact_mod_cast hn)).mono (hQN.trans hNU)) hb hb' ht₁
  obtain ⟨ε₂, hε₂0, hε₂⟩ : ∃ ε₂ > 0, ε₂ * (n.factorial * 2 ^ n) ≤ ε / 2 ∧
      ε₂ * (M + η₂ + 1) ≤ δ / 2 :=
    ⟨min (ε / 2 / (n.factorial * 2 ^ n)) (δ / 2 / (M + η₂ + 1)), by positivity,
      (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  obtain ⟨u₂, hu₂, hc₂, hs₂, hu₂ε, ht₂⟩ := h₂ a₁ ha₁ hclose₁ ε₂ hε₂0
  refine ⟨fun v ↦ u₁ v + u₂ (v + u₁ v), hu₁.add (hu₂.comp (contDiff_id.add hu₁)),
    (hc₁.isCompact.union hc₂.isCompact).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_add_comp_subset u₁ u₂), (tsupport_add_comp_subset u₁ u₂).trans
        (union_subset hs₁ hs₂), fun k hk v ↦ (norm_iteratedFDeriv_add_comp_le hu₁ hu₂ hε₁.2.1
          hu₁ε hu₂ε hk v).trans (by linarith [hε₁.1, hε₂.1]), ?_⟩
  simp only [← add_assoc]
  rintro p (hp | hp)
  · refine hstable (fun x ↦ a₁ x + u₂ (a₁ x)) b (fun q hq ↦ ?_) p hp
    have hqN := hQN (mem_image_of_mem _ hq)
    have h5 : ‖fderiv ℝ a₁ q.1‖ ≤ M + η₂ := by
      linarith [norm_le_norm_add_norm_sub' (fderiv ℝ a₁ q.1) (fderiv ℝ a q.1),
        (hclose₁ _ hqN).2, hM _ hqN]
    have h6 := norm_add_comp_sub_le hn hu₂ (hd ha₁ hqN) hu₂ε h5 hε₂.2
    exact ⟨by linarith [h6.1], by linarith [h6.2], by simpa using hδ, by simpa using hδ⟩
  · exact ht₂ p hp

/-! ### The main theorems -/

variable [FiniteDimensional ℝ V] {K : Set A} {L U' : Set B}

private theorem hasSmallTransverseDisplacement_prod {M : ℝ} (hn : 1 ≤ n) (hK : IsCompact K)
    (hL : IsCompact L) (hU : IsOpen U) (hN : IsOpen N) (hKN : K ⊆ N) (hNU : N ⊆ U)
    (hM₀ : 0 ≤ M) (hM : ∀ x ∈ N, ‖fderiv ℝ a x‖ ≤ M) (hU' : IsOpen U') (hLU' : L ⊆ U')
    (hW : IsOpen W) (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ n b U')
    (haW : ∀ x ∈ K, ∀ y ∈ L, a x = b y → a x ∈ W)
    (hinj : ∀ x ∈ K, ∀ y ∈ L, a x = b y →
      Injective (fderiv ℝ a x) ∧ Injective (fderiv ℝ b y)) :
    HasSmallTransverseDisplacement n a b U N W (K ×ˢ L) := by
  have hKL := hK.prod hL
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hmono {Q Q' : Set (A × B)} (h : Q ⊆ Q')
      (hQ' : HasSmallTransverseDisplacement n a b U N W Q') :
      HasSmallTransverseDisplacement n a b U N W Q := by
    obtain ⟨η, hη, H⟩ := hQ'
    refine ⟨η, hη, fun a' ha' hc ε hε ↦ ?_⟩
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := H a' ha' hc ε hε
    exact ⟨u, h1, h2, h3, h4, fun p hp ↦ h5 p (h hp)⟩
  -- Cover `K × L` by finitely many of the sets given by the local steps.
  refine hmono (Q' := closure (K ×ˢ L) ∩ K ×ˢ L) (subset_inter subset_closure subset_rfl)
    (hKL.induction_on (p := fun Q ↦ HasSmallTransverseDisplacement n a b U N W
      (closure Q ∩ K ×ˢ L)) ?_ (fun Q Q' h ↦ hmono (by gcongr)) (fun Q Q' h h' ↦ ?_) ?_)
  · exact ⟨1, one_pos, fun a' _ _ ε hε ↦ ⟨0, contDiff_const, .zero, by simp,
      fun k _ v ↦ by simpa using hε.le, by simp⟩⟩
  · rw [closure_union, union_inter_distrib_right]
    have h1 : Prod.snd '' (closure Q ∩ K ×ˢ L) ⊆ U' :=
      image_subset_iff.2 fun p hp ↦ hLU' hp.2.2
    exact h.union h' hn hU hNU hM₀ hM (hKL.inter_left isClosed_closure)
      (image_subset_iff.2 fun p hp ↦ hKN hp.2.1) (hb.continuousOn.mono h1)
      ((hb.continuousOn_fderiv_of_isOpen hU' hn1).mono h1)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hxU := hU.mem_nhds (hNU (hKN hx))
    have hyU' := hU'.mem_nhds (hLU' hy)
    obtain ⟨P, hP, P', hP', H⟩ : ∃ P ∈ 𝓝 x, ∃ P' ∈ 𝓝 y,
        HasSmallTransverseDisplacement n a b U N W ((P ∩ N) ×ˢ P') := by
      by_cases hxy : a x = b y
      · exact exists_hasSmallTransverseDisplacement_of_eq hNU (hN.mem_nhds (hKN hx))
          (ha.continuousOn.continuousAt hxU)
          ((ha.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hxU) hb hU' (hLU' hy) hn hW
          hxy (haW x hx y hy hxy) (hinj x hx y hy hxy).1 (hinj x hx y hy hxy).2
      · exact exists_hasSmallTransverseDisplacement_of_ne (ha.continuousOn.continuousAt hxU)
          (hb.continuousOn.continuousAt hyU') hxy
    obtain ⟨t, ht, htc, htP⟩ := exists_mem_nhds_isClosed_subset (prod_mem_nhds hP hP')
    refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, hmono (fun p hp ↦ ?_) H⟩
    rw [htc.closure_eq] at hp
    exact ⟨⟨(htP hp.1).1, hKN hp.2.1⟩, (htP hp.1).2⟩

/-- **Transversality by a small diffeomorphism of the target, uniformly for nearby maps.** Let
`a : A → V` be `C¹` on an open set `U` containing the compact set `K`, and `b : B → V` be `C^n`,
`1 ≤ n < ∞`, on an open set containing the compact set `L`, both with injective derivatives at the
pairs `(x, y) ∈ K × L` with `a x = b y`. Let `W` be an open set containing the points `a x = b y`.
Then there is `η > 0` such that for each map `a'` which is `C^n` on `U` and `η`-close to `a` there,
in value and in first derivative, and each `ε > 0`, some `C^n` diffeomorphism `h` of `V` makes
`h ∘ a'` transverse to `b` at the points of `K × L`, where `h - id` has compact support inside `W`
and all its derivatives of order at most `n` are bounded by `ε`.

The number `η` does not depend on `ε`. No relation between `n` and the dimensions is needed. -/
theorem exists_pos_forall_exists_diffeomorph_range_fderiv_sup_range_fderiv_eq_top (hn : 1 ≤ n)
    (hK : IsCompact K) (hL : IsCompact L) (hU : IsOpen U) (hKU : K ⊆ U) (hU' : IsOpen U')
    (hLU' : L ⊆ U') (hW : IsOpen W) (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ n b U')
    (haW : ∀ x ∈ K, ∀ y ∈ L, a x = b y → a x ∈ W)
    (hinj : ∀ x ∈ K, ∀ y ∈ L, a x = b y →
      Injective (fderiv ℝ a x) ∧ Injective (fderiv ℝ b y)) :
    ∃ η > 0, ∀ a' : A → V, ContDiffOn ℝ n a' U →
      (∀ x ∈ U, ‖a' x - a x‖ ≤ η ∧ ‖fderiv ℝ a' x - fderiv ℝ a x‖ ≤ η) → ∀ ε > 0,
      ∃ h : V ≃ₘ^n⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, HasCompactSupport (fun v ↦ h v - v) ∧
        tsupport (fun v ↦ h v - v) ⊆ W ∧
        (∀ k ≤ n, ∀ v, ‖iteratedFDeriv ℝ k (fun v ↦ h v - v) v‖ ≤ ε) ∧
        ∀ x ∈ K, ∀ y ∈ L, h (a' x) = b y →
          (fderiv ℝ (h ∘ a') x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have := FiniteDimensional.completeSpace ℝ V
  -- A neighbourhood of `K` on which the derivative of `a` is bounded.
  have hac := ha.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hac.mono hKU)
  obtain ⟨η, hη, H⟩ := hasSmallTransverseDisplacement_prod (M := |M| + 1) hn hK hL hU
    (hac.isOpen_inter_preimage hU (isOpen_ball (x := 0) (ε := |M| + 1)))
    (fun x hx ↦ ⟨hKU hx, mem_ball_zero_iff.2 (by linarith [hM x hx, le_abs_self M])⟩)
    inter_subset_left (by positivity) (fun x hx ↦ (mem_ball_zero_iff.1 hx.2).le) hU' hLU' hW ha hb
    haW hinj
  refine ⟨η, hη, fun a' ha' hc ε hε ↦ ?_⟩
  obtain ⟨u, hu, huc, huW, huε, ht⟩ := H a' ha'
    (fun x hx ↦ hc x hx.1) (min ε (1 / 2)) (by positivity)
  have hlip : LipschitzWith (1 / 2 : ℝ).toNNReal u :=
    lipschitzWith_of_norm_fderiv_le (hu.differentiable (zero_lt_one.trans_le hn1).ne') fun v ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact (huε 1 hn v).trans (min_le_right _ _)
  let h := hlip.idAddDiffeomorph (𝕜 := ℝ) (by rw [Real.toNNReal_lt_one]; norm_num) hu hn1
  have hh : (fun v ↦ h v - v) = u := by funext v; simp [h]
  refine ⟨h, hh ▸ huc, hh ▸ huW, fun k hk v ↦ hh ▸ (huε k hk v).trans (min_le_left _ _),
    fun x hx y hy hxy ↦ ?_⟩
  have hcomp : h ∘ a' = fun x ↦ a' x + u (a' x) := by funext x; simp [h]
  rw [hcomp]
  exact ht (x, y) ⟨hx, hy⟩ ((congrFun hcomp x).symm.trans hxy)

/-- **Transversality by a small diffeomorphism of the target.** Let `a : A → V` and `b : B → V` be
`C^n`, `1 ≤ n < ∞`, on open sets containing the compact sets `K` and `L`, with injective derivatives
at the pairs `(x, y) ∈ K × L` with `a x = b y`, and let `W` be an open set containing the points
`a x = b y`. For every `ε > 0` there is a `C^n` diffeomorphism `h` of `V` such that `h ∘ a` is
transverse to `b` at the points of `K × L`, where `h - id` has compact support inside `W` and all
its derivatives of order at most `n` are bounded by `ε`. -/
theorem exists_diffeomorph_range_fderiv_comp_sup_range_fderiv_eq_top (hn : 1 ≤ n)
    (hK : IsCompact K) (hL : IsCompact L) (hU : IsOpen U) (hKU : K ⊆ U) (hU' : IsOpen U')
    (hLU' : L ⊆ U') (hW : IsOpen W) (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U')
    (haW : ∀ x ∈ K, ∀ y ∈ L, a x = b y → a x ∈ W)
    (hinj : ∀ x ∈ K, ∀ y ∈ L, a x = b y →
      Injective (fderiv ℝ a x) ∧ Injective (fderiv ℝ b y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : V ≃ₘ^n⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, HasCompactSupport (fun v ↦ h v - v) ∧
      tsupport (fun v ↦ h v - v) ⊆ W ∧
      (∀ k ≤ n, ∀ v, ‖iteratedFDeriv ℝ k (fun v ↦ h v - v) v‖ ≤ ε) ∧
      ∀ x ∈ K, ∀ y ∈ L, h (a x) = b y →
        (fderiv ℝ (h ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  obtain ⟨η, hη, H⟩ := exists_pos_forall_exists_diffeomorph_range_fderiv_sup_range_fderiv_eq_top hn
    hK hL hU hKU hU' hLU' hW (ha.of_le (by exact_mod_cast hn)) hb haW hinj
  exact H a ha (fun x _ ↦ by simp [hη.le]) ε hε

end TauCeti
