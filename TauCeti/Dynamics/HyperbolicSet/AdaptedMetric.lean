/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Closed
public import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Topology.VectorBundle.Complementary.Projection
import TauCeti.Topology.VectorBundle.Riemannian.Extension
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Trivialization
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Adapted metrics for hyperbolic sets of diffeomorphisms

Let `Λ` be a hyperbolic set of a `C¹` diffeomorphism `f` of a Hausdorff σ-compact manifold, with
rate `λ`, and let `λ < r < 1`. There is a continuous Riemannian metric on the whole
manifold, *adapted* to the splitting `T_xM = E^s_x ⊕ E^u_x` over `Λ`, for which
`|Df_x v| ≤ r|v|` on `E^s_x` and `|Df⁻¹_x v| ≤ r|v|` on `E^u_x`, and for which `E^s_x` and `E^u_x`
are orthogonal (`TauCeti.HyperbolicSplitting.exists_adaptedMetric`). For such a metric the same
subspaces form a hyperbolic splitting with constant `C = 1` and rate `r`
(`TauCeti.HyperbolicSplitting.withAdaptedMetric`,
`TauCeti.IsHyperbolicSet.exists_hyperbolicSplitting_C_eq_one`).

On `Λ` the adapted inner product is a finite average over the orbit. Choose `N ≥ 1` with
`Cλᴺ ≤ rᴺ` and put `|v|'² = ∑_{n < N} r⁻²ⁿ |D(fⁿ) v|²` on `E^s_x`, the same with `f⁻¹` on `E^u_x`,
and make the two subspaces orthogonal. Replacing `v` by `Df v` shifts the sum by one term, and the
term `r⁻²ᴺ |D(fᴺ) v|²` that enters is at most the term `|v|²` that leaves. The inner product is
continuous on `Λ` because the projections onto `E^s_x` and `E^u_x` are, and it extends from the
closed set `Λ` to a continuous Riemannian metric on the manifold.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

omit [RiemannianBundle (TangentSpace I : M → Type _)] in
/-- The chain rule for `fⁿ⁺¹ = fⁿ ∘ f`, for a function `ν` of tangent vectors. The two derivatives
take values in the fibres over `fⁿ⁺¹ x` and `fⁿ (f x)`, so they are compared through `ν`. -/
private theorem apply_mfderiv_iterate_succ (f : M ≃ₘ^1⟮I, I⟯ M)
    (ν : ∀ y : M, TangentSpace I y → ℝ) (n : ℕ) (x : M) (v : TangentSpace I x) :
    ν ((⇑f)^[n + 1] x) (mfderiv I I (⇑f)^[n + 1] x v) =
      ν ((⇑f)^[n] (f x)) (mfderiv I I (⇑f)^[n] (f x) (mfderiv I I f x v)) := by
  have hn : MDifferentiableAt I I (⇑f)^[n] (f x) := by
    rw [← Diffeomorph.coe_pow]
    exact (f ^ n).mdifferentiable one_ne_zero _
  have h := tangentMap_comp_at (I' := I) (⟨x, v⟩ : TangentBundle I M) hn
    (f.mdifferentiable one_ne_zero x)
  rw [← iterate_succ] at h
  exact congrArg (fun p : TangentBundle I M ↦ ν p.proj p.snd) h

omit [RiemannianBundle (TangentSpace I : M → Type _)] in
/-- If `|D(fⁿ⁺¹) v|_g ≤ r|D(fⁿ) v|_g` along the forward orbit of a vector `v` of an invariant family
of subspaces, then `|D(fⁿ) v|_g ≤ rⁿ|v|_g`. -/
private theorem sqrt_inner_mfderiv_iterate_le (hf : MapsTo f Λ Λ)
    {P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))}
    (hP : ∀ x : Λ, (P x).map (mfderiv I I f x).toLinearMap = P ⟨f x, hf x.property⟩)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : Λ, ∀ v ∈ P x, Real.sqrt (g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v)) ≤
      r * Real.sqrt (g.inner x v v)) (n : ℕ) :
    ∀ x : Λ, ∀ v ∈ P x,
      Real.sqrt (g.inner ((⇑f)^[n] x) (mfderiv I I (⇑f)^[n] x v) (mfderiv I I (⇑f)^[n] x v)) ≤
        r ^ n * Real.sqrt (g.inner x v v) := by
  induction n with
  | zero =>
    intro x v _
    rw [iterate_zero, mfderiv_id, pow_zero, one_mul]
    rfl
  | succ n ih =>
    intro x v hv
    have hmem : mfderiv I I f x v ∈ P ⟨f x, hf x.property⟩ :=
      hP x ▸ Submodule.mem_map_of_mem hv
    rw [apply_mfderiv_iterate_succ f (fun y w ↦ Real.sqrt (g.inner y w w))]
    refine (ih ⟨f x, hf x.property⟩ _ hmem).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x v hv) (pow_nonneg hr n)

/-- **A one-step contracting metric has constant `C = 1`.** Let `g` be a Riemannian metric with
`|Df_x v|_g ≤ r|v|_g` on the stable subspaces and `|Df⁻¹_x v|_g ≤ r|v|_g` on the unstable
subspaces of a hyperbolic splitting over a set mapped into itself by `f⁻¹`, where `0 < r < 1` and
`|v|_g = √(g_x(v, v))`. For `g` the same subspaces form a hyperbolic splitting with constant `1`
and rate `r`. -/
def withAdaptedMetric (S : HyperbolicSplitting I f Λ) (hf : MapsTo f.symm Λ Λ)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs : ∀ x : Λ, ∀ v ∈ S.stable x,
      Real.sqrt (g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v)) ≤
        r * Real.sqrt (g.inner x v v))
    (hu : ∀ x : Λ, ∀ v ∈ S.unstable x,
      Real.sqrt (g.inner (f.symm x) (mfderiv I I f.symm x v) (mfderiv I I f.symm x v)) ≤
        r * Real.sqrt (g.inner x v v)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    HyperbolicSplitting I f Λ :=
  -- The structure is built with `@` so that the fields of `S` are read with the installed metric.
  @HyperbolicSplitting.mk _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ 1 r S.stable S.unstable
    S.mapsTo one_pos hr0 hr1 S.isCompl S.map_stable S.map_unstable
  (fun x n v hv ↦ by
    rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g, one_mul]
    exact sqrt_inner_mfderiv_iterate_le S.mapsTo S.map_stable g hr0.le hs n x v hv)
  (fun x n v hv ↦ by
    rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g, one_mul]
    exact sqrt_inner_mfderiv_iterate_le hf (S.map_unstable_symm hf) g hr0.le hu n x v hv)

section withAdaptedMetric

variable (S : HyperbolicSplitting I f Λ) (hf : MapsTo f.symm Λ Λ)
  (g : RiemannianMetric (TangentSpace I : M → Type _)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
  (hs : ∀ x : Λ, ∀ v ∈ S.stable x,
    Real.sqrt (g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v)) ≤
      r * Real.sqrt (g.inner x v v))
  (hu : ∀ x : Λ, ∀ v ∈ S.unstable x,
    Real.sqrt (g.inner (f.symm x) (mfderiv I I f.symm x v) (mfderiv I I f.symm x v)) ≤
      r * Real.sqrt (g.inner x v v))

/-- The splitting for an adapted metric has constant `1`. -/
@[simp]
theorem withAdaptedMetric_C :
    @HyperbolicSplitting.C _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ
      (S.withAdaptedMetric hf g hr0 hr1 hs hu) = 1 := by
  rfl

/-- The splitting for an adapted metric has the one-step contraction factor as its rate. -/
@[simp]
theorem withAdaptedMetric_rate :
    @HyperbolicSplitting.rate _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ
      (S.withAdaptedMetric hf g hr0 hr1 hs hu) = r := by
  rfl

/-- The splitting for an adapted metric has the stable subspaces of `S`. -/
@[simp]
theorem withAdaptedMetric_stable :
    @HyperbolicSplitting.stable _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ
      (S.withAdaptedMetric hf g hr0 hr1 hs hu) = S.stable := by
  rfl

/-- The splitting for an adapted metric has the unstable subspaces of `S`. -/
@[simp]
theorem withAdaptedMetric_unstable :
    @HyperbolicSplitting.unstable _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ
      (S.withAdaptedMetric hf g hr0 hr1 hs hu) = S.unstable := by
  rfl

end withAdaptedMetric

/-! ### The averaged form -/

/-- The bilinear form `(v, w) ↦ ∑_{n < N} cⁿ ⟨D(fⁿ) P v, D(fⁿ) P w⟩` at a point `x`, for an
endomorphism `P` of `T_xM`. -/
private def orbitForm (f : M ≃ₘ^1⟮I, I⟯ M) (c : ℝ) (N : ℕ) (x : M)
    (P : TangentSpace I x →L[ℝ] TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ∑ n ∈ Finset.range N, c ^ n • (innerSL ℝ).bilinearComp
    ((mfderiv I I (⇑f)^[n] x).comp P) ((mfderiv I I (⇑f)^[n] x).comp P)

private theorem orbitForm_apply (f : M ≃ₘ^1⟮I, I⟯ M) (c : ℝ) (N : ℕ) (x : M)
    (P : TangentSpace I x →L[ℝ] TangentSpace I x) (v w : TangentSpace I x) :
    orbitForm f c N x P v w = ∑ n ∈ Finset.range N, c ^ n *
      inner ℝ (mfderiv I I (⇑f)^[n] x (P v)) (mfderiv I I (⇑f)^[n] x (P w)) := by
  simp [orbitForm, sum_apply]

private theorem orbitForm_comm (f : M ≃ₘ^1⟮I, I⟯ M) (c : ℝ) (N : ℕ) (x : M)
    (P : TangentSpace I x →L[ℝ] TangentSpace I x) (v w : TangentSpace I x) :
    orbitForm f c N x P v w = orbitForm f c N x P w v := by
  simp only [orbitForm_apply, real_inner_comm]

private theorem orbitForm_self (f : M ≃ₘ^1⟮I, I⟯ M) (c : ℝ) (N : ℕ) (x : M)
    (P : TangentSpace I x →L[ℝ] TangentSpace I x) (v : TangentSpace I x) :
    orbitForm f c N x P v v =
      ∑ n ∈ Finset.range N, c ^ n * ‖mfderiv I I (⇑f)^[n] x (P v)‖ ^ 2 := by
  simp only [orbitForm_apply, real_inner_self_eq_norm_sq]

/-- The averaged form dominates the `n = 0` term `|P v|²`. -/
private theorem norm_sq_le_orbitForm (f : M ≃ₘ^1⟮I, I⟯ M) {c : ℝ} (hc : 0 ≤ c) {N : ℕ}
    (hN : 0 < N) (x : M) (P : TangentSpace I x →L[ℝ] TangentSpace I x) (v : TangentSpace I x) :
    ‖P v‖ ^ 2 ≤ orbitForm f c N x P v v := by
  rw [orbitForm_self]
  have h := Finset.single_le_sum (f := fun n ↦ c ^ n * ‖mfderiv I I (⇑f)^[n] x (P v)‖ ^ 2)
    (fun n _ ↦ mul_nonneg (pow_nonneg hc n) (sq_nonneg _)) (Finset.mem_range.2 hN)
  have h0 : mfderiv I I (⇑f)^[0] x (P v) = P v := by
    rw [iterate_zero, mfderiv_id]
    rfl
  rw [pow_zero, one_mul, h0] at h
  exact h

/-- Shifting a weighted sum by one term: if the entering term is dominated by the leaving one,
`cᴺ a_N ≤ a_0`, then `∑_{n < N} cⁿ a_{n+1} ≤ c⁻¹ ∑_{n < N} cⁿ a_n`. -/
private theorem sum_shift_le {c : ℝ} (hc : 0 < c) (a : ℕ → ℝ) {N : ℕ} (h : c ^ N * a N ≤ a 0) :
    ∑ n ∈ Finset.range N, c ^ n * a (n + 1) ≤ c⁻¹ * ∑ n ∈ Finset.range N, c ^ n * a n := by
  have hshift := Finset.sum_range_succ' (fun n ↦ c ^ n * a n) N
  rw [Finset.sum_range_succ] at hshift
  have hmul : ∑ n ∈ Finset.range N, c ^ (n + 1) * a (n + 1) =
      c * ∑ n ∈ Finset.range N, c ^ n * a (n + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hmul, pow_zero, one_mul] at hshift
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

/-- The one-step contraction of the averaged form: with `c = r⁻²`, if `|D(fᴺ) v| ≤ rᴺ|v|`, then the
form at `f x` of `Df v` is at most `r²` times the form at `x` of `v`. -/
private theorem orbitForm_mfderiv_le (f : M ≃ₘ^1⟮I, I⟯ M) {r : ℝ} (hr : 0 < r) {N : ℕ} {x : M}
    {v : TangentSpace I x} (hle : ‖mfderiv I I (⇑f)^[N] x v‖ ≤ r ^ N * ‖v‖)
    {P : TangentSpace I x →L[ℝ] TangentSpace I x} (hP : P v = v)
    {Q : TangentSpace I (f x) →L[ℝ] TangentSpace I (f x)}
    (hQ : Q (mfderiv I I f x v) = mfderiv I I f x v) :
    orbitForm f (r ^ 2)⁻¹ N (f x) Q (mfderiv I I f x v) (mfderiv I I f x v) ≤
      r ^ 2 * orbitForm f (r ^ 2)⁻¹ N x P v v := by
  rw [orbitForm_self, orbitForm_self, hP, hQ]
  have h := sum_shift_le (inv_pos.2 (pow_pos hr 2)) (N := N)
    (fun n ↦ ‖mfderiv I I (⇑f)^[n] x v‖ ^ 2) ?_
  · refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le (h.trans_eq (by rw [inv_inv]))
    exact congrArg (_ * ·) (apply_mfderiv_iterate_succ f (fun y w ↦ ‖w‖ ^ 2) n x v).symm
  · have h0 : mfderiv I I (⇑f)^[0] x v = v := by
      rw [iterate_zero, mfderiv_id]
      rfl
    simp only [h0]
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ (r ^ N * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (r ^ 2) ^ N * ‖v‖ ^ 2 := by ring

section Continuity

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- The averaged forms of a family of endomorphisms over `Λ` that is continuous on the total space
depend continuously on the point of `Λ`. -/
private theorem continuous_orbitForm (f : M ≃ₘ^1⟮I, I⟯ M) (c : ℝ) (N : ℕ)
    {P : ∀ x : Λ, TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M)}
    (hP : Continuous fun v : {v : TangentBundle I M // v.proj ∈ Λ} ↦
      (TotalSpace.mk' E v.val.proj (P ⟨v.val.proj, v.property⟩ v.val.snd) : TangentBundle I M)) :
    Continuous fun x : Λ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (x : M)
      (orbitForm f c N x (P x)) := by
  refine continuous_totalSpaceMk_bilinear_comp_of_continuousOn continuous_subtypeVal
    fun y v w ↦ ?_
  set e := trivializationAt E (TangentSpace I : M → Type _) y
  rw [continuousOn_iff_continuous_domRestrict]
  let U : Set Λ := Subtype.val ⁻¹' e.baseSet
  -- The section `x ↦ D(fⁿ) P_x (e⁻¹ v)` over the base set of `e` is continuous.
  have hsec (n : ℕ) (v : E) : Continuous fun x : U ↦ (TotalSpace.mk' E ((⇑f)^[n] (x : Λ))
      (mfderiv I I (⇑f)^[n] (x : Λ) (P x (e.symm (x : Λ) v))) : TangentBundle I M) := by
    have h₁ : Continuous fun x : U ↦
        (TotalSpace.mk' E ((x : Λ) : M) (e.symm (x : Λ) v) : TangentBundle I M) := by
      refine (e.continuous_mk_symmL (𝕜 := ℝ) (continuous_subtypeVal.comp continuous_subtypeVal)
        (continuous_const (y := v)) fun x : U ↦ x.property).congr fun x ↦ ?_
      exact congrArg (TotalSpace.mk' E ((x : Λ) : M)) (e.symmL_apply x.property v)
    have hn : ContMDiff I I 1 (⇑f)^[n] := by
      rw [← Diffeomorph.coe_pow]
      exact (f ^ n).contMDiff
    exact (hn.continuous_tangentMap le_rfl).comp
      (hP.comp (h₁.subtype_mk (p := (·.proj ∈ Λ)) fun x ↦ (x : Λ).property))
  simp only [orbitForm_apply]
  exact continuous_finsetSum _ fun n _ ↦ continuous_const.mul
    ((hsec n v).inner_bundle (hsec n w))

variable (S : HyperbolicSplitting I f Λ) (c : ℝ) (N : ℕ)

/-- The averaged inner product over `Λ`: the averaged form of `f` on `E^s_x` plus the averaged form
of `f⁻¹` on `E^u_x`, with `E^s_x` and `E^u_x` orthogonal. -/
private def averagedInner (x : Λ) :
    TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M) →L[ℝ] ℝ :=
  orbitForm f c N x (BundleSubspace.projection E S.stable S.unstable S.isCompl x) +
    orbitForm f.symm c N x
      (BundleSubspace.projection E S.unstable S.stable (fun x ↦ (S.isCompl x).symm) x)

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem averagedInner_apply (x : Λ) (v w : TangentSpace I (x : M)) :
    S.averagedInner c N x v w =
      orbitForm f c N x (BundleSubspace.projection E S.stable S.unstable S.isCompl x) v w +
        orbitForm f.symm c N x
          (BundleSubspace.projection E S.unstable S.stable (fun x ↦ (S.isCompl x).symm) x) v w :=
  rfl

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem averagedInner_of_mem_stable {x : Λ} {v : TangentSpace I (x : M)}
    (hv : v ∈ S.stable x) (w : TangentSpace I (x : M)) :
    S.averagedInner c N x v w =
      orbitForm f c N x (BundleSubspace.projection E S.stable S.unstable S.isCompl x) v w := by
  rw [averagedInner_apply, orbitForm_apply f.symm]
  simp [Submodule.projection_apply_of_mem_right _ hv]

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem averagedInner_of_mem_unstable {x : Λ} {v : TangentSpace I (x : M)}
    (hv : v ∈ S.unstable x) (w : TangentSpace I (x : M)) :
    S.averagedInner c N x v w = orbitForm f.symm c N x
      (BundleSubspace.projection E S.unstable S.stable (fun x ↦ (S.isCompl x).symm) x) v w := by
  rw [averagedInner_apply, orbitForm_apply f]
  simp [Submodule.projection_apply_of_mem_right _ hv]

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem averagedInner_comm (x : Λ) (v w : TangentSpace I (x : M)) :
    S.averagedInner c N x v w = S.averagedInner c N x w v := by
  rw [averagedInner_apply, averagedInner_apply, orbitForm_comm f, orbitForm_comm f.symm]

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
variable {c N} in
private theorem averagedInner_pos (hc : 0 ≤ c) (hN : 0 < N) (x : Λ) {v : TangentSpace I (x : M)}
    (hv : v ≠ 0) : 0 < S.averagedInner c N x v v := by
  have h₁ := norm_sq_le_orbitForm f hc hN (x : M)
    (BundleSubspace.projection E S.stable S.unstable S.isCompl x) v
  have h₂ := norm_sq_le_orbitForm f.symm hc hN (x : M)
    (BundleSubspace.projection E S.unstable S.stable (fun x ↦ (S.isCompl x).symm) x) v
  rw [BundleSubspace.projection_apply] at h₁
  rw [BundleSubspace.projection_apply] at h₂
  rw [averagedInner_apply]
  -- The projections of `v` do not both vanish, since they add up to `v`.
  have hsum := Submodule.projection_add_projection_eq_self (S.isCompl x) v
  by_cases hs : (S.stable x).projection (S.unstable x) (S.isCompl x) v = 0
  · have hu : (S.unstable x).projection (S.stable x) (S.isCompl x).symm v = v := by
      rwa [hs, zero_add] at hsum
    rw [hu] at h₂
    exact add_pos_of_nonneg_of_pos ((sq_nonneg _).trans h₁)
      ((pow_pos (norm_pos_iff.2 hv) 2).trans_le h₂)
  · exact add_pos_of_pos_of_nonneg ((pow_pos (norm_pos_iff.2 hs) 2).trans_le h₁)
      ((sq_nonneg _).trans h₂)

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
variable {N} in
/-- With `c = r⁻²` and `Cλᴺ ≤ rᴺ`, one step of `Df` contracts the averaged norm on `E^s` by `r`. -/
private theorem sqrt_averagedInner_mfderiv_le {r : ℝ} (hr : 0 < r)
    (hN : S.C * S.rate ^ N ≤ r ^ N) {x : Λ} {v : TangentSpace I (x : M)} (hv : v ∈ S.stable x) :
    Real.sqrt (S.averagedInner (r ^ 2)⁻¹ N ⟨f x, S.mapsTo x.property⟩ (mfderiv I I f x v)
        (mfderiv I I f x v)) ≤
      r * Real.sqrt (S.averagedInner (r ^ 2)⁻¹ N x v v) := by
  have hv' : mfderiv I I f x v ∈ S.stable ⟨f x, S.mapsTo x.property⟩ :=
    S.map_stable x ▸ Submodule.mem_map_of_mem hv
  rw [S.averagedInner_of_mem_stable _ N hv, S.averagedInner_of_mem_stable _ N hv',
    ← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  refine Real.sqrt_le_sqrt (orbitForm_mfderiv_le f hr
    ((S.norm_stable_le x N v hv).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))) ?_ ?_)
  · rw [BundleSubspace.projection_apply, Submodule.projection_apply_of_mem_left _ hv]
  · rw [BundleSubspace.projection_apply, Submodule.projection_apply_of_mem_left _ hv']

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
variable {N} in
/-- With `c = r⁻²` and `Cλᴺ ≤ rᴺ`, one step of `Df⁻¹` contracts the averaged norm on `E^u` by
`r`. -/
private theorem sqrt_averagedInner_mfderiv_symm_le (hf : MapsTo f.symm Λ Λ) {r : ℝ} (hr : 0 < r)
    (hN : S.C * S.rate ^ N ≤ r ^ N) {x : Λ} {v : TangentSpace I (x : M)}
    (hv : v ∈ S.unstable x) :
    Real.sqrt (S.averagedInner (r ^ 2)⁻¹ N ⟨f.symm x, hf x.property⟩ (mfderiv I I f.symm x v)
        (mfderiv I I f.symm x v)) ≤
      r * Real.sqrt (S.averagedInner (r ^ 2)⁻¹ N x v v) := by
  have hv' : mfderiv I I f.symm x v ∈ S.unstable ⟨f.symm x, hf x.property⟩ :=
    S.map_unstable_symm hf x ▸ Submodule.mem_map_of_mem hv
  rw [S.averagedInner_of_mem_unstable _ N hv, S.averagedInner_of_mem_unstable _ N hv',
    ← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  refine Real.sqrt_le_sqrt (orbitForm_mfderiv_le f.symm hr
    ((S.norm_unstable_le x N v hv).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))) ?_ ?_)
  · rw [BundleSubspace.projection_apply, Submodule.projection_apply_of_mem_left _ hv]
  · rw [BundleSubspace.projection_apply, Submodule.projection_apply_of_mem_left _ hv']

private theorem continuous_averagedInner (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) :
    Continuous fun x : Λ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (x : M)
      (S.averagedInner c N x) :=
  have hs := S.isClosed_setOf_snd_mem_stable hΛ
  have hu := S.isClosed_setOf_snd_mem_unstable hΛ hf
  (continuous_orbitForm f c N
    (BundleSubspace.continuous_mk_projection _ _ S.isCompl hs hu)).add_totalSpace ℝ
    (continuous_orbitForm f.symm c N
      (BundleSubspace.continuous_mk_projection _ _ (fun x ↦ (S.isCompl x).symm) hu hs))

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
/-- For `r > λ` some `N ≥ 1` has `C λᴺ ≤ rᴺ`. -/
private theorem exists_C_mul_rate_pow_le {r : ℝ} (hr : S.rate < r) :
    ∃ N : ℕ, 0 < N ∧ S.C * S.rate ^ N ≤ r ^ N := by
  have hr0 : 0 < r := S.rate_pos.trans hr
  have hq : Tendsto (fun n : ℕ ↦ S.C * (S.rate / r) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_pos S.rate_pos hr0).le ((div_lt_one hr0).2 hr)).const_mul S.C
  obtain ⟨N, hN, hN0⟩ := ((hq.eventually_le_const one_pos).and (eventually_gt_atTop 0)).exists
  refine ⟨N, hN0, ?_⟩
  rwa [div_pow, ← mul_div_assoc, div_le_one (pow_pos hr0 N)] at hN

variable [T2Space M] [SigmaCompactSpace M]

/-- **Existence of adapted metrics.** Let `Λ` be a closed set mapped into itself by `f` and `f⁻¹`,
with a hyperbolic splitting of rate `λ`, and let `r > λ`. Some continuous Riemannian metric `g`
on `M` satisfies `|Df_x v|_g ≤ r|v|_g` for `v ∈ E^s_x` and `|Df⁻¹_x v|_g ≤ r|v|_g` for `v ∈ E^u_x`,
and makes `E^s_x` and `E^u_x` orthogonal, for every `x ∈ Λ`; here `|v|_g = √(g_x(v, v))`. -/
theorem exists_adaptedMetric (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) {r : ℝ}
    (hr : S.rate < r) :
    ∃ g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _),
      (∀ x : Λ, ∀ v ∈ S.stable x,
        Real.sqrt (g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v)) ≤
          r * Real.sqrt (g.inner x v v)) ∧
      (∀ x : Λ, ∀ v ∈ S.unstable x,
        Real.sqrt (g.inner (f.symm x) (mfderiv I I f.symm x v) (mfderiv I I f.symm x v)) ≤
          r * Real.sqrt (g.inner x v v)) ∧
      ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x, g.inner x v w = 0 := by
  classical
  have hr0 : 0 < r := S.rate_pos.trans hr
  obtain ⟨N, hN0, hN⟩ := S.exists_C_mul_rate_pow_le hr
  -- Extend the averaged inner product from `Λ` to `M`.
  let σ : ∀ x : M, symmetricBilinearMaps ℝ (TangentSpace I x) ℝ := fun x ↦
    if hx : x ∈ Λ then ⟨S.averagedInner (r ^ 2)⁻¹ N ⟨x, hx⟩,
      (mem_symmetricBilinearMaps ℝ _ ℝ _).2 (S.averagedInner_comm _ N ⟨x, hx⟩)⟩ else 0
  have hσ (x : Λ) : (σ x).val = S.averagedInner (r ^ 2)⁻¹ N x := by simp [σ]
  have hσcont : ContinuousOn (fun x ↦ TotalSpace.mk' (symmetricBilinearMaps ℝ E ℝ)
      (E := fun y : M ↦ symmetricBilinearMaps ℝ (TangentSpace I y) ℝ) x (σ x)) Λ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_totalSpace_symmetricBilinearMaps_of_coe
      (by simpa only [hσ] using S.continuous_averagedInner _ N hΛ hf)
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨g, hg⟩ := exists_continuousRiemannianMetric_extension hΛ σ hσcont
    fun x hx v hv ↦ by rw [hσ ⟨x, hx⟩]; exact S.averagedInner_pos (by positivity) hN0 ⟨x, hx⟩ hv
  have hgA (x : Λ) : g.inner x = S.averagedInner (r ^ 2)⁻¹ N x := (hg x x.property).trans (hσ x)
  refine ⟨g, fun x v hv ↦ ?_, fun x v hv ↦ ?_, fun x v hv w hw ↦ ?_⟩
  · rw [hgA x, hgA ⟨f x, S.mapsTo x.property⟩]
    exact S.sqrt_averagedInner_mfderiv_le hr0 hN hv
  · rw [hgA x, hgA ⟨f.symm x, hf x.property⟩]
    exact S.sqrt_averagedInner_mfderiv_symm_le hf hr0 hN hv
  · rw [hgA x, S.averagedInner_of_mem_stable _ N hv, orbitForm_apply]
    simp [Submodule.projection_apply_of_mem_right _ hw]

end Continuity

end HyperbolicSplitting

/-- **Adapted metrics on hyperbolic sets.** For a hyperbolic splitting of rate `λ` of a hyperbolic
set `Λ` of `f` and every `λ < r < 1`, there is a continuous Riemannian metric `g` on `M` for which
the same subspaces form a hyperbolic splitting with constant `C = 1` and rate `r`, and are
orthogonal. -/
theorem IsHyperbolicSet.exists_hyperbolicSplitting_C_eq_one [FiniteDimensional ℝ E]
    [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}
    (h : IsHyperbolicSet I f Λ) (S : HyperbolicSplitting I f Λ) {r : ℝ} (hr : S.rate < r)
    (hr1 : r < 1) :
    ∃ g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _),
      -- The splitting `T` is read with the norms of `g`.
      (∃ T : @HyperbolicSplitting _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ f Λ,
        @HyperbolicSplitting.C _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ f Λ T = 1 ∧
        @HyperbolicSplitting.rate _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ f Λ T = r ∧
        @HyperbolicSplitting.stable _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ f Λ T = S.stable ∧
        @HyperbolicSplitting.unstable _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ f Λ T =
          S.unstable) ∧
      ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x, g.inner x v w = 0 := by
  have := h.isContinuousRiemannianBundle
  obtain ⟨g, hs, hu, horth⟩ := S.exists_adaptedMetric h.isCompact.isClosed h.mapsTo_symm hr
  exact ⟨g, ⟨S.withAdaptedMetric h.mapsTo_symm g.toRiemannianMetric (S.rate_pos.trans hr) hr1 hs hu,
    rfl, rfl, rfl, rfl⟩, horth⟩

end TauCeti
