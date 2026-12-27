/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation
public import TauCeti.Analysis.Fourier.HaagerupZsido.Basic
public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.Topology.Algebra.Module.LinearPMap.Sylvester
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.HaagerupZsido.Mass
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Bounded
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Reducing
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Rosenblum
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Sylvester.HaagerupZsido
import TauCeti.Analysis.InnerProductSpace.Sylvester.Pairwise
import TauCeti.Analysis.Semigroups.Group.Stone.Basic
import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import TauCeti.Order.Filter.AtTopBot

/-!
# Pairwise `π / 2` bound and solvability for unbounded Sylvester equations

Let `A` on `E` and `B` on `F` be self-adjoint, possibly unbounded, partial linear maps on complex
Hilbert spaces, and let `X, C : F →L[ℂ] E` be bounded operators satisfying the domain-aware
Sylvester equation `A X - X B = C` (`LinearPMap.SylvesterEquation A B X C`).

When `A` is self-adjoint, the domain-aware equation is equivalent to the weak pairing identity
`⟪A x, X y⟫ - ⟪x, X (B y)⟫ = ⟪x, C y⟫` for all `x ∈ dom A` and `y ∈ dom B`
(`IsSelfAdjoint.sylvesterEquation_iff_forall_inner`).

If measurable sets `s, t ⊆ ℝ` satisfy `SpectralSetsSeparated A B s t δ`, cutting down `A` and `B`
to the bounded spectral intervals `s ∩ [-n, n]` and `t ∩ [-n, n]` reduces the estimate to the
bounded pairwise Sylvester bound
(`ContinuousLinearMap.mul_norm_le_pi_div_two_mul_norm_sylvester_apply`).
Passing to the strong limit as `n → ∞` yields the spectral-subspace bound

`δ ‖P_A(s) X P_B(t)‖ ≤ (π / 2) ‖P_A(s) C P_B(t)‖`

(`LinearPMap.SylvesterEquation.mul_norm_spectralPVM_proj_comp_comp_le_pi_div_two_mul_norm`), and
taking `s = t = Set.univ` gives the global bound `δ ‖X‖ ≤ (π / 2) ‖C‖`
(`LinearPMap.SylvesterEquation.mul_norm_le_pi_div_two_mul_norm`).

Under uniform positive separation `δ > 0` between the full spectra, the weak Haagerup–Zsidó
integral `⟪x, X y⟫ = ∫ k(δ t) ⟪e^{-i t A} x, C e^{-i t B} y⟫ dt` defines the unique bounded
solution of `A X - X B = C` (`LinearPMap.existsUnique_sylvesterEquation` and
`LinearPMap.SylvesterEquation.inner_apply_eq_integral_reciprocalKernel`). Integrability of this
weak integrand holds for arbitrary strongly continuous unitary groups `U`, `V` and arbitrary
`δ : ℝ`
(`TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.integrable_reciprocalKernel_mul_inner`).

## References

* A. Seelmann, *Notes on the `sin 2Θ` theorem*, Integral Equations Operator Theory **79** (2014),
  579–597, Theorem 3.1.
* S. Albeverio, K. A. Makarov, A. K. Motovilov, *Graph subspaces and the spectral shift function*,
  Canad. J. Math. **55** (2003), 449–503, Theorem 2.7.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.HaagerupZsido Topology
open scoped InnerProductSpace

namespace LinearPMap

section SelfAdjoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem spectrum_separated_of_toPMap_top_eq_restrict
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {s t s₀ t₀ : Set ℝ} (hs₀ : MeasurableSet s₀) (ht₀ : MeasurableSet t₀)
    (hss : s₀ ⊆ s) (htt : t₀ ⊆ t) {δ : ℝ} (hsep : SpectralSetsSeparated A B s t δ)
    {A₀ : ((A.spectralPVM hA).proj s₀ hs₀).range →L[ℂ] ((A.spectralPVM hA).proj s₀ hs₀).range}
    {B₀ : ((B.spectralPVM hB).proj t₀ ht₀).range →L[ℂ] ((B.spectralPVM hB).proj t₀ ht₀).range}
    (hA₀ : (A₀ : _ →ₗ[ℂ] _).toPMap ⊤ =
      A.restrict (hA.isReducing_range_spectralPVM_proj s₀ hs₀).isInvariant.apply_mem)
    (hB₀ : (B₀ : _ →ₗ[ℂ] _).toPMap ⊤ =
      B.restrict (hB.isReducing_range_spectralPVM_proj t₀ ht₀).isInvariant.apply_mem) :
    ∀ z ∈ _root_.spectrum ℂ A₀, ∀ w ∈ _root_.spectrum ℂ B₀, δ ≤ ‖z - w‖ := by
  intro z hz w hw
  have hz' : z ∈ _root_.closure (A.spectrum ∩ ((↑) : ℝ → ℂ) '' s) := by
    have h1 : z ∈ (A₀.toLinearMap.toPMap ⊤).spectrum := by
      rwa [ContinuousLinearMap.spectrum_toPMap_top]
    rw [hA₀] at h1
    exact closure_mono (Set.inter_subset_inter_right _ (Set.image_mono hss))
      (hA.spectrum_restrict_range_spectralPVM_proj_subset hs₀ h1)
  have hw' : w ∈ _root_.closure (B.spectrum ∩ ((↑) : ℝ → ℂ) '' t) := by
    have h1 : w ∈ (B₀.toLinearMap.toPMap ⊤).spectrum := by
      rwa [ContinuousLinearMap.spectrum_toPMap_top]
    rw [hB₀] at h1
    exact closure_mono (Set.inter_subset_inter_right _ (Set.image_mono htt))
      (hB.spectrum_restrict_range_spectralPVM_proj_subset ht₀ h1)
  exact hsep.le_norm_sub_of_mem_closure hz' hw'

private theorem sylvester_compress_bounded {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {X C : F →L[ℂ] E}
    (hEq : SylvesterEquation A B X C)
    {s₀ t₀ : Set ℝ} (hs₀ : MeasurableSet s₀) (ht₀ : MeasurableSet t₀)
    {A₀ : ((A.spectralPVM hA).proj s₀ hs₀).range →L[ℂ] ((A.spectralPVM hA).proj s₀ hs₀).range}
    {B₀ : ((B.spectralPVM hB).proj t₀ ht₀).range →L[ℂ] ((B.spectralPVM hB).proj t₀ ht₀).range}
    (hA₀_sa : IsSelfAdjoint A₀)
    (hA₀ : (A₀ : _ →ₗ[ℂ] _).toPMap ⊤ =
      A.restrict (hA.isReducing_range_spectralPVM_proj s₀ hs₀).isInvariant.apply_mem)
    (hB₀ : (B₀ : _ →ₗ[ℂ] _).toPMap ⊤ =
      B.restrict (hB.isReducing_range_spectralPVM_proj t₀ ht₀).isInvariant.apply_mem) :
    let U := ((A.spectralPVM hA).proj s₀ hs₀).range
    let V := ((B.spectralPVM hB).proj t₀ ht₀).range
    A₀.sylvester B₀ (U.orthogonalProjectionOnto ∘L X ∘L V.subtypeL) =
      U.orthogonalProjectionOnto ∘L C ∘L V.subtypeL := by
  intro U V
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  have hsym (a b : U) : ⟪A₀ a, b⟫_ℂ = ⟪a, A₀ b⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA₀_sa) a b
  simp only [ContinuousLinearMap.sylvester_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, inner_sub_right]
  rw [← hsym, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← ContinuousLinearMap.coe_coe A₀, coe_apply_of_toPMap_top_eq_restrict hA₀,
    ← ContinuousLinearMap.coe_coe B₀, coe_apply_of_toPMap_top_eq_restrict hB₀]
  exact (hA.sylvesterEquation_iff_forall_inner.1 hEq)
    ⟨u, mem_domain_of_toPMap_top_eq_restrict hA₀ u⟩
    ⟨v, mem_domain_of_toPMap_top_eq_restrict hB₀ v⟩

private theorem mul_norm_proj_inter_Icc_apply_le
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} {X C : F →L[ℂ] E}
    (hEq : SylvesterEquation A B X C) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) {δ : ℝ} (hδ : 0 < δ)
    (hsep : SpectralSetsSeparated A B s t δ) (n : ℕ) (y : F) :
    δ * ‖(A.spectralPVM hA).proj (s ∩ Set.Icc (-(n : ℝ)) n) (hs.inter measurableSet_Icc)
      (X ((B.spectralPVM hB).proj (t ∩ Set.Icc (-(n : ℝ)) n) (ht.inter measurableSet_Icc) y))‖ ≤
      (Real.pi / 2 * ‖(A.spectralPVM hA).proj s hs ∘L C ∘L (B.spectralPVM hB).proj t ht‖) *
        ‖y‖ := by
  have hsn := hs.inter (measurableSet_Icc (a := -(n : ℝ)) (b := n))
  have htn := ht.inter (measurableSet_Icc (a := -(n : ℝ)) (b := n))
  obtain ⟨Aₙ, hAₙ_sa, hAₙ⟩ := hA.exists_isSelfAdjoint_toPMap_top_eq_restrict_range_spectralPVM_proj
    hsn ((Metric.isBounded_Icc _ _).subset Set.inter_subset_right)
  obtain ⟨Bₙ, hBₙ_sa, hBₙ⟩ := hB.exists_isSelfAdjoint_toPMap_top_eq_restrict_range_spectralPVM_proj
    htn ((Metric.isBounded_Icc _ _).subset Set.inter_subset_right)
  set U := ((A.spectralPVM hA).proj (s ∩ Set.Icc (-(n : ℝ)) n) hsn).range
  set V := ((B.spectralPVM hB).proj (t ∩ Set.Icc (-(n : ℝ)) n) htn).range
  set Xₙ : V →L[ℂ] U := U.orthogonalProjectionOnto ∘L X ∘L V.subtypeL
  set Cₙ : V →L[ℂ] U := U.orthogonalProjectionOnto ∘L C ∘L V.subtypeL
  have hbd := ContinuousLinearMap.mul_norm_le_pi_div_two_mul_norm_sylvester_apply hAₙ_sa hBₙ_sa
    (spectrum_separated_of_toPMap_top_eq_restrict hA hB hsn htn
      Set.inter_subset_left Set.inter_subset_left hsep hAₙ hBₙ) Xₙ
  rw [sylvester_compress_bounded hA hB hEq hsn htn hAₙ_sa hAₙ hBₙ] at hbd
  have hCn := (A.spectralPVM hA).norm_orthogonalProjectionOnto_comp_comp_subtypeL_le_of_subset
    (B.spectralPVM hB) C hs ht hsn htn
    Set.inter_subset_left Set.inter_subset_left
  have hproj_y : ‖(A.spectralPVM hA).proj (s ∩ Set.Icc (-(n : ℝ)) n) hsn
      (X ((B.spectralPVM hB).proj (t ∩ Set.Icc (-(n : ℝ)) n) htn y))‖ =
      ‖Xₙ (V.orthogonalProjectionOnto y)‖ := by
    rw [← Submodule.norm_coe, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ProjValMeasure.starProjection_range_proj,
      Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      ProjValMeasure.starProjection_range_proj]
  calc δ * ‖(A.spectralPVM hA).proj (s ∩ Set.Icc (-(n : ℝ)) n) hsn
          (X ((B.spectralPVM hB).proj (t ∩ Set.Icc (-(n : ℝ)) n) htn y))‖
      = δ * ‖Xₙ (V.orthogonalProjectionOnto y)‖ := by rw [hproj_y]
    _ ≤ (δ * ‖Xₙ‖) * ‖V.orthogonalProjectionOnto y‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Xₙ.le_opNorm _) hδ.le
    _ ≤ (Real.pi / 2 * ‖Cₙ‖) * ‖y‖ :=
        mul_le_mul hbd (V.norm_orthogonalProjectionOnto_apply_le y) (norm_nonneg _) (by positivity)
    _ ≤ (Real.pi / 2 * ‖(A.spectralPVM hA).proj s hs ∘L C ∘L (B.spectralPVM hB).proj t ht‖) *
          ‖y‖ := by gcongr

/-- **Spectral-subspace pairwise `π / 2` Sylvester bound.** If `A` and `B` are self-adjoint
partial linear maps on complex Hilbert spaces, `s, t ⊆ ℝ` are measurable with
`SpectralSetsSeparated A B s t δ`, and bounded `X, C` solve `A X - X B = C`, then
`δ ‖P_A(s) X P_B(t)‖ ≤ (π / 2) ‖P_A(s) C P_B(t)‖`. -/
theorem SylvesterEquation.mul_norm_spectralPVM_proj_comp_comp_le_pi_div_two_mul_norm
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} {X C : F →L[ℂ] E}
    (hEq : SylvesterEquation A B X C) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) {δ : ℝ}
    (hsep : SpectralSetsSeparated A B s t δ) :
    δ * ‖(A.spectralPVM hA).proj s hs ∘L X ∘L (B.spectralPVM hB).proj t ht‖ ≤
      Real.pi / 2 * ‖(A.spectralPVM hA).proj s hs ∘L C ∘L (B.spectralPVM hB).proj t ht‖ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ (norm_nonneg _)).trans (by positivity)
  rw [mul_comm, ← le_div_iff₀ hδ]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
  have hmem_iff (u : Set ℝ) (r : ℝ) :
      ∀ᶠ n : ℕ in atTop, r ∈ u ∩ Set.Icc (-(n : ℝ)) n ↔ r ∈ u :=
    (eventually_mem_Icc_neg_nat r).mono fun _ hmem ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hmem⟩⟩
  have hlim := (A.spectralPVM hA).tendsto_proj_comp_apply_of_eventually_mem_iff (B.spectralPVM hB)
    (fun n : ℕ ↦ hs.inter measurableSet_Icc) hs
    (fun n : ℕ ↦ ht.inter measurableSet_Icc) ht X y
    (Eventually.of_forall (hmem_iff s)) (Eventually.of_forall (hmem_iff t))
  exact le_of_tendsto (hlim.norm.const_mul δ)
    (.of_forall fun n ↦ mul_norm_proj_inter_Icc_apply_le hEq hA hB hs ht hδ hsep n y)

/-- **The domain-aware pairwise `π / 2` Sylvester bound** (Seelmann 2014, Theorem 3.1;
Albeverio–Makarov–Motovilov 2003, Theorem 2.7). If `A` and `B` are self-adjoint partial linear
maps on complex Hilbert spaces whose spectra are pairwise separated by `δ`, and bounded `X, C`
satisfy `A X - X B = C` on `dom B` with `X (dom B) ⊆ dom A`, then `δ ‖X‖ ≤ (π / 2) ‖C‖`. -/
theorem SylvesterEquation.mul_norm_le_pi_div_two_mul_norm
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} {X C : F →L[ℂ] E}
    (hEq : SylvesterEquation A B X C) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {δ : ℝ} (hsep : SpectralSetsSeparated A B Set.univ Set.univ δ) :
    δ * ‖X‖ ≤ Real.pi / 2 * ‖C‖ := by
  simpa using hEq.mul_norm_spectralPVM_proj_comp_comp_le_pi_div_two_mul_norm hA hB
    MeasurableSet.univ MeasurableSet.univ hsep

/-! ### Existence, uniqueness, and weak Haagerup–Zsidó integral representation -/

private theorem integrable_weakSylvesterOrbit
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (C : F →L[ℂ] E) (δ : ℝ) (y : F) :
    Integrable fun t : ℝ ↦ reciprocalKernel (δ * t) •
      ((A.spectralPVM hA).integral (BoundedBorelFunction.expSymbol t) ∘L C ∘L
        (B.spectralPVM hB).integral (BoundedBorelFunction.expSymbol (-t))) y := by
  have hcont : Continuous fun t : ℝ ↦
      ((A.spectralPVM hA).integral (BoundedBorelFunction.expSymbol t) ∘L C ∘L
        (B.spectralPVM hB).integral (BoundedBorelFunction.expSymbol (-t))) y := by
    have h := (A.spectralPVM hA).expGroup.continuous_uncurry.comp
      (continuous_id.prodMk (C.continuous.comp
        (((B.spectralPVM hB).expGroup.continuous_orbit y).comp continuous_neg)))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
      ProjValMeasure.expGroup_apply] using h
  refine integrable_reciprocalKernel_mul_smul δ (C := ‖C‖ * ‖y‖) hcont.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ← ProjValMeasure.expGroup_apply]
  calc ‖(A.spectralPVM hA).expGroup t (C ((B.spectralPVM hB).expGroup (-t) y))‖
      = ‖C ((B.spectralPVM hB).expGroup (-t) y)‖ :=
        (A.spectralPVM hA).isUnitary_expGroup.norm_map t _
    _ ≤ ‖C‖ * ‖(B.spectralPVM hB).expGroup (-t) y‖ := C.le_opNorm _
    _ = ‖C‖ * ‖y‖ := by rw [(B.spectralPVM hB).isUnitary_expGroup.norm_map (-t) y]

/-- The bounded operator defined orbitwise by
`X y = ∫ k(δ t) • e^{i t A} (C (e^{-i t B} y)) dt`. -/
private def weakIntegralSylvester
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (C : F →L[ℂ] E) (δ : ℝ) : F →L[ℂ] E :=
  orbitIntegralCLM (fun t : ℝ ↦ reciprocalKernel (δ * t) •
    ((A.spectralPVM hA).integral (BoundedBorelFunction.expSymbol t) ∘L C ∘L
      (B.spectralPVM hB).integral (BoundedBorelFunction.expSymbol (-t))))
    (integrable_weakSylvesterOrbit hA hB C δ)

private theorem inner_weakIntegralSylvester_apply
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (C : F →L[ℂ] E) (δ : ℝ) (x : E) (y : F) :
    ⟪x, weakIntegralSylvester hA hB C δ y⟫_ℂ =
      ∫ t : ℝ, reciprocalKernel (δ * t) *
        ⟪(A.spectralPVM hA).expGroup (-t) x, C ((B.spectralPVM hB).expGroup (-t) y)⟫_ℂ := by
  rw [weakIntegralSylvester, orbitIntegralCLM_apply]
  simp only [_root_.smul_apply]
  rw [← integral_inner (integrable_weakSylvesterOrbit hA hB C δ y) x]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, inner_smul_right]
  rw [← (A.spectralPVM hA).inner_integral_star_left, BoundedBorelFunction.star_expSymbol,
    ← ProjValMeasure.expGroup_apply, ← ProjValMeasure.expGroup_apply]

private theorem inner_boundedIntegral_eq_integral_ofBoundedExp
    {A₀ : E →L[ℂ] E} {B₀ : F →L[ℂ] F} (hA₀ : IsSelfAdjoint A₀) (hB₀ : IsSelfAdjoint B₀)
    (C₀ : F →L[ℂ] E) (δ : ℝ) (u : E) (v : F) :
    ⟪u, (∫ t : ℝ, reciprocalKernel (δ * t) •
      (NormedSpace.exp ((t : ℂ) • (Complex.I • A₀)) ∘L C₀ ∘L
        NormedSpace.exp (-(t : ℂ) • (Complex.I • B₀)))) v⟫_ℂ =
      ∫ t : ℝ, reciprocalKernel (δ * t) *
        ⟪Semigroups.StronglyContinuousGroup.ofBoundedExp A₀ (-t) u,
          C₀ (Semigroups.StronglyContinuousGroup.ofBoundedExp B₀ (-t) v)⟫_ℂ := by
  have hint := ContinuousLinearMap.integrable_reciprocalKernel_smul_exp_comp hA₀ hB₀ C₀ δ
  have hcomm := (((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E v)).integral_comp_comm
    hint).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    at hcomm
  rw [hcomm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, _root_.smul_apply, inner_smul_right]
  congr 1
  have hBexp (w : F) : NormedSpace.exp (-(t : ℂ) • (Complex.I • B₀)) w =
      Semigroups.StronglyContinuousGroup.ofBoundedExp B₀ (-t) w := by
    rw [Semigroups.StronglyContinuousGroup.ofBoundedExp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.ofReal_neg]
  have hAexp (w : E) : NormedSpace.exp ((t : ℂ) • (Complex.I • A₀)) w =
      Semigroups.StronglyContinuousGroup.ofBoundedExp A₀ t w := by
    rw [Semigroups.StronglyContinuousGroup.ofBoundedExp_apply,
      ContinuousLinearMap.coe_restrictScalars']
  rw [hAexp, hBexp]
  have hunit := (Semigroups.StronglyContinuousGroup.isUnitary_ofBoundedExp A₀ hA₀).inner_map_map
    (-t) u (Semigroups.StronglyContinuousGroup.ofBoundedExp A₀ t
      (C₀ (Semigroups.StronglyContinuousGroup.ofBoundedExp B₀ (-t) v)))
  rw [(Semigroups.StronglyContinuousGroup.ofBoundedExp A₀).map_neg_apply_map_apply t] at hunit
  exact hunit.symm

private theorem integral_ofBoundedExp_eq_inner_weakIntegralSylvester
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (C : F →L[ℂ] E) (δ : ℝ)
    {U : Submodule ℂ E} [CompleteSpace U] {V : Submodule ℂ F} [CompleteSpace V]
    {A₀ : U →L[ℂ] U} {B₀ : V →L[ℂ] V}
    (hExpA : ∀ (t : ℝ) (w : U),
      (Semigroups.StronglyContinuousGroup.ofBoundedExp A₀ t w : E) =
        (A.spectralPVM hA).expGroup t (w : E))
    (hExpB : ∀ (t : ℝ) (w : V),
      (Semigroups.StronglyContinuousGroup.ofBoundedExp B₀ t w : F) =
        (B.spectralPVM hB).expGroup t (w : F))
    (u : U) (v : V) :
    ∫ t : ℝ, reciprocalKernel (δ * t) *
      ⟪Semigroups.StronglyContinuousGroup.ofBoundedExp A₀ (-t) u,
        (U.orthogonalProjectionOnto ∘L C ∘L V.subtypeL)
          (Semigroups.StronglyContinuousGroup.ofBoundedExp B₀ (-t) v)⟫_ℂ =
      ⟪(u : E), weakIntegralSylvester hA hB C δ (v : F)⟫_ℂ := by
  rw [inner_weakIntegralSylvester_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hExpA, hExpB]

private theorem weak_sylvester_cutoff
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (C : F →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ)
    (hsep : SpectralSetsSeparated A B Set.univ Set.univ δ)
    (x : A.domain) (y : B.domain) (n : ℕ) :
    let X := weakIntegralSylvester hA hB C δ
    ⟪(A.spectralPVM hA).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc (A x),
      X ((B.spectralPVM hB).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc y)⟫_ℂ -
    ⟪(A.spectralPVM hA).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc x,
      X ((B.spectralPVM hB).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc (B y))⟫_ℂ =
    ⟪(A.spectralPVM hA).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc x,
      C ((B.spectralPVM hB).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc y)⟫_ℂ := by
  intro X
  have hsn := measurableSet_Icc (a := -(n : ℝ)) (b := n)
  set U := ((A.spectralPVM hA).proj (Set.Icc (-(n : ℝ)) n) hsn).range
  set V := ((B.spectralPVM hB).proj (Set.Icc (-(n : ℝ)) n) hsn).range
  obtain ⟨Aₙ, hAₙ_sa, hAₙ⟩ := hA.exists_isSelfAdjoint_toPMap_top_eq_restrict_range_spectralPVM_proj
    hsn (Metric.isBounded_Icc _ _)
  obtain ⟨Bₙ, hBₙ_sa, hBₙ⟩ := hB.exists_isSelfAdjoint_toPMap_top_eq_restrict_range_spectralPVM_proj
    hsn (Metric.isBounded_Icc _ _)
  set Cₙ : V →L[ℂ] U := U.orthogonalProjectionOnto ∘L C ∘L V.subtypeL
  have hsyl := ContinuousLinearMap.sylvester_integral_reciprocalKernel hAₙ_sa hBₙ_sa Cₙ hδ
    (spectrum_separated_of_toPMap_top_eq_restrict hA hB hsn hsn
      (Set.subset_univ _) (Set.subset_univ _) hsep hAₙ hBₙ)
  set xn : U := U.orthogonalProjectionOnto x
  set yn : V := V.orthogonalProjectionOnto y
  have hbridge (u : U) (v : V) :=
    (inner_boundedIntegral_eq_integral_ofBoundedExp hAₙ_sa hBₙ_sa Cₙ δ u v).trans
      (integral_ofBoundedExp_eq_inner_weakIntegralSylvester hA hB C δ
        (hA.coe_ofBoundedExp_eq_expGroup_apply (hA.isReducing_range_spectralPVM_proj _ hsn) hAₙ)
        (hB.coe_ofBoundedExp_eq_expGroup_apply (hB.isReducing_range_spectralPVM_proj _ hsn) hBₙ)
        u v)
  have hsym (a b : U) : ⟪Aₙ a, b⟫_ℂ = ⟪a, Aₙ b⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hAₙ_sa) a b
  have hRA := hA.isReducing_range_spectralPVM_proj (Set.Icc (-(n : ℝ)) n) hsn
  have hRB := hB.isReducing_range_spectralPVM_proj (Set.Icc (-(n : ℝ)) n) hsn
  have hval := congrArg (fun T : V →L[ℂ] U ↦ ⟪xn, T yn⟫_ℂ) hsyl
  rw [ContinuousLinearMap.sylvester_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_sub_right, ← hsym,
    ← ContinuousLinearMap.coe_coe Aₙ,
    hRA.apply_orthogonalProjectionOnto_of_toPMap_top_eq_restrict hAₙ x,
    ← ContinuousLinearMap.coe_coe Bₙ,
    hRB.apply_orthogonalProjectionOnto_of_toPMap_top_eq_restrict hBₙ y,
    hbridge, hbridge] at hval
  simp only [Cₙ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hval
  simpa [xn, yn, U, V, X, Submodule.coe_orthogonalProjectionOnto_apply,
    ProjValMeasure.starProjection_range_proj] using hval

private theorem sylvesterEquation_weakIntegralSylvester
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (C : F →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ)
    (hsep : SpectralSetsSeparated A B Set.univ Set.univ δ) :
    SylvesterEquation A B (weakIntegralSylvester hA hB C δ) C := by
  set X := weakIntegralSylvester hA hB C δ
  refine hA.sylvesterEquation_iff_forall_inner.2 fun x y ↦ ?_
  have hP (z : E) : Tendsto (fun n : ℕ ↦
      (A.spectralPVM hA).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc z) atTop (𝓝 z) :=
    (A.spectralPVM hA).tendsto_proj_apply (fun _ ↦ measurableSet_Icc) z
      (Eventually.of_forall eventually_mem_Icc_neg_nat)
  have hQ (w : F) : Tendsto (fun n : ℕ ↦
      (B.spectralPVM hB).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc w) atTop (𝓝 w) :=
    (B.spectralPVM hB).tendsto_proj_apply (fun _ ↦ measurableSet_Icc) w
      (Eventually.of_forall eventually_mem_Icc_neg_nat)
  have hL := ((hP (A x)).inner (𝕜 := ℂ) ((X.continuous.tendsto _).comp (hQ y))).sub
    ((hP x).inner (𝕜 := ℂ) ((X.continuous.tendsto _).comp (hQ (B y))))
  have hR := (hP x).inner (𝕜 := ℂ) ((C.continuous.tendsto _).comp (hQ y))
  exact tendsto_nhds_unique (hL.congr (weak_sylvester_cutoff hA hB C hδ hsep x y)) hR

/-- **Existence and uniqueness for the domain-aware Sylvester equation.** If `A` and `B` are
self-adjoint partial linear maps on complex Hilbert spaces whose spectra are pairwise separated by
`δ > 0`, then for every bounded `C : F →L[ℂ] E` there is a unique bounded `X : F →L[ℂ] E` solving
`A X - X B = C`. -/
theorem existsUnique_sylvesterEquation {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {δ : ℝ} (hδ : 0 < δ)
    (hsep : SpectralSetsSeparated A B Set.univ Set.univ δ) (C : F →L[ℂ] E) :
    ∃! X : F →L[ℂ] E, SylvesterEquation A B X C := by
  have hdisj : Disjoint A.spectrum B.spectrum := by
    refine Set.disjoint_left.2 fun z hzA hzB ↦ ?_
    obtain ⟨a, rfl⟩ := hA.spectrum_subset_range_ofReal hzA
    obtain ⟨b, hb⟩ := hB.spectrum_subset_range_ofReal hzB
    have hab : a = b := Complex.ofReal_injective hb.symm
    have h := hsep.bound (mem_realSpectrum_iff.2 hzA) trivial
      (mem_realSpectrum_iff.2 (hb ▸ hzB)) trivial
    rw [hab, sub_self, abs_zero] at h
    exact (not_le_of_gt hδ) h
  exact ⟨weakIntegralSylvester hA hB C δ,
    sylvesterEquation_weakIntegralSylvester hA hB C hδ hsep,
    fun Y hY ↦ hY.eq_of_disjoint_spectrum
      (sylvesterEquation_weakIntegralSylvester hA hB C hδ hsep) hA hB hdisj⟩

/-- **Weak Haagerup–Zsidó integral representation.** Let `U` and `V` be the unitary groups with
complex generators `i A` and `i B`, whose spectra are pairwise separated by `δ > 0`. Then every
bounded solution `X` of the domain-aware Sylvester equation `A X - X B = C` satisfies
`⟪x, X y⟫ = ∫ k(δ t) ⟪U(-t) x, C (V(-t) y)⟫ dt`. -/
theorem SylvesterEquation.inner_apply_eq_integral_reciprocalKernel
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} {X C : F →L[ℂ] E}
    (hEq : SylvesterEquation A B X C) {δ : ℝ} (hδ : 0 < δ)
    (hsep : SpectralSetsSeparated A B Set.univ Set.univ δ)
    {U : Semigroups.StronglyContinuousGroup E} (hU : U.IsUnitary)
    (hUA : U.complexGenerator hU = Complex.I • A)
    {V : Semigroups.StronglyContinuousGroup F} (hV : V.IsUnitary)
    (hVB : V.complexGenerator hV = Complex.I • B)
    (x : E) (y : F) :
    ⟪x, X y⟫_ℂ = ∫ t : ℝ, reciprocalKernel (δ * t) *
      ⟪U (-t) x, C (V (-t) y)⟫_ℂ := by
  have hA : IsSelfAdjoint A :=
    (isSelfAdjoint_iff_exists_isUnitary_complexGenerator_eq_I_smul A).2 ⟨U, hU, hUA⟩
  have hB : IsSelfAdjoint B :=
    (isSelfAdjoint_iff_exists_isUnitary_complexGenerator_eq_I_smul B).2 ⟨V, hV, hVB⟩
  have hX : X = weakIntegralSylvester hA hB C δ :=
    (existsUnique_sylvesterEquation hA hB hδ hsep C).unique hEq
      (sylvesterEquation_weakIntegralSylvester hA hB C hδ hsep)
  rw [hX, inner_weakIntegralSylvester_apply,
    hA.eq_expGroup_spectralPVM hU hUA, hB.eq_expGroup_spectralPVM hV hVB]

end SelfAdjoint

end LinearPMap
