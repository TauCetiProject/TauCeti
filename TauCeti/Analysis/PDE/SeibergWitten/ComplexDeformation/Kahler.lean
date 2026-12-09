/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Decomposition
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.Geometry.Manifold.DifferentialForm.Nijenhuis
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Taubes's complex-linear deformation operator on a Kähler surface

On an oriented Riemannian four-manifold with a compatible almost complex structure `J`, Taubes's
complex-linear operator `δ_ω = (δ₀ - J′ δ₀ J₁) / 2`
(`TauCeti.SeibergWitten.complexDeformationOperator`) is the complex-linear part of the
Atiyah–Hitchin–Singer operator `δ₀ a = (-d*a, √2 (da)⁺)`
(`TauCeti.SeibergWitten.asdDeformationOperator`), for `J₁` on one-forms and `J′` on `Ω⁰ × Ω⁺`.
This file shows that on a Kähler surface nothing is lost: `δ₀` is already complex
linear, so `δ_ω = δ₀`, and the complex orientation of `δ_ω` is read on the harmonic forms.

**`δ₀` is complex linear.** Let the Kähler form `ω` be closed and the Nijenhuis tensor `N_J`
vanish. At a point, put `β = da` and `γ = d(J₁ a)` for a one-form `a`.

* The codifferential is `d*a = -⟨ω, d(J₁ a)⟩` when `ω` is closed
  (`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
  `codifferential_eq_neg_innerZeroForm`),
  so `δ₀ a = (⟨ω, γ⟩, √2 β⁺)` and `δ₀ (J₁ a) = (-⟨ω, β⟩, √2 γ⁺)`.
* The `J`-anti-invariant part of `γ` is `-β(J ·, ·)`, up to the Nijenhuis tensor
  (`TauCeti.SmoothAlmostComplexStructure.mextDeriv_covectorComplexStructure_sub_add_eq_nijenhuis`):
  `γ(u, w) - γ(J u, J w) + β(J u, w) + β(u, J w) = (J₁ a)(N_J(u, w))`. When `N_J = 0` this says
  `D_J (2 β + D_J γ) = 0` for the derivation `D_J` of `J` on two-vectors
  (`TauCeti.SeibergWitten.lieMap_two_smul_add_lieMap_mextDeriv_covectorComplexStructure_eq_zero`).
* Under that condition `J′ (⟨ω, γ⟩, √2 β⁺) = (-⟨ω, β⟩, √2 γ⁺)`
  (`TauCeti.SeibergWitten.deformationComplexStructure_inner_kahlerForm_of_lieMap_eq_zero`).

Hence `δ₀ (J₁ a) = J′ (δ₀ a)`
(`TauCeti.SeibergWitten.asdDeformationOperator_covectorComplexStructure`), `δ_ω = δ₀`
(`TauCeti.SeibergWitten.complexDeformationOperator_eq_asdDeformationOperator`) and the homotopy
`δ_t` from `δ₀` to `δ_ω` is constant
(`TauCeti.SeibergWitten.deformationHomotopy_eq_asdDeformationOperator`).

**The harmonic model.** On a closed manifold the formal adjoint of `δ₀` for the Gram inner products
is unique (`TauCeti.SeibergWitten.IsGramFormalAdjoint.unique`), so also `δ_ω* = δ₀*`
(`TauCeti.SeibergWitten.complexDeformationFormalAdjoint_eq_asdDeformationFormalAdjoint`). The kernel
of `δ_ω` is then the space `H¹` of harmonic one-forms and the kernel of `δ_ω*` the space
`H⁰ × H⁺` of harmonic functions and harmonic self-dual two-forms
(`TauCeti.SeibergWitten.ker_complexDeformationOperator_eq_harmonicForms`,
`TauCeti.SeibergWitten.ker_complexDeformationFormalAdjoint_eq_prod_harmonicForms`). These are the
spaces in which the Kähler calibration of the complex orientation of `δ_ω`
(`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul`, in
`TauCeti.SeibergWitten`) reads its frames.

**Parity.** For every compatible `J`, the kernels of `δ_ω` and `δ_ω*` are stable under the complex
structures `J₁` and `J′`, so they have even dimension
(`TauCeti.SeibergWitten.even_finrank_ker_complexDeformationOperator`,
`TauCeti.SeibergWitten.even_finrank_ker_complexDeformationFormalAdjoint`), as the calibration's
rank hypotheses require. On a closed Kähler surface this gives the classical parities of its Betti
numbers: `b₁` is even
(`TauCeti.SeibergWitten.even_finrank_deRhamCohomology_one_of_nijenhuis_eq_zero`) and, on a
connected one, `b₂⁺` is odd
(`TauCeti.SeibergWitten.`
`odd_finrank_comap_subtype_selfDualForms_harmonicForms_of_nijenhuis_eq_zero`).

## Main results

* `TauCeti.SeibergWitten.asdDeformationOperator_covectorComplexStructure`,
  `TauCeti.SeibergWitten.isComplexLinearMap_asdDeformationOperator`: `δ₀` is complex linear on a
  Kähler surface.
* `TauCeti.SeibergWitten.complexDeformationOperator_eq_asdDeformationOperator`: `δ_ω = δ₀`.
* `TauCeti.SeibergWitten.complexDeformationFormalAdjoint_eq_asdDeformationFormalAdjoint`:
  `δ_ω* = δ₀*` on a closed Kähler surface.
* `TauCeti.SeibergWitten.ker_complexDeformationOperator_eq_harmonicForms`,
  `TauCeti.SeibergWitten.finrank_ker_complexDeformationOperator`,
  `TauCeti.SeibergWitten.ker_complexDeformationFormalAdjoint_eq_prod_harmonicForms`: the kernels of
  `δ_ω` and `δ_ω*` are `H¹` and `H⁰ × H⁺`.
* `TauCeti.SeibergWitten.even_finrank_ker_complexDeformationOperator`,
  `TauCeti.SeibergWitten.even_finrank_ker_complexDeformationFormalAdjoint`: the kernels of `δ_ω` and
  `δ_ω*` have even dimension.
* `TauCeti.SeibergWitten.even_finrank_deRhamCohomology_one_of_nijenhuis_eq_zero`,
  `TauCeti.SeibergWitten.`
  `odd_finrank_comap_subtype_selfDualForms_harmonicForms_of_nijenhuis_eq_zero`: on a closed Kähler
  surface `b₁` is even and, if it is connected, `b₂⁺` is odd.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.6: on a Kähler surface the deformation complex is the Dolbeault complex, and the
  orientation of its determinant line.
* W. Barth, K. Hulek, C. Peters and A. Van de Ven, *Compact Complex Surfaces*, 2nd ed., Springer,
  2004, Theorem IV.2.7: `b₁` is even and `b₂⁺ = 2 p_g + 1` on a compact Kähler surface.
-/

public section

open Bundle LinearMap Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-! ### `δ₀` is complex linear on a Kähler surface -/

section Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {o : Manifold.Orientation I M (Fin (2 + 2))} {J : SmoothAlmostComplexStructure I M}

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The first jets of `a` and `J₁ a` at an integrable point.** If the Nijenhuis tensor of a
fibrewise orthogonal `J` vanishes, then at every point the two-vectors `β = da` and
`γ = d(J₁ a)` of a smooth one-form `a` satisfy `D_J (2 β + D_J γ) = 0`, where `D_J` is the
derivation of `J` on two-vectors: this is
`γ(u, w) - γ(J u, J w) + β(J u, w) + β(u, J w) = 0`. -/
theorem lieMap_two_smul_add_lieMap_mextDeriv_covectorComplexStructure_eq_zero
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (hN : J.nijenhuis = 0)
    (a : SmoothForm I M ℝ 1) (x : M) :
    (letI : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
     lieMap 2 (J.almostComplexStructureAt x).toLinearMap
      ((2 : ℝ) • (alternatingFormEquiv (TangentSpace I x) 2).symm ((mextDerivₗ I 1 a).val x) +
        lieMap 2 (J.almostComplexStructureAt x).toLinearMap
          ((alternatingFormEquiv (TangentSpace I x) 2).symm
            ((mextDerivₗ I 1 (J.covectorComplexStructure a)).val x)))) = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  set K := J.almostComplexStructureAt x
  have hJ' : ∀ u w : TangentSpace I x, ⟪K u, K w⟫ = ⟪u, w⟫ := by
    simpa only [K, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJ x
  have hskew := AlmostComplexStructure.inner_apply_left hJ'
  have hK (u : TangentSpace I x) : K u = J x u :=
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply J x u
  have hKK (u : TangentSpace I x) : K (K u) = -u := K.apply_apply u
  have hneg₀ (u w : TangentSpace I x) : ιMulti ℝ 2 ![-u, w] = -ιMulti ℝ 2 ![u, w] := by
    rw [← neg_one_smul ℝ u, ιMulti_two_smul_left]
    module
  have hneg₁ (u w : TangentSpace I x) : ιMulti ℝ 2 ![u, -w] = -ιMulti ℝ 2 ![u, w] := by
    rw [← neg_one_smul ℝ w, ιMulti_two_smul_right]
    module
  have hnij := J.mextDeriv_covectorComplexStructure_sub_add_eq_nijenhuis a x
  rw [hN] at hnij
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  -- Move `D_J` across the inner product twice and read the two-vectors as forms.
  rw [inner_lieMap_left hskew, lieMap_two_apply_ιMulti, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_left, inner_lieMap_left hskew,
    inner_lieMap_left hskew, lieMap_two_apply_ιMulti, lieMap_two_apply_ιMulti, hKK, hKK, hneg₀,
    hneg₁]
  simp only [inner_add_right, inner_neg_right, inner_alternatingFormEquiv_symm_ιMulti,
    mextDerivₗ_apply, hK, inner_zero_left]
  have h := hnij u w
  have h0 (φ : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) : φ ![0] = 0 :=
    φ.map_coord_zero (m := ![0]) (0 : Fin 1) rfl
  simp only [Pi.zero_apply, _root_.zero_apply, h0] at h
  linear_combination (-2 : ℝ) * h

variable (hJo : J.IsCompatibleOrientation o)
  (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0)
include hω

/-- **The values of `δ₀ a` at a point**, when the Kähler form is closed: `δ₀ a` is
`(⟨ω, γ⟩, √2 β⁺)` with `β = da` and `γ = d(J₁ a)` read as two-vectors and `β⁺ = (β + ⋆β) / 2`. -/
private theorem asdDeformationOperator_apply_eq (a : SmoothForm I M ℝ 1) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     ((asdDeformationOperator o a).1.val x 0,
      (alternatingFormEquiv (TangentSpace I x) 2).symm
        (((asdDeformationOperator o a).2 : SmoothForm I M ℝ 2).val x))) =
      (letI := o.fact_finrank_tangentSpace x
       (⟪(J.almostComplexStructureAt x).kahlerForm,
          (alternatingFormEquiv (TangentSpace I x) 2).symm
            ((mextDerivₗ I 1 (J.covectorComplexStructure a)).val x)⟫,
        √2 • (2⁻¹ : ℝ) • ((alternatingFormEquiv (TangentSpace I x) 2).symm
            ((mextDerivₗ I 1 a).val x) +
          (o.orientationAt x).hodgeStar (o.fact_finrank_tangentSpace x).out.symm
            ((alternatingFormEquiv (TangentSpace I x) 2).symm ((mextDerivₗ I 1 a).val x))))) := by
  let _ := o.fact_finrank_tangentSpace x
  refine Prod.ext ?_ ?_
  · rw [asdDeformationOperator_apply_fst, hJo.codifferential_eq_neg_innerZeroForm hω, neg_neg,
      SmoothForm.innerZeroForm_apply, alternatingFormInner_apply,
      SmoothAlmostComplexStructure.alternatingFormEquiv_symm_kahlerTwoForm]
  · rw [coe_asdDeformationOperator_apply_snd, Submodule.coe_smul, Pi.smul_apply, map_smul,
      SmoothForm.alternatingFormEquiv_symm_selfDualPart]

/-- **`δ₀` is complex linear on a Kähler surface.** On an oriented Riemannian four-manifold with a
compatible almost complex structure `J` whose Kähler form is closed and whose Nijenhuis tensor
vanishes, `δ₀ (J₁ a) = J′ (δ₀ a)` for every smooth one-form `a`. -/
theorem asdDeformationOperator_covectorComplexStructure (hN : J.nijenhuis = 0)
    (a : SmoothForm I M ℝ 1) :
    asdDeformationOperator o (J.covectorComplexStructure a) =
      deformationTargetComplexStructure o J hJo (asdDeformationOperator o a) := by
  -- Compare the values at every point, where `J′` acts as `deformationComplexStructure`.
  suffices h : ∀ x : M,
      (letI := o.fact_finrank_tangentSpace x
       ((asdDeformationOperator o (J.covectorComplexStructure a)).1.val x 0,
        (alternatingFormEquiv (TangentSpace I x) 2).symm
          (((asdDeformationOperator o (J.covectorComplexStructure a)).2 :
            SmoothForm I M ℝ 2).val x))) =
        (letI := o.fact_finrank_tangentSpace x
         ((deformationTargetComplexStructure o J hJo (asdDeformationOperator o a)).1.val x 0,
          (alternatingFormEquiv (TangentSpace I x) 2).symm
            (((deformationTargetComplexStructure o J hJo (asdDeformationOperator o a)).2 :
              SmoothForm I M ℝ 2).val x))) by
    refine Prod.ext (Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦ ?_)
      (Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_)
    · rw [Subsingleton.elim u 0]
      exact (Prod.mk.inj (h x)).1
    · let _ := o.fact_finrank_tangentSpace x
      exact (alternatingFormEquiv (TangentSpace I x) 2).symm.injective (Prod.mk.inj (h x)).2
  intro x
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  have hJJa : J.covectorComplexStructure (J.covectorComplexStructure a) = -a :=
    AlmostComplexStructure.apply_apply _ a
  rw [deformationTargetComplexStructure_apply_eq, asdDeformationOperator_apply_eq hJo hω,
    asdDeformationOperator_apply_eq hJo hω, hJJa, map_neg, Submodule.coe_neg, Pi.neg_apply,
    map_neg, inner_neg_right]
  exact (deformationComplexStructure_inner_kahlerForm_of_lieMap_eq_zero
    (o.fact_finrank_tangentSpace x).out.symm he h₀ h₂
    (lieMap_two_smul_add_lieMap_mextDeriv_covectorComplexStructure_eq_zero
      hJo.inner_apply_apply hN a x)).symm

/-- **`δ₀` is complex linear on a Kähler surface**, for `J₁` on one-forms and `J′` on
`Ω⁰ × Ω⁺`. -/
theorem isComplexLinearMap_asdDeformationOperator (hN : J.nijenhuis = 0) :
    IsComplexLinearMap J.covectorComplexStructure (deformationTargetComplexStructure o J hJo)
      (asdDeformationOperator o) :=
  (isComplexLinearMap_iff_apply _ _ _).2 (asdDeformationOperator_covectorComplexStructure hJo hω hN)

/-- **Taubes's operator is the Atiyah–Hitchin–Singer operator on a Kähler surface**: `δ_ω = δ₀`
when the Kähler form is closed and the Nijenhuis tensor vanishes, since `δ₀` is its own
complex-linear part. -/
theorem complexDeformationOperator_eq_asdDeformationOperator (hN : J.nijenhuis = 0) :
    complexDeformationOperator o J hJo = asdDeformationOperator o := by
  refine LinearMap.ext fun a ↦ ?_
  rw [complexDeformationOperator_apply, asdDeformationOperator_covectorComplexStructure hJo hω hN,
    AlmostComplexStructure.apply_apply]
  module

/-- **The homotopy from `δ₀` to `δ_ω` is constant on a Kähler surface**: `δ_t = δ₀` for every
`t`. -/
theorem deformationHomotopy_eq_asdDeformationOperator (hN : J.nijenhuis = 0) (t : ℝ) :
    deformationHomotopy o J hJo t = asdDeformationOperator o := by
  refine LinearMap.ext fun a ↦ ?_
  simp [deformationHomotopy_eq_add_smul_sub,
    complexDeformationOperator_eq_asdDeformationOperator hJo hω hN]

end Operator

/-! ### The kernels of `δ_ω` and `δ_ω*` have even dimension -/

section Parity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
  (hJo : J.IsCompatibleOrientation o)

/-- **The kernel of `δ_ω` has even dimension**: it is stable under the complex structure `J₁`
of one-forms, since `δ_ω` is complex linear. -/
theorem even_finrank_ker_complexDeformationOperator :
    Even (finrank ℝ (ker (complexDeformationOperator o J hJo))) :=
  (J.covectorComplexStructure.restrict _ fun _ hx ↦
    (isComplexLinearMap_complexDeformationOperator o J hJo).apply_apply_eq_zero_of_apply_eq_zero
      hx).even_finrank_real

/-- **The kernel of `δ_ω*` has even dimension**: it is stable under the complex structure `J′`
of `Ω⁰ × Ω⁺`, since `δ_ω*` is complex linear. -/
theorem even_finrank_ker_complexDeformationFormalAdjoint :
    Even (finrank ℝ (ker (complexDeformationFormalAdjoint o J hJo))) :=
  ((deformationTargetComplexStructure o J hJo).restrict _ fun _ hp ↦
    (isComplexLinearMap_complexDeformationFormalAdjoint o J
      hJo).apply_apply_eq_zero_of_apply_eq_zero hp).even_finrank_real

end Parity

/-! ### The harmonic model on a closed Kähler surface -/

section ClosedManifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2))}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M}
  (hJo : J.IsCompatibleOrientation o)
  (hω : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0)
  (hN : J.nijenhuis = 0)
include hω hN

/-- **`δ_ω* = δ₀*` on a closed Kähler surface.** Both are formal adjoints of `δ_ω = δ₀` for the
Gram inner products of forms, and such an adjoint is unique. -/
theorem complexDeformationFormalAdjoint_eq_asdDeformationFormalAdjoint :
    complexDeformationFormalAdjoint o J hJo = asdDeformationFormalAdjoint o := by
  have h := isGramFormalAdjoint_deformationHomotopyFormalAdjoint o J hJo 1
  rw [deformationHomotopy_one, deformationHomotopyFormalAdjoint_one,
    complexDeformationOperator_eq_asdDeformationOperator hJo hω hN] at h
  exact h.unique (isGramFormalAdjoint_iff.2
    (integralTopForm_inner_asdDeformationOperator_eq_inner_asdDeformationFormalAdjoint o))

/-- **The kernel of `δ_ω` is `H¹` on a closed Kähler surface**: the closed and coclosed
one-forms. -/
theorem ker_complexDeformationOperator_eq_harmonicForms :
    ker (complexDeformationOperator o J hJo) =
      harmonicForms o (show 0 + 1 + 3 = 2 + 2 from rfl) := by
  rw [complexDeformationOperator_eq_asdDeformationOperator hJo hω hN,
    ker_asdDeformationOperator_eq_harmonicForms]

/-- **The kernel of `δ_ω` has dimension `b₁` on a closed Kähler surface.** -/
theorem finrank_ker_complexDeformationOperator :
    finrank ℝ (ker (complexDeformationOperator o J hJo)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) := by
  rw [complexDeformationOperator_eq_asdDeformationOperator hJo hω hN,
    finrank_ker_asdDeformationOperator]

/-- **The kernel of `δ_ω*` is `H⁰ × H⁺` on a closed Kähler surface**: the pairs of a harmonic
function and a harmonic self-dual two-form. -/
theorem ker_complexDeformationFormalAdjoint_eq_prod_harmonicForms :
    ker (complexDeformationFormalAdjoint o J hJo) =
      (harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)).prod
        ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [complexDeformationFormalAdjoint_eq_asdDeformationFormalAdjoint hJo hω hN,
    ker_asdDeformationFormalAdjoint_eq_prod_harmonicForms]

/-- **The first Betti number of a closed Kähler surface is even.** -/
theorem even_finrank_deRhamCohomology_one_of_nijenhuis_eq_zero :
    Even (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1)) := by
  rw [← finrank_ker_complexDeformationOperator hJo hω hN]
  exact even_finrank_ker_complexDeformationOperator o J hJo

/-- **`b₀ + b₂⁺` is even on a closed Kähler surface**: `H⁰ × H⁺` is the kernel of `δ_ω*`, which
is complex. -/
theorem even_finrank_deRhamCohomology_zero_add_finrank_harmonicForms_of_nijenhuis_eq_zero :
    Even (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) +
      finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
        (SmoothForm.selfDualForms o).subtype)) := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have : FiniteDimensional ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
      (SmoothForm.selfDualForms o).subtype) :=
    finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  have h := even_finrank_ker_complexDeformationFormalAdjoint o J hJo
  rwa [ker_complexDeformationFormalAdjoint_eq_prod_harmonicForms hJo hω hN,
    (Submodule.prodEquiv _ _).finrank_eq, finrank_prod,
    (harmonicFormsEquivDeRhamCohomology o _).finrank_eq] at h

/-- **`b₂⁺` is odd on a connected closed Kähler surface**: the harmonic self-dual two-forms have
odd dimension, since `b₀ = 1`. -/
theorem odd_finrank_comap_subtype_selfDualForms_harmonicForms_of_nijenhuis_eq_zero
    [ConnectedSpace M] :
    Odd (finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
      (SmoothForm.selfDualForms o).subtype)) := by
  have h :=
    even_finrank_deRhamCohomology_zero_add_finrank_harmonicForms_of_nijenhuis_eq_zero
      hJo hω hN
  rw [finrank_deRhamCohomology_zero (I := 𝓘(ℝ, CoordinateSpace n)) M, add_comm] at h
  exact Nat.not_even_iff_odd.1 (Nat.even_add_one.1 h)

end ClosedManifold

end TauCeti.SeibergWitten
