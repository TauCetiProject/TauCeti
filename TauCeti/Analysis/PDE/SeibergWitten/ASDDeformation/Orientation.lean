/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Basic
public import TauCeti.LinearAlgebra.Determinant.Complement
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The target rescaling preserves the harmonic orientation of the deformation operator

On an oriented Riemannian four-manifold, Taubes's normalized deformation operator
`δ₀ a = (-d*a, √2 (da)⁺)` and the Seiberg–Witten abelian deformation operator
`T a = (-2 d*a, (da)⁺)` differ by the positive diagonal rescaling `R (g, η) = (2 g, (√2 / 2) η)` of
their common target `Ω⁰ ⊕ Ω⁺`: `R ∘ δ₀ = T`
(`TauCeti.SeibergWitten.deformationTargetRescale_comp_asdDeformationOperator`). Transport along this
square identifies their determinant lines (`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`).
This file compares that transport with the harmonic model through which a homology orientation
orients these determinant lines.

Let `H₀ ⊆ Ω⁰` and `Hplus ⊆ Ω⁺` be finite-dimensional subspaces such that `H₀ ⊕ Hplus` is a
complement of the range of `δ₀`. On a closed manifold the expected complement is the kernel of the
formal adjoint `δ₀*`, that is the closed functions and the closed self-dual forms, which represent
`H⁰ ⊕ H⁺` (`TauCeti.SeibergWitten.ker_asdDeformationFormalAdjoint` identifies this kernel). Its
complementarity to the range of `δ₀`, the Hodge decomposition, holds on closed manifolds modelled
on `ℝⁿ` (`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`); the
theorems below take complementarity as the hypothesis `hH`, so they apply to every such
complement. Since `R` preserves `H₀ ⊕ Hplus`
(`TauCeti.SeibergWitten.map_deformationTargetRescale_prod`), the same space is a complement
of the range of `T`, which is the image of the range of `δ₀` under `R`
(`TauCeti.SeibergWitten.range_abelianDeformationOperator_eq_map_range_asdDeformationOperator`,
`TauCeti.SeibergWitten.isCompl_range_abelianDeformationOperator_iff`), and the kernels agree
(`TauCeti.SeibergWitten.ker_abelianDeformationOperator_eq_ker_asdDeformationOperator`). So both
determinant lines are identified with `det (ker δ₀) ⊗ (det (H₀ ⊕ Hplus))^*`, kernel factor first
(`LinearMap.detLineEquivOfIsCompl`). In these identifications the transport is multiplication by
the positive number

`det (R⁻¹ |_(H₀ ⊕ Hplus)) = 2⁻¹ ^ dim H₀ * √2 ^ dim Hplus`

(`TauCeti.SeibergWitten.detLineEquivOfIsCompl_asdDeformationDetLineEquiv`). Hence the orientation of
the determinant line of `δ₀` given by orientations of its kernel and of `H₀ ⊕ Hplus` is carried to
the orientation of the determinant line of `T` given by the same orientations
(`TauCeti.SeibergWitten.sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv`): the rescaling
from `δ₀` to `T` does not change the comparison of the canonical orientation with the homology
orientation.

## Main results

* `TauCeti.SeibergWitten.range_abelianDeformationOperator_eq_map_range_asdDeformationOperator` and
  `TauCeti.SeibergWitten.ker_abelianDeformationOperator_eq_ker_asdDeformationOperator`: the range
  of `T` is the image of the range of `δ₀` under `R`, and the kernels of `T` and `δ₀` agree.
* `TauCeti.SeibergWitten.isCompl_range_abelianDeformationOperator_iff`: a product `H₀ ⊕ Hplus`
  complements the range of `T` exactly when it complements the range of `δ₀`.
* `TauCeti.SeibergWitten.detLineEquivOfIsCompl_asdDeformationDetLineEquiv`: read through a
  complement `H₀ ⊕ Hplus`, the transport of determinant lines from `δ₀` to `T` is multiplication by
  `2⁻¹ ^ dim H₀ * √2 ^ dim Hplus`.
* `TauCeti.SeibergWitten.sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv`,
  `TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_map_asdDeformationDetLineEquiv`: it preserves
  the orientations induced by the kernel and the complement.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the normalized deformation operator and its canonical orientation.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 and §7.1.6: the abelian deformation complex and orientations through harmonic forms.
-/

public section

noncomputable section

open Bundle LinearMap Module Real
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))
  {H₀ : Submodule ℝ (SmoothForm I M ℝ 0)}
  {Hplus : Submodule ℝ (SmoothForm.selfDualForms (I := I) (M := M) o)}

/-- The target rescaling `(g, η) ↦ (2 g, (√2 / 2) η)` preserves every product `H₀ ⊕ Hplus` of a
space of functions and a space of self-dual forms. -/
theorem map_deformationTargetRescale_prod :
    (H₀.prod Hplus).map (deformationTargetRescale o).toLinearMap = H₀.prod Hplus := by
  ext p
  have hsnd : ((deformationTargetRescale o).symm p).2 = √2 • p.2 :=
    Subtype.ext (coe_deformationTargetRescale_symm_apply_snd o p)
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, Submodule.mem_prod,
    LinearEquiv.coe_toLinearMap, deformationTargetRescale_symm_apply_fst, hsnd,
    Submodule.smul_mem_iff _ (inv_ne_zero (two_ne_zero' ℝ)),
    Submodule.smul_mem_iff _ (Real.sqrt_ne_zero'.2 two_pos)]

/-- The range of `T = R ∘ δ₀` is the image of the range of `δ₀` under the target rescaling `R`. -/
theorem range_abelianDeformationOperator_eq_map_range_asdDeformationOperator :
    range (abelianDeformationOperator o) =
      (range (asdDeformationOperator o)).map (deformationTargetRescale o).toLinearMap := by
  rw [← deformationTargetRescale_comp_asdDeformationOperator, range_comp]

/-- A subspace `H₀ ⊕ Hplus` of `Ω⁰ ⊕ Ω⁺` complements the range of `T = (-2 d*, d⁺)` exactly when it
complements the range of `δ₀ = (-d*, √2 d⁺)`, since the rescaling carrying `δ₀` to `T` preserves
it. -/
theorem isCompl_range_abelianDeformationOperator_iff :
    IsCompl (range (abelianDeformationOperator o)) (H₀.prod Hplus) ↔
      IsCompl (range (asdDeformationOperator o)) (H₀.prod Hplus) := by
  conv_lhs =>
    rw [range_abelianDeformationOperator_eq_map_range_asdDeformationOperator,
      ← map_deformationTargetRescale_prod o]
  exact (Submodule.orderIsoMapComap (deformationTargetRescale o)).isCompl_iff.symm

/-- The kernels of `δ₀ = (-d*, √2 d⁺)` and of `T = (-2 d*, d⁺)` agree, on every oriented
Riemannian four-manifold. -/
theorem ker_abelianDeformationOperator_eq_ker_asdDeformationOperator :
    ker (abelianDeformationOperator o) = ker (asdDeformationOperator o) := by
  rw [← deformationTargetRescale_comp_asdDeformationOperator, LinearEquiv.ker_comp]

/-- The determinant lines of the kernels of `δ₀ = (-d*, √2 d⁺)` and of `T = (-2 d*, d⁺)`, identified
along their equality
(`TauCeti.SeibergWitten.ker_abelianDeformationOperator_eq_ker_asdDeformationOperator`). -/
def asdDeformationKerDetLineEquiv :
    TauCeti.detLine ℝ (ker (asdDeformationOperator o)) ≃ₗ[ℝ]
      TauCeti.detLine ℝ (ker (abelianDeformationOperator o)) :=
  LinearEquiv.detLineCongr
    (LinearEquiv.ofEq _ _ (ker_abelianDeformationOperator_eq_ker_asdDeformationOperator o).symm)

/-- Unfolding `asdDeformationKerDetLineEquiv` as determinant-line transport along the equality of
the kernels of `δ₀` and `T`. -/
theorem asdDeformationKerDetLineEquiv_def :
    asdDeformationKerDetLineEquiv o =
      (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
          (ker_abelianDeformationOperator_eq_ker_asdDeformationOperator o).symm) :
        TauCeti.detLine ℝ (ker (asdDeformationOperator o)) ≃ₗ[ℝ]
          TauCeti.detLine ℝ (ker (abelianDeformationOperator o))) :=
  (rfl)

/-- The inverse of the target rescaling acts on `H₀ ⊕ Hplus` with determinant
`2⁻¹ ^ dim H₀ * √2 ^ dim Hplus`. -/
private theorem det_ofSubmodules_deformationTargetRescale_symm [FiniteDimensional ℝ H₀]
    [FiniteDimensional ℝ Hplus] :
    LinearMap.det (A := ℝ) (M := H₀.prod Hplus) ((deformationTargetRescale o).ofSubmodules _ _
        (map_deformationTargetRescale_prod (H₀ := H₀) (Hplus := Hplus) o)).symm.toLinearMap =
      (2⁻¹ : ℝ) ^ finrank ℝ H₀ * √2 ^ finrank ℝ Hplus := by
  have : Module.Free ℝ H₀ := Module.Free.of_divisionRing ℝ H₀
  have : Module.Free ℝ Hplus := Module.Free.of_divisionRing ℝ Hplus
  refine LinearMap.det_eq_pow_mul_pow_of_coe_apply_eq _ _ _ fun x ↦ Prod.ext ?_ (Subtype.ext ?_)
  · exact deformationTargetRescale_symm_apply_fst o _
  · exact coe_deformationTargetRescale_symm_apply_snd o _

/-- **The target rescaling in the harmonic model.** Let `H₀ ⊕ Hplus` be a finite-dimensional
complement of the range of `δ₀ = (-d*, √2 d⁺)`, such as the harmonic functions and harmonic
self-dual forms on a closed manifold
(`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`). Identify the
determinant lines of `δ₀` and of `T = (-2 d*, d⁺)` with `det (ker δ₀) ⊗ (det (H₀ ⊕ Hplus))^*`
through this complement, using `ker T = ker δ₀`. Then the transport of determinant lines along the
rescaling `(g, η) ↦ (2 g, (√2 / 2) η)` is multiplication by `2⁻¹ ^ dim H₀ * √2 ^ dim Hplus`. -/
theorem detLineEquivOfIsCompl_asdDeformationDetLineEquiv [FiniteDimensional ℝ H₀]
    [FiniteDimensional ℝ Hplus] (hH : IsCompl (range (asdDeformationOperator o)) (H₀.prod Hplus))
    (z : (asdDeformationOperator o).detLine) :
    detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2 hH)
        (asdDeformationDetLineEquiv o z) =
      ((2⁻¹ : ℝ) ^ finrank ℝ H₀ * √2 ^ finrank ℝ Hplus) •
        (asdDeformationKerDetLineEquiv o).rTensor _ (detLineEquivOfIsCompl hH z) := by
  have : Module.Free ℝ (H₀.prod Hplus) := Module.Free.of_divisionRing ℝ (H₀.prod Hplus)
  rw [asdDeformationDetLineEquiv_def, ← det_ofSubmodules_deformationTargetRescale_symm]
  exact detLineEquivOfIsCompl_detLineCongr_of_map_eq_self (LinearEquiv.refl ℝ _) _ hH _
    (map_deformationTargetRescale_prod o) z

/-- **The target rescaling preserves the harmonic orientation.** Read through a finite-dimensional
complement `H₀ ⊕ Hplus` of the range of `δ₀`, the transport of determinant lines from `δ₀` to
`T = (-2 d*, d⁺)` is a positive multiple of the identity on
`det (ker δ₀) ⊗ (det (H₀ ⊕ Hplus))^*`. So it carries the orientation of the determinant line of
`δ₀` given by orientations of `ker δ₀` and of `H₀ ⊕ Hplus` to the orientation of the determinant
line of `T` given by the same orientations. -/
theorem sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv [FiniteDimensional ℝ H₀]
    [FiniteDimensional ℝ Hplus] (hH : IsCompl (range (asdDeformationOperator o)) (H₀.prod Hplus))
    (z : (asdDeformationOperator o).detLine) :
    SameRay ℝ
      (detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2 hH)
        (asdDeformationDetLineEquiv o z))
      ((asdDeformationKerDetLineEquiv o).rTensor _ (detLineEquivOfIsCompl hH z)) := by
  rw [detLineEquivOfIsCompl_asdDeformationDetLineEquiv]
  exact SameRay.sameRay_pos_smul_left _ (by positivity)

/-- **The target rescaling preserves the harmonic orientation**, for orientations: read through a
finite-dimensional complement `H₀ ⊕ Hplus` of the range of `δ₀`, an orientation of the determinant
line of `δ₀` and its transport to `T = (-2 d*, d⁺)` are the same orientation of
`det (ker δ₀) ⊗ (det (H₀ ⊕ Hplus))^*`, up to the identification of the kernels of `δ₀` and `T`. -/
theorem map_detLineEquivOfIsCompl_map_asdDeformationDetLineEquiv [FiniteDimensional ℝ H₀]
    [FiniteDimensional ℝ Hplus] (hH : IsCompl (range (asdDeformationOperator o)) (H₀.prod Hplus))
    (x : Module.Ray ℝ (asdDeformationOperator o).detLine) :
    Module.Ray.map (detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2 hH))
        (Module.Ray.map (asdDeformationDetLineEquiv o) x) =
      Module.Ray.map ((asdDeformationKerDetLineEquiv o).rTensor _)
        (Module.Ray.map (detLineEquivOfIsCompl hH) x) := by
  induction x using Module.Ray.ind with
  | h z hz =>
    simp only [Module.Ray.map_apply]
    exact (ray_eq_iff _ _).2 (sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv o hH z)

end TauCeti.SeibergWitten
