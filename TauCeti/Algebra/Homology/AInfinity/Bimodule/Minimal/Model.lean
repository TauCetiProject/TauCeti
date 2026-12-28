/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Minimal.Basic
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Transfer
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Basic

/-!
# The minimal model of an A-infinity bimodule

Let `M` be an `(A, B)` `A∞` bimodule such that the image and the cohomology of `m₁` are projective,
for instance any bimodule over a field.  Then `(M, m₁)` contracts onto its cohomology
`H = ker m₁ ⧸ im m₁` with zero differential, by a special contraction whose inclusion and
projection have degree zero and whose homotopy has degree `-1`
(`TauCeti.InternalGrading.homologyContraction`).  Homological transfer of bimodules
(`TauCeti.AInfinityBimodule.transfer`) along this contraction puts an `(A, B)` `A∞` bimodule
structure on `H`, over the same algebras `A` and `B`: the **minimal model**
`TauCeti.AInfinityBimodule.minimalModel`.  Its unary operation vanishes, so it is minimal
(`TauCeti.AInfinityBimodule.IsMinimal`), and it comes with two
quasi-isomorphisms of bimodules, `TauCeti.AInfinityBimodule.minimalModelInclusion` from the
minimal model to `M` and `TauCeti.AInfinityBimodule.minimalModelProjection` from `M` to the minimal
model, the second a left inverse of the first.  The inclusion chooses a cycle representing each
cohomology class and the projection sends a cycle to its class, so both induce the identity on
cohomology, under the identification of the cohomology of the minimal model with the minimal
model itself.

This is the bimodule version of Kadeishvili's theorem: over a field, every `A∞` bimodule is
quasi-isomorphic, in both directions, to a minimal one on its cohomology.  The higher operations
`b_{i,j}` of the minimal model are transferred from those of `M`.  A quasi-isomorphism from a
minimal bimodule to `M`, followed by the projection onto the minimal model, has bijective linear
part, and so does the inclusion of the minimal model followed by a quasi-isomorphism from `M` to a
minimal bimodule.

## Main definitions

* `TauCeti.AInfinityBimodule.minimalModel`: the transferred bimodule structure on the cohomology of
  the unary operation.
* `TauCeti.AInfinityBimodule.minimalModelInclusion`: the quasi-isomorphism from the minimal model
  to the bimodule.
* `TauCeti.AInfinityBimodule.minimalModelProjection`: the quasi-isomorphism from the bimodule to
  its minimal model.

## Main results

* `TauCeti.AInfinityBimodule.isMinimal_minimalModel`: the minimal model is minimal.
* `TauCeti.AInfinityBimodule.barDifferential_minimalModel`,
  `TauCeti.AInfinityBimodule.barMap_minimalModelInclusion` and
  `TauCeti.AInfinityBimodule.barMap_minimalModelProjection`: the bar differential of the minimal
  model, and the bar maps of its inclusion and projection, are the transferred bar differential
  and the inclusion and projection of the perturbed bar contraction.
* `TauCeti.AInfinityBimodule.isQuasiIso_minimalModelInclusion` and
  `TauCeti.AInfinityBimodule.isQuasiIso_minimalModelProjection`: both morphisms are
  quasi-isomorphisms.
* `TauCeti.AInfinityBimodule.minimalModelProjection_comp_minimalModelInclusion`: the projection is
  a left inverse of the inclusion.
* `TauCeti.AInfinityBimodule.cohomologyMap_minimalModelInclusion` and
  `TauCeti.AInfinityBimodule.cohomologyMap_minimalModelProjection`: both morphisms induce the
  identity on cohomology.
* `TauCeti.AInfinityBimodule.linearPart_minimalModelProjection_comp_bijective` and
  `TauCeti.AInfinityBimodule.linearPart_comp_minimalModelInclusion_bijective`: a
  quasi-isomorphism from or to a minimal bimodule, composed with the projection onto or the
  inclusion of the minimal model, has bijective linear part.

The algebra and right module counterparts are `TauCeti.AInfinityAlgebra.minimalModel` and
`TauCeti.AInfinityRightModule.minimalModel`.

## References

* T. Kadeishvili, *The algebraic structure in the homology of an `A(∞)`-algebra*.
* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.3, 4 and 5.
* V. Lyubashenko and O. Manzyuk, *A-infinity-bimodules and Serre A-infinity-functors*.
-/

public section

namespace TauCeti

universe uR uA uB uM uN

variable {R : Type uR} {A : Type uA} {B : Type uB} {M : Type uM} {N : Type uN}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B}

namespace AInfinityBimodule

section MinimalModel

variable (MM : AInfinityBimodule AA BB M)
  [Module.Projective R (LinearMap.range MM.differential)] [Module.Projective R MM.Cohomology]

/-- The **minimal model** of an `A∞` bimodule whose unary operation has projective image and
cohomology, for instance any bimodule over a field: the `(A, B)` bimodule on the cohomology
`ker m₁ ⧸ im m₁`, transferred along the contraction of the bimodule onto its cohomology.  Its
unary operation vanishes (`differential_minimalModel`). -/
noncomputable def minimalModel : AInfinityBimodule AA BB MM.Cohomology :=
  MM.transfer (MM.grading.homologyContraction MM.isHomogeneous_differential
      MM.differential_comp_self_eq_zero)
    (MM.grading.isHomogeneous_homologyContraction_homotopy _ _)
    (MM.grading.isHomogeneous_homologyContraction_incl _ _)
    (MM.grading.isHomogeneous_homologyContraction_proj _ _)

/-- The minimal model is graded by the degrees of homogeneous cycles. -/
@[simp]
theorem minimalModel_grading :
    MM.minimalModel.grading =
      MM.grading.homology MM.isHomogeneous_differential MM.differential_comp_self_eq_zero :=
  transfer_grading ..

/-- The bar differential of the minimal model is the transferred bar differential along the
contraction onto cohomology; it determines all the operations `b_{i,j}` of the minimal model. -/
@[simp]
theorem barDifferential_minimalModel :
    MM.minimalModel.barDifferential =
      MM.transferBarDifferential (MM.grading.homologyContraction MM.isHomogeneous_differential
          MM.differential_comp_self_eq_zero)
        (MM.grading.isHomogeneous_homologyContraction_homotopy _ _)
        (MM.grading.isHomogeneous_homologyContraction_incl _ _)
        (MM.grading.isHomogeneous_homologyContraction_proj _ _) :=
  barDifferential_transfer ..

/-- The minimal model has zero unary operation. -/
@[simp]
theorem differential_minimalModel : MM.minimalModel.differential = 0 :=
  differential_transfer ..

/-- The minimal model is a minimal bimodule. -/
theorem isMinimal_minimalModel : MM.minimalModel.IsMinimal :=
  (isMinimal_def _).2 MM.differential_minimalModel

/-- The quasi-isomorphism from the minimal model to the bimodule, extending the choice of cycle
representatives of cohomology classes. -/
noncomputable def minimalModelInclusion : AInfinityBimoduleHom MM.minimalModel MM :=
  MM.transferInclusion _ (MM.grading.isHomogeneous_homologyContraction_homotopy _ _)
    (MM.grading.isHomogeneous_homologyContraction_incl _ _)
    (MM.grading.isHomogeneous_homologyContraction_proj _ _)

/-- The bar map of the inclusion of the minimal model is the inclusion of the perturbed bar
contraction; it determines all the components of the inclusion. -/
@[simp]
theorem barMap_minimalModelInclusion :
    MM.minimalModelInclusion.barMap =
      (MM.transferContraction (MM.grading.homologyContraction MM.isHomogeneous_differential
          MM.differential_comp_self_eq_zero)
        (MM.grading.isHomogeneous_homologyContraction_homotopy _ _)
        (MM.grading.isHomogeneous_homologyContraction_incl _ _)
        (MM.grading.isHomogeneous_homologyContraction_proj _ _)).incl :=
  barMap_transferInclusion ..

/-- The linear part of the inclusion of the minimal model is the inclusion of the contraction onto
cohomology. -/
@[simp]
theorem linearPart_minimalModelInclusion :
    MM.minimalModelInclusion.linearPart =
      (MM.grading.homologyContraction MM.isHomogeneous_differential
        MM.differential_comp_self_eq_zero).incl :=
  linearPart_transferInclusion ..

/-- The linear part of the inclusion of the minimal model takes values in the cycles. -/
theorem linearPart_minimalModelInclusion_mem_ker (y : MM.Cohomology) :
    MM.minimalModelInclusion.linearPart y ∈ LinearMap.ker MM.differential := by
  rw [linearPart_minimalModelInclusion]
  exact InternalGrading.homologyContraction_incl_mem_ker ..

/-- The linear part of the inclusion of the minimal model sends a cohomology class to a cycle
representing it. -/
theorem homologyπ_linearPart_minimalModelInclusion (y : MM.Cohomology) :
    MM.differential.homologyπ MM.differential_comp_self_eq_zero
        ⟨_, MM.linearPart_minimalModelInclusion_mem_ker y⟩ = y := by
  simp only [linearPart_minimalModelInclusion]
  exact InternalGrading.homologyπ_homologyContraction_incl ..

/-- **The inclusion of the minimal model induces the identity on cohomology**: its map on
cohomology is the identification of the cohomology of the minimal model, whose unary operation
vanishes, with the minimal model itself, the cohomology of the bimodule. -/
@[simp]
theorem cohomologyMap_minimalModelInclusion :
    MM.minimalModelInclusion.cohomologyMap =
      (MM.minimalModel.differential.homologyEquivOfEqZero
        MM.minimalModel.differential_comp_self_eq_zero MM.differential_minimalModel).toLinearMap :=
  LinearMap.ext fun c ↦ Submodule.Quotient.induction_on _ c fun z ↦ by
    rw [AInfinityBimoduleHom.cohomologyMap_mk, LinearEquiv.coe_toLinearMap,
      LinearMap.homologyEquivOfEqZero_mk, ← LinearMap.homologyπ_apply]
    exact MM.homologyπ_linearPart_minimalModelInclusion z

/-- The inclusion of the minimal model is a quasi-isomorphism. -/
theorem isQuasiIso_minimalModelInclusion : MM.minimalModelInclusion.IsQuasiIso :=
  isQuasiIso_transferInclusion ..

/-- The quasi-isomorphism from the bimodule to its minimal model, extending the projection which
sends a cycle to its cohomology class. -/
noncomputable def minimalModelProjection : AInfinityBimoduleHom MM MM.minimalModel :=
  MM.transferProjection _ (MM.grading.isHomogeneous_homologyContraction_homotopy _ _)
    (MM.grading.isHomogeneous_homologyContraction_incl _ _)
    (MM.grading.isHomogeneous_homologyContraction_proj _ _)

/-- The bar map of the projection onto the minimal model is the projection of the perturbed bar
contraction; it determines all the components of the projection. -/
@[simp]
theorem barMap_minimalModelProjection :
    MM.minimalModelProjection.barMap =
      (MM.transferContraction (MM.grading.homologyContraction MM.isHomogeneous_differential
          MM.differential_comp_self_eq_zero)
        (MM.grading.isHomogeneous_homologyContraction_homotopy _ _)
        (MM.grading.isHomogeneous_homologyContraction_incl _ _)
        (MM.grading.isHomogeneous_homologyContraction_proj _ _)).proj :=
  barMap_transferProjection ..

/-- The linear part of the projection onto the minimal model is the projection of the contraction
onto cohomology. -/
@[simp]
theorem linearPart_minimalModelProjection :
    MM.minimalModelProjection.linearPart =
      (MM.grading.homologyContraction MM.isHomogeneous_differential
        MM.differential_comp_self_eq_zero).proj :=
  linearPart_transferProjection ..

/-- The linear part of the projection onto the minimal model sends a cycle to its cohomology
class. -/
theorem linearPart_minimalModelProjection_of_mem_ker {x : M}
    (hx : x ∈ LinearMap.ker MM.differential) :
    MM.minimalModelProjection.linearPart x =
      MM.differential.homologyπ MM.differential_comp_self_eq_zero ⟨x, hx⟩ := by
  rw [linearPart_minimalModelProjection, InternalGrading.homologyContraction_proj_of_mem_ker]

/-- **The projection onto the minimal model induces the identity on cohomology**: its map on
cohomology is the inverse of the identification of the cohomology of the minimal model with the
minimal model itself, the cohomology of the bimodule. -/
@[simp]
theorem cohomologyMap_minimalModelProjection :
    MM.minimalModelProjection.cohomologyMap =
      (MM.minimalModel.differential.homologyEquivOfEqZero
        MM.minimalModel.differential_comp_self_eq_zero
          MM.differential_minimalModel).symm.toLinearMap :=
  LinearMap.ext fun c ↦ Submodule.Quotient.induction_on _ c fun z ↦ by
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.eq_symm_apply,
      AInfinityBimoduleHom.cohomologyMap_mk, LinearMap.homologyEquivOfEqZero_mk]
    exact (MM.linearPart_minimalModelProjection_of_mem_ker z.property).trans
      (LinearMap.homologyπ_apply ..)

/-- The projection onto the minimal model is a left inverse of its inclusion. -/
@[simp]
theorem minimalModelProjection_comp_minimalModelInclusion :
    MM.minimalModelProjection.comp MM.minimalModelInclusion =
      AInfinityBimoduleHom.id MM.minimalModel :=
  transferProjection_comp_transferInclusion ..

/-- The projection onto the minimal model is a quasi-isomorphism. -/
theorem isQuasiIso_minimalModelProjection : MM.minimalModelProjection.IsQuasiIso :=
  isQuasiIso_transferProjection ..

/-! ### Comparison with other minimal bimodules -/

variable {NN : AInfinityBimodule AA BB N}

/-- A quasi-isomorphism `f` from a minimal bimodule to `M`, followed by the projection onto the
minimal model of `M`, has bijective linear part. -/
theorem linearPart_minimalModelProjection_comp_bijective (hN : NN.IsMinimal)
    {f : AInfinityBimoduleHom NN MM} (hf : f.IsQuasiIso) :
    Function.Bijective (MM.minimalModelProjection.comp f).linearPart :=
  (AInfinityBimoduleHom.isQuasiIso_iff_linearPart_bijective hN MM.isMinimal_minimalModel _).1
    (MM.isQuasiIso_minimalModelProjection.comp hf)

/-- The inclusion of the minimal model of `M`, followed by a quasi-isomorphism `g` from `M` to a
minimal bimodule, has bijective linear part. -/
theorem linearPart_comp_minimalModelInclusion_bijective (hN : NN.IsMinimal)
    {g : AInfinityBimoduleHom MM NN} (hg : g.IsQuasiIso) :
    Function.Bijective (g.comp MM.minimalModelInclusion).linearPart :=
  (AInfinityBimoduleHom.isQuasiIso_iff_linearPart_bijective MM.isMinimal_minimalModel hN _).1
    (hg.comp MM.isQuasiIso_minimalModelInclusion)

end MinimalModel

end AInfinityBimodule

end TauCeti
