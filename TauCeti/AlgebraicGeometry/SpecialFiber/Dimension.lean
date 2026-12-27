/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.SpecialFiber.Components
public import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# The components of the special fibre are curves

Let `R` be a local ring and let `X → Spec R` be a scheme over `R`. The closure of a point of the
special fibre, with its reduced structure, is a closed subscheme of the special fibre, hence a
scheme over the residue field `κ` of `R` (`TauCeti.subschemeOverResidueField`). If all points of
`X` have codimension at most `d + 1`, then the closure of a point of the special fibre which is
not the generic point of an irreducible component of `X` has relative dimension at most `d` over
`κ`. For a regular model of a curve, with `d = 1`, the irreducible components of the special
fibre are therefore curves over the residue field. When `X` is moreover proper over `R`, they are
proper curves, so `H¹` of their structure sheaves is finite-dimensional over `κ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton`:
  the closure of a non-generic point of the special fibre has relative dimension at most `d` over
  the residue field when all points of `X` have codimension at most `d + 1`.
* `AlgebraicGeometry.Scheme.Hom.relativeDimensionLE_specialFiber`: the special fibre itself has
  relative dimension at most `d` when all points of `X` have codimension at most `d + 1` and no
  point of the special fibre is a generic point of a component of `X`.
* `AlgebraicGeometry.Scheme.Hom.finiteDimensional_cohomology_one_subscheme_closure_singleton`:
  `H¹` of the structure sheaf of each component of the special fibre is finite-dimensional over
  the residue field when `X` is proper over `R` and all its points have codimension at most two.
-/

public section

open AlgebraicGeometry IsLocalRing Order TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- **The components of the special fibre are curves.** If all points of `X` have codimension at
most `d + 1`, then the closure of a point of the special fibre which is not a generic point of an
irreducible component of `X`, with its reduced structure, has relative dimension at most `d` over
the residue field. For a regular model of a curve, the components of the special fibre are
codimension-one points and `d = 1`. -/
theorem relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton {d : ℕ}
    (hX : ∀ x : X, coheight x ≤ d + 1) {η : X} (hmax : ¬IsMax η)
    (hη : toBase η = closedPoint R) :
    letI := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hη)
    TauCeti.AlgebraicGeometry.RelativeDimensionLE d
      ((vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subscheme ↘
        Spec (.of (ResidueField R))) := by
  rw [relativeDimensionLE_iff_of_field,
    ← topologicalKrullDim_range_of_isPreimmersion
      (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subschemeι,
    IdealSheafData.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
  exact topologicalKrullDim_closure_singleton_le_of_not_isMax hX hmax

/-- **The special fibre has dimension at most `d`.** If all points of `X` have codimension at most
`d + 1` and no point of the special fibre is a generic point of an irreducible component of `X`, as
when `X` is integral with generic point away from the closed point, then the special fibre has
relative dimension at most `d` over the residue field: the closure of each of its points, of
dimension the height of the point, is the closure of a non-generic point of `X`. For `d = 1`, as
for a regular model of a curve, the special fibre is a curve. -/
theorem relativeDimensionLE_specialFiber {d : ℕ} (hX : ∀ x : X, coheight x ≤ d + 1)
    (hmax : ∀ x : X, toBase x = closedPoint R → ¬IsMax x) :
    TauCeti.AlgebraicGeometry.RelativeDimensionLE d
      ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R))) := by
  have := isClosedImmersion_specialFiberι R toBase
  rw [relativeDimensionLE_iff_of_field, topologicalKrullDim_eq_iSup_height]
  refine iSup_le fun z ↦ ?_
  rw [← (specialFiberι R toBase).isClosedEmbedding.height_apply_eq_height,
    height_eq_topologicalKrullDim_closure_singleton]
  exact topologicalKrullDim_closure_singleton_le_of_not_isMax hX
    (hmax _ (toBase.base_specialFiberι_eq_closedPoint z))

/-- **The components of the special fibre have finite-dimensional `H¹`.** If `X` is proper over
`R` and all its points have codimension at most two, then each component `C` of the special fibre,
with its reduced structure, is an integral proper scheme of dimension at most one over the residue
field `κ`, so `H¹(C, 𝒪_C)` is finite-dimensional over `κ`. -/
theorem finiteDimensional_cohomology_one_subscheme_closure_singleton [IsProper toBase]
    (hX : ∀ x : X, coheight x ≤ 2) (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R) :
    letI := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
    FiniteDimensional (ResidueField R) (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 1) := by
  let := subschemeOverResidueField (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
  have : IsProper ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘
      Spec (.of (ResidueField R))) := isProper_subschemeOverResidueField _
  have hdim := toBase.relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton hX
    (fun h ↦ one_ne_zero (η.property.symm.trans (coheight_eq_zero.mpr h))) hc
  exact Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one _
    (by exact_mod_cast (relativeDimensionLE_iff_of_field (d := 1) _).mp hdim) 1

end AlgebraicGeometry.Scheme.Hom
