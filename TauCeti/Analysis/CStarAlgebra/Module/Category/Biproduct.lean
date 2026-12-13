/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Pi
public import TauCeti.Analysis.CStarAlgebra.Module.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Biproduct

/-!
# Direct sums of Hilbert C⋆-modules are orthogonal sums

For a finite family `F` of complete Hilbert C⋆-modules over a C⋆-algebra `A`, the direct sum
`C⋆ᵐᵒᵈ(A, Π j, F j)`, with inner product `⟪x, y⟫_A = ∑ j, ⟪x j, y j⟫_A`, is an orthogonal sum of
`F` in the C*-category `TauCeti.HilbertModuleCat A`. Its bicone
`TauCeti.HilbertModuleCat.piBicone F` has the coordinate inclusions
`TauCeti.AdjointableMap.single` as inclusions and their adjoints, the coordinate projections, as
projections. Since the range projections of the inclusions sum to the identity, this is a limit
bicone, and it is orthogonal by construction.

Hence `HilbertModuleCat A` has finite orthogonal sums, so it has finite biproducts, and any two
orthogonal sums of a finite family are unitarily isomorphic
(`CategoryTheory.Limits.Bicone.IsOrthogonal.isUnitary_conePointUniqueUpToIso_hom`). Together with
the zero module as a zero object (`TauCeti.HilbertModuleCat.isZero_of_subsingleton`), this gives
the finite orthogonal sums of the C*-category of Hilbert C⋆-modules.

## Main declarations

* `TauCeti.HilbertModuleCat.piBicone`: the bicone on the direct sum of a finite family.
* `TauCeti.HilbertModuleCat.isBilimitPiBicone`: it is a limit bicone.
* `TauCeti.HilbertModuleCat.isOrthogonal_piBicone`: it is orthogonal.
* `TauCeti.HilbertModuleCat.instHasFiniteOrthogonalBiproducts`: Hilbert C⋆-modules over `A`
  have finite orthogonal sums, and hence finite and binary biproducts.

## References

* P. D. Mitchener, *C*-categories*, Proc. London Math. Soc. 84 (2002), 375–404, Example 2.4.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped WithCStarModule

universe w v u

namespace TauCeti.HilbertModuleCat

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {J : Type w}

section Fintype

variable [Fintype J] [DecidableEq J] (F : J → HilbertModuleCat.{max w v} A)

/-- The direct sum `C⋆ᵐᵒᵈ(A, Π j, F j)` of a finite family of Hilbert C⋆-modules, as a bicone
whose inclusions are the coordinate inclusions and whose projections are their adjoints, the
coordinate projections. -/
@[expose] def piBicone : Bicone F where
  pt := of A C⋆ᵐᵒᵈ(A, Π j, F j)
  π j := ofHom (AdjointableMap.single A (fun j ↦ F j) j).adjoint
  ι j := ofHom (AdjointableMap.single A (fun j ↦ F j) j)
  ι_π j j' := by
    split_ifs with h
    · subst h
      exact hom_ext (AdjointableMap.adjoint_single_comp_single j)
    · exact hom_ext (AdjointableMap.adjoint_single_comp_single_of_ne h)

/-- The point of the direct-sum bicone is the direct sum `C⋆ᵐᵒᵈ(A, Π j, F j)`. -/
@[simp] theorem piBicone_pt : (piBicone F).pt = of A C⋆ᵐᵒᵈ(A, Π j, F j) := (rfl)

/-- The projections of the direct-sum bicone are the coordinate projections. -/
@[simp] theorem hom_piBicone_π (j : J) :
    ((piBicone F).π j).hom = (AdjointableMap.single A (fun j ↦ F j) j).adjoint := (rfl)

/-- The inclusions of the direct-sum bicone are the coordinate inclusions. -/
@[simp] theorem hom_piBicone_ι (j : J) :
    ((piBicone F).ι j).hom = AdjointableMap.single A (fun j ↦ F j) j := (rfl)

/-- The direct-sum bicone is orthogonal: each inclusion is the dagger of the corresponding
projection. -/
theorem isOrthogonal_piBicone : (piBicone F).IsOrthogonal :=
  (Bicone.isOrthogonal_iff _).2 fun _ ↦ hom_ext (AdjointableMap.adjoint_adjoint _)

/-- The direct-sum bicone is a limit bicone, because the range projections of its inclusions sum
to the identity. -/
def isBilimitPiBicone : (piBicone F).IsBilimit :=
  isBilimitOfTotal _ <| homAddEquiv.injective <| by
    simp only [map_sum, homAddEquiv_apply, hom_comp, hom_piBicone_π, hom_piBicone_ι, hom_id]
    exact AdjointableMap.sum_single_comp_adjoint_single (A := A) (E := fun j ↦ F j)

end Fintype

/-- The direct sum of a finite family of Hilbert C⋆-modules is an orthogonal sum. -/
instance hasOrthogonalBiproduct [Finite J] (F : J → HilbertModuleCat.{max w v} A) :
    HasOrthogonalBiproduct F := by
  classical
  have := Fintype.ofFinite J
  exact ⟨⟨⟨piBicone F, isBilimitPiBicone F⟩, isOrthogonal_piBicone F⟩⟩

/-- Hilbert C⋆-modules over a C⋆-algebra have finite orthogonal sums, given by their direct
sums. -/
instance instHasFiniteOrthogonalBiproducts :
    HasFiniteOrthogonalBiproducts (HilbertModuleCat.{v} A) :=
  ⟨fun _ F ↦ hasOrthogonalBiproduct.{0, v} F⟩

/-- Hilbert C⋆-modules over a C⋆-algebra have finite biproducts. -/
instance instHasFiniteBiproducts : HasFiniteBiproducts (HilbertModuleCat.{v} A) :=
  HasFiniteOrthogonalBiproducts.hasFiniteBiproducts _

/-- Hilbert C⋆-modules over a C⋆-algebra have binary biproducts. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (HilbertModuleCat.{v} A) :=
  hasBinaryBiproducts_of_finite_biproducts _

end TauCeti.HilbertModuleCat
