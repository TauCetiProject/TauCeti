/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PDivisor.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.LocalEquations

/-!
# The Cartier divisor of a `P`-divisor

A `P`-divisor remembers a rational defining function and the open complement of its support.
Its associated Cartier divisor has that function as equation off the complement and equation
one on the complement. We glue these equations in the Cartier-divisor sheaf and prove that
the result is independent of the auxiliary open used to describe the first equation.

The characterization by these two equations lets the divisor be used with the existing Cartier
and Weil divisor APIs. The defining function remains part of the `P`-divisor: intersection
with rational equivalences depends on it even when the Cartier divisor does not.

## References

* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483–496, arXiv:alg-geom/9710011, Definition 1.4.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace TauCeti.AlgebraicGeometry.PDivisor

universe u

variable {M : Scheme.{u}} [IsIntegral M]
  [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization]

/-- The two equations of a `P`-divisor glue to a unique Cartier divisor on any chosen
open cover on which its defining function is a unit on the overlap. -/
theorem existsUnique_cartierDivisor (D : PDivisor M) (U : M.Opens) [Nonempty U]
    (hcov : U ⊔ D.U' = ⊤)
    (hunit : ∀ p ∈ U ⊓ D.U', ∃ a : M.presheaf.stalk p, IsUnit a ∧
      algebraMap _ M.functionField a = D.definingFunction) :
    ∃! G : Scheme.CartierDivisor M,
      G |_ U = Scheme.rationalUnitClass M U (Additive.ofMul D.definingFunction) ∧
        G |_ D.U' = 0 := by
  have : Nonempty D.U' := D.nonempty_U'.to_subtype
  have : Nonempty (U ⊓ D.U' : M.Opens) := by
    simpa using nonempty_preirreducible_inter U.isOpen D.U'.isOpen
      (Set.nonempty_coe_sort.mp ‹Nonempty U›) D.nonempty_U'
  obtain ⟨G, hGU, hGD⟩ := Scheme.CartierDivisor.exists_restrict_eq_and_restrict_eq_zero
    hcov D.definingFunction ((M.rationalUnitClass_eq_zero_iff_forall_exists_isUnit _ _).mpr hunit)
  refine ⟨G, ⟨hGU, hGD⟩, fun H hH ↦ ?_⟩
  exact (Scheme.cartierDivisorSheaf M).eq_of_locally_eq₂
    (homOfLE le_top : U ⟶ ⊤) (homOfLE le_top : D.U' ⟶ ⊤) hcov.ge H G
    (hH.1.trans hGU.symm) (hH.2.trans hGD.symm)

private abbrev equationOpen (D : PDivisor M) : M.Opens :=
  D.exists_open.choose

private theorem equationOpen_spec (D : PDivisor M) :
    (D.equationOpen : Set M).Nonempty ∧ D.equationOpen ⊔ D.U' = ⊤ ∧
      ∀ p ∈ D.equationOpen ⊓ D.U', ∃ a : M.presheaf.stalk p, IsUnit a ∧
        algebraMap _ M.functionField a = D.definingFunction :=
  D.exists_open.choose_spec

/-- The Cartier divisor associated with a `P`-divisor: the defining function is an equation
on an auxiliary open covering the support, and the equation is one on its complement.
The characteristic equations are `toCartierDivisor_restrict` and
`toCartierDivisor_restrict_U'`. -/
def toCartierDivisor (D : PDivisor M) : Scheme.CartierDivisor M :=
  have : Nonempty D.equationOpen := D.equationOpen_spec.1.to_subtype
  (D.existsUnique_cartierDivisor D.equationOpen
    D.equationOpen_spec.2.1 D.equationOpen_spec.2.2).choose

private theorem toCartierDivisor_spec (D : PDivisor M) :
    haveI : Nonempty D.equationOpen := D.equationOpen_spec.1.to_subtype
    D.toCartierDivisor |_ D.equationOpen =
      Scheme.rationalUnitClass M D.equationOpen (Additive.ofMul D.definingFunction) ∧
        D.toCartierDivisor |_ D.U' = 0 := by
  have : Nonempty D.equationOpen := D.equationOpen_spec.1.to_subtype
  exact (D.existsUnique_cartierDivisor D.equationOpen
    D.equationOpen_spec.2.1 D.equationOpen_spec.2.2).choose_spec.1

/-- The associated Cartier divisor is trivial on the complement of the support. -/
@[simp]
theorem toCartierDivisor_restrict_U' (D : PDivisor M) :
    D.toCartierDivisor |_ D.U' = 0 :=
  D.toCartierDivisor_spec.2

/-- The defining function is an equation on every nonempty open where it is a regular unit
on the intersection with the complement of the support. No choice of auxiliary open appears
in this characterization. -/
theorem toCartierDivisor_restrict (D : PDivisor M) (U : M.Opens) [Nonempty U]
    (hunit : ∀ p ∈ U ⊓ D.U', ∃ a : M.presheaf.stalk p, IsUnit a ∧
      algebraMap _ M.functionField a = D.definingFunction) :
    D.toCartierDivisor |_ U =
      Scheme.rationalUnitClass M U (Additive.ofMul D.definingFunction) := by
  have : Nonempty D.U' := D.nonempty_U'.to_subtype
  have : Nonempty D.equationOpen := D.equationOpen_spec.1.to_subtype
  have : Nonempty (U ⊓ D.equationOpen : M.Opens) := by
    simpa using nonempty_preirreducible_inter U.isOpen D.equationOpen.isOpen
      (Set.nonempty_coe_sort.mp ‹Nonempty U›) D.equationOpen_spec.1
  have : Nonempty (U ⊓ D.U' : M.Opens) := by
    simpa using nonempty_preirreducible_inter U.isOpen D.U'.isOpen
      (Set.nonempty_coe_sort.mp ‹Nonempty U›) D.nonempty_U'
  have hzero := (M.rationalUnitClass_eq_zero_iff_forall_exists_isUnit
    (U ⊓ D.U') D.definingFunction).mpr hunit
  apply (Scheme.cartierDivisorSheaf M).eq_of_locally_eq₂
    (homOfLE inf_le_left : U ⊓ D.equationOpen ⟶ U)
    (homOfLE inf_le_left : U ⊓ D.U' ⟶ U)
    (by rw [← inf_sup_left, D.equationOpen_spec.2.1]; simp)
  · -- The sheaf extensionality lemma writes restrictions as presheaf map applications.
    change (D.toCartierDivisor |_ U) |_ (U ⊓ D.equationOpen) =
      (Scheme.rationalUnitClass M U (Additive.ofMul D.definingFunction)) |_
        (U ⊓ D.equationOpen)
    rw [TopCat.Presheaf.restrict_restrict,
      ← TopCat.Presheaf.restrict_restrict inf_le_right le_top D.toCartierDivisor,
      D.toCartierDivisor_spec.1]
    exact (Scheme.rationalUnitClass_restrict M inf_le_right _).trans
      (Scheme.rationalUnitClass_restrict M inf_le_left _).symm
  · -- Express presheaf maps using restriction notation to apply the restriction laws.
    change (D.toCartierDivisor |_ U) |_ (U ⊓ D.U') =
      (Scheme.rationalUnitClass M U (Additive.ofMul D.definingFunction)) |_ (U ⊓ D.U')
    rw [TopCat.Presheaf.restrict_restrict,
      ← TopCat.Presheaf.restrict_restrict inf_le_right le_top D.toCartierDivisor,
      toCartierDivisor_restrict_U', Scheme.rationalUnitClass_restrict,
      hzero]
    exact map_zero _

/-- The two equations on any valid open cover characterize the associated Cartier divisor
uniquely. -/
theorem eq_toCartierDivisor_iff (D : PDivisor M) (U : M.Opens) [Nonempty U]
    (hcov : U ⊔ D.U' = ⊤)
    (hunit : ∀ p ∈ U ⊓ D.U', ∃ a : M.presheaf.stalk p, IsUnit a ∧
      algebraMap _ M.functionField a = D.definingFunction) (G : Scheme.CartierDivisor M) :
    G = D.toCartierDivisor ↔
      G |_ U = Scheme.rationalUnitClass M U (Additive.ofMul D.definingFunction) ∧
        G |_ D.U' = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨D.toCartierDivisor_restrict U hunit,
    D.toCartierDivisor_restrict_U'⟩, fun h ↦ ?_⟩
  exact (Scheme.cartierDivisorSheaf M).eq_of_locally_eq₂
    (homOfLE le_top : U ⟶ ⊤) (homOfLE le_top : D.U' ⟶ ⊤) hcov.ge G D.toCartierDivisor
    (h.1.trans (D.toCartierDivisor_restrict U hunit).symm)
    (h.2.trans D.toCartierDivisor_restrict_U'.symm)

end TauCeti.AlgebraicGeometry.PDivisor
