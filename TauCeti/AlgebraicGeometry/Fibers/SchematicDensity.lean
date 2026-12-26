/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Image
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Schematic density of the generic fibre

For a flat scheme over a commutative ring, scalar extension along an injective algebra map is
scheme-theoretically dominant. For a domain and its fraction field, this is the canonical
generic-fibre inclusion.
Consequently, two morphisms into a separated target agree whenever their restrictions to this
fibre agree. Neither reducedness nor finite presentation of the source is needed.
For flat schemes over `ℤ`, schematic dominance after scalar extension to any
characteristic-zero commutative ring is available as an instance.

This is the density argument used for uniqueness of extensions on flat models over valuation
rings; see Q. Liu, *Algebraic Geometry and Arithmetic Curves*, §4.3. The construction uses
Mathlib's stability of schematic dominance under flat base change.

Over a Bezout domain `R`, for instance a discrete valuation ring, the converse holds: a scheme over
`R` whose generic fibre is scheme-theoretically dense is flat, because it is then the
scheme-theoretic image of a scheme over the fraction field. For the same reason, over an integral
scheme whose stalks are valuation rings, flatness passes from a flat scheme to the target of any
scheme-theoretically dominant morphism out of it; for instance, from the complement of an effective
Cartier divisor to the whole scheme. Over Dedekind schemes, this flatness criterion is Liu,
*op. cit.*, Proposition 4.3.9.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

universe u

variable (R K : Type u) [CommRing R]
variable [CommRing K] [Algebra R K]
variable {X Y : Scheme.{u}}

/-- Scalar extension of a flat scheme along an injective algebra map is schematically dominant.
For a domain and its fraction field, the generic fibre is schematically dense in the total space. -/
theorem isSchemeTheoreticallyDominant_genericFiberι
    (hRK : Function.Injective (algebraMap R K)) (toBase : X ⟶ Spec (.of R)) [Flat toBase] :
    IsSchemeTheoreticallyDominant (genericFiberι R K toBase) := by
  have : IsSchemeTheoreticallyDominant
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    rwa [isSchemeTheoreticallyDominant_SpecMap_iff, CommRingCat.hom_ofHom]
  exact IsSchemeTheoreticallyDominant.of_isPullback
    (isPullback_genericFiber R K toBase).flip

/-- Morphisms over a ring from a flat source to a separated target are determined by their
restriction after an injective scalar extension. In particular the source need not be reduced. -/
theorem ext_of_genericFiberι_eq (hRK : Function.Injective (algebraMap R K))
    (toBase : X ⟶ Spec (.of R)) [Flat toBase]
    (s : Y ⟶ Spec (.of R)) [IsSeparated s] {f g : X ⟶ Y}
    (h : f ≫ s = g ≫ s) (hK : genericFiberι R K toBase ≫ f = genericFiberι R K toBase ≫ g) :
    f = g := by
  have := isSchemeTheoreticallyDominant_genericFiberι R K hRK toBase
  exact ext_of_isSchemeTheoreticallyDominant (genericFiberι R K toBase) s h hK

/-- Scalar extension of a flat scheme over `ℤ` to a characteristic-zero commutative ring
is schematically dominant. -/
instance isSchemeTheoreticallyDominant_genericFiberι_int
    (K : Type) [CommRing K] [CharZero K] {X : Scheme}
    (toBase : X ⟶ Spec (.of ℤ)) [Flat toBase] :
    IsSchemeTheoreticallyDominant (genericFiberι ℤ K toBase) :=
  isSchemeTheoreticallyDominant_genericFiberι ℤ K Int.cast_injective toBase

/-- Over a Bezout domain `R`, a scheme whose generic fibre is scheme-theoretically dense is flat.
This is the converse of `TauCeti.isSchemeTheoreticallyDominant_genericFiberι`. -/
theorem flat_of_isSchemeTheoreticallyDominant_genericFiberι {R : Type u} (K : Type u) [CommRing R]
    [IsBezout R] [Field K] [Algebra R K] [FaithfulSMul R K]
    (toBase : X ⟶ Spec (.of R)) [IsSchemeTheoreticallyDominant (genericFiberι R K toBase)] :
    Flat toBase := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain _
  have := (genericFiberι R K toBase).flat_imageι_comp toBase (genericFiber R K toBase).hom
    (genericFiberι_toBase R K toBase)
  rw [← IsIso.inv_hom_id_assoc (genericFiberι R K toBase).imageι toBase]
  infer_instance

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Over an integral scheme `S` whose stalks are valuation rings, for instance the spectrum of a
Bezout domain, the target of a scheme-theoretically dominant morphism from a flat scheme over `S`
is flat over `S`. -/
theorem flat_of_isSchemeTheoreticallyDominant_of_flat_comp {S X Z : Scheme.{u}} [IsIntegral S]
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) (h : Z ⟶ X)
    [IsSchemeTheoreticallyDominant h] (toBase : X ⟶ S) [Flat (h ≫ toBase)] : Flat toBase := by
  let j := S.fromSpecStalk (genericPoint S)
  have : IsSchemeTheoreticallyDominant j := .of_isDominant _
  have : IsSchemeTheoreticallyDominant (pullback.fst (h ≫ toBase) j) :=
    .of_isPullback (IsPullback.of_hasPullback _ _).flip
  -- The generic fibre of `Z` maps to `X` through the generic fibre of `X`.
  let m := pullback.map (h ≫ toBase) j toBase j h (𝟙 _) (𝟙 _) (by simp) (by simp)
  let q := pullback.fst toBase j
  have : IsSchemeTheoreticallyDominant (m ≫ q) := by
    rw [show m ≫ q = pullback.fst (h ≫ toBase) j ≫ h by simp [m, q]]
    infer_instance
  have := IsSchemeTheoreticallyDominant.of_comp m q
  -- So the generic fibre of `X` is schematically dense in `X`, and its image is flat.
  have := flat_imageι_comp_of_valuationRing hS q (pullback.snd _ _) pullback.condition
  rw [← IsIso.inv_hom_id_assoc q.imageι toBase]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
