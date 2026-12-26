/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Restriction
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.GroupTheory.IsPerfect

/-!
# Absolute irreducibility on subgroups of a Galois group

Let `K ⊆ F ⊆ M` be fields and `S ⊆ M`. Absolute irreducibility of a representation of
`Gal(M/K)` on the subgroup fixing `F(S)` implies absolute irreducibility on the subgroup
fixing `K(S)`. With `M` an algebraic closure and `S = {ζ}` for a primitive root of unity,
this descends the cyclotomic absolute-irreducibility condition used in modularity lifting.

In the other direction, a representation `Gal(L/K) →* GL_n(k)` whose image contains a perfect
`SL_n(k)` stays absolutely irreducible on restriction to every abelian extension of `K`, since the
image of the restriction still contains `SL_n(k)`.

## Main results

* `Representation.IsAbsolutelyIrreducible.of_comp_fixingSubgroup_restrictScalars_adjoin`: descent
  of absolute irreducibility from `F(S)` to `K(S)`.
* `MonoidHom.isAbsolutelyIrreducible_ofGL_comp_restrictNormalHom_comp_restrictScalarsHom`:
  absolute irreducibility of a large-image representation on an abelian extension.
* `Representation.isAbsolutelyIrreducible_comp_restrictScalarsHom_of_range_toGeneralLinearGroup_le`:
  the same for a representation on a vector space without a choice of basis.

## References

* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  Hexagon preprint 2610.00156v1 (2026), §4.4.
-/

public section

open IntermediateField

namespace Representation

/-- Absolute irreducibility on the subgroup fixing `F(S)` descends to the subgroup fixing
`K(S)` for an intermediate field `F` of `M/K` and a set `S` of elements of `M`. -/
theorem IsAbsolutelyIrreducible.of_comp_fixingSubgroup_restrictScalars_adjoin
    {K M k V : Type*} [Field K] [Field M] [Algebra K M]
    [Field k] [AddCommGroup V] [Module k V]
    {ρ : Representation k (M ≃ₐ[K] M) V} {F : IntermediateField K M} {S : Set M}
    (h : IsAbsolutelyIrreducible
      (ρ.comp ((adjoin F S).restrictScalars K).fixingSubgroup.subtype)) :
    IsAbsolutelyIrreducible (ρ.comp (adjoin K S).fixingSubgroup.subtype) := by
  have hle : adjoin K S ≤ (adjoin F S).restrictScalars K := by
    rw [restrictScalars_adjoin_eq_sup]
    exact le_sup_right
  apply IsAbsolutelyIrreducible.of_comp
    (f := Subgroup.inclusion (fixingSubgroup_antitone hle))
  rwa [MonoidHom.comp_assoc, Subgroup.subtype_comp_inclusion]

/-- **Absolute irreducibility on an abelian extension.** Let `ρ` be a representation of `Gal(L/K)`
on a nonzero finite-dimensional space `V` over a field `k`, where `L / K` need not be normal. If the
image of `ρ` contains `SL(V)`, and `SL(V)` is perfect (for instance `k` finite with at least four
elements, see `SpecialLinearGroup.isPerfect_iff`), then the restriction of `ρ` to `Gal(L/F)` is
absolutely irreducible for every abelian extension `F / K` contained in `L`. -/
theorem isAbsolutelyIrreducible_comp_restrictScalarsHom_of_range_toGeneralLinearGroup_le
    {K L F k V : Type*} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] [IsAbelianGalois K F] [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] [Group.IsPerfect (SpecialLinearGroup k V)]
    {ρ : Representation k Gal(L/K) V}
    (h : (SpecialLinearGroup.toGeneralLinearGroup (R := k) (V := V)).range ≤ ρ.asGroupHom.range) :
    IsAbsolutelyIrreducible
      (ρ.comp (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K))) := by
  have := Group.IsPerfect.range (SpecialLinearGroup.toGeneralLinearGroup (R := k) (V := V))
  -- The commutator subgroup of `Gal(L/K)` fixes `F`, and its image already contains `SL(V)`.
  have hF : (SpecialLinearGroup.toGeneralLinearGroup (R := k) (V := V)).range ≤
      (ρ.asGroupHom.comp (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K))).range := by
    rw [MonoidHom.range_comp, AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
    exact (Group.IsPerfect.le_map_commutator h).trans
      (Subgroup.map_mono (Group.Abelianization.commutator_le_ker _))
  refine isAbsolutelyIrreducible_of_range_toGeneralLinearGroup_le fun x hx ↦ ?_
  obtain ⟨σ, hσ⟩ := hF hx
  exact ⟨σ, Units.ext ((asGroupHom_apply _ σ).trans <|
    (asGroupHom_apply ρ _).symm.trans (congrArg Units.val hσ))⟩

end Representation

namespace MonoidHom

open Matrix

variable {K L F M : Type*} [Field K] [Field L] [Field F] [Field M] [Algebra K L] [Algebra K F]
  [Algebra K M] [Algebra L M] [Algebra F M] [IsScalarTower K L M] [IsScalarTower K F M]
  [Normal K L] [IsAbelianGalois K F] [Normal K M]

/-- **Absolute irreducibility on an abelian extension.** If the image of
`r : Gal(L/K) →* GL_n(k)` contains `SL_n(k)`, which is perfect (for instance `k` finite with at
least four elements, `Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard`), then the
restriction of `r` to an abelian extension `F / K`, read on `Gal(M/F)`, is absolutely
irreducible. -/
theorem isAbsolutelyIrreducible_ofGL_comp_restrictNormalHom_comp_restrictScalarsHom
    {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Field k]
    [Group.IsPerfect (SpecialLinearGroup n k)] {r : Gal(L/K) →* GL n k}
    (h : SpecialLinearGroup.toGL.range ≤ r.range) :
    (Representation.ofGL ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K)))).IsAbsolutelyIrreducible := by
  have : Group.IsPerfect (SpecialLinearGroup.toGL : SpecialLinearGroup n k →* GL n k).range :=
    Group.IsPerfect.range _
  refine isAbsolutelyIrreducible_ofGL_of_mrange_toGL_le fun _ hx ↦ ?_
  obtain ⟨g, hg⟩ := le_range_comp_restrictNormalHom_comp_restrictScalarsHom (F := F) (M := M) h
    (mem_range.mpr (mem_mrange.mp hx))
  exact ⟨g, hg⟩

end MonoidHom
