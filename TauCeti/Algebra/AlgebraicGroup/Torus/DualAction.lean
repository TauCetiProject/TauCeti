/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.GaloisModule
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Functoriality
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.ToMultiplicative
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Rational
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.RepresentationTheory.GaloisLattice.FiniteQuotient
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The dual group of a torus with its Galois action

Let `T` be a torus over a field `k`, not necessarily split. Its dual group over a commutative ring
`R` is the split torus `D(X_*(T))` with character group the cocharacter lattice of `T`, that is with
coordinate ring `R[X_*(T)]`. The absolute Galois group of `k` acts on it through its action on
`X_*(T)`. This file defines this action. Over a nontrivial ring `R` it is trivial exactly when `T`
is split.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.dualAction`: the Galois action on the dual group of a torus.
* `TauCeti.TorusCommHopfAlgCat.dualGroupIso`: the isomorphism of dual groups of isomorphic tori.
* `TauCeti.TorusCommHopfAlgCat.dualSign`: the determinant of the Galois action on the cocharacter
  lattice, a character with values `±1`.

## Main results

* `TauCeti.TorusCommHopfAlgCat.dualAction_eq_one_iff`: over a nontrivial ring, the action is trivial
  if and only if the torus is split.
* `TauCeti.TorusCommHopfAlgCat.isOpen_ker_dualAction`,
  `TauCeti.TorusCommHopfAlgCat.finite_range_dualAction`: the action has open kernel and finite
  image.
* `TauCeti.TorusCommHopfAlgCat.dualSign_eq_one_iff`: the sign character of a torus of rank at most
  one is trivial if and only if the torus is split.
* `TauCeti.TorusCommHopfAlgCat.dualAction_hom_comp_mapDomain`: a homomorphism of tori induces an
  equivariant homomorphism of dual groups in the opposite direction.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
-/

public section

open CategoryTheory

namespace TauCeti.TorusCommHopfAlgCat

open MultiplicativeTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] (T : TorusCommHopfAlgCat k) (R : Type*) [CommRing R]

/-- **The Galois action on the dual group of a torus** `T`: the absolute Galois group acts on
`R[X_*(T)]`, the coordinate ring of the dual group, through its action on the cocharacters. -/
noncomputable abbrev dualAction : Field.absoluteGaloisGroup k →* Aut (_root_.CommHopfAlgCat.of R
    (MonoidAlgebra R
      (Multiplicative (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T))))) :=
  (cocharacterGaloisRepresentation
    (toMultiplicativeTypeCommHopfAlgCat T)).toMulAut.diagonalizableAction R

variable {T R} in
/-- Over a nontrivial ring, a Galois element acts trivially on the dual group exactly when it fixes
the cocharacters. -/
theorem mem_ker_dualAction_iff [Nontrivial R] {σ : Field.absoluteGaloisGroup k} :
    σ ∈ (T.dualAction R).ker ↔
      ∀ y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T), σ • y = y := by
  rw [dualAction, MonoidHom.ker_diagonalizableAction, MonoidHom.mem_ker, MulEquiv.ext_iff,
    Multiplicative.forall]
  simp

/-- **Over a nontrivial ring, the Galois action on the dual group of a torus is trivial exactly when
the torus is split.** -/
theorem dualAction_eq_one_iff [Nontrivial R] :
    T.dualAction R = 1 ↔ splitTorusCommHopfAlgProperty k T.obj := by
  rw [splitTorusCommHopfAlgProperty_iff_forall_smul_cocharacter_eq, ← MonoidHom.ker_eq_top_iff,
    Subgroup.eq_top_iff']
  exact forall_congr' fun _ ↦ mem_ker_dualAction_iff

/-- **The Galois action on the dual group of a torus has open kernel**, since every cocharacter is
defined over a finite extension. -/
theorem isOpen_ker_dualAction :
    IsOpen ((T.dualAction R).ker : Set (Field.absoluteGaloisGroup k)) := by
  have h : galoisLatticeProperty k (cocharacterLatticeRepresentation T) := by
    simpa only [cocharacterLatticeFunctor_obj_obj] using
      (cocharacterLatticeFunctor.obj (.op T)).property
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) ((galoisLatticeProperty_iff_isOpen_ker k _).1 h).2
  rw [Rep.of_ρ, MonoidHom.mem_ker] at hσ
  exact MonoidHom.ker_le_ker_diagonalizableAction _ R (MulEquiv.ext fun y ↦ by simp [hσ])

/-- The absolute Galois group acts on the dual group of a torus through a finite quotient. -/
instance finite_range_dualAction : Finite (T.dualAction R).range :=
  ((T.dualAction R).finite_range_of_isOpen_ker (T.isOpen_ker_dualAction R)).to_subtype

section Sign

/-- The sign character of a torus: the determinant of the action of the absolute Galois group on
its cocharacter lattice. -/
noncomputable abbrev dualSign : Field.absoluteGaloisGroup k →* ℤˣ :=
  (cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat T)).detChar

variable {T} (hT : Module.finrank ℤ
  (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) ≤ 1)

include hT

/-- On the cocharacters of a torus of rank at most one the Galois group acts by the sign
character. -/
theorem cocharacterGaloisRepresentation_eq_dualSign_smul (σ : Field.absoluteGaloisGroup k)
    (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) :
    cocharacterGaloisRepresentation _ σ y = (T.dualSign σ : ℤ) • y := by
  have := cocharacterLattice_module_free T
  have := cocharacterLattice_module_finite T
  exact Representation.apply_eq_detChar_smul_of_finrank_le_one _ hT σ y

/-- **The sign character of a torus of rank at most one is trivial exactly when the torus is
split.** -/
theorem dualSign_eq_one_iff : T.dualSign = 1 ↔ splitTorusCommHopfAlgProperty k T.obj := by
  have := cocharacterLattice_module_free T
  have := cocharacterLattice_module_finite T
  rw [splitTorusCommHopfAlgProperty_iff_forall_smul_cocharacter_eq,
    Representation.detChar_eq_one_iff_of_finrank_le_one _ hT]
  simp only [cocharacterLattice_smul_def]

end Sign

variable {T}

/-- **The dual group is contravariant in the torus.** A homomorphism of tori induces a homomorphism
of dual groups in the opposite direction, which commutes with the Galois actions. -/
theorem dualAction_hom_comp_mapDomain {S : TorusCommHopfAlgCat k} (f : S ⟶ T)
    (σ : Field.absoluteGaloisGroup k) :
    (T.dualAction R σ).asIso.hom ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R
        (cocharacterMap (toMultiplicativeTypeMap f)).toAddMonoidHom.toMultiplicative) =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R
        (cocharacterMap (toMultiplicativeTypeMap f)).toAddMonoidHom.toMultiplicative) ≫
        (S.dualAction R σ).asIso.hom :=
  MonoidHom.diagonalizableAction_hom_comp_mapDomain R fun y ↦ by
    simp

/-- **Isomorphic tori have isomorphic dual groups.** By `dualAction_hom_comp_dualGroupIso_hom` the
isomorphism commutes with the Galois actions. -/
noncomputable def dualGroupIso {S : TorusCommHopfAlgCat k} (i : S ≅ T) :
    _root_.CommHopfAlgCat.of R (MonoidAlgebra R
        (Multiplicative (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)))) ≅
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R
        (Multiplicative (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat S)))) where
  hom := _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R
    (cocharacterMap (toMultiplicativeTypeMap i.hom)).toAddMonoidHom.toMultiplicative)
  inv := _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R
    (cocharacterMap (toMultiplicativeTypeMap i.inv)).toAddMonoidHom.toMultiplicative)
  hom_inv_id := by
    have h : toMultiplicativeTypeMap i.inv ≫ toMultiplicativeTypeMap i.hom = 𝟙 _ :=
      congrArg toMultiplicativeTypeMap i.inv_hom_id
    ext y
    simp [← LinearMap.comp_apply, ← cocharacterMap_comp, h]
  inv_hom_id := by
    have h : toMultiplicativeTypeMap i.hom ≫ toMultiplicativeTypeMap i.inv = 𝟙 _ :=
      congrArg toMultiplicativeTypeMap i.hom_inv_id
    ext y
    simp [← LinearMap.comp_apply, ← cocharacterMap_comp, h]

/-- The isomorphism of dual groups is induced by the map on cocharacters. -/
-- Not `@[simp]`, and neither is the formula for the inverse: they would keep `simp` from cancelling
-- the isomorphism with its inverse.
theorem dualGroupIso_hom {S : TorusCommHopfAlgCat k} (i : S ≅ T) :
    (dualGroupIso R i).hom = _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R
      (cocharacterMap (toMultiplicativeTypeMap i.hom)).toAddMonoidHom.toMultiplicative) := (rfl)

/-- The inverse of the isomorphism of dual groups is induced by the inverse map on cocharacters. -/
theorem dualGroupIso_inv {S : TorusCommHopfAlgCat k} (i : S ≅ T) :
    (dualGroupIso R i).inv = _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R
      (cocharacterMap (toMultiplicativeTypeMap i.inv)).toAddMonoidHom.toMultiplicative) := (rfl)

/-- The inverse of the isomorphism of dual groups is that of the inverse. -/
@[simp]
theorem dualGroupIso_symm {S : TorusCommHopfAlgCat k} (i : S ≅ T) :
    (dualGroupIso R i).symm = dualGroupIso R i.symm := (rfl)

/-- The isomorphism of dual groups of isomorphic tori commutes with the Galois actions. -/
theorem dualAction_hom_comp_dualGroupIso_hom {S : TorusCommHopfAlgCat k} (i : S ≅ T)
    (σ : Field.absoluteGaloisGroup k) :
    (T.dualAction R σ).asIso.hom ≫ (dualGroupIso R i).hom =
      (dualGroupIso R i).hom ≫ (S.dualAction R σ).asIso.hom := by
  rw [dualGroupIso_hom]
  exact dualAction_hom_comp_mapDomain R i.hom σ

end TauCeti.TorusCommHopfAlgCat
