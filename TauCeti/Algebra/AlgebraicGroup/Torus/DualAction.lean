/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.GaloisModule
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Functoriality
public import TauCeti.RepresentationTheory.ToMultiplicative
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Rational
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The dual group of a torus with its Galois action

Let `T` be a torus over a field `k`, not necessarily split. Its dual group over a commutative ring
`R` is the split torus `D(X_*(T))` with character group the cocharacter lattice of `T`, that is with
coordinate ring `R[X_*(T)]`. The absolute Galois group of `k` acts on it through its action on
`X_*(T)`. This file defines this action. It is trivial exactly when `T` is split.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.dualAction`: the Galois action on the dual group of a torus.
* `TauCeti.TorusCommHopfAlgCat.dualSign`: the determinant of the Galois action on the cocharacter
  lattice, a character with values `±1`.

## Main results

* `TauCeti.TorusCommHopfAlgCat.dualAction_eq_one_iff`: the action is trivial if and only if the
  torus is split.
* `TauCeti.TorusCommHopfAlgCat.isOpen_ker_dualAction`: the action has open kernel.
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

/-- **The Galois action on the dual group of a torus is trivial exactly when the torus is
split.** -/
theorem dualAction_eq_one_iff [Nontrivial R] :
    T.dualAction R = 1 ↔ splitTorusCommHopfAlgProperty k T.obj := by
  rw [splitTorusCommHopfAlgProperty_iff_forall_smul_cocharacter_eq, ← MonoidHom.ker_eq_top_iff,
    Subgroup.eq_top_iff']
  exact forall_congr' fun _ ↦ mem_ker_dualAction_iff

/-- **The Galois action on the dual group of a torus has open kernel**, since every cocharacter is
defined over a finite extension. -/
theorem isOpen_ker_dualAction :
    IsOpen ((T.dualAction R).ker : Set (Field.absoluteGaloisGroup k)) := by
  have := cocharacterLattice_module_finite T
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ)
    (M := cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T))
  -- An element fixing the finitely many generators in `s` fixes every cocharacter.
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) <| Filter.mem_of_superset
    ((isOpen_biInter_finset fun y (_ : y ∈ s) ↦
      stabilizer_cocharacterLattice_isOpen _ y).mem_nhds (by simp)) fun σ hσ ↦ ?_
  refine MonoidHom.ker_le_ker_diagonalizableAction _ R (MulEquiv.ext fun y ↦ ?_)
  have h : cocharacterGaloisRepresentation _ σ = LinearMap.id :=
    LinearMap.ext_on hs fun y hy ↦ Set.mem_iInter₂.1 hσ y hy
  simp [h]

section Sign

/-- The sign character of a torus: the determinant of the action of the absolute Galois group on
its cocharacter lattice. -/
noncomputable def dualSign : Field.absoluteGaloisGroup k →* ℤˣ :=
  (LinearMap.det.comp (cocharacterGaloisRepresentation
    (toMultiplicativeTypeCommHopfAlgCat T))).toHomUnits

@[simp]
theorem coe_dualSign (σ : Field.absoluteGaloisGroup k) :
    (T.dualSign σ : ℤ) = LinearMap.det (cocharacterGaloisRepresentation
      (toMultiplicativeTypeCommHopfAlgCat T) σ) := (rfl)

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
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hT with h | h
  · have := Module.finrank_zero_iff.1 h
    exact Subsingleton.elim _ _
  · rw [coe_dualSign]
    exact LinearMap.apply_eq_det_smul_of_finrank_eq_one h _ y

/-- **The sign character of a torus of rank at most one is trivial exactly when the torus is
split.** -/
theorem dualSign_eq_one_iff : T.dualSign = 1 ↔ splitTorusCommHopfAlgProperty k T.obj := by
  rw [splitTorusCommHopfAlgProperty_iff_forall_smul_cocharacter_eq]
  refine ⟨fun h σ y ↦ ?_, fun h ↦ MonoidHom.ext fun σ ↦ Units.ext ?_⟩
  · rw [cocharacterLattice_smul_def, cocharacterGaloisRepresentation_eq_dualSign_smul hT, h]
    simp
  · have hσ : cocharacterGaloisRepresentation _ σ = LinearMap.id := LinearMap.ext (h σ)
    rw [coe_dualSign, hσ, LinearMap.det_id]
    rfl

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

end TauCeti.TorusCommHopfAlgCat
