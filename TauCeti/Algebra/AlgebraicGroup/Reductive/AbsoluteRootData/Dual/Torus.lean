/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.DualAction

/-!
# The dual torus of an absolute root datum

Let `G` be a reductive group over a field `k` with an absolute root datum `(X, Φ, Y, Φ^∨)` and a
base. The dual group of `G` over a commutative ring `R` has a split maximal torus with character
lattice `Y`, that is with coordinate ring `R[Y]`. The Galois action on the based root datum gives an
action of the absolute Galois group on `Y`, and so on this torus. This is the restriction to the
maximal torus of the action on the dual group that preserves a pinning.

If the Galois action on the characters of the maximal torus of `G` preserves the base, for example
if `G` is a torus, then this is the dual group of the maximal torus of `G` with its Galois action.

## Main definitions

* `TauCeti.AbsoluteRootData.dualTorusAction`: the Galois action on the dual torus.
* `TauCeti.AbsoluteRootData.dualTorusSplittingAction`: the action of the Galois group of the
  splitting field.
* `TauCeti.AbsoluteRootData.dualCharacterMulEquiv`: the characters of the maximal torus of the dual
  group are the cocharacters of the maximal torus of `G`.

## Main results

* `TauCeti.AbsoluteRootData.dualTorusAction_factor`: the action factors through the Galois
  group of the splitting field. This is the input for the finite forms of the L-group.
* `TauCeti.AbsoluteRootData.ker_dualTorusAction`: over a nontrivial ring, the kernel of the action
  is that of the action on the based root datum.
* `TauCeti.AbsoluteRootData.dualTorusAction_hom_comp_mapDomain_cocharacterEquiv`: the comparison
  with the dual group of the maximal torus.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)
  (R : Type*) [CommRing R]

/-- **The Galois action on the dual torus** of an absolute root datum: the absolute Galois group
acts on `R[Y]` through its action on the coweights of the based root datum. -/
noncomputable abbrev dualTorusAction : Field.absoluteGaloisGroup k →*
    Aut (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative Y))) :=
  (D.rootDatum.dualGaloisRepresentation D.galoisAction).toMulAut.diagonalizableAction R

/-- The action of the Galois group of the splitting field on the dual torus. -/
noncomputable abbrev dualTorusSplittingAction : Gal(D.splittingField/k) →*
    Aut (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative Y))) :=
  (D.rootDatum.dualGaloisRepresentation D.splittingAction).toMulAut.diagonalizableAction R

/-- **The Galois action on the dual torus factors through the Galois group of the splitting
field.** -/
theorem dualTorusAction_factor :
    D.dualTorusAction R = (D.dualTorusSplittingAction R).comp D.restrictSplittingField := by
  rw [dualTorusSplittingAction, ← MonoidHom.diagonalizableAction_comp, dualTorusAction]
  congr 1
  ext σ y
  simp [RootPairing.dualGaloisAction_apply]

/-- The Galois elements acting trivially on the based root datum act trivially on the dual
torus. -/
theorem ker_galoisAction_le_ker_dualTorusAction :
    D.galoisAction.ker ≤ (D.dualTorusAction R).ker := fun σ hσ ↦ by
  rw [MonoidHom.mem_ker] at hσ
  refine MonoidHom.ker_le_ker_diagonalizableAction _ R (MulEquiv.ext fun y ↦ ?_)
  simp [RootPairing.dualGaloisAction_apply, hσ]

/-- **Over a nontrivial ring, a Galois element acts trivially on the dual torus exactly when it acts
trivially on the based root datum.** -/
theorem ker_dualTorusAction [Nontrivial R] : (D.dualTorusAction R).ker = D.galoisAction.ker := by
  refine le_antisymm (fun σ hσ ↦ ?_) (D.ker_galoisAction_le_ker_dualTorusAction R)
  rw [dualTorusAction, MonoidHom.ker_diagonalizableAction, MonoidHom.mem_ker] at hσ
  -- An automorphism of a root datum is determined by its action on the coweights.
  rw [← RootPairing.ker_dualGaloisAction, MonoidHom.mem_ker]
  refine RootPairing.Equiv.weightHom_injective _ (LinearEquiv.ext fun y ↦ ?_)
  simpa using DFunLike.congr_fun hσ (.ofAdd y)

/-- **The Galois action on the dual torus has open kernel.** -/
theorem isOpen_ker_dualTorusAction :
    IsOpen ((D.dualTorusAction R).ker : Set (Field.absoluteGaloisGroup k)) :=
  Subgroup.isOpen_mono (D.ker_galoisAction_le_ker_dualTorusAction R) D.isOpen_ker_galoisAction

/-- The Galois action on the dual torus is trivial if the torus of `G` splits over the base
field. -/
theorem dualTorusAction_eq_one_of_split (h : splitTorusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient H D.torus)) : D.dualTorusAction R = 1 :=
  MonoidHom.ext fun σ ↦ D.ker_galoisAction_le_ker_dualTorusAction R <| by
    rw [MonoidHom.mem_ker, D.galoisAction_eq_one_of_split h, one_apply]

/-- **The dual torus is the dual group of the maximal torus** if the Galois action on the characters
of the maximal torus preserves the base. The identification of the coweights with the cocharacters
then commutes with the two Galois actions. -/
theorem dualTorusAction_hom_comp_mapDomain_cocharacterEquiv {Y : Type u} [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y)
    (h : ∀ σ, D.torusGaloisAction σ ∈ D.base.basedAut) (σ : Field.absoluteGaloisGroup k) :
    (D.dualTorusAction R σ).asIso.hom ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom
        R D.cocharacterEquiv.toLinearMap.toAddMonoidHom.toMultiplicative) =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom
        R D.cocharacterEquiv.toLinearMap.toAddMonoidHom.toMultiplicative) ≫
        (D.torusObj.dualAction R σ).asIso.hom := by
  refine MonoidHom.diagonalizableAction_hom_comp_mapDomain R fun y ↦ ?_
  simpa using D.cocharacterEquiv_dualGaloisAction_galoisAction_smul (h σ) y.toAdd

section DualGroup

open TorusCommHopfAlgCat

variable {G : FiniteTypeCommHopfAlgCat.{u, u} k} (D : AbsoluteRootData G ι X Y)
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r}
  (N : p.torus.RootModel p.borel D.base.flip)

/-- The characters of the maximal torus of the dual group of `G` are the cocharacters of the maximal
torus of `G`. -/
noncomputable def dualCharacterMulEquiv : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ≃*
    Multiplicative (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat D.torusObj)) :=
  AddEquiv.toMultiplicative (N.characterEquiv.symm.trans D.cocharacterEquiv).toAddEquiv

@[simp]
theorem dualCharacterMulEquiv_ofAdd_characterEquiv (y : Y) :
    D.dualCharacterMulEquiv N (.ofAdd (N.characterEquiv y)) = .ofAdd (D.cocharacterEquiv y) := by
  simp [dualCharacterMulEquiv]

end DualGroup

end TauCeti.AbsoluteRootData
