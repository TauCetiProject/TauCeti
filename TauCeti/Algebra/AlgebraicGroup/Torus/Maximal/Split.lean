/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.CharacterLattice
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange

/-!
# Maximal tori over an algebraically closed field are chosen split maximal tori

Over an algebraically closed field `k` every torus is split
(`TauCeti.torusCommHopfAlgProperty.split`), and a maximal torus stays maximal after every
extension of `k` (`TauCeti.HopfIdeal.IsMaximalTorus.baseChange`), in particular on every geometric
fibre. So a maximal torus of an affine group of finite type over `k` is the torus of a
`TauCeti.SplitMaximalTorus`, whose rank is the rank of the character lattice of the torus. Since
maximal tori exist (`TauCeti.HopfIdeal.exists_isMaximalTorus`), every affine group of finite type
over `k` has a chosen split maximal torus.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus.exists_splitMaximalTorus`: over an algebraically closed
  field, every maximal torus is the torus of a chosen split maximal torus, whose rank is the rank
  of the character lattice of the torus.
* `TauCeti.SplitMaximalTorus.isMaximalTorus`: conversely, a chosen split maximal torus is a maximal
  torus.
* `TauCeti.SplitMaximalTorus.exists_nonempty_of_isAlgClosed`: every affine group of finite type
  over an algebraically closed field has a chosen split maximal torus of some rank.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H]

/-- **Every maximal torus over an algebraically closed field is a chosen split maximal torus.**
If `I` cuts out a maximal torus `T` of an affine group of finite type over an algebraically
closed field `k`, then `T` is the torus of a `SplitMaximalTorus` whose rank is the rank of the
character lattice of `T`. Maximality on every geometric fibre is
`TauCeti.HopfIdeal.IsMaximalTorus.baseChange`. -/
theorem HopfIdeal.IsMaximalTorus.exists_splitMaximalTorus {I : HopfIdeal k H}
    (hI : HopfIdeal.IsMaximalTorus k H I) :
    ∃ T : SplitMaximalTorus k H
        (Module.finrank ℤ (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H I))),
      T.definingIdeal = I := by
  have hT := ((HopfIdeal.isMaximalTorus_iff _ _ _).mp hI).1
  obtain ⟨s, ⟨q⟩⟩ :=
    (splitTorusCommHopfAlgProperty_iff k _).mp (torusCommHopfAlgProperty.split k _ hT)
  -- The rank of the character lattice of the quotient is the rank `s` of the splitting.
  let e : CommHopfAlgCat.quotient H I ≅ _ := ((ObjectProperty.ι _).mapIso q).symm
  have hs : Module.finrank ℤ
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H I)) = s := by
    rw [((CommHopfAlgCat.additiveCharacterLinearEquiv e).trans
      (SplitTorus.characterLatticeEquiv k (ULift.{u} (Fin s))).toIntLinearEquiv).finrank_eq,
      Module.finrank_finsupp_self, Fintype.card_ulift, Fintype.card_fin]
  subst hs
  refine ⟨⟨CommHopfAlgCat.mkQuotient H I ≫ e.hom, CommHopfAlgCat.mkQuotient_comp_hom_surjective e,
    fun K _ _ _ ↦ ?_⟩, HopfIdeal.ext fun x ↦ ?_⟩
  · rw [CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom]
    exact hI.baseChange K
  · rw [SplitMaximalTorus.mem_definingIdeal, ← HopfIdeal.mem_kerOfSurjective _
      (CommHopfAlgCat.mkQuotient_comp_hom_surjective e),
      CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom]

/-- A chosen split maximal torus over an algebraically closed field is a maximal torus. -/
theorem SplitMaximalTorus.isMaximalTorus (T : SplitMaximalTorus k H r) :
    HopfIdeal.IsMaximalTorus k H T.definingIdeal := by
  let e : FiniteTypeCommHopfAlgCat.of k H ≅
      FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H) :=
    ObjectProperty.isoMk _ (CommHopfAlgCat.baseChangeSelfIso H).symm
  have h := (T.isMaximalTorus_geometricFiber k).comapOfIso e
  have hT := congrArg SplitMaximalTorus.definingIdeal T.comapOfIso_baseChange_self
  rw [SplitMaximalTorus.definingIdeal_comapOfIso, SplitMaximalTorus.definingIdeal_baseChange] at hT
  rw [← hT]
  exact h

/-- **Every affine group of finite type over an algebraically closed field has a chosen split
maximal torus** of some rank. -/
theorem SplitMaximalTorus.exists_nonempty_of_isAlgClosed :
    ∃ r : ℕ, Nonempty (SplitMaximalTorus k H r) :=
  let ⟨_, hI⟩ := HopfIdeal.exists_isMaximalTorus
    (⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ : FiniteTypeCommHopfAlgCat k)
  let ⟨T, _⟩ := hI.exists_splitMaximalTorus
  ⟨_, ⟨T⟩⟩

end TauCeti
