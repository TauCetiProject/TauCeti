/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Specialization
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Lattice
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# Existence of chosen split maximal tori

Over an algebraically closed field `k` every torus is split
(`TauCeti.torusCommHopfAlgProperty.split`), and a maximal torus stays maximal after every
extension of `k` (`TauCeti.HopfIdeal.IsMaximalTorus.baseChange`), in particular on every geometric
fibre. So a maximal torus of an affine group of finite type over `k` is the torus of a
`TauCeti.SplitMaximalTorus`, whose rank is the rank of the character lattice of the torus. Since
maximal tori exist (`TauCeti.HopfIdeal.exists_isMaximalTorus`), every affine group of finite type
over `k` has a chosen split maximal torus.

Over an arbitrary field `F` an affine group of finite type need not have a split maximal torus, but
it acquires one over a finite extension of `F`: the closed immersion of a split maximal torus of
the group over an algebraic closure of `F` is given by finitely many coefficients.

## Main declarations

* `TauCeti.HopfIdeal.exists_splitMaximalTorus_of_splitTorus`: over any field, a split torus which is
  maximal over an algebraic closure is the torus of a chosen split maximal torus.
* `TauCeti.HopfIdeal.exists_splitMaximalTorus_of_splitTorus_baseChange`: the same after an extension
  of the field, for a torus defined over the ground field.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_splitMaximalTorus`: over an algebraically closed
  field, every maximal torus is the torus of a chosen split maximal torus, whose rank is the rank
  of the character lattice of the torus.
* `TauCeti.SplitMaximalTorus.isMaximalTorus_definingIdeal`: conversely, over any field, a chosen
  split maximal torus is a maximal torus.
* `TauCeti.torusCommHopfAlgProperty.splitTorusCommHopfAlgProperty_iff_exists_splitMaximalTorus`: a
  torus over a field is split exactly when it has a chosen split maximal torus.
* `TauCeti.SplitMaximalTorus.exists_nonempty_of_isAlgClosed`: every affine group of finite type
  over an algebraically closed field has a chosen split maximal torus of some rank.
* `TauCeti.SplitMaximalTorus.exists_finiteGalois_definingIdeal_eq`: a maximal torus over the
  algebraic closure which is defined over the ground field is the torus of a chosen split maximal
  torus over a finite Galois extension.
* `TauCeti.SplitMaximalTorus.exists_finiteDimensional_descent`: a split maximal torus over an
  algebraic extension is the base change of one over a finite extension of the ground field.
* `TauCeti.SplitMaximalTorus.exists_finiteDimensional_nonempty_baseChange`: every affine group of
  finite type over a field has a split maximal torus over a finite extension.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H]

omit [IsAlgClosed k] in
/-- **A geometrically maximal split torus is a chosen split maximal torus.** Let `I` cut out a
closed subgroup `T` of an affine group of finite type over a field `k`. If `T` is a split torus, and
becomes a maximal torus over some algebraically closed algebraic extension `Ω` of `k`, then
`T` is the torus of a `SplitMaximalTorus` whose rank is the rank of the character lattice of `T`.
Maximality on every geometric fibre is
`TauCeti.HopfIdeal.IsMaximalTorus.baseChange_of_baseChange_of_isAlgClosed`. -/
theorem HopfIdeal.exists_splitMaximalTorus_of_splitTorus {I : HopfIdeal k H} {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
    (hT : splitTorusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I))
    (hI : HopfIdeal.IsMaximalTorus Ω (CommHopfAlgCat.baseChange (K := Ω) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := Ω) I)) :
    ∃ T : SplitMaximalTorus k H
        (Module.finrank ℤ (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H I))),
      T.definingIdeal = I := by
  obtain ⟨s, ⟨q⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).mp hT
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
    exact hI.baseChange_of_baseChange_of_isAlgClosed K
  · rw [SplitMaximalTorus.mem_definingIdeal, ← HopfIdeal.mem_kerOfSurjective _
      (CommHopfAlgCat.mkQuotient_comp_hom_surjective e),
      CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom]

/-- **Every maximal torus over an algebraically closed field is a chosen split maximal torus.**
If `I` cuts out a maximal torus `T` of an affine group of finite type over an algebraically
closed field `k`, then `T` is the torus of a `SplitMaximalTorus` whose rank is the rank of the
character lattice of `T`. -/
theorem HopfIdeal.IsMaximalTorus.exists_splitMaximalTorus {I : HopfIdeal k H}
    (hI : HopfIdeal.IsMaximalTorus k H I) :
    ∃ T : SplitMaximalTorus k H
        (Module.finrank ℤ (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H I))),
      T.definingIdeal = I :=
  HopfIdeal.exists_splitMaximalTorus_of_splitTorus (torusCommHopfAlgProperty.split k _ hI.torus)
    (hI.baseChange k)

omit [IsAlgClosed k] in
/-- A chosen split maximal torus over a field is a maximal torus. -/
theorem SplitMaximalTorus.isMaximalTorus_definingIdeal {r : ℕ} (T : SplitMaximalTorus k H r) :
    HopfIdeal.IsMaximalTorus k H T.definingIdeal :=
  HopfIdeal.isMaximalTorus_of_baseChange (K := AlgebraicClosure k) T.definingIdeal _ (Iso.refl _)
    (T.splitTorus_quotient.torus k _) (HopfIdeal.map_id _)
    (T.isMaximalTorus_geometricFiber (AlgebraicClosure k))

omit [IsAlgClosed k] in
/-- A torus over a field is split exactly when it has a chosen split maximal torus of some rank. -/
theorem torusCommHopfAlgProperty.splitTorusCommHopfAlgProperty_iff_exists_splitMaximalTorus
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T) :
    splitTorusCommHopfAlgProperty k T ↔ ∃ r : ℕ, Nonempty (SplitMaximalTorus k T.obj r) := by
  constructor
  · rw [splitTorusCommHopfAlgProperty_iff]
    rintro ⟨r, ⟨i⟩⟩
    let e := (ObjectProperty.ι _).mapIso i
    have he : Function.Bijective e.inv.hom := ConcreteCategory.bijective_of_isIso e.inv
    refine ⟨r, ⟨⟨e.inv, he.2, fun K _ _ _ ↦ ?_⟩⟩⟩
    rw [(HopfIdeal.kerOfSurjective_eq_bot_iff _ he.2).mpr he.1]
    exact HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_bot hT K
  · rintro ⟨r, ⟨S⟩⟩
    have hbot : S.definingIdeal = ⊥ := le_bot_iff.mp
      (((HopfIdeal.isMaximalTorus_iff _ _ _).mp S.isMaximalTorus_definingIdeal).2 ⊥
        (HopfIdeal.isMaximalTorus_bot hT).torus bot_le)
    have hS := S.splitTorus_quotient
    rw [hbot] at hS
    exact (splitTorusCommHopfAlgProperty k).prop_of_iso
      (FiniteTypeCommHopfAlgCat.quotientBotIso T) hS

/-- **Every affine group of finite type over an algebraically closed field has a chosen split
maximal torus** of some rank. -/
theorem SplitMaximalTorus.exists_nonempty_of_isAlgClosed :
    ∃ r : ℕ, Nonempty (SplitMaximalTorus k H r) :=
  let ⟨_, hI⟩ := HopfIdeal.exists_isMaximalTorus
    (⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ : FiniteTypeCommHopfAlgCat k)
  let ⟨T, _⟩ := hI.exists_splitMaximalTorus
  ⟨_, ⟨T⟩⟩

section Descent

variable {F : Type u} [Field F] {G : CommHopfAlgCat.{u} F} [Algebra.FiniteType F G]

/-- **A geometrically maximal torus which splits over `K` is the torus of a chosen split maximal
torus over `K`.** Let `I` cut out a closed subgroup of an affine group `G` of finite type over a
field `F` which is a maximal torus of `G` over the algebraic closure of `F`, and let `K` be an
extension of `F` in this algebraic closure. If the subgroup becomes a split torus over `K`, then its
base change is the torus of a chosen split maximal torus of `G_K`. -/
theorem HopfIdeal.exists_splitMaximalTorus_of_splitTorus_baseChange {I : HopfIdeal F G}
    (hI : HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure F) G)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I)) {K : Type u} [Field K]
    [Algebra F K] [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    (hK : splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K)
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of F G) I))) :
    ∃ (r : ℕ) (T : SplitMaximalTorus K (CommHopfAlgCat.baseChange (K := K) G) r),
      T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := K) I :=
  have : Algebra.IsAlgebraic K (AlgebraicClosure F) := .tower_top (K := F) K
  ⟨_, HopfIdeal.exists_splitMaximalTorus_of_splitTorus
    ((splitTorusCommHopfAlgProperty K).prop_of_iso
      (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := K) I).symm) hK)
    ((HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff
      (E := K) (AlgebraicClosure F)).mpr hI)⟩

/-- **A geometrically maximal torus splits over a finite Galois extension.** Let `I` cut out
a closed subgroup of an affine group `G` of finite type over a field `F` which is a maximal torus of
`G` over the algebraic closure of `F`. Then there is a finite Galois extension `E` of `F` over which
this subgroup is the torus of a chosen split maximal torus of `G_E`. -/
theorem SplitMaximalTorus.exists_finiteGalois_definingIdeal_eq {I : HopfIdeal F G}
    (hI : HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure F) G)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I)) :
    ∃ (E : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (r : ℕ)
      (T : SplitMaximalTorus E (CommHopfAlgCat.baseChange (K := E) G) r),
      T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := E) I := by
  obtain ⟨E, hE⟩ := (torusCommHopfAlgProperty.of_quotient_baseChangeHopfIdeal
    (H := FiniteTypeCommHopfAlgCat.of F G) hI.torus).exists_finiteGalois_split
  exact ⟨E, HopfIdeal.exists_splitMaximalTorus_of_splitTorus_baseChange hI hE⟩

/-- **A split maximal torus over an algebraic extension is defined over a finite extension.** Let
`G` be an affine group of finite type over a field `F`, and `Ω` an algebraic extension of `F`. Every
parametrized split maximal torus of `G_Ω` is the base change of a parametrized split maximal torus
of `G_L`, for some finite subextension `L` of `Ω / F`. -/
theorem SplitMaximalTorus.exists_finiteDimensional_descent {Ω : Type u} [Field Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] {r : ℕ}
    (T : SplitMaximalTorus Ω (CommHopfAlgCat.baseChange (K := Ω) G) r) :
    ∃ (L : IntermediateField F Ω) (_ : FiniteDimensional F L)
      (T' : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) G) r),
      (T'.baseChange Ω).comapOfIso (CommHopfAlgCat.baseChangeTowerIso (E := L) F Ω G).symm = T := by
  -- The coordinate map is defined over a finitely generated subalgebra, which is a finite field
  -- extension of `F` because `Ω` is algebraic.
  obtain ⟨L, hL, φ, hφ, hbase⟩ : ∃ (L : IntermediateField F Ω) (_ : FiniteDimensional F L)
      (φ : CommHopfAlgCat.baseChange (K := L) G ⟶ (DiagonalizableGroup.coordinateRing L
        (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj), Function.Surjective φ.hom ∧
      (CommHopfAlgCat.baseChangeTowerIso (E := L) F Ω G).inv ≫
        CommHopfAlgCat.baseChangeMap (K := Ω) φ ≫
          (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso L Ω _).hom = T.coordinateMap := by
    obtain ⟨A, hA, φ, hφ, hbase⟩ :=
      DiagonalizableGroup.exists_fg_subalgebra_descent T.coordinateMap
    have : Algebra.FiniteType F A := A.fg_iff_finiteType.mp hA
    -- `A.toIntermediateField'` has the same carrier and ring operations as `A` by definition, so
    -- `φ` and the two facts about it are also statements over this intermediate field.
    exact ⟨A.toIntermediateField' (Subalgebra.isField_of_algebraic A),
      Algebra.IsIntegral.finite (R := F) (A := A), φ, hφ T.surjective, hbase⟩
  -- The descended torus is maximal over an algebraic closure of `Ω`, which is algebraic over `L`.
  -- So it is maximal over every extension of `L`.
  let e := CommHopfAlgCat.baseChangeTowerIso (E := L) F Ω G
  have hideal : (T.comapOfIso e).definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := Ω)
      (HopfIdeal.kerOfSurjective φ.hom hφ) := by
    rw [definingIdeal_comapOfIso, T.definingIdeal_eq_kerOfSurjective,
      ← CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective e _ hφ T.surjective hbase,
      HopfIdeal.comapOfSurjective_map_of_bijective _ _ (ConcreteCategory.bijective_of_isIso _)]
  have hmax := (T.comapOfIso e).isMaximalTorus_geometricFiber (AlgebraicClosure Ω)
  rw [hideal, HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff] at hmax
  have : Algebra.IsAlgebraic L (AlgebraicClosure Ω) := .trans L Ω _
  refine ⟨L, hL, ⟨φ, hφ, fun K _ _ _ ↦ hmax.baseChange_of_baseChange_of_isAlgClosed K⟩, ?_⟩
  ext1
  rw [comapOfIso_coordinateMap, baseChange_coordinateMap, Iso.symm_hom, hbase]

variable (F G) in
/-- **Every affine group of finite type over a field acquires a split maximal torus over a finite
extension** of the field. -/
theorem SplitMaximalTorus.exists_finiteDimensional_nonempty_baseChange :
    ∃ (L : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F L) (r : ℕ),
      Nonempty (SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) G) r) :=
  let ⟨r, ⟨T⟩⟩ := exists_nonempty_of_isAlgClosed
    (k := AlgebraicClosure F) (H := CommHopfAlgCat.baseChange (K := AlgebraicClosure F) G)
  let ⟨L, hL, T', _⟩ := T.exists_finiteDimensional_descent
  ⟨L, hL, r, ⟨T'⟩⟩

end Descent

end TauCeti
