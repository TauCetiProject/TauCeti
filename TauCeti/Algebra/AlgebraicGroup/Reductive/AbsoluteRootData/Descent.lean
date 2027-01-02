/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.HasRootDatum
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.FiniteField
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Absolute root data from root data over the algebraic closure

Let `G = Spec H` be a reductive group over a field `k`, which need not be split. Over the algebraic
closure `K` of `k` the group has a split maximal torus with a based root datum. This file descends
these data to an absolute root datum of `G` in the sense of `TauCeti.AbsoluteRootData`, whose torus
is defined over `k`, and with it to an action of the absolute Galois group on the based root datum.

The data over `K` are given by a homomorphism `π` from the coordinate algebra of `G_K` to the group
algebra of `X`, the coordinate map of a closed immersion `D(X) → G_K` onto a maximal torus, and by a
based root datum `(P, b)` with weight lattice `X`. The roots of `P` have to be the nontrivial
weights of `D(X)` on the Lie algebra, and the reflections in the simple roots have to be induced by
points normalizing `D(X)`. Nothing is asked of the Galois group: the subgroup `D(X)` need not be
stable under it.

Let `T` be a torus of `G` over `k` which is maximal over `K`. Then `T_K` and `D(X)` are conjugate by
a point `g` of `G_K`, and conjugation by `g` identifies the characters of `T_K` with `X`. Through
this identification `P` and `b` belong to an absolute root datum with torus `T`. Another choice of
`g` or of `T` does not change the resulting Galois action on `X`: an absolute root datum conjugate
to `π` has an action which depends only on `π` and on the simple roots. Over a field of
characteristic zero and over a finite field a torus `T` always exists.

## Main definitions

* `TauCeti.AbsoluteRootData.IsConjugateTo`: an absolute root datum is conjugate to a closed
  immersion `D(X) → G_K`.
* `TauCeti.AbsoluteRootData.ofConjugation`: the absolute root datum with a given torus over `k`, and
  with a given based root datum of a maximal torus over the algebraic closure, for a given
  identification of the characters of the two tori.

## Main results

* `TauCeti.AbsoluteRootData.exists_torus_eq_isConjugateTo` and
  `TauCeti.AbsoluteRootData.exists_torus_eq_isConjugateTo_iff`: every torus over `k` which is
  maximal over the algebraic closure belongs to an absolute root datum with the given based root
  datum, and the conditions on the latter are necessary.
* `TauCeti.AbsoluteRootData.exists_isConjugateTo_of_charZero` and
  `TauCeti.AbsoluteRootData.exists_isConjugateTo_of_finite`: over a field of characteristic zero and
  over a finite field, the given based root datum is that of an absolute root datum.
* `TauCeti.AbsoluteRootData.exists_torus_eq_isConjugateTo_of_hasRootDatum`,
  `TauCeti.AbsoluteRootData.exists_isConjugateTo_of_hasRootDatum_of_charZero` and
  `TauCeti.AbsoluteRootData.exists_isConjugateTo_of_hasRootDatum_of_finite`: the same for the root
  datum of a split maximal torus of `G` over an algebraic extension of `k`.
* `TauCeti.AbsoluteRootData.IsConjugateTo.weightEquiv_comparison` and
  `TauCeti.AbsoluteRootData.IsConjugateTo.galoisAction_smul_eq`: the canonical comparison of two
  absolute root data which are conjugate to the same `π` and have the same simple roots is the
  identity on `X`, and their Galois actions on `X` agree.

## References

* A. Borel, *Automorphic L-functions*, §1.
* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10 and §21.1.
-/

public section

open CategoryTheory RootPairing
open scoped TensorProduct

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- An absolute root datum `D` of `G` is **conjugate to** `π`, the coordinate map of a homomorphism
`D(X) → G` over the algebraic closure, if conjugation by a point of `G` over the algebraic closure
carries the torus of `D` to the image of `D(X)`, and identifies its characters with `X` in the same
way as `D` does. -/
def IsConjugateTo (D : AbsoluteRootData H ι X Y)
    (π : AlgebraicClosure k ⊗[k] H.obj →ₐc[AlgebraicClosure k]
      MonoidAlgebra (AlgebraicClosure k) (Multiplicative X)) : Prop :=
  π.IsConjugationEquiv D.torusRestriction
    (AddEquiv.toMultiplicativeLeft D.characterEquiv.toAddEquiv)

/-- An absolute root datum is conjugate to `π` exactly when its identification of the weights with
the characters of the torus is induced by conjugation. -/
theorem isConjugateTo_iff {D : AbsoluteRootData H ι X Y}
    {π : AlgebraicClosure k ⊗[k] H.obj →ₐc[AlgebraicClosure k]
      MonoidAlgebra (AlgebraicClosure k) (Multiplicative X)} :
    D.IsConjugateTo π ↔ π.IsConjugationEquiv D.torusRestriction
      (AddEquiv.toMultiplicativeLeft D.characterEquiv.toAddEquiv) :=
  Iff.rfl

/-- An absolute root datum is conjugate to the inclusion of its own torus, with the characters
relabelled by the weights. -/
theorem isConjugateTo_torusRestriction (D : AbsoluteRootData H ι X Y) :
    D.IsConjugateTo ((MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure k) (AlgebraicClosure k)
      (AddEquiv.toMultiplicativeLeft D.characterEquiv.toAddEquiv).symm).toBialgHom.comp
        D.torusRestriction) := by
  rw [isConjugateTo_iff]
  simpa only [MulEquiv.symm_symm] using (BialgHom.isConjugationEquiv_domCongr D.torusRestriction
    (AddEquiv.toMultiplicativeLeft D.characterEquiv.toAddEquiv).symm).symm

namespace IsConjugateTo

variable {D : AbsoluteRootData H ι X Y}
  {π : AlgebraicClosure k ⊗[k] H.obj →ₐc[AlgebraicClosure k]
    MonoidAlgebra (AlgebraicClosure k) (Multiplicative X)}

/-- If an absolute root datum is conjugate to `π`, then `π` is surjective. -/
theorem surjective (h : D.IsConjugateTo π) : Function.Surjective π :=
  (isConjugateTo_iff.mp h).surjective D.torusRestriction_surjective

/-- If an absolute root datum is conjugate to `π`, then `π` cuts out a maximal torus. -/
theorem isMaximalTorus_kerOfSurjective (h : D.IsConjugateTo π) :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (HopfIdeal.kerOfSurjective (K := MonoidAlgebra (AlgebraicClosure k) (Multiplicative X))
        π h.surjective) := by
  obtain ⟨g, hg⟩ := (isConjugateTo_iff.mp h).exists_kerOfSurjective_eq_conjugate h.surjective
    D.torusRestriction_surjective
  rw [hg]
  exact D.isMaximalTorus_kerOfSurjective_torusRestriction.conjugate g

/-- If an absolute root datum is conjugate to `π`, then its roots are the nontrivial adjoint weights
of `π`. -/
theorem range_root_eq (h : D.IsConjugateTo π) :
    Set.range (fun i ↦ Multiplicative.ofAdd (D.rootDatum.root i)) =
      Derivation.nontrivialAdjointWeights π := by
  ext x
  have hx := D.torus.mem_absoluteRoots_iff D.isTorus (χ := D.characterEquiv x.toAdd)
  rw [← torusRestriction_def, D.mem_absoluteRoots_iff] at hx
  rw [← (isConjugateTo_iff.mp h).apply_mem_nontrivialAdjointWeights_iff,
    AddEquiv.toMultiplicativeLeft_apply_apply, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, ← hx]
  simp [← Multiplicative.toAdd.injective.eq_iff]

/-- If an absolute root datum is conjugate to `π`, then its reflections belong to the Weyl group of
`π`. -/
theorem exists_mem_weylGroup_reflection (h : D.IsConjugateTo π) (i : ι) :
    ∃ w ∈ BialgHom.weylGroup π h.surjective,
      ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (D.rootDatum.reflection i x) := by
  refine ⟨AddEquiv.toMultiplicative (D.rootDatum.reflection i).toAddEquiv, ?_, fun x ↦ by simp⟩
  rw [← (isConjugateTo_iff.mp h).symm_trans_trans_mem_weylGroup_iff h.surjective
    D.torusRestriction_surjective]
  have hi := D.characterMulEquiv_reflection_mem_absoluteWeylGroup i
  rw [HopfIdeal.absoluteWeylGroup_def] at hi
  simp only [torusRestriction_def]
  convert hi using 1
  exact ((D.characterMulEquiv_eq_iff D).mpr fun x ↦ by simp).symm

end IsConjugateTo

section Construction

variable (hH : reductiveCommHopfAlgProperty k H) {T : HopfIdeal k H.obj}
  (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
    (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
    (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T))
  {P : RootDatum ι X Y} (b : P.Base)
  {π : AlgebraicClosure k ⊗[k] H.obj →ₐc[AlgebraicClosure k]
    MonoidAlgebra (AlgebraicClosure k) (Multiplicative X)}
  (hπ : Function.Surjective π)
  (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (P.root i)) =
    Derivation.nontrivialAdjointWeights π)
  (hrefl : ∀ i ∈ b.support, ∃ w ∈ BialgHom.weylGroup π hπ,
    ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (P.reflection i x))
  {v : Multiplicative X ≃*
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)}
  (hv : π.IsConjugationEquiv ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
    (hT.of_baseChange_of_isAlgebraic.torus.multiplicativeType k
      _).span_groupLike_algebraicClosure_eq_top) v)
  (E : FiniteGaloisIntermediateField k (AlgebraicClosure k))
  (hE : splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E)
    (FiniteTypeCommHopfAlgCat.quotient H T)))

/-- **The absolute root datum given by a root datum over the algebraic closure.** Let `π` be the
coordinate map of a closed immersion `D(X) → G` over the algebraic closure, and let `P` be a root
datum with weight lattice `X` and base `b`, whose roots are the nontrivial adjoint weights of `π`
and whose simple reflections belong to the Weyl group of `π`. Let `T` be a torus of the reductive
group `G` over `k` which is maximal over the algebraic closure and which splits over `E`, and let
`v` be an isomorphism from `X` to the characters of `T` which is induced by conjugation. This is the
absolute root datum with torus `T`, root datum `P` and base `b`, with characters identified through
`v`. For the existence of `v` see `TauCeti.AbsoluteRootData.exists_torus_eq_isConjugateTo`. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def ofConjugation : AbsoluteRootData H ι X Y where
  reductive := hH
  torus := T
  isMaximalTorus_baseChange := hT
  rootDatum := P
  isReduced := by
    have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot.le
    exact b.isReduced
  base := b
  characterEquiv := (AddEquiv.toMultiplicativeLeft.symm v).toIntLinearEquiv
  image_range_root := by
    ext χ
    obtain ⟨x, rfl⟩ := (AddEquiv.toMultiplicativeLeft.symm v).surjective χ
    have h := hv.apply_mem_nontrivialAdjointWeights_iff (α := .ofAdd x)
    rw [← hroot] at h
    rw [HopfIdeal.mem_absoluteRoots_iff, AddEquiv.toMultiplicativeLeft_symm_apply_apply,
      toMul_ofMul, h]
    simp
  exists_reflection i := by
    have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot.le
    obtain ⟨w, hw, h⟩ := BialgHom.exists_mem_weylGroup_forall_ofAdd_smul π hπ b hrefl
      (RootPairing.weylGroup.ofIdx P i)
    refine ⟨(v.symm.trans w).trans v, ?_, fun x ↦ ?_⟩
    · rw [HopfIdeal.absoluteWeylGroup_def]
      exact (hv.symm_trans_trans_mem_weylGroup_iff hπ _).mpr hw
    · have hx : w (.ofAdd x) = .ofAdd (P.reflection i x) := by
        rw [h, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
      simp [← hx]
  splittingField := E
  split := hE

@[simp]
theorem torus_ofConjugation : (ofConjugation hH hT b hπ hroot hrefl hv E hE).torus = T := (rfl)

@[simp]
theorem rootDatum_ofConjugation : (ofConjugation hH hT b hπ hroot hrefl hv E hE).rootDatum = P :=
  (rfl)

@[simp]
theorem base_ofConjugation : (ofConjugation hH hT b hπ hroot hrefl hv E hE).base = b := (rfl)

@[simp]
theorem splittingField_ofConjugation :
    (ofConjugation hH hT b hπ hroot hrefl hv E hE).splittingField = E := (rfl)

/-- The character of a weight is its image under the given isomorphism `v`. -/
@[simp]
theorem characterEquiv_ofConjugation_apply (x : X) :
    (ofConjugation hH hT b hπ hroot hrefl hv E hE).characterEquiv x = .ofMul (v (.ofAdd x)) :=
  (rfl)

/-- The identification of the characters, as an isomorphism of multiplicative groups, is the given
isomorphism `v`. -/
@[simp]
theorem toMultiplicativeLeft_characterEquiv_ofConjugation :
    AddEquiv.toMultiplicativeLeft
      (ofConjugation hH hT b hπ hroot hrefl hv E hE).characterEquiv.toAddEquiv = v :=
  -- By definition `characterEquiv` is `AddEquiv.toMultiplicativeLeft.symm v`, as a linear map.
  AddEquiv.toMultiplicativeLeft.apply_symm_apply v

/-- The absolute root datum given by a root datum over the algebraic closure is conjugate to the
closed immersion from which it is constructed. -/
theorem isConjugateTo_ofConjugation :
    (ofConjugation hH hT b hπ hroot hrefl hv E hE).IsConjugateTo π := by
  rw [isConjugateTo_iff, toMultiplicativeLeft_characterEquiv_ofConjugation, torusRestriction_def]
  -- The torus of `ofConjugation` is `T` by definition. The types on both sides depend on it, so
  -- `torus_ofConjugation` cannot be used to rewrite the goal.
  exact hv

end Construction

section Existence

variable (hH : reductiveCommHopfAlgProperty k H) {P : RootDatum ι X Y} (b : P.Base)
  {π : AlgebraicClosure k ⊗[k] H.obj →ₐc[AlgebraicClosure k]
    MonoidAlgebra (AlgebraicClosure k) (Multiplicative X)}
  (hπ : Function.Surjective π)
  (hmax : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
    (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
    (HopfIdeal.kerOfSurjective (K := MonoidAlgebra (AlgebraicClosure k) (Multiplicative X)) π hπ))
  (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (P.root i)) =
    Derivation.nontrivialAdjointWeights π)
  (hrefl : ∀ i ∈ b.support, ∃ w ∈ BialgHom.weylGroup π hπ,
    ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (P.reflection i x))

include hH hmax hroot hrefl

/-- **Every torus of `G` over `k` which is maximal over the algebraic closure belongs to an absolute
root datum with a given based root datum `(P, b)` over the algebraic closure.** The latter belongs
to a maximal torus `D(X)` over the algebraic closure, with coordinate map `π`. The base is compared
through its simple roots, because its type depends on the root datum. -/
theorem exists_torus_eq_isConjugateTo {T : HopfIdeal k H.obj}
    (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T)) :
    ∃ D : AbsoluteRootData H ι X Y, D.torus = T ∧ D.rootDatum = P ∧
      D.rootDatum.root '' D.base.support = P.root '' b.support ∧ D.IsConjugateTo π := by
  have hsurj := BialgHom.characterRestriction_surjective
    (hT.of_baseChange_of_isAlgebraic.torus.multiplicativeType k
      _).span_groupLike_algebraicClosure_eq_top (CommHopfAlgCat.mkQuotient_surjective H.obj T)
  have hker : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (HopfIdeal.kerOfSurjective (K := MonoidAlgebra (AlgebraicClosure k)
        (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T))) _ hsurj) := by
    convert hT
    ext x
    rw [HopfIdeal.mem_kerOfSurjective, BialgHom.characterRestriction_mkQuotient_eq_zero_iff]
  obtain ⟨g, hg⟩ := hker.exists_conjugate_eq hmax
  obtain ⟨v, hv⟩ := BialgHom.exists_isConjugationEquiv hπ hsurj hg.symm
  obtain ⟨E, hE⟩ := hT.of_baseChange_of_isAlgebraic.torus.exists_finiteGalois_split
  exact ⟨ofConjugation hH hT b hπ hroot hrefl hv E hE, by simp, by simp, by simp,
    isConjugateTo_ofConjugation ..⟩

/-- **Over a field of characteristic zero, a based root datum `(P, b)` of a reductive group `G` over
the algebraic closure is that of an absolute root datum of `G`.** The torus of the latter is defined
over `k`, although the maximal torus to which `P` belongs need not be. -/
theorem exists_isConjugateTo_of_charZero [CharZero k] :
    ∃ D : AbsoluteRootData H ι X Y, D.rootDatum = P ∧
      D.rootDatum.root '' D.base.support = P.root '' b.support ∧ D.IsConjugateTo π := by
  obtain ⟨T, hT⟩ := HopfIdeal.exists_forall_isMaximalTorus_baseChangeHopfIdeal k H.obj
  obtain ⟨D, -, h⟩ := exists_torus_eq_isConjugateTo hH b hπ hmax hroot hrefl (hT _)
  exact ⟨D, h⟩

/-- **Over a finite field, a based root datum `(P, b)` of a reductive group `G` over the algebraic
closure is that of an absolute root datum of `G`.** -/
theorem exists_isConjugateTo_of_finite [Finite k] :
    ∃ D : AbsoluteRootData H ι X Y, D.rootDatum = P ∧
      D.rootDatum.root '' D.base.support = P.root '' b.support ∧ D.IsConjugateTo π := by
  obtain ⟨T, hT⟩ := HopfIdeal.exists_isMaximalTorus H
  obtain ⟨D, -, h⟩ :=
    exists_torus_eq_isConjugateTo hH b hπ hmax hroot hrefl (hT.baseChange_of_finite _)
  exact ⟨D, h⟩

omit hroot hrefl hmax in
/-- **The based root data of the absolute root data with a given torus.** Let `T` be a torus of `G`
over `k` which is maximal over the algebraic closure. Then a based root datum `(P, b)` is that of an
absolute root datum with torus `T` which is conjugate to `π` exactly when `π` cuts out a maximal
torus, the roots of `P` are its nontrivial adjoint weights and the reflections in the simple roots
of `b` belong to its Weyl group. The bases are compared through their simple roots. -/
theorem exists_torus_eq_isConjugateTo_iff {T : HopfIdeal k H.obj}
    (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T)) :
    (∃ D : AbsoluteRootData H ι X Y, D.torus = T ∧ D.rootDatum = P ∧
      D.rootDatum.root '' D.base.support = P.root '' b.support ∧ D.IsConjugateTo π) ↔
      HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
        (HopfIdeal.kerOfSurjective
          (K := MonoidAlgebra (AlgebraicClosure k) (Multiplicative X)) π hπ) ∧
      Set.range (fun i ↦ Multiplicative.ofAdd (P.root i)) =
        Derivation.nontrivialAdjointWeights π ∧
      ∀ i ∈ b.support, ∃ w ∈ BialgHom.weylGroup π hπ,
        ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (P.reflection i x) := by
  refine ⟨?_, fun ⟨hmax, hroot, hrefl⟩ ↦
    exists_torus_eq_isConjugateTo hH b hπ hmax hroot hrefl hT⟩
  rintro ⟨D, -, rfl, -, h⟩
  exact ⟨h.isMaximalTorus_kerOfSurjective, h.range_root_eq,
    fun i _ ↦ h.exists_mem_weylGroup_reflection i⟩

end Existence

section HasRootDatum

variable (hH : reductiveCommHopfAlgProperty k H) {L : Type u} [Field L] [Algebra k L]
  [Algebra L (AlgebraicClosure k)] [IsScalarTower k L (AlgebraicClosure k)] {r : ℕ}
  {S : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H.obj) r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (h : S.HasRootDatum P) (b : P.Base)

include hH h

/-- Let `G` have a split maximal torus `S` with root datum `P` over an algebraic extension `L` of
`k`. Then every torus of `G` over `k` which is maximal over the algebraic closure belongs to an
absolute root datum with root datum `P`, for every base. -/
theorem exists_torus_eq_isConjugateTo_of_hasRootDatum {T : HopfIdeal k H.obj}
    (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T)) :
    ∃ D : AbsoluteRootData H ι (ULift.{u} (Fin r) →₀ ℤ) Y, D.torus = T ∧ D.rootDatum = P ∧
      D.rootDatum.root '' D.base.support = P.root '' b.support ∧
      D.IsConjugateTo ((S.baseChange (AlgebraicClosure k)).comapOfIso
        (CommHopfAlgCat.baseChangeTowerIso k (AlgebraicClosure k)
          H.obj).symm).coordinateMap.hom := by
  let S' := (S.baseChange (AlgebraicClosure k)).comapOfIso
    (CommHopfAlgCat.baseChangeTowerIso k (AlgebraicClosure k) H.obj).symm
  have h' : S'.HasRootDatum P := (h.baseChange (AlgebraicClosure k)).comapOfIso _
  refine exists_torus_eq_isConjugateTo hH b S'.surjective ?_
    h'.nontrivialAdjointWeights_eq_range_root.symm
    (fun i _ ↦ ⟨_, h'.reflection_mem_weylGroup i, fun x ↦ ?_⟩) hT
  · rw [← S'.definingIdeal_eq_kerOfSurjective]
    exact S'.isMaximalTorus_definingIdeal
  · rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
      ← Multiplicative.ofAdd_smul, Equiv.reflection_smul]

/-- **A reductive group over a field of characteristic zero which has a split maximal torus with
root datum `P` over an algebraic extension `L` has an absolute root datum with root datum `P`**, for
every base. The case `L = k` is that of a split group. -/
theorem exists_isConjugateTo_of_hasRootDatum_of_charZero [CharZero k] :
    ∃ D : AbsoluteRootData H ι (ULift.{u} (Fin r) →₀ ℤ) Y, D.rootDatum = P ∧
      D.rootDatum.root '' D.base.support = P.root '' b.support ∧
      D.IsConjugateTo ((S.baseChange (AlgebraicClosure k)).comapOfIso
        (CommHopfAlgCat.baseChangeTowerIso k (AlgebraicClosure k)
          H.obj).symm).coordinateMap.hom := by
  obtain ⟨T, hT⟩ := HopfIdeal.exists_forall_isMaximalTorus_baseChangeHopfIdeal k H.obj
  obtain ⟨D, -, hD⟩ := exists_torus_eq_isConjugateTo_of_hasRootDatum hH h b (hT _)
  exact ⟨D, hD⟩

/-- **A reductive group over a finite field which has a split maximal torus with root datum `P` over
an algebraic extension `L` has an absolute root datum with root datum `P`**, for every base. -/
theorem exists_isConjugateTo_of_hasRootDatum_of_finite [Finite k] :
    ∃ D : AbsoluteRootData H ι (ULift.{u} (Fin r) →₀ ℤ) Y, D.rootDatum = P ∧
      D.rootDatum.root '' D.base.support = P.root '' b.support ∧
      D.IsConjugateTo ((S.baseChange (AlgebraicClosure k)).comapOfIso
        (CommHopfAlgCat.baseChangeTowerIso k (AlgebraicClosure k)
          H.obj).symm).coordinateMap.hom := by
  obtain ⟨T, hT⟩ := HopfIdeal.exists_isMaximalTorus H
  obtain ⟨D, -, hD⟩ :=
    exists_torus_eq_isConjugateTo_of_hasRootDatum hH h b (hT.baseChange_of_finite _)
  exact ⟨D, hD⟩

end HasRootDatum

section Uniqueness

variable {ι' Y' : Type*} [AddCommGroup Y'] {D : AbsoluteRootData H ι X Y}
  {D' : AbsoluteRootData H ι' X Y'}
  {π : AlgebraicClosure k ⊗[k] H.obj →ₐc[AlgebraicClosure k]
    MonoidAlgebra (AlgebraicClosure k) (Multiplicative X)}

/-- If two absolute root data of `G` are conjugate to the same `π`, then the isomorphism between the
characters of their tori which is the identity on `X` is induced by conjugation. -/
theorem IsConjugateTo.isCharacterConjugation (h : D.IsConjugateTo π) (h' : D'.IsConjugateTo π) :
    HopfIdeal.IsCharacterConjugation (.refl _) D.isTorus D'.isTorus
      (D.characterMulEquiv D' (.refl ℤ X)) := by
  rw [HopfIdeal.isCharacterConjugation_iff, Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id,
    BialgHom.comp_id, ← torusRestriction_def, ← torusRestriction_def]
  convert (isConjugateTo_iff.mp h).symm.trans (isConjugateTo_iff.mp h') using 1
  exact (D.characterMulEquiv_eq_iff D').mpr fun x ↦ by simp

/-- **The canonical comparison of two absolute root data is the identity on the weights** if they
are conjugate to the same `π` and have the same simple roots. -/
theorem IsConjugateTo.weightEquiv_comparison (h : D.IsConjugateTo π) (h' : D'.IsConjugateTo π)
    (hb : D.rootDatum.root '' D.base.support = D'.rootDatum.root '' D'.base.support) :
    (D.comparison D' (.refl _)).weightEquiv = .refl ℤ X := by
  classical
  obtain ⟨f, hf⟩ := exists_characterMulEquiv_weightEquiv_eq (h.isCharacterConjugation h')
  have hf' : f.weightEquiv = .refl ℤ X := D.characterMulEquiv_injective D' hf
  have hi (i : ι) : D'.rootDatum.root (f.indexEquiv i) = D.rootDatum.root i := by
    rw [← Hom.root_weightMap_apply _ _ i f.toHom, ← f.coe_weightEquiv, hf',
      LinearEquiv.refl_toLinearMap, LinearMap.id_apply]
  rw [comparison_eq_iff.mpr ⟨isConjugation_iff.mpr (hf ▸ h.isCharacterConjugation h'), ?_⟩, hf']
  refine Base.ext (Finset.coe_injective (D'.rootDatum.root.injective.image_injective ?_))
  rw [← hb, Base.support_map_eq, Finset.coe_image, Set.image_image]
  simp only [hi]

/-- **The Galois action on the weights depends only on `π` and on the simple roots**: it is the same
for two absolute root data which are conjugate to `π` and have the same simple roots. -/
theorem IsConjugateTo.galoisAction_smul_eq (h : D.IsConjugateTo π) (h' : D'.IsConjugateTo π)
    (hb : D.rootDatum.root '' D.base.support = D'.rootDatum.root '' D'.base.support)
    (σ : Field.absoluteGaloisGroup k) (x : X) :
    D.galoisAction σ • x = D'.galoisAction σ • x := by
  have hσ := DFunLike.congr_fun
    (D.autCongr_comparison_comp_galoisAction D' (GaloisPoints.isInnerTwist_refl _ _)) σ
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass] at hσ
  have hx := Equiv.autCongr_smul (D.comparison D' (.refl _)) (D.galoisAction σ) x
  rw [hσ, h.weightEquiv_comparison h' hb, LinearEquiv.refl_apply, LinearEquiv.refl_apply] at hx
  exact hx.symm

end Uniqueness

end TauCeti.AbsoluteRootData
