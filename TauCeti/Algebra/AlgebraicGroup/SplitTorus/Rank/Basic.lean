/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
import TauCeti.Algebra.Group.FreeAbelianCharacter.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Finite

/-!
# The split rank of an affine group

The split rank of an affine group `G = Spec H` over a commutative ring `k` is the largest `r` for
which the split torus `𝔾ₘ^r` over `k` is a closed subgroup of `G`. A closed immersion `𝔾ₘ^r → G` is
a surjective morphism from `H` to the group algebra of `ℤ^r`.

For `G` of finite type and `k` nontrivial the maximum exists: over a residue field of `k`, the rank
of a split torus in `G` is at most the dimension of a faithful representation. The split rank does
not depend on the choice of a maximal split torus, and `G` need not be reductive or connected.

## Main definitions

* `TauCeti.splitRank`: the split rank.

## Main results

For every affine group:

* `BialgEquiv.splitRank_congr`: isomorphic affine groups have the same split rank.
* `TauCeti.Comodule.IsFaithful.splitRank_le`: the split rank is at most the rank of a faithful
  representation.
* `TauCeti.splitRank_eq_zero_of_subsingleton`: over the zero ring every split rank is `0`.

For diagonalizable groups with finitely generated character group:

* `TauCeti.MonoidAlgebra.exists_surjective_bialgHom_of_le_finrank`: `𝔾ₘ^r` is a closed subgroup of
  `D(X)` if `r` is at most the rank of `X`.
* `TauCeti.splitRank_monoidAlgebra`: over a nontrivial commutative ring, the split rank of `D(X)` is
  the rank of `X`. In particular, the split rank of `𝔾ₘ^r` is `r`.
* `TauCeti.splitTorusCommHopfAlgProperty.injective_of_surjective_of_splitRank_le`: a closed
  immersion of split tori is an isomorphism if the ranks allow it.

For affine groups of finite type, over a nontrivial commutative ring:

* `TauCeti.le_splitRank_iff`: `r` is at most the split rank if and only if `𝔾ₘ^r` is a closed
  subgroup.
* `TauCeti.finrank_le_splitRank`: the rank of a closed diagonalizable subgroup is at most the split
  rank.
* `TauCeti.splitRank_le_of_surjective`: the split rank of a closed subgroup is at most the split
  rank of the group.
* `TauCeti.splitRank_le_splitRank_baseChange`: the split rank does not decrease under base change to
  a nontrivial algebra.
* `TauCeti.Comodule.IsFaithful.splitRank_baseChange_le`: a faithful representation over one
  faithfully flat extension bounds the split rank over every extension.
* `TauCeti.splitRank_generalLinear`: the split rank of `GL_n` is `n`.
* `TauCeti.splitRank_tensorProduct`: over a field, the split rank of a product is the sum of the
  split ranks.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §4.
* J. S. Milne, *Algebraic Groups* (2017), §§12.c and 21.a.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

universe u v w

/-- **The split rank** of an affine group `G = Spec H`: the largest `r` for which the split torus
`𝔾ₘ^r` is a closed subgroup of `G`, that is, for which there is a surjective morphism from `H` to
the group algebra of `ℤ^r`.

The maximum exists if `H` is of finite type over a nontrivial commutative ring (`le_splitRank_iff`).
If there is no maximum, this is `0`. -/
noncomputable def splitRank (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] : ℕ :=
  sSup {r | ∃ f : H →ₐc[R] MonoidAlgebra R (Multiplicative (Fin r →₀ ℤ)), Function.Surjective f}

section Semiring

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K]

/-- The split rank is the supremum of the ranks of closed split subtori. -/
theorem splitRank_def : splitRank R H =
    sSup {r | ∃ f : H →ₐc[R] MonoidAlgebra R (Multiplicative (Fin r →₀ ℤ)),
      Function.Surjective f} := (rfl)

/-- Isomorphic affine groups have the same split rank. -/
theorem _root_.BialgEquiv.splitRank_congr (e : H ≃ₐc[R] K) : splitRank R H = splitRank R K := by
  rw [splitRank_def, splitRank_def]
  exact congrArg sSup (Set.ext fun r ↦
    ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp e.symm.toBialgHom, hf.comp e.symm.surjective⟩,
      fun ⟨f, hf⟩ ↦ ⟨f.comp e.toBialgHom, hf.comp e.surjective⟩⟩)

end Semiring

/-- Over the zero ring every split torus is a closed subgroup of every affine group, so the ranks
are unbounded and the split rank is `0` by convention. -/
@[simp]
theorem splitRank_eq_zero_of_subsingleton (R H : Type*) [CommSemiring R] [Subsingleton R]
    [Semiring H] [Bialgebra R H] : splitRank R H = 0 := by
  rw [splitRank_def]
  refine Nat.sSup_of_not_bddAbove fun ⟨N, hN⟩ ↦ (Nat.lt_succ_self N).not_ge (hN ?_)
  have := Module.subsingleton R (MonoidAlgebra R (Multiplicative (Fin (N + 1) →₀ ℤ)))
  exact ⟨(Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R H),
    Function.surjective_to_subsingleton _⟩

/-- **Split tori in a diagonalizable group.** If the character group `X` is finitely generated and
`r` is at most its rank, then `𝔾ₘ^r` is a closed subgroup of the diagonalizable group `D(X)`. -/
theorem MonoidAlgebra.exists_surjective_bialgHom_of_le_finrank (R : Type*) [CommSemiring R]
    {X : Type*} [CommGroup X] [Module.Finite ℤ (Additive X)] {r : ℕ}
    (hr : r ≤ finrank ℤ (Additive X)) :
    ∃ g : MonoidAlgebra R X →ₐc[R] MonoidAlgebra R (Multiplicative (Fin r →₀ ℤ)),
      Function.Surjective g := by
  -- The quotient of `X` by its torsion is free of the same rank, so it maps onto `ℤ^r`.
  rw [← finrank_quotient_eq_of_le_torsion (le_refl (Submodule.torsion ℤ (Additive X)))] at hr
  let p := Finsupp.lcomapDomain (R := ℤ) (M := ℤ) _ (Fin.castLE_injective hr)
  have hp : Function.Surjective p := fun y ↦
    (Finsupp.comapDomain_surjective (Fin.castLE_injective hr) y).imp fun x hx ↦
      (Finsupp.lcomapDomain_apply _ _ x).trans hx
  let e := p ∘ₗ (finBasis ℤ _).repr.toLinearMap ∘ₗ (Submodule.torsion ℤ (Additive X)).mkQ
  have he : Function.Surjective e :=
    hp.comp ((finBasis ℤ _).repr.surjective.comp (Submodule.mkQ_surjective _))
  refine ⟨MonoidAlgebra.mapDomainBialgHom R e.toAddMonoidHom.toMultiplicativeRight,
    MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R ?_⟩
  rw [AddMonoidHom.coe_toMultiplicativeRight, LinearMap.toAddMonoidHom_coe]
  exact Multiplicative.ofAdd.surjective.comp (he.comp Additive.ofMul.surjective)

/-- **The split rank of a diagonalizable group** `D(X)` with finitely generated character group `X`
is the rank of `X`, over every nontrivial commutative ring. In particular, the split rank of the
split torus `𝔾ₘ^r` is `r`. -/
@[simp]
theorem splitRank_monoidAlgebra (k X : Type*) [CommRing k] [Nontrivial k] [CommGroup X]
    [Module.Finite ℤ (Additive X)] :
    splitRank k (MonoidAlgebra k X) = finrank ℤ (Additive X) := by
  have hub : finrank ℤ (Additive X) ∈ upperBounds {r | ∃ f : MonoidAlgebra k X →ₐc[k]
      MonoidAlgebra k (Multiplicative (Fin r →₀ ℤ)), Function.Surjective f} := fun r ⟨f, hf⟩ ↦ by
    -- After base change to a residue field, `f` is induced by a homomorphism `X → ℤ^r`.
    obtain ⟨m, hm⟩ := Ideal.exists_maximal k
    let _ : Field (k ⧸ m) := Ideal.Quotient.field m
    let g := (f.monoidAlgebraBaseChange (k ⧸ m)).comp
      (MonoidAlgebra.scalarTensorBialgEquiv k (k ⧸ m) (G := X)).symm.toBialgHom
    have hg : Function.Surjective g := (BialgHom.monoidAlgebraBaseChange_surjective _ hf).comp
      (MonoidAlgebra.scalarTensorBialgEquiv k (k ⧸ m) (G := X)).symm.surjective
    rw [← MonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom g] at hg
    simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
      MonoidAlgebra.finrank_additive_le_of_mapDomainBialgHom_surjective hg
  rw [splitRank_def]
  exact le_antisymm (csSup_le' hub)
    (le_csSup ⟨_, hub⟩ (MonoidAlgebra.exists_surjective_bialgHom_of_le_finrank k le_rfl))

open CategoryTheory in
/-- A closed immersion `S' → S` of split tori, on coordinates a surjection, is an isomorphism if the
split rank of `S` is at most that of `S'`. The base is an arbitrary commutative ring. -/
theorem splitTorusCommHopfAlgProperty.injective_of_surjective_of_splitRank_le {k : Type u}
    [CommRing k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : splitTorusCommHopfAlgProperty k H)
    (hK : splitTorusCommHopfAlgProperty k K) {φ : H.obj →ₐc[k] K.obj}
    (hφ : Function.Surjective φ) (hr : splitRank k H.obj ≤ splitRank k K.obj) :
    Function.Injective φ := by
  obtain ⟨m, ⟨a⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).1 hH
  obtain ⟨n, ⟨b⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).1 hK
  cases subsingleton_or_nontrivial k
  · have := Module.subsingleton k H.obj
    exact Function.injective_of_subsingleton _
  let a' : MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin m))) ≃ₐc[k] H.obj :=
    CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso a)
  let b' : K.obj ≃ₐc[k] MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin n))) :=
    CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso b).symm
  rw [← a'.splitRank_congr, b'.splitRank_congr, splitRank_monoidAlgebra,
    splitRank_monoidAlgebra] at hr
  have : Module.Free ℤ (Additive (SplitTorus.characterGroup (ULift.{u} (Fin m)))) :=
    .of_equiv (AddEquiv.additiveMultiplicative (ULift.{u} (Fin m) →₀ ℤ)).symm.toIntLinearEquiv
  have h := MonoidAlgebra.injective_of_bialgHom_surjective_of_finrank_le
    (f := b'.toBialgHom.comp (φ.comp a'.toBialgHom))
    (b'.surjective.comp (hφ.comp a'.surjective)) hr
  exact (Function.Injective.of_comp_iff b'.injective _).1
    ((Function.Injective.of_comp_iff' _ a'.bijective).1 h)

section Ring

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The split rank is at most the rank of a faithful representation. -/
theorem Comodule.IsFaithful.splitRank_le {V : Type u} [AddCommMonoid V] [Module k V]
    [Comodule k H V] (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) :
    splitRank k H ≤ finrank k V := by
  cases subsingleton_or_nontrivial k
  · exact (splitRank_eq_zero_of_subsingleton k H).trans_le (Nat.zero_le _)
  rw [splitRank_def]
  refine csSup_le' fun r ⟨f, hf⟩ ↦ ?_
  simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
    hV.finrank_additive_le_finrank hf

variable [Algebra.FiniteType k H]

variable (k H) in
/-- For an affine group of finite type over a nontrivial commutative ring, the ranks of the closed
split subtori are bounded. -/
private theorem bddAbove_setOf_exists_surjective [Nontrivial k] :
    BddAbove {r | ∃ f : H →ₐc[k] MonoidAlgebra k (Multiplicative (Fin r →₀ ℤ)),
      Function.Surjective f} := by
  -- After base change to a residue field of `k`, the group has a faithful representation.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal k
  let _ : Field (k ⧸ m) := Ideal.Quotient.field m
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k ⧸ m) (H := (k ⧸ m) ⊗[k] H)
  refine ⟨finrank (k ⧸ m) V, fun r ⟨f, hf⟩ ↦ ?_⟩
  simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
    hV.finrank_additive_le_finrank (BialgHom.monoidAlgebraBaseChange_surjective (k ⧸ m) hf)

/-- **The rank of a closed diagonalizable subgroup is at most the split rank**, for an affine group
of finite type over a nontrivial commutative ring. -/
theorem finrank_le_splitRank [Nontrivial k] {X : Type*} [CommGroup X]
    {f : H →ₐc[k] MonoidAlgebra k X} (hf : Function.Surjective f) :
    finrank ℤ (Additive X) ≤ splitRank k H := by
  have := MonoidAlgebra.finite_additive_of_surjective (f := (f : H →ₐ[k] MonoidAlgebra k X)) hf
  refine le_csSup (bddAbove_setOf_exists_surjective k H) ?_
  obtain ⟨g, hg⟩ := MonoidAlgebra.exists_surjective_bialgHom_of_le_finrank k
    (le_refl (finrank ℤ (Additive X)))
  exact ⟨g.comp f, hg.comp hf⟩

/-- **The split rank is attained.** For an affine group `G` of finite type over a nontrivial
commutative ring, `r` is at most the split rank if and only if `𝔾ₘ^r` is a closed subgroup of
`G`. -/
theorem le_splitRank_iff [Nontrivial k] {r : ℕ} : r ≤ splitRank k H ↔
    ∃ f : H →ₐc[k] MonoidAlgebra k (Multiplicative (Fin r →₀ ℤ)), Function.Surjective f := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ by
    simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
      finrank_le_splitRank hf⟩
  have h0 : ∃ f : H →ₐc[k] MonoidAlgebra k (Multiplicative (Fin 0 →₀ ℤ)),
      Function.Surjective f :=
    ⟨(Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H), fun p ↦
      ⟨algebraMap k H (p.coeff 1), by
        simpa using (MonoidAlgebra.eq_single_of_subsingleton p 1).symm⟩⟩
  obtain ⟨f, hf⟩ := Nat.sSup_mem ⟨0, h0⟩ (bddAbove_setOf_exists_surjective k H)
  obtain ⟨g, hg⟩ := MonoidAlgebra.exists_surjective_bialgHom_of_le_finrank k
    (X := Multiplicative (Fin (splitRank k H) →₀ ℤ)) (r := r) (by simpa using h)
  exact ⟨g.comp f, hg.comp hf⟩

/-- The split rank of a closed subgroup of an affine group of finite type is at most the split rank
of the group. -/
theorem splitRank_le_of_surjective {K : Type u} [CommRing K] [HopfAlgebra k K]
    {f : H →ₐc[k] K} (hf : Function.Surjective f) : splitRank k K ≤ splitRank k H := by
  cases subsingleton_or_nontrivial k
  · rw [splitRank_eq_zero_of_subsingleton, splitRank_eq_zero_of_subsingleton]
  have : Algebra.FiniteType k K := .of_surjective (f : H →ₐ[k] K) hf
  obtain ⟨g, hg⟩ := le_splitRank_iff.1 (le_refl (splitRank k K))
  exact le_splitRank_iff.2 ⟨g.comp f, hg.comp hf⟩

/-- **Split tori after base change.** The split rank of an affine group of finite type does not
decrease under base change to a nontrivial commutative algebra: a closed split torus stays one. It
can increase, for a torus that splits only over an extension. -/
theorem splitRank_le_splitRank_baseChange (K : Type max u v) [CommRing K]
    [Nontrivial K] [Algebra k K] : splitRank k H ≤ splitRank K (K ⊗[k] H) := by
  have : Nontrivial k := (algebraMap k K).domain_nontrivial
  obtain ⟨f, hf⟩ := le_splitRank_iff.1 (le_refl (splitRank k H))
  exact le_splitRank_iff.2 ⟨_, BialgHom.monoidAlgebraBaseChange_surjective K hf⟩

/-- **The split rank of `GL_n` is `n`**, over every nontrivial commutative ring. -/
@[simp]
theorem splitRank_generalLinear [Nontrivial k] (n : ℕ) :
    splitRank k (GeneralLinear.coordinateHopfAlgebra k n) = n := by
  refine le_antisymm ?_ ?_
  · let _ := GeneralLinear.standardComodule k n
    simpa using (GeneralLinear.isFaithful_standardComodule k n).splitRank_le
  · have := finrank_le_splitRank (GeneralLinear.diagonalTorusCoordinateMap_surjective k n)
    rwa [finrank_additive_multiplicative_finsupp, Fintype.card_ulift, Fintype.card_fin] at this

end Ring

/-- **A faithful representation over an extension bounds the split rank over every extension.** Let
`G` be an affine group over a commutative ring `k`, and let `L` and `K` be commutative `k`-algebras,
with `L` faithfully flat. If `G` has a faithful representation on a free `L`-module `V` of finite
rank, then the split rank of `G` over `K` is at most the rank of `V`. -/
theorem Comodule.IsFaithful.splitRank_baseChange_le {k H : Type u} [CommRing k] [CommRing H]
    [HopfAlgebra k H] {L : Type max u w} [CommRing L] [Algebra k L] [Module.FaithfullyFlat k L]
    {V : Type max u w} [AddCommMonoid V] [Module L V] [Comodule L (L ⊗[k] H) V]
    (hV : IsFaithful (k := L) (H := L ⊗[k] H) (V := V)) (K : Type max u v) [CommRing K]
    [Algebra k K] : splitRank K (K ⊗[k] H) ≤ finrank L V := by
  cases subsingleton_or_nontrivial K
  · exact (splitRank_eq_zero_of_subsingleton K _).trans_le (Nat.zero_le _)
  have := hV.finiteType
  have : Algebra.FiniteType k H := .of_finiteType_tensorProduct_of_faithfullyFlat L
  -- Compare both sides over a residue field `F` of `K ⊗[k] L`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[k] L)
  let F := (K ⊗[k] L) ⧸ m
  let _ : Field F := Ideal.Quotient.field m
  let _ : Algebra L F :=
    ((Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeRight).toAlgebra
  have : IsScalarTower k L F := .of_algebraMap_eq fun x ↦
    (((Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeRight).commutes x).symm
  calc splitRank K (K ⊗[k] H) ≤ splitRank F (F ⊗[K] (K ⊗[k] H)) :=
        splitRank_le_splitRank_baseChange F
    _ = splitRank F (F ⊗[L] (L ⊗[k] H)) :=
        ((Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H F).trans
          (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H F).symm).splitRank_congr
    _ ≤ finrank F (F ⊗[L] V) := by
        let _ := Comodule.baseChange (R := L) (H := L ⊗[k] H) (M := V) F
        have := hV.finite
        exact (IsFaithful.baseChange.{max u w, v} (K := F) hV).splitRank_le
    _ = finrank L V := by
        obtain ⟨_, b, -⟩ := isFaithful_def.mp hV
        have : Module.Free L V := .of_basis b
        have : Nontrivial L := (algebraMap L F).domain_nontrivial
        exact finrank_baseChange

/-- **The split rank of a product** of two affine groups of finite type over a field is the sum of
the split ranks. This fails over `k × k`: the group that is `𝔾ₘ` over the first factor and trivial
over the second, and the group with the factors exchanged, have split rank `0`, but their product is
`𝔾ₘ`. -/
@[simp]
theorem splitRank_tensorProduct {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K] :
    splitRank k (H ⊗[k] K) = splitRank k H + splitRank k K := by
  have : Algebra.FiniteType k (H ⊗[k] K) := .trans (S := H) inferInstance inferInstance
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf⟩ := le_splitRank_iff.1 (le_refl (splitRank k (H ⊗[k] K)))
    obtain ⟨M, g, hg, hgf⟩ := (f.comp
      Bialgebra.TensorProduct.includeLeft).exists_surjective_mapDomainBialgHom_comp_eq
    obtain ⟨N, g', hg', hgf'⟩ := (f.comp
      Bialgebra.TensorProduct.includeRight).exists_surjective_mapDomainBialgHom_comp_eq
    have hsurj := MonoidAlgebra.mapDomainBialgHom_coprod_surjective hf hgf hgf'
    have hfin := MonoidAlgebra.finite_additive_of_surjective
      (f := (g : H →ₐ[k] MonoidAlgebra k M)) hg
    have hfin' := MonoidAlgebra.finite_additive_of_surjective
      (f := (g' : K →ₐ[k] MonoidAlgebra k N)) hg'
    refine le_trans ?_ (add_le_add (finrank_le_splitRank hg) (finrank_le_splitRank hg'))
    rw [← finrank_prod, ← (AddEquiv.prodAdditive M N).toIntLinearEquiv.finrank_eq]
    have : Module.Finite ℤ (Additive (M × N)) :=
      .equiv (AddEquiv.prodAdditive M N).toIntLinearEquiv.symm
    simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
      MonoidAlgebra.finrank_additive_le_of_mapDomainBialgHom_surjective hsurj
  · obtain ⟨f, hf⟩ := le_splitRank_iff.1 (le_refl (splitRank k H))
    obtain ⟨g, hg⟩ := le_splitRank_iff.1 (le_refl (splitRank k K))
    let e := MonoidAlgebra.prodTensorBialgEquiv k (G := Multiplicative (Fin (splitRank k H) →₀ ℤ))
      (H := Multiplicative (Fin (splitRank k K) →₀ ℤ))
    have hfg : Function.Surjective (_root_.Bialgebra.TensorProduct.map f g) := by
      rw [← BialgHom.coe_toAlgHom, _root_.Bialgebra.TensorProduct.map_toAlgHom]
      exact Algebra.TensorProduct.map_surjective _ _ hf hg
    have := finrank_le_splitRank
      (f := e.symm.toBialgHom.comp (_root_.Bialgebra.TensorProduct.map f g))
      (e.symm.surjective.comp hfg)
    rw [AddEquiv.prodAdditive _ _ |>.toIntLinearEquiv.finrank_eq, finrank_prod] at this
    simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using this

end TauCeti
