/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product

/-!
# The split rank of an affine group

The split rank of an affine group `G = Spec H` over a field `k` is the largest `r` for which the
split torus `𝔾ₘ^r` over `k` is a closed subgroup of `G`. A closed immersion `𝔾ₘ^r → G` is a
surjective morphism from `H` to the group algebra of `ℤ^r`.

For `G` of finite type the maximum exists: the rank of a split torus in `G` is at most the dimension
of a faithful representation. The split rank does not depend on the choice of a maximal split torus,
and `G` need not be reductive or connected.

## Main definitions

* `TauCeti.splitRank`: the split rank.

## Main results

* `TauCeti.le_splitRank_iff`: `r` is at most the split rank if and only if `𝔾ₘ^r` is a closed
  subgroup.
* `TauCeti.finrank_le_splitRank`: the rank of a closed diagonalizable subgroup is at most the split
  rank.
* `TauCeti.Comodule.IsFaithful.splitRank_le`: the split rank is at most the dimension of a faithful
  representation.
* `TauCeti.splitRank_le_of_surjective`, `TauCeti.splitRank_congr`: monotonicity for closed subgroups
  and invariance under isomorphisms.
* `TauCeti.splitRank_tensorProduct`: the split rank of a product is the sum of the split ranks.
* `TauCeti.splitRank_generalLinear`: the split rank of `GL_n` is `n`.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §4.
* J. S. Milne, *Algebraic Groups* (2017), §§12.c and 21.a.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

universe u

/-- **The split rank** of an affine group `G = Spec H`: the largest `r` for which the split torus
`𝔾ₘ^r` is a closed subgroup of `G`, that is, for which there is a surjective morphism from `H` to
the group algebra of `ℤ^r`.

The maximum exists if `H` is of finite type over a field (`le_splitRank_iff`). If there is no
maximum, this is `0`. -/
noncomputable def splitRank (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] : ℕ :=
  sSup {r | ∃ f : H →ₐc[R] MonoidAlgebra R (Multiplicative (Fin r →₀ ℤ)), Function.Surjective f}

section Semiring

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K]

/-- The split rank is the supremum of the ranks of closed split subtori. -/
theorem splitRank_def : splitRank R H =
    sSup {r | ∃ f : H →ₐc[R] MonoidAlgebra R (Multiplicative (Fin r →₀ ℤ)),
      Function.Surjective f} := (rfl)

/-- Isomorphic affine groups have the same split rank. -/
theorem splitRank_congr (e : H ≃ₐc[R] K) : splitRank R H = splitRank R K := by
  rw [splitRank_def, splitRank_def]
  exact congrArg sSup (Set.ext fun r ↦
    ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp e.symm.toBialgHom, hf.comp e.symm.surjective⟩,
      fun ⟨f, hf⟩ ↦ ⟨f.comp e.toBialgHom, hf.comp e.surjective⟩⟩)

end Semiring

/-- The character group `ℤ^σ` of the split torus `𝔾ₘ^σ`, written multiplicatively, has rank the
cardinality of `σ`. -/
theorem finrank_additive_multiplicative_finsupp (σ : Type*) [Fintype σ] :
    finrank ℤ (Additive (Multiplicative (σ →₀ ℤ))) = Fintype.card σ :=
  (AddEquiv.additiveMultiplicative (σ →₀ ℤ)).toIntLinearEquiv.finrank_eq.trans
    (finrank_finsupp_self ℤ)

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

variable (k H) in
private theorem bddAbove_setOf_exists_surjective :
    BddAbove {r | ∃ f : H →ₐc[k] MonoidAlgebra k (Multiplicative (Fin r →₀ ℤ)),
      Function.Surjective f} := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  exact ⟨finrank k V, fun r ⟨g, hg⟩ ↦ by
    simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
      hV.finrank_additive_le_finrank hg⟩

/-- The character group of a closed diagonalizable subgroup of an affine group of finite type over a
field is finitely generated. -/
theorem finite_additive_of_surjective {X : Type*} [CommGroup X] {f : H →ₐc[k] MonoidAlgebra k X}
    (hf : Function.Surjective f) : Module.Finite ℤ (Additive X) := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  exact hV.finite_additive hf

/-- **The rank of a closed diagonalizable subgroup is at most the split rank.** -/
theorem finrank_le_splitRank {X : Type*} [CommGroup X] {f : H →ₐc[k] MonoidAlgebra k X}
    (hf : Function.Surjective f) : finrank ℤ (Additive X) ≤ splitRank k H := by
  have := finite_additive_of_surjective hf
  refine le_csSup (bddAbove_setOf_exists_surjective k H) ?_
  rw [← finrank_quotient_eq_of_le_torsion (le_refl (Submodule.torsion ℤ (Additive X)))]
  let Q := Additive X ⧸ Submodule.torsion ℤ (Additive X)
  let e := (finBasis ℤ Q).repr.toLinearMap ∘ₗ Submodule.mkQ _
  have he : Function.Surjective e :=
    (finBasis ℤ Q).repr.surjective.comp (Submodule.mkQ_surjective _)
  exact ⟨(MonoidAlgebra.mapDomainBialgHom k e.toAddMonoidHom.toMultiplicativeRight).comp f,
    (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k he).comp hf⟩

/-- **The split rank is attained.** For an affine group `G` of finite type over a field, `r` is at
most the split rank if and only if `𝔾ₘ^r` is a closed subgroup of `G`. -/
theorem le_splitRank_iff {r : ℕ} : r ≤ splitRank k H ↔
    ∃ f : H →ₐc[k] MonoidAlgebra k (Multiplicative (Fin r →₀ ℤ)), Function.Surjective f := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ by
    simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
      finrank_le_splitRank hf⟩
  have h0 : ∃ f : H →ₐc[k] MonoidAlgebra k (Multiplicative (Fin 0 →₀ ℤ)),
      Function.Surjective f :=
    ⟨(Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H), fun p ↦
      ⟨algebraMap k H (p.coeff 1), by
        refine MonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)
        obtain rfl : x = 1 := Subsingleton.elim _ _
        simp⟩⟩
  obtain ⟨f, hf⟩ := Nat.sSup_mem ⟨0, h0⟩ (bddAbove_setOf_exists_surjective k H)
  let q := Finsupp.comapDomain.addMonoidHom (M := ℤ) (Fin.castLE_injective h)
  exact ⟨(MonoidAlgebra.mapDomainBialgHom k q.toMultiplicative).comp f,
      (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
        (Finsupp.comapDomain_surjective (Fin.castLE_injective h))).comp hf⟩

/-- The split rank is at most the dimension of a faithful representation. -/
theorem Comodule.IsFaithful.splitRank_le {V : Type u} [AddCommGroup V] [Module k V]
    [Comodule k H V] [Module.Finite k V] (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) :
    splitRank k H ≤ finrank k V := by
  obtain ⟨f, hf⟩ := le_splitRank_iff.1 (le_refl (splitRank k H))
  simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
      hV.finrank_additive_le_finrank hf

/-- The split rank of a closed subgroup is at most the split rank of the group. -/
theorem splitRank_le_of_surjective {K : Type u} [CommRing K] [HopfAlgebra k K]
    [Algebra.FiniteType k K] {f : H →ₐc[k] K} (hf : Function.Surjective f) :
    splitRank k K ≤ splitRank k H := by
  obtain ⟨g, hg⟩ := le_splitRank_iff.1 (le_refl (splitRank k K))
  exact le_splitRank_iff.2 ⟨g.comp f, hg.comp hf⟩

/-- **The split rank of `GL_n` is `n`.** -/
theorem splitRank_generalLinear (n : ℕ) :
    splitRank k (GeneralLinear.coordinateHopfAlgebra k n) = n := by
  refine le_antisymm ?_ ?_
  · let _ := GeneralLinear.standardComodule k n
    simpa using (GeneralLinear.isFaithful_standardComodule k n).splitRank_le
  · have := finrank_le_splitRank (GeneralLinear.diagonalTorusCoordinateMap_surjective k n)
    rwa [finrank_additive_multiplicative_finsupp, Fintype.card_ulift, Fintype.card_fin] at this

omit [Algebra.FiniteType k H] in
/-- If the restrictions of a closed immersion `D(X) → G × G'` to the two components factor through
`D(X) → D(M)` and `D(X) → D(N)`, then `M` and `N` generate `X`. -/
private theorem surjective_mapDomainBialgHom_coprod {K X : Type*} [CommRing K] [HopfAlgebra k K]
    [CommGroup X] {f : H ⊗[k] K →ₐc[k] MonoidAlgebra k X} (hf : Function.Surjective f)
    {M N : Subgroup X} {g : H →ₐc[k] MonoidAlgebra k M} {g' : K →ₐc[k] MonoidAlgebra k N}
    (hg : (MonoidAlgebra.mapDomainBialgHom k M.subtype).comp g =
      f.comp Bialgebra.TensorProduct.includeLeft)
    (hg' : (MonoidAlgebra.mapDomainBialgHom k N.subtype).comp g' =
      f.comp Bialgebra.TensorProduct.includeRight) :
    Function.Surjective (MonoidAlgebra.mapDomainBialgHom k (M.subtype.coprod N.subtype)) :=
  fun p ↦ by
    obtain ⟨t, rfl⟩ := hf p
    refine ⟨(MonoidAlgebra.prodTensorBialgEquiv k).symm
      (_root_.Bialgebra.TensorProduct.map g g' t), ?_⟩
    induction t with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      have ha := DFunLike.congr_fun hg a
      have hb := DFunLike.congr_fun hg' b
      have hab : f (a ⊗ₜ[k] b) = f (Bialgebra.TensorProduct.includeLeft (R := k) (H₂ := K) a) *
          f (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H) b) := by
        rw [← map_mul f]
        simp
      rw [BialgHom.comp_apply, BialgHom.comp_apply] at ha hb
      rw [hab, ← ha, ← hb]
      exact MonoidAlgebra.mapDomainBialgHom_coprod_prodTensorBialgEquiv_symm k M.subtype N.subtype
        (g a) (g' b)

/-- **The split rank of a product of affine groups** is the sum of the split ranks. -/
theorem splitRank_tensorProduct {K : Type u} [CommRing K] [HopfAlgebra k K]
    [Algebra.FiniteType k K] : splitRank k (H ⊗[k] K) = splitRank k H + splitRank k K := by
  have : Algebra.FiniteType k (H ⊗[k] K) := .trans (S := H) inferInstance inferInstance
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf⟩ := le_splitRank_iff.1 (le_refl (splitRank k (H ⊗[k] K)))
    obtain ⟨M, g, hg, hgf⟩ := DiagonalizableGroup.exists_surjective_mapDomainBialgHom_comp_eq
      (f.comp Bialgebra.TensorProduct.includeLeft)
    obtain ⟨N, g', hg', hgf'⟩ := DiagonalizableGroup.exists_surjective_mapDomainBialgHom_comp_eq
      (f.comp Bialgebra.TensorProduct.includeRight)
    have hsurj := surjective_mapDomainBialgHom_coprod hf hgf hgf'
    have hfin := finite_additive_of_surjective hg
    have hfin' := finite_additive_of_surjective hg'
    refine le_trans ?_ (add_le_add (finrank_le_splitRank hg) (finrank_le_splitRank hg'))
    have (P : Subgroup (Multiplicative (Fin (splitRank k (H ⊗[k] K)) →₀ ℤ))) :
        IsTorsionFree ℤ (Additive P) :=
      Subtype.val_injective.moduleIsTorsionFree (M := Additive P)
        (N := Additive (Multiplicative (Fin (splitRank k (H ⊗[k] K)) →₀ ℤ))) _ fun _ _ ↦ rfl
    rw [← finrank_prod, ← (AddEquiv.prodAdditive M N).toIntLinearEquiv.finrank_eq]
    simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_surjective
        (f := (M.subtype.coprod N.subtype).toAdditive.toIntLinearMap)
        (MonoidAlgebra.surjective_of_mapDomainBialgHom_surjective hsurj)
  · obtain ⟨f, hf⟩ := le_splitRank_iff.1 (le_refl (splitRank k H))
    obtain ⟨g, hg⟩ := le_splitRank_iff.1 (le_refl (splitRank k K))
    let e := MonoidAlgebra.prodTensorBialgEquiv k (G := Multiplicative (Fin (splitRank k H) →₀ ℤ))
      (H := Multiplicative (Fin (splitRank k K) →₀ ℤ))
    have := finrank_le_splitRank
      (f := e.symm.toBialgHom.comp (_root_.Bialgebra.TensorProduct.map f g))
      (e.symm.surjective.comp (TensorProduct.map_surjective hf hg))
    rw [AddEquiv.prodAdditive _ _ |>.toIntLinearEquiv.finrank_eq, finrank_prod] at this
    simpa only [finrank_additive_multiplicative_finsupp, Fintype.card_fin] using this

end Field

end TauCeti
