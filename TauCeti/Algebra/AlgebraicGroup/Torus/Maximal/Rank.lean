/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Rank.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.CoordinateIso
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Maximal tori and the split rank

Over an algebraically closed field, a torus in an affine group `G` whose rank is the split rank of
`G` (`TauCeti.splitRank`) is a maximal torus. So over an arbitrary field `k`, a closed split torus
of rank `r` in `G` is a split maximal torus (`TauCeti.SplitMaximalTorus`) if the split rank of `G`
over every algebraically closed extension of `k` is at most `r`. Such a bound comes for example from
a faithful representation of dimension `r` over some extension of `k`
(`TauCeti.Comodule.IsFaithful.splitRank_baseChange_le`).

## Main declarations

* `TauCeti.splitTorusCommHopfAlgProperty.injective_of_surjective_of_splitRank_le`: a closed
  immersion of split tori is an isomorphism if the ranks allow it.
* `TauCeti.HopfIdeal.isMaximalTorus_of_splitRank_le`: a torus of the largest possible rank is
  maximal.
* `TauCeti.nonempty_splitMaximalTorus_of_splitRank_le`: a split maximal torus of rank `r` exists if
  the split rank is at least `r` over `k` and at most `r` over algebraically closed extensions.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§8 and 11.
* J. S. Milne, *Algebraic Groups* (2017), §17.g.
-/

public section

open CategoryTheory Module
open scoped TensorProduct

namespace TauCeti

universe u

/-- A closed immersion `S' → S` of split tori, on coordinates a surjection, is an isomorphism if the
split rank of `S` is at most that of `S'`. -/
theorem splitTorusCommHopfAlgProperty.injective_of_surjective_of_splitRank_le {k : Type u} [Field k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : splitTorusCommHopfAlgProperty k H)
    (hK : splitTorusCommHopfAlgProperty k K) {φ : H.obj →ₐc[k] K.obj}
    (hφ : Function.Surjective φ) (hr : splitRank k H.obj ≤ splitRank k K.obj) :
    Function.Injective φ := by
  obtain ⟨m, ⟨a⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).1 hH
  obtain ⟨n, ⟨b⟩⟩ := (splitTorusCommHopfAlgProperty_iff k _).1 hK
  let a' : _ ≃ₐc[k] H.obj := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso a)
  let b' : K.obj ≃ₐc[k] _ := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso b).symm
  rw [← a'.splitRank_congr, b'.splitRank_congr] at hr
  have : Module.Free ℤ (Additive (SplitTorus.characterGroup (ULift.{u} (Fin m)))) :=
    .of_equiv (AddEquiv.additiveMultiplicative (ULift.{u} (Fin m) →₀ ℤ)).symm.toIntLinearEquiv
  have h : Function.Injective (b'.toBialgHom.comp (φ.comp a'.toBialgHom)) := by
    have hs : Function.Surjective (b'.toBialgHom.comp (φ.comp a'.toBialgHom)) :=
      b'.surjective.comp (hφ.comp a'.surjective)
    obtain ⟨θ, hθ⟩ := MonoidAlgebra.mapDomainBialgHom_surjective (R := k)
      (b'.toBialgHom.comp (φ.comp a'.toBialgHom))
    rw [← hθ] at hs ⊢
    exact MonoidAlgebra.mapDomainBialgHom_injective_of_injective k
      (MonoidAlgebra.injective_of_mapDomainBialgHom_surjective_of_finrank_le hs
        ((splitRank_monoidAlgebra _ _).symm.trans_le (hr.trans_eq (splitRank_monoidAlgebra _ _))))
  exact (Function.Injective.of_comp_iff b'.injective _).1
    ((Function.Injective.of_comp_iff' _ a'.bijective).1 h)

/-- **A torus of the largest possible rank is maximal**, in an affine group of finite type over an
algebraically closed field. -/
theorem HopfIdeal.isMaximalTorus_of_splitRank_le {k : Type u} [Field k]
    [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {I : HopfIdeal k H}
    (hI : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I))
    (hr : splitRank k H ≤ splitRank k (CommHopfAlgCat.quotient H I)) :
    HopfIdeal.IsMaximalTorus k H I := by
  obtain ⟨M, hMI, hM⟩ := HopfIdeal.exists_isMaximalTorus_le (H := FiniteTypeCommHopfAlgCat.of k H)
    (I := I) hI
  suffices I ≤ M from le_antisymm this hMI ▸ hM
  have hq := (torusCommHopfAlgProperty.split k _ hM.torus).injective_of_surjective_of_splitRank_le
    (torusCommHopfAlgProperty.split k _ hI) (CommHopfAlgCat.quotientMapOfLe_surjective H hMI)
    ((splitRank_le_of_surjective (CommHopfAlgCat.mkQuotient_surjective H M)).trans hr)
  intro x hx
  rw [← HopfIdeal.mem_toIdeal, ← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  refine hq ?_
  rw [map_zero]
  exact (CommHopfAlgCat.quotientMapOfLe_mk H hMI x).trans hx

/-- **A split maximal torus from the split rank.** An affine group `G` of finite type over a field
`k` has a split maximal torus of rank `r` if `r` is at most the split rank of `G` over `k` and at
least the split rank of `G` over every algebraically closed extension of `k`. -/
theorem nonempty_splitMaximalTorus_of_splitRank_le {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ} (h : r ≤ splitRank k H)
    (hr : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K], splitRank K (K ⊗[k] H) ≤ r) :
    Nonempty (SplitMaximalTorus k H r) := by
  obtain ⟨g, hg⟩ := le_splitRank_iff.1 h
  let u := CommHopfAlgCat.ofIso (SplitTorus.uliftCoordinateRingIso k r)
  let f := CommHopfAlgCat.ofHom (u.toBialgHom.comp g)
  have hf : Function.Surjective f.hom := u.surjective.comp hg
  let I := HopfIdeal.kerOfSurjective f.hom hf
  let i : CommHopfAlgCat.quotient H I ≅ _ := CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso f hf
  have hI : splitTorusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I) :=
    (splitTorusCommHopfAlgProperty_iff k _).2 ⟨r, ⟨(ObjectProperty.isoMk _ i).symm⟩⟩
  have hrank : splitRank k (CommHopfAlgCat.quotient H I) = r := by
    refine ((CommHopfAlgCat.ofIso i).splitRank_congr.trans
      (splitRank_monoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r))))).trans ?_
    rw [finrank_additive_multiplicative_finsupp, Fintype.card_ulift, Fintype.card_fin]
  -- Over an algebraically closed extension `K`, the base change of `f` has the largest rank.
  refine ⟨⟨f, hf, fun K _ _ _ ↦ ?_⟩⟩
  have j := CommHopfAlgCat.quotientBaseChangeIso (K := K) I
  refine HopfIdeal.isMaximalTorus_of_splitRank_le
    ((torusCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _ j.symm)
      ((hI.baseChange K).torus K _)) ?_
  calc splitRank K (K ⊗[k] H) ≤ r := hr K
    _ = splitRank k (CommHopfAlgCat.quotient H I) := hrank.symm
    _ ≤ splitRank K (K ⊗[k] CommHopfAlgCat.quotient H I) := splitRank_le_splitRank_baseChange K
    _ = _ := (CommHopfAlgCat.ofIso j).splitRank_congr.symm

end TauCeti
