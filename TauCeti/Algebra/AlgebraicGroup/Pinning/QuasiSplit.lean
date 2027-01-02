/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.Pinning.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.Pinning.Rescale
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Pinnings of quasi-split groups

Let `G` be a reductive group over a field `k` of characteristic zero, with a Borel subgroup `B` over
`k` and a torus `T` in `B` over `k` which is a maximal torus over an algebraic closure of `k`. So
`G` is quasi-split. Over a finite Galois extension `L` of `k` which splits `T`, the group `G_L` has
a pinning with torus `T_L` and Borel subgroup `B_L`. This file shows that the pinning can be chosen
stable under the Galois group of `L` over `k`: every automorphism `σ` of `L` over `k` permutes the
simple root vectors.

The torus and the Borel subgroup are stable because they are defined over `k`, so `σ` permutes the
simple roots, through its action on the characters of `T_L`, and it carries the root space of `α` to
that of `σ α`. A nonzero vector of the root space of `α` which is fixed by the stabilizer of `α`
exists by Galois descent. One such vector for each orbit of simple roots, transported along the
orbit, gives the simple root vectors. This step does not depend on the characteristic, which is
assumed to be zero only to have some pinning with the given torus and Borel subgroup.

An isomorphism of `G_L` with a split group which matches this pinning with one defined over `k`
exhibits `G` as a form of the split group whose cocycle takes values in the pinned automorphisms;
see `TauCeti.Pinning.comapOfIso_symm_trans_scalarConjIso_eq_reindex`. If the split group has the
same based root datum, there is such an isomorphism; see
`TauCeti.SplitMaximalTorus.RootModel.exists_iso_comapOfIso_eq_reindex_formCocycle_eq` in the file
`TauCeti/Algebra/AlgebraicGroup/Pinning/Root/Model/QuasiSplit.lean`. So `G` is a pinned twist of the
split group (`TauCeti.HopfIdeal.IsBorel.exists_isPinnedTwist` in the same file).

## Main declarations

* `TauCeti.Pinning.exists_pinning_scalarConj_eq_reindex`: in any characteristic, a pinning whose
  torus and Borel subgroup are stable can be rescaled to a stable pinning.
* `TauCeti.SplitMaximalTorus.exists_pinning_scalarConj_eq_reindex`: in characteristic zero, a stable
  torus and a stable Borel subgroup containing it belong to a stable pinning.
* `TauCeti.HopfIdeal.IsBorel.exists_pinning_scalarConj_eq_reindex`: the case of a torus and a Borel
  subgroup defined over `k`.
* `TauCeti.HopfIdeal.IsBorel.exists_finiteGalois_pinning_scalarConj_eq_reindex`: a Borel subgroup
  over `k` which contains a closed subgroup over `k` that is a maximal torus over an algebraic
  closure of `k` gives a stable pinning over some finite Galois extension of `k`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 (pinnings) and Chapter 7
  (quasi-split forms).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k L : Type u} [Field L] {r : ℕ}

section Stable

variable [CommRing k] [Algebra k L] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Finite (L ≃ₐ[k] L)]

/-- Nonzero vectors in the nonzero weight spaces of the Lie algebra which the automorphisms of the
base permute through their action on the characters. -/
private theorem SplitMaximalTorus.exists_equivariant_weightVector
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
    (hT : ∀ σ : L ≃ₐ[k] L, ∃ φ, T.scalarConj σ = T.reindex φ) :
    ∃ x : (ULift.{u} (Fin r) →₀ ℤ) → L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H),
      ∀ α, Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ≠ ⊥ →
        Derivation.cotangentDualBaseChangeEquiv k L H (x α) ∈
          Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ∧
        x α ≠ 0 ∧ ∀ σ : L ≃ₐ[k] L, x ((T.scalarAction hT σ).toAdd α) = σ • x α := by
  classical
  let W (α : ULift.{u} (Fin r) →₀ ℤ) :
      Submodule L (L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) :=
    (Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)).comap
      (Derivation.cotangentDualBaseChangeEquiv k L H).toLinearMap
  have hW (σ : L ≃ₐ[k] L) (α) (z) (hz : z ∈ W α) : σ • z ∈ W ((T.scalarAction hT σ).toAdd α) :=
    (T.cotangentDualBaseChangeEquiv_smul_mem_adjointWeightSpace_scalarAction_iff σ α).mpr hz
  have hne (σ : L ≃ₐ[k] L) (α) (h : W α ≠ ⊥) : W ((T.scalarAction hT σ).toAdd α) ≠ ⊥ := by
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp h
    exact (Submodule.ne_bot_iff _).mpr ⟨σ • z, hW σ α z hz, (smul_ne_zero_iff_ne σ).mpr hz0⟩
  let _ : SMul (L ≃ₐ[k] L) {α // W α ≠ ⊥} :=
    ⟨fun σ α ↦ ⟨(T.scalarAction hT σ).toAdd α, hne σ α α.property⟩⟩
  have hsmul (σ : L ≃ₐ[k] L) (α : {α // W α ≠ ⊥}) :
      (σ • α).val = (T.scalarAction hT σ).toAdd α.val := rfl
  let _ : MulAction (L ≃ₐ[k] L) {α // W α ≠ ⊥} :=
    { one_smul α := Subtype.ext (by simp [hsmul])
      mul_smul σ τ α := Subtype.ext (by simp [hsmul]) }
  have : SMulDistribClass (L ≃ₐ[k] L) L (L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) :=
    ⟨ScalarAut.smul_smulₛₗ⟩
  obtain ⟨x, hxW, hx0, hx⟩ := GaloisDescent.exists_equivariant_mem_ne_zero (G := L ≃ₐ[k] L)
    (W := fun α : {α // W α ≠ ⊥} ↦ W α) (fun α ↦ α.property) fun σ α z hz ↦ by
      rw [hsmul]
      exact hW σ α z hz
  refine ⟨fun α ↦ if h : W α ≠ ⊥ then x ⟨α, h⟩ else 0, fun α hα ↦ ?_⟩
  have hα' : W α ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hα
    exact (Submodule.ne_bot_iff _).mpr ⟨(Derivation.cotangentDualBaseChangeEquiv k L H).symm y,
      by simpa [W] using hy, by simpa using hy0⟩
  simp only [dite_eq_left hα']
  refine ⟨hxW ⟨α, hα'⟩, hx0 _, fun σ ↦ ?_⟩
  rw [dite_eq_left (hne σ α hα')]
  exact hx σ ⟨α, hα'⟩

variable [Algebra.Smooth k H]

/-- **A pinning with stable torus and stable Borel subgroup can be rescaled to a stable pinning.**
Let `L` be a field and an algebra over a commutative ring `k` with finitely many automorphisms, and
let `G` be a smooth affine group over `k`. Let `P` be a pinning of `G_L` whose torus and Borel
subgroup are stable under the automorphisms of `L` over `k`. Then `G_L` has a pinning with the same
torus and Borel subgroup whose conjugate by every automorphism `σ` is its reindexing by the inverse
of the action of `σ` on the characters of the torus. That is, `σ` maps the root vector at `α` to the
root vector at `σ α`. The characteristic of `L` is arbitrary. -/
theorem Pinning.exists_pinning_scalarConj_eq_reindex
    (P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r)
    (hT : ∀ σ : L ≃ₐ[k] L, ∃ φ, P.torus.scalarConj σ = P.torus.reindex φ)
    (hB : ∀ σ : L ≃ₐ[k] L, CommHopfAlgCat.mapBaseChangeHopfIdeal σ P.borel = P.borel) :
    ∃ Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r,
      Q.torus = P.torus ∧ Q.borel = P.borel ∧
        ∀ σ : L ≃ₐ[k] L, Q.scalarConj σ = Q.reindex (P.torus.scalarAction hT σ).toAdd.symm := by
  obtain ⟨x, hx'⟩ := P.torus.exists_equivariant_weightVector hT
  have hx (α) (hα : P.torus.IsSimpleRoot P.borel α) :=
    hx' α ((Submodule.ne_bot_iff _).mpr hα.isPositiveRoot.exists_mem_ne_zero)
  -- The equivariant vectors are multiples `a α` of the root vectors of `P`.
  have h (α : ULift.{u} (Fin r) →₀ ℤ) : ∃ a : L, ∀ hα : P.torus.IsSimpleRoot P.borel α,
      a • P.rootVector ⟨α, hα⟩ = Derivation.cotangentDualBaseChangeEquiv k L H (x α) := by
    by_cases hα : P.torus.IsSimpleRoot P.borel α
    · obtain ⟨a, ha⟩ := (P.rootSpaceEquiv ⟨α, hα⟩).surjective ⟨_, (hx α hα).1⟩
      exact ⟨a, fun _ ↦ by rw [← P.coe_rootSpaceEquiv_apply, ha]⟩
    · exact ⟨0, fun h ↦ absurd h hα⟩
  choose a ha using h
  obtain ⟨Q, hQT, hQB, hQ⟩ := (P.exists_rootVector_eq_smul_iff a).mpr fun α hα ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ (hx α hα).2.1 <| by simpa [h0] using (ha α hα).symm
  have hQx (α) (hα : Q.torus.IsSimpleRoot Q.borel α) :
      Q.rootVector ⟨α, hα⟩ = Derivation.cotangentDualBaseChangeEquiv k L H (x α) :=
    have hα' : P.torus.IsSimpleRoot P.borel α := by rwa [hQT, hQB]
    (hQ α hα hα').trans (ha α hα')
  refine ⟨Q, hQT.symm, hQB.symm, fun σ ↦ ext_rootVector ?_ ?_ fun α h₁ _ ↦ ?_⟩
  · rw [scalarConj_torus, reindex_torus, ← hQT, P.torus.scalarConj_eq_reindex_scalarAction hT]
  · rw [scalarConj_borel, reindex_borel, ← hQB, hB σ]
  · have hα := (Q.isSimpleRoot_scalarConj_iff σ α).mp h₁
    rw [scalarConj_rootVector, reindex_rootVector, hQx, hQx, LinearEquiv.symm_apply_apply,
      AddEquiv.symm_symm]
    rw [← hQT, ← hQB] at hα
    exact congrArg _ ((hx α hα).2.2 σ).symm

/-- **A stable torus and a stable Borel subgroup belong to a stable pinning.** Let `L` be a field of
characteristic zero and an algebra over a commutative ring `k` with finitely many automorphisms, for
instance a finite extension of a field `k`, and let `G` be a smooth affine group over `k` such that
`G_L` is reductive. Let `T` be a split maximal torus of `G_L`, contained in a Borel subgroup `B`,
both stable under the automorphisms of `L` over `k`. Then `G_L` has a pinning with torus `T` and
Borel subgroup `B` whose conjugate by every automorphism `σ` is its reindexing by the inverse of the
action of `σ` on the characters of `T`. -/
theorem SplitMaximalTorus.exists_pinning_scalarConj_eq_reindex [CharZero L]
    (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
    {B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)}
    (hH : reductiveCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.of L (CommHopfAlgCat.baseChange (K := L) H)))
    (hT : ∀ σ : L ≃ₐ[k] L, ∃ φ, T.scalarConj σ = T.reindex φ)
    (hBorel : B.IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H)) (hBT : B ≤ T.definingIdeal)
    (hB : ∀ σ : L ≃ₐ[k] L, CommHopfAlgCat.mapBaseChangeHopfIdeal σ B = B) :
    ∃ P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r, P.torus = T ∧ P.borel = B ∧
      ∀ σ : L ≃ₐ[k] L, P.scalarConj σ = P.reindex (T.scalarAction hT σ).toAdd.symm := by
  obtain ⟨P, rfl, rfl⟩ := T.exists_pinning hH hBorel hBT
  exact P.exists_pinning_scalarConj_eq_reindex hT hB

end Stable

namespace HopfIdeal

variable [Field k] [CharZero k] [Algebra k L] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {B I : HopfIdeal k H}

/-- **A Borel subgroup and a torus in it, both over `k`, belong to a pinning which is stable under
the automorphisms of a splitting field.** Let `G` be a reductive group over a field `k` of
characteristic zero, and let `B` be a Borel subgroup of `G` over `k` which contains a closed
subgroup defined by `I`. Let `L` be an extension of `k` with finitely many automorphisms, for
instance a finite one, over which this subgroup is the torus of a split maximal torus `T` of `G_L`.
Then `G_L` has a pinning with torus `T` and Borel subgroup `B_L` whose conjugate by every
automorphism `σ` of `L` over `k` is its reindexing by the inverse of the action of `σ` on the
characters of `T`. -/
theorem IsBorel.exists_pinning_scalarConj_eq_reindex [Finite (L ≃ₐ[k] L)]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (hB : B.IsBorel k H)
    (hBI : B ≤ I) (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
    (hT : T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :
    ∃ P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r,
      P.torus = T ∧ P.borel = CommHopfAlgCat.baseChangeHopfIdeal (K := L) B ∧
        ∀ σ : L ≃ₐ[k] L, P.scalarConj σ = P.reindex (T.scalarAction
          (fun τ ↦ SplitMaximalTorus.exists_scalarConj_eq_reindex τ hT) σ).toAdd.symm :=
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  T.exists_pinning_scalarConj_eq_reindex hH.baseChange _ (hB.isBorelOver.baseChange L)
    (hT ▸ CommHopfAlgCat.baseChangeHopfIdeal_mono hBI)
    fun σ ↦ CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal σ B

/-- **A Borel subgroup over `k` containing a geometrically maximal torus gives a Galois-stable
pinning over a finite Galois extension.** Let `G` be a reductive group over a field `k` of
characteristic zero, and let `B` be a Borel subgroup of `G` over `k` which contains a closed
subgroup `S`, defined by `I`, which is a maximal torus over the algebraic closure of `k`. Then there
are a finite Galois extension `E` of `k` and a pinning of `G_E` with torus `S_E` and Borel subgroup
`B_E` whose conjugate by every element of the Galois group is one of its reindexings. -/
theorem IsBorel.exists_finiteGalois_pinning_scalarConj_eq_reindex
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (hB : B.IsBorel k H)
    (hBI : B ≤ I) (hI : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) I)) :
    ∃ (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) (r : ℕ)
      (P : Pinning E (CommHopfAlgCat.baseChange (K := E) H) r),
      P.torus.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := E) I ∧
        P.borel = CommHopfAlgCat.baseChangeHopfIdeal (K := E) B ∧
          ∀ σ : E ≃ₐ[k] E, ∃ φ, P.scalarConj σ = P.reindex φ := by
  obtain ⟨E, r, T, hT⟩ := SplitMaximalTorus.exists_finiteGalois_definingIdeal_eq hI
  obtain ⟨P, hPT, hPB, hP⟩ := hB.exists_pinning_scalarConj_eq_reindex hH hBI T hT
  exact ⟨E, r, P, by rw [hPT, hT], hPB, fun σ ↦ ⟨_, hP σ⟩⟩

end HopfIdeal

end TauCeti
