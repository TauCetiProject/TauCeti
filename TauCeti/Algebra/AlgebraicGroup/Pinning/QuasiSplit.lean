/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
public import TauCeti.Algebra.AlgebraicGroup.Pinning.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Pinnings of quasi-split groups

Let `G` be a reductive group over a field `k` of characteristic zero, with a Borel subgroup `B` and
a maximal torus `T` in `B`, both defined over `k`. So `G` is quasi-split. Over a finite Galois
extension `L` of `k` which splits `T`, the group `G_L` has a pinning with torus `T_L` and Borel
subgroup `B_L`. This file shows that the pinning can be chosen stable under the Galois group of `L`
over `k`: every automorphism `σ` of `L` over `k` permutes the simple root vectors.

The torus and the Borel subgroup are stable because they are defined over `k`, so `σ` permutes the
simple roots, through its action on the characters of `T_L`, and it carries the root space of `α` to
that of `σ α`. A nonzero vector of the root space of `α` which is fixed by the stabilizer of `α`
exists by Galois descent. One such vector for each orbit of simple roots, transported along the
orbit, gives the simple root vectors.

An isomorphism of `G_L` with a split group which matches this pinning with one defined over `k`
exhibits `G` as a form of the split group whose cocycle takes values in the pinned automorphisms;
see `TauCeti.Pinning.comapOfIso_symm_trans_scalarConjIso`.

## Main declarations

* `TauCeti.SplitMaximalTorus.exists_pinning_scalarConj_eq_reindex`: a stable torus and a stable
  Borel subgroup containing it belong to a stable pinning.
* `TauCeti.HopfIdeal.IsBorel.exists_pinning_scalarConj_eq_reindex`: the case of a torus and a Borel
  subgroup defined over `k`.
* `TauCeti.HopfIdeal.IsBorel.exists_finiteGalois_pinning_scalarConj_eq_reindex`: a quasi-split group
  has a stable pinning over some finite Galois extension of `k`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §5.1 (pinnings) and Chapter 7 (quasi-split forms).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

namespace SplitMaximalTorus

variable (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
  {hT : ∀ σ : L ≃ₐ[k] L, ∃ φ, T.scalarConj σ = T.reindex φ}
  {B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)}

variable [Finite (L ≃ₐ[k] L)]

variable (hT) in
/-- Nonzero simple root vectors which the automorphisms of the base permute through their action on
the simple roots. -/
private theorem exists_equivariant_rootVector
    (hB : ∀ σ : L ≃ₐ[k] L, CommHopfAlgCat.mapBaseChangeHopfIdeal σ B = B) :
    ∃ x : (ULift.{u} (Fin r) →₀ ℤ) → L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H),
      ∀ α, T.IsSimpleRoot B α →
        Derivation.cotangentDualBaseChangeEquiv k L H (x α) ∈
          Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ∧
        x α ≠ 0 ∧ ∀ σ : L ≃ₐ[k] L, x ((T.scalarAction hT σ).toAdd α) = σ • x α := by
  classical
  let _ : MulAction (L ≃ₐ[k] L) {α // T.IsSimpleRoot B α} :=
    { smul σ α := ⟨(T.scalarAction hT σ).toAdd α,
        (T.isSimpleRoot_scalarAction_iff σ (hB σ) _).mpr α.property⟩
      one_smul α := Subtype.ext <|
        show (T.scalarAction hT 1).toAdd α.val = α.val by simp
      mul_smul σ τ α := Subtype.ext <|
        show (T.scalarAction hT (σ * τ)).toAdd α.val =
          (T.scalarAction hT σ).toAdd ((T.scalarAction hT τ).toAdd α.val) by simp }
  have hsmul (σ : L ≃ₐ[k] L) (α : {α // T.IsSimpleRoot B α}) :
      (σ • α).val = (T.scalarAction hT σ).toAdd α.val := rfl
  have : SMulDistribClass (L ≃ₐ[k] L) L (L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) :=
    ⟨ScalarAut.smul_smulₛₗ⟩
  obtain ⟨x, hxW, hx0, hx⟩ := GaloisDescent.exists_equivariant_mem_ne_zero (G := L ≃ₐ[k] L)
    (W := fun α : {α // T.IsSimpleRoot B α} ↦
      (Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α.val)).comap
        (Derivation.cotangentDualBaseChangeEquiv k L H).toLinearMap)
    (fun α ↦ by
      obtain ⟨y, hy, hy0⟩ := α.property.isPositiveRoot.exists_mem_ne_zero
      exact (Submodule.ne_bot_iff _).mpr ⟨(Derivation.cotangentDualBaseChangeEquiv k L H).symm y,
        by simpa using hy, by simpa using hy0⟩)
    fun σ α z hz ↦ by
      rw [Submodule.mem_comap, hsmul]
      exact (T.cotangentDualBaseChangeEquiv_smul_mem_adjointWeightSpace_scalarAction_iff σ _).mpr hz
  refine ⟨fun α ↦ if h : T.IsSimpleRoot B α then x ⟨α, h⟩ else 0, fun α hα ↦ ?_⟩
  simp only [dite_eq_left hα]
  refine ⟨hxW ⟨α, hα⟩, hx0 _, fun σ ↦ ?_⟩
  rw [dite_eq_left ((T.isSimpleRoot_scalarAction_iff σ (hB σ) _).mpr hα)]
  exact hx σ ⟨α, hα⟩

variable [Algebra.Smooth k H] [CharZero k]

/-- **A stable torus and a stable Borel subgroup belong to a stable pinning.** Let `L` be an
extension of a field `k` of characteristic zero with finitely many automorphisms, for instance a
finite extension, and let `G` be an affine group over `k` such that `G_L` is reductive. Let `T` be a
split maximal torus of `G_L`, contained in a Borel subgroup `B`, both stable under the automorphisms
of `L` over `k`. Then `G_L` has a pinning with torus `T` and Borel subgroup `B` whose conjugate by
every automorphism `σ` is its reindexing by the inverse of the action of `σ` on the characters of
`T`. That is, `σ` maps the root vector at `α` to the root vector at `σ α`. -/
theorem exists_pinning_scalarConj_eq_reindex
    (hH : reductiveCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.of L (CommHopfAlgCat.baseChange (K := L) H)))
    (hT : ∀ σ : L ≃ₐ[k] L, ∃ φ, T.scalarConj σ = T.reindex φ)
    (hBorel : B.IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H)) (hBT : B ≤ T.definingIdeal)
    (hB : ∀ σ : L ≃ₐ[k] L, CommHopfAlgCat.mapBaseChangeHopfIdeal σ B = B) :
    ∃ P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r, P.torus = T ∧ P.borel = B ∧
      ∀ σ : L ≃ₐ[k] L, P.scalarConj σ = P.reindex (T.scalarAction hT σ).toAdd.symm := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨x, hx⟩ := T.exists_equivariant_rootVector hT hB
  let P := T.pinningOfRootVector hH hBorel hBT
    (fun α ↦ Derivation.cotangentDualBaseChangeEquiv k L H (x α)) (fun α hα ↦ (hx α hα).1)
    fun α hα ↦ (LinearEquiv.map_ne_zero_iff _).mpr (hx α hα).2.1
  refine ⟨P, T.pinningOfRootVector_torus .., T.pinningOfRootVector_borel .., fun σ ↦
    Pinning.ext_rootVector ?_ ?_ fun α h₁ _ ↦ ?_⟩
  · rw [Pinning.scalarConj_torus, Pinning.reindex_torus, T.pinningOfRootVector_torus,
      T.scalarConj_eq_reindex_scalarAction hT]
  · rw [Pinning.scalarConj_borel, Pinning.reindex_borel, T.pinningOfRootVector_borel, hB σ]
  · have hα := (P.isSimpleRoot_scalarConj_iff σ α).mp h₁
    rw [T.pinningOfRootVector_torus, T.pinningOfRootVector_borel] at hα
    rw [Pinning.scalarConj_rootVector, Pinning.reindex_rootVector,
      T.pinningOfRootVector_rootVector, T.pinningOfRootVector_rootVector,
      LinearEquiv.symm_apply_apply]
    exact congrArg _ ((hx α hα).2.2 σ).symm

end SplitMaximalTorus

namespace HopfIdeal

variable [Algebra.Smooth k H] [CharZero k] {B I : HopfIdeal k H}

/-- **A quasi-split group has a pinning which is stable under the automorphisms of a splitting
field.** Let `G` be a reductive group over a field `k` of characteristic zero, and let `B` be a
Borel subgroup of `G` over `k` which contains a closed subgroup defined by `I`. Let `L` be an
extension of `k` with finitely many automorphisms, for instance a finite one, over which this
subgroup is the torus of a split maximal torus `T` of `G_L`. Then `G_L` has a pinning with torus `T`
and Borel subgroup `B_L` whose conjugate by every automorphism `σ` of `L` over `k` is its reindexing
by the inverse of the action of `σ` on the characters of `T`. -/
theorem IsBorel.exists_pinning_scalarConj_eq_reindex [Finite (L ≃ₐ[k] L)]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (hB : B.IsBorel k H)
    (hBI : B ≤ I) (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
    (hT : T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :
    ∃ P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r,
      P.torus = T ∧ P.borel = CommHopfAlgCat.baseChangeHopfIdeal (K := L) B ∧
        ∀ σ : L ≃ₐ[k] L, P.scalarConj σ = P.reindex (T.scalarAction
          (fun τ ↦ SplitMaximalTorus.exists_scalarConj_eq_reindex τ hT) σ).toAdd.symm :=
  T.exists_pinning_scalarConj_eq_reindex hH.baseChange _ (hB.isBorelOver.baseChange L)
    (hT ▸ CommHopfAlgCat.baseChangeHopfIdeal_mono hBI)
    fun σ ↦ CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal σ B

/-- **A quasi-split group has a Galois-stable pinning over a finite Galois extension.** Let `G` be a
reductive group over a field `k` of characteristic zero, and let `B` be a Borel subgroup of `G` over
`k` which contains a closed subgroup `S`, defined by `I`, which is a maximal torus over the
algebraic closure of `k`. Then there are a finite Galois extension `E` of `k` and a pinning of `G_E`
with torus `S_E` and Borel subgroup `B_E` whose conjugate by every element of the Galois group is
one of its reindexings. -/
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
