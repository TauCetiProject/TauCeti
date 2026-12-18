/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Intersection
public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Prod
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.FourSubspaces
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Isotropic subspaces meeting a tuple of Lagrangians

For a symplectic space over an arbitrary field, the tuples of at least four
Lagrangians admitting a nonzero isotropic witness to simultaneous half-dimension
bounds form a proper closed subset of the product. Its complement gives the open
condition excluding such witnesses in a product of period varieties.

This adapts Lawrence and Venkatesh's incidence argument and their four explicit
Lagrangians. The isotropy of the witness makes these four factors sufficient.

## References

* Brian Lawrence and Akshay Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §6, Lemma 6.4 and its proof,
  pp. 33–34.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The locus of tuples admitting a nonzero isotropic witness to all half-dimension
bounds. For a symplectic space of dimension `2 * d` this is a locus of Lagrangian tuples. -/
noncomputable def lagrangianHalfDimensionLocus (B : LinearMap.BilinForm k V) (d r : ℕ) :
    Set (isotropicProduct B d r).left :=
  isotropicHalfDimensionLocus (isotropicProduct B d r).hom (isotropicProductπ B d r)
    (isotropicProductπ_toSpec B d r) B (finrank k V)

variable [FiniteDimensional k V]

/-- The simultaneous half-dimension condition is closed in the product. -/
theorem isClosed_lagrangianHalfDimensionLocus (B : LinearMap.BilinForm k V) (d r : ℕ) :
    IsClosed (lagrangianHalfDimensionLocus B d r) :=
  isClosed_isotropicHalfDimensionLocus _ _ (isotropicProductπ_toSpec B d r) B _

variable {B : LinearMap.BilinForm k V} {d r : ℕ}

/-- The geometric points of the simultaneous half-dimension locus. -/
theorem mem_lagrangianHalfDimensionLocus_iff {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (x : Spec (.of K) ⟶ (isotropicProduct B d r).left)
    (hx : x ≫ (isotropicProduct B d r).hom = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (P : Fin r → G(d, K ⊗[k] V; K))
    (hP : ∀ i, x ≫ isotropicProductπ B d r i = toSchemeHom (P i)) :
    x (IsLocalRing.closedPoint K) ∈ lagrangianHalfDimensionLocus B d r ↔
      ∃ W : Submodule K (K ⊗[k] V), W ≠ ⊥ ∧ W ≤ (B.baseChange K).orthogonal W ∧
        ∀ i, finrank K W ≤ 2 * finrank K ↥(W ⊓ (P i).toSubmodule) :=
  mem_isotropicHalfDimensionLocus_iff _ _ (isotropicProductπ_toSpec B d r) B x hx P hP
    Module.finrank_baseChange

private theorem exists_lagrangianPoint_mem_iff {K : Type u} [Field K] [Algebra k K]
    [IsAlgClosed K] (hnd : (B.baseChange K).Nondegenerate)
    (hd : 2 * d = finrank K (K ⊗[k] V)) (T : Fin r → Submodule K (K ⊗[k] V))
    (hT : ∀ i, T i = (B.baseChange K).orthogonal (T i)) :
    ∃ x : Spec (.of K) ⟶ (isotropicProduct B d r).left,
      x (IsLocalRing.closedPoint K) ∈ lagrangianHalfDimensionLocus B d r ↔
        ∃ W : Submodule K (K ⊗[k] V), W ≠ ⊥ ∧ W ≤ (B.baseChange K).orthogonal W ∧
          ∀ i, finrank K W ≤ 2 * finrank K ↥(W ⊓ T i) := by
  have hq (i : Fin r) : finrank K ((K ⊗[k] V) ⧸ T i) = d :=
    (LinearMap.BilinForm.finrank_and_finrank_quotient_of_eq_orthogonal hnd (hT i) hd).2
  let P := fun i ↦ ofFinrankQuotient (T i) (hq i)
  have hP (i : Fin r) : (P i).toSubmodule = T i :=
    toSubmodule_ofFinrankQuotient (T i) (hq i)
  have hi (i : Fin r) : (P i).toSubmodule ≤ (B.baseChange K).orthogonal (P i).toSubmodule := by
    simpa only [hP i] using (hT i).le
  obtain ⟨x, hx, hp⟩ := exists_isotropicProductPoint B d r P hi
  have hQ := congrArg (fun S : Fin r → Submodule K (K ⊗[k] V) ↦
    ∃ W : Submodule K (K ⊗[k] V), W ≠ ⊥ ∧ W ≤ (B.baseChange K).orthogonal W ∧
      ∀ i, finrank K W ≤ 2 * finrank K ↥(W ⊓ S i)) (funext hP)
  exact ⟨x, (mem_lagrangianHalfDimensionLocus_iff x hx P hp).trans (Iff.of_eq hQ)⟩

/-- For at least four Lagrangians there is a tuple outside the half-dimension locus. -/
theorem lagrangianHalfDimensionLocus_ne_univ (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hd : 2 * d = finrank k V) (hr : 4 ≤ r) :
    lagrangianHalfDimensionLocus B d r ≠ Set.univ := by
  let K := AlgebraicClosure k
  have ha : (B.baseChange K).IsAlt := hB.baseChange
  have hn := hnd.baseChange K
  obtain ⟨m, hm, L, G, hL, hG, h⟩ := ha.exists_four_lagrangians hn
  have hdim := hd.trans (Module.finrank_baseChange (R := K)).symm
  have : m = d := by omega
  subst m
  let a : Fin d → K := Infinite.natEmbedding K ∘ Fin.val
  have hinj : Function.Injective a := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  let T := fun i : Fin r ↦
    if i.val = 0 then L else if i.val = 1 then G 0 else if i.val = 2 then G 1 else G a
  have ht (i : Fin r) : T i = (B.baseChange K).orthogonal (T i) := by
    unfold T
    split_ifs <;> first | exact hL | exact hG _
  obtain ⟨x, hx⟩ := exists_lagrangianPoint_mem_iff hn hdim T ht
  intro he
  obtain ⟨W, hw, hi, hW⟩ := hx.mp (by rw [he]; exact Set.mem_univ _)
  exact hw (h a hinj W hi (hW ⟨0, by omega⟩) (hW ⟨1, by omega⟩)
    (hW ⟨2, by omega⟩) (hW ⟨3, by omega⟩))

/-- The locus is empty exactly in dimension zero, for any number of factors. -/
theorem lagrangianHalfDimensionLocus_eq_empty_iff (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hd : 2 * d = finrank k V) :
    lagrangianHalfDimensionLocus B d r = ∅ ↔ d = 0 := by
  constructor
  · intro he
    by_contra hne
    let K := AlgebraicClosure k
    have ha : (B.baseChange K).IsAlt := hB.baseChange
    have hn := hnd.baseChange K
    obtain ⟨L, _, hL⟩ := ha.exists_le_eq_orthogonal
      (bot_le : (⊥ : Submodule K (K ⊗[k] V)) ≤ _)
    have hdim := hd.trans (Module.finrank_baseChange (R := K)).symm
    have hl := (LinearMap.BilinForm.finrank_and_finrank_quotient_of_eq_orthogonal hn hL hdim).1
    obtain ⟨x, hx⟩ := exists_lagrangianPoint_mem_iff hn hdim (fun _ : Fin r ↦ L) (fun _ ↦ hL)
    have hm : x (IsLocalRing.closedPoint K) ∈ lagrangianHalfDimensionLocus B d r := by
      refine hx.mpr ⟨L, ?_, hL.le, ?_⟩
      · intro hz
        rw [hz, finrank_bot] at hl
        omega
      · intro _
        rw [inf_idem]
        omega
    exact Set.notMem_empty _ (he ▸ hm)
  · intro hd0
    rw [lagrangianHalfDimensionLocus, ← hd, hd0, mul_zero, isotropicHalfDimensionLocus_zero]

end Module.Grassmannian
