/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Interval
public import TauCeti.LinearAlgebra.InvariantBasisNumber
import TauCeti.Algebra.Category.ModuleCat.FunctorCategory
import TauCeti.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Uniqueness of the barcode

Interval decompositions of isomorphic persistence modules agree up to reindexing, even for
infinite multiplicities. This is the uniqueness theorem of Chazal, de Silva, Glisse and Oudot,
*The Structure and Stability of Persistence Modules*, Theorem 2.7, here over any ring with
invariant basis number.

Fix a nonempty interval `I`. A composite from its interval module back to itself through a
different interval module vanishes. Thus the block on copies of `I` in an isomorphism is itself
invertible, with inverse the same block of the inverse. This works for arbitrary coproducts
because vectors have finite support at each parameter. Evaluation anywhere in `I` now identifies
two free modules with bases indexed by the copies of `I`. Matching their bases for each `I`
gives the interval-preserving bijection `TauCeti.IntervalDecomposition.exists_equiv`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti

variable {R : Type} [Ring R] {I : Set ℝ}

namespace IntervalDecomposition

variable {V W : PersistenceModule R} (D : IntervalDecomposition R V)
  (E : IntervalDecomposition R W)

private abbrev summand (i : D.ι) := intervalModule R (D.I i) (D.ordConnected i)

private abbrev copies (hI : I.OrdConnected) :=
  fun _ : {i // D.I i = I} ↦ intervalModule R I hI

variable (hI : I.OrdConnected)

/-- Identify a summand on the selected support with the fixed interval module. -/
private def summandIso (i : {i // D.I i = I}) : D.summand i ≅ D.copies hI i :=
  eqToIso (by simp only [summand, copies, i.property])

/-- Insert the copies of the chosen interval into the decomposition. -/
private def blockι : ∐ (D.copies hI) ⟶ ∐ D.summand :=
  Sigma.map' Subtype.val fun i ↦ (D.summandIso hI i).inv

open scoped Classical in
/-- Retain precisely the copies of the chosen interval. -/
private def blockπ : ∐ D.summand ⟶ ∐ (D.copies hI) :=
  Sigma.desc fun i ↦ if hi : D.I i = I then
    (D.summandIso hI ⟨i, hi⟩).hom ≫ Sigma.ι (D.copies hI) ⟨i, hi⟩
  else 0

@[reassoc] private theorem blockι_comp_blockπ : D.blockι hI ≫ D.blockπ hI = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun i ↦ ?_
  simp [blockι, blockπ, i.property]

/-- Projecting to the selected block and inserting it again has no effect between
two copies of the interval. All terms from the other summands vanish. -/
private theorem comp_blockπ_blockι (f : intervalModule R I hI ⟶ ∐ D.summand)
    (g : ∐ D.summand ⟶ intervalModule R I hI) :
    f ≫ D.blockπ hI ≫ D.blockι hI ≫ g = f ≫ g := by
  classical
  rw [← sub_eq_zero, ← Preadditive.comp_sub]
  refine Sigma.comp_eq_zero_of_components D.summand _ _ fun i ↦ ?_
  by_cases hi : D.I i = I
  · simp [Preadditive.comp_sub, blockπ, blockι, hi]
  · rw [← Category.assoc]
    exact intervalModule_comp_eq_zero_of_ne (Ne.symm hi) _ _

/-- The diagonal block of an isomorphism and the corresponding block of its inverse
compose to the identity. -/
private theorem block_hom_inv_id (e : ∐ D.summand ≅ ∐ E.summand) :
    (D.blockι hI ≫ e.hom ≫ E.blockπ hI) ≫ (E.blockι hI ≫ e.inv ≫ D.blockπ hI) = 𝟙 _ := by
  classical
  refine Sigma.hom_ext _ _ fun i ↦ ?_
  refine Sigma.hom_ext_of_π (D.copies hI) _ _ fun j ↦ ?_
  have h := E.comp_blockπ_blockι hI (Sigma.ι (D.copies hI) i ≫ D.blockι hI ≫ e.hom)
    (e.inv ≫ D.blockπ hI ≫ Sigma.π (D.copies hI) j)
  simpa only [Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc, blockι_comp_blockπ_assoc]
    using h

/-- The free module with one basis vector per occurrence of the interval is the
evaluation of the corresponding block at any point of that interval. -/
private def copiesEquivFinsupp {t : ℝ} (ht : t ∈ I) :
    (∐ (D.copies hI)).obj t ≃ₗ[R] ({i // D.I i = I} →₀ R) :=
  (sigmaObjIso (D.copies hI) t).toLinearEquiv.trans <|
    (ModuleCat.coprodLinearEquivFinsupp ((intervalModule R I hI).obj t) _).trans <|
      Finsupp.mapRange.linearEquiv (intervalModuleObjEquiv ht)

/-- Every interval has the same multiplicity in decompositions of isomorphic persistence
modules. The equivalence of fibers retains arbitrary cardinal multiplicities. -/
theorem nonempty_equiv_fiber [InvariantBasisNumber R] (e : V ≅ W) (I : Set ℝ) :
    Nonempty ({i // D.I i = I} ≃ {j // E.I j = I}) := by
  by_cases h : I.Nonempty ∧ I.OrdConnected
  · obtain ⟨⟨t, ht⟩, hc⟩ := h
    let a : ∐ D.summand ≅ ∐ E.summand := D.iso.symm ≪≫ e ≪≫ E.iso
    let b : ∐ (D.copies hc) ≅ ∐ (E.copies hc) :=
      { hom := D.blockι hc ≫ a.hom ≫ E.blockπ hc
        inv := E.blockι hc ≫ a.inv ≫ D.blockπ hc
        hom_inv_id := D.block_hom_inv_id E hc a
        inv_hom_id := E.block_hom_inv_id D hc a.symm }
    exact ⟨(Module.Basis.ofRepr (D.copiesEquivFinsupp hc ht)).indexEquiv
      (.ofRepr ((b.app t).toLinearEquiv.trans (E.copiesEquivFinsupp hc ht)))⟩
  · have empty {U : PersistenceModule R} (A : IntervalDecomposition R U) :
        IsEmpty {i // A.I i = I} :=
      ⟨fun i ↦ h (i.property ▸ And.intro (A.nonempty i) (A.ordConnected i))⟩
    have := empty D
    have := empty E
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

/-- **Uniqueness of the barcode.** Any two interval decompositions of isomorphic persistence
modules over a ring with invariant basis number agree up to an interval-preserving bijection.
Neither the index types nor the modules at individual parameters need be finite. -/
theorem exists_equiv [InvariantBasisNumber R] (e : V ≅ W) :
    ∃ σ : D.ι ≃ E.ι, ∀ i, E.I (σ i) = D.I i := by
  let σ := fun I ↦ (D.nonempty_equiv_fiber E e I).some
  exact ⟨Equiv.ofFiberEquiv σ, Equiv.ofFiberEquiv_map σ⟩

end IntervalDecomposition

end TauCeti
