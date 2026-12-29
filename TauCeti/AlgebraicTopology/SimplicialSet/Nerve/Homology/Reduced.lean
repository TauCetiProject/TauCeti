/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Homotopy
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The augmented chain complex of the nerve of a preorder

Let `P` be a preorder. The `n`-simplices of its nerve are the chains `x₀ ≤ ⋯ ≤ xₙ` of `n + 1`
elements, and they index the summands of the augmented chain complex in degree `n + 1`. The
coefficient object in degree `0` belongs to the empty chain. This file describes the complex in
these terms: in every degree `n` there is an inclusion `R ⟶ Cₙ` for each monotone map
`Fin n →o P`, and the differential of a chain is the alternating sum of the chains obtained by
omitting one element, also for chains with a single element.

## Main declarations

* `CategoryTheory.nerve.ιChain`: the inclusion of the summand of a chain.
* `CategoryTheory.nerve.ιChain_d`: the differential of a chain.
* `CategoryTheory.nerve.ιChain_augmentedChainComplexMap_f`: the effect of a monotone map.
* `CategoryTheory.nerve.descChain`: the morphism out of the chains given by a family of morphisms.
* `CategoryTheory.nerve.exactAt_augmentedChainComplex_of_forall_le`: the complex of a conically
  contractible preorder is exact.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math.
  28 (1978), 1.5, for conically contractible posets.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial SSet

universe w v u

namespace CategoryTheory.nerve

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {P Q : Type w} [Preorder P] [Preorder Q] {R T : C}

/-- The inclusion of the summand of a chain of `n` elements of `P` in the augmented chain complex of
the nerve of `P` in degree `n`. In degree `0` it is the identification of the term of the complex
with the coefficient object. -/
def ιChain : ∀ {n : ℕ}, (Fin n →o P) → (R ⟶ ((nerve P).augmentedChainComplex R).X n)
  | 0, _ => ((nerve P).augmentedChainComplexXZeroIso R).inv
  | _ + 1, s => ιAugmentedChainComplex (orderHomEquiv s)

lemma ιChain_zero (s : Fin 0 →o P) :
    ιChain (R := R) s = ((nerve P).augmentedChainComplexXZeroIso R).inv := (rfl)

lemma ιChain_succ {n : ℕ} (s : Fin (n + 1) →o P) :
    ιChain (R := R) s = ιAugmentedChainComplex (orderHomEquiv s) := (rfl)

/-- Morphisms out of a term of the augmented chain complex agree when they agree on every chain. -/
@[ext]
lemma chain_hom_ext {n : ℕ} {f g : ((nerve P).augmentedChainComplex R).X n ⟶ T}
    (h : ∀ s : Fin n →o P, ιChain s ≫ f = ιChain s ≫ g) : f = g := by
  obtain _ | n := n
  · rw [← cancel_epi ((nerve P).augmentedChainComplexXZeroIso R).inv]
    simpa only [ιChain_zero] using h ⟨Fin.elim0, fun i ↦ i.elim0⟩
  · ext x
    obtain ⟨s, rfl⟩ := orderHomEquiv.surjective x
    simpa only [ιChain_succ] using h s

/-- The differential of a chain is the alternating sum of the chains obtained by omitting one
element. -/
@[reassoc (attr := simp)]
lemma ιChain_d {n : ℕ} (s : Fin (n + 1) →o P) :
    ιChain s ≫ ((nerve P).augmentedChainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • ιChain (s.comp i.succAboveOrderEmb.toOrderHom) := by
  obtain _ | n := n <;> simp [ιChain_succ, ιChain_zero]

/-- A monotone map sends a chain to its image. -/
@[reassoc (attr := simp)]
lemma ιChain_augmentedChainComplexMap_f {n : ℕ} (f : P →o Q) (s : Fin n →o P) :
    ιChain s ≫ (augmentedChainComplexMap (nerveMap f.monotone.functor) R).f n =
      ιChain (f.comp s) := by
  obtain _ | n := n <;> simp [ιChain_succ, ιChain_zero]

/-- A change of coefficients is applied before the inclusion of the summand of a chain. -/
@[reassoc (attr := simp)]
lemma ιChain_augmentedChainComplexFunctor_map_app_f {R' : C} (φ : R ⟶ R') {n : ℕ}
    (s : Fin n →o P) :
    ιChain s ≫ (((augmentedChainComplexFunctor C).map φ).app (nerve P)).f n = φ ≫ ιChain s := by
  obtain _ | n := n <;> simp [ιChain_succ, ιChain_zero]

/-- The morphism out of a term of the augmented chain complex with prescribed values on the
chains. -/
def descChain : ∀ {n : ℕ}, ((Fin n →o P) → (R ⟶ T)) →
    (((nerve P).augmentedChainComplex R).X n ⟶ T)
  | 0, φ => ((nerve P).augmentedChainComplexXZeroIso R).hom ≫ φ ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | _ + 1, φ => descAugmentedChainComplex fun x ↦ φ (orderHomEquiv.symm x)

@[reassoc (attr := simp)]
lemma ιChain_descChain {n : ℕ} (φ : (Fin n →o P) → (R ⟶ T)) (s : Fin n →o P) :
    ιChain s ≫ descChain φ = φ s := by
  obtain _ | n := n
  · rw [ιChain_zero, descChain, Iso.inv_hom_id_assoc]
    exact congrArg φ (OrderHom.ext _ _ (Subsingleton.elim _ _))
  · simp [ιChain_succ, descChain]

/-- The reduced homology of the nerve of a conically contractible preorder vanishes: here `g` is a
monotone map with `x ≤ g x` for all `x`, and `c` is an element with `c ≤ g x` for all `x`. -/
lemma exactAt_augmentedChainComplex_of_forall_le [CategoryWithHomology C] (g : P →o P) (c : P)
    (hg : ∀ x, x ≤ g x) (hc : ∀ x, c ≤ g x) (R : C) (n : ℕ) :
    ((nerve P).augmentedChainComplex R).ExactAt n := by
  obtain _ | n := n
  · have : (nerve P).Nonempty := ⟨nerveEquiv.symm c⟩
    exact augmentedChainComplex_exactAt_zero _ R
  · have := isIso_homologyMap_terminal_of_forall_le g c hg hc R n
    exact (augmentedChainComplex_exactAt_succ_iff _ R n).2 inferInstance

section Coord

open scoped Classical in
/-- The coefficient of a chain `t`: the morphism from a term of the augmented chain complex to the
coefficient object which is the identity on the summand of `t` and zero on the other summands. -/
def chainCoord {n : ℕ} (t : Fin n →o P) : ((nerve P).augmentedChainComplex R).X n ⟶ R :=
  descChain (Pi.single t (𝟙 R))

@[reassoc (attr := simp)]
lemma ιChain_chainCoord_self {n : ℕ} (t : Fin n →o P) : ιChain t ≫ chainCoord t = 𝟙 R := by
  simp [chainCoord]

@[reassoc]
lemma ιChain_chainCoord_of_ne {n : ℕ} {s t : Fin n →o P} (h : s ≠ t) :
    ιChain s ≫ chainCoord (R := R) t = 0 := by
  simp [chainCoord, h]

/-- If every chain of `n + 1` elements of `P` has a repetition, then the coefficient of a strictly
increasing chain of `n` elements vanishes on boundaries. -/
@[reassoc]
lemma d_chainCoord {P : Type w} [PartialOrder P] {n : ℕ} {t : Fin n →o P} (ht : StrictMono t)
    (hP : ∀ s : Fin (n + 1) →o P, ¬ StrictMono s) :
    ((nerve P).augmentedChainComplex R).d (n + 1) n ≫ chainCoord t = 0 := by
  ext s
  obtain ⟨j, hj⟩ : ∃ j : Fin n, s j.castSucc = s j.succ := by
    have h := hP s
    rw [Fin.strictMono_iff_lt_succ, not_forall] at h
    exact h.imp fun j hj ↦ (s.monotone j.castSucc_le_succ).eq_of_not_lt hj
  -- Omitting an element other than the `j`-th and the `j + 1`-st leaves a chain with a repetition.
  have hne (i : Fin (n + 1)) (hi : i ≠ j.castSucc ∧ i ≠ j.succ) :
      (-1) ^ (i : ℕ) • ιChain (s.comp i.succAboveOrderEmb.toOrderHom) ≫ chainCoord (R := R) t =
        0 := by
    rw [ιChain_chainCoord_of_ne, smul_zero]
    rintro rfl
    exact j.castSucc_lt_succ.ne
      (Fin.eq_of_injective_comp_succAbove ht.injective hi.1.symm hi.2.symm hj)
  -- Omitting either of these two gives the same chain, with opposite signs.
  have heq : s.comp j.castSucc.succAboveOrderEmb.toOrderHom =
      s.comp j.succ.succAboveOrderEmb.toOrderHom := by
    ext i
    simp [← Fin.swap_castSucc_succ_succAbove, Equiv.apply_swap_eq_self hj]
  simp only [ιChain_d_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp, comp_zero]
  rw [Fintype.sum_eq_add _ _ j.castSucc_lt_succ.ne hne, heq]
  simp [pow_succ]

end Coord

end CategoryTheory.nerve
