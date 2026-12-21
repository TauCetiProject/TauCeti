/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Independence.InfinitePi

/-!
# The lexicographic chamber of complex tuples

`TauCeti.lexChamber n` is the set of tuples `z : Fin n → ℂ` that are strictly increasing for the
lexicographic order of `(Re z, Im z)`. Every tuple of distinct complex numbers has exactly one
reordering in it (`TauCeti.exists_comp_perm_mem_lexChamber`,
`TauCeti.eq_of_mem_lexChamber_of_prod_eq`), so it is a fundamental domain for the permutation
action on tuples with distinct entries. Since almost every tuple has distinct entries, the
integral over `ℂ ^ n` of a symmetric function is `n!` times its integral over the chamber
(`TauCeti.lintegral_eq_factorial_mul_setLIntegral_lexChamber`).
-/

public section

noncomputable section

open MeasureTheory Set Polynomial
open scoped ENNReal

namespace TauCeti

variable {n : ℕ}

/-- The tuples of complex numbers that are strictly increasing for the lexicographic order of
`(Re z, Im z)`. Every tuple of distinct complex numbers has exactly one reordering in it. -/
def lexChamber (n : ℕ) : Set (Fin n → ℂ) :=
  {z | StrictMono fun i ↦ toLex ((z i).re, (z i).im)}

/-- Membership in the lexicographic chamber. -/
@[simp]
theorem mem_lexChamber_iff {z : Fin n → ℂ} :
    z ∈ lexChamber n ↔ StrictMono fun i ↦ toLex ((z i).re, (z i).im) :=
  Iff.rfl

/-- A tuple in the lexicographic chamber has distinct entries. -/
theorem injective_of_mem_lexChamber {z : Fin n → ℂ} (hz : z ∈ lexChamber n) :
    Function.Injective z :=
  fun _ _ h ↦ hz.injective (congrArg (fun w : ℂ ↦ toLex (w.re, w.im)) h)

/-- Two tuples in the lexicographic chamber that are the roots of the same polynomial, with
multiplicity, are equal. -/
theorem eq_of_mem_lexChamber_of_prod_eq {z w : Fin n → ℂ} (hz : z ∈ lexChamber n)
    (hw : w ∈ lexChamber n) (h : ∏ i, (X - C (z i)) = ∏ i, (X - C (w i))) : z = w := by
  have hroots (v : Fin n → ℂ) : (∏ i, (X - C (v i))).roots = Finset.univ.val.map v := by
    simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
      roots_multiset_prod_X_sub_C (Finset.univ.val.map v)
  have hmap : Finset.univ.val.map z = Finset.univ.val.map w := by
    rw [← hroots, ← hroots, h]
  have hrange : Set.range z = Set.range w := by
    ext x
    have hx := congrArg (x ∈ ·) hmap
    simpa [Multiset.mem_map] using hx
  have hkey := (StrictMono.range_inj_of_wellFoundedLT hz hw).1 (by
    rw [Set.range_comp' (fun v : ℂ ↦ toLex (v.re, v.im)) z,
      Set.range_comp' (fun v : ℂ ↦ toLex (v.re, v.im)) w, hrange])
  funext i
  exact Complex.equivRealProd.injective (toLex.injective (congrFun hkey i))

/-- Every tuple of distinct complex numbers has a reordering in the lexicographic chamber. -/
theorem exists_comp_perm_mem_lexChamber {z : Fin n → ℂ} (hz : Function.Injective z) :
    ∃ σ : Equiv.Perm (Fin n), z ∘ σ ∈ lexChamber n := by
  let k : Fin n → ℝ ×ₗ ℝ := fun i ↦ toLex ((z i).re, (z i).im)
  refine ⟨Tuple.sort k, (Tuple.monotone_sort k).strictMono_of_injective ?_⟩
  exact ((toLex.injective.comp Complex.equivRealProd.injective).comp hz).comp
    (Tuple.sort k).injective

/-- A tuple with strictly increasing real parts is an interior point of the lexicographic
chamber. -/
theorem mem_interior_lexChamber_of_strictMono_re {z : Fin n → ℂ}
    (hz : StrictMono fun i ↦ (z i).re) : z ∈ interior (lexChamber n) := by
  have h : {z : Fin n → ℂ | StrictMono fun i ↦ (z i).re} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {z | (z i).re < (z j).re} := by
    ext z
    simp [StrictMono]
  have hopen : IsOpen {z : Fin n → ℂ | StrictMono fun i ↦ (z i).re} := by
    rw [h]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)
  refine interior_maximal ?_ hopen hz
  exact fun w hw _ _ hij ↦ Prod.Lex.toLex_lt_toLex.2 (Or.inl (hw hij))

/-- The lexicographic chamber is measurable. -/
theorem measurableSet_lexChamber : MeasurableSet (lexChamber n) := by
  have h : lexChamber n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
      ({z | (z i).re < (z j).re} ∪ ({z | (z i).re = (z j).re} ∩ {z | (z i).im < (z j).im})) := by
    ext z
    simp only [mem_lexChamber_iff, StrictMono, Prod.Lex.toLex_lt_toLex, mem_iInter, mem_union,
      mem_inter_iff, mem_ofPred_eq]
  rw [h]
  refine .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ ?_
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).union
    ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))

/-- **Symmetrization over the lexicographic chamber.** The integral over `ℂ ^ n` of a measurable
function invariant under permutations of the coordinates is `n!` times its integral over the
lexicographic chamber. -/
theorem lintegral_eq_factorial_mul_setLIntegral_lexChamber {φ : (Fin n → ℂ) → ℝ≥0∞}
    (hφ : Measurable φ) (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), φ (z ∘ σ) = φ z) :
    ∫⁻ z, φ z = n.factorial * ∫⁻ z in lexChamber n, φ z := by
  let E (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) := (· ∘ σ) ⁻¹' lexChamber n
  have hperm (σ : Equiv.Perm (Fin n)) :
      MeasurePreserving (fun z : Fin n → ℂ ↦ z ∘ σ) volume volume := by
    simpa only [volume_pi] using MeasurableEquiv.coe_arrowCongr'_symm_refl (β := ℂ) σ ▸
      measurePreserving_arrowCongr' (fun _ ↦ (volume : Measure ℂ)) (fun _ ↦ volume) σ.symm
        (.refl ℂ) fun _ ↦ .id volume
  have hE (σ : Equiv.Perm (Fin n)) : MeasurableSet (E σ) :=
    measurableSet_lexChamber.preimage (hperm σ).measurable
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro σ τ hστ
    refine Set.disjoint_left.2 fun z hzσ hzτ ↦ hστ ?_
    have hzinj : Function.Injective z := by
      have := injective_of_mem_lexChamber hzσ
      exact fun a b h ↦ σ.symm.injective (this (by simpa using h))
    have heq : z ∘ σ = z ∘ τ := eq_of_mem_lexChamber_of_prod_eq hzσ hzτ
      ((Equiv.prod_comp σ fun i ↦ X - C (z i)).trans (Equiv.prod_comp τ fun i ↦ X - C (z i)).symm)
    exact Equiv.ext fun i ↦ hzinj (congrFun heq i)
  have hcover : ∀ᵐ z : Fin n → ℂ, z ∈ ⋃ σ, E σ := by
    filter_upwards [show ∀ᵐ z : Fin n → ℂ, Function.Injective z by
      simpa only [volume_pi] using Probability.ae_injective_pi fun _ : Fin n ↦ (volume : Measure ℂ)]
      with z hz
    exact mem_iUnion.2 (exists_comp_perm_mem_lexChamber hz)
  have hU : (⋃ σ, E σ) =ᵐ[volume] (univ : Set (Fin n → ℂ)) := ae_eq_univ.2 (mem_ae_iff.1 hcover)
  rw [← setLIntegral_univ, ← setLIntegral_congr hU, lintegral_iUnion hE hdisj, tsum_fintype]
  have hσ (σ : Equiv.Perm (Fin n)) : ∫⁻ z in E σ, φ z = ∫⁻ z in lexChamber n, φ z := by
    simpa only [hsymm] using (hperm σ).setLIntegral_comp_preimage measurableSet_lexChamber hφ
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

end TauCeti
