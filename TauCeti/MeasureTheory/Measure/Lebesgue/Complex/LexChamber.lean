/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.LexChamber
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Independence.InfinitePi

/-!
# Integration over the lexicographic chamber of complex tuples

The lexicographic chamber `TauCeti.lexChamber n` is measurable
(`TauCeti.measurableSet_lexChamber`). It is a fundamental domain for the permutation action on
tuples with distinct entries, and almost every tuple has distinct entries, so the integral over
`ℂ ^ n` of a symmetric function is `n!` times its integral over the chamber
(`TauCeti.lintegral_eq_factorial_mul_setLIntegral_lexChamber`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {n : ℕ}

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

/-- **Symmetrization over the lexicographic chamber.** The integral over `ℂ ^ n` of a function
invariant under permutations of the coordinates is `n!` times its integral over the lexicographic
chamber. -/
theorem lintegral_eq_factorial_mul_setLIntegral_lexChamber {φ : (Fin n → ℂ) → ℝ≥0∞}
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), φ (z ∘ σ) = φ z) :
    ∫⁻ z, φ z = n.factorial * ∫⁻ z in lexChamber n, φ z := by
  let E (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) := (· ∘ σ) ⁻¹' lexChamber n
  have hperm (σ : Equiv.Perm (Fin n)) :
      MeasurePreserving (fun z : Fin n → ℂ ↦ z ∘ σ) volume volume := by
    simpa only [volume_pi] using MeasurableEquiv.coe_arrowCongr'_symm_refl (β := ℂ) σ ▸
      measurePreserving_arrowCongr' (fun _ ↦ (volume : Measure ℂ)) (fun _ ↦ volume) σ.symm
        (.refl ℂ) fun _ ↦ .id volume
  have hemb (σ : Equiv.Perm (Fin n)) : MeasurableEmbedding fun z : Fin n → ℂ ↦ z ∘ σ := by
    simpa only [MeasurableEquiv.coe_arrowCongr'_symm_refl] using
      (MeasurableEquiv.arrowCongr' σ.symm (.refl ℂ)).measurableEmbedding
  have hE (σ : Equiv.Perm (Fin n)) : MeasurableSet (E σ) :=
    measurableSet_lexChamber.preimage (hperm σ).measurable
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro σ τ hστ
    refine Set.disjoint_left.2 fun z hzσ hzτ ↦ hστ ?_
    -- Both `σ` and `τ` are the sorting permutation of the lexicographic keys of `z`.
    let k (i : Fin n) : ℝ ×ₗ ℝ := toLex ((z i).re, (z i).im)
    have hσ : StrictMono (k ∘ σ) := mem_lexChamber_iff.1 hzσ
    have hk : Function.Injective k := hσ.injective.of_comp_right σ.surjective
    exact ((Tuple.strictMono_comp_perm_iff_sort_eq hk σ).1 hσ).symm.trans
      ((Tuple.strictMono_comp_perm_iff_sort_eq hk τ).1 (mem_lexChamber_iff.1 hzτ))
  have hcover : ∀ᵐ z : Fin n → ℂ, z ∈ ⋃ σ, E σ := by
    filter_upwards [show ∀ᵐ z : Fin n → ℂ, Function.Injective z by
      simpa only [volume_pi] using Probability.ae_injective_pi fun _ : Fin n ↦ (volume : Measure ℂ)]
      with z hz
    exact mem_iUnion.2 (exists_comp_perm_mem_lexChamber hz)
  have hU : (⋃ σ, E σ) =ᵐ[volume] (univ : Set (Fin n → ℂ)) := ae_eq_univ.2 (mem_ae_iff.1 hcover)
  rw [← setLIntegral_univ, ← setLIntegral_congr hU, lintegral_iUnion hE hdisj, tsum_fintype]
  have hσ (σ : Equiv.Perm (Fin n)) : ∫⁻ z in E σ, φ z = ∫⁻ z in lexChamber n, φ z := by
    simpa only [hsymm] using (hperm σ).setLIntegral_comp_preimage_emb (hemb σ) φ (lexChamber n)
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

end TauCeti
