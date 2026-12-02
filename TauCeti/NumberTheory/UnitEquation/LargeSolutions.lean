/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Twisted.Determinant
public import TauCeti.NumberTheory.UnitEquation.CenteredWeights

import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.NumberTheory.NumberField.SUnits.Height

/-!
# Twisted heights of large unit-equation solutions

Start with the coordinate forms and the sum form. For a fixed local logarithmic pattern, omit one
of these forms at each place. The resulting system has determinant one. If a coordinate form is
omitted, the sum form takes its row. At finite places outside `S` the forms are the
coordinate forms and the weights are zero. A large perturbed unit-equation solution following the
pattern satisfies the twisted-height inequality for this system at the parameter
`Q = exp ((4n + 1) h_aff(x))`. The same lower bound on `h_aff(x)` ensures `Q > n ^ (2 / δ)`.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a
  multiplicative group*, Annals of Mathematics 155 (2002), §§9–10, Lemma 9.1 and the application
  of Proposition 10.1.
-/

public noncomputable section

open Finset Function IsDedekindDomain Matrix NumberField Real TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti

variable {n : ℕ}

/-- The `n` forms retained after omitting the form indexed by `j` from the sum form (index zero)
and the coordinate forms (successor indices). If a coordinate form is omitted, the sum form is
placed in its row. -/
def unitEquationForms (R : Type*) [Zero R] [One R] (j : Fin (n + 1)) : Matrix (Fin n) (Fin n) R :=
  Fin.cases 1 (fun k ↦ (1 : Matrix (Fin n) (Fin n) R).updateRow k 1) j

@[simp]
theorem unitEquationForms_zero (R : Type*) [Zero R] [One R] :
    unitEquationForms R (0 : Fin (n + 1)) = 1 := by
  simp [unitEquationForms]

@[simp]
theorem unitEquationForms_succ (R : Type*) [Zero R] [One R] (k : Fin n) :
    unitEquationForms R k.succ = (1 : Matrix (Fin n) (Fin n) R).updateRow k 1 := by
  simp [unitEquationForms]

/-- The retained forms have determinant one in the order given by `unitEquationForms`. -/
@[simp]
theorem det_unitEquationForms (R : Type*) [CommRing R] (j : Fin (n + 1)) :
    (unitEquationForms R j).det = 1 := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp
  · simp [det_updateRow_one]

/-- Every place contributes one to the determinant product of the retained forms. -/
@[simp]
theorem deltaL_unitEquationForms {K : Type*} [Field K] [NumberField K]
    (j : Place K → Fin (n + 1)) : deltaL (fun v ↦ unitEquationForms K (j v)) = 1 := by
  simp [deltaL_def]

-- The swap sends each successor index to a retained index, assigning the sum form to the
-- row of the omitted coordinate.
private def retainedFormIndex (j : Fin (n + 1)) : Fin n ≃ {i // i ≠ j} :=
  (finSuccAboveEquiv 0).trans <| (Equiv.swap 0 j).subtypeEquiv fun i ↦ by
    simp [Equiv.swap_apply_eq_iff]

private theorem retainedFormIndex_val (j : Fin (n + 1)) (i : Fin n) :
    (retainedFormIndex j i).val = Equiv.swap 0 j i.succ := by
  simp [retainedFormIndex, finSuccAboveEquiv_apply]

/-- The row indexed by `i` represents the form at the successor index `i.succ`, with indices
zero and `j` exchanged so that the row never represents the omitted form. -/
theorem unitEquationForms_apply (R : Type*) [Zero R] [One R] (j : Fin (n + 1)) (i : Fin n) :
    unitEquationForms R j i =
      Fin.cons (α := fun _ ↦ Fin n → R) 1 (fun k ↦ Pi.single k 1) (Equiv.swap 0 j i.succ) := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [unitEquationForms_zero, Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
    exact funext fun _ ↦ Matrix.one_eq_pi_single
  · rcases eq_or_ne i k with rfl | h
    · simp [updateRow_self]
    · rw [unitEquationForms_succ, updateRow_ne h,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) (fun e ↦ h (Fin.succ_inj.mp e)),
        Fin.cons_succ]
      exact funext fun _ ↦ Matrix.one_eq_pi_single

/-- All retained systems in dimension `n` draw their rows from one family of at most `n + 1`
forms. -/
theorem exists_finset_mem_unitEquationForms (R : Type*) [Zero R] [One R] :
    ∃ A : Finset (Fin n → R), A.card ≤ n + 1 ∧ ∀ j i, unitEquationForms R j i ∈ A := by
  classical
  let forms := Fin.cons (α := fun _ ↦ Fin n → R) 1 (fun k ↦ Pi.single k 1)
  refine ⟨univ.image forms, card_image_le.trans (by simp), fun j i ↦ ?_⟩
  rw [unitEquationForms_apply]
  exact mem_image_of_mem _ (mem_univ _)

/-- The retained forms evaluate to the entries of the tuple with the coordinate sum prepended,
in the order determined by the omitted form. -/
theorem unitEquationForms_dotProduct {R : Type*} [Semiring R]
    (j : Fin (n + 1)) (i : Fin n) (y : Fin n → R) :
    unitEquationForms R j i ⬝ᵥ y =
      Fin.cons (α := fun _ ↦ R) (∑ k, y k) y (Equiv.swap 0 j i.succ) := by
  rw [unitEquationForms_apply]
  generalize Equiv.swap 0 j i.succ = a
  exact Fin.cases (by simp [one_dotProduct]) (fun k ↦ by simp) a

namespace NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

-- Only the places in the finite pattern contribute to the global height.
private theorem twistedHeight_unitEquationForms_eq_prod
    (j : Place K → Fin (n + 1)) (c : Place K → Fin n → ℝ)
    (hout : ∀ v ∉ S, j (.inl v) = 0 ∧ c (.inl v) = 0)
    (y : Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K) {Q : ℝ}
    (hy : ∑ i, ((y i : Kˣ) : K) = 1) :
    twistedHeight (fun v i k ↦ unitEquationForms K (j v) i k) c Q (fun i ↦ ((y i : Kˣ) : K)) =
      ∏ v : S ⊕ InfinitePlace K,
        ⨆ i, normAbs (v.map Subtype.val id)
            (Fin.cons (α := fun _ ↦ K) 1 (fun k ↦ ((y k : Kˣ) : K))
              (retainedFormIndex (j (v.map Subtype.val id)) i).val) *
          Q ^ (-c (v.map Subtype.val id) i) := by
  have : Nonempty (Fin n) := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (hy.trans_ne one_ne_zero))
  have hy0 : (fun i ↦ ((y i : Kˣ) : K)) ≠ 0 := by
    intro h
    simp [h] at hy
  rw [twistedHeight_of_ne_zero hy0, finprod_eq_prod_sum_infinitePlace S]
  · apply Finset.prod_congr rfl
    intro v _
    simp only [twistedLocalHeight_def, unitEquationForms_dotProduct, hy, retainedFormIndex_val]
  · intro v hv
    obtain ⟨hj, hc⟩ := hout v hv
    have hone (i : Fin n) : normAbs (Sum.inl v) ((y i : Kˣ) : K) = 1 := by
      rw [normAbs_apply, normalizedAbsValue_inl_eq_one_of_notMem S (y i) hv, one_rpow]
    have hval (i : Fin n) : unitEquationForms K (j (.inl v)) i ⬝ᵥ
        (fun k ↦ ((y k : Kˣ) : K)) = ((y i : Kˣ) : K) := by
      simp only [unitEquationForms_dotProduct, hj, Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
    simp only [twistedLocalHeight_def, hval, hone, hc, Pi.zero_apply, neg_zero, rpow_zero,
      mul_one, ciSup_const]

-- The threshold in the parametric cover uses δ = 1 / (2n(4n+1)).
private theorem rpow_lt_exp_of_large_height (hn : 0 < n) {h : ℝ}
    (hh : 4 * n * log n < h) :
    (n : ℝ) ^ ((2 : ℝ) / (1 / (2 * n * (4 * n + 1)))) < exp ((4 * n + 1) * h) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rpow_def_of_pos hn', exp_lt_exp]
  have hp : 0 < (4 * n + 1 : ℝ) := by positivity
  have hexp : (2 : ℝ) / (1 / (2 * n * (4 * n + 1))) = (4 * n + 1) * (4 * n) := by
    rw [one_div, div_inv_eq_mul]
    ring
  rw [hexp]
  nlinarith only [mul_lt_mul_of_pos_left hh hp]

/-- For a balanced logarithmic pattern of total absolute sum at most `2n`, there is a single
choice of retained forms and centered weights that works for every large perturbed solution
following the pattern. The weights vanish outside `S` and the infinite places and have total
sum zero and total absolute sum at most one. If `y = x z` has sum one, the logarithms of `x`
follow the pattern within total error `h_aff(x)/(2n)`, and the perturbation is within the
stated height budget, then `H_{L,c,Q}(y) ≤ Q ^ (-δ)` with `Q > n ^ (2/δ)`. Here
`δ = 1 / (2n(4n + 1))` and `Q = exp ((4n + 1) h_aff(x))`. -/
theorem exists_twistedHeight_le_of_log_pattern (hn : 2 ≤ n)
    (m : Fin n → (S ⊕ InfinitePlace K) → ℝ) (hm : ∑ i, ∑ v, m i v = 0)
    (hmabs : (∑ i, ∑ v, |m i v|) ≤ 2 * n) :
    ∃ (j : Place K → Fin (n + 1)) (c : Place K → Fin n → ℝ),
      (∀ v ∉ S, j (.inl v) = 0 ∧ c (.inl v) = 0) ∧
      (∑ᶠ v, ∑ i, c v i) = 0 ∧ (∑ᶠ v, ∑ i, |c v i|) ≤ 1 ∧
      ∀ (x z : Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K),
        let h := absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K))
        let Q := exp ((4 * n + 1) * h)
        let δ := (1 / (2 * n * (4 * n + 1)) : ℝ)
        let y : Fin n → K := fun i ↦ ((x i : Kˣ) : K) * (z i : Kˣ)
        4 * n * log n < h →
        absoluteLogHeightAff (fun i ↦ ((z i : Kˣ) : K)) ≤
          (n : ℝ)⁻¹ * exp (-((5 * n : ℝ) ^ (3 * n))) * (1 + h) →
        (∑ i, ∑ v, |log (normAbs (v.map Subtype.val id) ((x i : Kˣ) : K)) - h * m i v|) ≤
          h / (2 * n) →
        (∑ i, y i) = 1 →
        (n : ℝ) ^ (2 / δ) < Q ∧
          twistedHeight (fun v i k ↦ unitEquationForms K (j v) i k) c Q y ≤ Q ^ (-δ) := by
  classical
  obtain ⟨j, c, -, hc, hcabs, hbound⟩ := exists_local_weights_prod_iSup_le S hn m hm hmabs
  let f : S ⊕ InfinitePlace K → Place K := fun v ↦ v.map Subtype.val id
  have hf : Injective f := Sum.map_injective.mpr ⟨Subtype.val_injective, injective_id⟩
  let d (v : S ⊕ InfinitePlace K) (i : Fin n) := c v (retainedFormIndex (j v) i)
  let J := Function.extend f j 0
  let C := Function.extend f d 0
  have hJ (v) : J (f v) = j v := hf.extend_apply _ _ _
  have hC (v) : C (f v) = d v := hf.extend_apply _ _ _
  have hout (v : Place K) (hv : v ∉ Set.range f) : J v = 0 ∧ C v = 0 :=
    ⟨extend_apply' _ _ _ hv, extend_apply' _ _ _ hv⟩
  have hout' (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      J (.inl v) = 0 ∧ C (.inl v) = 0 := by
    apply hout
    rintro ⟨w | w, he⟩
    · exact hv ((Sum.inl.inj he) ▸ w.property)
    · cases he
  -- Both the sum and the sum of absolute values are unchanged by reindexing.
  have hsum (g : ℝ → ℝ) (hg : g 0 = 0) :
      (∑ᶠ v, ∑ i, g (C v i)) = ∑ v, ∑ i, g (c v i) := by
    rw [← finsum_comp_eq_of_injective hf (fun v ↦ ∑ i, g (C v i))
      (fun v hv ↦ by simp [(hout v hv).2, hg]), finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simpa only [hC, d] using (Equiv.sum_comp (retainedFormIndex (j v)) fun i ↦ g (c v i))
  refine ⟨J, C, hout', (hsum id rfl).trans hc,
    (hsum (fun a ↦ |a|) abs_zero).le.trans hcabs, ?_⟩
  intro x z h Q δ y hh hz herr hy
  refine ⟨rpow_lt_exp_of_large_height (by omega) hh, ?_⟩
  have hmul (i : Fin n) : (((x * z) i : Kˣ) : K) = y i := by
    simp [y]
  have hprod : ∑ i, (((x * z) i : Kˣ) : K) = 1 := by
    simpa only [hmul] using hy
  have hheight := twistedHeight_unitEquationForms_eq_prod S J C hout' (x * z)
    (Q := Q) hprod
  simp only [hmul] at hheight
  rw [hheight]
  refine le_trans ?_ (hbound x z hh hz herr)
  apply le_of_eq
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hf_apply : f v = v.map Subtype.val id := rfl
  simp only [← hf_apply, hC, d, retainedFormIndex_val, hJ]
  simpa only [retainedFormIndex_val] using (retainedFormIndex (j v)).iSup_comp
    (g := fun i ↦ normAbs (f v) (Fin.cons (α := fun _ ↦ K) 1 y i.val) * Q ^ (-c v i))

end NumberField.SUnit

end TauCeti
