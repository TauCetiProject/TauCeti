/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Ising.Basic
public import Mathlib.MeasureTheory.Group.Convolution

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Ising-block measures and block spins

An *Ising-block measure* `ρ_{ι,K,q}` is the law of a weighted sum `∑_n q_n σ_n` of finitely many
Ising spins `σ : ι → ℝ` distributed by the Gibbs measure of a coupling `K` on `ι`. With a
ferromagnetic coupling `K ≥ 0` and weights `q ≥ 0` these are the single-site measures whose lattice
fields are images of Ising systems: replacing every site `x` of `V` by a block `{x} × ι` of Ising
spins, coupled inside the block by `K` and between the blocks at `x ≠ y` by `J_{xy} q_n q_m`, the
block spins `φ_x = ∑_n q_n σ_{(x,n)}` have the Gibbs law with coupling `J` and single-site measure
`ρ_{ι,K,q}`. Correlation inequalities for ferromagnetic Ising systems pass through this
representation to Ising-block fields, and from them to weak limits such as the φ⁴ fields.

## Main declarations

* `isingBlockMeasure K q`: the law of `∑_n q_n σ_n` under the Ising Gibbs measure with coupling `K`,
  for a coupling and weights on any finite type. It is an even admissible probability measure,
  carried by the finite set of the values `∑_n q_n s_n`, `s_n = ±1`, inside
  `[-∑_n |q_n|, ∑_n |q_n|]`; `isingBlockMeasure_eq_sum` lists its atoms.
* `IsIsingBlock η`: `η` is `isingBlockMeasure K q` for a ferromagnetic `K` and nonnegative weights
  `q` on some `Fin N`; equivalently on any finite type (`isIsingBlock_isingBlockMeasure`). The class
  contains `δ₀` and the Ising measure, and is closed under convolution (`IsIsingBlock.conv`) and
  scaling (`IsIsingBlock.map_const_mul`).
* `blockCoupling J K q`: the coupling on `V × ι` with value `K_{nm}` inside a block and
  `J_{xy} q_n q_m` between different blocks. It is ferromagnetic when `J`, `K` and `q` are
  nonnegative (`blockCoupling_nonneg`).
* `gibbsMeasure_isingBlockMeasure`: the **block-spin representation**, the Gibbs measure with an
  Ising-block single-site measure is the image of the Ising Gibbs measure on `V × ι`. It is the
  Ising case of `gibbsMeasure_map_gibbsMeasure`, for an arbitrary spin law in the blocks.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Definition 2.1(1), (2.1), (2.3)–(2.4), Figure 1 and
  Section 7.1. The weights there may have any sign; here `IsIsingBlock` asks for `q ≥ 0`.
-/

public section

noncomputable section

open MeasureTheory Finset TauCeti.Probability
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-! ### Ising-block measures -/

/-- The Ising-block measure `ρ_{ι,K,q}`: the law of `∑_n q_n σ_n` under the Ising Gibbs measure on
`ι` with coupling `K`. -/
def isingBlockMeasure (K : Sym2 ι → ℝ) (q : ι → ℝ) : Measure ℝ :=
  (gibbsMeasure K rademacherMeasure).map fun σ ↦ ∑ n, q n * σ n

/-- The Ising-block measure as the law of the weighted sum of the spins. -/
theorem isingBlockMeasure_def (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    isingBlockMeasure K q = (gibbsMeasure K rademacherMeasure).map fun σ ↦ ∑ n, q n * σ n := by
  rw [isingBlockMeasure]

/-- An Ising-block measure is a probability measure. -/
instance isProbabilityMeasure_isingBlockMeasure (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    IsProbabilityMeasure (isingBlockMeasure K q) := by
  have := isAdmissible_rademacherMeasure.isProbabilityMeasure_gibbsMeasure K
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).mpr this

/-- An Ising-block measure is even. -/
instance isNegInvariant_isingBlockMeasure (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    (isingBlockMeasure K q).IsNegInvariant := by
  have hf : (fun σ : ι → ℝ ↦ ∑ n, q n * σ n) = ⇑(Fintype.linearCombination ℝ q) := by
    ext σ
    simp [Fintype.linearCombination_apply, mul_comm]
  rw [isingBlockMeasure, hf]
  exact Measure.isNegInvariant_map _ (hf ▸ Measurable.aemeasurable (by fun_prop))

/-- **The atoms of an Ising-block measure.** It is the combination of the point masses at the values
`∑_n q_n s_n`, `s : ι → ℤˣ`, with the weights `exp (-H_K(s)) / ∑_t exp (-H_K(t))`. -/
theorem isingBlockMeasure_eq_sum (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    isingBlockMeasure K q =
      ∑ s : ι → ℤˣ, ENNReal.ofReal (Real.exp (-hamiltonian K fun n ↦ ((s n : ℤ) : ℝ)) /
        ∑ t : ι → ℤˣ, Real.exp (-hamiltonian K fun n ↦ ((t n : ℤ) : ℝ))) •
          Measure.dirac (∑ n, q n * ((s n : ℤ) : ℝ)) := by
  have hf : Measurable fun σ : ι → ℝ ↦ ∑ n, q n * σ n := by fun_prop
  rw [isingBlockMeasure, gibbsMeasure_rademacherMeasure, Measure.map_finset_sum hf.aemeasurable]
  simp_rw [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]

/-- An Ising-block measure is carried by the finite set of the values `∑_n q_n s_n`,
`s : ι → ℤˣ`. -/
theorem ae_isingBlockMeasure_mem_range (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    ∀ᵐ φ ∂isingBlockMeasure K q,
      φ ∈ Set.range fun s : ι → ℤˣ ↦ ∑ n, q n * ((s n : ℤ) : ℝ) := by
  rw [isingBlockMeasure]
  refine (ae_map_iff (Measurable.aemeasurable (by fun_prop))
    (Set.finite_range _).measurableSet).mpr ?_
  filter_upwards [ae_gibbsMeasure_rademacherMeasure K] with σ ⟨s, hs⟩
  exact ⟨s, by rw [hs]⟩

/-- An Ising-block measure is carried by the interval `[-∑_n |q_n|, ∑_n |q_n|]`. -/
theorem ae_isingBlockMeasure_abs_le (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    ∀ᵐ φ ∂isingBlockMeasure K q, |φ| ≤ ∑ n, |q n| := by
  filter_upwards [ae_isingBlockMeasure_mem_range K q] with φ ⟨s, hs⟩
  rw [← hs]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun n _ ↦ ?_)
  rcases Int.units_eq_one_or (s n) with h | h <;> simp [h]

/-- An Ising-block measure is admissible: it has bounded support. -/
theorem isAdmissible_isingBlockMeasure (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    IsAdmissible (isingBlockMeasure K q) :=
  isAdmissible_of_ae_abs_le (ae_isingBlockMeasure_abs_le K q)

/-- Relabelling the spins of a block does not change its measure. -/
theorem isingBlockMeasure_comp_equiv (e : κ ≃ ι) (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    isingBlockMeasure (K ∘ Sym2.map e) (q ∘ e) = isingBlockMeasure K q := by
  rw [isingBlockMeasure, ← gibbsMeasure_map_comp_equiv, Measure.map_map (by fun_prop)
    (by fun_prop), isingBlockMeasure]
  congr with σ
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Scaling an Ising-block measure scales the weights. -/
theorem isingBlockMeasure_map_const_mul (K : Sym2 ι → ℝ) (q : ι → ℝ) (c : ℝ) :
    (isingBlockMeasure K q).map (c * ·) = isingBlockMeasure K (c • q) := by
  rw [isingBlockMeasure, Measure.map_map (by fun_prop) (by fun_prop), isingBlockMeasure]
  congr 1 with σ
  simp [mul_sum, mul_assoc]

/-- With zero weights, the Ising-block measure is `δ₀`. -/
@[simp]
theorem isingBlockMeasure_zero_right (K : Sym2 ι → ℝ) :
    isingBlockMeasure K 0 = Measure.dirac 0 := by
  have := isAdmissible_rademacherMeasure.isProbabilityMeasure_gibbsMeasure K
  simp [isingBlockMeasure]

/-- The Ising-block measure of an empty block is `δ₀`. -/
@[simp]
theorem isingBlockMeasure_of_isEmpty [IsEmpty ι] (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    isingBlockMeasure K q = Measure.dirac 0 := by
  rw [Subsingleton.elim q 0, isingBlockMeasure_zero_right]

/-- The Ising-block measure of one spin with weight `s` is the Ising measure scaled by `s`, that is
`½ (δ_{-s} + δ_s)`. -/
theorem isingBlockMeasure_of_unique [Unique ι] (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    isingBlockMeasure K q = rademacherMeasure.map (q default * ·) := by
  conv_rhs => rw [← gibbsMeasure_map_eval_of_unique (ρ := rademacherMeasure) K]
  rw [Measure.map_map (by fun_prop) (by fun_prop), isingBlockMeasure]
  congr with σ
  simp

/-- **Independent blocks.** If the coupling vanishes between two parts `ι` and `κ` of a block, the
Ising-block measure is the convolution of the Ising-block measures of the two parts. -/
theorem isingBlockMeasure_eq_conv {K : Sym2 (ι ⊕ κ) → ℝ} (hK : ∀ n m, K s(.inl n, .inr m) = 0)
    (q : ι ⊕ κ → ℝ) :
    isingBlockMeasure K q = isingBlockMeasure (K ∘ Sym2.map .inl) (q ∘ .inl) ∗
      isingBlockMeasure (K ∘ Sym2.map .inr) (q ∘ .inr) := by
  have := isAdmissible_rademacherMeasure.isProbabilityMeasure_gibbsMeasure (K ∘ Sym2.map .inl)
  have := isAdmissible_rademacherMeasure.isProbabilityMeasure_gibbsMeasure (K ∘ Sym2.map .inr)
  simp_rw [isingBlockMeasure]
  rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← gibbsMeasure_map_sumPiEquivProdPi hK, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr with σ
  simp [Fintype.sum_sum_type, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

/-! ### The class of Ising-block measures -/

/-- `η` is an *Ising-block measure with ferromagnetic coupling and nonnegative weights*: the law of
`∑_n q_n σ_n` for Ising spins `σ` on some `Fin N` with a coupling `K ≥ 0` and weights `q ≥ 0`. -/
def IsIsingBlock (η : Measure ℝ) : Prop :=
  ∃ (N : ℕ) (K : Sym2 (Fin N) → ℝ) (q : Fin N → ℝ), 0 ≤ K ∧ 0 ≤ q ∧ η = isingBlockMeasure K q

/-- The definition of the class of Ising-block measures. -/
theorem isIsingBlock_iff {η : Measure ℝ} : IsIsingBlock η ↔
    ∃ (N : ℕ) (K : Sym2 (Fin N) → ℝ) (q : Fin N → ℝ),
      0 ≤ K ∧ 0 ≤ q ∧ η = isingBlockMeasure K q :=
  Iff.rfl

/-- The block may be indexed by any finite type. -/
theorem isIsingBlock_isingBlockMeasure {K : Sym2 ι → ℝ} {q : ι → ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) :
    IsIsingBlock (isingBlockMeasure K q) :=
  ⟨Fintype.card ι, K ∘ Sym2.map (Fintype.equivFin ι).symm, q ∘ (Fintype.equivFin ι).symm,
    fun _ ↦ hK _, fun _ ↦ hq _, (isingBlockMeasure_comp_equiv _ K q).symm⟩

/-- `δ₀` is an Ising-block measure. -/
theorem isIsingBlock_dirac_zero : IsIsingBlock (Measure.dirac 0) :=
  isingBlockMeasure_zero_right (0 : Sym2 (Fin 0) → ℝ) ▸
    isIsingBlock_isingBlockMeasure le_rfl le_rfl

/-- The Ising single-site measure is an Ising-block measure. -/
theorem isIsingBlock_rademacherMeasure : IsIsingBlock rademacherMeasure := by
  have h := isIsingBlock_isingBlockMeasure (le_refl (0 : Sym2 Unit → ℝ)) (zero_le_one' (Unit → ℝ))
  simpa [isingBlockMeasure_of_unique] using h

namespace IsIsingBlock

variable {η η' : Measure ℝ}

/-- An Ising-block measure is a probability measure. -/
theorem isProbabilityMeasure (h : IsIsingBlock η) : IsProbabilityMeasure η := by
  obtain ⟨N, K, q, -, -, rfl⟩ := h
  infer_instance

/-- An Ising-block measure is even. -/
theorem isNegInvariant (h : IsIsingBlock η) : η.IsNegInvariant := by
  obtain ⟨N, K, q, -, -, rfl⟩ := h
  infer_instance

/-- An Ising-block measure is admissible. -/
theorem isAdmissible (h : IsIsingBlock η) : IsAdmissible η := by
  obtain ⟨N, K, q, -, -, rfl⟩ := h
  exact isAdmissible_isingBlockMeasure K q

/-- The law of the sum of two independent Ising-block variables is an Ising-block measure:
concatenate the blocks, with no coupling between them. -/
theorem conv (h : IsIsingBlock η) (h' : IsIsingBlock η') : IsIsingBlock (η ∗ η') := by
  obtain ⟨N, K, q, hK, hq, rfl⟩ := h
  obtain ⟨N', K', q', hK', hq', rfl⟩ := h'
  let L : Sym2 (Fin N ⊕ Fin N') → ℝ := Sym2.lift
    ⟨fun
      | .inl n, .inl m => K s(n, m)
      | .inr n, .inr m => K' s(n, m)
      | _, _ => 0, by rintro (n | n) (m | m) <;> simp [Sym2.eq_swap]⟩
  have hL : 0 ≤ L := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with n | n <;> rcases y with m | m
      exacts [hK s(n, m), le_rfl, le_rfl, hK' s(n, m)]
  have hl : L ∘ Sym2.map .inl = K := by
    ext e
    induction e using Sym2.ind with
    | _ _ _ => simp [L]
  have hr : L ∘ Sym2.map .inr = K' := by
    ext e
    induction e using Sym2.ind with
    | _ _ _ => simp [L]
  have hconv := isingBlockMeasure_eq_conv (K := L) (fun _ _ ↦ by simp [L]) (Sum.elim q q')
  rw [hl, hr, Sum.elim_comp_inl, Sum.elim_comp_inr] at hconv
  rw [← hconv]
  exact isIsingBlock_isingBlockMeasure hL (Sum.rec hq hq')

/-- The class of Ising-block measures is closed under scaling. For negative factors this uses that
its members are even. -/
theorem map_const_mul (h : IsIsingBlock η) (c : ℝ) : IsIsingBlock (η.map (c * ·)) := by
  wlog hc : 0 ≤ c generalizing c
  · have hinv := h.isNegInvariant
    have hneg : η.map (c * ·) = η.map (-c * ·) := by
      conv_lhs => rw [← η.map_neg_eq_self, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1 with φ
      simp
    exact hneg ▸ this (-c) (by linarith)
  obtain ⟨N, K, q, hK, hq, rfl⟩ := h
  rw [isingBlockMeasure_map_const_mul]
  exact isIsingBlock_isingBlockMeasure hK (smul_nonneg hc hq)

end IsIsingBlock

/-! ### The block-spin representation -/

/-- The coupling on `V × ι` that replaces every site `x` of `V` by a block of spins `(x, n)`:
inside a block it is `K_{nm}`, and between the blocks at `x ≠ y` it is `J_{xy} q_n q_m`. -/
def blockCoupling (J : Sym2 V → ℝ) (K : Sym2 ι → ℝ) (q : ι → ℝ) (e : Sym2 (V × ι)) : ℝ :=
  if (e.map Prod.fst).IsDiag then K (e.map Prod.snd)
  else J (e.map Prod.fst) * ((e.map Prod.snd).map q).mul

omit [Fintype V] [Fintype ι] [DecidableEq ι] in
/-- The block coupling between the spins `(x, n)` and `(y, m)`. -/
@[simp]
theorem blockCoupling_mk (J : Sym2 V → ℝ) (K : Sym2 ι → ℝ) (q : ι → ℝ) (p p' : V × ι) :
    blockCoupling J K q s(p, p') =
      if p.1 = p'.1 then K s(p.2, p'.2) else J s(p.1, p'.1) * (q p.2 * q p'.2) := by
  simp [blockCoupling]

omit [Fintype V] [Fintype ι] [DecidableEq ι] in
/-- The block coupling of ferromagnetic couplings with nonnegative weights is ferromagnetic. -/
theorem blockCoupling_nonneg {J : Sym2 V → ℝ} {K : Sym2 ι → ℝ} {q : ι → ℝ} (hJ : 0 ≤ J)
    (hK : 0 ≤ K) (hq : 0 ≤ q) : 0 ≤ blockCoupling J K q := by
  intro e
  induction e using Sym2.ind with
  | _ p p' =>
    rw [blockCoupling_mk, Pi.zero_apply]
    split_ifs
    · exact hK _
    · exact mul_nonneg (hJ _) (mul_nonneg (hq _) (hq _))

/-- The Hamiltonian of the block coupling is the sum of the Hamiltonians of the blocks and of the
Hamiltonian of the block spins `∑_n q_n σ_{(x,n)}`. -/
theorem hamiltonian_blockCoupling (J : Sym2 V → ℝ) (K : Sym2 ι → ℝ) (q : ι → ℝ)
    (σ : V × ι → ℝ) :
    hamiltonian (blockCoupling J K q) σ =
      ∑ x, hamiltonian K (fun n ↦ σ (x, n)) +
        hamiltonian J fun x ↦ ∑ n, q n * σ (x, n) := by
  -- Split each ordered pair of spins according to whether both lie in the same block.
  have hsplit (x y : V) (n m : ι) :
      (if (x, n) = (y, m) then 0
        else blockCoupling J K q s((x, n), (y, m)) * (σ (x, n) * σ (y, m))) =
      (if x = y then (if n = m then 0 else K s(n, m) * (σ (x, n) * σ (x, m))) else 0) +
        if x = y then 0 else J s(x, y) * (q n * σ (x, n) * (q m * σ (y, m))) := by
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [Prod.mk.injEq, hxy, false_and, ↓reduceIte, blockCoupling_mk, zero_add]
      ring
  have hcross (x y : V) :
      (∑ n, ∑ m, if x = y then 0 else J s(x, y) * (q n * σ (x, n) * (q m * σ (y, m)))) =
        if x = y then 0 else J s(x, y) * ((∑ n, q n * σ (x, n)) * ∑ m, q m * σ (y, m)) := by
    split_ifs
    · simp
    · simp_rw [sum_mul_sum, mul_sum]
  simp only [hamiltonian_eq_sum_sum, Fintype.sum_prod_type, hsplit, sum_add_distrib]
  simp_rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset V)), hcross]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte, ← sum_div,
    sum_neg_distrib]
  ring

/-- **Block spins with an arbitrary spin law.** Let the single-site measure be the law of
`∑_n q_n σ_n` under a stable Gibbs measure `μ_{ι,K,ν}`. Then the Gibbs measure on `V` with coupling
`J` is the image, under `σ ↦ (∑_n q_n σ_{(x,n)})_x`, of the Gibbs measure on `V × ι` with
single-site measure `ν` and coupling `blockCoupling J K q`. -/
theorem gibbsMeasure_map_gibbsMeasure {ν : Measure ℝ} [SigmaFinite ν] (J : Sym2 V → ℝ)
    {K : Sym2 ι → ℝ} (hK : partitionFunction K ν ≠ ∞) (q : ι → ℝ) :
    gibbsMeasure J ((gibbsMeasure K ν).map fun σ ↦ ∑ n, q n * σ n) =
      (gibbsMeasure (blockCoupling J K q) ν).map fun σ x ↦ ∑ n, q n * σ (x, n) := by
  have hfin : IsFiniteMeasure (gibbsMeasure K ν) := by
    rw [gibbsMeasure_def]
    infer_instance
  have hsum : Measurable fun σ : ι → ℝ ↦ ∑ n, q n * σ n := by fun_prop
  -- The weights of the blocks are integrable for the product over the blocks.
  have hint : Integrable (fun τ : V → ι → ℝ ↦ Real.exp (∑ x, -hamiltonian K (τ x)))
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ ν) := by
    simp_rw [Real.exp_sum]
    exact Integrable.fintype_prod fun _ ↦ partitionFunction_ne_top_iff.mp hK
  have hcurry := measurePreserving_curry (fun (_ : V) (_ : ι) ↦ ν)
  have happly (σ : V × ι → ℝ) (x : V) :
      MeasurableEquiv.curry V ι ℝ σ x = fun n ↦ σ (x, n) := by
    ext n
    simp
  have hH : (fun σ ↦ -hamiltonian (blockCoupling J K q) σ) =
      ((fun τ : V → ι → ℝ ↦ ∑ x, -hamiltonian K (τ x)) +
        (fun φ ↦ -hamiltonian J φ) ∘ fun τ x ↦ ∑ n, q n * τ x n) ∘
          MeasurableEquiv.curry V ι ℝ := by
    ext σ
    simp [hamiltonian_blockCoupling, happly, add_comm]
  have hT : (fun (σ : V × ι → ℝ) x ↦ ∑ n, q n * σ (x, n)) =
      (fun (τ : V → ι → ℝ) x ↦ ∑ n, q n * τ x n) ∘ MeasurableEquiv.curry V ι ℝ := by
    ext σ x
    simp
  rw [gibbsMeasure_def J, ← Measure.pi_map_pi fun _ ↦ hsum.aemeasurable,
    ← Measure.map_tilted _ (by fun_prop) (by fun_prop), gibbsMeasure_def K,
    Measure.pi_tilted _ fun _ ↦ by fun_prop, tilted_tilted hint, gibbsMeasure_def, hH, hT,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_tilted _ (by fun_prop) (by fun_prop), hcurry.map_eq]

/-- **The block-spin representation.** The Gibbs measure on `V` with coupling `J` and an Ising-block
single-site measure `ρ_{ι,K,q}` is the image, under `σ ↦ (∑_n q_n σ_{(x,n)})_x`, of the Ising Gibbs
measure on `V × ι` with coupling `blockCoupling J K q`. -/
theorem gibbsMeasure_isingBlockMeasure (J : Sym2 V → ℝ) (K : Sym2 ι → ℝ) (q : ι → ℝ) :
    gibbsMeasure J (isingBlockMeasure K q) =
      (gibbsMeasure (blockCoupling J K q) rademacherMeasure).map
        fun σ x ↦ ∑ n, q n * σ (x, n) :=
  gibbsMeasure_map_gibbsMeasure J (isAdmissible_rademacherMeasure.partitionFunction_ne_top K) q

end TauCeti.LatticeFieldTheory
