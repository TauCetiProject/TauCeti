/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Block spins

Replace every site `x` of a finite set `V` by a block `{x} × ι` of spins, coupled inside the block
by `K` and between the blocks at `x ≠ y` by `J_{xy} q_n q_m`. If the spins have single-site measure
`ν`, the block spins `φ_x = ∑_n q_n σ_{(x,n)}` have the Gibbs law on `V` with coupling `J`, whose
single-site measure is the law of `∑_n q_n σ_n` under the Gibbs measure of one block. So a lattice
field whose single-site measure is the law of such a weighted sum is an image of a system of the
spins themselves, on more sites.

## Main declarations

* `blockCoupling J K q`: the coupling on `V × ι` with value `K_{nm}` inside a block and
  `J_{xy} q_n q_m` between different blocks. It is ferromagnetic when `J`, `K` and `q` are
  nonnegative (`blockCoupling_nonneg`).
* `hamiltonian_blockCoupling`: its Hamiltonian is the sum of the Hamiltonians of the blocks and of
  the Hamiltonian of the block spins.
* `gibbsMeasure_map_gibbsMeasure`: the block-spin representation, for an arbitrary σ-finite spin
  law `ν` for which one block is stable.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (2.3)–(2.4), Figure 1 and Section 7.1, for Ising spins.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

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
  calc gibbsMeasure J ((gibbsMeasure K ν).map fun σ ↦ ∑ n, q n * σ n)
    -- The product of the laws of the block sums is an image of the product of the block measures.
    _ = ((Measure.pi fun _ : V ↦ gibbsMeasure K ν).tilted
          ((fun φ ↦ -hamiltonian J φ) ∘ fun (τ : V → ι → ℝ) x ↦ ∑ n, q n * τ x n)).map
            (fun (τ : V → ι → ℝ) x ↦ ∑ n, q n * τ x n) := by
      rw [gibbsMeasure_def J, ← Measure.pi_map_pi fun _ ↦ hsum.aemeasurable,
        ← Measure.map_tilted _ (by fun_prop) (by fun_prop)]
    -- That product is a tilt, and the two tilts merge.
    _ = ((Measure.pi fun _ : V ↦ Measure.pi fun _ : ι ↦ ν).tilted
          ((fun τ : V → ι → ℝ ↦ ∑ x, -hamiltonian K (τ x)) +
            (fun φ ↦ -hamiltonian J φ) ∘ fun (τ : V → ι → ℝ) x ↦ ∑ n, q n * τ x n)).map
              (fun (τ : V → ι → ℝ) x ↦ ∑ n, q n * τ x n) := by
      rw [gibbsMeasure_def K, Measure.pi_tilted _ fun _ ↦ by fun_prop, tilted_tilted hint]
    -- The merged tilt is the block Gibbs measure on `V × ι`, read in curried form.
    _ = ((gibbsMeasure (blockCoupling J K q) ν).map (MeasurableEquiv.curry V ι ℝ)).map
          (fun (τ : V → ι → ℝ) x ↦ ∑ n, q n * τ x n) := by
      rw [gibbsMeasure_def, hH, Measure.map_tilted _ (by fun_prop) (by fun_prop), hcurry.map_eq]
    _ = _ := by rw [Measure.map_map (by fun_prop) (by fun_prop), hT]

end TauCeti.LatticeFieldTheory
