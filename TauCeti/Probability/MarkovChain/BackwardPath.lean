/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.ChainPath
public import Mathlib.Probability.Kernel.Posterior
import TauCeti.Probability.Kernel.Composition.Swap

/-!
# Time reversal of finite Markov paths

A family of reverse transitions determines the reversed finite path law if its consecutive-state
laws are the swaps of the corresponding forward laws. The proof tests the path measures against
products of coordinate functions and transfers one transition at a time using the two-coordinate
identity. On a nonempty standard Borel space, Mathlib's
`ProbabilityTheory.compProd_posterior_eq_map_swap` supplies these identities for the posterior
of each forward transition under its input marginal.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti.Probability

variable {E : Type*}

/-- Reverse the order of the coordinates of a path through time `T`. -/
def reverseIndex (T : ℕ) (x : Iic T → E) (i : Iic T) : E :=
  x ⟨T - i, mem_Iic.mpr (Nat.sub_le ..)⟩

/-- Coordinate evaluation after reversing time. -/
@[simp]
theorem reverseIndex_apply (T : ℕ) (x : Iic T → E) (i : Iic T) :
    reverseIndex T x i = x ⟨T - i, mem_Iic.mpr (Nat.sub_le ..)⟩ := (rfl)

/-- Reversing a finite path twice returns the original path. -/
@[simp]
theorem reverseIndex_reverseIndex (T : ℕ) (x : Iic T → E) :
    reverseIndex T (reverseIndex T x) = x := by
  funext i
  simp only [reverseIndex_apply]
  congr 1
  exact Subtype.ext (Nat.sub_sub_self (mem_Iic.mp i.property))

variable [MeasurableSpace E]

/-- Reversing the coordinate order is measurable. -/
@[fun_prop]
theorem measurable_reverseIndex (T : ℕ) : Measurable (reverseIndex (E := E) T) := by
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _

-- The product of the past coordinate weights, integrated using the backward kernels.
-- The weight at the current time is kept out of this recursion.
private noncomputable def pastWeight (B : ℕ → Kernel E E) (f : ℕ → E → ℝ≥0∞) :
    ℕ → E → ℝ≥0∞
  | 0 => fun _ ↦ 1
  | n + 1 => fun x ↦ ∫⁻ y, f n y * pastWeight B f n y ∂B n x

private theorem measurable_pastWeight (B : ℕ → Kernel E E) {f : ℕ → E → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (n : ℕ) : Measurable (pastWeight B f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ((hf n).mul ih).lintegral_kernel

omit [MeasurableSpace E] in
private theorem prod_path_succ (f : ℕ → E → ℝ≥0∞) (n : ℕ) (x : Iic (n + 1) → E) :
    (∏ i : Iic (n + 1), f i (x i)) =
      (∏ i : Iic n, f i (Preorder.frestrictLe₂ (π := fun _ ↦ E) n.le_succ x i)) *
        f (n + 1) (pathEval (n + 1) le_rfl x) := by
  let g (i : ℕ) := f i (if hi : i ≤ n + 1 then x ⟨i, mem_Iic.mpr hi⟩ else
    pathEval (n + 1) le_rfl x)
  have hset (k : ℕ) : Iic k = range (k + 1) := by
    ext i
    simp
  have heq (k : ℕ) (hk : k ≤ n + 1) :
      (∏ i : Iic k, f i (Preorder.frestrictLe₂ (π := fun _ ↦ E) hk x i)) =
        ∏ i ∈ range (k + 1), g i := by
    rw [← hset, ← prod_attach (Iic k)]
    apply prod_congr rfl
    intro i _
    simp [g, Preorder.frestrictLe₂_apply, (mem_Iic.mp i.property).trans hk]
  have hfull := heq (n + 1) le_rfl
  simp only [Preorder.frestrictLe₂_apply] at hfull
  rw [hfull, heq n n.le_succ, prod_range_succ]
  simp [g, pathEval_apply]

-- Integrating out the prefix under the two-state identities leaves the terminal
-- marginal weighted by the accumulated past weight.
private theorem lintegral_chainPath_prod (q : ℕ → Measure E) [SFinite (q 0)]
    (P B : ℕ → Kernel E E) [∀ n, IsMarkovKernel (P n)]
    {f : ℕ → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (T : ℕ)
    (h : ∀ n < T, ∀ {a b : E → ℝ≥0∞}, Measurable a → Measurable b →
      (∫⁻ x, a x * (∫⁻ y, b y ∂P n x) ∂q n) =
        ∫⁻ y, b y * (∫⁻ x, a x ∂B n y) ∂q (n + 1))
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, (∏ i : Iic T, f i (x i)) * g (pathEval T le_rfl x) ∂chainPath (q 0) P T) =
      ∫⁻ x, f T x * pastWeight B f T x * g x ∂q T := by
  induction T generalizing g with
  | zero =>
    rw [chainPath_zero, lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    have hzero (i : Iic 0) : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (mem_Iic.mp i.property)
    simp only [hzero, Finset.prod_const, Finset.card_univ, Fintype.card_unique,
      pow_one, pastWeight, mul_one, pathEval_apply]
  | succ n ih =>
    let F (p : (Iic n → E) × E) := (∏ i : Iic n, f i (p.1 i)) * (f (n + 1) p.2 * g p.2)
    have hF : Measurable F := by fun_prop
    calc
      _ = ∫⁻ p, F p ∂(chainPath (q 0) P n ⊗ₘ chainStep P n) := by
        rw [← chainPath_map_prefix_succ, lintegral_map hF
          ((Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) n.le_succ).prodMk
            (measurable_pathEval (n := n + 1) (X := fun _ ↦ E) (n + 1) le_rfl))]
        exact lintegral_congr fun x ↦ by rw [prod_path_succ]; exact mul_assoc ..
      _ = ∫⁻ x, (∏ i : Iic n, f i (x i)) *
          (∫⁻ y, f (n + 1) y * g y ∂P n (pathEval n le_rfl x)) ∂chainPath (q 0) P n := by
        rw [Measure.lintegral_compProd hF]
        exact lintegral_congr fun x ↦ by
          rw [chainStep_apply]
          exact lintegral_const_mul (∏ i : Iic n, f i (x i)) ((hf (n + 1)).mul hg)
      _ = ∫⁻ x, f n x * pastWeight B f n x * (∫⁻ y, f (n + 1) y * g y ∂P n x) ∂q n :=
        ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)) (g := fun x ↦ ∫⁻ y, f (n + 1) y * g y ∂P n x)
          ((hf (n + 1)).mul hg).lintegral_kernel
      _ = _ := by
        calc
          _ = ∫⁻ y, (f (n + 1) y * g y) * (∫⁻ x, f n x * pastWeight B f n x ∂B n y) ∂q (n + 1) :=
            h n n.lt_succ_self
              (a := fun x ↦ f n x * pastWeight B f n x) (b := fun x ↦ f (n + 1) x * g x)
              ((hf n).mul (measurable_pastWeight B hf n)) ((hf (n + 1)).mul hg)
          _ = _ := lintegral_congr fun x ↦ by simp only [pastWeight]; ac_rfl

-- Transfer the boundary between the two integrations across one two-state law at a time.
private theorem lintegral_prod_chainPath_reverse (q : ℕ → Measure E) [∀ n, SFinite (q n)]
    (P R : ℕ → Kernel E E) [∀ n, IsMarkovKernel (P n)] [∀ n, IsMarkovKernel (R n)]
    {f : ℕ → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (T : ℕ)
    (h : ∀ n < T, q (n + 1) ⊗ₘ R (T - n - 1) = (q n ⊗ₘ P n).map Prod.swap) :
    (∫⁻ x, ∏ i : Iic T, f i (x i) ∂chainPath (q 0) P T) =
      ∫⁻ x, ∏ i : Iic T, f (T - i) (x i) ∂chainPath (q T) R T := by
  let q' n := q (T - n)
  let B n := R (T - n - 1)
  let C n := P (T - n - 1)
  let f' n := f (T - n)
  have hdual (n : ℕ) (hn : n < T) {a b : E → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
      (∫⁻ x, a x * (∫⁻ y, b y ∂P n x) ∂q n) =
        ∫⁻ y, b y * (∫⁻ x, a x ∂B n y) ∂q (n + 1) := by
    have htest : Measurable (fun p : E × E ↦ b p.1 * a p.2) := by fun_prop
    have hswap := Measure.lintegral_swapCompProd (q n) (P n) htest.aemeasurable
    rw [Measure.swapCompProd_def, ← h n hn, Measure.lintegral_compProd htest] at hswap
    simp_rw [lintegral_const_mul _ ha, lintegral_mul_const _ hb] at hswap
    simpa only [B, mul_comm] using hswap.symm
  have hdual' (n : ℕ) (hn : n < T) {a b : E → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
      (∫⁻ x, a x * (∫⁻ y, b y ∂R n x) ∂q' n) =
        ∫⁻ y, b y * (∫⁻ x, a x ∂C n y) ∂q' (n + 1) := by
    have h₁ : T - n - 1 + 1 = T - n := by omega
    have h₂ : T - (T - n - 1) - 1 = n := by omega
    have h₃ : T - (n + 1) = T - n - 1 := by omega
    simpa only [q', B, C, h₁, h₂, h₃] using (hdual (T - n - 1) (by omega) hb ha).symm
  let I n := ∫⁻ x, f n x * pastWeight B f n x * pastWeight C f' (T - n) x ∂q n
  have hI (n : ℕ) (hn : n < T) : I n = I (n + 1) := by
    let a x := f n x * pastWeight B f n x
    let b x := f (n + 1) x * pastWeight C f' (T - (n + 1)) x
    have hnext : T - n = T - (n + 1) + 1 := by omega
    have hC : C (T - (n + 1)) = P n := by dsimp [C]; congr 1; omega
    have hf' : f' (T - (n + 1)) = f (n + 1) := by dsimp [f']; congr 1; omega
    calc
      I n = ∫⁻ x, a x * (∫⁻ y, b y ∂P n x) ∂q n := by
        exact lintegral_congr fun x ↦ by simp only [a, b, hnext, pastWeight, hC, hf']
      _ = ∫⁻ y, b y * (∫⁻ x, a x ∂B n y) ∂q (n + 1) :=
        hdual n hn ((hf n).mul (measurable_pastWeight B hf n))
          ((hf (n + 1)).mul (measurable_pastWeight C (fun i ↦ hf (T - i)) _))
      _ = I (n + 1) := by
        refine lintegral_congr fun y ↦ ?_
        simp only [a, b, pastWeight]
        ac_rfl
  have hIT (n : ℕ) (hn : n ≤ T) : I 0 = I n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (ih (by omega)).trans (hI n (by omega))
  have hforward := lintegral_chainPath_prod q P B hf T hdual (g := fun _ ↦ 1) measurable_const
  have hbackward := lintegral_chainPath_prod q' R C (fun i ↦ hf (T - i)) T hdual'
    (g := fun _ ↦ 1) measurable_const
  calc
    _ = I T := by simpa [I, pastWeight] using hforward
    _ = I 0 := (hIT T le_rfl).symm
    _ = _ := by simpa [I, q', f', pastWeight, mul_comm] using hbackward.symm

/-- If each consecutive-state law factors after swapping through the proposed reverse transition,
then the reversed finite path is the chain started from the terminal marginal with those
transitions. Here `R n` goes from forward time `T - n` to forward time `T - n - 1`. -/
theorem chainPath_map_reverseIndex_of_compProd_eq (μ : Measure E) [IsFiniteMeasure μ]
    (P R : ℕ → Kernel E E) [∀ n, IsMarkovKernel (P n)] [∀ n, IsMarkovKernel (R n)]
    (T : ℕ) (h : ∀ n < T, chainMarginal μ P (n + 1) ⊗ₘ R (T - n - 1) =
        (chainMarginal μ P n ⊗ₘ P n).map Prod.swap) :
    (chainPath μ P T).map (reverseIndex T) = chainPath (chainMarginal μ P T) R T := by
  classical
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ Set.univ) generateFrom_pi.symm
    isPiSystem_pi (Set.iUnion_const _) (fun _ ↦ ?_) (fun _ ↦ measure_ne_top _ _) ?_
  · exact ⟨fun _ ↦ Set.univ, fun _ _ ↦ MeasurableSet.univ, Set.pi_univ _⟩
  rintro _ ⟨A, hA, rfl⟩
  have hmeas (i : Iic T) : MeasurableSet (A i) := hA i (Set.mem_univ i)
  let f (n : ℕ) : E → ℝ≥0∞ :=
    if hn : n ≤ T then (A ⟨n, mem_Iic.mpr hn⟩).indicator 1 else 1
  have hf (n : ℕ) : Measurable (f n) := by
    by_cases hn : n ≤ T
    · simp only [f, dite_eq_left hn]
      exact measurable_one.indicator (hmeas ⟨n, mem_Iic.mpr hn⟩)
    · simp only [f, dite_eq_right hn]
      exact measurable_one
  let e : Equiv.Perm (Iic T) := Function.Involutive.toPerm
    (f := fun i ↦ ⟨T - i, mem_Iic.mpr (Nat.sub_le ..)⟩)
    (fun i ↦ Subtype.ext (Nat.sub_sub_self (mem_Iic.mp i.property)))
  have hprod (x : Iic T → E) :
      (∏ i : Iic T, f i (x i)) = (Set.pi Set.univ A).indicator 1 x := by
    simp only [f, dite_eq_left (mem_Iic.mp (Subtype.property _))]
    by_cases hx : x ∈ Set.pi Set.univ A
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (Set.mem_univ_pi.mp hx i) _
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ := not_forall.mp (mt Set.mem_univ_pi.mpr hx)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  have hreverse (x : Iic T → E) :
      (∏ i : Iic T, f i (reverseIndex T x i)) = ∏ i : Iic T, f (T - i) (x i) := by
    calc
      _ = ∏ i : Iic T, (fun j : Iic T ↦ f (T - j) (x j)) (e i) := by
        apply Finset.prod_congr rfl
        intro i _
        have he : e i = ⟨T - i, mem_Iic.mpr (Nat.sub_le ..)⟩ := rfl
        simp only [he, reverseIndex_apply, Subtype.coe_mk, Nat.sub_sub_self (mem_Iic.mp i.property)]
      _ = _ := Equiv.prod_comp e (fun i : Iic T ↦ f (T - i) (x i))
  have hbox := MeasurableSet.pi Set.countable_univ (fun i _ ↦ hmeas i)
  simp only [← lintegral_indicator_one hbox]
  rw [lintegral_map (measurable_one.indicator hbox) (measurable_reverseIndex T)]
  simp_rw [← hprod, hreverse]
  have hprod_eq (x : Iic T → E) :
      (∏ i : Iic T, f (T - (T - i)) (x i)) = ∏ i : Iic T, f i (x i) := by
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.sub_sub_self (mem_Iic.mp i.property)]
  simpa only [chainMarginal_zero, hprod_eq] using
    lintegral_prod_chainPath_reverse (chainMarginal μ P) P R (fun i ↦ hf (T - i)) T h

/-- The reversal of a finite Markov path on a nonempty standard Borel space starts at the
terminal marginal and steps by the posterior of each forward kernel under its input marginal. -/
theorem chainPath_map_reverseIndex [StandardBorelSpace E] [Nonempty E]
    (μ : Measure E) [IsFiniteMeasure μ] (P : ℕ → Kernel E E) [∀ n, IsMarkovKernel (P n)] (T : ℕ) :
    (chainPath μ P T).map (reverseIndex T) =
      chainPath (chainMarginal μ P T)
        (fun n ↦ (P (T - n - 1)) † (chainMarginal μ P (T - n - 1))) T := by
  refine chainPath_map_reverseIndex_of_compProd_eq μ P _ T (fun n hn ↦ ?_)
  have hindex : T - (T - n - 1) - 1 = n := by omega
  simpa only [chainMarginal_succ, hindex] using
    compProd_posterior_eq_map_swap (κ := P n) (μ := chainMarginal μ P n)

end TauCeti.Probability
