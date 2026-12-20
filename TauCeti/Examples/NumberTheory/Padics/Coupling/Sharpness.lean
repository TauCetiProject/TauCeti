/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Padics.Coupling.Sharpness

/-!
# The selected coupling coefficient with a nonunit factorial

At residue characteristic three, use one derivative at the first source and three at the
second. The source multidegree is `(3, 9)`, the partner multidegree is `(1, 3)`, and the
factorial is `6`. The distinguished scale is `-1`. The factorial has norm strictly less than one.
The preceding residue calculation uses multiplicities one and two and allows an arbitrary
integral factor.
-/

open MvPowerSeries Finsupp TauCeti Function IsLocalRing

example {K : Type*} [NormedField K] [IsUltrametricDist K] (hp : ‖(3 : K)‖ < 1)
    (l : ℕ → ℕ → Subring.unitClosedBall K)
    (U : MvPowerSeries (Bool × Unit) (Subring.unitClosedBall K)) :
    let j (i : (Finset.univ : Finset Bool)) : ℕ := if i.val then 2 else 1
    let pr (_ : ℕ) (i : Bool) := i
    residue _ (coeff (∑ i : (Finset.univ : Finset Bool), j i • single (i.val, ()) 3)
      (U * ∏ i : (Finset.univ : Finset Bool),
        pderiv (i.val, ()) (couplingSum 3 ({1} : Set ℕ) pr l) ^ j i)) =
      residue _ (constantCoeff U) * (residue _ (l 1 0)) ^ 3 := by
  intro j pr
  let s : Finset Bool := Finset.univ
  have hf : IsCouplingFamily ({1} : Set ℕ) (fun k (i : s) ↦ pr k i) (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ rfl, fun {_ _ k} hk _ he ↦ ?_⟩
    exact Prod.ext (Subtype.ext he) (Set.eq_of_mem_singleton hk)
  have h := hf.residue_coeff_mul_prod_pderiv_couplingSum (S := ({1} : Set ℕ)) (pr := pr) (l := l)
    (by decide : 1 < 3) hp (by decide : 0 ∉ ({1} : Set ℕ)) s () j U
  have hj : ∏ i : s, residue _ (l 1 0) ^ j i = (residue _ (l 1 0)) ^ 3 := by
    calc
      _ = ∏ x ∈ s, residue _ (l 1 0) ^ (if x then 2 else 1 : ℕ) :=
        Finset.prod_coe_sort s (fun x : Bool ↦ residue _ (l 1 0) ^ (if x then 2 else 1 : ℕ))
      _ = _ := by simp [s, pow_succ, mul_assoc]
  rw [hj, couplingSourceDegree_def] at h
  simpa only [pow_one] using h

example {K I : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [Fintype I]
    [DecidableEq I] (hp : ‖(3 : K)‖ < 1) (l : ℕ → ℕ → Subring.unitClosedBall K)
    (hl : IsUnit (l 1 0)) (κ : K) (hκ : 1 < ‖κ‖)
    (W U : MvPowerSeries (Bool × Unit) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (F : MvPowerSeries (Bool × Unit) K)
    (hF : F = W.map (Subring.unitClosedBall K).subtype * (PowerSeries.exp K).subst
      (κ • (couplingSum (Φ := Bool) (c := Unit) 3 ({1} : Set ℕ) (fun _ i ↦ i) l).map
        (Subring.unitClosedBall K).subtype))
    (δ : I → K) (i₀ : I) (hδ : δ i₀ = -1)
    (hU : ∏ i : I, rescale (fun _ : Bool × Unit ↦ δ i) F =
      U.map (Subring.unitClosedBall K).subtype) :
    let α := single (false, ()) 3 + single (true, ()) 9
    let β := single (false, ()) 1 + single (true, ()) 3
    ‖(6 : K)‖ * ‖coeff (α.embDomain (Embedding.sectL (Bool × Unit) (0 : Fin 2)) +
      β.embDomain (Embedding.sectL (Bool × Unit) 1))
        (∏ i : I, copySubst (couplingSubst δ i₀ i) F)‖ =
      ‖κ‖ ^ 4 := by
  classical
  intro α β
  let s : Finset Bool := Finset.univ
  let j (i : Bool) : ℕ := if i then 3 else 1
  have hf : IsCouplingFamily ({1} : Set ℕ) (fun _ (i : s) ↦ i.val) (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ rfl, fun {_ _ k} hk _ he ↦ ?_⟩
    exact Prod.ext (Subtype.ext he) (Set.eq_of_mem_singleton hk)
  have h := hf.norm_prod_factorial_mul_norm_coeff_prod_copySubst_couplingSubst (p := 3)
    (S := ({1} : Set ℕ)) (pr := fun _ i ↦ i) (l := l)
    (by decide : 1 < 3) hp (by decide : 0 ∉ ({1} : Set ℕ)) s () (fun i ↦ j i.val) (fun _ _ ↦ hl)
    κ hκ W U hW F hF δ i₀ (by simp [hδ]) hU
  rw [couplingPairDegree_def, couplingSourceDegree_def, couplingPartnerDegree_def] at h
  have hj : ∑ i : s, j i.val = 4 := by rw [Finset.sum_coe_sort s j]; simp [s, j]
  have ha : ∑ i : s, j i.val • single (i.val, ()) (3 ^ 1) = α := by
    rw [Finset.sum_coe_sort s (fun i ↦ j i • single (i, ()) (3 ^ 1))]
    simp [s, j, α, add_comm]
  have hb : ∑ i : s, j i.val • single (i.val, ()) 1 = β := by
    rw [Finset.sum_coe_sort s (fun i ↦ j i • single (i, ()) 1)]
    simp [s, j, β, add_comm]
  rw [ha, hb, hj] at h
  have hd : Disjoint (single (false, ()) (1 : ℕ)).support
      (single (true, ()) (3 : ℕ)).support := by simp
  have hc : β.prod (fun _ n ↦ (n.factorial : K)) = 6 := by
    dsimp only [β]
    rw [prod_add_index_of_disjoint hd]
    norm_num [Finsupp.prod_single_index, Nat.factorial]
  rwa [hc] at h
