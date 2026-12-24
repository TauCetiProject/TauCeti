/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# Moving strict units through the inputs of an `A∞` module

Let `M` be an ungraded `A∞` right module over a differential algebra `(A, d)`, over a ring of
characteristic two, strictly unital for a family `ι` of cycles of `A`
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`): its operations `m_{n+1}`, `n ≥ 2`,
vanish on every tuple containing some `ι s`. Then a unit `ι s` can be moved along the inputs of an
operation. In the relation of the module with `ι s` among the inputs, every composite and
differential term vanishes when `ι s` is neither the first nor the last input
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.ungradedStasheffComp_eq_zero`,
`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.ungradedStasheffDiff_eq_zero`), as does
every product term away from `ι s`
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_contractNth_eq_zero`): each keeps
`ι s` among the inputs of an operation of arity at least three. So the two products of `ι s` with
its neighbours agree
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_contractNth_castSucc_castSucc`). This
extends the case of a unit after the last input
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`) to the other positions:

* a unit before the first input moves onto the module element,
  `m_{n+2}(m₂(m, ι s), a₁, …) = m_{n+2}(m, ι s a₁, …)`
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_act_one`);
* a unit between two inputs moves from one to the other,
  `m(m, …, aᵢ ι s, aᵢ₊₁, …) = m(m, …, aᵢ, ι s aᵢ₊₁, …)`
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_update_castSucc_mul`).

So the operations of a strictly unital module are balanced over its units, as maps out of
`M ⊗_I A ⊗_I ⋯ ⊗_I A` over the ring `I` of idempotents are. In particular, when
`m₂(m, ι (u 0)) = m` and `bₗ * ι (u (l + 1)) = bₗ` for each `l`, units on the left of the inputs
are absorbed:
`m(m, ι (u 0) b₀, …, ι (u n) bₙ) = m(m, b₀, …, bₙ)`
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_unit_mul`). This is how the box tensor
product of a strictly unital module with the identity type `DA` bimodule is identified with the
module.

## Main results

* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.of_forall_mem_span`: strict unitality
  passes to families in the linear span of the units.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_contractNth_castSucc_castSucc`: the
  products of a unit with its two neighbours give the same operation.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_act_one`: moving a unit off the first
  input.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_update_castSucc_mul`: moving a unit
  between adjacent inputs.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_unit_mul`: units on the left of the
  inputs are absorbed.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (strictly unital `A∞` modules over an algebra with idempotents).
-/

public section

namespace TauCeti

namespace UngradedAInfinityRightModule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {Mm : UngradedAInfinityRightModule d M} {S : Type*} {ι : S → A}

/-! ### Changing the family of units -/

/-- Strict unitality for a family passes to every family in its linear span. For example, a module
strictly unital for idempotents with sum `1` is strictly unital for `1`. -/
theorem IsStrictlyUnital.of_forall_mem_span (hMm : Mm.IsStrictlyUnital ι) {T : Type*} {κ : T → A}
    (hκ : ∀ t, κ t ∈ Submodule.span R (Set.range ι)) : Mm.IsStrictlyUnital κ := by
  refine (isStrictlyUnital_iff _).2 fun n hn a i t h => ?_
  suffices h' : ∀ x ∈ Submodule.span R (Set.range ι), Mm.act n (Function.update a i x) = 0 by
    simpa [← h] using h' _ (hκ t)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact hMm.act_eq_zero hn (i := i) (s := s) (Function.update_self _ _ _)
  | zero => exact MultilinearMap.map_update_zero _ _ _
  | add x y _ _ hx hy => rw [MultilinearMap.map_update_add, hx, hy, add_zero]
  | smul c x _ hx => rw [MultilinearMap.map_update_smul, hx, smul_zero]

/-! ### Terms of the relations with a unit among the inputs -/

/-- The differential terms of the relation of length `n ≥ 2` vanish on inputs containing a cycle
`ι s`: the term differentiating `ι s` vanishes, and every other one keeps `ι s` among the inputs
of an operation of arity at least three. -/
theorem IsStrictlyUnital.ungradedStasheffDiff_eq_zero (hMm : Mm.IsStrictlyUnital ι) {s : S}
    (hs : d (ι s) = 0) {n : ℕ} (hn : 2 ≤ n) {b : Fin n → A} {q : Fin n} (hq : b q = ι s)
    (m : M) : ungradedStasheffDiff Mm.act d n b m = 0 := by
  rw [ungradedStasheffDiff_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases eq_or_ne l q with rfl | hl
  · rw [(Mm.act n).map_coord_zero l (by rw [Function.update_self, hq, hs]), LinearMap.zero_apply]
  · rw [hMm.act_eq_zero hn (i := q) (s := s) (by rw [Function.update_of_ne hl.symm, hq]),
      LinearMap.zero_apply]

/-- The composite terms of the relation vanish on inputs with a unit `ι s` neither first nor last:
each composite term has `ι s` among the inputs of an operation of arity at least three. -/
theorem IsStrictlyUnital.ungradedStasheffComp_eq_zero (hMm : Mm.IsStrictlyUnital ι) {s : S}
    {n : ℕ} {b : Fin n → A} {q : Fin n} (hq0 : 0 < (q : ℕ)) (hqn : (q : ℕ) + 1 < n)
    (hq : b q = ι s) (m : M) : ungradedStasheffComp Mm.act n b m = 0 := by
  rw [ungradedStasheffComp_def]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ q
  · -- The unit is among the inputs of the outer operation.
    rw [hMm.act_eq_zero (n := n - k) (i := ⟨q - k, by omega⟩) (s := s) (by omega)
      (by rw [← hq]; exact congrArg b (Fin.ext (by simp only; omega))), LinearMap.zero_apply]
  · -- The unit is among the inputs of the inner operation.
    rw [hMm.act_eq_zero (n := k) (i := ⟨q, by omega⟩) (s := s) (by omega) (by rw [← hq]),
      LinearMap.zero_apply, map_zero]

/-- A product term of the relation vanishes when the two contracted inputs are away from a unit
`ι s`: the unit stays among the inputs of an operation of arity at least three. -/
theorem IsStrictlyUnital.act_contractNth_eq_zero (hMm : Mm.IsStrictlyUnital ι) {s : S} {n : ℕ}
    (hn : 2 ≤ n) {b : Fin (n + 1) → A} {q : Fin (n + 1)} (hq : b q = ι s) {l : Fin n}
    (hl : (l : ℕ) + 1 < q ∨ (q : ℕ) < l) : Mm.act n (Fin.contractNth l.castSucc (· * ·) b) = 0 := by
  rcases hl with hl | hl
  · refine hMm.act_eq_zero hn (i := ⟨q - 1, by omega⟩) (s := s) ?_
    rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp only [Fin.val_castSucc]; omega), ← hq]
    exact congrArg b (Fin.ext (by simp only [Fin.val_succ]; omega))
  · refine hMm.act_eq_zero hn (i := ⟨q, by omega⟩) (s := s) ?_
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; omega), ← hq]
    rfl

/-- **The two products with a unit agree.** If the input at position `p + 1` of `b₀, …, bₙ₊₂` is
a cycle `ι s`, neither first nor last, the product terms contracting it with its left and with its
right neighbour agree: these are the only terms of the relation of length `n + 3` without `ι s`
among the inputs of an operation of arity at least three. -/
theorem IsStrictlyUnital.act_contractNth_castSucc_castSucc [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) {s : S} (hs : d (ι s) = 0) {n : ℕ} (b : Fin (n + 3) → A)
    (p : Fin (n + 1)) (hp : b p.succ.castSucc = ι s) (m : M) :
    Mm.act (n + 2) (Fin.contractNth p.castSucc.castSucc (· * ·) b) m =
      Mm.act (n + 2) (Fin.contractNth p.succ.castSucc (· * ·) b) m := by
  have h := Mm.stasheff (n + 3) b m
  rw [hMm.ungradedStasheffComp_eq_zero (by simp) (by simp; omega) hp,
    hMm.ungradedStasheffDiff_eq_zero hs (by omega) hp, zero_add, zero_add,
    ungradedStasheffMul_succ_apply, Fintype.sum_eq_add p.castSucc p.succ Fin.castSucc_lt_succ.ne
      fun l hl => ?_] at h
  · exact (add_eq_zero_iff_eq_of_charTwo R).mp h
  · have hl1 : (l : ℕ) ≠ p := fun h' => hl.1 (Fin.ext h')
    have hl2 : (l : ℕ) ≠ p + 1 := fun h' => hl.2 (Fin.ext (by simpa using h'))
    rw [hMm.act_contractNth_eq_zero (by omega) hp
      (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), LinearMap.zero_apply]

/-! ### Moving units -/

/-- **Moving a unit off the first input.** For a strictly unital module over a ring of
characteristic two, with `d (ι s) = 0`,
`m_{n+2}(m₂(m, ι s), a₁, …, aₙ₊₁) = m_{n+2}(m, ι s a₁, a₂, …, aₙ₊₁)`. This is the relation of length
`n + 2` with inputs `ι s, a₁, …, aₙ₊₁`: every other term has `ι s` among the inputs of an operation
of arity at least three. -/
theorem IsStrictlyUnital.act_act_one [CharP R 2] (hMm : Mm.IsStrictlyUnital ι) {s : S}
    (hs : d (ι s) = 0) {n : ℕ} (a : Fin (n + 1) → A) (m : M) :
    Mm.act (n + 1) a (Mm.act 1 (fun _ => ι s) m) =
      Mm.act (n + 1) (Function.update a 0 (ι s * a 0)) m := by
  set b : Fin (n + 2) → A := Fin.cons (ι s) a with hb
  have hb0 : b 0 = ι s := rfl
  have h := Mm.stasheff (n + 2) b m
  -- Among the composite terms only `m_{n+2}(m₂(m, ι s), a₁, …, aₙ₊₁)` survives.
  have hcomp : ungradedStasheffComp Mm.act (n + 2) b m =
      Mm.act (n + 1) a (Mm.act 1 (fun _ => ι s) m) := by
    rw [ungradedStasheffComp_def, Finset.sum_eq_single (1 : Fin (n + 3))]
    · refine congrArg₂ (fun f x => f x)
        (multilinearFamily_congr Mm.act (by simp) fun l => ?_)
        (congrArg (fun c => Mm.act 1 c m) (funext fun l => ?_))
      · -- The index `⟨l + 1, _⟩` is `(Fin.cast _ l).succ` by definition.
        simp only [hb, Fin.val_one, add_comm 1]
        exact Fin.cons_succ _ _ (Fin.cast (by simp) l)
      · rw [Fin.fin_one_eq_zero l]
        rfl
    · intro k _ hk
      have hk1 : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext (by simp [h]))
      rcases Nat.lt_or_gt_of_ne hk1 with hlt | hgt
      · -- `k = 0`: the outer operation of arity `n + 2` has first input `ι s`.
        rw [hMm.act_eq_zero (n := n + 2 - k) (i := ⟨0, by omega⟩) (s := s) (by omega)
          (by rw [← hb0]; congr 1; ext; simp only [Fin.val_zero, add_zero]; omega),
          LinearMap.zero_apply]
      · -- `k ≥ 2`: the inner operation of arity `k` has first input `ι s`.
        rw [hMm.act_eq_zero (n := k) (i := ⟨0, by omega⟩) (s := s) (by omega) (by rw [← hb0]; rfl),
          LinearMap.zero_apply, map_zero]
    · simp
  -- Among the product terms only the product `ι s * a₁` of the first two inputs survives.
  have hmul : ungradedStasheffMul Mm.act (n + 2) b m =
      Mm.act (n + 1) (Function.update a 0 (ι s * a 0)) m := by
    rw [ungradedStasheffMul_succ_apply, Finset.sum_eq_single 0 (fun l _ hl => by
      rw [hMm.act_contractNth_eq_zero (by omega) hb0
        (Or.inr (Nat.pos_of_ne_zero fun h => hl (Fin.ext h))), LinearMap.zero_apply]) (by simp)]
    rw [hb, ← Fin.insertNth_zero']
    exact congrArg (fun c => Mm.act (n + 1) c m)
      (Fin.contractNth_castSucc_insertNth_castSucc (· * ·) (0 : Fin (n + 1)) (ι s) a)
  rw [hcomp, hMm.ungradedStasheffDiff_eq_zero hs (by omega) hb0, hmul, add_zero] at h
  exact (add_eq_zero_iff_eq_of_charTwo R).mp h

/-- **Moving a unit between adjacent inputs.** For a strictly unital module over a ring of
characteristic two, with `d (ι s) = 0`, the unit `ι s` may be moved from the right of an input
`aᵢ` to the left of the next one:
`m(m, a₁, …, aᵢ ι s, aᵢ₊₁, …, aₙ₊₂) = m(m, a₁, …, aᵢ, ι s aᵢ₊₁, …, aₙ₊₂)`. These are the two
product terms with `ι s` inserted between `aᵢ` and `aᵢ₊₁`
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_contractNth_castSucc_castSucc`). -/
theorem IsStrictlyUnital.act_update_castSucc_mul [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    {s : S} (hs : d (ι s) = 0) {n : ℕ} (a : Fin (n + 2) → A) (i : Fin (n + 1)) (m : M) :
    Mm.act (n + 2) (Function.update a i.castSucc (a i.castSucc * ι s)) m =
      Mm.act (n + 2) (Function.update a i.succ (ι s * a i.succ)) m := by
  -- The inputs `a₁, …, aᵢ, ι s, aᵢ₊₁, …, aₙ₊₂`, with `ι s` at position `i + 1`.
  have h := hMm.act_contractNth_castSucc_castSucc hs
    (Fin.insertNth (α := fun _ => A) i.succ.castSucc (ι s) a) i (Fin.insertNth_apply_same _ _ _) m
  -- Contract `ι s` with its right and its left neighbour; `simp` then removes it again.
  rw [Fin.contractNth_castSucc_insertNth_castSucc,
    Fin.contractNth_castSucc_eq_update_removeNth_succ] at h
  simpa using h

/-- **Units on the left of the inputs are absorbed.** For a strictly unital module over a ring of
characteristic two, whose units `ι s` are cycles, if `m₂(m, ι (u 0)) = m` and
`bₗ * ι (u (l + 1)) = bₗ` for each `l`, then
`m_{n+2}(m, ι (u 0) b₀, ι (u 1) b₁, …, ι (u n) bₙ) = m_{n+2}(m, b₀, …, bₙ)`: each `ι (u (l + 1))`
moves onto the previous input, and `ι (u 0)` onto `m`. -/
theorem IsStrictlyUnital.act_unit_mul [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hs : ∀ s, d (ι s) = 0) {n : ℕ} (u : Fin (n + 1) → S) (b : Fin (n + 1) → A)
    (hb : ∀ l : Fin n, b l.castSucc * ι (u l.succ) = b l.castSucc) {m : M}
    (hm : Mm.act 1 (fun _ => ι (u 0)) m = m) :
    Mm.act (n + 1) (fun l => ι (u l) * b l) m = Mm.act (n + 1) b m := by
  -- The inputs with the units removed from the first `k` of them.
  let c (k : ℕ) : Fin (n + 1) → A := fun l => if (l : ℕ) < k then b l else ι (u l) * b l
  have hc0 : c 0 = fun l => ι (u l) * b l := funext fun l => ite_eq_right (Nat.not_lt_zero _)
  have hcn : c (n + 1) = b := funext fun l => ite_eq_left l.isLt
  -- Removing the unit from input `k` does not change the operation.
  have hstep (k : ℕ) (hk : k < n + 1) : Mm.act (n + 1) (c k) m = Mm.act (n + 1) (c (k + 1)) m := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · conv_rhs => rw [← hm]
      rw [hMm.act_act_one (hs _)]
      refine congrArg (fun c => Mm.act (n + 1) c m) (funext fun l => ?_)
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
      · simp [c]
      · simp [c]
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      set i : Fin (n + 1) := ⟨k - 1, by omega⟩
      have hsucc : i.succ = ⟨k, hk⟩ := Fin.ext (by simp [i]; omega)
      have hci : c (k + 1) i.castSucc = b i.castSucc :=
        ite_eq_left (by simp only [i, Fin.val_castSucc]; omega)
      have h := hMm.act_update_castSucc_mul (hs (u ⟨k, hk⟩)) (c (k + 1)) i m
      rw [Function.update_eq_self_iff.mpr (by rw [hci, ← hsucc, hb])] at h
      rw [h, hsucc]
      refine congrArg (fun c => Mm.act (n + 2) c m) (funext fun l => ?_)
      by_cases hlk : (l : ℕ) = k
      · obtain rfl : l = ⟨k, hk⟩ := Fin.ext hlk
        rw [Function.update_self]
        simp [c]
      · rw [Function.update_of_ne (fun h' => hlk (by rw [h']))]
        simp only [c]
        split_ifs <;> first | rfl | omega
  have hall (k : ℕ) (hk : k ≤ n + 1) : Mm.act (n + 1) (c 0) m = Mm.act (n + 1) (c k) m := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ih (by omega), hstep k (by omega)]
  rw [← hc0, hall (n + 1) le_rfl, hcn]

end UngradedAInfinityRightModule

end TauCeti
