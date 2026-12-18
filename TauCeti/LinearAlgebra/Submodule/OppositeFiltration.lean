/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Linear maps and complementary submodules

A linear map that preserves each layer of a finite filtration from the entire module
to zero is the identity if its difference from the identity sends each complement
`C (k + 1)` into `C k`. This is the linear step in the opposite flag argument for a
normalizer in the proof of measure classification.

The complements need not form an increasing sequence. The proof first shows that
the map fixes each complement. The last complement is the entire module.
-/

public section

variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- Suppose `F 0 = ⊤`, `F d = ⊥`, and `C k` complements `F k` for `k ≤ d`.
If `g` preserves each `F k` for `k < d` and `g - 1` maps `C (k + 1)` into `C k` for `k < d`,
then `g` is the identity. -/
theorem LinearMap.eq_id_of_isCompl_of_mapsTo_of_sub_mem
    {F C : ℕ → Submodule K V} {d : ℕ} (h₀ : F 0 = ⊤) (hd : F d = ⊥)
    (hc : ∀ k ≤ d, IsCompl (F k) (C k)) (g : Module.End K V)
    (hg : ∀ k < d, ∀ v ∈ F k, g v ∈ F k)
    (hu : ∀ k < d, ∀ v ∈ C (k + 1), g v - v ∈ C k) : g = LinearMap.id := by
  have fix (k : ℕ) (hk : k ≤ d) (v : V) (hv : v ∈ C k) : g v = v := by
    induction k generalizing v with
    | zero =>
      have hz := Submodule.disjoint_def.mp (hc 0 hk).disjoint v (by simp [h₀]) hv
      rw [hz, map_zero]
    | succ k ih =>
      have h := hc k (Nat.le_of_succ_le hk)
      have hm : v ∈ F k ⊔ C k := by simp [h.sup_eq_top]
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hm
      have hf : g (x + y) - (x + y) ∈ F k := by
        rw [map_add, ih (Nat.le_of_succ_le hk) y hy, add_sub_add_right_eq_sub]
        exact (F k).sub_mem (hg k hk x hx) hx
      exact sub_eq_zero.mp (Submodule.disjoint_def.mp h.disjoint _ hf (hu k hk _ hv))
  have ht := (hc d le_rfl).sup_eq_top
  rw [hd, bot_sup_eq] at ht
  exact LinearMap.ext fun v ↦ fix d le_rfl v (by simp [ht])
