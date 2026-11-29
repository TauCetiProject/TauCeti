/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Quotient.Defs
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Endomorphisms lowering a finite filtration

A linear map sending each filtration step into the preceding step has a vanishing power on
the whole module. In particular the idempotence error of an endomorphism that is idempotent
on each graded quotient is nilpotent, with exponent bounded by the length of the filtration.
-/

public section

namespace Module.End

open LinearMap

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Applying a strictly filtration-lowering map `d` times kills the `d`-th step. This is the
reindexed form of the raising-filtration criterion `Module.End.pow_apply_mem_of_map_le`, applied
to `n ↦ F (d - n)`. -/
theorem pow_apply_eq_zero_of_filtration_lowering (f : End R V) {F : ℕ → Submodule R V}
    (hbot : F 0 = ⊥) {d : ℕ} (hf : ∀ i < d, (F (i + 1)).map f ≤ F i)
    {v : V} (hv : v ∈ F d) :
    (f ^ d) v = 0 := by
  have hraise : ∀ n, (F (d - n)).map f ≤ F (d - (n + 1)) := by
    intro n
    rcases Nat.lt_or_ge n d with hn | hn
    · have e : d - n = d - (n + 1) + 1 := by omega
      rw [e]
      exact hf _ (by omega)
    · simp [Nat.sub_eq_zero_of_le hn, hbot]
  have h := f.pow_apply_mem_of_map_le (F := fun n ↦ F (d - n)) (m := 0) hraise hv d
  simpa [hbot] using h

end Module.End

namespace Module.End

open LinearMap

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- If `T` acts idempotently on every successive quotient, its idempotence error has zero
`d`-th power. Here the quotient identity is expressed on representatives of each step. -/
theorem sub_sq_pow_eq_zero_of_graded_idempotent (T : End R V) {F : ℕ → Submodule R V}
    {d : ℕ} (hbot : F 0 = ⊥) (htop : F d = ⊤)
    (hgrade : ∀ i < d, ∀ v ∈ F (i + 1),
      (Submodule.Quotient.mk (T v) : V ⧸ F i) = Submodule.Quotient.mk (T (T v))) :
    (T - T ^ 2) ^ d = 0 := by
  ext v
  refine (T - T ^ 2).pow_apply_eq_zero_of_filtration_lowering hbot (fun i hi ↦ ?_)
    (htop ▸ Submodule.mem_top)
  rintro _ ⟨w, hw, rfl⟩
  simpa [pow_two, _root_.mul_apply_eq_comp] using
    (Submodule.Quotient.eq (F i)).mp (hgrade i hi w hw)

end Module.End
