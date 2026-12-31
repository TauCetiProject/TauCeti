/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Basic

/-!
# Precomposition on basis vectors

For a map `f : ι → κ`, precomposition with `f` (`LinearMap.funLeft R M f`, `v ↦ v ∘ f`) sends the
vector `Pi.single i m` concentrated at `i : κ` to the sum of the vectors `Pi.single j m` over the
fibre `f⁻¹(i)`. In particular it sends `Pi.single (f j) m` to `Pi.single j m` when `f` is
injective, and kills `Pi.single i m` when `i` is not in the image of `f`. It also fixes the
constant vector `(1, …, 1)`.

## Main results

* `LinearMap.funLeft_one`: precomposition fixes the constant vector `1`.
* `LinearMap.funLeft_single`: the image of `Pi.single i m` is the sum over the fibre of `i`.
* `LinearMap.funLeft_single_of_injective`, `LinearMap.funLeft_single_of_notMem_range`: the image
  of `Pi.single i m` for injective `f`, and for `i` outside the image of `f`.
-/

public section

namespace LinearMap

variable (R : Type*) {M ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Precomposition fixes the constant vector `(1, …, 1)`. -/
@[simp]
theorem funLeft_one (f : ι → κ) : funLeft R R f (1 : κ → R) = 1 := by
  ext
  simp

variable [DecidableEq κ]

/-- **Precomposition with `f` sends the vector at `i` to the sum over the fibre of `i`**:
`Pi.single i m ∘ f = ∑_{f j = i} Pi.single j m`. -/
theorem funLeft_single [Fintype ι] [DecidableEq ι] (f : ι → κ) (i : κ) (m : M) :
    funLeft R M f (Pi.single i m) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), (Pi.single j m : ι → M) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply, eq_comm]

/-- Precomposition with an injective `f` sends the vector at `f j` to the vector at `j`. -/
theorem funLeft_single_of_injective [DecidableEq ι] {f : ι → κ} (hf : Function.Injective f)
    (j : ι) (m : M) : funLeft R M f (Pi.single (f j) m) = (Pi.single j m : ι → M) := by
  ext k
  simp [Pi.single_apply, hf.eq_iff]

/-- Precomposition with `f` kills the vectors at points outside the image of `f`. -/
theorem funLeft_single_of_notMem_range {f : ι → κ} {i : κ} (hi : i ∉ Set.range f) (m : M) :
    funLeft R M f (Pi.single i m) = 0 := by
  ext k
  rw [funLeft_apply, Pi.single_apply, Pi.zero_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hi ⟨k, h⟩).elim

end LinearMap
