/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Symmetric forms with prescribed values on a finite family

Let `a` be a finite family in a module `M` and `r` a family of functionals on `M` with
`rᵢ(aⱼ) = rⱼ(aᵢ)`. A symmetric bilinear form `B` with `B(aᵢ, x) = rᵢ(x)` need not exist, but it does
up to a scalar when there are functionals `ψᵢ` with `ψᵢ(aⱼ) = c δᵢⱼ`:
`B(x, y) = c ∑ᵢ (ψᵢ(x) rᵢ(y) + rᵢ(x) ψᵢ(y)) - ∑ᵢⱼ ψᵢ(x) rᵢ(aⱼ) ψⱼ(y)`
satisfies `B(aᵢ, x) = c² rᵢ(x)`. When `c` is invertible, this is the symmetric form with
`B(aᵢ, x) = c² rᵢ(x)` for all `x` that vanishes on pairs of elements of the common kernel of the
`ψᵢ`.

## Main results

* `LinearMap.BilinForm.exists_isSymm_forall_apply_eq`: the existence of `B`.
-/

public section

namespace LinearMap.BilinForm

variable {R M ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- Let `aᵢ` be a finite family in `M`, let `rᵢ` be functionals on `M` with `rᵢ(aⱼ) = rⱼ(aᵢ)`, and
let `ψᵢ` be functionals with `ψᵢ(aⱼ) = c δᵢⱼ`. Then there is a symmetric bilinear form `B` on `M`
with `B(aᵢ, x) = c² rᵢ(x)`. -/
theorem exists_isSymm_forall_apply_eq [Finite ι] [DecidableEq ι] {a : ι → M}
    {r ψ : ι → M →ₗ[R] R} {c : R} (hr : ∀ i j, r i (a j) = r j (a i))
    (hψ : ∀ i j, ψ i (a j) = if i = j then c else 0) :
    ∃ B : LinearMap.BilinForm R M, B.IsSymm ∧ ∀ i x, B (a i) x = c ^ 2 * r i x := by
  cases nonempty_fintype ι
  let B : LinearMap.BilinForm R M :=
    c • ∑ i, (linMulLin (ψ i) (r i) + linMulLin (r i) (ψ i)) -
      ∑ i, ∑ j, r i (a j) • linMulLin (ψ i) (ψ j)
  have hB (x y : M) : B x y = c * ∑ i, (ψ i x * r i y + r i x * ψ i y) -
      ∑ i, ∑ j, r i (a j) * (ψ i x * ψ j y) := by
    simp [B, linMulLin_apply, LinearMap.sum_apply]
  refine ⟨B, ⟨fun x y => ?_⟩, fun k x => ?_⟩
  · rw [hB, hB]
    congr 1
    · exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hr]; ring
  · have h₁ : ∑ i, (ψ i (a k) * r i x + r i (a k) * ψ i x) =
        c * r k x + ∑ i, r k (a i) * ψ i x := by
      simp [hψ, hr _ k, Finset.sum_add_distrib]
    have h₂ : ∑ i, ∑ j, r i (a j) * (ψ i (a k) * ψ j x) = c * ∑ j, r k (a j) * ψ j x := by
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [hψ, hi]) (by simp), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hψ, ite_eq_left rfl, mul_left_comm]
    rw [hB, h₁, h₂]
    ring

end LinearMap.BilinForm
