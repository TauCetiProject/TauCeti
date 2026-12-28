/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Enveloping
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Normally ordered products under a morphism from the central extension

Let `ĝ = L((t)) ⊕ R K` be the residue central extension of an invariant symmetric form `Φ` on a Lie
algebra `L`, and let `F : ĝ → A` be a morphism of Lie algebras to an associative algebra `A`. Write
`xₘ` for the image of the mode `x ⊗ tᵐ` and `κ` for the image of `K`. If `A` is a topological
algebra in which the sums converge, the normally ordered products of the currents are the elements

`:x y:_n = ∑_{m < 0} xₘ y_{n-m} + ∑_{m ≥ 0} y_{n-m} xₘ`.

The central element `K` need not act by a scalar. The file proves the commutator formula

`[z_k, :x y:_n] = :⁅z, x⁆ y:_{n+k} + :x ⁅z, y⁆:_{n+k} + k ⁅⁅z, x⁆, y⁆_{n+k}
  - k Φ(z, x) κ y_{n+k} - k Φ(z, y) κ x_{n+k} - δ_{n+k, 0} (k (k - 1) / 2) Φ(⁅z, x⁆, y) κ`

in this generality. It applies to the completed enveloping algebra at a fixed central value `a`,
where `κ = a`, and to its deformation in the level, where `κ = a + ℏ`.

## Main definitions

* `TauCeti.CurrentAlgebra.lieHomNormalOrderedSummand`: the summands `xₘ y_{n-m}` or `y_{n-m} xₘ`,
  ordered at a cut `p`.
* `TauCeti.CurrentAlgebra.lieHomNormalOrderedMode`: the modes `:x y:_n`, as a bilinear map.

## Main results

* `TauCeti.CurrentAlgebra.lieHomNormalOrderedSummand_mem`,
  `TauCeti.CurrentAlgebra.eventually_cofinite_lieHomNormalOrderedSummand_mem`: a left ideal which
  contains the currents of order at least `N` contains all summands outside an explicit finite
  window, and so all but finitely many of them.
* `TauCeti.CurrentAlgebra.lieHom_mul_lieHomNormalOrderedMode_sub_mul`: the commutator formula.
* `TauCeti.CurrentAlgebra.map_lieHomNormalOrderedMode`: compatibility with continuous algebra
  morphisms.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §2.2.
* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., §2.3.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra
open LieAlgebra.ofTwoCocycle (centralElement centralElement_mem_center)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm}
  {A : Type*} [Ring A] [Algebra R A]
  (F : ofTwoCocycle (twoCocycleOfBilinear R L Φ hΦ hΦs) →ₗ⁅R⁆ A)

/-- The image of the mode `x ⊗ tᵐ`. -/
local notation "F[" x ", " m "]" =>
  F (ofProd (twoCocycleOfBilinear R L Φ hΦ hΦs) (HahnSeries.single m (1 : R) ⊗ₜ[R] x, 0))

/-- The image of the central element. -/
local notation "κ" => F (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs))

/-- The image of the mode `x ⊗ tᵐ`, as a linear map in `x`. -/
local notation "Fₗ[" m "]" =>
  LieHom.toLinearMap F ∘ₗ
    LinearEquiv.toLinearMap (ofProdLinearEquiv (twoCocycleOfBilinear R L Φ hΦ hΦs)) ∘ₗ
      LinearMap.inl R _ _ ∘ₗ TensorProduct.mk R _ L (HahnSeries.single m (1 : R))

/-! ### The summands -/

/-- The summand of index `m` of `:x y:_n`, normally ordered at the cut `p`: it is `xₘ y_{n-m}` if
`m < p` and `y_{n-m} xₘ` if `p ≤ m`, where `xₘ` is the image of the mode `x ⊗ tᵐ` under `F`. -/
def lieHomNormalOrderedSummand (p n m : ℤ) : L →ₗ[R] L →ₗ[R] A :=
  if m < p then (LinearMap.mul R A).compl₁₂ Fₗ[m] Fₗ[n - m]
  else (LinearMap.mul R A).flip.compl₁₂ Fₗ[m] Fₗ[n - m]

/-- The normally ordered summand is `xₘ y_{n-m}` below the cut and `y_{n-m} xₘ` at or above it. -/
theorem lieHomNormalOrderedSummand_apply (p n m : ℤ) (x y : L) :
    lieHomNormalOrderedSummand F p n m x y =
      if m < p then F[x, m] * F[y, n - m] else F[y, n - m] * F[x, m] := by
  rw [lieHomNormalOrderedSummand]
  split_ifs <;> simp

/-- An algebra morphism carries the normally ordered summands to those of the composite. -/
theorem map_lieHomNormalOrderedSummand {B : Type*} [Ring B] [Algebra R B] (ψ : A →ₐ[R] B)
    (p n m : ℤ) (x y : L) :
    ψ (lieHomNormalOrderedSummand F p n m x y) =
      lieHomNormalOrderedSummand (ψ.toLieHom.comp F) p n m x y := by
  simp only [lieHomNormalOrderedSummand_apply, apply_ite ψ, map_mul, LieHom.comp_apply,
    AlgHom.toLieHom_apply]

/-- **A left ideal containing the currents of order at least `N` contains almost all summands.**
For large `m` the right factor `xₘ` has order at least `N`, and for small `m` the right factor
`y_{n-m}` does. -/
theorem lieHomNormalOrderedSummand_mem {I : Submodule A A} {p n m N : ℤ}
    (hI : ∀ u ∈ orderSubmodule R L N, F (ofProd _ (u, 0)) ∈ I)
    (h : m ∉ Finset.Ico (min (n + 1 - N) p) (max N p)) (x y : L) :
    lieHomNormalOrderedSummand F p n m x y ∈ I := by
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at h
  rw [lieHomNormalOrderedSummand_apply]
  split_ifs with hm
  · exact I.smul_mem _ (hI _ (single_tmul_mem_orderSubmodule R L (by omega) 1 y))
  · exact I.smul_mem _ (hI _ (single_tmul_mem_orderSubmodule R L (by omega) 1 x))

/-- A left ideal containing the currents of order at least `N` contains all but finitely many of the
summands of `:x y:_n`, ordered at any cut. -/
theorem eventually_cofinite_lieHomNormalOrderedSummand_mem {I : Submodule A A} {N : ℤ}
    (hI : ∀ u ∈ orderSubmodule R L N, F (ofProd _ (u, 0)) ∈ I) (p n : ℤ) (x y : L) :
    ∀ᶠ m in Filter.cofinite, lieHomNormalOrderedSummand F p n m x y ∈ I :=
  (Finset.Ico (min (n + 1 - N) p) (max N p)).eventually_cofinite_notMem.mono fun _ hm ↦
    lieHomNormalOrderedSummand_mem F hI hm x y

/-- The summands at the cut `p` differ from those at the cut `0` by the commutator
`[xₘ, y_{n-m}]` when `0 ≤ m < p`, and by its negative when `p ≤ m < 0`. -/
theorem lieHomNormalOrderedSummand_eq_add_sub (p n m : ℤ) (x y : L) :
    lieHomNormalOrderedSummand F p n m x y =
      lieHomNormalOrderedSummand F 0 n m x y +
        (if m ∈ Finset.Ico 0 p then F[x, m] * F[y, n - m] - F[y, n - m] * F[x, m] else 0) -
        (if m ∈ Finset.Ico p 0 then F[x, m] * F[y, n - m] - F[y, n - m] * F[x, m] else 0) := by
  simp only [lieHomNormalOrderedSummand_apply, Finset.mem_Ico]
  split_ifs <;> first | omega | abel

/-- The commutator of `z_k` with the summand of index `m` of `:x y:_n` is the summand of index
`m + k` of `:⁅z, x⁆ y:_{n+k}` ordered at the cut `k`, plus the summand of index `m` of
`:x ⁅z, y⁆:_{n+k}`, plus the two central terms of the commutators `[z_k, xₘ]` and
`[z_k, y_{n-m}]`. -/
private theorem lieHom_mul_lieHomNormalOrderedSummand_sub_mul (z x y : L) (k n m : ℤ) :
    F[z, k] * lieHomNormalOrderedSummand F 0 n m x y -
        lieHomNormalOrderedSummand F 0 n m x y * F[z, k] =
      lieHomNormalOrderedSummand F k (n + k) (m + k) ⁅z, x⁆ y +
        lieHomNormalOrderedSummand F 0 (n + k) m x ⁅z, y⁆ +
        (if k + m = 0 then m * Φ z x else 0) • (κ * F[y, n - m]) +
        (if k + (n - m) = 0 then (n - m : ℤ) * Φ z y else 0) • (κ * F[x, m]) := by
  have hy : n + k - (m + k) = n - m := by ring
  have hx : k + m = m + k := add_comm k m
  have hz : k + (n - m) = n + k - m := by ring
  have hm : m + k < k ↔ m < 0 := by omega
  have hκ (u : ofTwoCocycle (twoCocycleOfBilinear R L Φ hΦ hΦs)) : F u * κ = κ * F u := by
    rw [← sub_eq_zero, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
      (LieModule.mem_maxTrivSubmodule R _ _ _).1 (centralElement_mem_center _) u, map_zero]
  have hL (u v w : A) : u * (v * w) - v * w * u = (u * v - v * u) * w + v * (u * w - w * u) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  simp only [lieHomNormalOrderedSummand_apply, hy, hm]
  by_cases h : m < 0 <;> simp only [h, ↓reduceIte] <;>
  · rw [hL, lieHom_single_tmul_mul_sub_mul, lieHom_single_tmul_mul_sub_mul, hx, hz]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hκ]
    abel

/-! ### The modes -/

section Topology

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  (hF : ∀ (n : ℤ) (x y : L), Summable fun m ↦ lieHomNormalOrderedSummand F 0 n m x y)

/-- **The normally ordered modes** `:x y:_n = ∑_{m < 0} xₘ y_{n-m} + ∑_{m ≥ 0} y_{n-m} xₘ` in a
topological algebra in which these sums converge, where `xₘ` is the image of the mode `x ⊗ tᵐ` under
the morphism `F` from the central extension. The mode is bilinear in `x` and `y`. -/
def lieHomNormalOrderedMode (n : ℤ) : L →ₗ[R] L →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ ∑' m, lieHomNormalOrderedSummand F 0 n m x y)
    (fun x x' y ↦ by
      simp only [map_add, LinearMap.add_apply]
      exact (hF n x y).tsum_add (hF n x' y))
    (fun r x y ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      simp only [Algebra.smul_def]
      exact (hF n x y).tsum_mul_left _)
    (fun x y y' ↦ by
      simp only [map_add]
      exact (hF n x y).tsum_add (hF n x y'))
    (fun r x y ↦ by
      simp only [map_smul]
      simp only [Algebra.smul_def]
      exact (hF n x y).tsum_mul_left _)

/-- The mode `:x y:_n` is the sum of its summands ordered at the cut `0`. -/
theorem lieHomNormalOrderedMode_apply (n : ℤ) (x y : L) :
    lieHomNormalOrderedMode F hF n x y = ∑' m, lieHomNormalOrderedSummand F 0 n m x y :=
  LinearMap.mk₂_apply ..

/-- The mode `:x y:_n` is the sum of its summands ordered at the cut `0`. -/
theorem hasSum_lieHomNormalOrderedMode (n : ℤ) (x y : L) :
    HasSum (fun m ↦ lieHomNormalOrderedSummand F 0 n m x y)
      (lieHomNormalOrderedMode F hF n x y) := by
  rw [lieHomNormalOrderedMode_apply]
  exact (hF n x y).hasSum

/-- **The modes of large degree are small.** Let `I` be a closed left ideal which contains the
currents of order at least `N`. For `n ≥ 2 N - 1` it contains the mode `:x y:_n`. -/
theorem lieHomNormalOrderedMode_mem {I : Submodule A A} (hIc : IsClosed (I : Set A)) {N : ℕ}
    (hI : ∀ u ∈ orderSubmodule R L N, F (ofProd _ (u, 0)) ∈ I) {n : ℤ} (hn : 2 * (N : ℤ) - 1 ≤ n)
    (x y : L) : lieHomNormalOrderedMode F hF n x y ∈ I := by
  refine (hasSum_lieHomNormalOrderedMode F hF n x y).mem hIc fun m ↦ ?_
  by_cases hm : m ∈ Finset.Ico (min (n + 1 - N) 0) (max (N : ℤ) 0)
  · rw [Finset.mem_Ico] at hm
    have hcur {k : ℤ} (hk : (N : ℤ) ≤ k) (z : L) : F[z, k] ∈ I :=
      hI _ (single_tmul_mem_orderSubmodule R L hk 1 z)
    -- both `y_{n-m}` and the commutator `[xₘ, y_{n-m}]`, a current of order `n`, have order at
    -- least `N`; the central term of the commutator is absent since `n ≠ 0`
    rw [lieHomNormalOrderedSummand_apply, ite_eq_right (by omega),
      ← sub_sub_cancel (F[x, m] * F[y, n - m]) (F[y, n - m] * F[x, m]),
      lieHom_single_tmul_mul_sub_mul, ite_eq_right (by omega), zero_smul, add_zero]
    exact sub_mem (I.smul_mem _ (hcur (by omega) y)) (hcur (by omega) _)
  · exact lieHomNormalOrderedSummand_mem F hI hm x y

/-- **Moving the cut of the normal ordering.** The summands of `:x y:_n` ordered at the cut `p`
converge to `:x y:_n` plus the commutators `[xₘ, y_{n-m}]` for `0 ≤ m < p`, minus those for
`p ≤ m < 0`. -/
theorem hasSum_lieHomNormalOrderedSummand (p n : ℤ) (x y : L) :
    HasSum (fun m ↦ lieHomNormalOrderedSummand F p n m x y)
      (lieHomNormalOrderedMode F hF n x y +
        (∑ m ∈ Finset.Ico 0 p, (F[x, m] * F[y, n - m] - F[y, n - m] * F[x, m]) -
          ∑ m ∈ Finset.Ico p 0, (F[x, m] * F[y, n - m] - F[y, n - m] * F[x, m]))) := by
  simp only [lieHomNormalOrderedSummand_eq_add_sub F p, ← add_sub_assoc]
  exact ((hasSum_lieHomNormalOrderedMode F hF n x y).add
    (hasSum_map_ite_mem (AddMonoidHom.id A) _ _)).sub (hasSum_map_ite_mem (AddMonoidHom.id A) _ _)

/-- A continuous algebra morphism `ψ` carries the normally ordered modes of `F` to those of the
composite `F' = ψ ∘ F`. -/
theorem map_lieHomNormalOrderedMode {B : Type*} [Ring B] [Algebra R B] [TopologicalSpace B]
    [IsTopologicalRing B] [T2Space B] (ψ : A →ₐ[R] B) (hψ : Continuous ψ)
    {F' : ofTwoCocycle (twoCocycleOfBilinear R L Φ hΦ hΦs) →ₗ⁅R⁆ B} (hψF : ∀ u, ψ (F u) = F' u)
    (hF' : ∀ (n : ℤ) (x y : L), Summable fun m ↦ lieHomNormalOrderedSummand F' 0 n m x y)
    (n : ℤ) (x y : L) :
    ψ (lieHomNormalOrderedMode F hF n x y) = lieHomNormalOrderedMode F' hF' n x y := by
  obtain rfl : ψ.toLieHom.comp F = F' := LieHom.ext hψF
  simp only [lieHomNormalOrderedMode_apply, ← map_lieHomNormalOrderedSummand]
  exact (hF n x y).map_tsum ψ hψ

/-- **The commutator of a current with a normally ordered mode.** For the images `z_k` and `κ` of
the mode `z ⊗ tᵏ` and of the central element `K`,

`[z_k, :x y:_n] = :⁅z, x⁆ y:_{n+k} + :x ⁅z, y⁆:_{n+k} + k ⁅⁅z, x⁆, y⁆_{n+k}
  - k Φ(z, x) κ y_{n+k} - k Φ(z, y) κ x_{n+k} - δ_{n+k, 0} (k (k - 1) / 2) Φ(⁅z, x⁆, y) κ`,

where `k (k - 1) / 2` is computed in `ℤ` before casting to `R`. -/
theorem lieHom_mul_lieHomNormalOrderedMode_sub_mul (z x y : L) (k n : ℤ) :
    F[z, k] * lieHomNormalOrderedMode F hF n x y - lieHomNormalOrderedMode F hF n x y * F[z, k] =
      lieHomNormalOrderedMode F hF (n + k) ⁅z, x⁆ y +
        lieHomNormalOrderedMode F hF (n + k) x ⁅z, y⁆ +
        (k : R) • F[⁅⁅z, x⁆, y⁆, n + k] -
        (k * Φ z x) • (κ * F[y, n + k]) - (k * Φ z y) • (κ * F[x, n + k]) -
        (if n + k = 0 then (k * (k - 1) / 2 : ℤ) * Φ ⁅z, x⁆ y else 0) • κ := by
  -- The commutator is the sum of the commutators of `z_k` with the summands of `:x y:_n`.
  have h₁ := ((hasSum_lieHomNormalOrderedMode F hF n x y).mul_left F[z, k]).sub
    ((hasSum_lieHomNormalOrderedMode F hF n x y).mul_right F[z, k])
  simp only [lieHom_mul_lieHomNormalOrderedSummand_sub_mul] at h₁
  -- Sum the four families of the commutator formula for the summands separately.
  have hA := (Equiv.addRight k).hasSum_iff.2
    (hasSum_lieHomNormalOrderedSummand F hF k (n + k) ⁅z, x⁆ y)
  have hB := hasSum_lieHomNormalOrderedMode F hF (n + k) x ⁅z, y⁆
  have hC : HasSum (fun m ↦ (if k + m = 0 then m * Φ z x else 0) • (κ * F[y, n - m]))
      (-((k * Φ z x) • (κ * F[y, n + k]))) := by
    convert hasSum_single (-k) fun m hm ↦ ?_ using 1
    · rw [ite_eq_left (add_neg_cancel k), sub_neg_eq_add, ← neg_smul]
      push_cast
      rw [neg_mul]
    · simp [show k + m ≠ 0 by omega]
  have hD : HasSum (fun m ↦
      (if k + (n - m) = 0 then (n - m : ℤ) * Φ z y else 0) • (κ * F[x, m]))
      (-((k * Φ z y) • (κ * F[x, n + k]))) := by
    convert hasSum_single (n + k) fun m hm ↦ ?_ using 1
    · rw [ite_eq_left (by ring), ← neg_smul, sub_add_cancel_left]
      push_cast
      rw [neg_mul]
    · simp [show k + (n - m) ≠ 0 by omega]
  -- Moving the cut of the first family from `k` back to `0` produces the remaining terms.
  rw [h₁.unique (((hA.add hB).add hC).add hD), sum_Ico_sub_sum_Ico_lieHom_mul_sub_mul]
  abel

end Topology

end TauCeti.CurrentAlgebra
