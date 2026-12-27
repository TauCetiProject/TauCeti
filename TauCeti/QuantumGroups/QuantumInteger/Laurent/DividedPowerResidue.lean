/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
public import Mathlib.Algebra.Module.LinearMap.End

import TauCeti.Algebra.Ring.Parity
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Shift
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde

/-!
# Families killed by the large divided powers of a lowering operator

Let `F₀, F₁, F₂, …` be operators on a `ℤ[v, v⁻¹]`-module `N` that multiply like divided powers,
`Fᵢ Fⱼ = [i + j choose i] F_(i+j)`. Let `w` be an integer and `(g_n)` a family in `N`, `n ∈ ℤ`, with
`g_n = 0` for `n ≥ M`. In rank one, a vector `g` of weight `w` of a module induced from the Borel
subalgebra is such a family, and the divided power `F^(r)` sends it to the family

`(F^(r) g)_(c+r) = ∑_{s ≤ r} [w + c choose r - s] F_s g_(c+s)`.

This file proves that `F^(r) g = 0` for all large `r` if and only if the conditions

`∑_s (-1)^s v^(s (-w-c-1)) F_s g_(c+s) = 0`, one for each integer `c < -w`,

hold. Each sum is finite, and it is zero for `c ≥ M`. The conditions are linear in `g`, and their
left-hand sides, the residues of `g`, are defined for every `g`. So the vectors killed by the large
divided powers are the kernel of a map between functors that are exact in `N`.

Let `Q` be a `ℤ[v, v⁻¹]`-module and let `x₀, x₁, …` be linear maps from `Q` to `N` with
`F_s x_n = [n choose s] x_(n-s)`, as in the module induced from a character of the torus to the
Borel subalgebra, with coefficients in `Q`. Then the residues can be prescribed: every choice of
elements of the images of the `x_(c-c₀)`, `c₀ ≤ c < -w`, is the family of residues of a family
`(g_n)` with `g_n` in the image of `x_(n-c₀)`. For `Q = ℤ[v, v⁻¹]` the `x_n` are elements of `N`,
and their images consist of the multiples of these elements.

For an algebra `R` over `ℤ[v, v⁻¹]`, the results apply to every `R`-module `N`, with `Q = R` in the
last statement. So they hold at every specialization of `v`.

## Main definitions

* `TauCeti.dividedPowerComponent`: the elements `(F^(r) g)_(c+r)`.
* `TauCeti.loweringResidue`: the residues of `g`.

## Main results

* `LinearMap.map_dividedPowerComponent`, `LinearMap.map_loweringResidue`: both are natural in `N`.
* `TauCeti.loweringResidue_eq_of_le`: the residue does not depend on the bound `M`.
* `TauCeti.dividedPowerComponent_eq_sum_loweringResidue`: `F^(r) g` for large `r` in terms of the
  residues.
* `TauCeti.forall_loweringResidue_eq_zero_iff`: `F^(r) g = 0` for all large `r` if and only if the
  residues are zero for `c < -w`.
* `TauCeti.exists_loweringResidue_eq`: the residues can be prescribed.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

variable {N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]

/-- The component at `c + r` of `F^(r) g`, for a family `g` of weight `w`:
`∑_{s ≤ r} [w + c choose r - s] F_s g_(c+s)`. -/
noncomputable def dividedPowerComponent (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w c : ℤ)
    (r : ℕ) : N :=
  ∑ s ∈ range (r + 1), signedLaurentQuantumBinomial (w + c) (r - s) • F s (g (c + s))

/-- The sum `∑_s (-1)^s v^(s (-w-c-1)) F_s g_(c+s)` over `s < M - c`. If `g_n = 0` for `n ≥ M`, the
other terms are `0`. -/
noncomputable def loweringResidue (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w M c : ℤ) : N :=
  ∑ s ∈ range (M - c).toNat, ((-1) ^ s * T (s * (-w - c - 1)) : ℤ[T;T⁻¹]) • F s (g (c + s))

theorem dividedPowerComponent_def (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w c : ℤ) (r : ℕ) :
    dividedPowerComponent F g w c r =
      ∑ s ∈ range (r + 1), signedLaurentQuantumBinomial (w + c) (r - s) • F s (g (c + s)) := (rfl)

theorem loweringResidue_def (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w M c : ℤ) :
    loweringResidue F g w M c = ∑ s ∈ range (M - c).toNat,
      ((-1) ^ s * T (s * (-w - c - 1)) : ℤ[T;T⁻¹]) • F s (g (c + s)) := (rfl)

/-! ### Linearity, naturality and the bound -/

@[simp]
theorem dividedPowerComponent_zero (F : ℕ → Module.End ℤ[T;T⁻¹] N) (w c : ℤ) (r : ℕ) :
    dividedPowerComponent F 0 w c r = 0 := by
  simp [dividedPowerComponent_def]

theorem dividedPowerComponent_add (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g h : ℤ → N) (w c : ℤ) (r : ℕ) :
    dividedPowerComponent F (g + h) w c r =
      dividedPowerComponent F g w c r + dividedPowerComponent F h w c r := by
  simp [dividedPowerComponent_def, sum_add_distrib]

theorem dividedPowerComponent_smul (F : ℕ → Module.End ℤ[T;T⁻¹] N) (a : ℤ[T;T⁻¹]) (g : ℤ → N)
    (w c : ℤ) (r : ℕ) :
    dividedPowerComponent F (a • g) w c r = a • dividedPowerComponent F g w c r := by
  simp only [dividedPowerComponent_def, Pi.smul_apply, map_smul, smul_sum]
  exact sum_congr rfl fun s _ => smul_comm _ _ _

@[simp]
theorem loweringResidue_zero (F : ℕ → Module.End ℤ[T;T⁻¹] N) (w M c : ℤ) :
    loweringResidue F 0 w M c = 0 := by
  simp [loweringResidue_def]

theorem loweringResidue_add (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g h : ℤ → N) (w M c : ℤ) :
    loweringResidue F (g + h) w M c = loweringResidue F g w M c + loweringResidue F h w M c := by
  simp only [loweringResidue_def, Pi.add_apply, map_add, smul_add, sum_add_distrib]

theorem loweringResidue_smul (F : ℕ → Module.End ℤ[T;T⁻¹] N) (a : ℤ[T;T⁻¹]) (g : ℤ → N)
    (w M c : ℤ) : loweringResidue F (a • g) w M c = a • loweringResidue F g w M c := by
  simp only [loweringResidue_def, Pi.smul_apply, map_smul, smul_sum]
  exact sum_congr rfl fun s _ => smul_comm _ _ _

section Map

variable {N' : Type*} [AddCommGroup N'] [Module ℤ[T;T⁻¹] N'] {F : ℕ → Module.End ℤ[T;T⁻¹] N}
  {F' : ℕ → Module.End ℤ[T;T⁻¹] N'} (f : N →ₗ[ℤ[T;T⁻¹]] N') (hf : ∀ s y, f (F s y) = F' s (f y))
include hf

/-- The components of `F^(r) g` are natural: a linear map that commutes with the operators sends
those of `g` to those of its image. -/
theorem _root_.LinearMap.map_dividedPowerComponent (g : ℤ → N) (w c : ℤ) (r : ℕ) :
    f (dividedPowerComponent F g w c r) = dividedPowerComponent F' (fun n => f (g n)) w c r := by
  simp only [dividedPowerComponent_def, map_sum, map_smul, hf]

/-- The residues are natural: a linear map that commutes with the operators sends the residues of
`g` to those of its image. -/
theorem _root_.LinearMap.map_loweringResidue (g : ℤ → N) (w M c : ℤ) :
    f (loweringResidue F g w M c) = loweringResidue F' (fun n => f (g n)) w M c := by
  simp only [loweringResidue_def, map_sum, map_smul, hf]

end Map

/-- The residue at `c ≥ M` is `0`. -/
theorem loweringResidue_eq_zero_of_le (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w : ℤ) {M c : ℤ}
    (h : M ≤ c) : loweringResidue F g w M c = 0 := by
  rw [loweringResidue_def, Int.toNat_of_nonpos (by omega), sum_range_zero]

/-- The residue does not depend on the bound: if `g_n = 0` for `n ≥ M`, then every larger bound
gives the same residue. -/
theorem loweringResidue_eq_of_le (F : ℕ → Module.End ℤ[T;T⁻¹] N) {g : ℤ → N} (w : ℤ) {M M' : ℤ}
    (hg : ∀ n, M ≤ n → g n = 0) (h : M ≤ M') (c : ℤ) :
    loweringResidue F g w M' c = loweringResidue F g w M c := by
  rw [loweringResidue_def, loweringResidue_def]
  exact eventually_constant_sum (fun s hs => by rw [hg _ (by omega), map_zero, smul_zero])
    (Int.toNat_le_toNat (by omega))

/-! ### The families killed by almost all divided powers -/

section Kernel

variable {F : ℕ → Module.End ℤ[T;T⁻¹] N} {g : ℤ → N} {w M : ℤ}

/-- The components of `F^(r) g` at `c + r` with `c ≥ -w` are `0` for large `r`. -/
theorem dividedPowerComponent_eq_zero (hg : ∀ n, M ≤ n → g n = 0) {c : ℤ} (hc : 0 ≤ w + c) {r : ℕ}
    (hr : M + w ≤ r) : dividedPowerComponent F g w c r = 0 := by
  rw [dividedPowerComponent_def]
  refine sum_eq_zero fun s hs => ?_
  have hs := mem_range.mp hs
  rcases le_or_gt M (c + s) with h | h
  · rw [hg _ h, map_zero, smul_zero]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hc
    rw [hn, signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_eq_zero_of_lt (by omega),
      zero_smul]

/-- The component of `F^(r) g` at `c + r` with `c = -w-a-1`, as a sum over an arbitrary range that
contains all the nonzero terms. -/
private theorem dividedPowerComponent_eq_sum (hg : ∀ n, M ≤ n → g n = 0) {a r L : ℕ}
    (hr : M + w ≤ r) (hL : M ≤ -w - a - 1 + L) :
    dividedPowerComponent F g w (-w - a - 1) r = (-1 : ℤ[T;T⁻¹]) ^ r • ∑ s ∈ range L,
      ((-1) ^ s * signedLaurentQuantumBinomial ((a + r : ℕ) - s) a) •
        F s (g (-w - a - 1 + s)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = -w - a - 1 := ⟨_, rfl⟩
  rw [← hc] at hL ⊢
  -- `[-(a+1) choose r-s] = (-1)^(r-s) [a+r-s choose a]` for `s ≤ r`, and the right-hand side is
  -- `0` for `r < s ≤ a + r`.
  have h (s : ℕ) (hs : L ≤ s) :
      ((-1) ^ s * signedLaurentQuantumBinomial ((a + r : ℕ) - s) a) • F s (g (c + s)) = 0 := by
    rw [hg _ (by omega), map_zero, smul_zero]
  have h' (s : ℕ) (hs : r + 1 ≤ s) :
      ((-1) ^ s * signedLaurentQuantumBinomial ((a + r : ℕ) - s) a) • F s (g (c + s)) = 0 := by
    rcases le_or_gt M (c + s) with h1 | h1
    · rw [hg _ h1, map_zero, smul_zero]
    · rw [show ((a + r : ℕ) - s : ℤ) = (a + r - s : ℕ) by omega,
        signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_eq_zero_of_lt (by omega),
        mul_zero, zero_smul]
  rw [← eventually_constant_sum h (le_max_left L (r + 1)),
    eventually_constant_sum h' (le_max_right L (r + 1)), dividedPowerComponent_def, smul_sum]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hs))
  rw [show w + c = -((a : ℤ) + 1) by omega, signedLaurentQuantumBinomial_neg_succ, smul_smul,
    Nat.add_sub_cancel_left, show ((a + (s + t) : ℕ) - s : ℤ) = (a + t : ℕ) by push_cast; ring,
    signedLaurentQuantumBinomial_natCast, ← laurentQuantumBinomial_symm (Nat.le_add_left t a),
    Nat.add_sub_cancel]
  congr 1
  rw [pow_add]
  linear_combination (-(-1) ^ t * laurentQuantumBinomial (a + t) a : ℤ[T;T⁻¹]) *
    neg_one_pow_mul_neg_one_pow (α := ℤ[T;T⁻¹]) s

variable (hF : ∀ i j, F i * F j = laurentQuantumBinomial (i + j) i • F (i + j))

include hF

/-- `∑_s (-1)^s v^(s (-w-c-i-1)) [s choose i] F_s g_(c+s)` is `Fᵢ` of a residue, up to a unit. -/
private theorem sum_laurentQuantumBinomial_smul (hg : ∀ n, M ≤ n → g n = 0) {c : ℤ} {i L : ℕ}
    (hL : M ≤ c + L) :
    ∑ s ∈ range L, ((-1) ^ s * T (s * (-w - (c + i) - 1)) * laurentQuantumBinomial s i :
        ℤ[T;T⁻¹]) • F s (g (c + s)) =
      ((-1) ^ i * T (i * (-w - (c + i) - 1)) : ℤ[T;T⁻¹]) •
        F i (loweringResidue F g w M (c + i)) := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = -w - (c + i) - 1 := ⟨_, rfl⟩
  rw [← he]
  have h0 (s : ℕ) (hs : M ≤ c + s) :
      ((-1) ^ s * T (s * e) * laurentQuantumBinomial s i : ℤ[T;T⁻¹]) • F s (g (c + s)) = 0 := by
    rw [hg _ hs, map_zero, smul_zero]
  rw [← eventually_constant_sum (fun s hs => h0 s (by omega))
      (le_max_left L (i + (M - (c + i)).toNat)),
    eventually_constant_sum (fun s hs => h0 s (by omega))
      (le_max_right L (i + (M - (c + i)).toNat)), sum_range_add, sum_eq_zero fun s hs => ?_,
    zero_add, loweringResidue_def, map_sum, smul_sum]
  · refine sum_congr rfl fun t _ => ?_
    have hFF (y : N) : F i (F t y) = laurentQuantumBinomial (i + t) i • F (i + t) y := by
      rw [← mul_apply_eq_comp, hF, LinearMap.smul_apply]
    rw [map_smul, hFF, smul_smul, smul_smul, ← he,
      show c + i + t = c + (i + t : ℕ) by push_cast; ring,
      show ((i + t : ℕ) * e : ℤ) = i * e + t * e by push_cast; ring, T_add, pow_add]
    congr 1
    ring
  · rw [laurentQuantumBinomial_eq_zero_of_lt (mem_range.mp hs), mul_zero, zero_smul]

/-- For large `r`, `a ≥ 0` and `c = -w-a-1`, the component of `F^(r) g` at `c + r` is
`(-1)^r ∑_{i ≤ a} v^(i (a + r - i + 1)) [a + r - i choose a - i] Fᵢ ρ_(c+i)`, where `ρ` denotes the
residues of `g`. -/
theorem dividedPowerComponent_eq_sum_loweringResidue (hg : ∀ n, M ≤ n → g n = 0) {a r : ℕ}
    (hr : M + w ≤ r) :
    dividedPowerComponent F g w (-w - a - 1) r = (-1 : ℤ[T;T⁻¹]) ^ r • ∑ i ∈ range (a + 1),
      (T (i * (a + r - i + 1)) * laurentQuantumBinomial (a + r - i) (a - i) : ℤ[T;T⁻¹]) •
        F i (loweringResidue F g w M (-w - a - 1 + i)) := by
  have hL : M ≤ -w - a - 1 + (M + w + a + 1).toNat := by omega
  rw [dividedPowerComponent_eq_sum hg hr hL]
  congr 1
  conv_lhs =>
    enter [2, s]
    rw [signedLaurentQuantumBinomial_sub, mul_sum, sum_smul]
  simp only [signedLaurentQuantumBinomial_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have key := congrArg (((-1) ^ i * T (i * ((a + r : ℕ) - a + 1)) *
    laurentQuantumBinomial (a + r - i) (a - i) : ℤ[T;T⁻¹]) • ·)
    (sum_laurentQuantumBinomial_smul (w := w) (i := i) hF hg hL)
  rw [show -w - (-w - a - 1 + i) - 1 = (a - i : ℤ) by ring] at key
  simp only [smul_sum, smul_smul] at key
  refine (sum_congr rfl fun s _ => ?_).trans (key.trans ?_)
  · rw [show ((a + r : ℕ) - i : ℤ) = (a + r - i : ℕ) by omega,
      signedLaurentQuantumBinomial_natCast, T_add]
    congr 1
    ring
  · congr 1
    rw [show (i * (a + r - i + 1) : ℤ) = i * ((a + r : ℕ) - a + 1) + i * (a - i) by
      push_cast; ring, T_add]
    linear_combination (T (i * ((a + r : ℕ) - a + 1)) * T (i * (a - i)) *
      laurentQuantumBinomial (a + r - i) (a - i) : ℤ[T;T⁻¹]) *
        neg_one_pow_mul_neg_one_pow (α := ℤ[T;T⁻¹]) i

/-- `F₀` fixes the residues, which are sums of elements in the images of the `F_s`. -/
private theorem apply_zero_loweringResidue (c : ℤ) :
    F 0 (loweringResidue F g w M c) = loweringResidue F g w M c := by
  rw [loweringResidue_def, map_sum]
  refine sum_congr rfl fun s _ => ?_
  have h := LinearMap.congr_fun (hF 0 s) (g (c + s))
  rw [mul_apply_eq_comp, laurentQuantumBinomial_zero_right, one_smul, zero_add] at h
  rw [map_smul, h]

/-- **The families killed by almost all divided powers.** Let `Fᵢ Fⱼ = [i + j choose i] F_(i+j)`,
and let `g_n = 0` for `n ≥ M`. Then `F^(r) g = 0` for all large `r` if and only if the
residue `∑_s (-1)^s v^(s (-w-c-1)) F_s g_(c+s)` is `0` for every `c < -w`. -/
theorem forall_loweringResidue_eq_zero_iff (hg : ∀ n, M ≤ n → g n = 0) :
    (∀ c, w + c < 0 → loweringResidue F g w M c = 0) ↔
      ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ c, dividedPowerComponent F g w c r = 0 := by
  refine ⟨fun h => ⟨(M + w).toNat, fun r hr c => ?_⟩, fun ⟨r₀, h⟩ => ?_⟩
  · rcases lt_or_ge (w + c) 0 with hc | hc
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, c = -w - a - 1 := ⟨(-w - c - 1).toNat, by omega⟩
      rw [dividedPowerComponent_eq_sum_loweringResidue hF hg (by omega),
        sum_eq_zero fun i hi => ?_, smul_zero]
      have hi := mem_range.mp hi
      rw [h _ (by omega), map_zero, smul_zero]
    · exact dividedPowerComponent_eq_zero hg hc (by omega)
  · have key (a : ℕ) : loweringResidue F g w M (-w - a - 1) = 0 := by
      induction a using Nat.strong_induction_on with
      | _ a ih =>
      refine eq_zero_of_algebraMap_laurentQuantumBinomial_smul_eq_zero (S := ℤ[T;T⁻¹]) a
        (n₀ := a + r₀ + (M + w).toNat) fun n hn => ?_
      rw [Algebra.algebraMap_self_apply]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
      have hr := dividedPowerComponent_eq_sum_loweringResidue hF hg (w := w) (a := a) (r := r)
        (by omega)
      rw [h r (by omega), sum_range_succ', sum_eq_zero fun i hi => ?_, zero_add] at hr
      · have hr := congrArg ((-1 : ℤ[T;T⁻¹]) ^ r • ·) hr
        simpa [smul_smul, ← mul_assoc, ← mul_pow, apply_zero_loweringResidue hF] using hr.symm
      · have hi := mem_range.mp hi
        rw [show -w - a - 1 + (i + 1 : ℕ) = -w - (a - (i + 1) : ℕ) - 1 by omega,
          ih (a - (i + 1)) (by omega), map_zero, smul_zero]
    intro c hc
    rw [show c = -w - (-w - c - 1).toNat - 1 by omega]
    exact key _

end Kernel

/-! ### Prescribed residues -/

section Surjective

variable {Q : Type*} [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] {F : ℕ → Module.End ℤ[T;T⁻¹] N}
  {x : ℕ → Q →ₗ[ℤ[T;T⁻¹]] N}

/-- The residue at `c₀ + k` of the family `g_(c₀+n) = x_n(l_n)`, multiplied by `u^k`, where `u` is
the unit `-v^(-w-(c₀+k)-1)`, is the image under `x_k` of `∑_n u^n [n choose k] l_n`. -/
private theorem pow_smul_loweringResidue_eq_apply
    (hx : ∀ s n q, F s (x n q) = laurentQuantumBinomial n s • x (n - s) q) {w c₀ : ℤ}
    {l : ℕ →₀ Q} {g : ℤ → N} (hg : ∀ n : ℕ, g (c₀ + n) = x n (l n)) {L : ℕ}
    (hL : l.support ⊆ range L) (k : ℕ) :
    (-T (-w - (c₀ + k) - 1) : ℤ[T;T⁻¹]) ^ k • loweringResidue F g w (c₀ + L) (c₀ + k) =
      x k (l.sum fun n q =>
        ((-T (-w - (c₀ + k) - 1)) ^ n * laurentQuantumBinomial n k : ℤ[T;T⁻¹]) • q) := by
  rw [Finsupp.sum_of_support_subset l (hL.trans (range_mono (show L ≤ k + (L - k) by omega))) _
      (fun _ _ => smul_zero _), sum_range_add, sum_eq_zero fun n hn => ?_, zero_add, map_sum,
    loweringResidue_def, show (c₀ + L - (c₀ + k)).toNat = L - k by omega, smul_sum]
  · refine sum_congr rfl fun s _ => ?_
    rw [show c₀ + k + s = c₀ + (k + s : ℕ) by push_cast; ring, hg, hx, Nat.add_sub_cancel,
      map_smul, ← laurentQuantumBinomial_symm (Nat.le_add_left s k), Nat.add_sub_cancel, smul_smul,
      smul_smul]
    congr 1
    rw [pow_add, neg_pow (T _ : ℤ[T;T⁻¹]) s, T_pow]
  · rw [laurentQuantumBinomial_eq_zero_of_lt (mem_range.1 hn), mul_zero, zero_smul]

/-- Let `Q` be a module and `x₀, x₁, …` linear maps `Q → N` with `F_s x_n = [n choose s] x_(n-s)`.
For every family `y_c`, `c₀ ≤ c < -w`, with `y_c` in the image of `x_(c-c₀)`, there are `M` and a
family `g` with residues `y_c`, such that `g_n = 0` unless `max c₀ m ≤ n < M`, and `g_(c₀+n)` is in
the image of `x_n`. -/
theorem exists_loweringResidue_eq
    (hx : ∀ s n q, F s (x n q) = laurentQuantumBinomial n s • x (n - s) q) {w c₀ : ℤ} {y : ℤ → N}
    (hy : ∀ k : ℕ, w + (c₀ + k) < 0 → y (c₀ + k) ∈ LinearMap.range (x k)) (m : ℤ) :
    ∃ (M : ℤ) (g : ℤ → N), (∀ n, M ≤ n → g n = 0) ∧ (∀ n, n < c₀ → g n = 0) ∧
      (∀ n, n < m → g n = 0) ∧ (∀ n : ℕ, g (c₀ + n) ∈ LinearMap.range (x n)) ∧
        ∀ k : ℕ, w + (c₀ + k) < 0 → loweringResidue F g w M (c₀ + k) = y (c₀ + k) := by
  have hy' (k : ℕ) : ∃ a : Q, w + (c₀ + k) < 0 → x k a = y (c₀ + k) := by
    by_cases hk : w + (c₀ + k) < 0
    · obtain ⟨a, ha⟩ := LinearMap.mem_range.1 (hy k hk)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose a ha using hy'
  let u (k : ℕ) : ℤ[T;T⁻¹] := -T (-w - (c₀ + k) - 1)
  have hu (k : ℕ) : IsUnit (u k) := (isUnit_T _).neg
  obtain ⟨l, hm, hl⟩ := exists_finsupp_sum_laurentQuantumBinomial_smul_eq (M := (-w - c₀).toNat)
    (m - c₀).toNat (fun k _ => hu k) fun k => u k ^ k • a k
  obtain ⟨L, hL⟩ := l.support.exists_nat_subset_range
  let g (n : ℤ) : N := if c₀ ≤ n then x (n - c₀).toNat (l (n - c₀).toNat) else 0
  have hg (n : ℕ) : g (c₀ + n) = x n (l n) := by simp [g]
  have hg0 (n : ℤ) (h : c₀ ≤ n → l (n - c₀).toNat = 0) : g n = 0 := by
    by_cases hn : c₀ ≤ n
    · simp [g, h hn]
    · exact ite_eq_right hn
  refine ⟨c₀ + L, g, fun n hn => hg0 n fun _ =>
      Finsupp.notMem_support_iff.1 fun h => absurd (mem_range.1 (hL h)) (by omega),
    fun n hn => hg0 n fun h => absurd h (by omega), fun n hn => hg0 n fun _ => hm _ (by omega),
    fun n => ?_, fun k hk => ?_⟩
  · rw [hg]
    exact LinearMap.mem_range_self _ _
  · refine ((hu k).pow k).smul_left_cancel.1 ?_
    rw [pow_smul_loweringResidue_eq_apply hx hg hL, ← ha k hk, ← map_smul, ← hl k (by omega)]
    simp only [u, Algebra.algebraMap_self_apply]

end Surjective

end TauCeti
