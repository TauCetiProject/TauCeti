/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Complex.PolynomialBranch.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.PolynomialBranch.Average
import TauCeti.Analysis.Complex.PowSubstitution
import TauCeti.RingTheory.RootsOfUnity.Averaging

/-!
# A common correction for branches of different orders with the same tangent

Let `z ↦ (z ^ k i, F i z)`, for `i` in a finite type, be branches in `ℂ × W` whose second component
is `o(‖z‖ ^ k i)` to first order, so that all are tangent to `ℂ × 0`. Let `K` be a common multiple
of the orders, and assume that for all `i`, `j` and all `K`-th roots of unity `ζ` the difference
`F i ((ζ z) ^ (K / k i)) - F j (z ^ (K / k j))` vanishes near `0` or has a nonzero leading monomial:
after the substitutions which give all branches the order `K`, this compares every rotation of every
branch with every branch, itself included. Under this hypothesis, this file constructs one `C¹`
function `h (x, w)` near `0 × W`, with vanishing derivative at the origin, such that
`F i z - h (z ^ k i, F i z)` is a polynomial in `z` for all `i`
(`TauCeti.exists_contDiffOn_apply_eq_sub_sum`). The function `h` is supported in an arbitrarily thin
cone around `ℂ × 0`, so that such corrections can be combined for different tangent lines.

The branches are first given the same order `K`: the substitutions `z ↦ (ζ z) ^ (K / k i)` turn
them into the family
`z ↦ (z ^ K, F i ((ζ z) ^ (K / k i)))`, indexed by `i` and the `K`-th roots of unity `ζ`, which the
rotations permute. The correction `G` of `TauCeti.exists_isC1LittleOPowProd_apply_eq_sub_sum` for
this family is invariant under the rotations and descends through `z ↦ z ^ K`. The polynomial which
it leaves for the branch `i` is invariant under the rotations of order `K / k i`, so it is a
polynomial in `z ^ (K / k i)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix E.
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. **141** (1995), 35–85.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ### The family of rotated branches of the same order -/

variable {ι : Type*} {K : ℕ} {k : ι → ℕ} {F : ι → ℂ → W}

/-- The exponent `K / m` of the substitution which gives a branch of order `m ∣ K` the order `K` is
nonzero. -/
private theorem div_ne_zero_of_dvd {m : ℕ} (hK : K ≠ 0) (hm : m ∣ K) : K / m ≠ 0 :=
  fun h ↦ hK (by rw [← Nat.div_mul_cancel hm, h, zero_mul])

/-- The correction on the `z`-plane, for all branches and all their rotations at once. -/
private theorem exists_isC1LittleOPowProd_apply_pow [FiniteDimensional ℂ W] [Finite ι] [NeZero K]
    (hk : ∀ i, k i ∣ K) (hF : ∀ i, IsC1LittleOPow (F i) (k i))
    (hlead : ∀ i j (ζ : ℂ), ζ ^ K = 1 → HasLeadingMonomialOrEventuallyEqZero
      fun z ↦ F i ((ζ * z) ^ (K / k i)) - F j (z ^ (K / k j))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G : ℂ × W → W) (N : ℕ) (c : ι → ℕ → W), IsC1LittleOPowProd K G ∧
      (∀ z w, ∀ ζ : rootsOfUnity K ℂ, G (ζ • z, w) = G (z, w)) ∧
      (∀ᶠ z in 𝓝 0, ∀ w, G (z, w) ≠ 0 → ‖w‖ ≤ δ * ‖z‖ ^ K) ∧
      ∀ i, ∀ᶠ z in 𝓝 0, G (z, F i (z ^ (K / k i))) =
        F i (z ^ (K / k i)) - ∑ m ∈ Finset.Ioc K N, z ^ m • c i m := by
  have hq (i : ι) : K / k i ≠ 0 := div_ne_zero_of_dvd (NeZero.ne K) (hk i)
  let f : ι × rootsOfUnity K ℂ → ℂ → W := fun x z ↦ F x.1 ((((x.2 : ℂˣ) : ℂ) * z) ^ (K / k x.1))
  have hf (x : ι × rootsOfUnity K ℂ) : IsC1LittleOPow (f x) K := by
    have h := (hF x.1).comp_pow (hq x.1) ((x.2 : ℂˣ) : ℂ)
    rwa [Nat.div_mul_cancel (hk x.1)] at h
  have hf' (x y : ι × rootsOfUnity K ℂ) :
      HasLeadingMonomialOrEventuallyEqZero fun z ↦ f x z - f y z := by
    have hζ : (((x.2 * y.2⁻¹ : rootsOfUnity K ℂ) : ℂˣ) : ℂ) ^ K = 1 :=
      (mem_rootsOfUnity' K _).1 (x.2 * y.2⁻¹).property
    simpa [f, ← mul_assoc] using (hlead x.1 y.1 _ hζ).comp_const_mul (y.2 : ℂˣ).ne_zero
  have hrot (ζ : rootsOfUnity K ℂ) :
      ∃ σ : Equiv.Perm (ι × rootsOfUnity K ℂ), ∀ x z, f (σ x) z = f x (ζ • z) := by
    refine ⟨(Equiv.refl ι).prodCongr (Equiv.mulRight ζ), fun x z ↦ ?_⟩
    simp [f, Subgroup.smul_def, Units.smul_def, mul_assoc]
  obtain ⟨G, N, c, hG, hinv, hcone, hbr⟩ :=
    exists_isC1LittleOPowProd_apply_eq_sub_sum hf hf' hrot hδ
  refine ⟨G, N, fun i ↦ c (i, 1), hG, hinv, hcone, fun i ↦ ?_⟩
  simpa [f] using hbr (i, 1)

/-! ### Descent -/

/-- The polynomial which a rotation-invariant correction `G` leaves along a branch `f` of order
`m ∣ K`, after the substitution `z ↦ z ^ (K / m)`, is invariant under the rotations of order
`K / m`, so it is a polynomial in `z ^ (K / m)`. -/
private theorem exists_sum_Ioc_pow_smul_eq {G : ℂ × W → W} {f : ℂ → W} {m N : ℕ} {c : ℕ → W}
    (hK : K ≠ 0) (hm : m ∣ K) (hinv : ∀ z w, ∀ ζ : rootsOfUnity K ℂ, G (ζ • z, w) = G (z, w))
    (hbr : ∀ᶠ z in 𝓝 0, G (z, f (z ^ (K / m))) =
      f (z ^ (K / m)) - ∑ n ∈ Finset.Ioc K N, z ^ n • c n) :
    ∃ c' : ℕ → W, ∀ᶠ z : ℂ in 𝓝 0, ∑ n ∈ Finset.Ioc K N, z ^ n • c n =
      ∑ l ∈ Finset.Ioc m N, (z ^ (K / m)) ^ l • c' l := by
  have hKm : K / m * m = K := Nat.div_mul_cancel hm
  have hq := div_ne_zero_of_dvd hK hm
  have : NeZero K := ⟨hK⟩
  have : NeZero (K / m) := ⟨hq⟩
  have hη := Complex.isPrimitiveRoot_exp (K / m) hq
  set η := Complex.exp (2 * Real.pi * Complex.I / (K / m : ℕ))
  have hrot : ∀ᶠ z : ℂ in 𝓝 0, ∀ t ∈ Finset.range (K / m),
      ∑ n ∈ Finset.Ioc K N, (η ^ t * z) ^ n • c n = ∑ n ∈ Finset.Ioc K N, z ^ n • c n := by
    refine (Finset.eventually_all _).2 fun t _ ↦ ?_
    have hζ : (η ^ t) ^ (K / m) = 1 := by rw [pow_right_comm, hη.pow_eq_one, one_pow]
    have hζK : (η ^ t) ^ K = 1 := by rw [← hKm, pow_mul, hζ, one_pow]
    have ht : Tendsto (fun z : ℂ ↦ η ^ t * z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (η ^ t)).tendsto 0
    filter_upwards [hbr, ht.eventually hbr] with z h1 h2
    have h3 : G (η ^ t * z, f (z ^ (K / m))) = G (z, f (z ^ (K / m))) := by
      simpa only [Subgroup.smul_def, Units.smul_def, rootsOfUnity.coe_mkOfPowEq,
        smul_eq_mul] using hinv z _ (rootsOfUnity.mkOfPowEq (η ^ t) hζK)
    rw [mul_pow, hζ, one_mul, h3, h1] at h2
    exact (sub_right_injective h2).symm
  refine ⟨fun l ↦ if K / m * l ≤ N then c (K / m * l) else 0, hrot.mono fun z hz ↦ ?_⟩
  have h := hη.sum_Ioc_pow_smul_eq_of_forall_eq m N c z
  rw [hKm] at h
  exact h fun t ht ↦ hz t (Finset.mem_range.2 ht)

/-- **One correction for branches of different orders with the same tangent.** Let
`z ↦ (z ^ k i, F i z)`, for `i` in a finite type, be branches with `F i = o(‖z‖ ^ k i)` to first
order, and let `K` be a common multiple of the orders `k i`. Assume that, after the substitutions
which give all branches the order `K`, every branch differs from every rotation of every branch by
a function which vanishes near `0` or has a nonzero leading monomial. Then there is a function
`h (x, w)`, `C¹` near `x = 0` and vanishing to first order there, such that
`F i z - h (z ^ k i, F i z)` is a polynomial in `z` with exponents greater than `k i`, for every
`i`. It can be supported in an arbitrarily thin cone `‖w‖ ≤ δ ‖x‖`. -/
theorem exists_contDiffOn_apply_eq_sub_sum [FiniteDimensional ℂ W] [Finite ι] (hK : K ≠ 0)
    (hk : ∀ i, k i ∣ K) (hF : ∀ i, IsC1LittleOPow (F i) (k i))
    (hlead : ∀ i j (ζ : ℂ), ζ ^ K = 1 → HasLeadingMonomialOrEventuallyEqZero
      fun z ↦ F i ((ζ * z) ^ (K / k i)) - F j (z ^ (K / k j))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℂ × W → W, (∃ ρ > 0, ContDiffOn ℝ 1 h (Metric.ball 0 ρ ×ˢ Set.univ)) ∧
      (∀ w, HasFDerivAt h (0 : ℂ × W →L[ℝ] W) (0, w)) ∧ (∀ w, h (0, w) = 0) ∧
      (∀ᶠ x in 𝓝 0, ∀ w, h (x, w) ≠ 0 → ‖w‖ ≤ δ * ‖x‖) ∧
      ∃ (N : ℕ) (c : ι → ℕ → W), ∀ i, ∀ᶠ z in 𝓝 0,
        h (z ^ k i, F i z) = F i z - ∑ m ∈ Finset.Ioc (k i) N, z ^ m • c i m := by
  have : NeZero K := ⟨hK⟩
  obtain ⟨G, N, c, hG, hinv, hcone, hbr⟩ := exists_isC1LittleOPowProd_apply_pow hk hF hlead hδ
  have hdesc (z : ℂ) (w : W) : descendPow K (fun u ↦ G (u, w)) (z ^ K) = G (z, w) :=
    descendPow_pow (f := fun u ↦ G (u, w)) fun ζ ↦ hinv z w ζ
  choose c' hc' using fun i ↦ exists_sum_Ioc_pow_smul_eq hK (hk i) hinv (hbr i)
  refine ⟨fun p ↦ descendPow K (fun u ↦ G (u, p.2)) p.1, hG.exists_contDiffOn_descendPow hinv,
    hG.hasFDerivAt_descendPow_zero, fun w ↦ ?_, (eventually_pow_nhds_zero_iff hK).1 ?_, N, c',
    fun i ↦ ?_⟩
  · simpa using (hG.norm_descendPow_le one_pos).self_of_nhds w
  · filter_upwards [hcone] with z hz w hw
    rw [norm_pow]
    exact hz w (by rwa [← hdesc z w])
  · refine (eventually_pow_nhds_zero_iff (div_ne_zero_of_dvd hK (hk i))).1 ?_
    filter_upwards [hbr i, hc' i] with z h1 h2
    rw [← pow_mul, Nat.div_mul_cancel (hk i), hdesc, h1, h2]

end TauCeti
