/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Family
public import TauCeti.InformationTheory.Coding.ReedSolomon
public import TauCeti.InformationTheory.Coding.Tanner
import TauCeti.InformationTheory.Coding.Tanner.ZigZagFamily

/-!
# Generalized Reed–Solomon inner codes for the zig-zag family

For an involutive base map with spectral parameter at most `1/4` and the port
equivalence required by `TauCeti.zigZagFamily`, suppose the double covers have odd
degree `D` and the field has at least `D` elements. A generalized Reed–Solomon code of
dimension `(D + 1) / 2` with distinct evaluation points and nonzero multipliers has minimum
distance `(D + 1) / 2` too. Thus both parameters exceed half the degree, giving positive
lower bounds on rate and relative weight at every step.

`Function.Involutive.tannerCode_zigZagFamily_grsCode` combines `TauCeti.tannerCode_zigZagFamily`
with `TauCeti.finrank_grsCode` and `TauCeti.le_hammingMinDist_grsCode`. The Reed–Solomon code
is the case of multipliers all equal to one.

## References

* Daniel A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025,
  Theorem 29.4.1 (pp. 239–240). The estimate from the proof applies at spectral
  parameter `1/2`, where the theorem's hypothesis on the inner distance would require
  relative distance at least one.
-/

public section

namespace TauCeti

/-- **Generalized Reed–Solomon inner codes on the zig-zag family.** Let `D = |Q|²` be odd and
`2 k = D + 1`. Given an involutive base map with `λ(H) ≤ 1/4`, `D` distinct field elements
`a i` and nonzero multipliers `v i`, use the words `(v i * p(a i))_i` for the polynomials `p`
of degree less than `k` as the inner code. At every step with `N = |W|^(n+1)` vertices on
each side the Tanner code has dimension at least `N` and every nonzero word has weight at
least `(D + 1) N / (4 D)`. For positive lengths this gives rate at least `1 / D` and relative
weight at least `(D + 1) / (4 D²)`. -/
theorem _root_.Function.Involutive.tannerCode_zigZagFamily_grsCode
    {W Q : Type*} [Fintype W] [DecidableEq W] [Fintype Q]
    {H : W × Q → W × Q} (hH : Function.Involutive H) (e : (Fin 2 → Q × Q) ≃ W)
    (hHquarter : secondEigenvalue H ≤ 1 / 4) {F : Type*} [Field F] [DecidableEq F]
    (a : Q × Q ↪ F) {v : Q × Q → F} (hv : ∀ i, v i ≠ 0) {k : ℕ}
    (hk : 2 * k = Fintype.card (Q × Q) + 1) (n : ℕ) :
    Fintype.card W ^ (n + 1) ≤
        Module.finrank F (tannerCode (zigZagFamily H e n) (grsCode a v k)) ∧
      ∀ x ∈ tannerCode (zigZagFamily H e n) (grsCode a v k), x ≠ 0 →
        ((Fintype.card (Q × Q) : ℝ) + 1) / (4 * Fintype.card (Q × Q)) *
          Fintype.card W ^ (n + 1) ≤ hammingNorm x := by
  set D := Fintype.card (Q × Q)
  have hD : 0 < D := by omega
  have hkD : k ≤ D := by omega
  have hd := le_hammingMinDist_grsCode a.injective hv (by omega : 1 ≤ k) hkD
  have hC : ∀ c ∈ grsCode a v k, c ≠ 0 → (k : ℝ) / D * D ≤ hammingNorm c := by
    intro c hc hc0
    rw [div_mul_cancel₀ _ (by positivity : (D : ℝ) ≠ 0)]
    have hw := hd.trans (Set.hammingMinDist_le_hammingNorm (zero_mem _) hc hc0)
    exact_mod_cast (by omega : k ≤ hammingNorm c)
  obtain ⟨hr, hw⟩ := tannerCode_zigZagFamily hH e hHquarter (by positivity) hC n
  constructor
  · rw [finrank_grsCode a.injective hv hkD, hk, add_mul, one_mul, add_comm] at hr
    exact Nat.le_of_add_le_add_right hr
  · intro x hx hx0
    refine le_trans (le_of_eq ?_) (hw x hx hx0)
    have hk' : (k : ℝ) = (D + 1) / 2 := by
      rw [eq_div_iff two_ne_zero, mul_comm]
      exact_mod_cast hk
    rw [hk']
    dsimp only [D] at hD ⊢
    field_simp
    ring

end TauCeti
