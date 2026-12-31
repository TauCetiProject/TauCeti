/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# The dimension of `S_k(Γ₀(N))` in closed form

The invariants of the modular curve `X₀(N)` have closed forms in `N`: the genus
`CongruenceSubgroup.gamma0Genus` and the numbers `CongruenceSubgroup.gamma0EllipticTwo`,
`CongruenceSubgroup.gamma0EllipticThree` and `CongruenceSubgroup.gamma0Cusps` of elliptic points of
orders `2` and `3` and of cusps (Diamond–Shurman, §§3.7–3.9). Riemann–Roch on `X₀(N)`
(`Subgroup.finrank_cuspForm_map_mapGL`, `Subgroup.finrank_cuspForm_map_mapGL_two`) then gives the
dimension of `S_k(Γ₀(N))` as an explicit function of `N` in even weight `k ≥ 2`. It vanishes in
odd weight, since `-1 ∈ Γ₀(N)`, and in weight `k ≤ 0`.

## Main definitions

* `CongruenceSubgroup.gamma0CuspDim`: the closed form of `dim S_k(Γ₀(N))`, which is `g` at `k = 2`,
  `(k - 1)(g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞` at even `k ≥ 4`, and `0` otherwise.

## Main results

* `CongruenceSubgroup.finrank_cuspForm_eq_gamma0CuspDim`: `dim S_k(Γ₀(N)) = gamma0CuspDim k N` in
  every integral weight `k`.
* `TauCeti.finrank_cuspFormCharSpace_two_one`: `dim S₂(N, 1)`, the dimension of the weight-two
  cusp forms of trivial nebentypus, is the genus of `X₀(N)`.
* `TauCeti.subsingleton_cuspFormCharSpace_iff_genus_eq_zero`: `S₂(N, 1) = 0` exactly when
  `X₀(N)` has genus `0`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorems 3.1.1 and 3.5.1, and §§3.7–3.9.
-/

public section

open UpperHalfPlane TauCeti TauCeti.RiemannSurface Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace CongruenceSubgroup

/-- The closed form of `dim S_k(Γ₀(N))` (`CongruenceSubgroup.finrank_cuspForm_eq_gamma0CuspDim`):
the genus `g` of `X₀(N)` in weight `2`, `(k - 1)(g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞`
in even weight `k ≥ 4`, and `0` in every other weight. -/
def gamma0CuspDim (k : ℤ) (N : ℕ) : ℚ :=
  if k = 2 then gamma0Genus N
  else if 4 ≤ k ∧ Even k then
    (k - 1) * (gamma0Genus N - 1) + (k / 4 : ℤ) * gamma0EllipticTwo N +
      (k / 3 : ℤ) * gamma0EllipticThree N + (k / 2 - 1 : ℤ) * gamma0Cusps N
  else 0

theorem gamma0CuspDim_def (k : ℤ) (N : ℕ) :
    gamma0CuspDim k N =
      if k = 2 then gamma0Genus N
      else if 4 ≤ k ∧ Even k then
        (k - 1) * (gamma0Genus N - 1) + (k / 4 : ℤ) * gamma0EllipticTwo N +
          (k / 3 : ℤ) * gamma0EllipticThree N + (k / 2 - 1 : ℤ) * gamma0Cusps N
      else 0 :=
  (rfl)

@[simp]
theorem gamma0CuspDim_two (N : ℕ) : gamma0CuspDim 2 N = gamma0Genus N := by
  simp [gamma0CuspDim_def]

/-- **The dimension of `S_k(Γ₀(N))` in closed form**, in every integral weight `k`: the genus of
`X₀(N)` in weight `2`, `(k - 1)(g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞` in even weight
`k ≥ 4`, and `0` otherwise. -/
theorem finrank_cuspForm_eq_gamma0CuspDim (N : ℕ) [NeZero N] (k : ℤ) :
    (Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) : ℚ) = gamma0CuspDim k N := by
  by_cases h2 : k = 2
  · subst h2
    rw [gamma0CuspDim_two, gamma0Genus_eq_genus]
    exact_mod_cast (Gamma0 N).finrank_cuspForm_map_mapGL_two
  by_cases hk : 4 ≤ k ∧ Even k
  · have h := congrArg (Int.cast : ℤ → ℚ) ((Gamma0 N).finrank_cuspForm_map_mapGL hk.2 hk.1)
    rw [gamma0CuspDim_def, ite_eq_right h2, ite_eq_left hk, gamma0Genus_eq_genus,
      gamma0EllipticTwo_eq_card, gamma0EllipticThree_eq_card, gamma0Cusps_eq_card]
    push_cast at h ⊢
    linear_combination h
  rw [gamma0CuspDim_def, ite_eq_right h2, ite_eq_right hk, Nat.cast_eq_zero]
  rcases Int.even_or_odd k with he | ho
  · have h4 : ¬4 ≤ k := fun h ↦ hk ⟨h, he⟩
    obtain ⟨j, rfl⟩ := he
    exact CuspForm.finrank_eq_zero_of_weight_nonpos (by omega)
  · exact CuspForm.finrank_eq_zero_of_neg_one_mem
      (Subgroup.mem_map.mpr ⟨-1, neg_one_mem_Gamma0, mapGL_neg_one⟩) ho

end CongruenceSubgroup

namespace TauCeti

/-- **`dim S₂(N, 1)` is the genus of `X₀(N)`.** The weight-two cusp forms of trivial nebentypus
are those of `Γ₀(N)` (`TauCeti.cuspFormCharSpaceOneEquiv`), whose dimension is the genus of
`X₀(N)` (`Subgroup.finrank_cuspForm_map_mapGL_two`). -/
theorem finrank_cuspFormCharSpace_two_one (N : ℕ) [NeZero N] :
    Module.finrank ℂ (cuspFormCharSpace (N := N) 2 1) =
      genus ((CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient := by
  rw [(cuspFormCharSpaceOneEquiv N 2).finrank_eq, Subgroup.finrank_cuspForm_map_mapGL_two]

/-- **`S₂(N, 1) = 0` exactly when `X₀(N)` has genus `0`**: the dimension of `S₂(N, 1)` is the
genus of `X₀(N)` (`TauCeti.finrank_cuspFormCharSpace_two_one`). -/
theorem subsingleton_cuspFormCharSpace_iff_genus_eq_zero (N : ℕ) [NeZero N] :
    Subsingleton (cuspFormCharSpace (N := N) 2 1) ↔
      genus ((CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient = 0 := by
  rw [← finrank_cuspFormCharSpace_two_one, Module.finrank_zero_iff]

end TauCeti
