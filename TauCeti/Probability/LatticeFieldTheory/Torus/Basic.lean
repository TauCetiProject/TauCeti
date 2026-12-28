/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LatticeGreen
public import TauCeti.Analysis.Fourier.ZMod.Pi
public import TauCeti.LinearAlgebra.Monomial
public import TauCeti.Probability.LatticeFieldTheory.Correlation

import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Lattice fields on the discrete torus

The discrete torus is `T_L = (ℤ/2Lℤ)^d`, the type `Fin d → ZMod (2 * L)`. Its periodic
nearest-neighbour coupling of strength `J` counts one bond for each site `x` and direction `j`: the
Hamiltonian is `-J ∑ₓ ∑ⱼ φ_x φ_{x + e_j}`. For `L ≥ 2` it is `J` on each pair of neighbours. For
`L = 1`, where `x + e_j = x - e_j`, it is `2 J`.

The Gibbs measure of this coupling is invariant under the translations of the torus and under the
signed permutations of the coordinates. For an even single-site measure it is also invariant under
the spin flip `φ ↦ -φ`, by the instance `isNegInvariant_gibbsMeasure` for every coupling.

A point `k` of the torus also stands for the dual point `p = (π / L) k`. The symbol of the lattice
Laplacian there is `E(p) = 2 ∑ⱼ (1 - cos pⱼ)`. The discrete Fourier transform `ZMod.piDFT`
diagonalizes the Hamiltonian:
`∑ₓ ∑ⱼ (φ_x - φ_{x + e_j})² = |T_L|⁻¹ ∑ₖ E(p) |φ̂(k)|²`.

## Main declarations

* `TauCeti.LatticeFieldTheory.torusCoupling d L J`: the periodic nearest-neighbour coupling. Its
  values on neighbours are `torusCoupling_add_single_of_two_le` and `torusCoupling_one_add_single`.
* `TauCeti.LatticeFieldTheory.hamiltonian_torusCoupling`: its Hamiltonian;
  `hamiltonian_torusCoupling_eq_sum_sq_sub` writes it with the squared differences of neighbours.
* `TauCeti.LatticeFieldTheory.torusGibbs d L J ρ`: the periodic Gibbs measure. It is an
  abbreviation, so the lemmas about `gibbsMeasure` apply to it.
* `TauCeti.LatticeFieldTheory.measurePreserving_comp_addRight_torusGibbs` and
  `TauCeti.LatticeFieldTheory.measurePreserving_comp_monomialEquiv_torusGibbs`: invariance under
  translations and under signed permutations of the coordinates.
* `TauCeti.LatticeFieldTheory.integral_mul_torusGibbs`: the two-point function depends only on the
  difference of the two sites.
* `TauCeti.LatticeFieldTheory.torusSymbol L k`: the symbol of the lattice Laplacian at the dual
  point `(π / L) k`. It vanishes only at `k = 0` (`torusSymbol_eq_zero_iff`).
* `TauCeti.LatticeFieldTheory.sum_sum_sq_sub_eq_sum_torusSymbol_mul` and
  `TauCeti.LatticeFieldTheory.hamiltonian_torusCoupling_eq_sum_piDFT`: the discrete Fourier
  transform diagonalizes the squared differences and the Hamiltonian.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (5.5)–(5.8).
* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Section 2.7.1.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.LatticeFieldTheory

variable {d L : ℕ}

/-! ### The periodic coupling -/

/-- The **periodic nearest-neighbour coupling** of strength `J` on the torus `(ℤ/2Lℤ)^d`: the value
at `{x, y}` is `J` times the number of `j` with `y = x + e_j` plus the number of `j` with
`x = y + e_j`. -/
def torusCoupling (d L : ℕ) (J : ℝ) : Sym2 (Fin d → ZMod (2 * L)) → ℝ :=
  Sym2.lift ⟨fun x y ↦ J * ((#{j : Fin d | y = x + Pi.single j 1} : ℝ) +
    #{j : Fin d | x = y + Pi.single j 1}), fun _ _ ↦ congrArg (J * ·) (add_comm _ _)⟩

@[simp]
theorem torusCoupling_mk (J : ℝ) (x y : Fin d → ZMod (2 * L)) :
    torusCoupling d L J s(x, y) = J * ((#{j : Fin d | y = x + Pi.single j 1} : ℝ) +
      #{j : Fin d | x = y + Pi.single j 1}) := by
  simp only [torusCoupling, Sym2.lift_mk]

/-- For `J ≥ 0` the periodic coupling is ferromagnetic. -/
theorem torusCoupling_nonneg {J : ℝ} (hJ : 0 ≤ J) (e : Sym2 (Fin d → ZMod (2 * L))) :
    0 ≤ torusCoupling d L J e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [torusCoupling_mk]
    positivity

/-- The periodic coupling does not change when both sites are translated. -/
theorem torusCoupling_add_right (J : ℝ) (a x y : Fin d → ZMod (2 * L)) :
    torusCoupling d L J s(x + a, y + a) = torusCoupling d L J s(x, y) := by
  have h (x y : Fin d → ZMod (2 * L)) (j : Fin d) :
      y + a = x + a + Pi.single j 1 ↔ y = x + Pi.single j 1 := by
    rw [add_right_comm, add_left_inj]
  rw [torusCoupling_mk, torusCoupling_mk, filter_congr fun j _ ↦ h x y j,
    filter_congr fun j _ ↦ h y x j]

/-- The periodic coupling does not change when both sites are moved by a signed permutation of the
coordinates. -/
theorem torusCoupling_monomialEquiv (J : ℝ) {u : Fin d → (ZMod (2 * L))ˣ}
    (hu : ∀ j, u j = 1 ∨ u j = -1) (σ : Equiv.Perm (Fin d)) (x y : Fin d → ZMod (2 * L)) :
    torusCoupling d L J s(monomialEquiv u σ x, monomialEquiv u σ y) =
      torusCoupling d L J s(x, y) := by
  -- The signed permutation takes `u i e_i` to `e_{σ i}`, since `u i * u i = 1`.
  have hsingle (i : Fin d) : (Pi.single (σ i) 1 : Fin d → ZMod (2 * L)) =
      monomialEquiv u σ (Pi.single i (u i : ZMod (2 * L))) := by
    have hsq : (u i : ZMod (2 * L)) * u i = 1 := by rcases hu i with h | h <;> simp [h]
    funext j
    rw [monomialEquiv_apply]
    rcases eq_or_ne j (σ i) with rfl | hj
    · rw [Pi.single_eq_same, Equiv.symm_apply_apply, Pi.single_eq_same, hsq]
    · have hj' : σ.symm j ≠ i := fun h ↦ hj ((Equiv.symm_apply_eq σ).mp h)
      rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj', mul_zero]
  have hiff (a b : Fin d → ZMod (2 * L)) (i : Fin d) :
      monomialEquiv u σ b = monomialEquiv u σ a + Pi.single (σ i) 1 ↔
        b = a + Pi.single i (u i : ZMod (2 * L)) := by
    rw [hsingle, ← map_add (monomialEquiv u σ), (monomialEquiv u σ).injective.eq_iff]
  have hcount (a b : Fin d → ZMod (2 * L)) :
      (#{j : Fin d | monomialEquiv u σ b = monomialEquiv u σ a + Pi.single j 1} : ℝ) =
        ∑ i, if b = a + Pi.single i (u i : ZMod (2 * L)) then 1 else 0 := by
    rw [natCast_card_filter, ← Equiv.sum_comp σ]
    exact sum_congr rfl fun i _ ↦ if_congr (hiff a b i) rfl rfl
  rw [torusCoupling_mk, torusCoupling_mk, hcount, hcount, natCast_card_filter,
    natCast_card_filter, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rcases hu i with h | h
  · rw [h, Units.val_one]
  · -- A sign `-1` exchanges the two orientations of the bond in direction `i`.
    have hneg (a b : Fin d → ZMod (2 * L)) :
        b = a + Pi.single i ((-1 : (ZMod (2 * L))ˣ) : ZMod (2 * L)) ↔ a = b + Pi.single i 1 := by
      rw [Units.val_neg, Units.val_one, Pi.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq,
        eq_comm]
    rw [h, add_comm]
    exact congrArg₂ (· + ·) (if_congr (hneg y x) rfl rfl) (if_congr (hneg x y) rfl rfl)

private theorem single_one_ne_zero (j : Fin d) :
    (Pi.single j 1 : Fin d → ZMod (2 * L)) ≠ 0 := by
  have : Nontrivial (ZMod (2 * L)) := ZMod.nontrivial_iff.mpr (by omega)
  exact Pi.single_ne_zero_iff.mpr one_ne_zero

/-- The periodic coupling vanishes on the diagonal. -/
theorem torusCoupling_self (J : ℝ) (x : Fin d → ZMod (2 * L)) :
    torusCoupling d L J s(x, x) = 0 := by
  have h : ({j : Fin d | x = x + Pi.single j 1} : Finset (Fin d)) = ∅ :=
    filter_eq_empty_iff.mpr fun j _ hj ↦ single_one_ne_zero (L := L) j (left_eq_add.mp hj)
  rw [torusCoupling_mk, h, card_empty, Nat.cast_zero, add_zero, mul_zero]

/-- The number of directions `i` with `x + e_j = x + e_i` is one. -/
private theorem card_filter_add_single_eq (x : Fin d → ZMod (2 * L)) (j : Fin d) :
    #{i : Fin d | x + Pi.single j 1 = x + Pi.single i 1} = 1 := by
  have : Nontrivial (ZMod (2 * L)) := ZMod.nontrivial_iff.mpr (by omega)
  refine card_eq_one.mpr ⟨j, ?_⟩
  ext i
  rw [mem_filter_univ, add_right_inj, mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hij
  have hi := congrFun h i
  rw [Pi.single_eq_of_ne hij, Pi.single_eq_same] at hi
  exact zero_ne_one hi

/-- For `L ≥ 2`, the periodic coupling of strength `J` is `J` on each pair of neighbours. -/
theorem torusCoupling_add_single_of_two_le (hL : 2 ≤ L) (J : ℝ) (x : Fin d → ZMod (2 * L))
    (j : Fin d) : torusCoupling d L J s(x, x + Pi.single j 1) = J := by
  have : Fact (1 < 2 * L) := ⟨by omega⟩
  have h2 : (1 + 1 : ZMod (2 * L)) ≠ 0 := by
    have hcast : (1 + 1 : ZMod (2 * L)) = ((2 : ℕ) : ZMod (2 * L)) := by
      rw [Nat.cast_ofNat, one_add_one_eq_two]
    rw [hcast]
    intro h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have h : ({i : Fin d | x = x + Pi.single j 1 + Pi.single i 1} : Finset (Fin d)) = ∅ := by
    refine filter_eq_empty_iff.mpr fun i _ hi ↦ ?_
    rw [add_assoc, left_eq_add] at hi
    have hj := congrFun hi j
    rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at hj
    rcases eq_or_ne j i with rfl | hij
    · rw [Pi.single_eq_same] at hj
      exact h2 hj
    · rw [Pi.single_eq_of_ne hij, add_zero] at hj
      exact one_ne_zero hj
  rw [torusCoupling_mk, card_filter_add_single_eq, h, card_empty, Nat.cast_one, Nat.cast_zero,
    add_zero, mul_one]

/-- For `L = 1`, where `x + e_j = x - e_j`, the periodic coupling of strength `J` is `2 J` on each
pair of neighbours. -/
theorem torusCoupling_one_add_single (J : ℝ) (x : Fin d → ZMod (2 * 1)) (j : Fin d) :
    torusCoupling d 1 J s(x, x + Pi.single j 1) = 2 * J := by
  -- Adding `e_j` twice does nothing, so the two counts agree.
  have h2 : (Pi.single j 1 + Pi.single j 1 : Fin d → ZMod (2 * 1)) = 0 := by
    rw [← Pi.single_add]
    exact Pi.single_eq_zero_iff.mpr (by decide)
  have h (i : Fin d) : x = x + Pi.single j 1 + Pi.single i 1 ↔
      x + Pi.single j 1 = x + Pi.single i 1 := by
    constructor
    · intro hi
      calc x + Pi.single j 1 = x + Pi.single j 1 + Pi.single i 1 + Pi.single j 1 := by rw [← hi]
        _ = x + Pi.single i 1 + (Pi.single j 1 + Pi.single j 1) := by abel
        _ = x + Pi.single i 1 := by rw [h2, add_zero]
    · intro hi
      calc x = x + (Pi.single j 1 + Pi.single j 1) := by rw [h2, add_zero]
        _ = x + Pi.single j 1 + Pi.single j 1 := (add_assoc _ _ _).symm
        _ = x + Pi.single i 1 + Pi.single j 1 := by rw [hi]
        _ = x + Pi.single j 1 + Pi.single i 1 := add_right_comm _ _ _
  rw [torusCoupling_mk, filter_congr fun i _ ↦ h i, card_filter_add_single_eq, Nat.cast_one]
  ring

section NeZero

variable [NeZero L]

/-- The sum over `x` and `y` of the number of `j` with `y = x + e_j`, weighted with `φ_x φ_y`, is
the sum over the bonds. -/
private theorem sum_sum_card_mul (φ : (Fin d → ZMod (2 * L)) → ℝ) :
    ∑ x, ∑ y, (#{j : Fin d | y = x + Pi.single j 1} : ℝ) * (φ x * φ y) =
      ∑ x, ∑ j, φ x * φ (x + Pi.single j 1) := by
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [natCast_card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [sum_ite_eq', mem_univ, ite_true]

/-- **The periodic Hamiltonian.** It is `-J ∑ₓ ∑ⱼ φ_x φ_{x + e_j}`, with one bond for each site and
direction. -/
theorem hamiltonian_torusCoupling (J : ℝ) (φ : (Fin d → ZMod (2 * L)) → ℝ) :
    hamiltonian (torusCoupling d L J) φ = -(J * ∑ x, ∑ j, φ x * φ (x + Pi.single j 1)) := by
  have hdiag (x y : Fin d → ZMod (2 * L)) :
      (if x = y then 0 else torusCoupling d L J s(x, y) * (φ x * φ y)) =
        torusCoupling d L J s(x, y) * (φ x * φ y) := by
    split_ifs with h
    · rw [h, torusCoupling_self, zero_mul]
    · rfl
  -- The two orientations of the bonds contribute equally.
  have hswap : ∑ x, ∑ y, (#{j : Fin d | x = y + Pi.single j 1} : ℝ) * (φ x * φ y) =
      ∑ x, ∑ j, φ x * φ (x + Pi.single j 1) := by
    rw [sum_comm, ← sum_sum_card_mul φ]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [mul_comm (φ y) (φ x)]
  have hsum : ∑ x, ∑ y, torusCoupling d L J s(x, y) * (φ x * φ y) =
      2 * (J * ∑ x, ∑ j, φ x * φ (x + Pi.single j 1)) := by
    calc ∑ x, ∑ y, torusCoupling d L J s(x, y) * (φ x * φ y)
        = ∑ x, ∑ y, (J * ((#{j : Fin d | y = x + Pi.single j 1} : ℝ) * (φ x * φ y)) +
            J * ((#{j : Fin d | x = y + Pi.single j 1} : ℝ) * (φ x * φ y))) :=
          sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
            rw [torusCoupling_mk]
            ring
      _ = J * ∑ x, ∑ y, (#{j : Fin d | y = x + Pi.single j 1} : ℝ) * (φ x * φ y) +
            J * ∑ x, ∑ y, (#{j : Fin d | x = y + Pi.single j 1} : ℝ) * (φ x * φ y) := by
          simp only [sum_add_distrib, mul_sum]
      _ = 2 * (J * ∑ x, ∑ j, φ x * φ (x + Pi.single j 1)) := by
          rw [sum_sum_card_mul, hswap]
          ring
  rw [hamiltonian_eq_sum_sum]
  simp only [hdiag]
  rw [hsum]
  ring

/-- The periodic Hamiltonian in terms of the squared differences of neighbouring spins:
`H(φ) = (J / 2) ∑ₓ ∑ⱼ (φ_x - φ_{x + e_j})² - d J ∑ₓ φ_x²`. -/
theorem hamiltonian_torusCoupling_eq_sum_sq_sub (J : ℝ) (φ : (Fin d → ZMod (2 * L)) → ℝ) :
    hamiltonian (torusCoupling d L J) φ =
      J / 2 * ∑ x, ∑ j, (φ x - φ (x + Pi.single j 1)) ^ 2 - d * J * ∑ x, φ x ^ 2 := by
  have hshift (j : Fin d) : ∑ x, φ (x + Pi.single j 1) ^ 2 = ∑ x, φ x ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ fun x ↦ by rw [Equiv.coe_addRight]
  have h₁ : ∑ x, ∑ _j : Fin d, φ x ^ 2 = d * ∑ x, φ x ^ 2 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  have h₂ : ∑ x : Fin d → ZMod (2 * L), ∑ j : Fin d, φ (x + Pi.single j 1) ^ 2 =
      d * ∑ x, φ x ^ 2 := by
    rw [sum_comm]
    simp only [hshift, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : ∑ x, ∑ j, (φ x - φ (x + Pi.single j 1)) ^ 2 =
      2 * (d * ∑ x, φ x ^ 2) - 2 * ∑ x, ∑ j, φ x * φ (x + Pi.single j 1) := by
    calc ∑ x, ∑ j, (φ x - φ (x + Pi.single j 1)) ^ 2
        = ∑ x, ∑ j : Fin d, (φ x ^ 2 + φ (x + Pi.single j 1) ^ 2 -
            2 * (φ x * φ (x + Pi.single j 1))) :=
          sum_congr rfl fun x _ ↦ sum_congr rfl fun j _ ↦ by ring
      _ = ∑ x, ∑ _j : Fin d, φ x ^ 2 +
            ∑ x : Fin d → ZMod (2 * L), ∑ j : Fin d, φ (x + Pi.single j 1) ^ 2 -
            2 * ∑ x, ∑ j, φ x * φ (x + Pi.single j 1) := by
          simp only [sum_sub_distrib, sum_add_distrib, mul_sum]
      _ = 2 * (d * ∑ x, φ x ^ 2) - 2 * ∑ x, ∑ j, φ x * φ (x + Pi.single j 1) := by
          rw [h₁, h₂]
          ring
  rw [hamiltonian_torusCoupling, hsq]
  ring

/-! ### The periodic Gibbs measure and its symmetries -/

/-- The **periodic Gibbs measure**: the Gibbs measure on the torus `(ℤ/2Lℤ)^d` of the periodic
nearest-neighbour coupling of strength `J`. -/
abbrev torusGibbs (d L : ℕ) [NeZero L] (J : ℝ) (ρ : Measure ℝ) :
    Measure ((Fin d → ZMod (2 * L)) → ℝ) :=
  gibbsMeasure (torusCoupling d L J) ρ

variable (J : ℝ) (ρ : Measure ℝ)

/-- **Translation invariance.** The periodic Gibbs measure is invariant under the translations of
the torus. -/
theorem measurePreserving_comp_addRight_torusGibbs (a : Fin d → ZMod (2 * L)) :
    MeasurePreserving (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ ∘ Equiv.addRight a)
      (torusGibbs d L J ρ) (torusGibbs d L J ρ) :=
  measurePreserving_comp_perm_gibbsMeasure (Equiv.addRight a) fun x y _ ↦
    torusCoupling_add_right J a x y

/-- **Hyperoctahedral invariance.** The periodic Gibbs measure is invariant under the signed
permutations of the coordinates. -/
theorem measurePreserving_comp_monomialEquiv_torusGibbs {u : Fin d → (ZMod (2 * L))ˣ}
    (hu : ∀ j, u j = 1 ∨ u j = -1) (σ : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ ∘ monomialEquiv u σ)
      (torusGibbs d L J ρ) (torusGibbs d L J ρ) :=
  measurePreserving_comp_perm_gibbsMeasure (monomialEquiv u σ).toEquiv fun x y _ ↦
    torusCoupling_monomialEquiv J hu σ x y

/-- The two-point function of the periodic Gibbs measure depends only on the difference of the two
sites. No integrability is needed. -/
theorem integral_mul_torusGibbs (x y : Fin d → ZMod (2 * L)) :
    ∫ φ, φ x * φ y ∂torusGibbs d L J ρ = ∫ φ, φ 0 * φ (y - x) ∂torusGibbs d L J ρ := by
  have h : ∫ φ : (Fin d → ZMod (2 * L)) → ℝ, φ (0 + x) * φ (y - x + x) ∂torusGibbs d L J ρ =
      ∫ φ, φ 0 * φ (y - x) ∂torusGibbs d L J ρ :=
    integral_comp_perm_gibbsMeasure (Equiv.addRight x)
      (fun x' y' _ ↦ torusCoupling_add_right J x x' y') fun φ ↦ φ 0 * φ (y - x)
  rwa [zero_add, sub_add_cancel] at h

/-- The two-point function of the periodic Gibbs measure is even. -/
theorem integral_zero_mul_neg_torusGibbs (x : Fin d → ZMod (2 * L)) :
    ∫ φ, φ 0 * φ (-x) ∂torusGibbs d L J ρ = ∫ φ, φ 0 * φ x ∂torusGibbs d L J ρ := by
  have h := integral_mul_torusGibbs J ρ x 0
  rw [zero_sub] at h
  rw [← h]
  simp only [mul_comm]

/-- If the spin at `0` is square integrable under the periodic Gibbs measure, so is every spin. -/
theorem memLp_eval_torusGibbs {J : ℝ} {ρ : Measure ℝ} {p : ENNReal}
    (h : MemLp (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ 0) p (torusGibbs d L J ρ))
    (x : Fin d → ZMod (2 * L)) :
    MemLp (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ x) p (torusGibbs d L J ρ) := by
  have hx : (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ x) =
      (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ 0) ∘ fun φ ↦ φ ∘ Equiv.addRight x := by
    funext φ
    simp only [Function.comp_apply, Equiv.coe_addRight, zero_add]
  rw [hx]
  exact h.comp_measurePreserving (measurePreserving_comp_addRight_torusGibbs J ρ x)

end NeZero

/-! ### The symbol of the lattice Laplacian on the dual torus -/

/-- The **symbol of the lattice Laplacian on the dual torus**: the value
`E(p) = 2 ∑ⱼ (1 - cos pⱼ)` at the dual point `p = (π / L) k`. -/
def torusSymbol (L : ℕ) (k : Fin d → ZMod (2 * L)) : ℝ :=
  latticeLaplacianSymbol fun j ↦ Real.pi * (k j).val / L

theorem torusSymbol_eq_latticeLaplacianSymbol (k : Fin d → ZMod (2 * L)) :
    torusSymbol L k = latticeLaplacianSymbol fun j ↦ Real.pi * (k j).val / L := by
  rw [torusSymbol]

theorem torusSymbol_def (k : Fin d → ZMod (2 * L)) :
    torusSymbol L k = 2 * ∑ j, (1 - Real.cos (Real.pi * (k j).val / L)) := by
  rw [torusSymbol, latticeLaplacianSymbol_def]

theorem torusSymbol_nonneg (k : Fin d → ZMod (2 * L)) : 0 ≤ torusSymbol L k := by
  rw [torusSymbol]
  exact latticeLaplacianSymbol_nonneg _

@[simp]
theorem torusSymbol_zero : torusSymbol L (0 : Fin d → ZMod (2 * L)) = 0 := by
  simp only [torusSymbol_def, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Real.cos_zero, sub_self, sum_const_zero]

variable [NeZero L]

/-- The symbol as a sum of squared chords of the unit circle, `E(p) = ∑ⱼ |e^{i pⱼ} - 1|²`. -/
theorem torusSymbol_eq_sum_norm_sq (k : Fin d → ZMod (2 * L)) :
    torusSymbol L k = ∑ j, ‖ZMod.stdAddChar (k j) - 1‖ ^ 2 := by
  rw [torusSymbol_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have h (v : ℝ) : 2 * Real.pi * v / ((2 * L : ℕ) : ℝ) = Real.pi * v / L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [ZMod.norm_stdAddChar_sub_one_sq, h]

omit [NeZero L] in
@[simp]
theorem torusSymbol_neg (k : Fin d → ZMod (2 * L)) : torusSymbol L (-k) = torusSymbol L k := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp only [torusSymbol_def, Nat.cast_zero, div_zero]
  have : NeZero L := ⟨hL⟩
  have h (z : ℂ) : ‖starRingEnd ℂ z - 1‖ = ‖z - 1‖ := by
    rw [← Complex.norm_conj (z - 1), map_sub, map_one]
  simp only [torusSymbol_eq_sum_norm_sq, Pi.neg_apply, AddChar.map_neg_eq_conj, h]

/-- On the dual torus the symbol of the lattice Laplacian vanishes only at `0`. -/
@[simp]
theorem torusSymbol_eq_zero_iff {k : Fin d → ZMod (2 * L)} : torusSymbol L k = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, torusSymbol_zero]⟩
  rw [torusSymbol_eq_sum_norm_sq, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  funext j
  have hj : ZMod.stdAddChar (k j) = 1 :=
    sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h j (mem_univ j))))
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 2 * L)),
    ZMod.injective_stdAddChar.eq_iff] at hj
  exact hj

theorem torusSymbol_pos {k : Fin d → ZMod (2 * L)} (hk : k ≠ 0) : 0 < torusSymbol L k :=
  (torusSymbol_nonneg k).lt_of_ne' (torusSymbol_eq_zero_iff.not.mpr hk)

/-! ### Diagonalization by the discrete Fourier transform -/

private theorem card_torus_eq :
    (Fintype.card (Fin d → ZMod (2 * L)) : ℝ) = ((2 * L : ℕ) : ℝ) ^ Fintype.card (Fin d) := by
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow]

/-- **The discrete Fourier transform diagonalizes the squared differences.** For a configuration `φ`
on the torus, `∑ₓ ∑ⱼ (φ_x - φ_{x + e_j})² = |T_L|⁻¹ ∑ₖ E(k) |φ̂(k)|²`. -/
theorem sum_sum_sq_sub_eq_sum_torusSymbol_mul (φ : (Fin d → ZMod (2 * L)) → ℝ) :
    ∑ x, ∑ j, (φ x - φ (x + Pi.single j 1)) ^ 2 =
      (Fintype.card (Fin d → ZMod (2 * L)) : ℝ)⁻¹ *
        ∑ k, torusSymbol L k * ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := by
  have hcard : (Fintype.card (Fin d → ZMod (2 * L)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hj (j : Fin d) : ((2 * L : ℕ) : ℝ) ^ Fintype.card (Fin d) *
      ∑ x, (φ x - φ (x + Pi.single j 1)) ^ 2 =
        ∑ k, ‖ZMod.stdAddChar (k j) - 1‖ ^ 2 * ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := by
    have h := ZMod.sum_norm_sub_comp_add_right_sq (fun x ↦ (φ x : ℂ)) (Pi.single j 1)
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      single_one_dotProduct] using h
  rw [eq_inv_mul_iff_mul_eq₀ hcard, card_torus_eq]
  calc ((2 * L : ℕ) : ℝ) ^ Fintype.card (Fin d) * ∑ x, ∑ j, (φ x - φ (x + Pi.single j 1)) ^ 2
      = ∑ j, ((2 * L : ℕ) : ℝ) ^ Fintype.card (Fin d) *
          ∑ x, (φ x - φ (x + Pi.single j 1)) ^ 2 := by
        rw [sum_comm, mul_sum]
    _ = ∑ j, ∑ k, ‖ZMod.stdAddChar (k j) - 1‖ ^ 2 *
          ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := sum_congr rfl fun j _ ↦ hj j
    _ = ∑ k, ∑ j, ‖ZMod.stdAddChar (k j) - 1‖ ^ 2 *
          ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := sum_comm
    _ = ∑ k, torusSymbol L k * ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 :=
        sum_congr rfl fun k _ ↦ by rw [torusSymbol_eq_sum_norm_sq, sum_mul]

/-- **The discrete Fourier transform diagonalizes the periodic Hamiltonian**:
`H(φ) = (J / (2 |T_L|)) ∑ₖ (E(k) - 2d) |φ̂(k)|²`. -/
theorem hamiltonian_torusCoupling_eq_sum_piDFT (J : ℝ) (φ : (Fin d → ZMod (2 * L)) → ℝ) :
    hamiltonian (torusCoupling d L J) φ =
      J / (2 * Fintype.card (Fin d → ZMod (2 * L))) *
        ∑ k, (torusSymbol L k - 2 * d) * ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := by
  have hcard : (Fintype.card (Fin d → ZMod (2 * L)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hparseval : ∑ x, φ x ^ 2 = (Fintype.card (Fin d → ZMod (2 * L)) : ℝ)⁻¹ *
      ∑ k, ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := by
    rw [eq_inv_mul_iff_mul_eq₀ hcard, card_torus_eq, ZMod.sum_norm_sq_piDFT]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum : ∑ k, (torusSymbol L k - 2 * d) * ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 =
      ∑ k, torusSymbol L k * ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 -
        2 * d * ∑ k, ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ sub_mul _ _ _
  rw [hamiltonian_torusCoupling_eq_sum_sq_sub, sum_sum_sq_sub_eq_sum_torusSymbol_mul, hparseval,
    hsum]
  ring

end TauCeti.LatticeFieldTheory
