/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Dual.Pairing
public import TauCeti.LowDimTopology.Heegaard.Flavor.Tower
public import TauCeti.LowDimTopology.Heegaard.Swap.Differential
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# `CF⁺` of `-Y` is the graded dual of `CF⁻` of `Y`

Exchanging the `α`- and `β`-curves of a pointed Heegaard diagram of `Y` gives a diagram of `-Y`
(`TauCeti.HeegaardRegionSystem.swap`) whose differentials are the transposed counts
(`TauCeti.LowDimTopology.Heegaard.Swap.Differential`). This file shows that the complex `CF⁺` of
the diagram of `-Y` is the graded dual of the complex `CF⁻` of the diagram of `Y`, and deduces the
graded form of the duality between `HF⁺(-Y)` and the cohomology of `HF⁻(Y)` (Ozsváth–Szabó,
*Properties and applications*, Proposition 2.5): degree by degree, over `𝔽₂`,

`dim HF⁺_q(-Y) = dim HF⁻_(2 - q)(Y)`

(`TauCeti.HeegaardRegionSystem.IsMaslovGrading.finrank_plusHomologyGrading_swap_piece`), where
`-Y` carries the negated Maslov grading
(`TauCeti.HeegaardRegionSystem.isMaslovGrading_swap_iff`).

**The pairing.** The two diagrams have the same generators, along
`TauCeti.HeegaardRegionSystem.swapGeneratorEquiv`. Pair a chain `a` of `CF^∞` of the diagram of
`-Y` with a chain `b` of `CF⁻` of the diagram of `Y` by

`⟨a, b⟩ = ∑ₓ Res (a x · b x)`,

the sum over the generators of the coefficient of `U⁻¹` in the product of the coefficients
(`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing`). A chain of `CF⁻` of the diagram of `-Y`
has no negative powers of `U`, so it pairs to zero with every `b`, and the pairing descends to
`CF⁺ = CF^∞ ⧸ CF⁻`
(`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_mk`). On the bases it pairs the class of
`U⁻ᵏ⁻¹ x` with `Uᵏ x` and kills all other pairs of basis chains
(`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_mk_single_single`), and `U` is self-adjoint
for it (`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_X_smul`), hence so is every power
`U ^ k` (`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_X_pow_smul`).

* **Degrees.** With the negated grading on `-Y`, the class of `U⁻ᵏ⁻¹ x` has degree
  `-gr(x) + 2 k + 2`, and `Uᵏ x` has degree `gr(x) - 2 k`; their degrees add up to `2`. So the
  pairing makes the degree-`q` piece of `CF⁺(-Y)` the dual of the degree-`(2 - q)` piece of
  `CF⁻(Y)`: it is nondegenerate on both sides
  (`TauCeti.HeegaardRegionSystem.eq_zero_of_forall_swapPlusMinusPairing_eq_zero_left`,
  `TauCeti.HeegaardRegionSystem.eq_zero_of_forall_swapPlusMinusPairing_eq_zero_right`), and the
  pieces of `CF⁻` are finite-dimensional (`TauCeti.HeegaardRegionSystem.finite_minusGradedPiece`).
* **Adjointness.** Since the differential of `-Y` from `y` to `x` counts the domains of `Y` from
  `x` to `y`, the plus differential of `-Y` is adjoint to the minus differential of `Y`:
  `⟨∂⁺ v, b⟩ = ⟨v, ∂⁻ b⟩`
  (`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_plusDifferential`).

The homology statement then follows from the general count for complexes in duality,
`TauCeti.InternalGrading.finrank_homology_piece_eq_of_pairing`. The shift by `2` is the
convention of `TauCeti.LowDimTopology.Heegaard.Flavor.Tower`, in which the lowest class of `CF⁺`
over `x` is `U⁻¹ x`, of degree `gr(x) + 2`. As throughout these files, the differentials count
domains, and `∂⁻ ∘ ∂⁻ = 0` is a hypothesis.

## Main definitions

* `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing`: the pairing of `CF⁺` of the diagram of
  `-Y` with `CF⁻` of the diagram of `Y`.

## Main results

* `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_mk`: the pairing on representatives.
* `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_mk_single_X_pow`,
  `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_mk_single_T` and
  `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_mk_single_single`: the pairing on basis
  chains, which reads off coefficients.
* `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_X_smul` and
  `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_X_pow_smul`: `U` and its powers are
  self-adjoint for the pairing.
* `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing_plusDifferential`: the plus differential of
  `-Y` is adjoint to the minus differential of `Y`.
* `TauCeti.HeegaardRegionSystem.eq_zero_of_forall_swapPlusMinusPairing_eq_zero_left` and
  `TauCeti.HeegaardRegionSystem.eq_zero_of_forall_swapPlusMinusPairing_eq_zero_right`: the pairing
  of the degree-`q` piece of `CF⁺(-Y)` with the degree-`(2 - q)` piece of `CF⁻(Y)` is
  nondegenerate.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.finrank_plusHomologyGrading_swap_piece`:
  `HF⁺(-Y)` in degree `q` has the dimension of `HF⁻(Y)` in degree `2 - q`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §2 and Proposition 2.5 (the diagram
  `(Σ, β, α, z)` of `-Y` and the duality between the homology of `-Y` and the cohomology of `Y`).
-/

public section

open Module Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {R : Type*} [CommRing R]

/-! ### The pairing -/

section Pairing

variable (H R) in
/-- The pairing `⟨a, b⟩ = ∑ₓ Res (a x · b x)` of `CF^∞` of the diagram of `-Y` with `CF⁻` of the
diagram of `Y`, where the residue `Res` is the coefficient of `U⁻¹`. It vanishes on `CF⁻` of the
diagram of `-Y`, and descends to `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing`. -/
private noncomputable def swapInfinityMinusPairing :
    (H.swap.Generator →₀ R[T;T⁻¹]) →ₗ[R] (H.Generator →₀ R[X]) →ₗ[R] R :=
  LinearMap.mk₂ R (fun a b => ∑ x, (a (H.swapGeneratorEquiv x) * toLaurent (b x)).coeff (-1))
    (fun a a' b => by simp [add_mul, Finset.sum_add_distrib])
    (fun r a b => by simp [Finset.mul_sum])
    (fun a b b' => by simp [mul_add, Finset.sum_add_distrib])
    (fun r a b => by
      simp [Finset.mul_sum, Polynomial.smul_eq_C_mul, ← LaurentPolynomial.smul_eq_C_mul])

/-- A chain of `CF⁻` of the diagram of `-Y` pairs to zero with every chain: the coefficients of its
products have no negative powers of `U`. -/
private theorem restrictScalars_minusLattice_le_ker_swapInfinityMinusPairing :
    (H.swap.minusLattice R).restrictScalars R ≤ LinearMap.ker (H.swapInfinityMinusPairing R) := by
  intro a ha
  obtain ⟨c, rfl⟩ := mem_minusLattice_iff_exists.mp ha
  refine LinearMap.ext fun b => Finset.sum_eq_zero fun x _ => ?_
  rw [Finsupp.mapRange_apply, ← map_mul]
  exact exists_toLaurent_eq_iff.mp ⟨_, rfl⟩ (-1) (by norm_num)

variable (H R) in
/-- **The pairing of `CF⁺` of the diagram of `-Y` with `CF⁻` of the diagram of `Y`**: the class of
a chain `a` of `CF^∞` pairs with a chain `b` of `CF⁻` to `∑ₓ Res (a x · b x)`, the sum over the
generators of the coefficient of `U⁻¹` in the product of the coefficients. It pairs the class of
`U⁻ᵏ⁻¹ x` with `Uᵏ x`, and every other pair of basis chains to zero. -/
noncomputable def swapPlusMinusPairing :
    ((H.swap.Generator →₀ R[T;T⁻¹]) ⧸ H.swap.minusLattice R) →ₗ[R]
      (H.Generator →₀ R[X]) →ₗ[R] R :=
  ((H.swap.minusLattice R).restrictScalars R).liftQ (H.swapInfinityMinusPairing R)
      restrictScalars_minusLattice_le_ker_swapInfinityMinusPairing ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (H.swap.minusLattice R)).symm.toLinearMap

/-- The pairing of the class of a chain `a` of `CF^∞` with a chain `b` of `CF⁻` is
`∑ₓ Res (a x · b x)`. -/
@[simp]
theorem swapPlusMinusPairing_mk (a : H.swap.Generator →₀ R[T;T⁻¹]) (b : H.Generator →₀ R[X]) :
    H.swapPlusMinusPairing R (Submodule.Quotient.mk a) b =
      ∑ x, (a (H.swapGeneratorEquiv x) * toLaurent (b x)).coeff (-1) := by
  simp [swapPlusMinusPairing, swapInfinityMinusPairing]

/-- Pairing the class of a chain `a` of `CF^∞` with the basis chain `Uᵏ y` of `CF⁻` reads off the
coefficient of `U⁻ᵏ⁻¹` in the coefficient of `a` at `y`. -/
theorem swapPlusMinusPairing_mk_single_X_pow (a : H.swap.Generator →₀ R[T;T⁻¹]) (y : H.Generator)
    (k : ℕ) :
    H.swapPlusMinusPairing R (Submodule.Quotient.mk a) (Finsupp.single y (X ^ k)) =
      (a (H.swapGeneratorEquiv y)).coeff (-1 - k) := by
  rw [swapPlusMinusPairing_mk, Finset.sum_eq_single y
    (fun x _ hx => by simp [Finsupp.single_eq_of_ne hx]) (by simp)]
  simp [coeff_mul_T, sub_eq_add_neg]

/-- Pairing the class of the basis chain `U⁻ᵏ⁻¹ x` of `CF^∞` with a chain `b` of `CF⁻` reads off
the coefficient of `Uᵏ` in the coefficient of `b` at `x`. -/
theorem swapPlusMinusPairing_mk_single_T (x : H.Generator) (k : ℕ) (b : H.Generator →₀ R[X]) :
    H.swapPlusMinusPairing R
        (Submodule.Quotient.mk (Finsupp.single (H.swapGeneratorEquiv x) (T (-1 - k)))) b =
      (b x).coeff k := by
  rw [swapPlusMinusPairing_mk, Finset.sum_eq_single x
    (fun y _ hy => by simp [Finsupp.single_eq_of_ne (H.swapGeneratorEquiv.injective.ne hy)])
    (by simp)]
  simp only [Finsupp.single_eq_same, T_mul, coeff_mul_T, sub_sub_cancel, coeff_toLaurent_natCast]

/-- **The pairing on the bases.** The class of `Uʲ x` pairs with `Uᵏ y` to `1` when `x = y` and
`j + k = -1`, and to `0` otherwise. -/
theorem swapPlusMinusPairing_mk_single_single [DecidableEq H.Generator] (x y : H.Generator)
    (j : ℤ) (k : ℕ) :
    H.swapPlusMinusPairing R
        (Submodule.Quotient.mk (Finsupp.single (H.swapGeneratorEquiv x) (T j)))
        (Finsupp.single y (X ^ k)) =
      if x = y ∧ j + k = -1 then 1 else 0 := by
  rw [swapPlusMinusPairing_mk_single_X_pow]
  by_cases hxy : x = y
  · subst hxy
    simp only [Finsupp.single_eq_same, Int.reduceNeg, T_apply, true_and]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  · simp [hxy, Finsupp.single_eq_of_ne (H.swapGeneratorEquiv.injective.ne hxy).symm]

/-- **`U` is self-adjoint for the pairing**: `⟨U v, b⟩ = ⟨v, U b⟩`, the action of `U` on `CF⁺` of
`-Y` and on `CF⁻` of `Y` being that of `X`. -/
theorem swapPlusMinusPairing_X_smul (v : (H.swap.Generator →₀ R[T;T⁻¹]) ⧸ H.swap.minusLattice R)
    (b : H.Generator →₀ R[X]) :
    H.swapPlusMinusPairing R ((X : R[X]) • v) b =
      H.swapPlusMinusPairing R v ((X : R[X]) • b) := by
  induction v using Submodule.Quotient.induction_on with | H a => ?_
  rw [← Submodule.Quotient.mk_smul, swapPlusMinusPairing_mk, swapPlusMinusPairing_mk]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [smul_apply, Algebra.smul_def, map_mul, algebraMap_eq_toLaurent,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [mul_left_comm, mul_assoc]

/-- **`U ^ k` is self-adjoint for the pairing**: `⟨U ^ k v, b⟩ = ⟨v, U ^ k b⟩`. -/
theorem swapPlusMinusPairing_X_pow_smul (k : ℕ)
    (v : (H.swap.Generator →₀ R[T;T⁻¹]) ⧸ H.swap.minusLattice R) (b : H.Generator →₀ R[X]) :
    H.swapPlusMinusPairing R ((X : R[X]) ^ k • v) b =
      H.swapPlusMinusPairing R v ((X : R[X]) ^ k • b) := by
  induction k generalizing b with
  | zero => simp only [pow_zero, one_smul]
  | succ k ih =>
    calc H.swapPlusMinusPairing R ((X : R[X]) ^ (k + 1) • v) b
        = H.swapPlusMinusPairing R ((X : R[X]) ^ k • v) ((X : R[X]) • b) := by
          rw [pow_succ', mul_smul, swapPlusMinusPairing_X_smul]
      _ = H.swapPlusMinusPairing R v ((X : R[X]) ^ (k + 1) • b) := by
          rw [ih, pow_succ, mul_smul]

/-! ### Nondegeneracy in each degree -/

variable {gr : H.Generator → ℚ} {q : ℚ}

/-- **The pairing is nondegenerate on `CF⁺` of `-Y`.** Grade the diagram of `-Y` by the negated
grading. A class of `CF⁺` of degree `q` which pairs to zero with every chain of `CF⁻` of degree
`2 - q` vanishes: a nonzero class involves some `U⁻ᵏ⁻¹ x`, which pairs with `Uᵏ x`. -/
theorem eq_zero_of_forall_swapPlusMinusPairing_eq_zero_left
    {v : (H.swap.Generator →₀ R[T;T⁻¹]) ⧸ H.swap.minusLattice R}
    (hv : v ∈ (H.swap.plusGrading R fun x' => -gr (H.swapGeneratorEquiv.symm x')).piece q)
    (h : ∀ w ∈ H.minusGradedPiece R gr (2 - q), H.swapPlusMinusPairing R v w = 0) : v = 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_plusGrading_piece_iff.mp hv
  rw [Submodule.Quotient.mk_eq_zero]
  by_contra ha0
  simp only [mem_minusLattice_iff, Set.mem_range, exists_toLaurent_eq_iff, not_forall,
    exists_prop] at ha0
  obtain ⟨x', j, hj, hj0⟩ := ha0
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -1 - m := ⟨(-1 - j).toNat, by omega⟩
  have hdeg := mem_infinityGradedPiece_iff.mp ha x' _ hj0
  -- The chain `Uᵐ x` of `CF⁻` has degree `2 - q` and pairs with `a` to its coefficient of `U⁻ᵐ⁻¹`.
  refine hj0 ?_
  have hpair := h (Finsupp.single (H.swapGeneratorEquiv.symm x') (X ^ m)) (by
    convert single_X_pow_mem_minusGradedPiece (R := R) (gr := gr) _ m using 2
    push_cast at hdeg
    linarith)
  rwa [swapPlusMinusPairing_mk_single_X_pow, Equiv.apply_symm_apply] at hpair

/-- **The pairing is nondegenerate on `CF⁻` of `Y`.** Grade the diagram of `-Y` by the negated
grading. A chain of `CF⁻` of degree `2 - q` which pairs to zero with every class of `CF⁺` of degree
`q` vanishes: a nonzero chain involves some `Uᵏ x`, which pairs with the class of `U⁻ᵏ⁻¹ x`. -/
theorem eq_zero_of_forall_swapPlusMinusPairing_eq_zero_right {w : H.Generator →₀ R[X]}
    (hw : w ∈ H.minusGradedPiece R gr (2 - q))
    (h : ∀ v ∈ (H.swap.plusGrading R fun x' => -gr (H.swapGeneratorEquiv.symm x')).piece q,
      H.swapPlusMinusPairing R v w = 0) : w = 0 := by
  by_contra hw0
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hw0
  obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr hx
  rw [Polynomial.mem_support_iff] at hm
  have hdeg := mem_minusGradedPiece_iff.mp hw x m hm
  -- The class of `U⁻ᵐ⁻¹ x` has degree `q` and pairs with `w` to its coefficient of `Uᵐ`.
  refine hm ?_
  have hpair := h (Submodule.Quotient.mk (Finsupp.single (H.swapGeneratorEquiv x) (T (-1 - m))))
    (mk_mem_plusGrading_piece (by
      convert single_T_mem_infinityGradedPiece (R := R)
        (gr := fun x' => -gr (H.swapGeneratorEquiv.symm x')) _ (-1 - m) using 2
      simp only [Equiv.symm_apply_apply]
      push_cast
      linarith))
  rwa [swapPlusMinusPairing_mk_single_T] at hpair

end Pairing

/-! ### Adjointness -/

section Adjoint

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]

/-- **The plus differential of `-Y` is adjoint to the minus differential of `Y`** for the pairing
`TauCeti.HeegaardRegionSystem.swapPlusMinusPairing`: `⟨∂⁺ v, b⟩ = ⟨v, ∂⁻ b⟩`, since the
differential of the diagram of `-Y` from `y` to `x` counts the domains of the diagram of `Y` from
`x` to `y`. -/
theorem swapPlusMinusPairing_plusDifferential (χ : Region → ℤ)
    (v : (H.swap.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.swap.minusLattice (ZMod 2))
    (b : H.Generator →₀ (ZMod 2)[X]) :
    H.swapPlusMinusPairing (ZMod 2) (H.swap.plusDifferential χ v) b =
      H.swapPlusMinusPairing (ZMod 2) v (H.minusDifferential χ b) := by
  induction v using Submodule.Quotient.induction_on with | H a => ?_
  rw [plusDifferential_mk, swapPlusMinusPairing_mk, swapPlusMinusPairing_mk]
  simp only [infinityDifferential_apply, minusDifferential_apply, minusCoefficient_swap_eq,
    Equiv.symm_apply_apply]
  simp only [Finsupp.sum_fintype, zero_mul, implies_true, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, AddMonoidAlgebra.coeff_sum, sum_apply]
  -- Index the generators of the diagram of `-Y` by those of `Y`, and exchange the two sums.
  refine (Finset.sum_congr rfl fun x _ => (Equiv.sum_comp H.swapGeneratorEquiv _).symm).trans ?_
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  -- Each summand is the same product of three Laurent polynomials, reassociated.
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    rw [mul_assoc, mul_comm (toLaurent (H.minusCoefficient χ x y))]

end Adjoint

/-! ### The graded duality -/

section Duality

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]

/-- **`HF⁺` of `-Y` is dual to `HF⁻` of `Y`, degree by degree.** For a Maslov grading `gr` of the
diagram of `Y` whose minus differential squares to zero, grade the diagram of `-Y` by the negated
grading (`TauCeti.HeegaardRegionSystem.isMaslovGrading_swap_iff`). Then `HF⁺` of the diagram of
`-Y` in degree `q` has the dimension over `𝔽₂` of `HF⁻` of the diagram of `Y` in degree `2 - q`:
`CF⁺(-Y)` is the graded dual of `CF⁻(Y)` for `TauCeti.HeegaardRegionSystem.swapPlusMinusPairing`,
which pairs degree `q` with degree `2 - q`. -/
theorem IsMaslovGrading.finrank_plusHomologyGrading_swap_piece {χ : Region → ℤ}
    (h : H.IsMaslovGrading χ gr) (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (q : ℚ) :
    finrank (ZMod 2) (((isMaslovGrading_swap_iff.mpr h).plusHomologyGrading
        ((minusDifferential_swap_comp_self_eq_zero_iff χ).mpr hd)).piece q) =
      finrank (ZMod 2) ((h.minusHomologyGrading hd).piece (2 - q)) := by
  rw [plusHomologyGrading_eq_homology, minusHomologyGrading_eq_homology]
  exact InternalGrading.finrank_homology_piece_eq_of_pairing (B := H.swapPlusMinusPairing (ZMod 2))
    (fun _ _ hv hw => eq_zero_of_forall_swapPlusMinusPairing_eq_zero_left hv fun w hw' =>
      hw w (by rwa [minusGrading_piece]))
    (fun _ _ hw hv => eq_zero_of_forall_swapPlusMinusPairing_eq_zero_right
      (by rwa [minusGrading_piece] at hw) hv)
    (fun _ => by rw [minusGrading_piece]; infer_instance) _ _ _ _
    (swapPlusMinusPairing_plusDifferential χ) q

end Duality

end HeegaardRegionSystem

end TauCeti
