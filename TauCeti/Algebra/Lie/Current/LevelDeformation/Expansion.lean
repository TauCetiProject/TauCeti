/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.Section
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Expansions in the level parameter

Let `π : A_ℏ → Û_a` be the specialization at `ℏ = 0` of the deformation in the level of the
completed enveloping algebra at the central value `a`, over a field, and let `s : Û_a → A_ℏ` be the
ordered PBW section for an ordered basis of `L` (`TauCeti.CurrentAlgebra.levelSection`). Every
`x ∈ A_ℏ` has a unique expansion

`x = ∑ⱼ ℏʲ s(xⱼ)`, with `xⱼ ∈ Û_a`,

and the coefficients `xⱼ` depend continuously on `x`. Conversely, for every sequence `(xⱼ)ⱼ` in
`Û_a` the series `∑ⱼ ℏʲ s(xⱼ)` converges, and its sum depends continuously on the sequence. So
`x ↦ (xⱼ)ⱼ` is an isomorphism of topological vector spaces from `A_ℏ` to the space of sequences in
`Û_a`
(`TauCeti.CurrentAlgebra.levelExpansion`). Multiplication by `ℏ` shifts the coefficients
(`TauCeti.CurrentAlgebra.levelCoeff_succ_levelParameter_mul`).

The coefficients are computed by the division `D x = (x - s (π x)) / ℏ`
(`TauCeti.CurrentAlgebra.levelDivision`), as `xⱼ = π (Dʲ x)`. The division is continuous by an
explicit estimate: it lowers the index of a stage kernel by at most one.

## Main definitions

* `TauCeti.CurrentAlgebra.levelDivision`: the division by `ℏ` with remainder in the image of `s`.
* `TauCeti.CurrentAlgebra.levelCoeff`: the coefficient `x ↦ xⱼ` of `ℏʲ`.
* `TauCeti.CurrentAlgebra.levelExpansion`: the topological isomorphism from `A_ℏ` to `ℕ → Û_a`.

## Main results

* `TauCeti.CurrentAlgebra.limπ_levelDivision_eq_zero`,
  `TauCeti.CurrentAlgebra.limπ_levelCoeff_eq_zero`: the estimates for division by `ℏ`.
* `TauCeti.CurrentAlgebra.eq_sum_levelParameter_pow_mul_levelSection_add`: the expansion to order
  `n` with remainder.
* `TauCeti.CurrentAlgebra.tsum_levelParameter_pow_mul_levelSection_levelCoeff`,
  `TauCeti.CurrentAlgebra.levelCoeff_tsum`: existence and uniqueness of the expansion.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §8.1.4, for the deformation of the
  completed enveloping algebra at the critical level.
-/

public section

noncomputable section

open LieAlgebra Module Topology

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)
  {ι : Type*} [LinearOrder ι] (b : Basis ι K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Aℏ" => LevelDeformation Φ hΦ hΦs a
local notation "ℏ" => levelParameter Φ hΦ hΦs a
local notation "π" => levelSpecialization Φ hΦ hΦs a
local notation "s" => levelSection Φ hΦ hΦs a b

/-! ### Division by the parameter -/

/-- Left regularity of `ℏ` as injectivity of the linear map `LinearMap.mulLeft K ℏ`. The two are
equal only by unfolding, and `LinearMap.codRestrictOfInjective_comp_apply` rewrites only with a
proof of the second form. -/
private theorem mulLeft_levelParameter_injective :
    Function.Injective (LinearMap.mulLeft K ℏ) := fun x y hxy ↦ by
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at hxy
  exact isLeftRegular_levelParameter Φ hΦ hΦs a hxy

/-- Division by `ℏ` with remainder in the image of the section, as a linear map. -/
private def levelDivisionLinear : Aℏ →ₗ[K] Aℏ :=
  LinearMap.codRestrictOfInjective
    (.id - (s).toLinearMap ∘ₗ (π).toLinearMap) (LinearMap.mulLeft K ℏ)
    (mulLeft_levelParameter_injective Φ hΦ hΦs a) fun x ↦ by
      obtain ⟨q, hq⟩ := levelSpecialization_eq_zero_iff.1
        (show π (x - s (π x)) = 0 by simp)
      exact ⟨q, hq.symm⟩

private theorem levelParameter_mul_levelDivisionLinear (x : Aℏ) :
    ℏ * levelDivisionLinear Φ hΦ hΦs a b x = x - s (π x) := by
  rw [← LinearMap.mulLeft_apply K, levelDivisionLinear,
    LinearMap.codRestrictOfInjective_comp_apply]
  simp

/-- The estimate for division by `ℏ`, for the underlying linear map. -/
private theorem limπ_levelDivisionLinear_eq_zero {n : ℕ} {x : Aℏ}
    (hx : (levelDeformationTower Φ hΦ hΦs a).limπ (n + 1) x = 0) :
    (levelDeformationTower Φ hΦ hΦs a).limπ n (levelDivisionLinear Φ hΦ hΦs a b x) = 0 := by
  refine limπ_eq_zero_of_limπ_levelParameter_mul_eq_zero ?_
  rw [levelParameter_mul_levelDivisionLinear, map_sub, hx,
    limπ_levelSection_eq_zero (limπ_levelSpecialization_eq_zero hx), sub_zero]

/-- **Division by `ℏ`** with remainder in the image of the ordered PBW section `s`: the continuous
linear map `D x = (x - s (π x)) / ℏ` on `A_ℏ`. It is characterized by
`TauCeti.CurrentAlgebra.levelParameter_mul_levelDivision`. -/
def levelDivision : Aℏ →L[K] Aℏ where
  toLinearMap := levelDivisionLinear Φ hΦ hΦs a b
  cont := by
    refine continuous_of_tendsto_nhds_zero _
      (((levelDeformationTower Φ hΦ hΦs a).hasBasis_nhds_zero.tendsto_iff
        (levelDeformationTower Φ hΦ hΦs a).hasBasis_nhds_zero).2 fun n _ ↦
          ⟨n + 1, trivial, fun x hx ↦ limπ_levelDivisionLinear_eq_zero Φ hΦ hΦs a b hx⟩)

local notation "D" => levelDivision Φ hΦ hΦs a b

variable {Φ hΦ hΦs a b}

/-- **The defining property of the division by `ℏ`**: `ℏ D x = x - s (π x)`. -/
theorem levelParameter_mul_levelDivision (x : Aℏ) : ℏ * D x = x - s (π x) :=
  levelParameter_mul_levelDivisionLinear Φ hΦ hΦs a b x

/-- The quotient `D x` is computed by any solution `q` of `ℏ q = x - s (π x)`. -/
theorem levelDivision_eq_of_mul_eq {x q : Aℏ} (h : ℏ * q = x - s (π x)) : D x = q :=
  isLeftRegular_levelParameter Φ hΦ hΦs a ((levelParameter_mul_levelDivision x).trans h.symm)

/-- **The estimate for division by `ℏ`**: it lowers the index of a stage kernel by at most one. -/
theorem limπ_levelDivision_eq_zero {n : ℕ} {x : Aℏ}
    (hx : (levelDeformationTower Φ hΦ hΦs a).limπ (n + 1) x = 0) :
    (levelDeformationTower Φ hΦ hΦs a).limπ n (D x) = 0 :=
  limπ_levelDivisionLinear_eq_zero Φ hΦ hΦs a b hx

/-- The elements `s z` have quotient zero. -/
@[simp]
theorem levelDivision_levelSection (z : Û) : D (s z) = 0 :=
  levelDivision_eq_of_mul_eq (by simp)

/-- The unit has quotient zero. -/
@[simp]
theorem levelDivision_one : D 1 = 0 := by
  simpa using levelDivision_levelSection (b := b) (1 : Û)

/-- The formal currents have quotient zero. -/
-- A pre-simplification rule, since `coe_toLevelDeformation` rewrites a subterm of the left-hand
-- side.
@[simp↓]
theorem levelDivision_toLevelDeformation_ι_ofProd (u : currentAlgebra K L) :
    D (toLevelDeformation Φ hΦ hΦs a (UniversalEnvelopingAlgebra.ι K
      (ofProd (twoCocycleOfBilinear K L Φ hΦ hΦs) (u, 0)))) = 0 := by
  rw [← levelSection_envelopingι (b := b), levelDivision_levelSection]

/-- The division by `ℏ` is a left inverse of multiplication by `ℏ`. -/
@[simp]
theorem levelDivision_levelParameter_mul (x : Aℏ) : D (ℏ * x) = x :=
  levelDivision_eq_of_mul_eq (by simp)

/-- The quotient of `ℏ` by `ℏ` is `1`. -/
@[simp]
theorem levelDivision_levelParameter : D ℏ = 1 := by
  simpa using levelDivision_levelParameter_mul (b := b) (1 : Aℏ)

/-! ### The coefficients -/

variable (Φ hΦ hΦs a b) in
/-- **The coefficient of `ℏʲ`** in the expansion `x = ∑ⱼ ℏʲ s(xⱼ)` of an element of `A_ℏ`, as a
continuous linear map `x ↦ xⱼ = π (Dʲ x)`. -/
def levelCoeff (j : ℕ) : Aℏ →L[K] Û :=
  ContinuousLinearMap.comp
    ⟨(π).toLinearMap, (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).continuous⟩ (D ^ j)

/-- The coefficient of `ℏʲ` is the specialization of the `j`-fold quotient by `ℏ`. -/
theorem levelCoeff_apply (j : ℕ) (x : Aℏ) :
    levelCoeff Φ hΦ hΦs a b j x = π ((D ^ j) x) :=
  (rfl)

/-- The constant coefficient is the specialization at `ℏ = 0`. -/
@[simp]
theorem levelCoeff_zero (x : Aℏ) : levelCoeff Φ hΦ hΦs a b 0 x = π x := by
  simp [levelCoeff_apply]

/-- The division by `ℏ` shifts the coefficients. -/
theorem levelCoeff_succ (j : ℕ) (x : Aℏ) :
    levelCoeff Φ hΦ hΦs a b (j + 1) x = levelCoeff Φ hΦ hΦs a b j (D x) := by
  rw [levelCoeff_apply, levelCoeff_apply, pow_succ, mul_apply_eq_comp]

/-- The elements `s z` have no higher coefficients. -/
@[simp]
theorem levelCoeff_succ_levelSection (j : ℕ) (z : Û) :
    levelCoeff Φ hΦ hΦs a b (j + 1) (s z) = 0 := by
  rw [levelCoeff_succ, levelDivision_levelSection, map_zero]

/-- The unit has no higher coefficients. -/
@[simp]
theorem levelCoeff_succ_one (j : ℕ) : levelCoeff Φ hΦ hΦs a b (j + 1) 1 = 0 := by
  rw [levelCoeff_succ, levelDivision_one, map_zero]

/-- The formal currents have no higher coefficients. -/
-- A pre-simplification rule, since `coe_toLevelDeformation` rewrites a subterm of the left-hand
-- side.
@[simp↓]
theorem levelCoeff_succ_toLevelDeformation_ι_ofProd (j : ℕ) (u : currentAlgebra K L) :
    levelCoeff Φ hΦ hΦs a b (j + 1) (toLevelDeformation Φ hΦ hΦs a (UniversalEnvelopingAlgebra.ι K
      (ofProd (twoCocycleOfBilinear K L Φ hΦ hΦs) (u, 0)))) = 0 := by
  rw [levelCoeff_succ, levelDivision_toLevelDeformation_ι_ofProd, map_zero]

/-- Multiplication by `ℏ` shifts the coefficients. -/
@[simp]
theorem levelCoeff_succ_levelParameter_mul (j : ℕ) (x : Aℏ) :
    levelCoeff Φ hΦ hΦs a b (j + 1) (ℏ * x) = levelCoeff Φ hΦ hΦs a b j x := by
  rw [levelCoeff_succ, levelDivision_levelParameter_mul]

/-- The coefficient of `ℏ` in `ℏ` is `1`. -/
@[simp]
theorem levelCoeff_one_levelParameter : levelCoeff Φ hΦ hΦs a b 1 ℏ = 1 := by
  simp [levelCoeff_succ 0]

/-- **The estimate for the coefficients**: if the coordinate of `x` of index `n + 1 + j` vanishes,
so does the coordinate of index `n + 1` of the coefficient of `ℏʲ`. -/
theorem limπ_levelCoeff_eq_zero {n : ℕ} (j : ℕ) {x : Aℏ}
    (hx : (levelDeformationTower Φ hΦ hΦs a).limπ (n + 1 + j) x = 0) :
    (orderQuotientTower Φ hΦ hΦs a).limπ (n + 1) (levelCoeff Φ hΦ hΦs a b j x) = 0 := by
  induction j generalizing x with
  | zero => rw [levelCoeff_zero]; exact limπ_levelSpecialization_eq_zero hx
  | succ j ih => rw [levelCoeff_succ]; exact ih (limπ_levelDivision_eq_zero hx)

/-- **The expansion in `ℏ` to order `n`**, with remainder `ℏⁿ Dⁿ x`. -/
theorem eq_sum_levelParameter_pow_mul_levelSection_add (x : Aℏ) (n : ℕ) :
    x = ∑ i ∈ Finset.range n, ℏ ^ i * s (levelCoeff Φ hΦ hΦs a b i x) + ℏ ^ n * (D ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hD : (D ^ n) x = s (levelCoeff Φ hΦ hΦs a b n x) + ℏ * (D ^ (n + 1)) x := by
      simp [levelCoeff_apply, pow_succ' (D), levelParameter_mul_levelDivision]
    rw [Finset.sum_range_succ, add_assoc, pow_succ ℏ, mul_assoc, ← mul_add, ← hD]
    exact ih

/-- **The expansion of an element of `A_ℏ` in powers of `ℏ`**, `x = ∑ⱼ ℏʲ s(xⱼ)`. -/
@[simp]
theorem tsum_levelParameter_pow_mul_levelSection_levelCoeff (x : Aℏ) :
    ∑' i, ℏ ^ i * s (levelCoeff Φ hΦ hΦs a b i x) = x := by
  refine ModuleTower.lim_ext _ fun n ↦ ?_
  conv_rhs => rw [eq_sum_levelParameter_pow_mul_levelSection_add (b := b) x n]
  rw [tsum_levelParameter_pow_mul_eq_sum_add _ n, map_add, map_add,
    limπ_levelParameter_pow_mul_eq_zero le_rfl, limπ_levelParameter_pow_mul_eq_zero le_rfl]

/-- **Uniqueness of the expansion**: the coefficients of `∑ⱼ ℏʲ s(gⱼ)` are the `gⱼ`. -/
@[simp]
theorem levelCoeff_tsum (g : ℕ → Û) (j : ℕ) :
    levelCoeff Φ hΦ hΦs a b j (∑' i, ℏ ^ i * s (g i)) = g j := by
  have h (g : ℕ → Û) : ∑' i, ℏ ^ i * s (g i) = s (g 0) + ℏ * ∑' i, ℏ ^ i * s (g (i + 1)) := by
    simpa using tsum_levelParameter_pow_mul_eq_sum_add (fun i ↦ s (g i)) 1
  induction j generalizing g with
  | zero => rw [h]; simp
  | succ j ih => rw [h, map_add, levelCoeff_succ_levelSection, zero_add,
      levelCoeff_succ_levelParameter_mul, ih]

variable (Φ hΦ hΦs a b) in
/-- The expansion in powers of `ℏ`, as a linear equivalence. -/
private def levelExpansionLinear : Aℏ ≃ₗ[K] (ℕ → Û) where
  toLinearMap := LinearMap.pi fun j ↦ (levelCoeff Φ hΦ hΦs a b j).toLinearMap
  invFun g := ∑' i, ℏ ^ i * s (g i)
  left_inv x := tsum_levelParameter_pow_mul_levelSection_levelCoeff x
  right_inv g := funext fun j ↦ levelCoeff_tsum g j

private theorem levelExpansionLinear_symm_apply (g : ℕ → Û) :
    (levelExpansionLinear Φ hΦ hΦs a b).symm g = ∑' i, ℏ ^ i * s (g i) :=
  (rfl)

variable (Φ hΦ hΦs a b) in
/-- **The expansion in powers of `ℏ` as a topological isomorphism**: sending `x` to the
sequence of its coefficients is an isomorphism of topological vector spaces from `A_ℏ` to the space
of sequences in `Û_a`, with inverse `g ↦ ∑ⱼ ℏʲ s(gⱼ)`. -/
def levelExpansion : Aℏ ≃L[K] (ℕ → Û) where
  toLinearEquiv := levelExpansionLinear Φ hΦ hΦs a b
  continuous_toFun := continuous_pi fun j ↦ (levelCoeff Φ hΦ hΦs a b j).continuous
  continuous_invFun := by
    refine continuous_of_tendsto_nhds_zero (levelExpansionLinear Φ hΦ hΦs a b).symm
      ((levelDeformationTower Φ hΦ hΦs a).hasBasis_nhds_zero.tendsto_right_iff.2 fun n _ ↦ ?_)
    -- Only the first `n` terms of the series contribute to the coordinate of index `n`.
    have hP : Continuous fun g : ℕ → Û ↦ ∑ i ∈ Finset.range n, ℏ ^ i * s (g i) := by fun_prop
    have h0 := hP.tendsto 0 ((levelDeformationTower Φ hΦ hΦs a).isOpen_ker_limπ n |>.mem_nhds
      (by simp))
    filter_upwards [h0] with g hg
    rw [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker] at hg
    rw [SetLike.mem_coe, LinearMap.mem_ker, levelExpansionLinear_symm_apply,
      tsum_levelParameter_pow_mul_eq_sum_add _ n, map_add,
      limπ_levelParameter_pow_mul_eq_zero le_rfl, add_zero, hg]

/-- The expansion is the sequence of the coefficients. -/
@[simp]
theorem levelExpansion_apply (x : Aℏ) (j : ℕ) :
    levelExpansion Φ hΦ hΦs a b x j = levelCoeff Φ hΦ hΦs a b j x :=
  (rfl)

/-- The inverse of the expansion sums the power series. -/
@[simp]
theorem levelExpansion_symm_apply (g : ℕ → Û) :
    (levelExpansion Φ hΦ hΦs a b).symm g = ∑' i, ℏ ^ i * s (g i) :=
  (rfl)

end TauCeti.CurrentAlgebra
