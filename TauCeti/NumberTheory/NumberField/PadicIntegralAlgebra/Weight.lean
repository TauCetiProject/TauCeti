/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Prod
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.Topology.Algebra.Algebra.Norm
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.CompactOpen

/-!
# Geometric and arithmetic Hilbert weights and the inverse-norm pullback

Let `K` be a number field, `p` a prime, and `O_p = ℤ_p ⊗[ℤ] 𝓞 K` the integral `p`-adic algebra
(`TauCeti.NumberField.PadicIntegralAlgebra K p`). For any topological monoid `R`:

* a **geometric weight** over `R` is a continuous character `κ : O_pˣ →ₜ* Rˣ`
  (`TauCeti.NumberField.PadicIntegralAlgebra.GeometricWeight K p R`);
* an **arithmetic weight** over `R` is a continuous character `χ : O_pˣ × ℤ_pˣ →ₜ* Rˣ`
  (`TauCeti.NumberField.PadicIntegralAlgebra.ArithmeticWeight K p R`).

When `R` is a commutative topological monoid with continuous multiplication, arithmetic weights
correspond multiplicatively to pairs `(w, t)` of a geometric weight `w : O_pˣ →ₜ* Rˣ` and a
central weight `t : ℤ_pˣ →ₜ* Rˣ`, via `ContinuousMonoidHom.coprod` and
`ContinuousMonoidHom.coprodEquiv`.

The norm `N_p : O_p → ℤ_p` is continuous for the module topology (`TauCeti.continuous_algebraNorm`),
so it induces a continuous homomorphism `normUnitsContinuous : O_pˣ →ₜ* ℤ_pˣ` preserving the
principal unit filtrations (`normUnitsContinuous_mem_unitsPrincipal`). The **inverse-norm group
homomorphism** (`TauCeti.NumberField.PadicIntegralAlgebra.inverseNormHom K p`) is

```text
O_pˣ →ₜ* O_pˣ × ℤ_pˣ,      x ↦ (x ^ 2, N_p(x)⁻¹).
```

Precomposing an arithmetic weight `χ` with `inverseNormHom K p` defines the continuous **weight
pullback** `inverseNormPullback K p R : ArithmeticWeight K p R →ₜ* GeometricWeight K p R`. On a
pair `(w, t)` it produces the geometric weight

```text
κ(x) = w(x) ^ 2 · t(N_p(x))⁻¹      (`inverseNormPullback_coprod`).
```

After extending scalars to a characteristic-zero topological field `E` over `ℤ_p` in which `K`
splits, every embedding `σ : K →+* E` lifts continuously to a character of `O_pˣ`
(`liftUnitsHom`), giving the **algebraic weights** `x ↦ ∏_σ σ(x) ^ k_σ` (`algebraicWeight`).
The norm character is the parallel algebraic weight with exponent `1` (`algebraicWeight_const`),
so pulling back an algebraic arithmetic pair `(a_σ, v)` yields the algebraic geometric weight with
exponents `2 a_σ - v` (`inverseNormPullback_coprod_algebraicWeight`).

On a global unit `η ∈ (𝓞 K)ˣ` of norm `1` — in particular on every totally positive unit
(`inverseNormPullback_coprod_unitsMap_algebraMap_of_isTotallyPositive`) and on every congruence
unit `η ≡ 1 (mod N 𝓞 K)` for an integer `N` not dividing `2`, such as `N ≥ 4`, with no
total-positivity or prime-to-`p` hypothesis
(`inverseNormPullback_coprod_unitsMap_algebraMap_of_congruent_one`) — the norm coordinate is `1`,
so the central weight factor `t` cancels and `κ(1 ⊗ η) = w(1 ⊗ η) ^ 2`. When `N(η) = -1`, the
central factor contributes `t(-1)⁻¹`
(`inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_neg_one`).

For `K = ℚ`, the canonical equivalence `O_p ≃ₐ[ℤ_p] ℤ_p` (`ratAlgEquiv`) induces a continuous
isomorphism `O_pˣ ≃ₜ* ℤ_pˣ` (`ratUnitsEquiv`) identifying `normUnitsContinuous ℚ p` with the
identity, `inverseNormHom ℚ p` with `a ↦ (a ^ 2, a⁻¹)`, and `GeometricWeight ℚ p R` with
`TauCeti.WeightSpace p R` (`geometricWeightRatEquiv`).

## Main definitions

* `TauCeti.NumberField.PadicIntegralAlgebra.GeometricWeight`: continuous characters `O_pˣ →ₜ* Rˣ`.
* `TauCeti.NumberField.PadicIntegralAlgebra.ArithmeticWeight`: continuous characters
  `O_pˣ × ℤ_pˣ →ₜ* Rˣ`.
* `TauCeti.NumberField.PadicIntegralAlgebra.normUnitsContinuous`: the continuous norm on units
  `O_pˣ →ₜ* ℤ_pˣ`.
* `TauCeti.NumberField.PadicIntegralAlgebra.inverseNormHom`: the continuous homomorphism
  `x ↦ (x ^ 2, N_p(x)⁻¹)`.
* `TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback`: precomposition by
  `inverseNormHom`, as a continuous homomorphism
  `ArithmeticWeight K p R →ₜ* GeometricWeight K p R`.
* `TauCeti.NumberField.PadicIntegralAlgebra.liftUnitsHom`: the continuous character `O_pˣ →ₜ* Eˣ`
  induced by a ring homomorphism `𝓞 K →+* E`.
* `TauCeti.NumberField.PadicIntegralAlgebra.algebraicWeight`: the algebraic geometric weight
  `x ↦ ∏_σ σ(x) ^ k_σ`.
* `TauCeti.NumberField.PadicIntegralAlgebra.ratAlgEquiv`,
  `TauCeti.NumberField.PadicIntegralAlgebra.ratUnitsEquiv`,
  `TauCeti.NumberField.PadicIntegralAlgebra.geometricWeightRatEquiv`: the `K = ℚ` identifications
  with `ℤ_p`, `ℤ_pˣ`, and `TauCeti.WeightSpace p R`.

## Main results

* `TauCeti.NumberField.PadicIntegralAlgebra.normUnitsContinuous_mem_unitsPrincipal`:
  `N_p` maps the principal unit group `H_r` into `1 + pʳ ℤ_p`.
* `TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod`:
  `κ = w ^ 2 * (t ∘ N_p)⁻¹`.
* `PadicIntegralAlgebra.inverseNormPullback_coprod_unitsMap_algebraMap_of_congruent_one`:
  cancellation of the central weight factor on congruence units `η ≡ 1 (mod N)`.
* `TauCeti.NumberField.PadicIntegralAlgebra.algebraicWeight_const`: over a splitting field, the
  norm character to the `v`-th power is the parallel algebraic weight `v`.
* `TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod_algebraicWeight`:
  pulling back an algebraic arithmetic weight `(a_σ, v)` gives exponents `2 a_σ - v`.

## References

* C. Birkbeck, B. Heuer, C. Williams, *Overconvergent Hilbert modular forms via perfectoid
  modular varieties*, Ann. Inst. Fourier 73 (2023), §6.1 (Definitions 6.1–6.2, pp. 1756–1757) and
  §9.1 (pp. 1780–1782).
* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2 (pp. 6–9).
-/

public section

open scoped NumberField

namespace TauCeti.NumberField.PadicIntegralAlgebra

/-! ### Geometric and arithmetic weights -/

section Weights

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]

/-- A **geometric Hilbert weight** over `R`: a continuous character `O_pˣ →ₜ* Rˣ`. -/
abbrev GeometricWeight (R : Type*) [Monoid R] [TopologicalSpace R] : Type _ :=
  (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ

/-- An **arithmetic Hilbert weight** over `R`: a continuous character `O_pˣ × ℤ_pˣ →ₜ* Rˣ`.
When `R` is commutative with continuous multiplication, arithmetic weights correspond to pairs
`(w, t)` of a geometric weight `w` and a `ℤ_pˣ`-weight `t` via `ContinuousMonoidHom.coprod` and
`ContinuousMonoidHom.coprodEquiv`. -/
abbrev ArithmeticWeight (R : Type*) [Monoid R] [TopologicalSpace R] : Type _ :=
  (PadicIntegralAlgebra K p)ˣ × ℤ_[p]ˣ →ₜ* Rˣ

end Weights

/-! ### The continuous norm on `O_pˣ` -/

section NormUnits

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]

/-- The **continuous norm on units** `N_p : O_pˣ →ₜ* ℤ_pˣ`, given by `TauCeti.Algebra.normUnits`
equipped with continuity from the module topology on `O_p`. -/
noncomputable def normUnitsContinuous : (PadicIntegralAlgebra K p)ˣ →ₜ* ℤ_[p]ˣ :=
  ContinuousMonoidHom.unitsMap
    ⟨Algebra.norm ℤ_[p], TauCeti.continuous_algebraNorm ℤ_[p] (PadicIntegralAlgebra K p)⟩

variable {K p}

@[simp]
theorem toMonoidHom_normUnitsContinuous :
    (normUnitsContinuous K p : (PadicIntegralAlgebra K p)ˣ →* ℤ_[p]ˣ) =
      TauCeti.Algebra.normUnits ℤ_[p] :=
  MonoidHom.ext fun x ↦ Units.ext <| by simp [normUnitsContinuous]

theorem normUnitsContinuous_apply (x : (PadicIntegralAlgebra K p)ˣ) :
    normUnitsContinuous K p x = TauCeti.Algebra.normUnits ℤ_[p] x :=
  Units.ext <| by simp [normUnitsContinuous]

@[simp]
theorem coe_normUnitsContinuous_apply (x : (PadicIntegralAlgebra K p)ˣ) :
    (normUnitsContinuous K p x : ℤ_[p]) = Algebra.norm ℤ_[p] (x : PadicIntegralAlgebra K p) := by
  simp [normUnitsContinuous]

/-- The norm maps the principal unit group `H_r = 1 + pʳ O_p` into the principal unit group
`1 + pʳ ℤ_p`. -/
theorem normUnitsContinuous_mem_unitsPrincipal {r : ℕ} {u : (PadicIntegralAlgebra K p)ˣ}
    (hu : u ∈ principalUnits K p r) :
    normUnitsContinuous K p u ∈ TauCeti.unitsPrincipal p r := by
  rw [TauCeti.mem_unitsPrincipal_iff, coe_normUnitsContinuous_apply, ← Ideal.mem_span_singleton]
  have h1 : (1 : ℤ_[p]) = Algebra.norm ℤ_[p] (1 : PadicIntegralAlgebra K p) :=
    (map_one (Algebra.norm ℤ_[p] : PadicIntegralAlgebra K p →* ℤ_[p])).symm
  rw [h1]
  refine Algebra.norm_sub_norm_mem_of_sub_mem_map ?_
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.mem_span_singleton]
  exact mem_principalUnits_iff.mp hu

section NumberField

variable [NumberField K]

/-- On a scalar unit `a ∈ ℤ_pˣ`, the norm is `a ^ [K : ℚ]`. -/
@[simp]
theorem normUnitsContinuous_unitsMap_algebraMap_padicInt (a : ℤ_[p]ˣ) :
    normUnitsContinuous K p
        (Units.map (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) : ℤ_[p] →* _) a) =
      a ^ Module.finrank ℚ K := by
  rw [normUnitsContinuous_apply, ← finrank_eq K p]
  exact TauCeti.Algebra.normUnits_unitsMap_algebraMap ℤ_[p] a

/-- The norm of `-1 ∈ O_pˣ` is `(-1) ^ [K : ℚ]`. -/
@[simp]
theorem normUnitsContinuous_neg_one :
    normUnitsContinuous K p (-1) = (-1 : ℤ_[p]ˣ) ^ Module.finrank ℚ K := by
  have h : (-1 : (PadicIntegralAlgebra K p)ˣ) =
      Units.map (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) : ℤ_[p] →* _) (-1) :=
    Units.ext (by simp)
  rw [h, normUnitsContinuous_unitsMap_algebraMap_padicInt]

/-- On the image of a global unit `u ∈ (𝓞 K)ˣ`, the norm is `N_{K/ℚ}(u)` read in `ℤ_pˣ`. -/
@[simp]
theorem normUnitsContinuous_unitsMap_algebraMap_ringOfIntegers (u : (𝓞 K)ˣ) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      Units.map (Int.castRingHom ℤ_[p] : ℤ →* ℤ_[p]) (TauCeti.Algebra.normUnits ℤ u) := by
  rw [normUnitsContinuous_apply]
  exact normUnits_unitsMap_algebraMap K p u

/-- A global unit of norm `1` has norm `1` in `O_pˣ`. -/
theorem normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one {u : (𝓞 K)ˣ}
    (hu : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) = 1 :=
  Units.ext <| by simp [hu]

/-- A global unit of norm `-1` has norm `-1` in `O_pˣ`. -/
theorem normUnitsContinuous_unitsMap_algebraMap_eq_neg_one_of_norm_eq_neg_one {u : (𝓞 K)ˣ}
    (hu : Algebra.norm ℤ (u : 𝓞 K) = -1) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) = -1 :=
  Units.ext <| by simp [hu]

/-- A totally positive global unit has norm `1` in `O_pˣ`. -/
theorem normUnitsContinuous_unitsMap_algebraMap_of_isTotallyPositive {u : (𝓞 K)ˣ}
    (hu : NumberField.IsTotallyPositive ((u : 𝓞 K) : K)) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) = 1 :=
  normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one
    (Units.norm_eq_one_of_isTotallyPositive u hu)

/-- A global unit congruent to `1` modulo an integer `N` not dividing `2` (in particular any
`N ≥ 4`) has norm `1` in `O_pˣ`, with no total-positivity or prime-to-`p` hypothesis. -/
theorem normUnitsContinuous_unitsMap_algebraMap_of_congruent_one {u : (𝓞 K)ˣ} {N : ℤ}
    (hN : ¬ N ∣ (2 : ℤ)) (hu : (u : 𝓞 K) - 1 ∈ Ideal.span {(N : 𝓞 K)}) :
    normUnitsContinuous K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) = 1 :=
  normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one
    (Units.norm_eq_one_of_congruent_one u hN hu)

end NumberField

end NormUnits

/-! ### The inverse-norm homomorphism and weight pullback -/

section InverseNorm

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- The **inverse-norm group homomorphism** `O_pˣ →ₜ* O_pˣ × ℤ_pˣ`, `x ↦ (x ^ 2, N_p(x)⁻¹)`.
Pulling back an arithmetic weight `(w, t)` along this homomorphism gives the geometric weight
`κ(x) = w(x) ^ 2 · t(N_p(x))⁻¹`. -/
noncomputable def inverseNormHom :
    (PadicIntegralAlgebra K p)ˣ →ₜ* (PadicIntegralAlgebra K p)ˣ × ℤ_[p]ˣ :=
  (ContinuousMonoidHom.id _ ^ 2).prod (normUnitsContinuous K p)⁻¹

variable {K p}

@[simp]
theorem inverseNormHom_apply (x : (PadicIntegralAlgebra K p)ˣ) :
    inverseNormHom K p x = (x ^ 2, (normUnitsContinuous K p x)⁻¹) := by
  simp [inverseNormHom]

@[simp]
theorem fst_comp_inverseNormHom :
    (ContinuousMonoidHom.fst _ _).comp (inverseNormHom K p) =
      ContinuousMonoidHom.id (PadicIntegralAlgebra K p)ˣ ^ 2 :=
  ContinuousMonoidHom.ext fun x ↦ by simp

@[simp]
theorem snd_comp_inverseNormHom :
    (ContinuousMonoidHom.snd _ _).comp (inverseNormHom K p) = (normUnitsContinuous K p)⁻¹ :=
  ContinuousMonoidHom.ext fun x ↦ by simp

theorem inverseNormHom_neg_one :
    inverseNormHom K p (-1) = (1, (-1 : ℤ_[p]ˣ) ^ Module.finrank ℚ K) := by
  simp [Units.ext_iff]

/-- On a scalar unit `a ∈ ℤ_pˣ`, the inverse-norm map sends `a` to `(a ^ 2, a ^ (-[K : ℚ]))`. -/
theorem inverseNormHom_unitsMap_algebraMap_padicInt (a : ℤ_[p]ˣ) :
    inverseNormHom K p
        (Units.map (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) : ℤ_[p] →* _) a) =
      (Units.map (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) : ℤ_[p] →* _) (a ^ 2),
        (a ^ Module.finrank ℚ K)⁻¹) := by
  simp [map_pow]

/-- On the image of a global unit `u ∈ (𝓞 K)ˣ` of norm `1`, the second coordinate of
`inverseNormHom` is `1`. -/
theorem inverseNormHom_unitsMap_algebraMap_of_norm_eq_one {u : (𝓞 K)ˣ}
    (hu : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    inverseNormHom K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) (u ^ 2), 1) := by
  simp [normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one hu, map_pow]

/-- `inverseNormHom` maps the principal unit group `H_r` into `H_r × U^(r)`. -/
theorem inverseNormHom_mem_principalUnits_prod {r : ℕ} {u : (PadicIntegralAlgebra K p)ˣ}
    (hu : u ∈ principalUnits K p r) :
    inverseNormHom K p u ∈ (principalUnits K p r).prod (TauCeti.unitsPrincipal p r) := by
  rw [Subgroup.mem_prod]
  exact ⟨by simpa using Subgroup.pow_mem _ hu 2,
    by simpa using Subgroup.inv_mem _ (normUnitsContinuous_mem_unitsPrincipal hu)⟩

variable (K p)

/-- **Weight pullback along the inverse-norm homomorphism**: precomposing an arithmetic weight
`χ : O_pˣ × ℤ_pˣ →ₜ* Rˣ` with `x ↦ (x ^ 2, N_p(x)⁻¹)` produces a geometric weight `O_pˣ →ₜ* Rˣ`,
as a continuous group homomorphism for the compact-open topology. -/
noncomputable def inverseNormPullback (R : Type*) [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] : ArithmeticWeight K p R →ₜ* GeometricWeight K p R :=
  ContinuousMonoidHom.compLeft Rˣ (inverseNormHom K p)

variable {K p}

section Pullback

variable {R : Type*} [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]

@[simp]
theorem inverseNormPullback_apply (χ : ArithmeticWeight K p R)
    (x : (PadicIntegralAlgebra K p)ˣ) :
    inverseNormPullback K p R χ x = χ (x ^ 2, (normUnitsContinuous K p x)⁻¹) := by
  simp [inverseNormPullback]

/-- **Two-character evaluation formula.** Pulling back the arithmetic weight `(w, t)` gives the
geometric weight `κ = w ^ 2 * (t ∘ N_p)⁻¹`. -/
@[simp]
theorem inverseNormPullback_coprod (w : GeometricWeight K p R) (t : WeightSpace p R) :
    inverseNormPullback K p R (w.coprod t) =
      w ^ 2 * (t.comp (normUnitsContinuous K p))⁻¹ :=
  ContinuousMonoidHom.ext fun x ↦ by simp

/-- Pulling back a weight with trivial central coordinate gives `w ^ 2`. -/
theorem inverseNormPullback_coprod_one (w : GeometricWeight K p R) :
    inverseNormPullback K p R (w.coprod (1 : WeightSpace p R)) = w ^ 2 :=
  ContinuousMonoidHom.ext fun x ↦ by simp

/-- **Pure norm-character formula.** Pulling back a weight with trivial first coordinate gives
`(t ∘ N_p)⁻¹`. -/
theorem inverseNormPullback_one_coprod (t : WeightSpace p R) :
    inverseNormPullback K p R ((1 : GeometricWeight K p R).coprod t) =
      (t.comp (normUnitsContinuous K p))⁻¹ := by
  simp

/-- Weight pullback commutes with postcomposition by any continuous homomorphism of unit groups
(in particular with `ContinuousMonoidHom.unitsMap` of a continuous ring homomorphism). -/
theorem comp_inverseNormPullback {S : Type*} [CommMonoid S] [TopologicalSpace S] [ContinuousMul S]
    (φ : Rˣ →ₜ* Sˣ) (χ : ArithmeticWeight K p R) :
    φ.comp (inverseNormPullback K p R χ) = inverseNormPullback K p S (φ.comp χ) :=
  ContinuousMonoidHom.ext fun x ↦ by simp

/-- On a global unit of norm `1`, weight pullback kills the second coordinate. -/
theorem inverseNormPullback_unitsMap_algebraMap_of_norm_eq_one (χ : ArithmeticWeight K p R)
    {u : (𝓞 K)ˣ} (hu : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    inverseNormPullback K p R χ
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      χ (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) (u ^ 2), 1) := by
  rw [inverseNormPullback, ContinuousMonoidHom.compLeft_apply, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, inverseNormHom_unitsMap_algebraMap_of_norm_eq_one hu]

/-- On a global unit of norm `1`, the central weight factor cancels: `κ(1 ⊗ u) = w(1 ⊗ u) ^ 2`. -/
theorem inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_one (w : GeometricWeight K p R)
    (t : WeightSpace p R) {u : (𝓞 K)ˣ} (hu : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    inverseNormPullback K p R (w.coprod t)
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      w (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) ^ 2 := by
  simp [normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one hu]

/-- On a global unit of norm `-1`, the central weight factor contributes `t(-1)⁻¹`. -/
theorem inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_neg_one
    (w : GeometricWeight K p R) (t : WeightSpace p R) {u : (𝓞 K)ˣ}
    (hu : Algebra.norm ℤ (u : 𝓞 K) = -1) :
    inverseNormPullback K p R (w.coprod t)
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      w (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) ^ 2 *
        (t (-1))⁻¹ := by
  simp [normUnitsContinuous_unitsMap_algebraMap_eq_neg_one_of_norm_eq_neg_one hu]

/-- On a totally positive global unit, the central weight factor cancels:
`κ(1 ⊗ u) = w(1 ⊗ u) ^ 2`. -/
theorem inverseNormPullback_coprod_unitsMap_algebraMap_of_isTotallyPositive
    (w : GeometricWeight K p R) (t : WeightSpace p R) {u : (𝓞 K)ˣ}
    (hu : NumberField.IsTotallyPositive ((u : 𝓞 K) : K)) :
    inverseNormPullback K p R (w.coprod t)
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      w (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) ^ 2 :=
  inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_one w t
    (Units.norm_eq_one_of_isTotallyPositive u hu)

/-- **Cancellation of the central weight factor on congruence units.** For any integer `N` not
dividing `2` (in particular any `N ≥ 4`) and any global unit `u ≡ 1 (mod N 𝓞 K)`, weight pullback
kills the second coordinate without a total-positivity or prime-to-`p` hypothesis. -/
theorem inverseNormPullback_unitsMap_algebraMap_of_congruent_one (χ : ArithmeticWeight K p R)
    {u : (𝓞 K)ˣ} {N : ℤ} (hN : ¬ N ∣ (2 : ℤ)) (hu : (u : 𝓞 K) - 1 ∈ Ideal.span {(N : 𝓞 K)}) :
    inverseNormPullback K p R χ
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      χ (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) (u ^ 2), 1) :=
  inverseNormPullback_unitsMap_algebraMap_of_norm_eq_one χ
    (Units.norm_eq_one_of_congruent_one u hN hu)

/-- **Cancellation of the central weight factor on congruence units (pair form).** For any integer
`N` not dividing `2` (in particular any `N ≥ 4`) and any global unit `u ≡ 1 (mod N 𝓞 K)`,
`κ(1 ⊗ u) = w(1 ⊗ u) ^ 2`, independent of `t`, with no total-positivity or prime-to-`p`
hypothesis. -/
theorem inverseNormPullback_coprod_unitsMap_algebraMap_of_congruent_one
    (w : GeometricWeight K p R) (t : WeightSpace p R) {u : (𝓞 K)ˣ} {N : ℤ}
    (hN : ¬ N ∣ (2 : ℤ)) (hu : (u : 𝓞 K) - 1 ∈ Ideal.span {(N : 𝓞 K)}) :
    inverseNormPullback K p R (w.coprod t)
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      w (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) ^ 2 :=
  inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_one w t
    (Units.norm_eq_one_of_congruent_one u hN hu)

end Pullback

end InverseNorm

/-! ### Algebraic weights and the exponent formula `2 a_σ - v` -/

section AlgebraicWeights

section LiftContinuous

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] {E : Type*} [CommRing E] [Algebra ℤ_[p] E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℤ_[p] E]

/-- Every `ℤ_p`-algebra homomorphism `O_p →ₐ[ℤ_p] E` induced by `σ : 𝓞 K →+* E` is continuous for
the module topology on `O_p`. -/
@[continuity, fun_prop]
theorem continuous_liftEquiv (σ : 𝓞 K →+* E) : Continuous (liftEquiv K p E σ) :=
  IsModuleTopology.continuous_of_linearMap (liftEquiv K p E σ).toLinearMap

/-- The continuous character `O_pˣ →ₜ* Eˣ` induced by a ring homomorphism `σ : 𝓞 K →+* E` via
`liftEquiv`. -/
noncomputable def liftUnitsHom (σ : 𝓞 K →+* E) : GeometricWeight K p E where
  toMonoidHom := Units.map (liftEquiv K p E σ : PadicIntegralAlgebra K p →* E)
  continuous_toFun := Continuous.units_map _ (continuous_liftEquiv σ)

@[simp]
theorem coe_liftUnitsHom_apply (σ : 𝓞 K →+* E) (x : (PadicIntegralAlgebra K p)ˣ) :
    (liftUnitsHom (K := K) (p := p) σ x : E) = liftEquiv K p E σ x :=
  (rfl)

end LiftContinuous

section SplittingField

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  (E : Type*) [Field E] [CharZero E] [Algebra ℤ_[p] E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousMul E] [ContinuousSMul ℤ_[p] E]

/-- The **algebraic geometric weight** `x ↦ ∏_σ σ(x) ^ k_σ` on `O_pˣ` with integer exponents
`k : (K →+* E) → ℤ`, valued in a characteristic-zero topological `ℤ_p`-algebra field `E`. -/
noncomputable def algebraicWeight (k : (K →+* E) → ℤ) : GeometricWeight K p E :=
  ∏ σ : K →+* E, liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) ^ k σ

variable {K p E}

theorem algebraicWeight_apply (k : (K →+* E) → ℤ) (x : (PadicIntegralAlgebra K p)ˣ) :
    algebraicWeight K p E k x =
      ∏ σ : K →+* E, liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) x ^ k σ := by
  simp only [algebraicWeight, prod_apply, ContinuousMonoidHom.zpow_apply]

@[simp]
theorem coe_algebraicWeight_apply (k : (K →+* E) → ℤ) (x : (PadicIntegralAlgebra K p)ˣ) :
    (algebraicWeight K p E k x : E) =
      ∏ σ : K →+* E, (liftEquiv K p E (σ.comp (algebraMap (𝓞 K) K)) x) ^ k σ := by
  rw [algebraicWeight_apply, ← Units.coeHom_apply, map_prod]
  simp [Units.val_zpow_eq_zpow_val]

@[simp]
theorem algebraicWeight_zero : algebraicWeight K p E 0 = 1 :=
  ContinuousMonoidHom.ext fun x ↦ by simp [algebraicWeight_apply]

@[simp]
theorem algebraicWeight_add (k l : (K →+* E) → ℤ) :
    algebraicWeight K p E (k + l) = algebraicWeight K p E k * algebraicWeight K p E l :=
  ContinuousMonoidHom.ext fun x ↦ by
    simp [algebraicWeight_apply, zpow_add, Finset.prod_mul_distrib]

@[simp]
theorem algebraicWeight_neg (k : (K →+* E) → ℤ) :
    algebraicWeight K p E (-k) = (algebraicWeight K p E k)⁻¹ :=
  ContinuousMonoidHom.ext fun x ↦ by
    simp [algebraicWeight_apply, zpow_neg, Finset.prod_inv_distrib]

@[simp]
theorem algebraicWeight_sub (k l : (K →+* E) → ℤ) :
    algebraicWeight K p E (k - l) =
      algebraicWeight K p E k / algebraicWeight K p E l := by
  rw [sub_eq_add_neg, algebraicWeight_add, algebraicWeight_neg, div_eq_mul_inv]

theorem algebraicWeight_zsmul (m : ℤ) (k : (K →+* E) → ℤ) :
    algebraicWeight K p E (m • k) = algebraicWeight K p E k ^ m :=
  ContinuousMonoidHom.ext fun x ↦ by
    simp [algebraicWeight_apply, ContinuousMonoidHom.zpow_apply, Finset.prod_zpow, zpow_mul',
      mul_comm]

@[simp]
theorem algebraicWeight_single [DecidableEq (K →+* E)] (σ : K →+* E) (m : ℤ) :
    algebraicWeight K p E (Pi.single σ m) =
      liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) ^ m :=
  ContinuousMonoidHom.ext fun x ↦ by
    rw [algebraicWeight_apply,
      Finset.prod_eq_single σ (fun τ _ hτ ↦ by rw [Pi.single_eq_of_ne hτ, zpow_zero]) (by simp),
      Pi.single_eq_same, ContinuousMonoidHom.zpow_apply]

/-- **The norm character as a parallel algebraic weight.** When `K` splits in `E`, raising the
`ℤ_p`-algebra structure map composed with `N_p` to the `v`-th power gives the parallel algebraic
weight with exponent `v` at every embedding. -/
theorem algebraicWeight_const (hE : Module.finrank ℚ K ≤ Fintype.card (K →+* E)) (v : ℤ) :
    algebraicWeight K p E (fun _ ↦ v) =
      (ContinuousMonoidHom.unitsMap
          ⟨(algebraMap ℤ_[p] E : ℤ_[p] →* E), continuous_algebraMap ℤ_[p] E⟩ ^ v).comp
        (normUnitsContinuous K p) := by
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  rw [coe_algebraicWeight_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val,
    ContinuousMonoidHom.coe_unitsMap_apply, ContinuousMonoidHom.coe_mk,
    MonoidHom.coe_ofClass, coe_normUnitsContinuous_apply,
    algebraMap_norm_eq_prod_embeddings K p hE, Finset.prod_zpow]

/-- **Algebraic weight pullback formula.** When `K` splits in `E`, pulling back the algebraic
arithmetic weight `(a_σ, v)` along the inverse-norm homomorphism produces the algebraic geometric
weight with exponents `2 a_σ - v`. -/
theorem inverseNormPullback_coprod_algebraicWeight
    (hE : Module.finrank ℚ K ≤ Fintype.card (K →+* E)) (a : (K →+* E) → ℤ) (v : ℤ) :
    inverseNormPullback K p E
        ((algebraicWeight K p E a).coprod
          (ContinuousMonoidHom.unitsMap
            ⟨(algebraMap ℤ_[p] E : ℤ_[p] →* E), continuous_algebraMap ℤ_[p] E⟩ ^ v)) =
      algebraicWeight K p E fun σ ↦ 2 * a σ - v := by
  rw [inverseNormPullback_coprod, ← algebraicWeight_const hE v, ← algebraicWeight_neg,
    pow_two, ← algebraicWeight_add, ← algebraicWeight_add]
  congr 1
  ext σ
  simp [two_mul, sub_eq_add_neg]

end SplittingField

section NormedField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {E : Type*} [NormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E] [Algebra ℤ_[p] E]
  [IsScalarTower ℤ_[p] ℚ_[p] E] [ContinuousSMul ℤ_[p] E]

/-- Over a normed `ℚ_p`-algebra field `E` in which `K` splits, pulling back the algebraic
arithmetic weight `(a_σ, WeightSpace.inclusion E ^ v)` gives the algebraic geometric weight with
exponents `2 a_σ - v`. -/
theorem inverseNormPullback_coprod_algebraicWeight_inclusion
    (hE : Module.finrank ℚ K ≤ Fintype.card (K →+* E)) (a : (K →+* E) → ℤ) (v : ℤ) :
    inverseNormPullback K p E
        ((algebraicWeight K p E a).coprod (WeightSpace.inclusion E ^ v)) =
      algebraicWeight K p E fun σ ↦ 2 * a σ - v := by
  have hincl : WeightSpace.inclusion (p := p) E = ContinuousMonoidHom.unitsMap
      ⟨(algebraMap ℤ_[p] E : ℤ_[p] →* E), continuous_algebraMap ℤ_[p] E⟩ := by
    refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
    rw [WeightSpace.coe_inclusion_apply, ContinuousMonoidHom.coe_unitsMap_apply,
      ContinuousMonoidHom.coe_mk, MonoidHom.coe_ofClass, TauCeti.padicIntAlgebraMap_apply,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] E]
    rfl
  rw [hincl]
  exact inverseNormPullback_coprod_algebraicWeight hE a v

end NormedField

end AlgebraicWeights

/-! ### The `K = ℚ` specialization -/

section Rat

variable (p : ℕ) [Fact p.Prime]

/-- For `K = ℚ`, the integral `p`-adic algebra `ℤ_p ⊗[ℤ] 𝓞 ℚ` is canonically isomorphic as a
`ℤ_p`-algebra to `ℤ_p`. -/
noncomputable def ratAlgEquiv : PadicIntegralAlgebra ℚ p ≃ₐ[ℤ_[p]] ℤ_[p] :=
  AlgEquiv.ofAlgHom
    (liftEquiv ℚ p ℤ_[p] ((Int.castRingHom ℤ_[p]).comp Rat.ringOfIntegersEquiv.toRingHom))
    (Algebra.ofId ℤ_[p] (PadicIntegralAlgebra ℚ p))
    (AlgHom.ext fun a ↦ by simp)
    (algHom_ext fun x ↦ by
      have hx : x = ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) :=
        (Rat.ringOfIntegersEquiv.symm_apply_apply x).symm.trans
          (map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv x))
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        liftEquiv_apply_algebraMap, RingHom.coe_comp, eq_intCast, Algebra.ofId_apply]
      conv_rhs => rw [hx]
      simp)

@[simp]
theorem ratAlgEquiv_symm_apply (a : ℤ_[p]) :
    (ratAlgEquiv p).symm a = algebraMap ℤ_[p] (PadicIntegralAlgebra ℚ p) a :=
  (rfl)

@[simp]
theorem ratAlgEquiv_algebraMap_ringOfIntegers (x : 𝓞 ℚ) :
    ratAlgEquiv p (algebraMap (𝓞 ℚ) (PadicIntegralAlgebra ℚ p) x) =
      (Rat.ringOfIntegersEquiv x : ℤ_[p]) := by
  simp [ratAlgEquiv]

/-- For `K = ℚ`, the continuous isomorphism of unit groups `O_pˣ ≃ₜ* ℤ_pˣ`. -/
noncomputable def ratUnitsEquiv : (PadicIntegralAlgebra ℚ p)ˣ ≃ₜ* ℤ_[p]ˣ :=
  Units.mapContinuousMulEquiv
    { toMulEquiv := (ratAlgEquiv p).toMulEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap (ratAlgEquiv p).toLinearMap
      continuous_invFun := continuous_algebraMap ℤ_[p] (PadicIntegralAlgebra ℚ p) }

@[simp]
theorem coe_ratUnitsEquiv_apply (x : (PadicIntegralAlgebra ℚ p)ˣ) :
    (ratUnitsEquiv p x : ℤ_[p]) = ratAlgEquiv p x :=
  (rfl)

@[simp]
theorem coe_ratUnitsEquiv_symm_apply (a : ℤ_[p]ˣ) :
    ((ratUnitsEquiv p).symm a : PadicIntegralAlgebra ℚ p) =
      algebraMap ℤ_[p] (PadicIntegralAlgebra ℚ p) a :=
  (rfl)

/-- For `K = ℚ`, the continuous norm on `O_pˣ` is the canonical identification `O_pˣ ≃ₜ* ℤ_pˣ`. -/
@[simp]
theorem normUnitsContinuous_rat (x : (PadicIntegralAlgebra ℚ p)ˣ) :
    normUnitsContinuous ℚ p x = ratUnitsEquiv p x := by
  refine Units.ext ?_
  rw [coe_normUnitsContinuous_apply, coe_ratUnitsEquiv_apply,
    ← Algebra.norm_eq_of_algEquiv (ratAlgEquiv p), Algebra.norm_self, MonoidHom.id_apply]

/-- For `K = ℚ`, the inverse-norm map on `ℤ_pˣ` (read through `ratUnitsEquiv`) is
`a ↦ (a ^ 2, a⁻¹)`. -/
theorem inverseNormHom_rat_symm (a : ℤ_[p]ˣ) :
    inverseNormHom ℚ p ((ratUnitsEquiv p).symm a) = ((ratUnitsEquiv p).symm (a ^ 2), a⁻¹) := by
  simp [map_pow]

/-- For `K = ℚ`, geometric Hilbert weights over `R` correspond multiplicatively to `ℤ_pˣ`-weights
`TauCeti.WeightSpace p R`. -/
noncomputable def geometricWeightRatEquiv (R : Type*) [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] : GeometricWeight ℚ p R ≃* WeightSpace p R where
  toFun κ := κ.comp (ratUnitsEquiv p).symm.toContinuousMonoidHom
  invFun t := t.comp (ratUnitsEquiv p).toContinuousMonoidHom
  left_inv κ := ContinuousMonoidHom.ext fun x ↦ by simp
  right_inv t := ContinuousMonoidHom.ext fun a ↦ by simp
  map_mul' κ₁ κ₂ := ContinuousMonoidHom.ext fun a ↦ by simp

@[simp]
theorem geometricWeightRatEquiv_apply {R : Type*} [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] (κ : GeometricWeight ℚ p R) (a : ℤ_[p]ˣ) :
    geometricWeightRatEquiv p R κ a = κ ((ratUnitsEquiv p).symm a) :=
  (rfl)

@[simp]
theorem geometricWeightRatEquiv_symm_apply {R : Type*} [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] (t : WeightSpace p R) (x : (PadicIntegralAlgebra ℚ p)ˣ) :
    (geometricWeightRatEquiv p R).symm t x = t (ratUnitsEquiv p x) :=
  (rfl)

/-- For `K = ℚ`, pulling back `(w, t)` along the inverse-norm homomorphism corresponds on `ℤ_pˣ` to
`w ^ 2 * t⁻¹`. -/
theorem geometricWeightRatEquiv_inverseNormPullback_coprod {R : Type*} [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (w : GeometricWeight ℚ p R) (t : WeightSpace p R) :
    geometricWeightRatEquiv p R (inverseNormPullback ℚ p R (w.coprod t)) =
      geometricWeightRatEquiv p R w ^ 2 * t⁻¹ :=
  ContinuousMonoidHom.ext fun a ↦ by simp

end Rat

end TauCeti.NumberField.PadicIntegralAlgebra
