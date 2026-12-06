/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.Analysis.PDE.Spectrum.MinMax
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The Dirichlet sine basis on an interval

For `a < b`, the normalized Dirichlet sine modes form an orthonormal basis `(eₖ)` of `L²(a, b)`.
Orthogonality follows from symmetry of the energy form and distinctness of the eigenvalues.
Completeness follows from Fourier sine completeness. In `H¹₀(a, b)`, whose inner product is
`⟪u, v⟫_{L²} + ⟪∇u, ∇v⟫_{L²}` (`TauCeti.W1p.inner_eq_inner_value_add_inner_gradient`),
the energy-normalized eigenfunctions form an orthonormal basis. An element orthogonal to them in
`H¹₀(a, b)` is orthogonal to all of them in `L²(a, b)`, by the eigenvalue equation. Comparing the
two Parseval identities expresses the Dirichlet energy in sine coefficients, and characterizes
`H¹₀(a, b)` inside `L²(a, b)` by the summability of `κₖ ⟪eₖ, f⟫²`, `κₖ` the eigenvalues. Since
`κₖ = ((k + 1) π / (b - a))²` increases with `k`, the Courant–Fischer min–max principle
(`TauCeti.PDE.dirichletEigenvalue_eq_of_hilbertBasis`) identifies `κₖ` with the `k`-th min–max
Dirichlet eigenvalue `λₖ(a, b)`.

## Main declarations

* `TauCeti.PDE.sineHilbertBasis`: the normalized sine modes form an orthonormal basis of
  `L²(a, b)` (`TauCeti.PDE.sineHilbertBasis_ae_eq`), each the value of a weak Dirichlet
  eigenfunction (`TauCeti.PDE.exists_value_eq_sineHilbertBasis`); the coordinates in it are the
  normalized sine integrals (`TauCeti.PDE.sineHilbertBasis_repr_apply`).
* `TauCeti.PDE.hasSum_energyFormH1_self_intervalDomain`: Parseval's identity for the Dirichlet
  energy, `∫_a^b |v'|² = ∑ₖ ((k + 1) π / (b - a))² ⟪eₖ, v⟫²` for `v ∈ H¹₀(a, b)`.
* `TauCeti.PDE.exists_value_eq_iff_summable_intervalDomain`: `H¹₀(a, b)` in sine coefficients, the
  classes `f ∈ L²(a, b)` with `∑ₖ ((k + 1) π / (b - a))² ⟪eₖ, f⟫² < ∞`.
* `TauCeti.PDE.dirichletEigenvalue_laplacian_intervalDomain`: the `k`-th min–max Dirichlet
  eigenvalue is `((k + 1) π / (b - a))²`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §8.6.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.5.1.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory
open scoped Real InnerProductSpace

variable {a b : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- A weak Dirichlet eigenfunction in `H¹₀(a, b)` whose value is the `(k + 1)`-th sine mode. -/
private def sineEigenfunction (hab : a < b) (k : ℕ) : W1p0 volume (intervalDomain a b) 2 :=
  (exists_value_ae_eq_sin_and_energyFormH1_eq hab (k + 1)).choose

private theorem value_sineEigenfunction_ae (hab : a < b) (k : ℕ) :
    W1p.value (sineEigenfunction hab k : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => Real.sin (((k + 1 : ℕ) : ℝ) * π * (x 0 - a) / (b - a)) :=
  (exists_value_ae_eq_sin_and_energyFormH1_eq hab (k + 1)).choose_spec.1

private theorem inner_gradient_sineEigenfunction (hab : a < b) (k : ℕ)
    (v : W1p0 volume (intervalDomain a b) 2) :
    ⟪W1p.gradient (sineEigenfunction hab k : W1p volume (intervalDomain a b) 2),
        W1p.gradient (v : W1p volume (intervalDomain a b) 2)⟫_ℝ =
      (((k : ℝ) + 1) * π / (b - a)) ^ 2 *
        ⟪W1p.value (sineEigenfunction hab k : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := by
  rw [← Nat.cast_add_one, ← energyFormH1_one_zero_zero_eq_inner]
  exact (exists_value_ae_eq_sin_and_energyFormH1_eq hab (k + 1)).choose_spec.2 v

private theorem inner_value_sineEigenfunction (hab : a < b) (j k : ℕ) :
    ⟪W1p.value (sineEigenfunction hab j : W1p volume (intervalDomain a b) 2),
        W1p.value (sineEigenfunction hab k : W1p volume (intervalDomain a b) 2)⟫_ℝ =
      if j = k then (b - a) / 2 else 0 := by
  split_ifs with hjk
  · rw [hjk, real_inner_self_eq_norm_sq]
    exact norm_value_sq_of_value_ae_eq_sin hab k.succ_pos (value_sineEigenfunction_ae hab k)
  · -- Eigenfunctions of the symmetric energy form with distinct eigenvalues are orthogonal.
    have hne := sq_natCast_mul_pi_div_ne hab (j := j + 1) (k := k + 1) (by omega)
    rw [Nat.cast_add_one, Nat.cast_add_one] at hne
    exact W1p.inner_value_eq_zero_of_energyFormH1_eq_of_ne
      (ae_of_all _ fun _ => Matrix.isSymm_one) hne
      ((energyFormH1_one_zero_zero_eq_inner _ _).trans (inner_gradient_sineEigenfunction hab j _))
      ((energyFormH1_one_zero_zero_eq_inner _ _).trans (inner_gradient_sineEigenfunction hab k _))

/-- The `k`-th vector of the sine basis: the value of the `(k + 1)`-th sine eigenfunction,
normalized in `L²(a, b)`. -/
private def sineVector (hab : a < b) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
  √(2 / (b - a)) • W1p.value (sineEigenfunction hab k : W1p volume (intervalDomain a b) 2)

private theorem orthonormal_sineVector (hab : a < b) : Orthonormal ℝ (sineVector hab) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  have hba : 0 < b - a := sub_pos.2 hab
  simp only [sineVector, real_inner_smul_left, real_inner_smul_right,
    inner_value_sineEigenfunction hab j k, ← mul_assoc,
    Real.mul_self_sqrt (div_nonneg zero_le_two hba.le)]
  split_ifs
  · field_simp
  · rw [mul_zero]

private theorem orthogonal_span_sineVector (hab : a < b) :
    (Submodule.span ℝ (Set.range (sineVector hab)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  refine eq_zero_of_forall_setIntegral_mul_sin_eq_zero f fun k hk => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self k)) hf
  have hba : 0 < b - a := sub_pos.2 hab
  rw [sineVector, real_inner_smul_left, mul_eq_zero] at h
  rw [setIntegral_mul_sin_eq_inner f (value_sineEigenfunction_ae hab k), real_inner_comm]
  exact h.resolve_left (by positivity)

/-- **The sine basis of `L²(a, b)`.** The normalized Dirichlet sine modes
`√(2 / (b - a)) sin ((k + 1) π (x - a) / (b - a))`, `k ∈ ℕ`, form an orthonormal basis of
`L²(a, b)` (`TauCeti.PDE.sineHilbertBasis_ae_eq`). Each of them is the value of a weak Dirichlet
eigenfunction of `-Δ` with eigenvalue `((k + 1) π / (b - a))²`
(`TauCeti.PDE.exists_value_eq_sineHilbertBasis`). -/
def sineHilbertBasis (hab : a < b) : HilbertBasis ℕ ℝ
    (Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sineVector hab) (orthogonal_span_sineVector hab)

private theorem sineHilbertBasis_apply (hab : a < b) (k : ℕ) :
    sineHilbertBasis hab k = sineVector hab k := by
  rw [sineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- The `k`-th vector of the sine basis of `L²(a, b)` is the class of
`x ↦ √(2 / (b - a)) sin ((k + 1) π (x - a) / (b - a))`. -/
theorem sineHilbertBasis_ae_eq (hab : a < b) (k : ℕ) :
    sineHilbertBasis hab k
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => √(2 / (b - a)) * Real.sin (((k : ℝ) + 1) * π * (x 0 - a) / (b - a)) := by
  rw [sineHilbertBasis_apply, sineVector]
  filter_upwards [Lp.coeFn_smul (√(2 / (b - a)))
    (W1p.value (sineEigenfunction hab k : W1p volume (intervalDomain a b) 2)),
    value_sineEigenfunction_ae hab k] with x h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, Nat.cast_add_one]

/-- The coordinates of `f ∈ L²(a, b)` in the sine basis are its normalized sine integrals:
`⟪eₖ, f⟫ = √(2 / (b - a)) ∫_a^b f(x) sin ((k + 1) π (x - a) / (b - a)) dx`. -/
theorem sineHilbertBasis_repr_apply (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))))
    (k : ℕ) :
    (sineHilbertBasis hab).repr f k = √(2 / (b - a)) *
      ∫ x in intervalDomain a b, f x * Real.sin (((k : ℝ) + 1) * π * (x 0 - a) / (b - a)) := by
  have h := setIntegral_mul_sin_eq_inner f (value_sineEigenfunction_ae hab k)
  rw [Nat.cast_add_one] at h
  rw [HilbertBasis.repr_apply_apply, sineHilbertBasis_apply, sineVector, real_inner_smul_left,
    real_inner_comm, h]

/-- Each vector of the sine basis of `L²(a, b)` is the value of a weak Dirichlet eigenfunction
`u ∈ H¹₀(a, b)` of `-Δ`: `∫ ∇u · ∇v = ((k + 1) π / (b - a))² ∫ u v` for every `v ∈ H¹₀(a, b)`. -/
theorem exists_value_eq_sineHilbertBasis (hab : a < b) (k : ℕ) :
    ∃ u : W1p0 volume (intervalDomain a b) 2,
      W1p.value (u : W1p volume (intervalDomain a b) 2) = sineHilbertBasis hab k ∧
      ∀ v : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ => 1) 0 0 (u : W1p volume (intervalDomain a b) 2)
            (v : W1p volume (intervalDomain a b) 2) =
          (((k : ℝ) + 1) * π / (b - a)) ^ 2 * ⟪W1p.value (u : W1p volume (intervalDomain a b) 2),
            W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := by
  refine ⟨√(2 / (b - a)) • sineEigenfunction hab k, ?_, fun v => ?_⟩
  · rw [sineHilbertBasis_apply, sineVector, Submodule.coe_smul, map_smul]
  · rw [energyFormH1_one_zero_zero_eq_inner, Submodule.coe_smul, map_smul,
      map_smul, real_inner_smul_left, real_inner_smul_left,
      inner_gradient_sineEigenfunction hab k v]
    ring

/-- **The Dirichlet eigenvalues of `-Δ` on an interval, listed by min–max.** On `(a, b)` the
`k`-th Dirichlet eigenvalue `λₖ` of `TauCeti.PDE.dirichletEigenvalue`, counted from `k = 0` with
multiplicity, is `((k + 1) π / (b - a))²`. For equal endpoints the min–max infimum is over the
empty set and both sides are zero. -/
theorem dirichletEigenvalue_laplacian_intervalDomain (hab : a ≤ b) (k : ℕ) :
    dirichletEigenvalue volume (intervalDomain a b) (fun _ => 1) 0 0 k =
      (((k : ℝ) + 1) * π / (b - a)) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · have hΩ : (intervalDomain a a : Set (EuclideanSpace ℝ (Fin 1))) = ∅ := by
      simp [coe_intervalDomain_eq_preimage]
    have := subsingleton_Lp_restrict_of_measure_eq_zero (μ := volume) (E := ℝ) (p := 2)
      (s := (intervalDomain a a : Set (EuclideanSpace ℝ (Fin 1)))) (by simp [hΩ])
    simp [dirichletEigenvalue_def, Module.finrank_zero_of_subsingleton]
  obtain ⟨hcoeff, -⟩ := exists_isCoercive_laplacian_of_isBounded (n := 0)
    (isBounded_intervalDomain (a := a) (b := b))
  choose u hu heq using exists_value_eq_sineHilbertBasis hab
  refine dirichletEigenvalue_eq_of_hilbertBasis hcoeff
    (fun _ _ => energyFormH1_one_zero_zero_comm _ _) (fun v => ?_) (sineHilbertBasis hab)
    (fun i j hij => by have := sub_pos.2 hab; gcongr) hu heq k
  rw [energyFormH1_one_zero_zero_eq_inner]
  exact real_inner_self_nonneg

/-- The `H¹₀(a, b)` inner product of a sine eigenfunction with `v` is `1 + κ` times their `L²`
inner product, `κ` the eigenvalue. -/
private theorem inner_sineEigenfunction (hab : a < b) (k : ℕ)
    (v : W1p0 volume (intervalDomain a b) 2) :
    ⟪sineEigenfunction hab k, v⟫_ℝ = (1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2) *
      ⟪W1p.value (sineEigenfunction hab k : W1p volume (intervalDomain a b) 2),
        W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := by
  rw [Submodule.coe_inner, W1p.inner_eq_inner_value_add_inner_gradient,
    inner_gradient_sineEigenfunction hab k v]
  ring

/-- The sine eigenfunctions normalized in `H¹₀(a, b)`. -/
private def sineEnergyVector (hab : a < b) (k : ℕ) : W1p0 volume (intervalDomain a b) 2 :=
  (√(2 / (b - a)) / √(1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2)) • sineEigenfunction hab k

/-- The value of the `k`-th sine eigenfunction normalized in `H¹₀(a, b)` is `(1 + κ)^{-1/2}` times
the `k`-th vector of the sine basis of `L²(a, b)`, `κ` the eigenvalue. -/
private theorem value_sineEnergyVector (hab : a < b) (k : ℕ) :
    W1p.value (sineEnergyVector hab k : W1p volume (intervalDomain a b) 2) =
      (√(1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2))⁻¹ • sineHilbertBasis hab k := by
  rw [sineEnergyVector, Submodule.coe_smul, map_smul, sineHilbertBasis_apply, sineVector,
    smul_smul, div_eq_inv_mul]

private theorem inner_sineEnergyVector (hab : a < b) (k : ℕ)
    (v : W1p0 volume (intervalDomain a b) 2) :
    ⟪sineEnergyVector hab k, v⟫_ℝ = √(1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2) *
      ⟪sineHilbertBasis hab k, W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := by
  have hκ : 0 < 1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2 := by positivity
  rw [Submodule.coe_inner, sineEnergyVector, Submodule.coe_smul, real_inner_smul_left,
    ← Submodule.coe_inner, inner_sineEigenfunction, sineHilbertBasis_apply, sineVector,
    real_inner_smul_left]
  have hS := Real.mul_self_sqrt hκ.le
  have hS0 := (Real.sqrt_pos.2 hκ).ne'
  generalize √(1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2) = S at hS hS0 ⊢
  rw [← hS]
  field_simp

private theorem orthonormal_sineEnergyVector (hab : a < b) :
    Orthonormal ℝ (sineEnergyVector hab) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_sineEnergyVector, value_sineEnergyVector, real_inner_smul_right,
    orthonormal_iff_ite.1 (sineHilbertBasis hab).orthonormal j k]
  split_ifs with hjk
  · subst hjk
    rw [mul_one, mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne']
  · rw [mul_zero, mul_zero]

private theorem orthogonal_span_sineEnergyVector (hab : a < b) :
    (Submodule.span ℝ (Set.range (sineEnergyVector hab)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  apply Subtype.ext
  apply W1p.ext_value
  rw [Submodule.coe_zero, map_zero]
  apply (sineHilbertBasis hab).eq_zero_of_forall_inner_eq_zero
  intro k
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self k)) hv
  rw [inner_sineEnergyVector, mul_eq_zero] at h
  rw [real_inner_comm]
  exact h.resolve_left (by positivity)

/-- The sine eigenfunctions normalized in `H¹₀(a, b)` form an orthonormal basis of `H¹₀(a, b)`. -/
private def sineEnergyBasis (hab : a < b) : HilbertBasis ℕ ℝ (W1p0 volume (intervalDomain a b) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sineEnergyVector hab)
    (orthogonal_span_sineEnergyVector hab)

private theorem sineEnergyBasis_apply (hab : a < b) (k : ℕ) :
    sineEnergyBasis hab k = sineEnergyVector hab k := by
  rw [sineEnergyBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- **Parseval's identity for the Dirichlet energy on an interval.** For `v ∈ H¹₀(a, b)` with sine
coefficients `cₖ = ⟪eₖ, v⟫_{L²(a, b)}` in the sine basis `(eₖ)` of `L²(a, b)`
(`TauCeti.PDE.sineHilbertBasis`),

`∫_a^b |v'|² = ∑ₖ ((k + 1) π / (b - a))² cₖ²`. -/
theorem hasSum_energyFormH1_self_intervalDomain (hab : a < b)
    (v : W1p0 volume (intervalDomain a b) 2) :
    HasSum (fun k : ℕ => (((k : ℝ) + 1) * π / (b - a)) ^ 2 *
        ⟪sineHilbertBasis hab k, W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ ^ 2)
      (energyFormH1 (fun _ => 1) 0 0 (v : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2)) := by
  have h₁ := (sineEnergyBasis hab).hasSum_inner_mul_inner v v
  have h₂ := (sineHilbertBasis hab).hasSum_inner_mul_inner
    (W1p.value (v : W1p volume (intervalDomain a b) 2))
    (W1p.value (v : W1p volume (intervalDomain a b) 2))
  rw [Submodule.coe_inner, W1p.inner_eq_inner_value_add_inner_gradient] at h₁
  rw [energyFormH1_one_zero_zero_eq_inner]
  convert h₁.sub h₂ using 1
  · ext k
    have hκ : 0 ≤ 1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2 := by positivity
    have h : ⟪v, sineEnergyVector hab k⟫_ℝ = ⟪sineEnergyVector hab k, v⟫_ℝ := real_inner_comm _ _
    rw [sineEnergyBasis_apply, h, inner_sineEnergyVector, real_inner_comm (W1p.value _), ← sq,
      ← sq, mul_pow, Real.sq_sqrt hκ]
    ring
  · ring

/-- **`H¹₀(a, b)` in sine coefficients.** A class `f ∈ L²(a, b)` is the value of some
`v ∈ H¹₀(a, b)` exactly when its sine coefficients `cₖ = ⟪eₖ, f⟫_{L²(a, b)}` satisfy
`∑ₖ ((k + 1) π / (b - a))² cₖ² < ∞`. -/
theorem exists_value_eq_iff_summable_intervalDomain (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :
    (∃ v : W1p0 volume (intervalDomain a b) 2,
        W1p.value (v : W1p volume (intervalDomain a b) 2) = f) ↔
      Summable fun k : ℕ => (((k : ℝ) + 1) * π / (b - a)) ^ 2 *
        ⟪sineHilbertBasis hab k, f⟫_ℝ ^ 2 := by
  refine ⟨fun ⟨v, hv⟩ => hv ▸ (hasSum_energyFormH1_self_intervalDomain hab v).summable,
    fun hs => ?_⟩
  -- The coefficients `√(1 + κₖ) cₖ` are square summable, so they are the coefficients in the
  -- energy basis of some `v ∈ H¹₀(a, b)`, whose sine coefficients are then those of `f`.
  set g : ℕ → ℝ := fun k => √(1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2) *
    ⟪sineHilbertBasis hab k, f⟫_ℝ
  have hg : Memℓp g 2 := by
    refine memℓp_gen ?_
    convert ((sineHilbertBasis hab).summable_inner_mul_inner f f).add hs using 1
    ext k
    have hκ : 0 ≤ 1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2 := by positivity
    simp only [g, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, mul_pow,
      Real.sq_sqrt hκ, real_inner_comm f]
    ring
  set v := (sineEnergyBasis hab).repr.symm ⟨g, hg⟩
  refine ⟨v, (sineHilbertBasis hab).repr.injective (lp.ext (funext fun k => ?_))⟩
  have hv : ⟪sineEnergyBasis hab k, v⟫_ℝ = g k := by
    rw [← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hκ : 0 < √(1 + (((k : ℝ) + 1) * π / (b - a)) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [sineEnergyBasis_apply, inner_sineEnergyVector] at hv
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  exact mul_left_cancel₀ hκ.ne' hv

end TauCeti.PDE
