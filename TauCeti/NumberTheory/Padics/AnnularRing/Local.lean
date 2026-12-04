/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.NumberTheory.Padics.AnnularRing.Presentation
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# The annular coefficient ring is local

The annular coefficient ring `H = ℤ_p⟦T, p/T⟧` (`TauCeti.AnnularRing p`) is a local ring, being a
quotient of the local ring `ℤ_p⟦T, U⟧` (`TauCeti.AnnularRing.ofMvPowerSeries_surjective`). Its
maximal ideal is `(T, U)`, which contains `p = TU`, and an element `∑ d_m T ^ m` is a unit exactly
when its constant coefficient `d_0` is a unit of `ℤ_p`. Indeed every element is
`d_0 + T a + U b` for some `a, b ∈ H`, by splitting the constant term off its normal form
`f(T) + U g(U)`; the constant coefficient of `T a + U b` is divisible by `p`, because the
coefficient of `T ^ (-1)` in `a` is.

The ideal `(p, T) = (T)` (`TauCeti.AnnularRing.span_p_T_eq_span_T`) is strictly smaller than the
maximal ideal, since `T` does not divide `U` (`TauCeti.AnnularRing.T_not_dvd_U_pow`). Locality of
`H`, with `p` in its maximal ideal, is what makes the group rings `H[G]` of finite `p`-groups `G`
local, such as that of the finite factor `(ℤ/4ℤ)ˣ` of `ℤ_2ˣ`.

## Main results

* `TauCeti.AnnularRing.instIsLocalRing`: `H` is a local ring.
* `TauCeti.AnnularRing.exists_eq_algebraMap_add_T_mul_add_U_mul`: every element is
  `d_0 + T a + U b`.
* `TauCeti.AnnularRing.mem_maximalIdeal_iff` and `TauCeti.AnnularRing.isUnit_iff`: an element is a
  unit exactly when `‖d_0‖ = 1`.
* `TauCeti.AnnularRing.maximalIdeal_eq_span_T_U`: the maximal ideal is `(T, U)`.
* `TauCeti.AnnularRing.not_isUnit_natCast`: `p` is not a unit of `H`.
-/

public section

open IsLocalRing PowerSeries

namespace TauCeti.AnnularRing

variable {p : ℕ} [Fact p.Prime]

/-- The annular coefficient ring is local, as a quotient of the local ring `ℤ_p⟦T, U⟧`. -/
instance instIsLocalRing : IsLocalRing (AnnularRing p) :=
  .of_surjective' (ofMvPowerSeries : MvPowerSeries (Fin 2) ℤ_[p] →ₐ[ℤ_[p]] AnnularRing p).toRingHom
    ofMvPowerSeries_surjective

/-- Every element of the annular coefficient ring is `d_0 + T a + U b`, where `d_0` is its constant
coefficient. -/
theorem exists_eq_algebraMap_add_T_mul_add_U_mul (x : AnnularRing p) :
    ∃ a b : AnnularRing p, x = algebraMap ℤ_[p] (AnnularRing p) (x.coeff 0) + T * a + U * b := by
  obtain ⟨⟨f, g⟩, rfl⟩ := normalForm.surjective x
  refine ⟨ofPowerSeriesT (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f), ofPowerSeriesU g, ?_⟩
  have h0 : (normalForm (f, g)).coeff 0 = constantCoeff f := by
    simpa using coeff_normalForm_natCast f g 0
  conv_lhs => rw [normalForm_apply, eq_X_mul_shift_add_const f]
  rw [h0, map_add, map_mul, ofPowerSeriesT_X, ← ofPowerSeriesT.commutes (constantCoeff f)]
  simp only [PowerSeries.algebraMap_eq]
  abel

/-- `T` is not a unit: the constant coefficient of `T y` is the coefficient of `T ^ (-1)` in `y`,
which is divisible by `p`. -/
theorem T_mem_maximalIdeal : (T : AnnularRing p) ∈ maximalIdeal (AnnularRing p) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hT
  obtain ⟨y, hy⟩ := hT.exists_right_inv
  have h := congrArg (fun x : AnnularRing p ↦ x.coeff 0) hy
  simp only [coeff_T_mul, coeff_one_zero, zero_sub] at h
  have hle := y.norm_coeff_le (-1)
  rw [h, norm_one] at hle
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (inv_lt_one_of_one_lt₀ hp).not_ge (by simpa using hle)

/-- `U` is not a unit: the constant coefficient of `U y` is divisible by `p`. -/
theorem U_mem_maximalIdeal : (U : AnnularRing p) ∈ maximalIdeal (AnnularRing p) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hU
  obtain ⟨y, hy⟩ := hU.exists_right_inv
  have h := congrArg (fun x : AnnularRing p ↦ x.coeff 0) hy
  simp only [coeff_U_mul, coeff_one_zero, zero_add] at h
  exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one _ h)

/-- `p = T U` lies in the maximal ideal of the annular coefficient ring. -/
theorem natCast_mem_maximalIdeal : (p : AnnularRing p) ∈ maximalIdeal (AnnularRing p) := by
  rw [← T_mul_U]
  exact Ideal.mul_mem_right _ _ T_mem_maximalIdeal

/-- `p` is not a unit of the annular coefficient ring. -/
theorem not_isUnit_natCast : ¬IsUnit (p : AnnularRing p) :=
  natCast_mem_maximalIdeal

/-- An element of the annular coefficient ring lies in the maximal ideal exactly when its constant
coefficient has norm less than one, that is, is divisible by `p`. -/
theorem mem_maximalIdeal_iff {x : AnnularRing p} :
    x ∈ maximalIdeal (AnnularRing p) ↔ ‖x.coeff 0‖ < 1 := by
  obtain ⟨a, b, hx⟩ := exists_eq_algebraMap_add_T_mul_add_U_mul x
  have hTU : T * a + U * b ∈ maximalIdeal (AnnularRing p) :=
    add_mem (Ideal.mul_mem_right _ _ T_mem_maximalIdeal)
      (Ideal.mul_mem_right _ _ U_mem_maximalIdeal)
  have hx' : x ∈ maximalIdeal (AnnularRing p) ↔
      algebraMap ℤ_[p] (AnnularRing p) (x.coeff 0) ∈ maximalIdeal (AnnularRing p) := by
    conv_lhs => rw [hx]
    rw [add_assoc, Ideal.add_mem_iff_left _ hTU]
  rw [hx']
  constructor
  · intro h
    refine PadicInt.not_isUnit_iff.1 fun hu ↦ h ?_
    exact hu.map (algebraMap ℤ_[p] (AnnularRing p))
  · intro h
    obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 h
    rw [hc, map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ natCast_mem_maximalIdeal

/-- **Units of the annular coefficient ring.** An element `∑ d_m T ^ m` is a unit exactly when its
constant coefficient `d_0` is a unit of `ℤ_p`. -/
theorem isUnit_iff {x : AnnularRing p} : IsUnit x ↔ IsUnit (x.coeff 0) := by
  rw [← not_iff_not, ← mem_nonunits_iff, ← mem_maximalIdeal, mem_maximalIdeal_iff,
    PadicInt.not_isUnit_iff]

/-- The structure map `ℤ_p → H` is a local homomorphism. -/
instance : IsLocalHom (algebraMap ℤ_[p] (AnnularRing p)) :=
  ⟨fun c hc ↦ by simpa using isUnit_iff.1 hc⟩

/-- **The maximal ideal of the annular coefficient ring is `(T, U)`.** It contains `p = TU`, and
the quotient by it is `𝔽_p`. -/
theorem maximalIdeal_eq_span_T_U :
    maximalIdeal (AnnularRing p) = Ideal.span {T, U} := by
  refine le_antisymm (fun x hx ↦ ?_) <| Ideal.span_le.2 <|
    Set.insert_subset_iff.2 ⟨T_mem_maximalIdeal, Set.singleton_subset_iff.2 U_mem_maximalIdeal⟩
  obtain ⟨a, b, hxab⟩ := exists_eq_algebraMap_add_T_mul_add_U_mul x
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (mem_maximalIdeal_iff.1 hx)
  have hT : T ∈ Ideal.span {(T : AnnularRing p), U} := Ideal.subset_span (by simp)
  have hU : U ∈ Ideal.span {(T : AnnularRing p), U} := Ideal.subset_span (by simp)
  rw [hxab, hc, map_mul, map_natCast, ← T_mul_U, mul_assoc]
  exact add_mem (add_mem (Ideal.mul_mem_right _ _ hT) (Ideal.mul_mem_right _ _ hT))
    (Ideal.mul_mem_right _ _ hU)

end TauCeti.AnnularRing
