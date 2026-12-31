/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.ShilovPoint
public import TauCeti.RingTheory.Affinoid.SupSeminorm

import TauCeti.RingTheory.Affinoid.PowerBounded
import TauCeti.RingTheory.Affinoid.ValueGroup
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# The supremum seminorm is attained at a Shilov point

Let `K` be a complete nontrivially normed ultrametric field and `A` an affinoid `K`-algebra with a
complete ultrametric algebra norm. The supremum seminorm `|f|sup` of `f : A` is the supremum of
the absolute values of `f` at the classical points of `A` (`TauCeti.supSeminorm`). This file
shows that it is also the maximum of the absolute values of `f` over all points of `Spa(A, A°)`,
and that the maximum is attained at a Shilov point (`TauCeti.ValuationSpectrum.IsShilovPoint`):
the Shilov points form a boundary for `A`.

A point `x` of `Spa(A, A°)` is a valuation, defined only up to equivalence, so its values are
compared with those of the constants: `|f(x)| ≤ |c|` for `c : K` means
`x(f) ≤ x(algebraMap K A c)`. In these terms:

* every point `y` of `Spa(A, A°)` has `|f(y)| ≤ |c|` whenever `|f|sup ≤ ‖c‖`;
* if `A` is nonzero, some Shilov point `x` has `|f(x)| ≤ |c| ↔ |f|sup ≤ ‖c‖` for every `c : K`.

For the bound at `y`, the element `c⁻¹ f` has supremum seminorm at most one, so it is
power-bounded (`TauCeti.IsAffinoidAlgebra.isPowerBounded_iff_supSeminorm_le_one`) and has value at
most one at `y`. For the Shilov point, a power of `f` rescales by a constant to an element `g` of
supremum seminorm one (`TauCeti.IsAffinoidAlgebra.exists_supSeminorm_smul_pow_eq_one`). Then `g`
is power-bounded and not topologically nilpotent, so it has absolute value one at some Shilov point
(`TauCeti.ValuationSpectrum.exists_isShilovPoint_valuation_eq_one_iff`).

For an affinoid algebra Bhatt and Hansen show moreover that there are only finitely many Shilov
points, one over each minimal prime of the canonical reduction; the results here do not use this.

## Main results

* `TauCeti.ValuationSpectrum.valuation_le_valuation_algebraMap_of_supSeminorm_le`: the supremum
  seminorm bounds the absolute values at every point of `Spa(A, A°)`.
* `TauCeti.ValuationSpectrum.exists_isShilovPoint_valuation_le_algebraMap_iff`: **the supremum
  seminorm is attained at a Shilov point.**
* `TauCeti.ValuationSpectrum.supSeminorm_le_norm_iff_forall_valuation_le`: `|f|sup ≤ ‖c‖` exactly
  when `|f(y)| ≤ |c|` at every point `y` of `Spa(A, A°)`.
* `TauCeti.ValuationSpectrum.supSeminorm_le_norm_iff_forall_isShilovPoint`: `|f|sup ≤ ‖c‖` exactly
  when `|f(x)| ≤ |c|` at every Shilov point `x`.

## References

* B. Bhatt and D. Hansen, *The six functors for Zariski-constructible sheaves in rigid geometry*,
  arXiv:2101.09759v2, Proposition 2.2 and Definition 2.4.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §6.2.1.
-/

public section

namespace TauCeti.ValuationSpectrum

open Huber

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

/-- **The supremum seminorm bounds the absolute values on `Spa(A, A°)`.** For an affinoid
`K`-algebra `A` with a complete ultrametric algebra norm, if `|f|sup ≤ ‖c‖` for a constant `c : K`,
then `|f(y)| ≤ |c|` at every point `y` of `Spa(A, A°)`. -/
theorem valuation_le_valuation_algebraMap_of_supSeminorm_le (hA : IsAffinoidAlgebra K A)
    (y : spa (powerBoundedSubring A)) {f : A} {c : K} (h : supSeminorm K f ≤ ‖c‖) :
    (y : Spv A).valuation f ≤ (y : Spv A).valuation (algebraMap K A c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- `|f|sup = 0`, so `f` is nilpotent and has value zero at `y`.
    have hf : IsNilpotent f := hA.supSeminorm_eq_zero_iff.mp
      (le_antisymm (by simpa using h) (supSeminorm_nonneg f))
    rw [(hf.map (y : Spv A).valuation).eq_zero, map_zero, map_zero]
  · -- `c⁻¹ f` has supremum seminorm at most one, so it is power-bounded.
    have hpb : IsPowerBounded (algebraMap K A c⁻¹ * f) := by
      rw [hA.isPowerBounded_iff_supSeminorm_le_one, ← Algebra.smul_def, supSeminorm_smul,
        norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr hc)]
      exact h
    have h1 := valuation_le_one_of_mem_spa y.property (mem_powerBoundedSubring.mpr hpb)
    have hcc : (y : Spv A).valuation (algebraMap K A c) *
        (y : Spv A).valuation (algebraMap K A c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    rw [map_mul] at h1
    calc (y : Spv A).valuation f
        = (y : Spv A).valuation (algebraMap K A c) *
            ((y : Spv A).valuation (algebraMap K A c⁻¹) * (y : Spv A).valuation f) := by
          rw [← mul_assoc, hcc, one_mul]
      _ ≤ (y : Spv A).valuation (algebraMap K A c) * 1 := by gcongr
      _ = (y : Spv A).valuation (algebraMap K A c) := mul_one _

/-- **The supremum seminorm is attained at a Shilov point.** For a nonzero affinoid `K`-algebra
`A` with a complete ultrametric algebra norm and `f : A`, there is a Shilov point `x` of
`Spa(A, A°)` such that `|f(x)| ≤ |c|` exactly when `|f|sup ≤ ‖c‖`, for every constant `c : K`. In
other words `|f(x)| = |f|sup`, while `|f(y)| ≤ |f|sup` at every point `y`
(`TauCeti.ValuationSpectrum.valuation_le_valuation_algebraMap_of_supSeminorm_le`). -/
theorem exists_isShilovPoint_valuation_le_algebraMap_iff [Nontrivial A]
    (hA : IsAffinoidAlgebra K A) (f : A) :
    ∃ x : spa (powerBoundedSubring A), IsShilovPoint x ∧ ∀ c : K,
      (x : Spv A).valuation f ≤ (x : Spv A).valuation (algebraMap K A c) ↔
        supSeminorm K f ≤ ‖c‖ := by
  have := IsTateRing.of_normedAlgebra K A
  rcases (supSeminorm_nonneg (K := K) f).eq_or_lt with h0 | hpos
  · -- If `|f|sup = 0`, every Shilov point will do.
    obtain ⟨x, hx⟩ := exists_isShilovPoint (A := A)
    refine ⟨x, hx, fun c ↦ ⟨fun _ ↦ ?_, valuation_le_valuation_algebraMap_of_supSeminorm_le hA x⟩⟩
    rw [← h0]
    exact norm_nonneg c
  · -- Rescale a power of `f` to `g = u • f ^ m` with `|g|sup = 1`; then `g ∈ A°` is not
    -- topologically nilpotent, so `|g(x)| = 1` at some Shilov point `x`.
    obtain ⟨m, hm, hnorm⟩ := hA.exists_supSeminorm_smul_pow_eq_one
    obtain ⟨u, hu⟩ := hnorm f hpos
    have hg : IsPowerBounded ((u : K) • f ^ m) :=
      hA.isPowerBounded_iff_supSeminorm_le_one.mpr hu.le
    have hgt : ¬ IsTopologicallyNilpotent ((u : K) • f ^ m) := by
      rw [hA.isTopologicallyNilpotent_iff_supSeminorm_lt_one, hu]
      exact lt_irrefl 1
    obtain ⟨x, hx, hxg⟩ := (exists_isShilovPoint_valuation_eq_one_iff
      ⟨_, mem_powerBoundedSubring.mpr hg⟩).mpr hgt
    refine ⟨x, hx, fun c ↦ ⟨fun hfc ↦ ?_, valuation_le_valuation_algebraMap_of_supSeminorm_le hA x⟩⟩
    -- `1 = |g(x)| ≤ |(u c ^ m)(x)|`, so `1 ≤ ‖u‖ ‖c‖ ^ m = (‖c‖ / |f|sup) ^ m`.
    have hle : 1 ≤ (x : Spv A).valuation (algebraMap K A ((u : K) * c ^ m)) := by
      have hxg' : (x : Spv A).valuation ((u : K) • f ^ m) = 1 := hxg
      rw [← hxg', Algebra.smul_def]
      simp only [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left₀ zero_le hfc m) _
    have hum : ‖(u : K)‖ * supSeminorm K f ^ m = 1 := by
      rwa [supSeminorm_smul, supSeminorm_pow f (by omega)] at hu
    -- A constant of norm less than one is topologically nilpotent, so has value less than one.
    have h1 : 1 ≤ ‖(u : K) * c ^ m‖ := by
      by_contra! hlt
      have hnil : IsTopologicallyNilpotent ((u : K) * c ^ m) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
      exact (hle.trans_lt (((isContinuous_def _).mp ((mem_spa_iff _ _).mp x.property).1
        ).lt_one_of_isTopologicallyNilpotent (hnil.map (continuous_algebraMap K A)))).false
    rw [norm_mul, norm_pow, ← hum, mul_le_mul_iff_right₀ (norm_pos_iff.mpr u.ne_zero)] at h1
    exact (pow_le_pow_iff_left₀ (supSeminorm_nonneg f) (norm_nonneg c) (by omega)).mp h1

/-- **The Shilov points form a boundary.** For an affinoid `K`-algebra `A` with a complete
ultrametric algebra norm, `|f|sup ≤ ‖c‖` exactly when `|f(x)| ≤ |c|` at every Shilov point `x` of
`Spa(A, A°)`. This includes the zero algebra, which has no Shilov points and supremum seminorm
zero. -/
theorem supSeminorm_le_norm_iff_forall_isShilovPoint (hA : IsAffinoidAlgebra K A) {f : A}
    {c : K} :
    supSeminorm K f ≤ ‖c‖ ↔ ∀ x : spa (powerBoundedSubring A), IsShilovPoint x →
      (x : Spv A).valuation f ≤ (x : Spv A).valuation (algebraMap K A c) := by
  refine ⟨fun h x _ ↦ valuation_le_valuation_algebraMap_of_supSeminorm_le hA x h, fun h ↦ ?_⟩
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    rw [supSeminorm_eq_zero_of_subsingleton]
    exact norm_nonneg c
  | inr _ =>
    obtain ⟨x, hx, hxf⟩ := exists_isShilovPoint_valuation_le_algebraMap_iff hA f
    exact (hxf c).mp (h x hx)

/-- **The supremum seminorm is the maximum over `Spa(A, A°)`.** For an affinoid `K`-algebra `A`
with a complete ultrametric algebra norm, `|f|sup ≤ ‖c‖` exactly when `|f(y)| ≤ |c|` at every
point `y` of `Spa(A, A°)`. -/
theorem supSeminorm_le_norm_iff_forall_valuation_le (hA : IsAffinoidAlgebra K A) {f : A}
    {c : K} :
    supSeminorm K f ≤ ‖c‖ ↔ ∀ y : spa (powerBoundedSubring A),
      (y : Spv A).valuation f ≤ (y : Spv A).valuation (algebraMap K A c) :=
  ⟨fun h y ↦ valuation_le_valuation_algebraMap_of_supSeminorm_le hA y h,
    fun h ↦ (supSeminorm_le_norm_iff_forall_isShilovPoint hA).mpr fun x _ ↦ h x⟩

end TauCeti.ValuationSpectrum
