/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct.Integral
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# Schrödinger operators with Sobolev potentials

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, without boundary, and `P` a potential in
the Sobolev space `H^s` with `n < 2 s`. The Schrödinger operator `f ↦ Δ⁺f + P f`, where
`Δ⁺ = -div grad`, maps `H^(s + 1)` to `H^(s - 1)`, since multiplication by `P` maps `H^s` to itself
(`TauCeti.Manifold.sobolevSchrodinger`). The potential is not assumed smooth.

* **It is Fredholm of index zero.** The multiplication by `P`, as a map `H^(s + 1) → H^(s - 1)`,
  factors through the inclusion `H^s ⊆ H^(s - 1)`, which is compact by Rellich's theorem. So the
  operator is a compact perturbation of the Laplacian.
* **It is injective** if `M` is connected, `P ≥ 0` and `P ≠ 0`. If `Δ⁺f = -P f`, the right-hand side
  is `H^s`, so `f` is `H^(s + 2)` and its energy `∫ f Δ⁺f dV = -∫ P f² dV` is nonpositive. Hence `f`
  is harmonic, so it is a constant `c`, and `c P = 0`.

Together, for `P ≥ 0` with `P ≠ 0` on a connected manifold, `Δ⁺ + P : H^(s + 1) → H^(s - 1)` is an
isomorphism (`TauCeti.Manifold.isInvertible_sobolevSchrodinger`). For a smooth potential, the
corresponding statement on smooth functions is `TauCeti.Manifold.smoothSchrodingerEquiv`.

## Main definitions

* `TauCeti.Manifold.sobolevSchrodinger`: the operator `Δ⁺ + P : H^(s + 1) → H^(s - 1)`.

## Main results

* `TauCeti.Manifold.isFredholm_sobolevSchrodinger`, `TauCeti.Manifold.index_sobolevSchrodinger`: it
  is Fredholm of index zero.
* `TauCeti.Manifold.isInvertible_sobolevSchrodinger`: it is an isomorphism if `P ≥ 0`, `P ≠ 0` and
  `M` is connected.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §1
  (the operators `-Δ + V` on a compact manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.Manifold

open BundleDistribution SquareChartPartition CovariantDerivative ContMDiffNondegenerateMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {κ : Type*} [Fintype κ]
  (A : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {r s t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevSchrodinger :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevSchrodinger :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The multiplication `f ↦ P f` by `P ∈ H^s`, as a map `H^(s + 1) → H^(s - 1)`. -/
private def sobolevPotential (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (P : A.sobolevSpace s) :
    A.sobolevSpace (s + 1) →L[ℝ] A.sobolevSpace (s - 1) :=
  A.inclusion (sub_one_lt s).le ∘L A.sobolevSMulL A hs P ∘L A.inclusion (lt_add_one s).le

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
private theorem isCompactOperator_sobolevPotential
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (P : A.sobolevSpace s) :
    IsCompactOperator (sobolevPotential A hs P) :=
  (A.isCompactOperator_inclusion (sub_one_lt s)).comp_clm _

/-- **The Schrödinger operator with a Sobolev potential.** For `P ∈ H^s` with `n < 2 s`, the
operator `f ↦ Δ⁺f + P f`, with `Δ⁺ = -div grad`, as a continuous linear map
`H^(s + 1) → H^(s - 1)`. -/
def sobolevSchrodinger (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (P : A.sobolevSpace s) :
    A.sobolevSpace (s + 1) →L[ℝ] A.sobolevSpace (s - 1) :=
  sobolevLaplacian A (by linarith) + sobolevPotential A hs P

variable {A}

/-- The defining formula of the Schrödinger operator: `f ↦ Δ⁺f + P f`. -/
theorem sobolevSchrodinger_apply (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (P : A.sobolevSpace s) (f : A.sobolevSpace (s + 1)) :
    sobolevSchrodinger A hs P f = sobolevLaplacian A (by linarith) f +
      A.inclusion (sub_le_self s zero_le_one)
        (A.sobolevSMulL A hs P (A.inclusion (le_add_of_nonneg_right zero_le_one) f)) :=
  (rfl)

/-- **Uniqueness for the Schrödinger equation.** On a connected manifold, if the potential `P ∈ H^s`
is given by a nonnegative function and `P ≠ 0`, then `Δ⁺ + P` is injective on `H^(s + 1)`. -/
theorem sobolevSchrodinger_injective [PreconnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {P : A.sobolevSpace s} {p : M → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x)
    (hP : A.toDistribution s P = ofSection I₀ ℝ (W := Trivial M ℝ) p) (hP₀ : P ≠ 0) :
    Function.Injective (sobolevSchrodinger A hs P) := by
  have hp : LocallyIntegrableSection I₀ ℝ (W := Trivial M ℝ) p := by
    by_contra hp
    refine hP₀ (A.toDistribution_injective s ?_)
    rw [hP, ofSection_eq_zero_of_not_locallyIntegrableSection hp, map_zero]
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  rw [sobolevSchrodinger_apply] at hf
  -- The equation says `Δ⁺ f = -P f`, which is `H^s`, so `f` is `H^(s + 2)`.
  obtain ⟨u, rfl, hLu⟩ := exists_inclusion_eq_and_sobolevLaplacian_eq (t := s) _ _ (by linarith)
    ((eq_neg_of_add_eq_zero_left hf).trans (map_neg _ _).symm)
  rw [inclusion_inclusion] at hLu
  -- So the energy of `u` is `-∫ P u² ≤ 0`, and `u` is harmonic.
  have hL0 : sobolevLaplacian A (t := s) le_rfl u = 0 := by
    refine sobolevLaplacian_eq_zero_of_sobolevIntegralL_nonpos hs ?_
    rw [hLu, map_neg, map_neg, sobolevInnerL_sobolevSMulL_right, neg_nonpos]
    exact sobolevIntegralL_sobolevSMulL_sobolevInnerL_self_nonneg hs hp₀ hP _
  -- Hence `u` is a constant `c`, and `c P = 0`.
  obtain ⟨v, rfl, hv⟩ := exists_eq_ofContMDiffSection_of_sobolevLaplacian_eq_zero _ hL0
  suffices hv0 : v = 0 by simp [hv0]
  ext x
  by_contra hx
  refine hP₀ ((smul_eq_zero.1 (?_ : v x • P = 0)).resolve_left hx)
  refine A.toDistribution_injective s ?_
  rw [hL0, inclusion_ofContMDiffSection, zero_eq_neg] at hLu
  have h2 := toDistribution_sobolevSMulL hs hp
    (v.contMDiff.continuous.locallyIntegrableSection _) hP (A.toDistribution_ofContMDiffSection s v)
  rw [hLu] at h2
  rw [map_smul, hP, ← ofSection_smul, map_zero]
  refine Eq.trans (congrArg _ (funext fun y ↦ ?_)) (h2.symm.trans (map_zero _))
  simp [hv x y, mul_comm]

/-- For every potential `P ∈ H^s`, the operator `Δ⁺ + P : H^(s + 1) → H^(s - 1)` is Fredholm. -/
theorem isFredholm_sobolevSchrodinger (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (P : A.sobolevSpace s) : (sobolevSchrodinger A hs P).IsFredholm := by
  have hL := isFredholm_sobolevLaplacian (A := A) (t := s - 1) (r := s + 1) (by ring)
  rw [sobolevSchrodinger]
  exact hL.add_of_isCompactOperator (isCompactOperator_sobolevPotential A hs P)

/-- For every potential `P ∈ H^s`, the operator `Δ⁺ + P : H^(s + 1) → H^(s - 1)` has index zero. -/
theorem index_sobolevSchrodinger (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (P : A.sobolevSpace s) : (sobolevSchrodinger A hs P).index = 0 := by
  have hL := isFredholm_sobolevLaplacian (A := A) (t := s - 1) (r := s + 1) (by ring)
  have hL₀ := index_sobolevLaplacian (A := A) (t := s - 1) (r := s + 1) (by ring)
  rw [sobolevSchrodinger]
  exact (ContinuousLinearMap.index_add_of_isCompactOperator hL
    (isCompactOperator_sobolevPotential A hs P)).trans hL₀

/-- **The Schrödinger equation is uniquely solvable in Sobolev spaces.** On a connected manifold, if
the potential `P ∈ H^s` is given by a nonnegative function and `P ≠ 0`, then
`Δ⁺ + P : H^(s + 1) → H^(s - 1)` is an isomorphism. -/
theorem isInvertible_sobolevSchrodinger [PreconnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {P : A.sobolevSpace s} {p : M → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x)
    (hP : A.toDistribution s P = ofSection I₀ ℝ (W := Trivial M ℝ) p) (hP₀ : P ≠ 0) :
    (sobolevSchrodinger A hs P).IsInvertible :=
  (isFredholm_sobolevSchrodinger hs P).isInvertible_of_injective_of_index_eq_zero
    (sobolevSchrodinger_injective hs hp₀ hP hP₀) (index_sobolevSchrodinger hs P)

end TauCeti.Manifold
