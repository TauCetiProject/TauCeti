/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.TorusBorel
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.EquivariantCohomology.Formality
import TauCeti.Geometry.Manifold.Morse.BettiNumber
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract

/-!
# Rational equivariant formality of smooth torus actions

Let a compact Lie group `K` act smoothly on a compact boundaryless manifold `M`, and let the torus
`T = (S¹)^ι` act continuously on `M` through `K`: every `t ∈ T` acts as some element `φ t ∈ K`, and
the points fixed by `T` are fixed by `K`. For instance `K` is a torus and `φ : T → K` is a
surjective homomorphism. Let `k` be a field of characteristic zero. The total Betti number of the
fixed locus is at most that of `M`, `∑ b_q(M^T; k) ≤ ∑ b_q(M; k)`. This is Borel's inequality
`TauCeti.sum_bettiNumber_le_of_torus_homotopy`, applied to the equivariant deformation retraction
`TauCeti.exists_subMulAction_homotopy_fixedPoints_of_compactSpace` of an invariant neighbourhood of
`M^T` onto `M^T`.

This file proves that if equality holds, then `M` is equivariantly formal over `k` at every finite
stage: every class of `H^*(M; k)` extends to the finite Borel construction `ETₙ ×_T M`
(`surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_fixedPoints_le`),
and the cohomology of `ETₙ ×_T M` is free over that of `(CPⁿ)^ι` on lifts of a basis of `H^*(M; k)`
(`exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_fixedPoints_le`, both in the namespace
`TauCeti.ComplexProjectiveSpace`). The equality of the total Betti numbers holds for instance if `M`
has a perfect Morse–Bott function with critical set `M^T` and orientable negative normal bundles.
The fixed components may have odd cohomology.

This is the topological theorem of `TauCeti.AlgebraicTopology.EquivariantCohomology.Formality`,
whose hypothesis, an equivariant deformation retraction of an invariant neighbourhood onto the fixed
locus, is supplied by the normal exponential map of an invariant metric
(`TauCeti.exists_subMulAction_homotopy_fixedPoints_of_compactSpace`).

## Main results

In the namespace `TauCeti.ComplexProjectiveSpace`:

* `surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_fixedPoints_le`:
  the cohomology classes of `M` extend to the finite Borel constructions.
* `exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_fixedPoints_le`: the Leray–Hirsch
  theorem for the finite Borel constructions.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §§2–3.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, §5.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Module MonoidalCategory TauCeti.AssociatedBundle
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [ChartedSpace HK K] [IsManifold IK ∞ K]
  [MulAction K M] [ContMDiffSMul IK I ∞ K M]
  {ι : Type} [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] (k : Type) [Field k] [CharZero k]
  (φ : (ι → sphere (0 : ℂ) 1) → K) (hφ : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x)
  (hfix : MulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M ⊆ MulAction.fixedPoints K M)
  {s : Finset ℕ} (hle : ∑ q ∈ Finset.range (finrank ℝ E + 1), bettiNumber k M q ≤
    ∑ q ∈ s, bettiNumber k (MulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M) q)
  {n : ℕ} (x₀ : ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)

include I IK hφ hfix hle

/-- **Every class of a compact manifold with a smooth torus action extends to the Borel construction
when the fixed locus has the same total Betti number.** Let a compact Lie group `K` act smoothly on
a compact boundaryless manifold `M`, and let the torus `T = (S¹)^ι` act continuously on `M` through
`K`: each `t` acts as an element `φ t` of `K`, and the points fixed by `T` are fixed by `K`. Let `k`
be a field of characteristic zero. If the sum of the Betti numbers of `M` is at most the sum of
those of `M^T` in some finite set of degrees, then restriction along the fibre inclusion
`v ↦ [x₀, v]`, `Hᵐ(ETₙ ×_T M; k) ⟶ Hᵐ(M; k)`, is surjective in every degree `m`. -/
theorem surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_fixedPoints_le
    (m : ℕ) :
    Function.Surjective (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.ofHom (torusBorelFiberInclusion M x₀)) m) := by
  -- A compact manifold is second countable and has finite CW type.
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := FiniteCWType.of_isManifold M I
  obtain ⟨V, hFV, r, hr, hV, hri, D, hD⟩ :=
    exists_subMulAction_homotopy_fixedPoints_of_compactSpace I IK (N := M) φ hφ hfix
  let h : SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M ≃ₜ
      MulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M :=
    Homeomorph.setCongr (Set.ext fun x ↦ SubMulAction.mem_fixedPoints)
  simp only [← h.toHomotopyEquiv.bettiNumber_eq k] at hle
  exact surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le k hV hFV
    SubMulAction.fixedPoints.smul_eq_self _ r (SubMulAction.continuous_inclusionOfLE hFV) hr hri D
    hD (finite_singularHomology_of_finiteCWType M (ModuleCat.of k k))
    (fun q hq ↦ bettiNumber_eq_zero_of_finrank_lt (I := I) (M := M) k
      (by rw [Finset.mem_range] at hq; omega)) hle x₀ m

/-- **Rational equivariant formality of smooth torus actions.** Let a compact Lie group `K` act
smoothly on a compact boundaryless manifold `M`, and let the torus `T = (S¹)^ι` act continuously on
`M` through `K`: each `t` acts as an element `φ t` of `K`, and the points fixed by `T` are fixed by
`K`. Let `k` be a field of characteristic zero, and suppose that the sum of the Betti numbers of `M`
is at most the sum of those of `M^T` in some finite set of degrees. Then for all bases `b d` of
`Hᵈ(M; k)` there exist lifts `e d` of `b d` along the fibre inclusion `v ↦ [x₀, v]` to classes of
the finite Borel construction `ETₙ ×_T M` for which the Leray–Hirsch map
`⨁_{d + q = m} ⨁_i H^q((CPⁿ)^ι; k) ⟶ Hᵐ(ETₙ ×_T M; k)`, `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`, is
bijective in every degree `m`. -/
theorem exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_fixedPoints_le {κ : ℕ → Type*}
    [∀ d, DecidableEq (κ d)]
    (b : ∀ d, Basis (κ d) k
      ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) d)) :
    ∃ e : ∀ d, κ d → (TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) d,
      (∀ d j, _root_.TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d (e d j) = b d j) ∧
      ∀ m, Function.Bijective (TopCat.lerayHirsch
        (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m e) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := FiniteCWType.of_isManifold M I
  -- The finiteness hypothesis of the Leray–Hirsch theorem has the coefficients `𝟙_ (ModuleCat k)`,
  -- which is `ModuleCat.of k k` by definition.
  obtain ⟨e, he, h⟩ := exists_lerayHirsch_torusBorel_bijective_of_surjective (fun d ↦ ⇑(b d)) x₀
    (surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_fixedPoints_le I
      IK k φ hφ hfix hle x₀)
  exact ⟨e, he, fun m ↦ h m
    (fun d _ ↦ finite_singularHomology_of_finiteCWType M (ModuleCat.of k k) d)
    fun d _ ↦ ⟨(b d).linearIndependent, (b d).span_eq.ge⟩⟩

end TauCeti.ComplexProjectiveSpace
