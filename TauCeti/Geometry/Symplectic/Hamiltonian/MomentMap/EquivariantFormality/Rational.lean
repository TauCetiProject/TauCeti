/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.EquivariantFormality
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology
import TauCeti.AlgebraicTopology.EquivariantCohomology.Formality
import TauCeti.Geometry.Lie.Subgroup.OneParameter
import TauCeti.Geometry.Manifold.ModelWithCorners.Small
import TauCeti.Geometry.Manifold.Morse.BettiNumber
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect.Rational

/-!
# Rational equivariant formality of Hamiltonian torus manifolds

Let a compact Lie group `G` act smoothly by symplectomorphisms on a compact boundaryless manifold
`M` with a nondegenerate two-form `σ` and a moment map, and let the torus `T = (S¹)^ι` act on `M`
through a continuous homomorphism `φ : T → G`. Let `K` be a field of characteristic zero, such as
`ℚ`. This file proves that `M` is **equivariantly formal** over `K`: at every finite stage
`ETₙ ×_T M → (CPⁿ)^ι` of the Borel construction, every class of `M` is the restriction of a class of
`ETₙ ×_T M`
(`surjective_singularCohomologyMap_torusBorelFiberInclusion_of_charZero`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`), and the cohomology of `ETₙ ×_T M` is free over that of
`(CPⁿ)^ι`, on lifts of any basis of `H^*(M; K)`
(`exists_lerayHirsch_torusBorel_bijective_of_charZero`, in the same namespace).

Nothing is assumed on the fixed locus. When the fixed points are isolated, `M` has no odd cohomology
and the theorem holds over every commutative ring
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_lerayHirsch_torusBorel_bijective`). The parity argument
used there does not apply to a manifold with odd cohomology, such as the product of a two-sphere,
rotated by the circle, with a symplectic surface of positive genus. A moment map cannot be dispensed
with: for the circle acting by translations on one factor of a symplectic two-torus there is no
fixed point, and the class of degree one dual to the orbits does not extend.

The proof compares total Betti numbers. The image of `T` in `G` is the closure of a one-parameter
subgroup `{exp (t ξ) | t ∈ ℝ}`, so by perfection of the component `⟨μ, ξ⟩` the total Betti numbers
of `M` and of `M^T` agree
(`sum_bettiNumber_eq_sum_bettiNumber_fixedPoints_closedOneParameterSubgroup`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). For a torus space this equality implies equivariant formality
(`TauCeti.AlgebraicTopology.EquivariantCohomology.Formality`).

Closedness of `σ` and equivariance of the moment map are not used.

## Main results

Both are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `surjective_singularCohomologyMap_torusBorelFiberInclusion_of_charZero`: every class of `M`
  extends to the finite Borel constructions.
* `exists_lerayHirsch_torusBorel_bijective_of_charZero`: equivariant formality in the form of the
  Leray–Hirsch theorem.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, Proposition 5.8.
* V. A. Ginzburg, *Equivariant cohomologies and Kähler's geometry*, Functional Analysis and Its
  Applications 21 (1987), 271–283.
-/

public section

noncomputable section

universe u v

open AlgebraicTopology Bundle CategoryTheory Metric Module MonoidalCategory
open TauCeti.AssociatedBundle TauCeti.ComplexProjectiveSpace
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  (K : Type u) [Field K] [CharZero K]
  {ι : Type u} [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  (φ : (ι → sphere (0 : ℂ) 1) →* G) (hφ : Continuous φ)
  (hφM : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x)

include h hσ hσG hφ hφM

/-- **Every class of a Hamiltonian torus manifold extends to its Borel constructions.** Let a
compact Lie group `G` act smoothly by symplectomorphisms of a compact manifold `M`, with a moment
map, and let the torus `(S¹)^ι` act on `M` through a continuous homomorphism to `G`. Over every
field `K` of characteristic zero, restriction `Hᵐ(ETₙ ×_T M; K) ⟶ Hᵐ(M; K)` along the fibre
inclusion `v ↦ [x₀, v]` is surjective in every degree `m`. -/
theorem surjective_singularCohomologyMap_torusBorelFiberInclusion_of_charZero {n : ℕ}
    (x₀ : ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (m : ℕ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (TopCat.ofHom (torusBorelFiberInclusion M x₀)) m) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have : Small.{0} M := I'.small_of_lindelof M
  have := I'.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' M
  have := FiniteCWType.of_isManifold M I'
  -- The image of the torus in `G` is the closure of a one-parameter subgroup.
  have hT : Lie.IsTorus φ.range := by
    rw [MonoidHom.range_eq_map]
    exact Lie.isTorus_top.map φ hφ
  obtain ⟨ξ, hξ⟩ := hT.exists_closedOneParameterSubgroup_eq I
  have hmem (t : ι → sphere (0 : ℂ) 1) : φ t ∈ Lie.closedOneParameterSubgroup ξ :=
    hξ ▸ ⟨t, rfl⟩
  have hfix : MulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M =
      MulAction.fixedPoints (Lie.closedOneParameterSubgroup ξ) M := by
    refine Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx t ↦ (hφM t x).trans (hx ⟨φ t, hmem t⟩)⟩
    rintro ⟨g, hg⟩
    obtain ⟨t, rfl⟩ := hξ ▸ hg
    exact (hφM t x).symm.trans (hx t)
  have hM (q : ℕ) := finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) q
  have hD (q : ℕ) (hq : q ∉ Finset.range (finrank ℝ E' + 1)) : bettiNumber K M q = 0 :=
    bettiNumber_eq_zero_of_finrank_lt (I := I') (M := M) K (by rw [Finset.mem_range] at hq; omega)
  -- The total Betti numbers of `M` and of the fixed locus of the torus agree.
  let e : SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M ≃ₜ
      MulAction.fixedPoints (Lie.closedOneParameterSubgroup ξ) M :=
    Homeomorph.setCongr ((Set.ext fun x ↦ SubMulAction.mem_fixedPoints).trans hfix)
  have hle := (h.sum_bettiNumber_eq_sum_bettiNumber_fixedPoints_closedOneParameterSubgroup
    hσ hσG K ξ).le
  simp only [← e.toHomotopyEquiv.bettiNumber_eq K] at hle
  -- The torus acts through a compact Lie group, so its fixed locus is a deformation retract.
  refine (Lie.isTorus_closedOneParameterSubgroup ξ).elim (I := I) fun d ↦ ?_
  intros
  have := d.contMDiffSMul (I'' := I') (M := M)
  obtain ⟨V, hFV, r, hr, hV, hri, D, hDt⟩ :=
    exists_subMulAction_homotopy_fixedPoints_of_compactSpace I' 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
      (I := I) (Lie.closedOneParameterSubgroup ξ)).toSubmodule) (N := M)
      (fun t : ι → sphere (0 : ℂ) 1 ↦
        (⟨φ t, hmem t⟩ : Lie.closedOneParameterSubgroup ξ)) hφM hfix.subset
  exact surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le K hV hFV
    SubMulAction.fixedPoints.smul_eq_self _ r (SubMulAction.continuous_inclusionOfLE hFV) hr hri D
    hDt hM hD hle x₀ m

/-- **Rational equivariant formality of Hamiltonian torus manifolds.** Let a compact Lie group `G`
act smoothly by symplectomorphisms of a compact manifold `M`, with a moment map, and let the torus
`(S¹)^ι` act on `M` through a continuous homomorphism to `G`. Over every field `K` of characteristic
zero, all bases `b d` of `Hᵈ(M; K)` have lifts `e d` along the fibre inclusion `v ↦ [x₀, v]` to
classes of the finite Borel construction `ETₙ ×_T M` for which the Leray–Hirsch map
`⨁_{d + q = m} ⨁_j H^q((CPⁿ)^ι; K) ⟶ Hᵐ(ETₙ ×_T M; K)`, `(a_{d,j}) ↦ ∑ π^* a_{d,j} ⌣ e_{d,j}`, is
bijective in every degree `m`. The fixed points need not be isolated, and `M` may have odd
cohomology. -/
theorem exists_lerayHirsch_torusBorel_bijective_of_charZero {n : ℕ}
    (x₀ : ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) {κ : ℕ → Type v}
    [∀ d, DecidableEq (κ d)]
    (b : ∀ d, Basis (κ d) K ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} K)) K
      (𝟙_ (ModuleCat.{u} K)) d)) :
    ∃ e : ∀ d, κ d → (TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
        (𝟙_ (ModuleCat.{u} K)) K (𝟙_ (ModuleCat.{u} K)) d,
      (∀ d j, TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d
        (e d j) = b d j) ∧
      ∀ m, Function.Bijective (TopCat.lerayHirsch
        (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m e) := by
  have := FiniteCWType.of_isManifold M I'
  -- Surjectivity uses coefficients `ModuleCat.of K K`, which is
  -- `𝟙_ (ModuleCat K)` by definition, as the Leray–Hirsch statements expect.
  obtain ⟨e, he, hbij⟩ := exists_lerayHirsch_torusBorel_bijective_of_surjective (fun d ↦ ⇑(b d)) x₀
    (h.surjective_singularCohomologyMap_torusBorelFiberInclusion_of_charZero hσ hσG K φ hφ hφM x₀)
  exact ⟨e, he, fun m ↦ hbij m
    (fun d _ ↦ by
      have := finite_singularCohomology_of_finiteCWType M K d
      exact Module.Finite.finite_basis (b d))
    fun d _ ↦ ⟨(b d).linearIndependent, (b d).span_eq.ge⟩⟩

end TauCeti.SmoothTwoForm.IsMomentMap
