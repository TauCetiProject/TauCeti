/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Measure
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Symplectic.Manifold.Volume
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
import TauCeti.Geometry.Manifold.Measure.Differentiable
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Interior
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.AbsolutelyContinuous
import Mathlib.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

/-!
# The Duistermaat–Heckman measure of a symplectic toric manifold

Let a torus `G`, a compact connected commutative Lie group with Lie algebra `𝔤`, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and suppose that
`dim M = 2n` with `n = dim G`. So `(M, σ, μ)` is a symplectic toric manifold, with moment polytope
`Δ = conv μ(M)`. This file proves that its Duistermaat–Heckman measure, the pushforward
`μ_* |σⁿ / n!|` of the Liouville measure (`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure`), is

`μ_* |σⁿ / n!| = (2π)ⁿ vol|_Δ`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_eq_smul_restrict`),
where `vol` is the Lebesgue measure on `𝔤*` for which the weight lattice dual to the period lattice
`Λ_ℤ = {ξ | exp (2π ξ) = 1}` has covolume one (`TauCeti.Toric.IsIntegralLattice.dualMeasure`). In
particular the symplectic volume of `M` is `(2π)ⁿ vol(Δ)`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_univ_eq_mul_dualMeasure`). For the
Delzant quotient of a Delzant polytope this is
`TauCeti.Toric.IsDelzant.duistermaatHeckmanMeasure_delzantQuotientSymplecticForm`; here no
classification of toric manifolds is used.

The proof is local over the interior of `Δ`. The action is free over the interior
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range`), so there
the moment map is a submersion with a smooth local section `s`, defined on an open set `U ⊆ 𝔤*`.
For a `ℤ`-basis `R` of the period lattice and the dual basis `D` of `𝔤*`, the **angle map**

`Φ(θ, a) = exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Dⱼ)`

sweeps out the preimage of `U`, since the fibres of `μ` are orbits
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_eq_apply_iff_exists_smul_eq`) and every
element of the torus is an exponential. In its coordinates the symplectic form has the shape
`∑ᵢ dθᵢ ∧ daᵢ + β(a)`: the orbits are isotropic since `μ` is invariant, and an angle direction
pairs with an action direction by `σ(ξ_M, d(g •) (ds c)) = c ξ`, because `μ ∘ s` is the identity.
The term `β(a)`, which only involves the action directions, does not contribute to the top power,
so `Φ` pulls `σⁿ / n!` back to the standard volume form `dθ₁ ∧ da₁ ∧ ⋯ ∧ dθₙ ∧ daₙ`. On the open box
`(0, 2π)ⁿ × U` the angle map is injective, as the angles of two points of one free orbit differ by
a period, whose coordinates are integers; the remaining points of the preimage of `U` lie in the
image of the boundary of the box, which is null. Hence over `U` the Duistermaat–Heckman measure is
the image of Lebesgue measure on the box under `(θ, a) ↦ ∑ⱼ aⱼ Dⱼ`, which is `(2π)ⁿ` times the Haar
measure of `D`, the lattice-normalized measure. Countably many such `U` cover the interior of `Δ`.
The frontier of the convex set `Δ` is Lebesgue-null, and the Duistermaat–Heckman measure is
absolutely continuous
(`TauCeti.SmoothTwoForm.IsMomentMap.duistermaatHeckmanMeasure_absolutelyContinuous`), so neither
measure charges it.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_eq_smul_restrict`:
  the Duistermaat–Heckman measure of a symplectic toric manifold is `(2π)ⁿ` times the
  lattice-normalized Lebesgue measure on its moment polytope.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_univ_eq_mul_dualMeasure`: its
  symplectic volume is `(2π)ⁿ` times the lattice-normalized volume of the moment polytope.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 29 and 30.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The angle map of a section -/

/-- The exponential of a commutative Lie group is additive on the model space of its Lie
algebra. -/
private theorem mulInvariantExp_add' (v w : E) :
    mulInvariantExp (I := I) (G := G) (v + w : E) =
      mulInvariantExp (I := I) (G := G) v * mulInvariantExp (I := I) (G := G) w :=
  GroupLieAlgebra.mulInvariantExp_add v w

variable {n : ℕ} (R : Fin n → E) (D : Fin n → StrongDual ℝ E) (s : StrongDual ℝ E → M)

variable (I G) in
/-- The **angle map** `(θ, a) ↦ exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Dⱼ)` of a section `s` of the moment map,
for vectors `Rᵢ` of the Lie algebra `𝔤` and covectors `Dⱼ` of `𝔤*`. -/
private def angleMap (w : (Fin n → ℝ) × (Fin n → ℝ)) : M :=
  mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E) • s (∑ j, w.2 j • D j)

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The angle map is smooth wherever the section is. -/
private theorem contMDiffOn_angleMap {U : Set (StrongDual ℝ E)}
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U) :
    ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') ∞ (angleMap I G R D s)
      {w | ∑ j, w.2 j • D j ∈ U} := by
  have hexp : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) I ∞
      fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ mulInvariantExp (I := I) (G := G)
        (∑ i, w.1 i • R i : E) :=
    contMDiff_mulInvariantExp.comp (contMDiff_iff_contDiff.2 (by fun_prop))
  have hsec : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') ∞
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ s (∑ j, w.2 j • D j)) {w | ∑ j, w.2 j • D j ∈ U} :=
    hs.comp (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn fun _ hw ↦ hw
  exact (contMDiff_smul (I := I) (I' := 𝓘(ℝ, E')) (n := ∞)).comp_contMDiffOn
    (hexp.contMDiffOn.prodMk hsec)


/-- The line `t ↦ w + t • v` has derivative `v`. -/
private theorem hasMFDerivAt_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (w v : X) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, X) (fun t : ℝ ↦ w + t • v) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  refine HasFDerivAt.hasMFDerivAt ?_
  have h := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w).hasFDerivAt
  simp only [id_eq, one_smul] at h
  exact h.congr_fderiv (by ext; rfl)

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- A derivative is read off along lines: if `t ↦ f (w + t • v)` has derivative `u` at `0`, then
`df_w v = u`. -/
private theorem mfderiv_apply_eq_of_hasMFDerivAt_line {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → M} {w v : X} (hf : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, E') f w)
    {u : E'} (h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ ↦ f (w + t • v)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight u)) :
    mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E') f w v = u := by
  have hw0 : w + (0 : ℝ) • v = w := by simp
  have hf' : HasMFDerivAt 𝓘(ℝ, X) 𝓘(ℝ, E') f (w + (0 : ℝ) • v)
      (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E') f w) := by
    rw [hw0]
    exact hf.hasMFDerivAt
  have := congrArg (fun L ↦ L (1 : ℝ))
    ((hf'.comp (0 : ℝ) (hasMFDerivAt_line w v)).mfderiv.symm.trans h.mfderiv)
  refine Eq.trans (congrArg _ (one_smul ℝ v).symm) ?_
  exact this.trans (one_smul ℝ u)

variable {R D s}

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- In the angle directions, the angle map moves its points along the fundamental vector fields
of the `Rᵢ`. -/
private theorem mfderiv_angleMap_inl {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U) {w : (Fin n → ℝ) × (Fin n → ℝ)}
    (hw : ∑ j, w.2 j • D j ∈ U) (i : Fin n) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (angleMap I G R D s) w
        (Pi.single i 1, 0) =
      fundamentalVectorField (I := I) (G := G) 𝓘(ℝ, E') (R i) (angleMap I G R D s w) := by
  have hopen : IsOpen {w : (Fin n → ℝ) × (Fin n → ℝ) | ∑ j, w.2 j • D j ∈ U} :=
    hU.preimage (by fun_prop)
  refine mfderiv_apply_eq_of_hasMFDerivAt_line (((contMDiffOn_angleMap R D s hs).contMDiffAt
    (hopen.mem_nhds hw)).mdifferentiableAt (by simp)) ?_
  -- Moving the angle `θᵢ` by `t` acts by `exp (t Rᵢ)`, since `G` is commutative.
  have hcurve : (fun t : ℝ ↦ angleMap I G R D s (w + t • ((Pi.single i 1, 0) :
      (Fin n → ℝ) × (Fin n → ℝ)))) =
      fun t ↦ mulInvariantExp (I := I) (G := G) (t • R i : E) • angleMap I G R D s w := by
    funext t
    have hsum : (∑ k, (w.1 + t • Pi.single i 1 : Fin n → ℝ) k • R k : E) =
        (∑ k, w.1 k • R k) + t • R i := by
      simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
    simp only [angleMap, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero,
      add_zero, hsum]
    rw [mulInvariantExp_add', mul_comm, mul_smul]
  have hflow (ξ : GroupLieAlgebra I G) (z : M) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E')
      (fun t : ℝ ↦ mulInvariantExp (I := I) (G := G) (t • ξ) • z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fundamentalVectorField 𝓘(ℝ, E') ξ z)) := by
    have h := isMIntegralCurve_mulInvariantExp_smul_smul (I' := 𝓘(ℝ, E')) ξ z 0
    beta_reduce at h
    rw [zero_smul, mulInvariantExp_zero, one_smul] at h
    exact h
  rw [hcurve]
  exact hflow (R i) _

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- In the action directions, the angle map is the section followed by the action of the group
element `exp (∑ᵢ θᵢ Rᵢ)`. -/
private theorem mfderiv_angleMap_inr {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U) {w : (Fin n → ℝ) × (Fin n → ℝ)}
    (hw : ∑ j, w.2 j • D j ∈ U) (j : Fin n) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (angleMap I G R D s) w
        (0, Pi.single j 1) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E')
        (fun x : M ↦ mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E) • x)
        (s (∑ k, w.2 k • D k))
        (mfderiv 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s (∑ k, w.2 k • D k) (D j)) := by
  set y := ∑ k, w.2 k • D k
  set g := mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E)
  have hopen : IsOpen {w : (Fin n → ℝ) × (Fin n → ℝ) | ∑ j, w.2 j • D j ∈ U} :=
    hU.preimage (by fun_prop)
  refine mfderiv_apply_eq_of_hasMFDerivAt_line (((contMDiffOn_angleMap R D s hs).contMDiffAt
    (hopen.mem_nhds hw)).mdifferentiableAt (by simp)) ?_
  have hcurve : (fun t : ℝ ↦ angleMap I G R D s (w + t • ((0, Pi.single j 1) :
      (Fin n → ℝ) × (Fin n → ℝ)))) = (fun x : M ↦ g • x) ∘ s ∘ fun t ↦ y + t • D j := by
    funext t
    have hsum : (∑ k, (w.2 + t • Pi.single j 1 : Fin n → ℝ) k • D k) = y + t • D j := by
      simp [y, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
    simp only [angleMap, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero,
      add_zero, hsum, g, Function.comp_apply]
  have hy0 : y + (0 : ℝ) • D j = y := by simp
  have hsy : HasMFDerivAt 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s (y + (0 : ℝ) • D j)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s y) := by
    rw [hy0]
    exact ((hs.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hg : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s (y + (0 : ℝ) • D j))
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s y)) := by
    rw [hy0]
    exact ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt
      (by simp)).hasMFDerivAt
  rw [hcurve]
  exact (hg.comp (0 : ℝ) (hsy.comp (0 : ℝ) (hasMFDerivAt_line y (D j)))).congr_mfderiv
    (ContinuousLinearMap.ext fun (t : ℝ) ↦ by
      -- Unfold the composite applied to `t`; `rw` cannot see through the tangent-space types.
      change mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s y)
        (mfderiv 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s y (t • D j)) =
          t • mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s y)
            (mfderiv 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s y (D j))
      exact (congrArg (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s y))
        ((mfderiv 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s y).map_smul t (D j))).trans
          ((mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s y)).map_smul t _))

/-! ### The symplectic form in the coordinates of the angle map -/

omit [I.Boundaryless] [T2Space G] in
/-- **The orbits of a Hamiltonian torus action are isotropic**: `σ(ξ_M, η_M) = dμ_ξ(η_M) = 0`,
since the moment map is invariant. -/
private theorem eval₂_fundamentalVectorField_fundamentalVectorField
    (h : σ.HamiltonianTorusData μ) (ξ η : GroupLieAlgebra I G) (z : M) :
    SmoothBundleForm.eval₂ σ z (fundamentalVectorField 𝓘(ℝ, E') ξ z)
      (fundamentalVectorField 𝓘(ℝ, E') η z) = 0 := by
  rw [← InfinitesimalAction.fundamental_apply (I := I) (G := G) (I' := 𝓘(ℝ, E')) (M := M) ξ]
  refine ((isHamiltonianVectorField_iff.1 (h.isHamiltonianVectorField ξ)) z _).trans ?_
  exact mvfderiv_fundamentalVectorField_eq_zero_of_smul_invariant
    ((h.contMDiff ξ).mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (n := 1) z).mdifferentiableAt one_ne_zero)
    (fun g ↦ by rw [h.apply_smul_eq]) η

omit [I.Boundaryless] [T2Space G] in
/-- **The pairing of the angle and action directions.** If `s` is a section of the moment map
over an open set `U`, then `σ(ξ_M, d(g •) (ds c)) = c ξ` at `g • s y` for `y ∈ U`: the moment map is
invariant and `μ ∘ s` is the identity near `y`. -/
private theorem eval₂_fundamentalVectorField_mfderiv_smul_section (h : σ.HamiltonianTorusData μ)
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ y ∈ U, (LinearMap.toContinuousLinearMap (μ (s y)) : StrongDual ℝ E) = y)
    {y : StrongDual ℝ E} (hy : y ∈ U) (g : G) (ξ : GroupLieAlgebra I G) (c : StrongDual ℝ E) :
    SmoothBundleForm.eval₂ σ (g • s y) (fundamentalVectorField 𝓘(ℝ, E') ξ (g • s y))
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s y)
        (mfderiv 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s y c)) = c ξ := by
  set f : M → ℝ := fun x ↦ μ x ξ
  have hf : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ) ∞ f := h.contMDiff ξ
  have hsy : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s y :=
    (hs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s y) :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt (by simp)
  have hinv : f ∘ (fun x : M ↦ g • x) = f := funext fun x ↦ by simp [f, h.apply_smul_eq]
  -- Near `y`, the component `μ_ξ ∘ s` is the evaluation `y' ↦ y' ξ`.
  have hloc : f ∘ s =ᶠ[nhds y] fun y' : StrongDual ℝ E ↦ y' ξ :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun y' hy' ↦
      congrArg (fun L : StrongDual ℝ E ↦ L ξ) (hμs y' hy')
  rw [← InfinitesimalAction.fundamental_apply (I := I) (G := G) (I' := 𝓘(ℝ, E')) (M := M) ξ]
  refine ((isHamiltonianVectorField_iff.1 (h.isHamiltonianVectorField ξ)) (g • s y) _).trans ?_
  rw [← mvfderiv_comp_apply (s y) (hf.mdifferentiableAt (by simp)) hg, hinv]
  refine (mvfderiv_comp_apply y (hf.mdifferentiableAt (by simp)) hsy c).symm.trans ?_
  rw [hloc.mvfderiv_eq]
  refine (mvfderiv_eq_fderiv_apply _ y c).trans ?_
  -- `ξ` lives in `𝔤 = T₁G`, read as a vector of the model space `E` to evaluate covectors.
  have hev := (ContinuousLinearMap.apply ℝ ℝ (show E from ξ)).hasFDerivAt (x := y)
  exact congrArg (fun L : StrongDual ℝ E →L[ℝ] ℝ ↦ L c) hev.fderiv

/-- The standard frame `(e₁, f₁, …, eₙ, fₙ)` of `ℝⁿ × ℝⁿ`, indexed by pairs: `(i, 0) ↦ (eᵢ, 0)` and
`(i, 1) ↦ (0, eᵢ)`. -/
private def stdFrame (p : Fin n × Fin 2) : (Fin n → ℝ) × (Fin n → ℝ) :=
  if p.2 = 0 then (Pi.single p.1 1, 0) else (0, Pi.single p.1 1)

/-- **The symplectic volume in angle coordinates.** If the `Dⱼ` are dual to the `Rᵢ`, the
symplectic volume form takes the value `1` on the image of the standard frame under the
differential of the angle map: the angle directions span an isotropic subspace on which the
action directions pair by `δᵢⱼ`, and the pairing of two action directions does not contribute. -/
private theorem volumeForm_angleMap (h : σ.HamiltonianTorusData μ) {U : Set (StrongDual ℝ E)}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ y ∈ U, (LinearMap.toContinuousLinearMap (μ (s y)) : StrongDual ℝ E) = y)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0) {w : (Fin n → ℝ) × (Fin n → ℝ)}
    (hw : ∑ j, w.2 j • D j ∈ U) :
    (σ.volumeForm n).val (angleMap I G R D s w)
      (fun r ↦ mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (angleMap I G R D s) w
        (stdFrame (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) = 1 := by
  have hb0 (i : Fin n) : mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (angleMap I G R D s) w
      (stdFrame (i, 0)) = fundamentalVectorField (I := I) (G := G) 𝓘(ℝ, E') (R i)
        (angleMap I G R D s w) := mfderiv_angleMap_inl hU hs hw i
  have hb1 (j : Fin n) : mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (angleMap I G R D s) w
      (stdFrame (j, 1)) = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E')
      (fun x : M ↦ mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E) • x)
      (s (∑ k, w.2 k • D k))
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') s (∑ k, w.2 k • D k) (D j)) :=
    mfderiv_angleMap_inr hU hs hw j
  have hval := ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv
    (σ.val (angleMap I G R D s w)) (fun p ↦
      mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (angleMap I G R D s) w (stdFrame p))
    (fun i j ↦ by
      rw [← SmoothBundleForm.eval₂_apply, hb0, hb0]
      exact eval₂_fundamentalVectorField_fundamentalVectorField h _ _ _)
    (fun i j ↦ by
      rw [← SmoothBundleForm.eval₂_apply, hb0, hb1, ← hRD]
      exact eval₂_fundamentalVectorField_mfderiv_smul_section h hU hs hμs hw _ _ _)
  rw [SmoothTwoForm.volumeForm_apply, ContinuousAlternatingMap.smul_apply, hval, smul_eq_mul,
    inv_mul_cancel₀ (by positivity)]

/-! ### The angle map over a fundamental box -/

variable (I G) in
/-- The exponential of a commutative Lie group, as an additive homomorphism from the model space
of its Lie algebra. -/
private def expHom : E →+ Additive G :=
  AddMonoidHom.mk' (fun v ↦ Additive.ofMul (mulInvariantExp (I := I) (G := G) v))
    fun v w ↦ by rw [mulInvariantExp_add']; rfl

/-- **The angle map is injective on a fundamental box.** Over a set `U` on which the section `s`
lands in free orbits, two points `(θ, a)` and `(θ', a')` with angles in `(0, 2π)ⁿ` have the same
image only if they agree: the moment map recovers `a`, and the angles differ by a period of the
exponential, whose coordinates are integers. -/
private theorem injOn_angleMap (h : σ.HamiltonianTorusData μ) {U : Set (StrongDual ℝ E)}
    (hμs : ∀ y ∈ U, (LinearMap.toContinuousLinearMap (μ (s y)) : StrongDual ℝ E) = y)
    (hfree : ∀ y ∈ U, MulAction.stabilizer G (s y) = ⊥)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, D j v = k) :
    InjOn (angleMap I G R D s)
      ((univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)) ×ˢ {a | ∑ j, a j • D j ∈ U}) := by
  rintro ⟨θ, a⟩ ⟨hθ, ha⟩ ⟨θ', a'⟩ ⟨hθ', ha'⟩ heq
  -- The moment map recovers the action coordinates.
  have hy : ∑ j, a j • D j = ∑ j, a' j • D j := by
    have := congrArg (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) heq
    simpa only [angleMap, h.apply_smul_eq, hμs _ ha, hμs _ ha'] using this
  obtain rfl : a = a' := funext fun j ↦ by
    simpa [hRD] using congrArg (fun L : StrongDual ℝ E ↦ L (R j)) hy
  -- The angles differ by an element of the stabilizer, which is trivial.
  set A : E := ∑ i, θ i • R i
  set A' : E := ∑ i, θ' i • R i
  have hstab : mulInvariantExp (I := I) (G := G) (A - A' : E) = 1 := by
    have hmem : mulInvariantExp (I := I) (G := G) (A - A' : E) ∈
        MulAction.stabilizer G (s (∑ j, a j • D j)) := by
      rw [MulAction.mem_stabilizer_iff]
      refine smul_left_cancel (mulInvariantExp (I := I) (G := G) A') ?_
      rw [← mul_smul, mul_comm, ← mulInvariantExp_add', sub_add_cancel]
      exact heq
    rwa [hfree _ ha, Subgroup.mem_bot] at hmem
  refine Prod.ext (funext fun i ↦ ?_) rfl
  obtain ⟨k, hk⟩ := hlat ((2 * Real.pi)⁻¹ • (A - A')) (by
    rwa [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]) i
  -- The coordinates of `∑ₖ cₖ Rₖ` against the dual covectors are the `cₖ`.
  have hc (c : Fin n → ℝ) : D i (∑ k, c k • R k) = c i := by simp [map_sum, hRD]
  rw [map_smul, map_sub, hc, hc, smul_eq_mul] at hk
  -- An integer `k = (θᵢ - θ'ᵢ) / 2π` of absolute value less than one vanishes.
  have hθi := hθ i (mem_univ i)
  have hθ'i := hθ' i (mem_univ i)
  have hlt : |(k : ℝ)| < 1 := by
    rw [← hk, abs_mul, abs_inv, abs_of_pos Real.two_pi_pos, inv_mul_lt_iff₀ Real.two_pi_pos,
      mul_one, abs_sub_lt_iff]
    constructor <;> linarith [hθi.1, hθi.2, hθ'i.1, hθ'i.2]
  have hk0 : k = 0 := by
    have h1 : |k| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at h1
    omega
  rw [hk0, Int.cast_zero, mul_eq_zero, inv_eq_zero] at hk
  exact sub_eq_zero.1 (hk.resolve_left Real.two_pi_pos.ne')

/-- The exponential kills integer combinations of periods. -/
private theorem mulInvariantExp_sum_zsmul_eq_one
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (k : Fin n → ℤ) :
    mulInvariantExp (I := I) (G := G) (∑ i, k i • ((2 * Real.pi) • R i) : E) = 1 := by
  have : expHom I G (∑ i, k i • ((2 * Real.pi) • R i)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_zsmul]
    -- `expHom` is the exponential, read in `Additive G`.
    change k i • Additive.ofMul (mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E)) = 0
    rw [hper i, ofMul_one, smul_zero]
  exact this

omit [TopologicalSpace M] in
/-- **The angle map covers the preimage of `U`.** If every point over `U` lies in the orbit of
the section and every group element is an exponential, then every point over `U` is the image of a
point with angles in `[0, 2π)ⁿ`: reduce the coordinates of the exponent modulo the periods. -/
private theorem preimage_subset_image_angleMap {U : Set (StrongDual ℝ E)}
    (hfib : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∃ g : G, g • s (LinearMap.toContinuousLinearMap (μ x)) = x)
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hsum : ∀ ξ : E, ∑ i, D i ξ • R i = ξ)
    (hdual : ∀ y : StrongDual ℝ E, ∑ j, y (R j) • D j = y) :
    (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' U ⊆
      angleMap I G R D s '' ((univ.pi fun _ ↦ Ico 0 (2 * Real.pi)) ×ˢ
        {a | ∑ j, a j • D j ∈ U}) := by
  intro x hx
  obtain ⟨g, hg⟩ := hfib x hx
  obtain ⟨ξ, rfl⟩ := hexp g
  set y : StrongDual ℝ E := LinearMap.toContinuousLinearMap (μ x)
  have hp := Real.two_pi_pos
  -- Each coordinate of `ξ` is its reduction modulo `2π` plus an integer multiple of `2π`.
  have hξ : ξ = (∑ i, toIcoMod hp 0 (D i ξ) • R i) +
      ∑ i, toIcoDiv hp 0 (D i ξ) • ((2 * Real.pi) • R i) := by
    conv_lhs => rw [← hsum ξ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul hp 0 (D i ξ)]
    rw [add_smul, smul_assoc]
  have hexpξ : mulInvariantExp (I := I) (G := G) ξ =
      mulInvariantExp (I := I) (G := G) (∑ i, toIcoMod hp 0 (D i ξ) • R i : E) := by
    conv_lhs => rw [hξ]
    rw [mulInvariantExp_add', mulInvariantExp_sum_zsmul_eq_one hper, mul_one]
  refine ⟨(fun i ↦ toIcoMod hp 0 (D i ξ), fun j ↦ y (R j)),
    ⟨fun i _ ↦ toIcoMod_mem_Ico' hp _, by
      -- Membership in the set-builder set is membership of the sum in `U`.
      change _ ∈ U
      rw [hdual]
      exact hx⟩, ?_⟩
  simp only [angleMap, hdual]
  rw [← hexpξ, hg]

/-! ### The Liouville measure in angle coordinates -/

variable (n) in
/-- The standard frame `(eᵢ, 0), (0, eᵢ)` of `ℝⁿ × ℝⁿ` as a basis. -/
private def stdBasis : Basis (Fin n × Fin 2) ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ((Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))).reindex
    ((Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv).trans
      ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _))).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
  [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
private theorem coe_stdBasis : ⇑(stdBasis n) = stdFrame := by
  funext ⟨i, k⟩
  fin_cases k <;> simp [stdBasis, stdFrame, finTwoEquiv, Equiv.boolProdEquivSum]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
  [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- The standard frame normalizes Lebesgue measure. -/
private theorem addHaar_stdBasis : (stdBasis n).addHaar = volume := by
  rw [stdBasis, Basis.addHaar_reindex, Basis.prod_addHaar, Basis.addHaar_basisFun,
    Measure.volume_eq_prod]

variable (n) in
/-- The standard frame listed in the interleaved order `(e₁, 0), (0, e₁), …, (eₙ, 0), (0, eₙ)`. -/
private def stdBasisFin : Basis (Fin (2 * n)) ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (stdBasis n).reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))

variable (n) in
/-- The constant volume form of `ℝⁿ × ℝⁿ` taking the value `1` on the interleaved standard frame. -/
private def stdVolumeForm :
    RoughForm 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)) ℝ (2 * n) :=
  fun _ ↦ (stdBasisFin n).continuousDet

/-- **The angle map pulls the symplectic volume form back to the standard volume form.** On an
open set `W` of angle coordinates over `U`, the pullback of `σⁿ / n!` along the angle map is the
determinant form of the standard frame. -/
private theorem mpullback_volumeForm_angleMap (h : σ.HamiltonianTorusData μ)
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ y ∈ U, (LinearMap.toContinuousLinearMap (μ (s y)) : StrongDual ℝ E) = y)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0)
    (W : TopologicalSpace.Opens ((Fin n → ℝ) × (Fin n → ℝ)))
    (hW : ∀ w ∈ W, ∑ j, w.2 j • D j ∈ U) :
    TauCeti.mpullback 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E')
        (fun w : W ↦ angleMap I G R D s w) (σ.volumeForm n).val =
      TauCeti.mpullback 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
        (Subtype.val : W → (Fin n → ℝ) × (Fin n → ℝ)) (stdVolumeForm n) := by
  funext w
  have key (φ ψ : ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin (2 * n)]→L[ℝ] ℝ)
      (hφ : φ (stdBasisFin n) = 1) (hψ : ψ (stdBasisFin n) = 1) : φ = ψ :=
    (stdBasisFin n).topFormEquiv.injective (by
      rw [Module.Basis.topFormEquiv_apply, Module.Basis.topFormEquiv_apply, hφ, hψ])
  have hopen : IsOpen {w : (Fin n → ℝ) × (Fin n → ℝ) | ∑ j, w.2 j • D j ∈ U} :=
    hU.preimage (by fun_prop)
  have hΦ : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (angleMap I G R D s) w :=
    ((contMDiffOn_angleMap R D s hs).contMDiffAt
      (hopen.mem_nhds (hW w w.property))).mdifferentiableAt (by simp)
  have hcomp (v : (Fin n → ℝ) × (Fin n → ℝ)) :
      mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (fun w : W ↦ angleMap I G R D s w) w v =
        mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') (angleMap I G R D s) w v :=
    (mfderiv_comp_apply (g := angleMap I G R D s) w hΦ
      ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero) v).trans
        (congrArg _ (TauCeti.Manifold.mfderiv_subtype_val_apply w v))
  have hP : ⇑(stdBasisFin n) = fun r ↦ stdFrame (finProdFinEquiv.symm (Fin.cast
      (Nat.mul_comm 2 n) r)) := by
    rw [stdBasisFin, Module.Basis.coe_reindex_finProdFinEquiv, coe_stdBasis]
  refine key _ _ ((TauCeti.mpullback_apply _ _ w _).trans ?_)
    ((TauCeti.mpullback_apply _ _ w _).trans ?_)
  · exact (congrArg _ (funext fun r ↦ (hcomp _).trans (congrArg _ (congrFun hP r)))).trans
      (volumeForm_angleMap h hU hs hμs hRD (hW w w.property))
  · exact (congrArg (stdBasisFin n).continuousDet
      (funext fun r ↦ TauCeti.Manifold.mfderiv_subtype_val_apply w _)).trans
        (((stdBasisFin n).continuousDet_apply _).trans (stdBasisFin n).det_self)

/-- **The Liouville measure in angle coordinates.** On an open set `W` of angle coordinates over
`U` on which it is injective, the angle map carries Lebesgue measure to the Liouville measure of its
image. -/
private theorem map_volume_restrict_angleMap [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [Fact (finrank ℝ E' = 2 * n)] (h : σ.HamiltonianTorusData μ)
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ y ∈ U, (LinearMap.toContinuousLinearMap (μ (s y)) : StrongDual ℝ E) = y)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0) {W : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (hWo : IsOpen W) (hW : ∀ w ∈ W, ∑ j, w.2 j • D j ∈ U) (hinj : InjOn (angleMap I G R D s) W) :
    (volume.restrict W).map (angleMap I G R D s) =
      (σ.liouvilleMeasure n).restrict (angleMap I G R D s '' W) := by
  set WO : TopologicalSpace.Opens ((Fin n → ℝ) × (Fin n → ℝ)) := ⟨W, hWo⟩
  have : Fact (finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = 2 * n) :=
    ⟨by rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]⟩
  have : PolishSpace WO := hWo.polishSpace
  have hopen : IsOpen {w : (Fin n → ℝ) × (Fin n → ℝ) | ∑ j, w.2 j • D j ∈ U} :=
    hU.preimage (by fun_prop)
  have hΦ : ContinuousOn (angleMap I G R D s) W :=
    ((contMDiffOn_angleMap R D s hs).mono hW).continuousOn
  set f : WO → M := fun w ↦ angleMap I G R D s w
  have hfd : MDifferentiable 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, E') f := fun w ↦
    (((contMDiffOn_angleMap R D s hs).contMDiffAt
      (hopen.mem_nhds (hW w w.property))).mdifferentiableAt (by simp)).comp w
        ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero)
  have hf : MeasurableEmbedding f :=
    hfd.continuous.measurableEmbedding fun a b hab ↦ Subtype.ext (hinj a.property b.property hab)
  have hval : MeasurableEmbedding (Subtype.val : WO → (Fin n → ℝ) × (Fin n → ℝ)) :=
    MeasurableEmbedding.subtypeVal hWo.measurableSet
  have hψ : (stdVolumeForm n).measure = volume := by
    unfold stdVolumeForm
    rw [RoughForm.measure_eq_smul_addHaar (stdBasisFin n) (c := 1) fun _ ↦
        ((stdBasisFin n).continuousDet_apply _).trans (stdBasisFin n).det_self,
      abs_one, ENNReal.ofReal_one, one_smul, stdBasisFin, Basis.addHaar_reindex, addHaar_stdBasis]
  have hrange : range f = angleMap I G R D s '' W := by
    ext x
    simp [f, WO]
  have hrest : volume.restrict W =
      (volume.comap (Subtype.val : WO → (Fin n → ℝ) × (Fin n → ℝ))).map Subtype.val := by
    rw [hval.map_comap, Subtype.range_coe_subtype]
    rfl
  rw [hrest, AEMeasurable.map_map_of_aemeasurable
      (by rw [← hrest]; exact hΦ.aemeasurable hWo.measurableSet) hval.measurable.aemeasurable,
    ← hψ, ← hval.measure_mpullback ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero),
    ← mpullback_volumeForm_angleMap h hU hs hμs hRD WO hW, SmoothTwoForm.liouvilleMeasure_def,
    ← hrange]
  exact hf.map_measure_mpullback hfd _

/-- **The boundary of the fundamental box is Liouville-null**: its image under the smooth angle
map is a null set of `M`. -/
private theorem liouvilleMeasure_image_angleMap_eq_zero [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [Fact (finrank ℝ E' = 2 * n)] {U : Set (StrongDual ℝ E)}
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U) :
    σ.liouvilleMeasure n (angleMap I G R D s ''
      ((Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) \ univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)) ×ˢ
        {a | ∑ j, a j • D j ∈ U})) = 0 := by
  let _ : MeasurableSpace E' := borel E'
  have : BorelSpace E' := ⟨rfl⟩
  -- The boundary of the closed box `[0, 2π]ⁿ` is Lebesgue-null.
  have hbox : volume (Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) \
      univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)) = 0 :=
    (ae_eq_set.1 (Measure.univ_pi_Ioo_ae_eq_Icc (f := (0 : Fin n → ℝ))
      (g := fun _ ↦ 2 * Real.pi))).2
  have hnull : IsNullSet 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      ((Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) \ univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)) ×ˢ
        {a : Fin n → ℝ | ∑ j, a j • D j ∈ U}) := by
    rw [isNullSet_modelWithCornersSelf_iff (stdBasis n).addHaar, addHaar_stdBasis,
      Measure.volume_eq_prod, Measure.prod_prod, hbox, zero_mul]
  have hdim : finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ≤ finrank ℝ E' := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, (Fact.out : finrank ℝ E' = 2 * n), two_mul]
  rw [SmoothTwoForm.liouvilleMeasure_def]
  exact RoughForm.measure_eq_zero_of_isNullSet _ (hnull.image_of_mdifferentiableOn hdim
    (((contMDiffOn_angleMap R D s hs).mdifferentiableOn (by simp)).mono fun _ hw ↦ hw.2))

/-- **The preimage of `U` in angle coordinates.** Up to a Liouville-null set, the preimage of `U`
under the moment map is the image of the open fundamental box over `U`, so its Liouville measure is
the image of Lebesgue measure on that box. -/
private theorem liouvilleMeasure_restrict_preimage [T2Space M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M] [Fact (finrank ℝ E' = 2 * n)]
    (h : σ.HamiltonianTorusData μ) {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ y ∈ U, (LinearMap.toContinuousLinearMap (μ (s y)) : StrongDual ℝ E) = y)
    (hfree : ∀ y ∈ U, MulAction.stabilizer G (s y) = ⊥)
    (hfib : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∃ g : G, g • s (LinearMap.toContinuousLinearMap (μ x)) = x)
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, D j v = k)
    (hsum : ∀ ξ : E, ∑ i, D i ξ • R i = ξ)
    (hdual : ∀ y : StrongDual ℝ E, ∑ j, y (R j) • D j = y) :
    (σ.liouvilleMeasure n).restrict
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' U) =
      (volume.restrict ((univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)) ×ˢ
        {a | ∑ j, a j • D j ∈ U})).map (angleMap I G R D s) := by
  set W := (univ.pi fun _ ↦ Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ {a : Fin n → ℝ | ∑ j, a j • D j ∈ U}
  have hWo : IsOpen W := (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).prod
    (hU.preimage (by fun_prop))
  rw [map_volume_restrict_angleMap h hU hs hμs hRD hWo (fun _ hw ↦ hw.2)
    (injOn_angleMap h hμs hfree hRD hlat)]
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · -- Off the image of the open box, the preimage of `U` lies in the null image of its boundary.
    refine measure_mono_null (fun x hx ↦ ?_)
      (liouvilleMeasure_image_angleMap_eq_zero (I := I) (G := G) (σ := σ) (R := R) (D := D) hs)
    obtain ⟨⟨θ, a⟩, ⟨hθ, ha⟩, rfl⟩ := preimage_subset_image_angleMap hfib hexp hper hsum hdual
      hx.1
    refine ⟨(θ, a), ⟨⟨⟨fun i ↦ (hθ i (mem_univ i)).1, fun i ↦ (hθ i (mem_univ i)).2.le⟩,
      fun hθ' ↦ hx.2 ⟨(θ, a), ⟨hθ', ha⟩, rfl⟩⟩, ha⟩, rfl⟩
  · -- The image of the box lies over `U`.
    refine (measure_mono_null (fun x hx ↦ ?_) measure_empty)
    obtain ⟨⟨⟨θ, a⟩, ⟨-, ha⟩, rfl⟩, hx⟩ := hx
    exact (hx (by simpa [angleMap, h.apply_smul_eq, hμs _ ha] using ha)).elim

/-- **The Duistermaat–Heckman measure over a free chart.** Over an open set `U` of `𝔤*` with a
smooth section `s` of the moment map landing in free orbits, the Duistermaat–Heckman measure is
`(2π)ⁿ` times the Haar measure of the basis `B` dual to a basis `R` of the period lattice. -/
private theorem restrict_duistermaatHeckmanMeasure_eq [T2Space M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M] [Fact (finrank ℝ E' = 2 * n)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ y ∈ U, (LinearMap.toContinuousLinearMap (μ (s y)) : StrongDual ℝ E) = y)
    (hfree : ∀ y ∈ U, MulAction.stabilizer G (s y) = ⊥)
    (hfib : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      ∃ g : G, g • s (LinearMap.toContinuousLinearMap (μ x)) = x)
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRD : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k)
    (hsum : ∀ ξ : E, ∑ i, B i ξ • R i = ξ)
    (hdual : ∀ y : StrongDual ℝ E, ∑ j, y (R j) • B j = y) :
    (σ.duistermaatHeckmanMeasure n
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict U =
      ENNReal.ofReal (2 * Real.pi) ^ n • B.addHaar.restrict U := by
  have hμ : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  set L : (Fin n → ℝ) → StrongDual ℝ E := fun a ↦ ∑ j, a j • B j
  have hLc : Continuous L := by fun_prop
  -- The coordinates in `B` carry Lebesgue measure to the Haar measure of `B`.
  have hLvol : volume.map L = B.addHaar := by
    have hB : (Pi.basisFun ℝ (Fin n)).map B.equivFunL.symm.toLinearEquiv = B :=
      Basis.eq_of_apply_eq fun i ↦ by
        rw [Basis.map_apply, Pi.basisFun_apply]
        exact _root_.Basis.equivFun_symm_single B i
    have hL : L = B.equivFunL.symm := funext fun a ↦ (B.equivFun_symm_apply a).symm
    rw [hL, ← Basis.addHaar_basisFun, Module.Basis.map_addHaar, hB]
  set W := (univ.pi fun _ ↦ Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ {a : Fin n → ℝ | ∑ j, a j • B j ∈ U}
  have hWo : IsOpen W :=
    (isOpen_set_pi (finite_univ (α := Fin n)) fun _ _ ↦ isOpen_Ioo).prod (hU.preimage hLc)
  -- Over `W`, the moment map reads off the action coordinates.
  have hcoord : (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ∘
      angleMap I G R B s =ᵐ[volume.restrict W] L ∘ Prod.snd :=
    (ae_restrict_iff' hWo.measurableSet).2 (Filter.Eventually.of_forall fun w hw ↦ by
      simp [angleMap, h.apply_smul_eq, hμs _ hw.2, L])
  rw [duistermaatHeckmanMeasure_def, Measure.restrict_map hμ hU.measurableSet,
    liouvilleMeasure_restrict_preimage h hU hs hμs hfree hfib hexp hRD hper hlat hsum hdual,
    AEMeasurable.map_map_of_aemeasurable hμ.aemeasurable
      (((contMDiffOn_angleMap R B s hs).mono fun w (hw : w ∈ W) ↦ hw.2).continuousOn.aemeasurable
        hWo.measurableSet),
    Measure.map_congr hcoord, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.map_map hLc.measurable measurable_snd, Measure.map_snd_prod,
    Measure.restrict_apply_univ, Real.volume_pi_Ioo, Measure.map_smul,
    -- The action coordinates over `U` are the preimage of `U` under `L`.
    show {a : Fin n → ℝ | ∑ j, a j • B j ∈ U} = L ⁻¹' U from rfl,
    ← Measure.restrict_map hLc.measurable hU.measurableSet, hLvol]
  · simp [Finset.prod_const]
  · exact hLc.measurable.aemeasurable

/-! ### The Duistermaat–Heckman measure of a symplectic toric manifold -/

/-- **A free chart at every interior point of the moment polytope.** Every interior point `y₀` of
the moment polytope of a symplectic toric manifold has an open neighbourhood inside the interior
on which the Duistermaat–Heckman measure is `(2π)ⁿ` times the Haar measure of `B`: the action is
free over the interior, so the moment map is a submersion there and has a local section. -/
private theorem exists_isOpen_restrict_duistermaatHeckmanMeasure_eq [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [CompactSpace G] [FaithfulSMul G M] [MeasurableSpace M] [BorelSpace M]
    [Fact (finrank ℝ E' = 2 * n)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRD : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k)
    (hsum : ∀ ξ : E, ∑ i, B i ξ • R i = ξ)
    (hdual : ∀ y : StrongDual ℝ E, ∑ j, y (R j) • B j = y) {y₀ : StrongDual ℝ E}
    (hy₀ : y₀ ∈ interior (convexHull ℝ
      (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)))) :
    ∃ U, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ interior (convexHull ℝ
        (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))) ∧
      (σ.duistermaatHeckmanMeasure n
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict U =
        ENNReal.ofReal (2 * Real.pi) ^ n • B.addHaar.restrict U := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set μ' : M → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ x)
  have hconv : Convex ℝ (range μ') := by
    have := (h.toIsMomentMap.convex_range hσ h.mpullback_smul).linear_image
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
    rwa [← range_comp] at this
  obtain ⟨x₀, hx₀⟩ : y₀ ∈ range μ' := hconv.convexHull_eq ▸ interior_subset hy₀
  have hstab (x : M) (hx : μ' x ∈ interior (convexHull ℝ (range μ'))) :
      MulAction.stabilizer G x = ⊥ :=
    h.toIsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range hσ h.mpullback_smul
      hdim.le hx
  have hsurj : Surjective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E) μ' x₀) :=
    (h.toIsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff
      (hσ.isNondegenerate.nondegenerate_bilinFormAt x₀)).2
      ((h.toIsMomentMap.stabilizer_eq_bot_iff_isotropy_eq_bot hσ h.mpullback_smul hdim.le).1
        (hstab x₀ (hx₀ ▸ hy₀)))
  obtain ⟨U₁, hU₁, hxU₁, s, -, hs, hμs⟩ :=
    (h.toIsMomentMap.contMDiff_toContinuousLinearMap.contMDiffOn
      |>.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ (mem_univ x₀) (by simp)
        hsurj).exists_contMDiffOn_section
  refine ⟨U₁ ∩ interior (convexHull ℝ (range μ')), hU₁.inter isOpen_interior,
    ⟨hx₀ ▸ hxU₁, hy₀⟩, inter_subset_right, ?_⟩
  refine restrict_duistermaatHeckmanMeasure_eq (R := R) (s := s) h B (hU₁.inter isOpen_interior)
    (hs.mono inter_subset_left) (fun y hy ↦ hμs y hy.1)
    (fun y hy ↦ hstab _ (by
      have hy' : μ' (s y) = y := hμs y hy.1
      rw [hy']
      exact hy.2)) (fun x hx ↦ ?_) hexp hRD hper hlat
    hsum hdual
  -- Every point over `U` lies in the orbit of the section, since the fibres are orbits.
  exact (h.apply_eq_apply_iff_exists_smul_eq hσ hdim _ x).1
    ((LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).injective
      (hμs _ hx.1))

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsTopologicalGroup G] [CompactSpace G]
  [ConnectedSpace G] [FaithfulSMul G M] [MeasurableSpace M] [BorelSpace M]
  [Fact (finrank ℝ E' = 2 * n)] [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]

/-- **A lattice-normalized free chart at every interior point.** For a basis `b` of the period
lattice, the vectors `Rᵢ = b i` of the Lie algebra and the dual basis `Dⱼ` of `𝔤*` satisfy the
lattice hypotheses of the free charts, and the Haar measure of `D` is the lattice-normalized
measure. -/
private theorem exists_restrict_duistermaatHeckmanMeasure_interior (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {y₀ : StrongDual ℝ E}
    (hy₀ : y₀ ∈ interior (convexHull ℝ
      (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)))) :
    ∃ U, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ interior (convexHull ℝ
        (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))) ∧
      (σ.duistermaatHeckmanMeasure n
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict U =
        ENNReal.ofReal (2 * Real.pi) ^ n •
          (isIntegralLattice_periodLatticeMap I G).dualMeasure.restrict U := by
  set hL := isIntegralLattice_periodLatticeMap I G
  have hn : finrank ℝ E = n := by
    have := (Fact.out : finrank ℝ E' = 2 * n)
    omega
  have := hL.free
  have := hL.finite
  let b : Basis (Fin n) ℤ (periodLattice I G) :=
    Module.finBasisOfFinrankEq ℤ _ (hL.finrank_eq.trans hn)
  rw [← hL.addHaar_dualBasis b]
  refine exists_isOpen_restrict_duistermaatHeckmanMeasure_eq (R := fun i ↦ periodLatticeMap I G
    (b i)) h hσ hdim (hL.dualBasis b) (fun g ↦ ?_) (fun i j ↦ hL.dualBasis_apply_apply b j i)
    (fun i ↦ (mulInvariantExp_two_pi_smul_eq_one_iff I G _).2 ⟨b i, rfl⟩) (fun v hv j ↦ ?_)
    (hL.sum_dualBasis_apply_smul b) (fun y ↦ ?_) hy₀
  · obtain ⟨X, hX⟩ := lieExp_surjective_of_preconnectedSpace (I := I) g
    exact ⟨_, (lieExp_eq_mulInvariantExp X).symm.trans hX⟩
  · obtain ⟨m, rfl⟩ := (mulInvariantExp_two_pi_smul_eq_one_iff I G v).1 hv
    exact ⟨b.repr m j, hL.dualBasis_apply_apply_eq_repr b j m⟩
  · conv_rhs => rw [← (hL.dualBasis b).sum_repr y]
    simp [Toric.IsIntegralLattice.dualBasis_repr]

/-- **The Duistermaat–Heckman measure of a symplectic toric manifold.** Let a torus `G` act
effectively on a compact connected symplectic manifold `(M, σ)` of dimension `2n = 2 dim G` with
moment map `μ`. Then the pushforward `μ_* |σⁿ / n!|` of the Liouville measure is `(2π)ⁿ` times the
Lebesgue measure on the moment polytope `Δ = conv μ(M)`, normalized so that the weight lattice dual
to the period lattice `Λ_ℤ = {ξ | exp (2π ξ) = 1}` has covolume one. -/
theorem duistermaatHeckmanMeasure_eq_smul_restrict (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    σ.duistermaatHeckmanMeasure n
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.restrict
          (convexHull ℝ
            (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))) := by
  set ν := (isIntegralLattice_periodLatticeMap I G).dualMeasure
  set μ' : M → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ x)
  set Δ := convexHull ℝ (range μ')
  set DH := σ.duistermaatHeckmanMeasure n μ'
  have hμ : Measurable μ' := h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  -- The interior of `Δ` is covered by countably many free charts.
  have hS : DH.restrict (interior Δ) =
      (ENNReal.ofReal (2 * Real.pi) ^ n • ν.restrict Δ).restrict (interior Δ) := by
    choose U hU hyU hUS hUeq using fun y : interior Δ ↦
      exists_restrict_duistermaatHeckmanMeasure_interior (n := n) h hσ hdim y.property
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
    have hcover : ⋃ y ∈ T, U y = interior Δ := hTU.trans (Subset.antisymm (iUnion_subset hUS)
      fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyU _⟩)
    rw [← hcover, Measure.restrict_biUnion_congr hTc]
    intro y _
    rw [hUeq y, Measure.restrict_smul, Measure.restrict_restrict (hU y).measurableSet,
      inter_eq_left.2 ((hUS y).trans interior_subset)]
  -- Both measures vanish off the interior: `μ` lands in `Δ`, and the frontier of `Δ` is null.
  have hfr : ν (frontier Δ) = 0 := (convex_convexHull ℝ _).addHaar_frontier ν
  have hsub : (interior Δ)ᶜ ⊆ Δᶜ ∪ frontier Δ := fun y hy ↦ by
    by_cases hyΔ : y ∈ Δ
    · exact Or.inr ⟨subset_closure hyΔ, hy⟩
    · exact Or.inl hyΔ
  have h1 : DH (interior Δ)ᶜ = 0 := by
    let _ : MeasurableSpace E' := borel E'
    have : BorelSpace E' := ⟨rfl⟩
    refine measure_mono_null hsub (measure_union_null (measure_mono_null
      (compl_subset_compl.2 (subset_convexHull ℝ _)) ?_)
      ((h.toIsMomentMap.duistermaatHeckmanMeasure_absolutelyContinuous hσ.isNondegenerate ν) hfr))
    -- `DH` is the pushforward of the Liouville measure, by definition.
    rw [show DH = (σ.liouvilleMeasure n).map μ' from
        duistermaatHeckmanMeasure_def (σ := σ) (n := n) (μ := μ'),
      Measure.map_apply_of_aemeasurable hμ.aemeasurable (isCompact_range
        h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous).isClosed.measurableSet.compl]
    exact measure_mono_null (fun x hx ↦ hx (mem_range_self x)) measure_empty
  have h2 : (ENNReal.ofReal (2 * Real.pi) ^ n • ν.restrict Δ) (interior Δ)ᶜ = 0 := by
    rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply isOpen_interior.measurableSet.compl,
      measure_mono_null (fun y (hy : y ∈ (interior Δ)ᶜ ∩ Δ) ↦
        (⟨subset_closure hy.2, hy.1⟩ : y ∈ closure Δ \ interior Δ)) hfr, smul_zero]
  rw [← Measure.restrict_add_restrict_compl (μ := DH) isOpen_interior.measurableSet,
    ← Measure.restrict_add_restrict_compl (μ := ENNReal.ofReal (2 * Real.pi) ^ n • ν.restrict Δ)
      isOpen_interior.measurableSet, hS, Measure.restrict_eq_zero.2 h1,
    Measure.restrict_eq_zero.2 h2]

/-- **The symplectic volume of a symplectic toric manifold** is `(2π)ⁿ` times the
lattice-normalized volume of its moment polytope. -/
theorem liouvilleMeasure_univ_eq_mul_dualMeasure (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    σ.liouvilleMeasure n univ = ENNReal.ofReal (2 * Real.pi) ^ n *
      (isIntegralLattice_periodLatticeMap I G).dualMeasure
        (convexHull ℝ
          (range fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))) := by
  rw [← duistermaatHeckmanMeasure_univ
      h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable,
    duistermaatHeckmanMeasure_eq_smul_restrict h hσ hdim, FunLike.coe_smul, Pi.smul_apply,
    Measure.restrict_apply_univ, smul_eq_mul]

end TauCeti.SmoothTwoForm.HamiltonianTorusData
