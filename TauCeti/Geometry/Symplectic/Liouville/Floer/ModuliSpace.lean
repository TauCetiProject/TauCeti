/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Exact
public import TauCeti.Geometry.Symplectic.Liouville.Floer.NoEscape

/-!
# Moduli spaces of Floer trajectories on Liouville completions

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, with
radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W` on its cylindrical end, and let
`R ≥ 1`. Let `G` be a smooth time-dependent Hamiltonian that is linear at infinity,
`G_t = a r + b(t)` on `{r > R}`, and let `J_t` be almost complex structures tamed by `ω` and of
contact type on `{r > R}`. When the slope `a` is not a period of the Reeb flow on the boundary, all
one-periodic orbits of `G` lie in `{r ≤ R}`; contractible or not, they generate the Floer complex of
`G`, from which symplectic homology is built as the slope grows, and its differential counts points
of the moduli spaces of Floer trajectories between them. This file proves the topological properties
of these moduli spaces. Its results hold for every slope `a`, but only for loops in `{r ≤ R}`.

By the maximum principle every trajectory between two loops in `{r ≤ R}` stays in `{r ≤ R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory`), which
is compact, although `M` is not. So the results for exact manifolds
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Exact`) apply, for the action
`A_G(x) = -∫_x α - ∫₀¹ G(t, x(t)) dt` (`TauCeti.exactLoopAction`). For two loops `x₀`, `x₁` in
`{r ≤ R}`:

* the energy of every trajectory from `x₀` to `x₁` is `A_G(x₀) - A_G(x₁)`, which needs neither the
  behaviour of `G` and `J` at infinity nor the loops to lie in `{r ≤ R}`;
* the moduli space is homeomorphic to the space of trajectories whose loop at `s = 0` has a given
  action strictly between `A_G(x₁)` and `A_G(x₀)`, and it is metrizable;
* if the one-periodic orbits in `{r ≤ R}` are nondegenerate, sequences of trajectories converge to
  broken trajectories, and the moduli space is compact if no such orbit has action strictly between
  `A_G(x₁)` and `A_G(x₀)`.

No transversality is assumed, so the moduli spaces need not be manifolds.

## Main results

In the namespace `TauCeti.IsLiouvilleCompletion`:

* `liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory`: trajectories stay in `{r ≤ R}`.
* `lintegral_floerEnergyDensity_of_isFreeLoopFloerTrajectory`: the energy identity.
* `freeLoopFloerModuliSpaceHomeomorph`: the moduli space is homeomorphic to a level slice.
* `metrizableSpace_freeLoopFloerModuliSpace`: the moduli space is metrizable.
* `exists_subseq_forall_tendsto_translationFlow`: convergence to broken trajectories.
* `compactSpace_freeLoopFloerModuliSpace`: compactness under a gap in the action.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer trajectories of Hamiltonians linear at infinity).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3 (compactness up to breaking).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti.IsLiouvilleCompletion

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {R : ℝ} {G : ℝ → M → ℝ} {J : ℝ → SmoothAlmostComplexStructure I M} {a : ℝ} {b : ℝ → ℝ}
  {x₀ x₁ : ℝ → M}

variable (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
  (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
  (hGlin : ∀ t x, R < liouvilleRadialCoordinate Z W x →
    G t x = a * liouvilleRadialCoordinate Z W x + b t)
  (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞)
    (Floer.almostComplexInChartAt I β fun t ↦ (J t).almostComplexStructureAt)
    (univ ×ˢ (extChartAt I β).target))
  (hJt : ∀ t, ω.Tames (J t))
  (hJc : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
    mvfderiv I (liouvilleRadialCoordinate Z W) x (J t x v) = -α.val x ![v])
  (hx₀R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₀ t) ≤ R)
  (hx₁R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₁ t) ≤ R)

include h hG hJ hJt in
/-- **The energy identity on a Liouville completion.** The energy of a Floer trajectory between two
loops `x₀`, `x₁` is the difference `A_G(x₀) - A_G(x₁)` of their actions. -/
theorem lintegral_floerEnergyDensity_of_isFreeLoopFloerTrajectory {u : ℝ × ℝ → M}
    (hu : IsFreeLoopFloerTrajectory ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁ u) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ G w.2) u z) =
      ENNReal.ofReal (exactLoopAction α.val G x₀ - exactLoopAction α.val G x₁) :=
  hu.lintegral_floerEnergyDensity h.isNondegenerate h.mextDeriv_eq hG hJ
    (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))

include h hZ hR hG hGlin hJ hJt hJc hx₀R hx₁R

/-- **Floer trajectories do not escape to infinity.** Let `r` be the radial coordinate of a
completion of the Liouville domain `W`, let `R ≥ 1`, let `G` be a smooth Hamiltonian with
`G_t = a r + b(t)` on `{r > R}` and let `J_t` be almost complex structures tamed by `ω` and of
contact type on `{r > R}`. Then every Floer trajectory between two loops in `{r ≤ R}` has values in
`{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory {u : ℝ × ℝ → M}
    (hu : IsFreeLoopFloerTrajectory ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁ u)
    (z : ℝ × ℝ) : liouvilleRadialCoordinate Z W (u z) ≤ R :=
  h.liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv hZ hR
    (K := fun z ↦ G z.2) (J := fun z ↦ J z.2) (a := fun _ ↦ a) (b := fun z ↦ b z.2)
    (fun z ↦ hGlin z.2) (differentiable_const a) (fun _ ↦ monotone_const) (fun z ↦ hJc z.2)
    (fun z x _ ↦ (hJt z.2).eval₂_nonneg x)
    ((hu.contMDiff h.isNondegenerate hG hJ).of_le (by simp)) hu.apply_add_one
    hu.isComplexLinearMap hx₀R hx₁R
    (fun t _ ↦ (hu.tendsto_atBot t).mono_left (prod_mono_right _ nhdsWithin_le_nhds))
    (fun t _ ↦ (hu.tendsto_atTop t).mono_left (prod_mono_right _ nhdsWithin_le_nhds)) z

/-- **The moduli space of Floer trajectories on a Liouville completion is a level slice.** For two
loops `x₀`, `x₁` in `{r ≤ R}` and a value `c` strictly between the actions of `x₁` and `x₀`, the
space of Floer trajectories from `x₀` to `x₁` modulo translation is homeomorphic to the space of
trajectories whose loop at `s = 0` has action `c`. -/
noncomputable def freeLoopFloerModuliSpaceHomeomorph {c : ℝ}
    (hc : c ∈ Ioo (exactLoopAction α.val G x₁) (exactLoopAction α.val G x₀)) :
    FreeLoopFloerModuliSpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁ ≃ₜ
      ↥(freeLoopFloerTrajectorySpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁ ∩
        {u | exactLoopAction α.val G (fun t ↦ u (0, t)) = c}) :=
  SmoothTwoForm.freeLoopFloerModuliSpaceHomeomorph h.isNondegenerate h.mextDeriv_eq
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) hG hJ
    (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
    (fun _ ↦ h.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory hZ hR hG hGlin hJ hJt hJc
      hx₀R hx₁R) hc

/-- The inverse of `TauCeti.IsLiouvilleCompletion.freeLoopFloerModuliSpaceHomeomorph` sends a
trajectory of the level slice to its class. -/
@[simp]
theorem freeLoopFloerModuliSpaceHomeomorph_symm_apply {c : ℝ}
    (hc : c ∈ Ioo (exactLoopAction α.val G x₁) (exactLoopAction α.val G x₀))
    (u : ↥(freeLoopFloerTrajectorySpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁ ∩
      {u | exactLoopAction α.val G (fun t ↦ u (0, t)) = c})) :
    (h.freeLoopFloerModuliSpaceHomeomorph hZ hR hG hGlin hJ hJt hJc hx₀R hx₁R hc).symm u =
      Quotient.mk _ ⟨u.val, u.property.1⟩ :=
  SmoothTwoForm.freeLoopFloerModuliSpaceHomeomorph_symm_apply _ _ _ _ _ _ _ _ u

/-- `TauCeti.IsLiouvilleCompletion.freeLoopFloerModuliSpaceHomeomorph` sends the class of a
trajectory `u` to a trajectory `v` of the level slice exactly when `u` is a translate of `v`. -/
theorem freeLoopFloerModuliSpaceHomeomorph_mk_eq_iff {c : ℝ}
    (hc : c ∈ Ioo (exactLoopAction α.val G x₁) (exactLoopAction α.val G x₀))
    (u : freeLoopFloerTrajectorySpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁)
    (v : ↥(freeLoopFloerTrajectorySpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁ ∩
      {u | exactLoopAction α.val G (fun t ↦ u (0, t)) = c})) :
    h.freeLoopFloerModuliSpaceHomeomorph hZ hR hG hGlin hJ hJt hJc hx₀R hx₁R hc
        (Quotient.mk _ u) = v ↔
      ∃ s : ℝ, translationFlow ((1, 0) : ℝ × ℝ) s v.val = u.val :=
  SmoothTwoForm.freeLoopFloerModuliSpaceHomeomorph_mk_eq_iff _ _ _ _ _ _ _ _ u v

/-- `TauCeti.IsLiouvilleCompletion.freeLoopFloerModuliSpaceHomeomorph` sends the class of a
trajectory to its translate whose loop at `s = 0` has action `c`. -/
@[simp]
theorem coe_freeLoopFloerModuliSpaceHomeomorph_mk {c : ℝ}
    (hc : c ∈ Ioo (exactLoopAction α.val G x₁) (exactLoopAction α.val G x₀))
    (u : freeLoopFloerTrajectorySpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁) :
    (h.freeLoopFloerModuliSpaceHomeomorph hZ hR hG hGlin hJ hJt hJc hx₀R hx₁R hc
        (Quotient.mk _ u) : C(ℝ × ℝ, M)) =
      translationFlow ((1, 0) : ℝ × ℝ) (Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ))
        (fun u ↦ exactLoopAction α.val G fun t ↦ u (0, t)) c u) u :=
  SmoothTwoForm.coe_freeLoopFloerModuliSpaceHomeomorph_mk _ _ _ _ _ _ _ _ u

/-- **The moduli space of Floer trajectories on a Liouville completion is metrizable**, for two
loops in `{r ≤ R}`. -/
theorem metrizableSpace_freeLoopFloerModuliSpace : MetrizableSpace
    (FreeLoopFloerModuliSpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁) :=
  SmoothTwoForm.metrizableSpace_freeLoopFloerModuliSpace h.isNondegenerate h.mextDeriv_eq
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) hG hJ
    (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
    fun _ ↦ h.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory hZ hR hG hGlin hJ hJt hJc
      hx₀R hx₁R

variable (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
  (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 1) (x 0))

include hnd

/-- **Floer trajectories on a Liouville completion converge to broken trajectories.** Suppose that
the one-periodic orbits of `G` in `{r ≤ R}` are nondegenerate, and let `u k` be Floer trajectories
from `x₀` to `x₁ ≠ x₀`, two loops in `{r ≤ R}`. Then there are a subsequence `u (φ n)`, orbits
`x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` in `{r ≤ R}` of strictly decreasing action, Floer trajectories
`g j` from `y j` to `y (j + 1)` in `{r ≤ R}`, and shifts `τ j n` with `τ (j + 1) n - τ j n → ∞`,
such that the translates of `u (φ n)` by `τ j n` converge to `g j` in the compact-open topology. -/
theorem exists_subseq_forall_tendsto_translationFlow (hne : x₀ ≠ x₁) {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, u k ∈
      freeLoopFloerTrajectorySpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → C(ℝ × ℝ, M), ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1 ∧
        ∀ t, liouvilleRadialCoordinate Z W (y i t) ≤ R) ∧
      StrictAnti (fun i ↦ exactLoopAction α.val G (y i)) ∧
      (∀ j, g j ∈ freeLoopFloerTrajectorySpace ω G (fun t ↦ (J t).almostComplexStructureAt)
          (y j.castSucc) (y j.succ) ∧
        ∀ z, liouvilleRadialCoordinate Z W (g j z) ≤ R) ∧
      (∀ j, Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (τ j n) (u (φ n))) atTop
        (𝓝 (g j))) ∧
      ∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop :=
  exists_subseq_forall_tendsto_translationFlow_freeLoop h.isNondegenerate h.mextDeriv_eq
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) hG hJ
    (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
    (h.isNondegenerate.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq
      (K := {x | liouvilleRadialCoordinate Z W x ≤ R}) (hG.of_le (by simp)) hnd) hne hu
    fun k ↦ h.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory hZ hR hG hGlin hJ hJt hJc
      hx₀R hx₁R (mem_freeLoopFloerTrajectorySpace.1 (hu k))

/-- **Compactness of the moduli space on a Liouville completion.** Suppose that the one-periodic
orbits of `G` in `{r ≤ R}` are nondegenerate, and that none of them has action strictly between
those of `x₁` and `x₀`, two loops in `{r ≤ R}`. Then the space of Floer trajectories from `x₀` to
`x₁` modulo translation is compact. -/
theorem compactSpace_freeLoopFloerModuliSpace
    (hgap : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) → exactLoopAction α.val G x ∉
        Ioo (exactLoopAction α.val G x₁) (exactLoopAction α.val G x₀)) :
    CompactSpace (FreeLoopFloerModuliSpace ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁) :=
  SmoothTwoForm.compactSpace_freeLoopFloerModuliSpace h.isNondegenerate h.mextDeriv_eq
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) hG hJ
    (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
    (fun _ ↦ h.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory hZ hR hG hGlin hJ hJt hJc
      hx₀R hx₁R)
    (h.isNondegenerate.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq
      (K := {x | liouvilleRadialCoordinate Z W x ≤ R}) (hG.of_le (by simp)) hnd) hgap

end TauCeti.IsLiouvilleCompletion
