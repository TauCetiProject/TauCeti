/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
public import TauCeti.Geometry.Symplectic.Liouville.Floer.NoEscape
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.Breaking
import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Exact

/-!
# Breaking of Floer cylinders on Liouville completions

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, with
radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W` on its cylindrical end, and let
`R ≥ 1`. The Floer complex of a Hamiltonian linear at infinity, `G_t = a r + b(t)` on `{r > R}`,
from which symplectic homology is built as the slope `a` grows, counts Floer cylinders between
one-periodic orbits for almost complex structures of contact type on `{r > R}`. This file proves the
compactness theorem behind it: if the one-periodic orbits in `{r ≤ R}` are nondegenerate, a sequence
of such cylinders between two orbits `x₀ ≠ x₁` in `{r ≤ R}` has a subsequence converging to a broken
trajectory from `x₀` to `x₁`
(`TauCeti.IsLiouvilleCompletion.exists_subseq_forall_tendstoLocallyUniformly_comp_add`).

By the maximum principle the cylinders lie in `{r ≤ R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory`, for
Floer trajectories between two loops in `{r ≤ R}`, and
`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_forall_mem_periodicSolutions`, for
all Floer trajectories if the one-periodic orbits lie in `{r ≤ R}`), which is compact
(`TauCeti.IsLiouvilleCompletion.isCompact_setOf_liouvilleRadialCoordinate_le`). By compactness,
there are finitely many one-periodic orbits in `{r ≤ R}` if these are nondegenerate
(`TauCeti.IsLiouvilleCompletion.finite_setOf_mem_periodicSolutions_liouvilleRadialCoordinate_le`),
and finitely many in all if moreover they all lie there
(`TauCeti.IsLiouvilleCompletion.finite_periodicSolutions_hamiltonianVectorField`). So the breaking
theorem for Floer cylinders in a compact subset of an exact manifold
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.Breaking`) applies. No sequence
escapes to infinity in `M`, no holomorphic sphere or plane bubbles off, and no energy is lost along
the ends or the necks: the energies of the levels are the drops of the action
`A_G(x) = -∫_x α - ∫₀¹ G(t, x(t)) dt` (`TauCeti.exactLoopAction`) between consecutive orbits.

No transversality is assumed, and nothing is said about gluing.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer cylinders of Hamiltonians linear at infinity).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3 (compactness up to breaking).
-/

public section

open Filter Function MeasureTheory Set
open scoped Manifold Topology

namespace TauCeti.IsLiouvilleCompletion

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [UniformSpace F]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {R : ℝ} {G : ℝ → M → ℝ} {J : ℝ → SmoothAlmostComplexStructure I M} {a : ℝ} {b : ℝ → ℝ} {e : M → F}

/-- **Floer trajectories do not escape to infinity.** Let `r` be the radial coordinate of a
completion of the Liouville domain `W`, let `R ≥ 1`, let `G` be a smooth Hamiltonian with
`G_t = a r + b(t)` on `{r > R}` and let `J_t` be almost complex structures tamed by `ω` and of
contact type on `{r > R}`. Then every Floer trajectory between two loops in `{r ≤ R}` has values in
`{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (hGlin : ∀ t x, R < liouvilleRadialCoordinate Z W x →
      G t x = a * liouvilleRadialCoordinate Z W x + b t)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I β fun t ↦ (J t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t, ω.Tames (J t))
    (hJc : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J t x v) = -α.val x ![v])
    {x₀ x₁ : ℝ → M}
    (hx₀R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₀ t) ≤ R)
    (hx₁R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₁ t) ≤ R) {u : ℝ × ℝ → M}
    (hu : SmoothTwoForm.IsFreeLoopFloerTrajectory ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁
      u)
    (z : ℝ × ℝ) : liouvilleRadialCoordinate Z W (u z) ≤ R :=
  h.liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv hZ hR
    (K := fun z ↦ G z.2) (J := fun z ↦ J z.2) (a := fun _ ↦ a) (b := fun z ↦ b z.2)
    (fun z ↦ hGlin z.2) (differentiable_const a) (fun _ ↦ monotone_const) (fun z ↦ hJc z.2)
    (fun z x _ ↦ (hJt z.2).eval₂_nonneg x)
    ((hu.contMDiff h.isNondegenerate hG hJ).of_le (by simp)) hu.apply_add_one
    hu.isComplexLinearMap hx₀R hx₁R
    (fun t _ ↦ (hu.tendsto_atBot t).mono_left (prod_mono_right _ nhdsWithin_le_nhds))
    (fun t _ ↦ (hu.tendsto_atTop t).mono_left (prod_mono_right _ nhdsWithin_le_nhds)) z

/-- **All Floer trajectories on a Liouville completion lie in `{r ≤ R}`**, if the one-periodic
orbits do: the ends of a trajectory are one-periodic orbits, and the maximum principle
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory`)
applies. -/
theorem liouvilleRadialCoordinate_le_of_forall_mem_periodicSolutions
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (hGR : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
      ∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R)
    (hR : 1 ≤ R)
    (hGlin : ∀ t x, R < liouvilleRadialCoordinate Z W x →
      G t x = a * liouvilleRadialCoordinate Z W x + b t)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I β fun t ↦ (J t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t, ω.Tames (J t))
    (hJc : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J t x v) = -α.val x ![v])
    (x₀ x₁ : ℝ → M) (u : ℝ × ℝ → M)
    (hu : SmoothTwoForm.IsFreeLoopFloerTrajectory ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁
      u)
    (z : ℝ × ℝ) : liouvilleRadialCoordinate Z W (u z) ≤ R :=
  have hJt' (t : ℝ) := h.isNondegenerate.tames_iff.1 (hJt t)
  h.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory hZ hR hG hGlin hJ hJt hJc
    (fun t _ ↦ hGR _ (hu.left_mem_periodicSolutions h.isNondegenerate h.mextDeriv_eq hG hJ hJt') t)
    (fun t _ ↦ hGR _ (hu.right_mem_periodicSolutions h.isNondegenerate h.mextDeriv_eq hG hJ hJt') t)
    hu z

/-- **A Hamiltonian on a Liouville completion has finitely many one-periodic orbits in `{r ≤ R}`**,
contractible or not, if these are nondegenerate. Nothing is assumed about the other orbits. -/
theorem finite_setOf_mem_periodicSolutions_liouvilleRadialCoordinate_le
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry G))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 1) (x 0)) :
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1 |
      ∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R}.Finite :=
  finite_setOf_mem_periodicSolutions_of_isCompact
    (h.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      (hG.of_le (by norm_num)))
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) 0
    (h.isNondegenerate.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq hG hnd)

/-- **A Hamiltonian on a Liouville completion has finitely many one-periodic orbits**, contractible
or not, if they are nondegenerate and lie in `{r ≤ R}`. For a Hamiltonian that is linear on
`{r > R}` they lie there when the slope is not a period
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_periodic`). -/
theorem finite_periodicSolutions_hamiltonianVectorField (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (hGR : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
      ∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 1) (x 0)) :
    (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1).Finite :=
  (h.finite_setOf_mem_periodicSolutions_liouvilleRadialCoordinate_le hZ (hG.of_le (by simp))
    fun x hx _ ↦ hnd x hx).subset fun x hx ↦ ⟨hx, hGR x hx⟩

/-- **Floer cylinders on a Liouville completion converge to broken trajectories.** Let `r` be the
radial coordinate of a completion of the Liouville domain `W`, and let `R ≥ 1`. Let `G` be a smooth
time-dependent Hamiltonian with `G_t = a r + b(t)` on `{r > R}`, whose one-periodic orbits in
`{r ≤ R}` are nondegenerate. Let `J_t` be a smooth family of almost complex structures tamed by `ω`
and of contact type on `{r > R}`, `dr ∘ J_t = -α`. Let `e : M → F` be a continuous map into a
uniform space.

Let `u_k : ℝ × ℝ → M` be `C¹` solutions of the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{G_t}(u)) = 0`, of period one in `t`, whose loops converge to `x₀` as
`s → -∞` and to `x₁ ≠ x₀` as `s → ∞`, for two fixed loops in `{r ≤ R}`. Then there are a
subsequence `φ`, a number `ℓ`, shifts `τ 0, …, τ ℓ`, maps `g 0, …, g ℓ` and one-periodic orbits
`x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` of `G` in `{r ≤ R}`, such that:

* the translates `(s, t) ↦ u_{φ n} (s + τ j n, t)` converge to `g j`, locally uniformly after `e`,
  pointwise in `M` and in `C¹` in the charts at points of `{r ≤ R}`, and `τ (j + 1) n - τ j n → ∞`;
* each `g j` is a smooth Floer cylinder of period one in `t` with values in `{r ≤ R}`, whose loops
  converge to `y j` as `s → -∞` and to `y (j + 1)` as `s → ∞`;
* the action `A_G(x) = -∫_x α - ∫₀¹ G(t, x(t)) dt` (`TauCeti.exactLoopAction`) satisfies
  `A_G(y (j + 1)) < A_G(y j)`, and the energy of `g j` is `A_G(y j) - A_G(y (j + 1))`.

The energies of the `u_k` need not be bounded in advance, since they equal `A_G(x₀) - A_G(x₁)`. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (hGlin : ∀ t x, R < liouvilleRadialCoordinate Z W x →
      G t x = a * liouvilleRadialCoordinate Z W x + b t)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 1) (x 0))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I β fun t ↦ (J t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t, ω.Tames (J t))
    (hJc : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J t x v) = -α.val x ![v])
    (he : Continuous e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J z.2).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G w.2) (u k) z).toLinearMap)
    {x₀ x₁ : ℝ → M} (hne : x₀ ≠ x₁)
    (hx₀R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₀ t) ≤ R)
    (hx₁R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₁ t) ≤ R)
    (hx₀ : ∀ k t, Tendsto (u k) (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (u k) (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1 ∧
        ∀ t, liouvilleRadialCoordinate Z W (y i t) ≤ R) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ x, liouvilleRadialCoordinate Z W x ≤ R → TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I x ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I x ∘ g j)) atTop (g j ⁻¹' (extChartAt I x).source)) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        (∀ z, liouvilleRadialCoordinate Z W (g j z) ≤ R) ∧
        ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((J z.2).almostComplexStructureAt (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G w.2) (g j) z).toLinearMap) ∧
      (∀ j t, Tendsto (g j) (atBot ×ˢ 𝓝 t) (𝓝 (y j.castSucc t)) ∧
        Tendsto (g j) (atTop ×ˢ 𝓝 t) (𝓝 (y j.succ t))) ∧
      ∀ j, exactLoopAction α.val G (y j.succ) < exactLoopAction α.val G (y j.castSucc) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ G w.2) (g j) z) =
          ENNReal.ofReal
            (exactLoopAction α.val G (y j.castSucc) - exactLoopAction α.val G (y j.succ)) := by
  have hω := h.isNondegenerate
  -- By the maximum principle the cylinders lie in the compact set `{r ≤ R}`.
  have huR (k : ℕ) : ∀ z, liouvilleRadialCoordinate Z W (u k z) ≤ R :=
    h.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory hZ hR hG hGlin hJ hJt hJc hx₀R hx₁R
      ⟨⟨hu k, hper k, hfl k⟩, hx₀ k, hx₁ k⟩
  simpa only [mem_ofPred_eq] using
    hω.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_mextDeriv_eq h.mextDeriv_eq
      (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) hG
      (hω.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq
        (K := {x | liouvilleRadialCoordinate Z W x ≤ R}) (hG.of_le (by simp)) hnd)
      hJ (fun t ↦ hω.tames_iff.1 (hJt t)) he hu hper huR hfl hne
      (fun k t ↦ (hx₀ k t).comp (tendsto_id.prodMk tendsto_const_nhds))
      fun k t ↦ (hx₁ k t).comp (tendsto_id.prodMk tendsto_const_nhds)

end TauCeti.IsLiouvilleCompletion
