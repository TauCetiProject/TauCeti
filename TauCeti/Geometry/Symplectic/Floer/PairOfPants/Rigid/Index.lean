/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.EndStructure
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Isolation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Quadratic
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Rigid Floer pairs of pants are finite in number, by index

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a
smooth perturbation `K` which is `H_q(t) dt` far out on every end `q`, and smooth almost complex
structures `J(z, x)`, compatible with `ω`, which far out on every end depend only on `t` and `x`.
Let `B` be a compact set in which all one-periodic orbits of the end Hamiltonians are nondegenerate.
All three ends are read in positive end charts, with the end Hamiltonians
`TauCeti.Floer.positiveEndHamiltonian`: `H_q` at the two inputs, and `(t, x) ↦ -H_∞(-t, x)` at the
output.

Let `x_r` be one-periodic orbits of the end Hamiltonians with `∑ r, CZ(x_r) = dim_ℂ F`. This is the
condition that the solutions of the Floer equation `(du - X_K)^{0,1} = 0` with ends `x_r` have
index zero. Suppose that the data are regular: the linearized operators of all pairs of pants, and
of all nonstationary connecting trajectories of the end data, are surjective. This file proves that
there are only finitely many solutions in `B`, of energy at most `E`, with ends `x_r`
(`finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq` in the namespace
`TauCeti.SymplecticForm`). These are the solutions counted by the coefficients of the pair-of-pants
product.

* **Breaking.** A sequence of solutions with ends `x_r` has a subsequence that converges in `C¹`,
  locally uniformly on `S`, to a solution `v` with ends `y_r`. At every end, `y_r` and `x_r` are
  joined by a finite chain of nonstationary connecting trajectories.
* **Index.** Each member of a chain raises the Conley–Zehnder index by at least one, as its operator
  is surjective with a nonzero element `∂_s w` in the kernel. The operator `D_v` is Fredholm of
  index `∑ r, CZ(y_r) - dim_ℂ F`. It is surjective, so this is at least
  `0 = ∑ r, CZ(x_r) - dim_ℂ F`, and no chain has a member: `y = x`.
* **Isolation.** So `v` is one of the solutions with ends `x_r`, and `D_v` is surjective of index
  zero, hence bijective. Then `v` is isolated, and a sequence of distinct solutions cannot converge
  to it.

In `TauCeti/Geometry/Symplectic/Floer/PairOfPants/Rigid/Finite.lean` breaking is excluded by a gap
in the action instead of by the index, and isolation is proved under bounds on `J` and `K` and their
derivatives over all of `S × F`. Neither is assumed here.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `reflTransGen_isConnectingTrajectory_of_mem_floerPairsOfPants`: the chain of connecting
  trajectories between the end of a limit of pairs of pants and their common end.
* `isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants`: the index of
  the linearized operator of a solution.
* `finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq`: finiteness of the
  regular solutions of index zero.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants, their index and their compactness up to
  breaking at the ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the finiteness of the moduli spaces for regular data.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Chain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **Breaking at an end of a pair of pants.** Let `K` be equal to `H_r(t) dt` beyond `T₀` on the
end `r`, for a `1`-periodic Hamiltonian `H_r`, and let the perturbation and `J(z, x)` be smooth on
`S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the structures `J(z, x)` read in the
positive end chart `φ'_r` are `J_r(t, x)`, tamed by `ω` for `x` in the compact set `B`, that the
suspended Hamiltonian vector field of the end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its evolution is defined,
and that every `1`-periodic orbit in `B` of `H'_r` is nondegenerate.

Let `u_n` be Floer pairs of pants in `B`, of energy at most `E`, whose loops along the end `r`
converge uniformly to the same orbit `x` of `H'_r`. If they converge in `C¹`, locally uniformly on
`S`, to a Floer pair of pants `v` whose loops along the end `r` converge uniformly to an orbit `y`,
then `y` and `x` are joined by a finite, possibly empty, chain of connecting trajectories in `B` for
`(H'_r, J_r)`, along each of which the action increases strictly. -/
theorem reflTransGen_isConnectingTrajectory_of_mem_floerPairsOfPants {r : Puncture}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) hL 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a b : Puncture → ℝ} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x y : ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPairsOfPants K J H B E a) (hv : v ∈ ω.floerPairsOfPants K J H B E b)
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x t)) t)
    (hux : ∀ n, TendstoUniformly (fun s t ↦ (u n ∘ positiveEndChart r) (s, t)) x atTop)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t)
    (hvy : TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) y atTop) :
    Relation.ReflTransGen (fun y₀ y₁ : ℝ → V ↦
      (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y₀ t)) t) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y₁ t)) t) ∧
      ω.hamiltonianAction (positiveEndHamiltonian H r) y₀ <
        ω.hamiltonianAction (positiveEndHamiltonian H r) y₁ ∧
      ∃ w, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) Je B y₀ y₁ w) y x := by
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH hKs hKt
  have hHe := contDiff_uncurry_positiveEndHamiltonian hHs
  have hsm {c : Puncture → ℝ} {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPairsOfPants K J H B E c) :=
    contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hf
  -- Read in the end chart, a pair of pants is a Floer half-cylinder.
  have hcyl {c : Puncture → ℝ} {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPairsOfPants K J H B E c)
      {z : ℝ → V} (hfz : TendstoUniformly (fun s t ↦ (f ∘ positiveEndChart r) (s, t)) z atTop) :
      ω.IsFloerHalfCylinder (positiveEndHamiltonian H r) Je B E (max T₀ 0) z
        (f ∘ positiveEndChart r) := by
    have hHd (t : ℝ) : Differentiable ℝ (H r t) :=
      (hHs.differentiable (by simp)).comp (differentiable_const t |>.prodMk differentiable_id)
    obtain ⟨h₁, h₂, h₃, -, h₅⟩ := floer_comp_positiveEndChart_of_forall_positiveEndChart_eq hKH hH
      hHd (hsm hf) (by simp) (fun _ hz ↦ mapsTo_of_mem_floerPairsOfPants hf hz)
      (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hf) hJeq
    exact ⟨h₁, h₂, h₃, fun ζ hζ ↦
      isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_mem_floerPairsOfPants hKH hH hHd
        hJeq hf ((le_max_left _ _).trans hζ.1.le) ((le_max_right _ _).trans_lt hζ.1),
      h₅.trans (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants hf), hfz⟩
  have hJe := contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ hJeq
  have hJeper := periodic_of_forall_positiveEndChart_eq r hJeq
  have hHper := periodic_positiveEndHamiltonian (q := r) hH
  have hper {f : ℝ × ℝ → V} {z : ℝ → V}
      (h : ω.IsFloerHalfCylinder (positiveEndHamiltonian H r) Je B E (max T₀ 0) z f) :
      Periodic z 1 := fun t ↦
    tendsto_nhds_unique (h.tendstoUniformly.tendsto_at (t + 1))
      ((h.tendstoUniformly.tendsto_at t).congr' ((eventually_gt_atTop (max T₀ 0)).mono
        fun s hs ↦ (h.periodic s hs t).symm))
  have hvc := hcyl hv hvy
  have hlim {s : ℝ} (hs : max T₀ 0 < s) :=
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hHe.continuous
      isOpen_thricePuncturedSphereReal (contDiffOn_one_of_mem_floerPairsOfPants hv)
      (fun n ↦ contDiffOn_one_of_mem_floerPairsOfPants (hu n)) huv hduv
      (contDiff_positiveEndChart r 1) (fun z hz ↦ positiveEndChart_mem_thricePuncturedSphereReal
        ((le_max_right _ _).trans_lt hz.1)) hs
  exact reflTransGen_isConnectingTrajectory_of_tendsto hHe hHper hJe hJeper hB hJet hL hnd
    (fun n ↦ hcyl (hu n) (hux n)) (hper (hcyl (hu 0) (hux 0))) hx (hper hvc) hy
    (hvc.end_mem hB.isClosed) (fun s hs ↦ (hlim hs).1) (fun s hs ↦ (hlim hs).2) (hvy.tendsto_at 0)
    (hvc.tendsto_hamiltonianAction hHe hHper hJe hB hJet hJeper)

end Chain

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- If at every index `y` agrees with `x` or the weight drops by at least one from `x` to `y`, and
the total weight does not drop, then `y = x`. -/
private theorem eq_of_forall_eq_or_add_one_le_of_sum_le {ι α : Type*} [Fintype ι] {x y : ι → α}
    {f g : ι → ℝ} (hfg : ∀ r, y r = x r → f r = g r) (h : ∀ r, y r = x r ∨ f r + 1 ≤ g r)
    (hsum : ∑ r, g r ≤ ∑ r, f r) : y = x := by
  by_contra hne
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  exact hsum.not_gt (Finset.sum_lt_sum
    (fun r _ ↦ (h r).elim (fun h ↦ (hfg r h).le) (le_add_of_nonneg_right zero_le_one).trans)
    ⟨r, Finset.mem_univ r, (lt_add_one _).trans_le ((h r).resolve_left hr)⟩)

/-- **Breaking lowers the Conley–Zehnder index.** Two orbits joined by a chain of connecting
trajectories with surjective linearized operators, along each of which the action increases
strictly, are equal or have Conley–Zehnder indices that differ by at least one. -/
private theorem eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen {H : ℝ → F → ℝ}
    {J : ℝ → F → AlmostComplexStructure F} {L : ℝ≥0} (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hB : IsCompact B) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J B y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    {x y : ℝ → F} (hx : Continuous x) (hy : Continuous y)
    (h : Relation.ReflTransGen (fun y₀ y₁ : ℝ → F ↦
      (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.hamiltonianAction H y₀ < ω.hamiltonianAction H y₁ ∧
      ∃ w, ω.IsConnectingTrajectory H J B y₀ y₁ w) y x) :
    y = x ∨ ω.orbitConleyZehnderIndex (hH.of_le (by norm_num)) hy + 1 ≤
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num)) hx := by
  induction h with
  | refl => exact .inl rfl
  | @tail y₀ y₁ _ hstep ih =>
    obtain ⟨hy₀, hy₁, hA, w, hw⟩ := hstep
    have hy₀c : Continuous y₀ := continuous_iff_continuousAt.2 fun t ↦ (hy₀ t).continuousAt
    have hne : y₀ ≠ y₁ := fun h ↦ hA.ne (by rw [h])
    have hns := hw.exists_apply_ne_apply_zero hne
    have h₁ := hw.orbitConleyZehnderIndex_add_one_le hns hω hH hHper hJ hJper hB hJc hL hy₀
      (hnd _ hw.left_periodic hy₀ (hw.left_mem hB.isClosed)) hy₁
      (hnd _ hw.right_periodic hy₁ (hw.right_mem hB.isClosed)) (hreg _ _ w hw hns)
    refine .inr ?_
    rcases ih hy₀c with rfl | h₂
    · exact h₁
    · linarith

omit [FiniteDimensional ℂ F] in
/-- The end structures of a structure compatible with `ω` over `S` are compatible with `ω`. -/
private theorem compatible_of_forall_positiveEndChart_eq {r : Puncture}
    {Je : ℝ → F → AlmostComplexStructure F}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x)) (t : ℝ) (x : F) :
    ω.Compatible (Je t x) :=
  hJeq (max T₀ 1, t) (le_max_left _ _) ▸ hJc _ (positiveEndChart_mem_thricePuncturedSphereReal
    (zero_lt_one.trans_le (le_max_right _ _))) x

/-- A structure compatible with `ω` over `S` agrees over `S` with one compatible with `ω` over the
whole plane: only its values at the punctures have to be changed. -/
private theorem exists_eqOn_forall_compatible
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x)) :
    ∃ J' : ℝ × ℝ → F → AlmostComplexStructure F, EqOn J' J thricePuncturedSphereReal ∧
      ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × F ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
        (thricePuncturedSphereReal ×ˢ univ) ∧ ∀ z x, ω.Compatible (J' z x) := by
  classical
  have h₁ : positiveEndChart .inf (1, 0) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal one_pos
  refine ⟨thricePuncturedSphereReal.piecewise J fun _ ↦ J (positiveEndChart .inf (1, 0)),
    piecewise_eqOn _ _ _,
    hJ.congr fun p hp ↦ by rw [piecewise_eq_of_mem _ _ _ hp.1], fun z x ↦ ?_⟩
  by_cases hz : z ∈ thricePuncturedSphereReal
  · rw [piecewise_eq_of_mem _ _ _ hz]
    exact hJc z hz x
  · rw [piecewise_eq_of_notMem _ _ _ hz]
    exact hJc _ h₁ x

/-- The linearized operator depends on the almost complex structures only over `S`. -/
private theorem floerConformalSobolevOperator_congr_structure
    {J' : ℝ × ℝ → F → AlmostComplexStructure F} (h : EqOn J' J thricePuncturedSphereReal)
    {Ks Kt : ℝ × ℝ → F → ℝ} {v : ℝ × ℝ → F} :
    ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks Kt v =
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt v :=
  ω.floerConformalSobolevOperator_congr_of_eqOn isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ ω.floerConformalJetCoeff_congr_data _ _ (by simp only [h hz]) rfl rfl

/-- **The index of a Floer pair of pants.** Let `F` be a complex inner product space with the
symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H_q(t) dt` beyond `T₀` on each end `q`, for
`1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be smooth on `S × F`, for
`S = ℂ ∖ {0, 1}`, with `J(z, x)` compatible with `ω`. Suppose that beyond `T₀` the structures
`J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, that the suspended
Hamiltonian vector field of every end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is
globally Lipschitz, and that every `1`-periodic orbit in the compact set `B` of every `H'_r` is
nondegenerate.

Let `v` be a Floer pair of pants in `B` whose loops converge uniformly to an orbit `y_r` of `H'_r`
along every end `r`. Then its linearized operator `D_v : W^{1,2}_0(S) → L²(S)` is Fredholm, of index
`∑ r, CZ(y_r) - dim_ℂ F`. The hypothesis `hHs` follows from the smoothness of the perturbation; it
is there because the Conley–Zehnder indices in the statement refer to it. -/
theorem isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → F} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    {y : Puncture → ℝ → F}
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hvy : ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm ∧
      ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).index : ℝ) =
      ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) - Module.finrank ℂ F := by
  obtain rfl : ω = imInnerSymplecticForm F := toBilinForm_injective <| LinearMap.ext₂ fun v w ↦
    (hω v w).trans (imInnerSymplecticForm_apply v w).symm
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hnhds {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : F) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, x) :=
    (isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds ⟨hz, mem_univ x⟩
  have hJec (r : Puncture) := compatible_of_forall_positiveEndChart_eq (hJeq r) hJc
  have hJe (r : Puncture) := contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
    (hJ.of_le (hle (n := 2))) (hJeq r)
  -- The orbit at each end is the one given by the actions.
  choose y' hyper _ hyB hyv _ using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (fun t x _ ↦ (hJec r t x).tames) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).1
  obtain rfl : y' = y := funext₂ fun r t ↦
    tendsto_nhds_unique ((hyv r).tendsto_at t) ((hvy r).tendsto_at t)
  obtain ⟨κ, hκ, C, hexp⟩ :=
    exists_pos_eventually_norm_comp_positiveEndChart_sub_le_exp_of_mem_floerPairsOfPants hKH hH hB
      (fun r t x _ ↦ (hJec r t x).tames) hJeq hL hnd hKs hKt hJ hv hvy
  have hyc (r : Puncture) : ContDiff ℝ 2 (y' r) :=
    contDiff_succ_of_hasDerivAt (n := 1)
      (X := fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H r t))
      ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry
        (contDiff_uncurry_positiveEndHamiltonian (hHs r))) (hy r)
  -- The values of `J` at the punctures do not matter.
  obtain ⟨J', hJJ', hJ', hJ'c⟩ := exists_eqOn_forall_compatible (hJ.of_le (hle (n := 1))) hJc
  rw [← floerConformalSobolevOperator_congr_structure hJJ']
  exact isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp_of_endStructure hH
    (fun r ↦ contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r)
      (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))) hL hy hyper
    (fun r ↦ hnd r _ (hyper r) (hy r) (hyB r)) (R := max T₀ 2)
    (fun z hz x ↦ hJ'.contDiffAt (hnhds hz x)) (fun z x ↦ (hJ'c z x).tames)
    (fun r ↦ (hJe r).of_le one_le_two) hJec
    (fun r ↦ (hJe r).comp (contDiff_id.prodMk (hyc r)))
    (fun r ζ hζ ↦ (hJJ' (positiveEndChart_mem_thricePuncturedSphereReal
      (two_pos.trans_le ((le_max_right _ _).trans hζ)))).trans
        (hJeq r ζ ((le_max_left _ _).trans hζ))) (fun z _ ↦ hJ'c z _)
    (contDiffOn_one_of_mem_floerPairsOfPants hv)
    (fun z hz x ↦ (hKs.of_le (hle (n := 2))).contDiffAt (hnhds hz x))
    (fun z hz x ↦ (hKt.of_le (hle (n := 2))).contDiffAt (hnhds hz x))
    (fun r z _ hz ↦ by
      rw [perturbation_eq_pairOfPantsPerturbation (hKH r) hz]
      exact ⟨rfl, rfl⟩)
    (fun _ z hz _ ↦ (hJJ' hz).symm ▸ isComplexLinearMap_of_mem_floerPairsOfPants hv hz)
    (C := fun _ ↦ C)
    (κ := fun _ ↦ κ) (fun _ ↦ hκ)
    (fun r ↦ hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs r t))
    (fun r ↦ hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs r t))

/-- **Rigid Floer pairs of pants are finite in number.** Let `F` be a complex inner product space
with the symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H_q(t) dt` beyond `T₀` on each end
`q`, for `1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be smooth on
`S × F`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` compatible with `ω`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, that the
suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, and that every `1`-periodic orbit in
the compact set `B` of every `H'_r` is nondegenerate.

Suppose that the data are regular: the linearized operator on `W^{1,2}` of every Floer pair of pants
in `B` of energy at most `E` is surjective (`hreg`), and so is that of every nonstationary
connecting trajectory in `B` for `(H'_r, J_r)`, for every end `r` (`hregEnd`).

Let `x_r` be orbits of the `H'_r` with `∑ r, CZ(x_r) = dim_ℂ F`. Then there are only finitely many
Floer pairs of pants in `B`, of energy at most `E`, whose loops along every end `r` converge
uniformly to `x_r`. They are counted as maps on `S`, since their values at the two punctures are
arbitrary. The hypothesis `hHs` follows from the smoothness of the perturbation; it is there because
the Conley–Zehnder indices in the statement refer to it. -/
theorem finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x)) {E : ℝ} (hE₀ : 0 ≤ E)
    (hreg : ∀ b, ∀ u ∈ ω.floerPairsOfPants K J H B E b, Surjective
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) v))
    {x : Puncture → ℝ → F}
    (hx : ∀ r t, HasDerivAt (x r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F) :
    (thricePuncturedSphereReal.domRestrict ''
      {u ∈ ω.floerPairsOfPants K J H B E
          fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r) |
        ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (x r) atTop}).Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJec (r : Puncture) := compatible_of_forall_positiveEndChart_eq (hJeq r) hJc
  have hJet (r : Puncture) (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je r t x) := (hJec r t x).tames
  by_contra hinf
  -- Infinitely many of them would contain a convergent sequence of distinct ones.
  set g := Set.Infinite.natEmbedding _ hinf
  choose w hw hwg using fun n ↦ (g n).property
  obtain ⟨φ, b, hφ, -, v, hv, -, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants hKH hH hB hJeq hL hnd
      hKs hKt hJ (fun z hz x _ ↦ (hJc z hz x).tames) hE₀ fun n ↦ (hw n).1
  choose y _ hy _ hvy hA using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).1
  have hcont {r : Puncture} {z : ℝ → F}
      (hz : ∀ t, HasDerivAt z (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (z t)) t) :
      Continuous z := continuous_iff_continuousAt.2 fun t ↦ (hz t).continuousAt
  -- At every end, the limit has the prescribed orbit or an orbit of smaller index.
  have hbreak (r : Puncture) := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω
    ((contDiff_uncurry_positiveEndHamiltonian (contDiff_uncurry_of_forall_eq_smul_endAngularForm
      (hKH r) (hH r) hKs hKt)).of_le (hle (n := 3))) (periodic_positiveEndHamiltonian (hH r))
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ.of_le (hle (n := 2)))
      (hJeq r)) (periodic_of_forall_positiveEndChart_eq r (hJeq r)) hB (hJec r) (hL r) (hnd r)
    (hregEnd r) (hcont (hx r)) (hcont (hy r))
    (reflTransGen_isConnectingTrajectory_of_mem_floerPairsOfPants (hKH r) (hH r) hB (hJet r)
      (hJeq r) (hL r) (hnd r) hKs hKt hJ (fun n ↦ (hw (φ n)).1) hv hconv hdconv (hx r)
      (fun n ↦ (hw (φ n)).2 r) (hy r) (hvy r))
  obtain ⟨hfred, hind⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω hKH hH hHs
      hB hJeq hL hnd hKs hKt hJ hJc hv hy hvy
  -- The limit is regular, so its index is nonnegative, and no end can have broken.
  have hsurj := hreg b v hv
  obtain rfl : y = x := by
    refine eq_of_forall_eq_or_add_one_le_of_sum_le (fun r h ↦ by simp only [h]) hbreak ?_
    rw [ContinuousLinearMap.index_of_surjective _ hsurj, Int.cast_natCast] at hind
    rw [hindex, ← sub_nonneg, ← hind]
    exact Nat.cast_nonneg _
  obtain rfl : b = fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) :=
    funext fun r ↦ (hA r).symm
  -- So the limit is a rigid solution of the same kind, and it is isolated.
  rw [hindex, sub_self, Int.cast_eq_zero] at hind
  have hbij := ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
    hsurj hind
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_eqOn_of_mem_floerPairsOfPants_of_injective_floerConformalSobolevOperator hKH hH hB
      hJet hJeq hL hnd hKs hKt hJ hv hbij.injective (by rw [hsurj.range_eq]; exact isClosed_univ)
      (fun n ↦ (hw (φ n)).1) hconv hdconv)
  have h : g (φ N) = g (φ (N + 1)) := Subtype.ext <| by
    rw [← hwg, ← hwg]
    exact domRestrict_eq_domRestrict_iff.2 ((hN N le_rfl).trans (hN (N + 1) N.le_succ).symm)
  exact N.succ_ne_self (hφ.injective (g.injective h)).symm

end Index

end TauCeti.SymplecticForm
