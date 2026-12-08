/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ContinuousPath
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ModelData
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# The index of the linearized Floer operator as the index of a trajectory operator

Let `F` be a finite-dimensional complex inner product space with symplectic form
`ω = Im ⟪·, ·⟫`, and let `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` be the Sobolev realization
(`TauCeti.SymplecticForm.floerSobolevOperator`) of the linearized Floer operator along a map `u` of
the cylinder, for Floer data `(J, K_s, K_t)` with compatible almost complex structures, cylindrical
near the ends with end Hamiltonians `H₋` and `H₊`, along which `u` is asymptotic to nondegenerate
one-periodic orbits `x₋` and `x₊`. Write `S±_t = dX_{H±_t}(x±(t))` for the linearized Hamiltonian
vector fields along the orbits, which are loops of infinitesimally symplectic maps.

This file shows that the index of `D_u` is the index of the trajectory operator

`v ↦ (ι ∘ v)' + A(s) v`,  `A(s) = i (d/dt - S(s))`,

from `L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` to `L²(ℝ, H⁰(S¹, F))`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, with `ι` the inclusion of `H¹(S¹, F)` in
`H⁰(S¹, F)` and `A(s)` the operators `i • TauCeti.CircleSobolev.loopOperator 1 (S s)`), for
**every** continuous path `S` of loops from `S₋` at `-∞` to `S₊` at `∞`
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_familyDomainTrajectoryOperator`). The
path need not come from any map or Floer datum, nor consist of infinitesimally symplectic loops.
So the index of the linearized Floer operator along any cylinder between `x₋` and `x₊` is
reduced to the index of `d/ds + A(s)` along a path of asymptotic operators of one's choosing, such
as the segment from `S₋` to `S₊`, which is the form in which the index is a spectral flow.

The proof passes through three operators with the same index.

* **Model data.** The index of `D_u` depends on the data only through the end Hamiltonians
  (`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`), and on the map only
  through its asymptotic orbits
  (`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical`).
  So `D_u` has the index of the operator `D₀` of the model data `(i, 0, H_{(s, t)})`, with the
  complex structure `i` and the continuation homotopy `H` from `H₋` to `H₊`
  (`TauCeti.Floer.continuationHomotopy`), along the model map
  `u₀(s, t) = x₋(t) + β(s) (x₊(t) - x₋(t))` (`TauCeti.loopInterpolation`), where `β` is
  `Real.smoothTransition`
  (`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_loopInterpolation`).
* **Paths of loops.** Since `u₀` and `H` have period one in `t`, the linearized vector fields
  `S₀(s, t) = dX_{H_{(s, t)}}(u₀(s, t))` form a continuous path of loops, equal to `S₋` for `s ≤ 0`
  and to `S₊` for `s ≥ 1`, and `D₀` is the realization of `∂s + i (∂t - S₀(s, t))`
  (`TauCeti.SymplecticForm.floerJetCoeff_const_eq`). Slicing identifies its index with that of the
  trajectory operator of the path `S₀`
  (`TauCeti.CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`).
* **Changing the path.** The asymptotic operators `i (d/dt - S±)` are symmetric through `ι`
  (`TauCeti.SymplecticForm.real_inner_I_smul_loopOperator_comm`) and invertible, because the orbits
  are nondegenerate (`TauCeti.SymplecticForm.isInvertible_loopOperator_iff_isNondegenerateFixedPt`).
  The difference `A(s) - i (d/dt - S₊) = -i (S(s) - S₊)` is a multiplication, bounded through `ι`.
  So the index of the trajectory operator depends only on the limits `S±`
  (`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq`), and `S₀` may be replaced by
  any path `S` with the same limits.

**The Conley–Zehnder difference.** The index of the trajectory operator of a path from `S₋` to
`S₊` is `CZ(Ψ₊) - CZ(Ψ₋)`, where `Ψ±` are the propagators on `[0, 1]` of the linearized flows
`ζ' = S±_t ζ` (`TauCeti.Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub`).
So the index of `D_u` is `CZ(Ψ₊) - CZ(Ψ₋)`
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_conleyZehnderIndex_sub`): this is the index
formula for the linearized Floer operator along a cylinder, with the Conley–Zehnder indices read
in the trivialization of the target `F`.

**The orbit Conley–Zehnder difference.** The propagators `Ψ±` are the linearized Hamiltonian flows
along the orbits `x±`, whose Conley–Zehnder indices are by definition the Conley–Zehnder indices
of the orbits (`TauCeti.SymplecticForm.orbitConleyZehnderIndex`). So the index of `D_u` is
`CZ(H₊, x₊) - CZ(H₋, x₋)`
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`), with no loops
of asymptotic operators or propagators among the hypotheses: the index of the linearized Floer
operator along a cylinder depends only on the Conley–Zehnder indices of its asymptotic orbits.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the
  operator `d/ds + A(s)` on paths of loops, and on the dependence of its index on the asymptotic
  operators only.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped NNReal ENNReal Manifold InnerProductSpace

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- The inclusion `H¹(S¹, F) → H⁰(S¹, F)` as a real-linear map. -/
local notation "ι" =>
  ContinuousLinearMap.restrictScalars ℝ (CircleSobolev.inclusion (E := F) zero_le_one)

/-! ### The model data -/

/-- **The linearized vector fields along the model data.** Let `u₀` be a continuous map of period
one in `t` which agrees with `(s, t) ↦ x₋(t)` near every point with `s < 0` and with
`(s, t) ↦ x₊(t)` near every point with `s > 1`, and let `H` be the continuation homotopy from `H₋`
to `H₊`. The linearized vector fields `dX_{H_{(s, t)}}(u₀(s, t))` form a continuous path of loops
from `S₋ = dX_{H₋}(x₋)` at `-∞` to `S₊ = dX_{H₊}(x₊)` at `∞`. -/
private theorem exists_continuous_eq_fderiv_continuationHomotopy (ω : SymplecticForm F)
    {Hm Hp : ℝ → F → ℝ} (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHmper : Periodic Hm 1)
    (hHp : ContDiff ℝ 2 (uncurry Hp)) (hHpper : Periodic Hp 1) {u₀ : ℝ × ℝ → F}
    (hu₀ : Continuous u₀) (hu₀per : ∀ s t, u₀ (s, t + 1) = u₀ (s, t)) {xm xp : ℝ → F}
    (hu₀m : ∀ z : ℝ × ℝ, z.1 < 0 → u₀ =ᶠ[𝓝 z] fun w ↦ xm w.2)
    (hu₀p : ∀ z : ℝ × ℝ, 1 < z.1 → u₀ =ᶠ[𝓝 z] fun w ↦ xp w.2)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t)) :
    ∃ S₀ : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F), Continuous S₀ ∧ Tendsto S₀ atBot (𝓝 Sm) ∧
      Tendsto S₀ atTop (𝓝 Sp) ∧ ∀ z : ℝ × ℝ,
        S₀ z.1 z.2 = fderiv ℝ (ω.hamiltonianVectorField (Floer.continuationHomotopy Hm Hp z))
          (u₀ z) := by
  obtain ⟨S₀, hS₀c, hS₀⟩ := ω.exists_continuous_eq_fderiv_hamiltonianVectorField
    (Floer.contDiff_uncurry_continuationHomotopy hHm hHp)
    (fun s t ↦ funext fun y ↦ by simp only [Floer.continuationHomotopy_def, hHmper t, hHpper t])
    hu₀ hu₀per
  have hS₀m (s : ℝ) (hs : s < 0) : S₀ s = Sm := AddCircle.continuousMap_ext_coe fun t ↦ by
    have h := hS₀ (s, t)
    rwa [(hu₀m (s, t) hs).eq_of_nhds, show Floer.continuationHomotopy Hm Hp (s, t) = Hm t from
      funext fun y ↦ Floer.continuationHomotopy_of_nonpos (le_of_lt hs) y, ← hSm t] at h
  have hS₀p (s : ℝ) (hs : 1 < s) : S₀ s = Sp := AddCircle.continuousMap_ext_coe fun t ↦ by
    have h := hS₀ (s, t)
    rwa [(hu₀p (s, t) hs).eq_of_nhds, show Floer.continuationHomotopy Hm Hp (s, t) = Hp t from
      funext fun y ↦ Floer.continuationHomotopy_of_one_le (le_of_lt hs) y, ← hSp t] at h
  exact ⟨S₀, hS₀c,
    tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun s hs ↦ (hS₀m s hs).symm),
    tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun s hs ↦ (hS₀p s hs).symm), hS₀⟩

/-- **The model operator is a trajectory operator.** Let `u₀` be a `C¹` map of period one in `t`
which agrees with `(s, t) ↦ x₋(t)` near every point with `s < 0` and with `(s, t) ↦ x₊(t)` near
every point with `s > 1`. The operator of the model data `(i, 0, H_{(s, t)})` along `u₀` has the
index of the trajectory operator `v ↦ (ι ∘ v)' + i (d/dt - S(s)) v` of every continuous path of
loops `S` from `S₋` to `S₊`. -/
private theorem index_continuationHomotopy_eq_familyDomainTrajectoryOperator
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Hm Hp : ℝ → F → ℝ}
    {u₀ : ℝ × ℝ → F} (hu₀ : ContDiff ℝ 1 u₀) (hu₀per : ∀ s t, u₀ (s, t + 1) = u₀ (s, t))
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hu₀m : ∀ z : ℝ × ℝ, z.1 < 0 → u₀ =ᶠ[𝓝 z] fun w ↦ xm w.2)
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hu₀p : ∀ z : ℝ × ℝ, 1 < z.1 → u₀ =ᶠ[𝓝 z] fun w ↦ xp w.2)
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) :
    (ω.floerSobolevOperator 2
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (Floer.continuationHomotopy Hm Hp) u₀).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  -- The linearized vector fields `S₀(s, t) = dX_{H_{(s, t)}}(u₀(s, t))` along the model map form a
  -- path of loops from `S₋` to `S₊`.
  obtain ⟨S₀, hS₀c, hbot₀, htop₀, hS₀⟩ := exists_continuous_eq_fderiv_continuationHomotopy ω
    (hHm.of_le (by norm_num)) hHmper (hHp.of_le (by norm_num)) hHpper hu₀.continuous hu₀per hu₀m
    hu₀p hSm hSp
  -- The model operator is the realization of `∂s + i (∂t - S₀(s, t))`, whose index is that of the
  -- trajectory operator of `S₀`.
  obtain ⟨B, hB⟩ :=
    exists_forall_norm_le_of_tendsto (F := C(AddCircle (1 : ℝ), F →L[ℝ] F)) hS₀c hbot₀ htop₀
  have hM : ∀ᵐ z ∂stripMeasure, ∀ v, ω.floerJetCoeff
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (Floer.continuationHomotopy Hm Hp) u₀ z v =
        v.2.1 + I • (v.2.2 - S₀ z.1 z.2 v.1) := ae_of_all _ fun z v ↦ by
    rw [floerJetCoeff_const_eq, firstOrderJetCoeff_apply, hS₀ z]
    simp [AlmostComplexStructure.ofComplexModule_apply, sub_eq_add_neg, add_assoc]
  have hMb := memLp_of_ae_apply_eq hS₀c ⟨B, fun s t ↦ ((S₀ s).norm_coe_le_norm t).trans (hB s)⟩ hM
  have hm₀ := (CircleSobolev.continuous_I_smul_loopOperator 1 hS₀c).memLp_top_of_tendsto
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot₀)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop₀) μ₀
  rw [floerSobolevOperator_def,
    index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator hMb hM hm₀.coeFn_toLp]
  -- The index of the trajectory operator depends only on the limits `i (d/dt - S±)`.
  have hsymm : ∀ a b, ⟪(I • CircleSobolev.loopOperator 1 Sm) a, ι b⟫_ℝ =
      ⟪ι a, (I • CircleSobolev.loopOperator 1 Sm) b⟫_ℝ := fun a b ↦ by
    simpa only [smul_apply, ContinuousLinearMap.coe_restrictScalars'] using
      ω.real_inner_I_smul_loopOperator_comm hω
        (fun t ↦ ((hHm.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSm a b
  have hsymp : ∀ a b, ⟪(I • CircleSobolev.loopOperator 1 Sp) a, ι b⟫_ℝ =
      ⟪ι a, (I • CircleSobolev.loopOperator 1 Sp) b⟫_ℝ := fun a b ↦ by
    simpa only [smul_apply, ContinuousLinearMap.coe_restrictScalars'] using
      ω.real_inner_I_smul_loopOperator_comm hω
        (fun t ↦ ((hHp.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSp a b
  have hinvm := (ContinuousLinearMap.isInvertible_I_smul_iff _).2
    ((ω.isInvertible_loopOperator_iff_isNondegenerateFixedPt hXm (hHm.of_le (by norm_num)) hHmper
      hxm hxmper hSm).2 hndm)
  have hinvp := (ContinuousLinearMap.isInvertible_I_smul_iff _).2
    ((ω.isInvertible_loopOperator_iff_isNondegenerateFixedPt hXp (hHp.of_le (by norm_num)) hHpper
      hxp hxpper hSp).2 hndp)
  obtain ⟨c, hc⟩ :=
    CircleSobolev.exists_forall_norm_I_smul_loopOperator_sub_apply_le 1 hS hbot htop Sp
  obtain ⟨c₀, hc₀⟩ :=
    CircleSobolev.exists_forall_norm_I_smul_loopOperator_sub_apply_le 1 hS₀c hbot₀ htop₀ Sp
  exact (WeakDerivStep.index_familyDomainTrajectoryOperator_eq
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one) hsymm hinvm hsymp hinvp hAL
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
    (fun _ ↦ ⟨c, ae_of_all _ fun s _ x ↦ by
      rw [ContinuousLinearMap.coe_restrictScalars']; exact hc s x⟩) hm₀.coeFn_toLp
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot₀)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop₀)
    (fun _ ↦ ⟨c₀, ae_of_all _ fun s _ x ↦ by
      rw [ContinuousLinearMap.coe_restrictScalars']; exact hc₀ s x⟩)).symm

/-! ### The index of the linearized Floer operator -/

/-- **The index of the linearized Floer operator is the index of a trajectory operator.** Let `F`
be a finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`. Let
the Floer data `(J, K_s, K_t)` be `C¹` (with `C²` Hamiltonians) on the whole cylinder, compatible
with `ω`, and cylindrical near the ends with end Hamiltonians `H₋` and `H₊`: one-periodic, jointly
`C³` time-dependent Hamiltonians whose suspended vector fields are globally Lipschitz. Let `x±` be
one-periodic orbits of `H±` with `x±(0)` a nondegenerate fixed point of the time-one map, and let
`u` be a `C¹` map whose loops converge uniformly to `x₋` at `-∞` and to `x₊` at `+∞`, with slice
defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the corresponding end. Let `S` be any
continuous path of loops converging to `S₋` at `-∞` and to `S₊` at `∞`, where
`S±_t = dX_{H±_t}(x±(t))` are the linearized Hamiltonian vector fields along the orbits. Then the
realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer operator has the
index of the trajectory operator `v ↦ (ι ∘ v)' + i (d/dt - S(s)) v` from
`L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` to `L²(ℝ, H⁰(S¹, F))`. -/
theorem index_floerSobolevOperator_eq_familyDomainTrajectoryOperator (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  -- Pass to the model data `(i, 0, H_{(s, t)})` along the model map
  -- `u₀ = x₋ + β(s) (x₊ - x₋)`, whose index is that of the trajectory operator.
  rw [index_floerSobolevOperator_eq_loopInterpolation ω hω hXm hHm hHmper hXp hHp hHpper hxm
    hxmper hndm hxp hxpper hndp hcyl hJ hKs hKt hJc hu huxm hδm huxp hδp]
  exact index_continuationHomotopy_eq_familyDomainTrajectoryOperator ω hω
    (contDiff_loopInterpolation
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHm.of_le (by norm_num)) hxm)
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHp.of_le (by norm_num)) hxp))
    (periodic_loopInterpolation hxmper hxpper) hXm hHm hHmper hxm
    hxmper hndm (fun _ ↦ eventuallyEq_loopInterpolation_of_fst_neg xm xp) hXp hHp hHpper hxp
    hxpper hndp (fun _ ↦ eventuallyEq_loopInterpolation_of_one_lt_fst xm xp) hS hSm hSp hbot htop
    hAL

/-! ### The index as a Conley–Zehnder difference -/

/-- **The index of the linearized Floer operator is a Conley–Zehnder difference.** Let `F` be a
finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`. Let the
Floer data `(J, K_s, K_t)` be `C¹` (with `C²` Hamiltonians) on the whole cylinder, compatible with
`ω`, and cylindrical near the ends with end Hamiltonians `H₋` and `H₊`: one-periodic, jointly `C³`
time-dependent Hamiltonians whose suspended vector fields are globally Lipschitz. Let `x±` be
one-periodic orbits of `H±` with `x±(0)` a nondegenerate fixed point of the time-one map, and let
`u` be a `C¹` map whose loops converge uniformly to `x₋` at `-∞` and to `x₊` at `+∞`, with slice
defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the corresponding end. Let `Ψ±` be the
propagators on `[0, 1]` of the linearized flows `ζ' = S±_t ζ`, where
`S±_t = dX_{H±_t}(x±(t))`. Then the realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the
linearized Floer operator has index `CZ(Ψ₊) - CZ(Ψ₋)`. -/
theorem index_floerSobolevOperator_eq_conleyZehnderIndex_sub (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    {Bm Bp : F →L[ℝ] F} (Ψm : Path 1 Bm) (Ψp : Path 1 Bp)
    (hΨm : ∀ t v w, imInnerSymplecticForm F (Ψm t v) (Ψm t w) = imInnerSymplecticForm F v w)
    (hΨp : ∀ t v w, imInnerSymplecticForm F (Ψp t v) (Ψp t w) = imInnerSymplecticForm F v w)
    (hΨmf : ∀ t : unitInterval, Ψm t = dysonSeriesLeft (fun r : ℝ ↦ Sm r) t)
    (hΨpf : ∀ t : unitInterval, Ψp t = dysonSeriesLeft (fun r : ℝ ↦ Sp r) t) :
    ((ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψp hΨp -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψm hΨm := by
  -- Read the index along the path of loops `S(s) = S₋ + ψ(s) (S₊ - S₋)`, with `ψ` the smooth
  -- transition, which runs from `S₋` to `S₊`.
  set S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F) := smoothSegmentPath Sm Sp
  have hSc : Continuous S := continuous_smoothSegmentPath Sm Sp
  have hbot : Tendsto S atBot (𝓝 Sm) := tendsto_smoothSegmentPath_atBot Sm Sp
  have htop : Tendsto S atTop (𝓝 Sp) := tendsto_smoothSegmentPath_atTop Sm Sp
  have hm := (CircleSobolev.continuous_I_smul_loopOperator 1 hSc).memLp_top_of_tendsto
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop) μ₀
  rw [index_floerSobolevOperator_eq_familyDomainTrajectoryOperator ω hω hcyl hJ hKs hKt hJc hu hXm
    hHm hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hSc hSm hSp hbot
    htop hm.coeFn_toLp]
  exact Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub
    hSc hbot htop
    (ω.im_inner_apply_add_eq_zero_of_fderiv_hamiltonianVectorField hω
      (fun t ↦ ((hHm.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSm)
    (ω.im_inner_apply_add_eq_zero_of_fderiv_hamiltonianVectorField hω
      (fun t ↦ ((hHp.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSp)
    ((ω.not_hasEigenvalue_dysonSeriesLeft_iff_isNondegenerateFixedPt hXm
      (hHm.of_le (by norm_num)) hHmper hxm hxmper hSm).2 hndm)
    ((ω.not_hasEigenvalue_dysonSeriesLeft_iff_isNondegenerateFixedPt hXp
      (hHp.of_le (by norm_num)) hHpper hxp hxpper hSp).2 hndp)
    hm.coeFn_toLp Ψm Ψp hΨm hΨp hΨmf hΨpf

/-- **The index of the linearized Floer operator is a difference of orbit Conley–Zehnder
indices.** Let `F` be a finite-dimensional complex inner product space whose symplectic form `ω` is
`Im ⟪·, ·⟫`. Let the Floer data `(J, K_s, K_t)` be `C¹` (with `C²` Hamiltonians) on the whole
cylinder, compatible with `ω`, and cylindrical near the ends with end Hamiltonians `H₋` and `H₊`:
one-periodic, jointly `C³` time-dependent Hamiltonians whose suspended vector fields are globally
Lipschitz. Let `x±` be one-periodic orbits of `H±` with `x±(0)` a nondegenerate fixed point of the
time-one map, and let `u` be a `C¹` map whose loops converge uniformly to `x₋` at `-∞` and to `x₊`
at `+∞`, with slice defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the corresponding
end. Then the realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer
operator has index `CZ(H₊, x₊) - CZ(H₋, x₋)`, the difference of the Conley–Zehnder indices of the
asymptotic orbits (`TauCeti.SymplecticForm.orbitConleyZehnderIndex`). -/
theorem index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ((ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hHp.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex (hHm.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) := by
  have hxmc : Continuous xm := continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt
  have hxpc : Continuous xp := continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt
  -- The linearized vector fields `S±_t = dX_{H±_t}(x±(t))` along the orbits, as loops.
  have hpm : Periodic (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t)) 1 := fun t ↦ by
    simp only [hHmper t, hxmper t]
  have hpp : Periodic (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t)) 1 := fun t ↦ by
    simp only [hHpper t, hxpper t]
  let Sm : C(AddCircle (1 : ℝ), F →L[ℝ] F) := ⟨hpm.lift, continuous_coinduced_dom.2
    (ω.continuous_fderiv_hamiltonianVectorField_comp (hHm.of_le (by norm_num)) hxmc)⟩
  let Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F) := ⟨hpp.lift, continuous_coinduced_dom.2
    (ω.continuous_fderiv_hamiltonianVectorField_comp (hHp.of_le (by norm_num)) hxpc)⟩
  have hSm (t : ℝ) : Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) := hpm.lift_coe t
  have hSp (t : ℝ) : Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) := hpp.lift_coe t
  -- The propagators of the loops are the linearized flows along the orbits.
  obtain rfl : ω = imInnerSymplecticForm F := SymplecticForm.toBilinForm_injective <|
    LinearMap.ext₂ fun v w ↦ (hω v w).trans (imInnerSymplecticForm_apply v w).symm
  rw [orbitConleyZehnderIndex_def, orbitConleyZehnderIndex_def]
  exact index_floerSobolevOperator_eq_conleyZehnderIndex_sub _ hω hcyl hJ hKs hKt hJc hu hXm hHm
    hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hSm hSp _ _
    (apply_linearizedFlowPath_apply _ (hHm.of_le (by norm_num)) hxmc)
    (apply_linearizedFlowPath_apply _ (hHp.of_le (by norm_num)) hxpc)
    (fun t ↦ by
      rw [linearizedFlowPath_apply]; exact congrArg (dysonSeriesLeft · t) (funext hSm).symm)
    (fun t ↦ by
      rw [linearizedFlowPath_apply]; exact congrArg (dysonSeriesLeft · t) (funext hSp).symm)

end TauCeti.SymplecticForm
