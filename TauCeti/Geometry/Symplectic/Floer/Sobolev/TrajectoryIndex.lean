/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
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
  `u₀(s, t) = x₋(t) + β(s) (x₊(t) - x₋(t))`, where `β` is `Real.smoothTransition`.
* **Paths of loops.** Since `u₀` and `H` have period one in `t`, the linearized vector fields
  `S₀(s, t) = dX_{H_{(s, t)}}(u₀(s, t))` form a continuous path of loops, equal to `S₋` for `s ≤ 0`
  and to `S₊` for `s ≥ 1`, and `D₀` is the realization of `∂s + i (∂t - S₀(s, t))`
  (`TauCeti.SymplecticForm.floerJetCoeff_const_eq`). Slicing identifies its index with that of the
  trajectory operator of the path `S₀`
  (`TauCeti.CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`).
* **Changing the path.** The asymptotic operators `i (d/dt - S±)` are symmetric through `ι`
  (`TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm`) and invertible, because the orbits
  are nondegenerate (`TauCeti.SymplecticForm.isInvertible_loopOperator_iff_isNondegenerateFixedPt`).
  The difference `A(s) - i (d/dt - S₊) = -i (S(s) - S₊)` is a multiplication, bounded through `ι`.
  So the index of the trajectory operator depends only on the limits `S±`
  (`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq`), and `S₀` may be replaced by
  any path `S` with the same limits.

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

/-! ### Paths of asymptotic operators -/

/-- Along a path `S` of loops with limits at both ends, the asymptotic operators
`A(s) = i (d/dt - S(s))` differ from the asymptotic operator of a fixed loop `S'` by operators
bounded through the inclusion `ι`, uniformly in `s`: the difference is the multiplication by
`-i (S(s) - S')`. -/
private theorem exists_forall_norm_I_smul_loopOperator_sub_apply_le
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hbot : Tendsto S atBot (𝓝 Sm))
    (htop : Tendsto S atTop (𝓝 Sp)) (S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)) :
    ∃ c, ∀ s x, ‖(I • CircleSobolev.loopOperator 1 (S s) -
      I • CircleSobolev.loopOperator 1 S') x‖ ≤ c * ‖ι x‖ := by
  obtain ⟨M, hM⟩ :=
    exists_forall_norm_le_of_tendsto (F := C(AddCircle (1 : ℝ), F →L[ℝ] F)) hS hbot htop
  refine ⟨M + ‖S'‖, fun s x ↦ ?_⟩
  rw [sub_apply, smul_apply, smul_apply, ← smul_sub, norm_smul, Complex.norm_I, one_mul,
    ContinuousLinearMap.coe_restrictScalars']
  refine (CircleSobolev.norm_loopOperator_apply_sub_loopOperator_apply_le 1 _ _ x).trans ?_
  gcongr
  exact (norm_sub_le (S s) S').trans (by linarith [hM s])

/-- **The asymptotic operator at a nondegenerate orbit.** Along a one-periodic orbit `x` of a
one-periodic, jointly `C³` Hamiltonian `H` with globally Lipschitz suspended vector field, the
asymptotic operator `i (d/dt - S)` of the linearized vector field `S_t = dX_{H_t}(x(t))` is
symmetric through `ι`, and it is invertible when `x(0)` is a nondegenerate fixed point of the
time-one map. -/
private theorem symm_and_isInvertible_I_smul_loopOperator (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : ℝ → F → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHp : Periodic H 1) {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS : ∀ t : ℝ, S t = fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) :
    (∀ a b, ⟪(I • CircleSobolev.loopOperator 1 S) a, ι b⟫_ℝ =
      ⟪ι a, (I • CircleSobolev.loopOperator 1 S) b⟫_ℝ) ∧
      (I • CircleSobolev.loopOperator 1 S).IsInvertible := by
  -- `S` is the loop of infinitesimally symplectic maps of the stationary cylinder over `x`.
  obtain ⟨S', hS', -, hsymp⟩ := ω.exists_loop_eq_fderiv_hamiltonianVectorField_of_forall_eq_im_inner
    hω hH hHp (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le (by norm_num)) hx) hxp
  obtain rfl : S' = S := AddCircle.continuousMap_ext_coe fun t ↦ (hS' t).trans (hS t).symm
  refine ⟨fun a b ↦ ?_, (ContinuousLinearMap.isInvertible_I_smul_iff _).2
    ((ω.isInvertible_loopOperator_iff_isNondegenerateFixedPt hX (hH.of_le (by norm_num)) hHp hx
      hxp hS).2 hnd)⟩
  simpa only [smul_apply, ContinuousLinearMap.coe_restrictScalars'] using
    CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S' hsymp a b

/-! ### The model data -/

/-- **Passing to the model data.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`, the index of
`D_u` is the index of the operator of the model data `(i, 0, H_{(s, t)})` along any `C¹` map `u₀`
with the same asymptotic orbits and slice defects tending to zero. -/
private theorem index_floerSobolevOperator_eq_continuationHomotopy (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u u₀ : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u) (hu₀ : ContDiff ℝ 1 u₀)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hu₀xm : TendstoUniformlyOn (fun s t ↦ u₀ (s, t)) xm atBot (Icc 0 1))
    (hδ₀m : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u₀ (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hu₀xp : TendstoUniformlyOn (fun s t ↦ u₀ (s, t)) xp atTop (Icc 0 1))
    (hδ₀p : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u₀ (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index =
      (ω.floerSobolevOperator 2
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (Floer.continuationHomotopy Hm Hp) u₀).index := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hJ₀c : ∀ (_ : ℝ × ℝ) (_ : F), ω.Compatible (AlmostComplexStructure.ofComplexModule F) :=
    fun _ _ ↦ ω.compatible_ofComplexModule_of_forall_eq_im_inner hω
  have hKtD : ContDiff ℝ 2 (uncurry (Floer.continuationHomotopy Hm Hp)) :=
    Floer.contDiff_uncurry_continuationHomotopy (hHm.of_le (by norm_num))
      (hHp.of_le (by norm_num))
  -- The model data are cylindrical near the ends with radius `1`: they are the continuation data
  -- of the constant families `i`.
  have hcylD : Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ 0) (Floer.continuationHomotopy Hm Hp)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Hm Hp 1 u := by
    have h := Floer.isCylindricalNearEnds_continuationHomotopy (hJ₀c 0 0)
      (hJmt := fun _ _ ↦ (hJ₀c 0 0).tames) (hJpt := fun _ _ ↦ (hJ₀c 0 0).tames) contDiff_const
      contDiff_const (hHm.of_le (by norm_num)) (hHp.of_le (by norm_num)) u
    rwa [funext₂ (Floer.continuationAlmostComplex_self (hJ₀c 0 0) (J₁ := fun _ _ ↦
      AlmostComplexStructure.ofComplexModule F))] at h
  -- The given operator is Fredholm, hence so is the model operator along `u`.
  have hF := ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible hω hcyl hJ hKs hKt hJc
    hu hXm hHm hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp
  have hFD := (ω.isFredholm_floerSobolevOperator_iff_of_cylindrical_data hcyl hcylD hJ hKs hKt
    contDiff_const contDiff_const hKtD hJc hJ₀c hu hXm hxm hndm huxm hδm hXp hxp hndp huxp
    hδp).1 hF
  -- Change the map from `u₀` to `u`, then the data from the model data to the given data.
  rw [ω.index_floerSobolevOperator_eq_of_cylindrical hcylD contDiff_const contDiff_const hKtD hJ₀c
      hu hu₀ hXm hxm hndm huxm hδm hu₀xm hδ₀m hXp hxp hndp huxp hδp hu₀xp hδ₀p hFD,
    ω.index_floerSobolevOperator_eq_of_cylindrical_data hcyl hcylD hJ hKs hKt contDiff_const
      contDiff_const hKtD hJc hJ₀c hu hXm hxm hndm huxm hδm hXp hxp hndp huxp hδp hF]

omit [FiniteDimensional ℂ F] in
/-- **The model map.** For `C¹` loops `x₋` and `x₊` of period one, the map
`u₀(s, t) = x₋(t) + β(s) (x₊(t) - x₋(t))`, with `β = Real.smoothTransition`, is `C¹`, has period one
in `t`, and agrees with `(s, t) ↦ x₋(t)` near every point with `s < 0` and with `(s, t) ↦ x₊(t)`
near every point with `s > 1`. -/
private theorem exists_contDiff_eventuallyEq_of_lt_zero_of_one_lt {xm xp : ℝ → F}
    (hxm : ContDiff ℝ 1 xm) (hxp : ContDiff ℝ 1 xp) (hxmper : Periodic xm 1)
    (hxpper : Periodic xp 1) :
    ∃ u₀ : ℝ × ℝ → F, ContDiff ℝ 1 u₀ ∧ (∀ s t, u₀ (s, t + 1) = u₀ (s, t)) ∧
      (∀ z : ℝ × ℝ, z.1 < 0 → u₀ =ᶠ[𝓝 z] fun w ↦ xm w.2) ∧
      (∀ z : ℝ × ℝ, 1 < z.1 → u₀ =ᶠ[𝓝 z] fun w ↦ xp w.2) := by
  refine ⟨fun w ↦ xm w.2 + Real.smoothTransition w.1 • (xp w.2 - xm w.2),
    (hxm.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((hxp.comp contDiff_snd).sub (hxm.comp contDiff_snd))),
    fun s t ↦ by simp only [hxmper t, hxpper t], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with w hw
    simp [Real.smoothTransition.zero_of_nonpos (le_of_lt hw)]
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
    simp [Real.smoothTransition.one_of_one_le (le_of_lt hw)]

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
  have hA {T : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {P : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}
      {l : Filter ℝ} (h : Tendsto P l (𝓝 T)) :
      Tendsto (fun s ↦ I • CircleSobolev.loopOperator 1 (P s)) l
        (𝓝 (I • CircleSobolev.loopOperator 1 T)) :=
    (((CircleSobolev.continuous_loopOperator 1).tendsto T).comp h).const_smul I
  have hA₀c : Continuous fun s ↦ I • CircleSobolev.loopOperator 1 (S₀ s) :=
    ((CircleSobolev.continuous_loopOperator 1).comp hS₀c).const_smul I
  obtain ⟨B₀, hB₀⟩ := exists_forall_norm_le_of_tendsto hA₀c (hA hbot₀) (hA htop₀)
  have hm₀ := memLp_top_of_bound (μ := μ₀) hA₀c.aestronglyMeasurable B₀ (ae_of_all _ hB₀)
  rw [floerSobolevOperator_def,
    index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator hMb hM hm₀.coeFn_toLp]
  -- The index of the trajectory operator depends only on the limits `i (d/dt - S±)`.
  obtain ⟨hsymm, hinvm⟩ :=
    symm_and_isInvertible_I_smul_loopOperator ω hω hXm hHm hHmper hxm hxmper hndm hSm
  obtain ⟨hsymp, hinvp⟩ :=
    symm_and_isInvertible_I_smul_loopOperator ω hω hXp hHp hHpper hxp hxpper hndp hSp
  obtain ⟨c, hc⟩ := exists_forall_norm_I_smul_loopOperator_sub_apply_le hS hbot htop Sp
  obtain ⟨c₀, hc₀⟩ := exists_forall_norm_I_smul_loopOperator_sub_apply_le hS₀c hbot₀ htop₀ Sp
  exact (WeakDerivStep.index_familyDomainTrajectoryOperator_eq
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one) hsymm hinvm hsymp hinvp hAL (hA hbot)
    (hA htop) (fun _ ↦ ⟨c, ae_of_all _ fun s _ x ↦ hc s x⟩) hm₀.coeFn_toLp (hA hbot₀) (hA htop₀)
    (fun _ ↦ ⟨c₀, ae_of_all _ fun s _ x ↦ hc₀ s x⟩)).symm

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
  -- The model map `u₀` from `x₋` to `x₊`.
  obtain ⟨u₀, hu₀, hu₀per, hu₀m, hu₀p⟩ := exists_contDiff_eventuallyEq_of_lt_zero_of_one_lt
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHm.of_le (by norm_num)) hxm)
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHp.of_le (by norm_num)) hxp)
    hxmper hxpper
  obtain ⟨hu₀xm, hδ₀m⟩ := tendstoUniformly_and_sliceDefect_of_eventuallyEq hxm
    ((eventually_lt_atBot 0).mono fun s hs t ↦ hu₀m (s, t) hs)
  obtain ⟨hu₀xp, hδ₀p⟩ := tendstoUniformly_and_sliceDefect_of_eventuallyEq hxp
    ((eventually_gt_atTop 1).mono fun s hs t ↦ hu₀p (s, t) hs)
  rw [index_floerSobolevOperator_eq_continuationHomotopy ω hω hcyl hJ hKs hKt hJc hu hu₀ hXm hHm
    hHmper hxm hxmper hndm huxm hδm hu₀xm.tendstoUniformlyOn hδ₀m.tendstoUniformlyOn hXp hHp
    hHpper hxp hxpper hndp huxp hδp hu₀xp.tendstoUniformlyOn hδ₀p.tendstoUniformlyOn]
  exact index_continuationHomotopy_eq_familyDomainTrajectoryOperator ω hω hu₀ hu₀per hXm hHm
    hHmper hxm hxmper hndm hu₀m hXp hHp hHpper hxp hxpper hndp hu₀p hS hSm hSp hbot htop hAL

end TauCeti.SymplecticForm
