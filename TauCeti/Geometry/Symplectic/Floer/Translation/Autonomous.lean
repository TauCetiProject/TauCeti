/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rotation
public import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Time rotations of autonomous Floer cylinders and the index of the linearized operator

Let `u` be a Floer cylinder of an *autonomous* datum: a Hamiltonian `H` on a symplectic vector
space `V` and almost complex structures `J(y)` depending only on the target point, so that `u`
solves `∂s u + J(u)(∂t u - X_H(u)) = 0`. The data depend neither on `s` nor on `t`, so both the
translations `u(· + a, ·)` and the time rotations `u(·, · + θ)` of `u` are Floer cylinders, and
both infinitesimal generators solve the linearized equation: besides the translation generator
`∂s u`, the rotation generator `∂t u` satisfies `D_u (∂t u) = 0`. If `∂t u` is square integrable
on the cylinder, it is therefore the value of an element of the kernel of the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)`
(`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_valueL_eq_fderiv_zero_one`).

Suppose moreover that `u` converges at `-∞`, uniformly in `t`, to a constant orbit `x`, a zero of
`X_H`, and that `u` is not fixed by every time rotation. Then `∂s u` and `∂t u` are linearly
independent: a vanishing combination `a ∂s u + b ∂t u` is the derivative of `u` in the direction
`(a, b)`, it vanishes almost everywhere and hence everywhere, and such a direction is zero
(`MDifferentiable.eq_zero_of_forall_mfderiv_apply_eq_zero_of_tendsto_atBot`). Hence the kernel of
`D_u`, which is finite-dimensional
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerSobolevOperator`), has dimension at least two
(`TauCeti.SymplecticForm.two_le_finrank_ker_floerSobolevOperator_of_autonomous`), and when `D_u`
is surjective, that is when `u` is regular, its Fredholm index is at least two
(`TauCeti.SymplecticForm.two_le_index_floerSobolevOperator_of_autonomous`). So a regular
autonomous Floer cylinder of index at most one, with a constant end, is fixed by every time
rotation (`TauCeti.SymplecticForm.forall_periodic_of_index_floerSobolevOperator_le_one`). It is
then time-independent, `∂t u = 0`, and the Floer equation reduces to the gradient equation
`∂s u = J X_H(u)`, as for manifold targets in
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_autonomous_iff`.

This is the dimension count of the autonomous Floer cylinders that are not time-invariant in the
proof of Barraud, Damian, Humilière and Oancea, for a `C²`-small autonomous Hamiltonian: their
orbits under the translations and time rotations are two-dimensional, so a regular one has
Fredholm index at least two, and the regular index-one cylinders are time-independent.

As in `TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev`, the target is a symplectic vector
space and the statements concern a classical solution `u`; regularity is the hypothesis that the
realization of `D_u` is surjective.

## Main results

* `TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_valueL_eq_fderiv_zero_one`: for
  autonomous data, the time rotation generator `∂t u` lies in the Sobolev kernel of `D_u`.
* `TauCeti.SymplecticForm.two_le_finrank_ker_floerSobolevOperator_of_autonomous`: for an
  autonomous cylinder with a constant end that is not fixed by every time rotation, the kernel of
  `D_u` has dimension at least two.
* `TauCeti.SymplecticForm.two_le_index_floerSobolevOperator_of_autonomous`: if moreover `D_u` is
  surjective, its index is at least two.
* `TauCeti.SymplecticForm.forall_periodic_of_index_floerSobolevOperator_le_one`: a regular
  autonomous cylinder with a constant end and index at most one is fixed by every time rotation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 and §3.5, on time-independent solutions for autonomous
  Hamiltonians.
-/

public section

open Filter Function Set MeasureTheory Topology
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (jet stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Along a `C²` solution of the autonomous Floer equation, the time rotation generator `∂t u`
solves the linearized equation on its jet: `D_u (∂t u) = 0`. -/
private theorem floerJetCoeff_jet_fderiv_zero_one_eq_zero (ω : SymplecticForm V) {H : V → ℝ}
    (hH : ContDiff ℝ 2 H) {J : V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun y ↦ (J y).toLinearMap.toContinuousLinearMap)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (hF : ∀ z, ω.floerOperator (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ ↦ H) u z = 0) (z : ℝ × ℝ) :
    ω.floerJetCoeff (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun _ ↦ H) u z (jet (fun z ↦ fderiv ℝ u z (0, 1)) z) = 0 := by
  rw [floerJetCoeff_jet]
  exact floerLinearization_fderiv_apply_eq_zero (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) ((hJ.differentiable one_ne_zero) _)
    contDiffAt_const hH.contDiffAt hu.contDiffAt (.of_forall hF)

/-- **The time rotation generator lies in the Sobolev kernel of the linearized Floer operator.**
Let `u` be a `C³` Floer cylinder of an autonomous Hamiltonian `H` and almost complex structures
`J(y)` depending only on the target point, of period one in `t`, between nondegenerate
one-periodic orbits `xm` and `xp`, under the hypotheses of the semi-Fredholm estimate
`TauCeti.SymplecticForm.exists_hasSemiFredholmEstimate_floerJetCoeff`. If `∂t u` is square
integrable on the strip, it is the value of an element of the kernel of the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)`. -/
theorem exists_mem_ker_floerSobolevOperator_valueL_eq_fderiv_zero_one (ω : SymplecticForm V)
    {H : V → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ ↦ H))
    (hH : ContDiff ℝ 2 H) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField H (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun _ ↦ H) hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField H (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun _ ↦ H) hX 0 1) (xp 0))
    {J : V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun y ↦ (J y).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J (xm t))) (hJxp : ∀ t, ω.Compatible (J (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) (hJu : ∀ z, ω.Compatible (J (u z)))
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ ↦ H) u z = 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField H) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField H) u (s, t)) 0 atTop (Icc 0 1))
    (hξ : MemLp (fun z ↦ fderiv ℝ u z (0, 1)) 2 stripMeasure) :
    ∃ x ∈ (ω.floerSobolevOperator 2 (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun _ ↦ H) u).ker,
      valueL 2 x = hξ.toLp fun z ↦ fderiv ℝ u z (0, 1) :=
  ω.exists_mem_ker_floerSobolevOperator_valueL_eq_of_floerJetCoeff_eq_zero (H := fun _ ↦ H)
    (J := fun _ ↦ J) hX (hH.comp contDiff_snd) hxm hndm hxp hndp (hJ.comp contDiff_snd) hJxm hJxp
    (hu.of_le (by norm_num)) hJu huxm huxp hδm hδp
    ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const)
    (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper s t])
    (floerJetCoeff_jet_fderiv_zero_one_eq_zero ω hH hJ (hu.of_le (by norm_num)) hF) hξ

/-- **The kernel of the linearized operator along an autonomous cylinder that is not
time-invariant has dimension at least two.** Let `u` be a `C³` Floer cylinder of an autonomous
datum `(H, J)`, of period one in `t`, converging at `-∞`, uniformly in `t`, to a nondegenerate
constant orbit `x` and at `+∞` to a nondegenerate one-periodic orbit `xp`, under the hypotheses
of the semi-Fredholm estimate, with `∂s u` and `∂t u` square integrable on the strip. If `u` is not
fixed by every time rotation, the infinitesimal translation `∂s u` and the infinitesimal time
rotation `∂t u` give linearly independent elements of the kernel of the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)`, so this kernel has dimension at least two. -/
theorem two_le_finrank_ker_floerSobolevOperator_of_autonomous (ω : SymplecticForm V)
    {H : V → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ ↦ H))
    (hH : ContDiff ℝ 2 H) {x : V} {xp : ℝ → V} (hx : ω.hamiltonianVectorField H x = 0)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (fun _ ↦ H) hX 0 1) x)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField H (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun _ ↦ H) hX 0 1) (xp 0))
    {J : V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun y ↦ (J y).toLinearMap.toContinuousLinearMap)
    (hJx : ω.Compatible (J x)) (hJxp : ∀ t, ω.Compatible (J (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) (hJu : ∀ z, ω.Compatible (J (u z)))
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ ↦ H) u z = 0)
    (hux : Tendsto u (atBot ×ˢ ⊤) (𝓝 x))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField H) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField H) u (s, t)) 0 atTop (Icc 0 1))
    (hξs : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) 2 stripMeasure)
    (hξt : MemLp (fun z ↦ fderiv ℝ u z (0, 1)) 2 stripMeasure)
    (hθ : ∃ θ : ℝ, ¬Periodic u (0, θ)) :
    2 ≤ Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ ↦ H) u).ker := by
  -- The constant orbit `x` is a one-periodic orbit, and `u` converges to it uniformly in `t`.
  have hxm : ∀ t, HasDerivAt (fun _ : ℝ ↦ x) (ω.hamiltonianVectorField H x) t := fun t ↦ by
    simpa only [hx] using hasDerivAt_const t x
  have huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ x) atBot (Icc 0 1) :=
    tendstoUniformlyOn_iff_tendsto.2
      ((Uniform.tendsto_nhds_right.1 hux).mono_left (prod_mono le_rfl le_top))
  have := ω.finiteDimensional_ker_floerSobolevOperator (H := fun _ ↦ H) (J := fun _ ↦ J) hX
    (hH.comp contDiff_snd) hxm hndm hxp hndp (hJ.comp contDiff_snd) (fun _ ↦ hJx) hJxp
    (hu.of_le (by norm_num)) hJu huxm huxp hδm hδp
  obtain ⟨xs, hxs, hvs⟩ := ω.exists_mem_ker_floerSobolevOperator_valueL_eq (H := fun _ ↦ H)
    (J := fun _ ↦ J) hX (hH.comp contDiff_snd) hxm hndm hxp hndp (hJ.comp contDiff_snd)
    (fun _ ↦ hJx) hJxp hu hJu hper hF huxm huxp hδm hδp hξs
  obtain ⟨xt, hxt, hvt⟩ := ω.exists_mem_ker_floerSobolevOperator_valueL_eq_fderiv_zero_one hX hH
    hxm hndm hxp hndp hJ (fun _ ↦ hJx) hJxp hu hJu hper hF huxm huxp hδm hδp hξt
  -- The values `∂s u` and `∂t u` are linearly independent in `L²`.
  have hli : LinearIndependent ℝ ![hξs.toLp (fun z ↦ fderiv ℝ u z (1, 0)),
      hξt.toLp (fun z ↦ fderiv ℝ u z (0, 1))] := by
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    -- Read the relation pointwise: `a ∂s u + b ∂t u = 0` almost everywhere.
    have hae : (fun z ↦ fderiv ℝ u z (a, b)) =ᵐ[stripMeasure] 0 := by
      filter_upwards [Lp.coeFn_add (a • hξs.toLp _) (b • hξt.toLp _),
        Lp.coeFn_smul a (hξs.toLp _), Lp.coeFn_smul b (hξt.toLp _), hξs.coeFn_toLp,
        hξt.coeFn_toLp, Lp.coeFn_zero V 2 stripMeasure] with z h₁ h₂ h₃ h₄ h₅ h₆
      have h₀ := congrFun (congrArg (⇑) hab) z
      rw [h₁, h₆, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄, h₅] at h₀
      have hab' : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
      rw [Pi.zero_apply, hab', map_add, map_smul, map_smul]
      exact h₀
    -- The derivative in the direction `(a, b)` is continuous and periodic, so it vanishes, and
    -- since `u` has a constant end and is not time-invariant, the direction `(a, b)` is zero.
    have hzero := eq_zero_of_ae_eq_zero
      ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper s t]) hae
    have hud : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u :=
      (hu.differentiable (by norm_num)).mdifferentiable
    have hw := hud.eq_zero_of_forall_mfderiv_apply_eq_zero_of_tendsto_atBot hux hθ (w := (a, b))
      fun z ↦ by
        rw [mfderiv_eq_fderiv]
        exact congrFun hzero z
    exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  -- So are the kernel elements whose values they are.
  generalize (ω.floerSobolevOperator 2 (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun _ ↦ H) u).ker = S at hxs hxt this ⊢
  have hli' : LinearIndependent ℝ ![(⟨xs, hxs⟩ : S), ⟨xt, hxt⟩] := by
    refine .of_comp ((valueL 2 : W1p V 2 →L[ℝ] _).toLinearMap ∘ₗ S.subtype) ?_
    convert hli using 1
    ext i : 1
    fin_cases i <;> simp [hvs, hvt]
  simpa using hli'.fintype_card_le_finrank

/-- **A regular autonomous cylinder that is not time-invariant has index at least two.** Under the
hypotheses of `TauCeti.SymplecticForm.two_le_finrank_ker_floerSobolevOperator_of_autonomous`, if
the realization `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized operator is
surjective, its Fredholm index is at least two. -/
theorem two_le_index_floerSobolevOperator_of_autonomous (ω : SymplecticForm V)
    {H : V → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ ↦ H))
    (hH : ContDiff ℝ 2 H) {x : V} {xp : ℝ → V} (hx : ω.hamiltonianVectorField H x = 0)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (fun _ ↦ H) hX 0 1) x)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField H (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun _ ↦ H) hX 0 1) (xp 0))
    {J : V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun y ↦ (J y).toLinearMap.toContinuousLinearMap)
    (hJx : ω.Compatible (J x)) (hJxp : ∀ t, ω.Compatible (J (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) (hJu : ∀ z, ω.Compatible (J (u z)))
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ ↦ H) u z = 0)
    (hux : Tendsto u (atBot ×ˢ ⊤) (𝓝 x))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField H) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField H) u (s, t)) 0 atTop (Icc 0 1))
    (hξs : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) 2 stripMeasure)
    (hξt : MemLp (fun z ↦ fderiv ℝ u z (0, 1)) 2 stripMeasure)
    (hθ : ∃ θ : ℝ, ¬Periodic u (0, θ))
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ ↦ H) u)) :
    2 ≤ (ω.floerSobolevOperator 2
      (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ ↦ H) u).index := by
  rw [ContinuousLinearMap.index_of_surjective _ hsurj]
  exact_mod_cast ω.two_le_finrank_ker_floerSobolevOperator_of_autonomous hX hH hx hndm hxp hndp hJ
    hJx hJxp hu hJu hper hF hux huxp hδm hδp hξs hξt hθ

/-- **Regular autonomous cylinders of index at most one are time-independent.** Under the
hypotheses of `TauCeti.SymplecticForm.two_le_index_floerSobolevOperator_of_autonomous`, without
the assumption on time rotations, if the surjective realization of the linearized operator has
index at most one, then `u` is fixed by every time rotation `(s, t) ↦ (s, t + θ)`. -/
theorem forall_periodic_of_index_floerSobolevOperator_le_one (ω : SymplecticForm V)
    {H : V → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ ↦ H))
    (hH : ContDiff ℝ 2 H) {x : V} {xp : ℝ → V} (hx : ω.hamiltonianVectorField H x = 0)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (fun _ ↦ H) hX 0 1) x)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField H (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun _ ↦ H) hX 0 1) (xp 0))
    {J : V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun y ↦ (J y).toLinearMap.toContinuousLinearMap)
    (hJx : ω.Compatible (J x)) (hJxp : ∀ t, ω.Compatible (J (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) (hJu : ∀ z, ω.Compatible (J (u z)))
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ ↦ H) u z = 0)
    (hux : Tendsto u (atBot ×ˢ ⊤) (𝓝 x))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField H) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun _ ↦ ω.hamiltonianVectorField H) u (s, t)) 0 atTop (Icc 0 1))
    (hξs : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) 2 stripMeasure)
    (hξt : MemLp (fun z ↦ fderiv ℝ u z (0, 1)) 2 stripMeasure)
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ ↦ H) u))
    (hind : (ω.floerSobolevOperator 2
      (fun _ y ↦ (J y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ ↦ H) u).index ≤ 1)
    (θ : ℝ) : Periodic u (0, θ) := by
  by_contra hθ
  have := ω.two_le_index_floerSobolevOperator_of_autonomous hX hH hx hndm hxp hndp hJ hJx hJxp hu
    hJu hper hF hux huxp hδm hδp hξs hξt ⟨θ, hθ⟩ hsurj
  omega

end TauCeti.SymplecticForm
