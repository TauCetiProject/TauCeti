/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Translation.Kernel
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# The infinitesimal translation in the Sobolev kernel of the linearized Floer operator

Let `u` be a Floer trajectory of `K = H_t dt` in a symplectic vector space, between nondegenerate
one-periodic orbits, for almost complex structures `J_t` compatible along `u` and along the orbits.
Its data do not depend on `s`, so its translates `u(· + c, ·)` are Floer trajectories as well, and
the infinitesimal translation `∂s u` solves the linearized equation `D_u (∂s u) = 0`
(`TauCeti.SymplecticForm.floerLinearization_fderiv_stdComplexLineReal_eq_zero`). This file shows
that `∂s u` is an element of the kernel of the Sobolev realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` (`TauCeti.SymplecticForm.floerSobolevOperator 2`) as soon
as it is square integrable on the cylinder, as it is for a trajectory of finite energy
(`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_valueL_eq`). Since `D_u` satisfies the
semi-Fredholm estimate, the jet of `∂s u` is square integrable
(`TauCeti.CylinderSobolev.memLp_jet_of_hasSemiFredholmEstimate`), and
`TauCeti.CylinderSobolev.toLp_jet_mem_W1p` places it in `W^{1,2}` although `∂s u` does not vanish
for `|s|` large. For a trajectory that is not stationary, `∂s u` does not vanish identically, so
this element is nonzero and the kernel of `D_u` is nontrivial
(`TauCeti.SymplecticForm.ker_floerSobolevOperator_ne_bot`).

This is the case `ξ = ∂s u` of
`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_valueL_eq_of_floerJetCoeff_eq_zero`,
which places every square-integrable `C²` solution of `D_u ξ = 0` of period one in `t` in the
kernel. For autonomous data it also places the time rotation generator `∂t u` in the kernel
(`TauCeti.Geometry.Symplectic.Floer.Translation.Autonomous`).

On `W^{1,q}` for a finite exponent `1 ≤ q`, as used by the gluing theorem for `q > 2`, the class
of the jet of `∂s u` lies in the kernel of `D_u : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` as soon as
that jet lies in `L^q` on the strip and the coefficients of `D_u` are essentially bounded
(`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_coe_eq_toLp_jet`), and for `q > 2` its
continuous representative is `∂s u`
(`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv`). If
moreover `u` is not stationary and the kernel of `D_u` is one-dimensional, as when `D_u` is onto
with index one along the trajectories counted by the Floer differential, that kernel is the line
spanned by this class
(`TauCeti.SymplecticForm.exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one`).

This is the linear shadow of the translation action on Floer trajectories: the tangent line to the
orbit of `u` under translation lies in the kernel of `D_u`, and for a regular index-one trajectory
it is the whole kernel, so the moduli spaces of Floer trajectories are divided by this action before
their rigid elements are counted.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. **80** (1995), 251–292.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of the linearized operator along Floer
  trajectories and the translation action.
-/

public section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (jet stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Along a `C³` Floer trajectory of `K = H_t dt`, the infinitesimal translation `∂s u` solves
the linearized equation on its jet: `D_u (∂s u) = 0`. -/
private theorem floerJetCoeff_jet_fderiv_eq_zero (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {J : ℝ → V → V →L[ℝ] V}
    (hJ : ContDiff ℝ 1 (Function.uncurry J)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u)
    (hF : ∀ z, ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    (z : ℝ × ℝ) :
    ω.floerJetCoeff (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u z
      (jet (fun z ↦ fderiv ℝ u z (1, 0)) z) = 0 := by
  have hslice : ContDiff ℝ 2 fun y : V ↦ (z.2, y) := contDiff_const.prodMk contDiff_id
  rw [floerJetCoeff_jet, ← stdComplexLineReal_eq]
  exact floerLinearization_fderiv_stdComplexLineReal_eq_zero (J := J) (Ks := fun _ _ ↦ 0)
    (Kt := H) ((hJ.comp (hslice.of_le (by norm_num))).differentiable one_ne_zero _)
    contDiffAt_const (hH.comp hslice).contDiffAt (hu.contDiffAt.of_le (by norm_num))
    (.of_forall hF)

/-- **The infinitesimal translation lies in the Sobolev kernel of the linearized Floer
operator.** Let `u` be a `C³` Floer trajectory of `K = H_t dt`, of period one in `t`, between
nondegenerate one-periodic orbits `xm` and `xp`, under the hypotheses of the semi-Fredholm
estimate `TauCeti.SymplecticForm.exists_hasSemiFredholmEstimate_floerJetCoeff`. If `∂s u` is
square integrable on the strip, it is the value of an element of the kernel of the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)`. -/
theorem exists_mem_ker_floerSobolevOperator_valueL_eq (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hξ : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) 2 stripMeasure) :
    ∃ x ∈ (ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker,
      valueL 2 x = hξ.toLp fun z ↦ fderiv ℝ u z (1, 0) :=
  ω.exists_mem_ker_floerSobolevOperator_valueL_eq_of_floerJetCoeff_eq_zero hX hH hxm hndm hxp
    hndp hJ hJxm hJxp (hu.of_le (by norm_num)) hJu huxm huxp hδm hδp
    ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const)
    (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper s t])
    (floerJetCoeff_jet_fderiv_eq_zero ω hH
      (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) hJ hu hF) hξ

omit [FiniteDimensional ℝ V] in
/-- If the infinitesimal translation `∂s u` of a `C¹` map `u` of period one in `t` is nonzero
somewhere, then it does not vanish almost everywhere on the strip `ℝ × [0, 1]`. -/
private theorem not_fderiv_apply_ae_eq_zero {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t)) (hne : ∃ z, fderiv ℝ u z (1, 0) ≠ 0) :
    ¬(fun z ↦ fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure] 0 := fun hae ↦ by
  obtain ⟨z, hz⟩ := hne
  exact hz (congrFun (eq_zero_of_ae_eq_zero
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper s t]) hae) z)

/-- **The kernel of the linearized Floer operator along a nonstationary trajectory is
nontrivial.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_valueL_eq`, if `∂s u` does not vanish
identically, the realization `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` has a nonzero kernel,
containing the infinitesimal translation `∂s u`. -/
theorem ker_floerSobolevOperator_ne_bot (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hξ : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) 2 stripMeasure)
    (hne : ∃ z, fderiv ℝ u z (1, 0) ≠ 0) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker ≠ ⊥ := by
  obtain ⟨x, hx, hval⟩ := exists_mem_ker_floerSobolevOperator_valueL_eq ω hX hH hxm hndm hxp hndp
    hJ hJxm hJxp hu hJu hper hF huxm huxp hδm hδp hξ
  intro hbot
  rw [hbot, Submodule.mem_bot] at hx
  rw [hx, map_zero] at hval
  -- The class of `∂s u` vanishes, so `∂s u` vanishes almost everywhere on the strip.
  refine not_fderiv_apply_ae_eq_zero (hu.of_le (by norm_num)) hper hne ?_
  filter_upwards [hξ.coeFn_toLp, Lp.coeFn_zero V 2 stripMeasure] with z h₁ h₂
  rw [← h₁, ← hval, h₂]

/-- **The infinitesimal translation in the kernel on `W^{1,q}`.** Let `u` be a `C³` Floer
trajectory of `K = H_t dt`, for a `C²` Hamiltonian `H` and a `C¹` family `J_t(y)` of
endomorphisms, of period one in `t`, along which the coefficients of the linearized operator are
essentially bounded. If the jet `(∂s u, ∂s² u, ∂t ∂s u)` of the infinitesimal translation lies in
`L^q` on the strip, for a finite exponent `1 ≤ q`, then its class is an element of the kernel of
the realization `D_u : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)`.

For `q = 2` the semi-Fredholm estimate derives the hypothesis on the jet from square
integrability of `∂s u`, for a compatible `J` and a trajectory converging uniformly to
nondegenerate orbits at both ends
(`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_valueL_eq`). For the exponents
`q > 2` of the gluing theorem it holds, for instance, when `∂s u` and its first derivatives decay
exponentially along both ends. -/
theorem exists_mem_ker_floerSobolevOperator_coe_eq_toLp_jet (ω : SymplecticForm V)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {J : ℝ → V → V →L[ℝ] V}
    (hJ : ContDiff ℝ 1 (Function.uncurry J)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    (hM : MemLp (ω.floerJetCoeff (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u) ∞
      stripMeasure)
    (hj : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure) :
    ∃ ξ ∈ (ω.floerSobolevOperator q (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker,
      (ξ : Lp (V × V × V) q stripMeasure) = hj.toLp (jet fun z ↦ fderiv ℝ u z (1, 0)) := by
  have hmem := toLp_jet_mem_W1p hq ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply
    contDiff_const) (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper s t]) hj
  refine ⟨⟨_, hmem⟩, ?_, rfl⟩
  -- `D_u` acts pointwise on the jet of `∂s u`, where it vanishes.
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine Lp.ext ?_
  filter_upwards [coeFn_floerSobolevOperator ω hM ⟨_, hmem⟩, hj.coeFn_toLp,
    Lp.coeFn_zero V q stripMeasure] with z h₁ h₂ h₃
  rw [h₁, h₃, Pi.zero_apply, h₂]
  exact floerJetCoeff_jet_fderiv_eq_zero ω hH hJ hu hF z

/-- **The infinitesimal translation is the continuous representative of a kernel element.** Under
the hypotheses of `TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_coe_eq_toLp_jet`, for
an exponent `2 < q < ∞`, the kernel of `D_u : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` has an element
whose continuous representative is `∂s u`. -/
theorem exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv (ω : SymplecticForm V)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {J : ℝ → V → V →L[ℝ] V}
    (hJ : ContDiff ℝ 1 (Function.uncurry J)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    (hM : MemLp (ω.floerJetCoeff (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u) ∞
      stripMeasure)
    (hj : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure) :
    ∃ ξ ∈ (ω.floerSobolevOperator q (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker,
      ⇑(continuousValue q ξ) = fun z ↦ fderiv ℝ u z (1, 0) := by
  obtain ⟨ξ, hξ, hξj⟩ :=
    ω.exists_mem_ker_floerSobolevOperator_coe_eq_toLp_jet hqt hH hJ hu hper hF hM hj
  refine ⟨ξ, hξ, coe_continuousValue_eq_of_ae_eq_jet hq hqt
    ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper s t]) ξ ?_⟩
  rw [hξj]
  exact hj.coeFn_toLp

/-- **A one-dimensional kernel is the translation line.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_mem_ker_floerSobolevOperator_coe_eq_toLp_jet`, suppose that `u` is
not stationary, `∂s u ≠ 0` somewhere, and that the kernel of the realization
`D_u : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` has dimension one. Then that kernel is the line
spanned by the nonzero class of the jet of the infinitesimal translation `∂s u`. This applies when
`D_u` is onto with index one (`ContinuousLinearMap.finrank_ker_eq_iff_index_eq`), as for the
trajectories counted by the Floer differential: their moduli spaces are one-dimensional, and the
translation action of `ℝ` accounts for the whole tangent space. -/
theorem exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one (ω : SymplecticForm V)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {J : ℝ → V → V →L[ℝ] V}
    (hJ : ContDiff ℝ 1 (Function.uncurry J)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hF : ∀ z, ω.floerOperator (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    (hM : MemLp (ω.floerJetCoeff (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u) ∞
      stripMeasure)
    (hj : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hne : ∃ z, fderiv ℝ u z (1, 0) ≠ 0)
    (hdim : Module.finrank ℝ
      (ω.floerSobolevOperator q (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker = 1) :
    ∃ ξ : W1p V q, ξ ≠ 0 ∧ (ξ : Lp (V × V × V) q stripMeasure) =
        hj.toLp (jet fun z ↦ fderiv ℝ u z (1, 0)) ∧
      (ω.floerSobolevOperator q (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker =
        ℝ ∙ ξ := by
  obtain ⟨ξ, hξ, hval⟩ :=
    exists_mem_ker_floerSobolevOperator_coe_eq_toLp_jet ω hq hH hJ hu hper hF hM hj
  -- The class of the jet of `∂s u` is not zero, since `∂s u` is continuous and not identically
  -- zero.
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    refine not_fderiv_apply_ae_eq_zero (hu.of_le (by norm_num)) hper hne ?_
    filter_upwards [hj.coeFn_toLp, Lp.coeFn_zero (V × V × V) q stripMeasure] with z h₁ h₂
    rw [← hval, ZeroMemClass.coe_zero, h₂] at h₁
    simpa only [StripSobolev.jet_apply, Pi.zero_apply, Prod.fst_zero] using
      congrArg Prod.fst h₁.symm
  -- The kernel has dimension one, so the line through `ξ` is all of it.
  exact ⟨ξ, hξ0, hval, eq_span_singleton_of_mem_of_finrank_eq_one hdim hξ hξ0⟩

end TauCeti.SymplecticForm
