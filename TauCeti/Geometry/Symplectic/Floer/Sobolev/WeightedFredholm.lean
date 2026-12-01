/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
import TauCeti.Analysis.Sobolev.Cylinder.Frame
import TauCeti.Analysis.Sobolev.Cylinder.Parametrix
import TauCeti.Geometry.Symplectic.AlmostComplex.Frame
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.FrameTrivialization
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# The linearized Floer operator is Fredholm for every compatible structure: weights and `W^{1,p}`

Let `F` be a finite-dimensional complex inner product space with symplectic form
`ω = Im ⟪·, ·⟫`, and let `D_u - c(s) : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` be the realization
(`TauCeti.SymplecticForm.floerWeightedSobolevOperator`) of the linearized Floer operator along a
map `u` of the cylinder, conjugated by an exponential weight `e^{κ(s)}` with slope `c = κ'` equal to
constants `δ±` near `±∞`. This file proves that `D_u - c(s)` is Fredholm for Floer data
`(J, K_s, K_t)` cylindrical near the ends with any `ω`-compatible almost complex structures,
as soon as the shifted fields `dX_{H±_t}(x±(t)) - δ± J±_t(x±(t))` at the asymptotic orbits have
nondegenerate return maps, that is, as soon as `δ±` are not eigenvalues of the asymptotic operators
(`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_of_cylindrical_of_compatible`).
For the complex structure `i` this is
`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_of_cylindrical`.

For the unweighted operator, deforming the structures from `i` to `J` keeps the operator Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`). With a
weight this argument does not apply: the spectrum of the asymptotic operator `J±_t (∂t - S±_t)`
moves with `J±`, so an eigenvalue may cross `δ±` along the deformation, where the semi-Fredholm
estimate fails. Instead the operator is read in unitary frames.

* **Reduction to a map stationary near the ends.** The Fredholm property of `D_u - c(s)` depends
  only on the asymptotic orbits of `u`
  (`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_iff_of_cylindrical`), so `u` may
  be replaced by a map equal to `x₋` for `s ≤ -a` and to `x₊` for `s ≥ a`.
* **Unitary frames.** Along such a map the canonical unitary frames
  (`TauCeti.SymplecticForm.unitaryFrame`) of the structures `J(z, u z)` form a `C²` frame `Φ` of
  the cylinder, of period one in `t`, carrying `i` to `J(z, u z)`, and independent of `s` far out.
  Read in this frame (`TauCeti.CylinderSobolev.isFredholm_jetOperator_firstOrderJetCoeff_frame_iff`)
  the operator `∂s + J ∂t + (A - c)` becomes an operator with principal part `∂s + i ∂t`.
* **The ends.** Far out it is the stationary cylinder operator `∂s + J±_t (∂t - (S±_t - δ± J±_t))`
  read in the loop of frames of `J±_t(x±(t))`
  (`TauCeti.CylinderSobolev.firstOrderJetCoeff_frame_loop_eq`), that is `∂s + i (∂t - T±_t)` for the
  trivialized loop `T±`. Its return map is conjugate to that of `S±_t - δ± J±_t`
  (`TauCeti.SymplecticForm.exists_loop_eq_trivializedCoeff`), so this model is invertible
  (`TauCeti.Floer.stationarySobolevEquiv`). The parametrix of the cylinder
  (`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`) then makes the
  operator read in the frame Fredholm.

The frame is built from `J` along the map, so `J` is taken `C²` and of period one in `t`, as frames
of the cylinder are.

**On `W^{1,p}`.** For `2 ≤ p < ∞` the unweighted operator
`D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` is Fredholm as well
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_periodic`;
along a Floer trajectory with data `(J_t, 0, H_t)`,
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_compatible_of_periodic`). The reduction
to a map stationary near the ends is not available there: it rests on semi-Fredholm estimates on
`W^{1,2}`. Instead the frames are taken along `u` itself, which is `C²` and of period one in `t`.
Far out on an end they are `G(J±_t(u))` for the unitary frames `G`, so the operator read in them is
a continuous function of `t`, of `u` and of its derivatives `∂s u` and `∂t u`. When `u → x±`,
`∂s u → 0` and `∂t u - X_{H±_t}(u) → 0` uniformly, it therefore converges uniformly to the
stationary operator of the end read in the loop of frames along `x±`, which is invertible on
`W^{1,p}` (`TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`), and the
frames are bounded with their derivatives and inverses. The parametrix of the cylinder only needs
this convergence, not equality far out. This is the Fredholm setting, `p > 2`, in which the
nonlinear Floer section is analysed.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on real Cauchy–Riemann operators in unitary trivializations and their Fredholm
  theory.
* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409–447, on the Fredholm property on
  exponentially weighted spaces when the weights avoid the spectra of the asymptotic operators.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open Filter Set Function MeasureTheory Topology ContinuousLinearMap
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure frameJetCoeff)

section Helpers

/-- A map of the cylinder which, for `s` eventually along `l`, agrees near `(s, t)` with the
stationary cylinder over an orbit `x` of `H`, converges uniformly to `x` along `l`, with slice
defect `∂t u - X_{H_t}(u)` tending uniformly to zero. -/
private theorem tendstoUniformlyOn_and_sliceDefect_of_eventuallyEq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) {u : ℝ × ℝ → V}
    {l : Filter ℝ} (h : ∀ᶠ s in l, ∀ t, u =ᶠ[𝓝 (s, t)] fun w ↦ x w.2) :
    TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t))
        0 l (Icc 0 1) := by
  refine ⟨(tendstoUniformlyOn_const x l _).congr (h.mono fun s hs t _ ↦ (hs t).eq_of_nhds.symm),
    (tendstoUniformlyOn_const 0 l _).congr (h.mono fun s hs t _ ↦ ?_)⟩
  dsimp only
  rw [Pi.zero_apply, eq_comm, sliceDefect_def, (hs t).fderiv_eq, (hs t).eq_of_nhds]
  simpa only [sliceDefect_def, Pi.zero_apply] using
    congrFun (sliceDefect_comp_snd_eq_zero hx) (s, t)

end Helpers

section EndModel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The end model in a unitary frame.** Let `x` be a one-periodic orbit of a one-periodic,
jointly `C³` Hamiltonian `H`, let `Φ_t` be a `C²` one-periodic loop of invertible maps of `F`
carrying `Im ⟪·, ·⟫` to `ω` and `i` to `J_t`, and let `δ` be such that `S_t - δ J_t`,
`S_t = dX_{H_t}(x(t))`, has a nondegenerate return map. Read in the frame, `S - δ J` becomes a loop
`T` on the circle, and for `2 ≤ p < ∞` the stationary cylinder operator `∂s + i (∂t - T_t)` is an
isomorphism `W^{1,p}(ℝ × S¹, F) ≃ Lᵖ(ℝ × S¹, F)`. -/
private theorem exists_loop_isInvertible_jetOperator_stationaryJetCoeff (ω : SymplecticForm F)
    {H : ℝ → F → ℝ} (hH : ContDiff ℝ 3 (uncurry H)) (hHp : Periodic H 1) {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    {Je : ℝ → AlmostComplexStructure F} {Φ : ℝ → F →L[ℝ] F} (hΦ : ContDiff ℝ 2 Φ)
    (hΦp : Periodic Φ 1) (hΦi : ∀ t, (Φ t).IsInvertible)
    (hΦω : ∀ t v w, ω (Φ t v) (Φ t w) = (inner ℂ v w).im)
    (hΦJ : ∀ t v, Je t (Φ t v) = Φ t (Complex.I • v)) (hJep : Periodic Je 1) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (Je t).toLinearMap.toContinuousLinearMap) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F), (fun t : ℝ ↦ T t) =
        trivializedCoeff Φ (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
          δ • (Je t).toLinearMap.toContinuousLinearMap) ∧
      ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
          (W1p F p).subtypeL).IsInvertible := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- `S_t = dX_{H_t}(x(t))` is a `C¹` one-periodic loop of infinitesimally symplectic maps.
  have hS₁ := ω.contDiff_fderiv_hamiltonianVectorField_comp (n := 1) hH
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le (by norm_num)) hx)
  have hSp := ω.periodic_fderiv_hamiltonianVectorField_comp hHp hxp
  -- `J_t = Φ_t i Φ_t⁻¹` is a `C¹` one-periodic loop of `ω`-compatible structures.
  have hJec (t : ℝ) : ω.Compatible (Je t) :=
    ω.compatible_of_isInvertible_of_forall_eq_im_inner (hΦi t) (hΦω t) (hΦJ t)
  have hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap := by
    have heq : (fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) = fun t ↦
        Φ t ∘L (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap ∘L
          (Φ t).inverse := funext fun t ↦ ContinuousLinearMap.ext fun v ↦ by
      conv_lhs => rw [← (hΦi t).self_apply_inverse v]
      simp [hΦJ, AlmostComplexStructure.ofComplexModule_apply]
    rw [heq]
    exact (hΦ.of_le one_le_two).clm_comp
      (contDiff_const.clm_comp ((hΦ.clm_inverse hΦi).of_le one_le_two))
  have hJep' : Periodic (fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) 1 := fun t ↦ by
    simp only [hJep t]
  -- `S_t - δ J_t` is infinitesimally symplectic, as both `S_t` and `J_t` are.
  have hSω (t : ℝ) (v w : F) :
      ω ((fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (Je t).toLinearMap.toContinuousLinearMap) v) w +
      ω v ((fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (Je t).toLinearMap.toContinuousLinearMap) w) = 0 := by
    have h₁ := ω.apply_fderiv_hamiltonianVectorField_add (H := H t)
      (((hH.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt (x := x t)) v w
    have h₂ := (hJec t).invariant.apply_add_apply_eq_zero v w
    simp only [sub_apply, smul_apply, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
    linear_combination h₁ - δ * h₂
  obtain ⟨T, hT, hT₁, hTω, hTdet⟩ := ω.exists_loop_eq_trivializedCoeff hΦ hΦp hΦi hΦω
    (hS₁.sub (hJe.const_smul δ)) (hSp.sub (hJep'.smul δ)) hSω hdet
  exact ⟨T, hT,
    Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL hT₁ hTω hTdet hp hpt⟩

end EndModel

section Point

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a point where the Floer data, the map and the weight slope are those of the stationary
cylinder over an orbit `x` of an end Hamiltonian `H`, with almost complex structures `J_t` and
slope `δ`, the zeroth-order part of `D_u - c(s)` is that of `∂s + J_t (∂t - (S_t - δ J_t))`,
`S_t = dX_{H_t}(x(t))`, at `t = z.2`. -/
private theorem floerLinearizationCoeff_sub_smul_eq_of_eventuallyEq (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {c : ℝ → ℝ} {Je : ℝ → V → AlmostComplexStructure V} {He : ℝ → V → ℝ} {xe : ℝ → V}
    (hxe : ∀ t, HasDerivAt xe (ω.hamiltonianVectorField (He t) (xe t)) t) {δ : ℝ} {z : ℝ × ℝ}
    (hJz : J z = Je z.2) (hKs : Ks z = 0) (hKt : Kt z = He z.2)
    (hu : u =ᶠ[𝓝 z] fun w ↦ xe w.2) (hc : c z.1 = δ) :
    ω.floerLinearizationCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
        c z.1 • ContinuousLinearMap.id ℝ V =
      -(Je z.2 (xe z.2)).toLinearMap.toContinuousLinearMap.comp
        (fderiv ℝ (ω.hamiltonianVectorField (He z.2)) (xe z.2) -
          δ • (Je z.2 (xe z.2)).toLinearMap.toContinuousLinearMap) := by
  -- The coefficient only sees the data at `z`, `u z` and `du(z)`, which are stationary.
  have hcoeff : ω.floerLinearizationCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      Ks Kt u z = ω.floerLinearizationCoeff
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ He w.2) (fun w ↦ xe w.2) z := by
    rw [ω.floerLinearizationCoeff_congr_data u
      (J' := fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun w ↦ He w.2) (by simp only [hJz]) hKs hKt]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [floerLinearizationCoeff_apply, floerLinearizationCoeff_apply, hu.fderiv_eq,
      hu.eq_of_nhds]
  -- At the stationary cylinder, the zeroth-order part is `-J_t S_t`.
  have hstat (v : V) : ω.floerLinearizationCoeff
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ He w.2)
        (fun w ↦ xe w.2) z v =
      -Je z.2 (xe z.2) (fderiv ℝ (ω.hamiltonianVectorField (He z.2)) (xe z.2) v) := by
    have h := congrArg (fun M ↦ M z (v, 0, 0)) (ω.floerJetCoeff_eq_stationaryJetCoeff Je He hxe)
    simpa [floerJetCoeff_apply, Floer.stationaryJetCoeff_apply] using h
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [hcoeff, sub_apply, hstat, hc]
  simp only [smul_apply, id_apply, comp_sub, comp_smulₛₗ, RingHom.id_apply, neg_sub, sub_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.apply_apply, smul_neg]
  abel

end Point

section FramePoint

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The operator in the frame at a stationary point.** At a point where the Floer data, the map,
the weight slope and the frame `Φ` are those of the stationary cylinder over an orbit `x` of an end
Hamiltonian `H`, with structures `J_t`, slope `δ` and a loop of frames `Φ_t` carrying `i` to
`J_t(x(t))`, the operator `D_u - c(s)` read in the frame `Φ` has the coefficient field of the
stationary cylinder operator `∂s + i (∂t - T_t)`, where `T` is `S_t - δ J_t(x(t))` read in the loop
of frames, `S_t = dX_{H_t}(x(t))`. -/
private theorem firstOrderJetCoeff_frame_eq_stationaryJetCoeff (ω : SymplecticForm F)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {u : ℝ × ℝ → F}
    {c : ℝ → ℝ} {Φ : ℝ × ℝ → F →L[ℝ] F} {Je : ℝ → F → AlmostComplexStructure F}
    {He : ℝ → F → ℝ} {xe : ℝ → F}
    (hxe : ∀ t, HasDerivAt xe (ω.hamiltonianVectorField (He t) (xe t)) t)
    {Φe : ℝ → F →L[ℝ] F} (hΦei : ∀ t, (Φe t).IsInvertible)
    (hΦeJ : ∀ t v, Je t (xe t) (Φe t v) = Φe t (Complex.I • v)) {δ : ℝ} {z : ℝ × ℝ}
    (hJz : J z = Je z.2) (hKs : Ks z = 0) (hKt : Kt z = He z.2)
    (hu : u =ᶠ[𝓝 z] fun w ↦ xe w.2) (hc : c z.1 = δ) (hΦ : Φ =ᶠ[𝓝 z] fun w ↦ Φe w.2) :
    firstOrderJetCoeff ((Φ z).inverse.comp
        ((J z (u z)).toLinearMap.toContinuousLinearMap.comp (Φ z)))
      ((Φ z).inverse.comp ((ω.floerLinearizationCoeff
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
          c z.1 • ContinuousLinearMap.id ℝ F).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
        (J z (u z)).toLinearMap.toContinuousLinearMap.comp (fderiv ℝ Φ z (0, 1)))) =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (trivializedCoeff Φe fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (He t)) (xe t) -
          δ • (Je t (xe t)).toLinearMap.toContinuousLinearMap) z := by
  have hJu : J z (u z) = Je z.2 (xe z.2) := by rw [hJz, hu.eq_of_nhds]
  rw [ω.floerLinearizationCoeff_sub_smul_eq_of_eventuallyEq hxe hJz hKs hKt hu hc, hJu,
    hΦ.fderiv_eq, hΦ.eq_of_nhds, Floer.stationaryJetCoeff_eq_firstOrderJetCoeff]
  exact firstOrderJetCoeff_frame_loop_eq
    (J := fun t ↦ (Je t (xe t)).toLinearMap.toContinuousLinearMap)
    (J₀ := fun _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
    (S := fun w ↦ fderiv ℝ (ω.hamiltonianVectorField (He w.2)) (xe w.2) -
      δ • (Je w.2 (xe w.2)).toLinearMap.toContinuousLinearMap) hΦei
    (fun t ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [hΦeJ, AlmostComplexStructure.ofComplexModule_apply]) z

end FramePoint

section Core

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Unitary frames in a complex inner product space.** When `ω = Im ⟪·, ·⟫`, every
`ω`-compatible structure `J` has a frame `G J`, invertible, symplectic from `Im ⟪·, ·⟫` to `ω` and
carrying `i` to `J`, which depends `C²` on `J` along `C²` families of structures parametrized by
the cylinder or by `ℝ × F` (`TauCeti.SymplecticForm.unitaryFrame` for the inner product
`Re ⟪·, ·⟫`). -/
private theorem exists_unitaryFrame (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) :
    ∃ G : AlmostComplexStructure F → F →L[ℝ] F,
      (∀ {K : ℝ × ℝ → AlmostComplexStructure F},
        (ContDiff ℝ 2 fun z ↦ (K z).toLinearMap.toContinuousLinearMap) →
          (∀ z, ω.Compatible (K z)) → ContDiff ℝ 2 fun z ↦ G (K z)) ∧
      (∀ {K : ℝ × F → AlmostComplexStructure F},
        (ContDiff ℝ 2 fun q ↦ (K q).toLinearMap.toContinuousLinearMap) →
          (∀ q, ω.Compatible (K q)) → ContDiff ℝ 2 fun q ↦ G (K q)) ∧
      ∀ J, ω.Compatible J → (G J).IsInvertible ∧ (∀ v, J (G J v) = G J (Complex.I • v)) ∧
        ∀ v w, ω (G J v) (G J w) = (inner ℂ v w).im := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hg (v w : F) : ω v (AlmostComplexStructure.ofComplexModule F w) = inner ℝ v w :=
    ω.apply_ofComplexModule_eq_inner hω v w
  refine ⟨ω.unitaryFrame, fun hK hKc ↦ hK.unitaryFrame hKc, fun hK hKc ↦ hK.unitaryFrame hKc,
    fun J hJ ↦ ⟨hJ.isInvertible_unitaryFrame, fun v ↦ ?_, fun v w ↦ ?_⟩⟩
  · rw [hJ.apply_unitaryFrame hg, AlmostComplexStructure.ofComplexModule_apply]
  · rw [hJ.apply_unitaryFrame_unitaryFrame hg, hω]

/-- **Fredholm operators read in a unitary frame.** Let `Φ` be a `C²` frame on the cylinder of
period one in `t`, bounded with its derivative and its inverses, carrying `i` to the coefficients
`A(z)` of `∂t` in `∂s + A ∂t + C`. If, read in the frame, the operator tends on the strip to the
stationary cylinder operator `∂s + i (∂t - T±_t)` as `s → ±∞`, with models invertible on
`W^{1,p}`, `1 ≤ p < ∞`, then `∂s + A ∂t + C` is Fredholm on `W^{1,p}`: read in the frame, its
principal part is `∂s + i ∂t`, that of its models, so the parametrix of the cylinder applies. -/
private theorem isFredholm_jetOperator_firstOrderJetCoeff_of_frame {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) {Φ : ℝ × ℝ → F →L[ℝ] F}
    (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t)) (hΦi : ∀ z, (Φ z).IsInvertible)
    {B B' D : ℝ} (hB : ∀ z, ‖Φ z‖ ≤ B) (hB' : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
    (hD : ∀ z, ‖(Φ z).inverse‖ ≤ D) {A C : ℝ × ℝ → F →L[ℝ] F}
    (hAC : MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ stripMeasure)
    (hAΦ : ∀ z v, A z (Φ z v) = Φ z (Complex.I • v)) {Tm Tp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hDm : ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ Tm t)).comp
        (W1p F p).subtypeL).IsInvertible)
    (hDp : ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ Tp t)).comp
        (W1p F p).subtypeL).IsInvertible)
    (hm : ∀ ε > 0, ∃ R, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → z.1 < -R →
      ‖firstOrderJetCoeff ((Φ z).inverse.comp ((A z).comp (Φ z)))
        ((Φ z).inverse.comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1)))) -
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ Tm t) z‖ ≤ ε)
    (hp : ∀ ε > 0, ∃ R, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → R < z.1 →
      ‖firstOrderJetCoeff ((Φ z).inverse.comp ((A z).comp (Φ z)))
        ((Φ z).inverse.comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1)))) -
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ Tp t) z‖ ≤ ε) :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
      (W1p F p).subtypeL).IsFredholm := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hΨ : ContDiff ℝ 2 fun z ↦ (Φ z).inverse := hΦ.clm_inverse hΦi
  rw [← isFredholm_jetOperator_firstOrderJetCoeff_frame_iff hΦ hΦp hB hB' hΨ hD
    (fun z ↦ (hΦi z).inverse_comp_self) (fun z ↦ (hΦi z).self_comp_inverse) hAC]
  -- The operator in the frame has bounded coefficients.
  have hΨL : MemLp (fun z ↦ (Φ z).inverse) ∞ stripMeasure :=
    memLp_top_of_bound hΨ.continuous.aestronglyMeasurable D (ae_of_all _ hD)
  have hM' := (hΨL.clm_comp ∞ hAC).clm_comp ∞
    (StripSobolev.memLp_frameJetCoeff (hΦ.of_le one_le_two) hB hB')
  rw [funext fun z ↦ StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff (Φ := Φ)
    (Ψ := fun z ↦ (Φ z).inverse) (A := A) (C := C) (z := z) (hΦi z).inverse_comp_self] at hM'
  -- Its principal part is `∂s + i ∂t`, that of the models.
  have hprin (z : ℝ × ℝ) (a b : F) {T : ℝ → F →L[ℝ] F} : firstOrderJetCoeff
      ((Φ z).inverse.comp ((A z).comp (Φ z))) ((Φ z).inverse.comp ((C z).comp (Φ z) +
        fderiv ℝ Φ z (1, 0) + (A z).comp (fderiv ℝ Φ z (0, 1)))) (0, a, b) =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) T z
        (0, a, b) := by
    simp [Floer.stationaryJetCoeff_apply, hAΦ, AlmostComplexStructure.ofComplexModule_apply,
      (hΦi z).inverse_apply_self]
  -- Almost every point of the strip measure lies in the strip `ℝ × [0, 1]`.
  have hstrip : ∀ᵐ z ∂stripMeasure, z.2 ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun _ hz ↦ hz.2
  exact isFredholm_jetOperator_comp_subtypeL_of_isInvertible hpt
    (Mneg := Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      fun t : ℝ ↦ Tm t)
    (Mpos := Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      fun t : ℝ ↦ Tp t) hM'
    (Floer.memLp_stationaryJetCoeff continuous_const ((map_continuous Tm).comp
      (AddCircle.continuous_mk' 1)))
    (Floer.memLp_stationaryJetCoeff continuous_const ((map_continuous Tp).comp
      (AddCircle.continuous_mk' 1))) hDm hDp (.of_forall fun z a b ↦ hprin z a b)
    (.of_forall fun z a b ↦ hprin z a b)
    (fun ε hε ↦ (hm ε hε).imp fun _ hR ↦ hstrip.mono fun z hz ↦ hR z hz)
    (fun ε hε ↦ (hp ε hε).imp fun _ hR ↦ hstrip.mono fun z hz ↦ hR z hz)

/-- **The weighted operator at a map that is stationary near the ends is Fredholm.** For `C²`
Floer data `(J, K_s, K_t)` of period one in `t`, cylindrical near the ends, and a `C²` map `u` of
period one in `t` which equals the orbit `x₋` for `s ≤ -R` and the orbit `x₊` for `s ≥ R`, read
`D_u - c(s)` in the unitary frames `Φ(z)` of the structures `J(z, u z)`. The result has principal
part `∂s + i ∂t` and, for `|s| > R`, is the stationary cylinder operator of the end, read in the
loop of frames there, which is invertible; the parametrix of the cylinder makes it Fredholm. -/
private theorem isFredholm_floerWeightedSobolevOperator_of_eq_comp_snd (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJc : ∀ z y, ω.Compatible (J z y))
    (hu : ContDiff ℝ 2 u) (hup : ∀ s t, u (s, t + 1) = u (s, t)) {c : ℝ → ℝ} {δm δp : ℝ}
    (hcm : ∀ s ≤ -R, c s = δm) (hcp : ∀ s, R ≤ s → c s = δp)
    (hM : MemLp (fun z ↦ ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      Ks Kt u z - c z.1 • fst ℝ F (F × F)) ∞ stripMeasure)
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxmper : Periodic xm 1) (hum : ∀ s ≤ -R, ∀ t, u (s, t) = xm t)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1) (hup' : ∀ s, R ≤ s → ∀ t, u (s, t) = xp t)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) :
    (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u
      c).IsFredholm := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- The unitary frames `Φ z = G (J(z, u z))` of the structures `J(z, u z)`, with inverses `Ψ z`.
  obtain ⟨G, hGs, -, hG⟩ := exists_unitaryFrame ω hω
  set Φ : ℝ × ℝ → F →L[ℝ] F := fun z ↦ G (J z (u z))
  have hΦ : ContDiff ℝ 2 Φ := hGs (hJ.comp (contDiff_id.prodMk hu)) fun z ↦ hJc z (u z)
  have hΦi (z : ℝ × ℝ) : (Φ z).IsInvertible := (hG _ (hJc z (u z))).1
  have hΦJ (z : ℝ × ℝ) (v : F) : J z (u z) (Φ z v) = Φ z (Complex.I • v) :=
    (hG _ (hJc z (u z))).2.1 v
  have hΦω (z : ℝ × ℝ) (v w : F) : ω (Φ z v) (Φ z w) = (inner ℂ v w).im :=
    (hG _ (hJc z (u z))).2.2 v w
  have hΦp (s t : ℝ) : Φ (s, t + 1) = Φ (s, t) := by simp only [Φ, hJper, hup]
  -- Far out on the ends the frames are the loops `Φ (∓R, t)`, so they are bounded.
  have hΦm (s : ℝ) (hs : s ≤ -R) (t : ℝ) : Φ (s, t) = Φ (-R, t) := by
    simp only [Φ, hcyl.almostComplex_eq_of_le_neg (s, t) hs,
      hcyl.almostComplex_eq_of_le_neg (-R, t) le_rfl, hum s hs, hum (-R) le_rfl]
  have hΦp' (s : ℝ) (hs : R ≤ s) (t : ℝ) : Φ (s, t) = Φ (R, t) := by
    simp only [Φ, hcyl.almostComplex_eq_of_le (s, t) hs, hcyl.almostComplex_eq_of_le (R, t) le_rfl,
      hup' s hs, hup' R le_rfl]
  obtain ⟨B, B', D, hB, hB', hD⟩ := exists_forall_norm_le_of_eq_comp_snd (hΦ.of_le one_le_two)
    hΦi hΦp hΦm hΦp'
  -- The structures of the ends along the orbits, read through the cylinder data at `s = ∓R`.
  have hJm (t : ℝ) : Jm t = J (-R, t) := (hcyl.almostComplex_eq_of_le_neg (-R, t) le_rfl).symm
  have hJp (t : ℝ) : Jp t = J (R, t) := (hcyl.almostComplex_eq_of_le (R, t) le_rfl).symm
  have hΦJm (t : ℝ) (v : F) : Jm t (xm t) (Φ (-R, t) v) = Φ (-R, t) (Complex.I • v) := by
    simpa only [hJm, hum (-R) le_rfl] using hΦJ (-R, t) v
  have hΦJp (t : ℝ) (v : F) : Jp t (xp t) (Φ (R, t) v) = Φ (R, t) (Complex.I • v) := by
    simpa only [hJp, hup' R le_rfl] using hΦJ (R, t) v
  -- The end models: the stationary operators of the ends, read in the loops of frames at `s = ∓R`.
  obtain ⟨Tm, hTm, hDm⟩ := exists_loop_isInvertible_jetOperator_stationaryJetCoeff ω hHm hHmper hxm
    hxmper (Je := fun t ↦ Jm t (xm t)) (Φ := fun t ↦ Φ (-R, t))
    (hΦ.comp (contDiff_const.prodMk contDiff_id)) (fun t ↦ hΦp (-R) t) (fun t ↦ hΦi _)
    (fun t ↦ hΦω _) hΦJm (fun t ↦ by simp only [hJm, hJper, hxmper t]) hdetm le_rfl
    ENNReal.ofNat_ne_top
  obtain ⟨Tp, hTp, hDp⟩ := exists_loop_isInvertible_jetOperator_stationaryJetCoeff ω hHp hHpper hxp
    hxpper (Je := fun t ↦ Jp t (xp t)) (Φ := fun t ↦ Φ (R, t))
    (hΦ.comp (contDiff_const.prodMk contDiff_id)) (fun t ↦ hΦp R t) (fun t ↦ hΦi _)
    (fun t ↦ hΦω _) hΦJp (fun t ↦ by simp only [hJp, hJper, hxpper t]) hdetp le_rfl
    ENNReal.ofNat_ne_top
  -- Read `D_u - c(s) = ∂s + A ∂t + C` in the frames `Φ`; far out it is the end model.
  have hfo := funext fun z ↦ floerJetCoeff_sub_smul_fst_eq_firstOrderJetCoeff ω
    (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u (c z.1) z
  rw [floerWeightedSobolevOperator_def, hfo]
  rw [hfo] at hM
  -- Far out the operator in the frame is the model, so it is within every `ε` of it.
  have hle {N N' : F × F × F →L[ℝ] F} (h : N = N') {ε : ℝ} (hε : 0 < ε) : ‖N - N'‖ ≤ ε :=
    h ▸ (sub_self N ▸ norm_zero (E := F × F × F →L[ℝ] F)).trans_le hε.le
  refine isFredholm_jetOperator_firstOrderJetCoeff_of_frame ENNReal.ofNat_ne_top hΦ hΦp hΦi hB hB'
    hD hM hΦJ hDm hDp (fun ε hε ↦ ⟨R, fun z _ hz ↦ hle ?_ hε⟩)
    (fun ε hε ↦ ⟨R, fun z _ hz ↦ hle ?_ hε⟩)
  · rw [firstOrderJetCoeff_frame_eq_stationaryJetCoeff ω hxm (Φe := fun t ↦ Φ (-R, t))
      (fun t ↦ hΦi _) hΦJm (hcyl.almostComplex_eq_of_le_neg z hz.le)
      (hcyl.hamiltonianS_eq_zero z fun h ↦ (lt_irrefl _ (hz.trans h.1)))
      (hcyl.hamiltonianT_eq_of_le_neg z hz.le) (eventuallyEq_comp_snd_of_lt hum hz)
      (hcm z.1 hz.le) (eventuallyEq_comp_snd_of_lt hΦm hz), ← hTm]
  · rw [firstOrderJetCoeff_frame_eq_stationaryJetCoeff ω hxp (Φe := fun t ↦ Φ (R, t))
      (fun t ↦ hΦi _) hΦJp (hcyl.almostComplex_eq_of_le z hz.le)
      (hcyl.hamiltonianS_eq_zero z fun h ↦ (lt_irrefl _ (h.2.trans hz)))
      (hcyl.hamiltonianT_eq_of_le z hz.le) (eventuallyEq_comp_snd_of_gt hup' hz)
      (hcp z.1 hz.le) (eventuallyEq_comp_snd_of_gt hΦp' hz), ← hTp]

end Core

section Compatible

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The weighted linearized Floer operator on the cylinder is Fredholm for every compatible
almost complex structure.** Let `F` be a finite-dimensional complex inner product space whose
symplectic form `ω` is `Im ⟪·, ·⟫`, and let the Floer data `(J, K_s, K_t)`, of class `C²` and with
`J` of period one in `t` and compatible with `ω`, be cylindrical near the ends: equal to
`(J₋_t, 0, H₋_t)` for `s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`. Let `H±` be one-periodic,
jointly `C³` Hamiltonians with one-periodic orbits `x±`, and let the slope `c` of the weight be
continuous and equal to `δ₋` for `s ≤ -R` and to `δ₊` for `s ≥ R`, where the shifted fields
`dX_{H±_t}(x±(t)) - δ± J±_t(x±(t))` have nondegenerate return maps: `δ±` is not an eigenvalue of
the asymptotic operator at `x±`. If `u` is a `C¹` map whose loops converge uniformly to `x₋` at
`-∞` and to `x₊` at `+∞`, with slice defects `∂t u - X_{H±_t}(u)` tending uniformly to zero there,
then the realization `D_u - c(s) : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer
operator conjugated by the weight `e^{κ(s)}`, `κ' = c`, is Fredholm. -/
theorem isFredholm_floerWeightedSobolevOperator_of_cylindrical_of_compatible
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hKs : ContDiff ℝ 2 (uncurry Ks))
    (hKt : ContDiff ℝ 2 (uncurry Kt)) (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp)
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxmper : Periodic xm 1)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u
      c).IsFredholm := by
  have hJ₁ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap :=
    hJ.of_le one_le_two
  -- A `C²` map `u'`, equal to the orbit `x₋` for `s ≤ -a` and to the orbit `x₊` for `s ≥ a`.
  set a : ℝ := |R| + 1
  have hRa : R ≤ a := by linarith [le_abs_self R]
  obtain ⟨u', hu', hu'per, hu'm, hu'p⟩ := exists_contDiff_eq_comp_snd
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHm.of_le (by norm_num)) hxm)
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHp.of_le (by norm_num)) hxp)
    hxmper hxpper (by positivity : 0 < a)
  obtain ⟨hu'xm, hδ'm⟩ := tendstoUniformlyOn_and_sliceDefect_of_eventuallyEq ω hxm
    (eventually_atBot.2 ⟨-a - 1, fun s hs t ↦ eventuallyEq_comp_snd_of_lt hu'm
      (by simp only; linarith)⟩)
  obtain ⟨hu'xp, hδ'p⟩ := tendstoUniformlyOn_and_sliceDefect_of_eventuallyEq ω hxp
    (eventually_atTop.2 ⟨a + 1, fun s hs t ↦ eventuallyEq_comp_snd_of_gt hu'p
      (by simp only; linarith)⟩)
  -- The Fredholm property depends only on the asymptotics of the map, so it suffices to prove it
  -- for `u'`.
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  rw [ω.isFredholm_floerWeightedSobolevOperator_iff_of_cylindrical hcyl hJ₁ hKs hKt hJc hu
    (hu'.of_le one_le_two) hc hcm hcp hxm hdetm huxm hδm hu'xm hδ'm hxp hdetp huxp hδp hu'xp hδ'p]
  -- The structures of the ends are `C¹`, as values of `J` at `s = ∓R`.
  have hJe₁ {Je : ℝ → F → AlmostComplexStructure F} (b : ℝ) (hb : ∀ t, J (b, t) = Je t) :
      ContDiff ℝ 1 fun p : ℝ × F ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap := by
    have heq : (fun p : ℝ × F ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) =
        (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) ∘
          fun p : ℝ × F ↦ ((b, p.1), p.2) := funext fun p ↦ by simp [hb]
    rw [heq]
    exact hJ₁.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hcyl' := Floer.isCylindricalNearEnds_of_contDiff (hcyl.mono hRa) hJ₁ hKs hKt u'
  have hcm' (s : ℝ) (hs : s ≤ -a) : c s = δm := hcm s (by linarith)
  have hcp' (s : ℝ) (hs : a ≤ s) : c s = δp := hcp s (by linarith)
  exact isFredholm_floerWeightedSobolevOperator_of_eq_comp_snd ω hω hcyl' hJ hJper hJc hu' hu'per
    hcm' hcp' (ω.memLp_floerJetCoeff_sub_smul_fst_of_cylindrical hcyl' (hu'.of_le one_le_two)
      (hHm.of_le (by norm_num)) (hJe₁ (-R) fun t ↦ hcyl.almostComplex_eq_of_le_neg (-R, t) le_rfl)
      hu'xm hδ'm (hHp.of_le (by norm_num))
      (hJe₁ R fun t ↦ hcyl.almostComplex_eq_of_le (R, t) le_rfl) hu'xp hδ'p hc hcm' hcp')
    hHm hHmper hxm hxmper hu'm hdetm hHp hHpper hxp hxpper hu'p hdetp

end Compatible

section Lp

/-! ### `W^{1,p}` along maps converging in `C¹` -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Along an end, a function on the cylinder which is eventually a continuous function `P` of `t`
and of a quantity `w (s, t)` converging uniformly on `[0, 1]` converges uniformly on `[0, 1]`. -/
private theorem tendstoUniformlyOn_of_eventually_eq_comp {E X : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {f : ℝ × ℝ → E}
    {P : ℝ × X → E} (hP : Continuous P) {w : ℝ × ℝ → X} {w₀ : ℝ → X}
    (hw₀ : ContinuousOn w₀ (Icc 0 1)) {l : Filter ℝ}
    (hw : TendstoUniformlyOn (fun s t ↦ w (s, t)) w₀ l (Icc 0 1))
    (hf : ∀ᶠ s in l, ∀ t, f (s, t) = P (t, w (s, t))) :
    TendstoUniformlyOn (fun s t ↦ f (s, t)) (fun t ↦ P (t, w₀ t)) l (Icc 0 1) :=
  (isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous hP hw₀ hw).congr
    (hf.mono fun _ hs t _ ↦ (hs t).symm)

omit [FiniteDimensional ℂ F] in
/-- Over an open set `U` of values of `s` on which the almost complex structures are those of an
end, `J(z, ·) = J_e(t, ·)`, the frame `G(J(z, v z))` along a map `v` differentiable at `z` is
`κ(t, v z)` for `κ(t, y) = G(J_e(t, y))`, and its derivatives in `s` and in `t` are those of `κ` in
the directions `(0, ∂s v)` and `(1, ∂t v)`. -/
private theorem frame_eq_and_fderiv_frame_eq {G : AlmostComplexStructure F → F →L[ℝ] F}
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
    {U : Set ℝ} (hU : IsOpen U) (hJU : ∀ z : ℝ × ℝ, z.1 ∈ U → J z = Je z.2)
    (hκ : Differentiable ℝ fun q : ℝ × F ↦ G (Je q.1 q.2)) {v : ℝ × ℝ → F} {z : ℝ × ℝ}
    (hz : z.1 ∈ U) (hv : DifferentiableAt ℝ v z) :
    G (J z (v z)) = G (Je z.2 (v z)) ∧
      fderiv ℝ (fun w ↦ G (J w (v w))) z (1, 0) =
        fderiv ℝ (fun q : ℝ × F ↦ G (Je q.1 q.2)) (z.2, v z) (0, fderiv ℝ v z (1, 0)) ∧
      fderiv ℝ (fun w ↦ G (J w (v w))) z (0, 1) =
        fderiv ℝ (fun q : ℝ × F ↦ G (Je q.1 q.2)) (z.2, v z) (1, fderiv ℝ v z (0, 1)) := by
  have hev : (fun w ↦ G (J w (v w))) =ᶠ[𝓝 z] fun w ↦ G (Je w.2 (v w)) := by
    filter_upwards [(hU.preimage continuous_fst).mem_nhds hz] with w hw
    rw [hJU w hw]
  have hd : HasFDerivAt (fun w ↦ G (Je w.2 (v w)))
      ((fderiv ℝ (fun q : ℝ × F ↦ G (Je q.1 q.2)) (z.2, v z)).comp
        ((snd ℝ ℝ ℝ).prod (fderiv ℝ v z))) z :=
    (hκ _).hasFDerivAt.comp (f := fun w : ℝ × ℝ ↦ (w.2, v w)) z
      (hasFDerivAt_snd.prodMk hv.hasFDerivAt)
  refine ⟨hev.eq_of_nhds, ?_, ?_⟩ <;> rw [hev.fderiv_eq, hd.fderiv] <;> simp

/-- **The linearized operator in unitary frames over an end.** Let `G` be the unitary frames of
`exists_unitaryFrame`, and let `U` be an open set of values of `s` over which the almost complex
structures are those `J_e` of an end and the coefficient field of `D_v` is a continuous function
`g` of the value and the slice velocity at the point `(c, t)`. Then the operator `D_v` read in the
frames `G(J(z, v z))`, and these frames with their inverses and their derivatives in `s` and `t`,
are continuous functions of `t`, `v z`, `∂s v z` and `∂t v z`, the same for every map `v`
differentiable at `z`. -/
private theorem exists_continuous_frame_eq (ω : SymplecticForm F)
    {G : AlmostComplexStructure F → F →L[ℝ] F}
    (hGs : ∀ {K : ℝ × F → AlmostComplexStructure F},
      (ContDiff ℝ 2 fun q ↦ (K q).toLinearMap.toContinuousLinearMap) →
        (∀ q, ω.Compatible (K q)) → ContDiff ℝ 2 fun q ↦ G (K q))
    (hGi : ∀ J, ω.Compatible J → (G J).IsInvertible)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Je : ℝ → F → AlmostComplexStructure F} {U : Set ℝ} (hU : IsOpen U)
    (hJU : ∀ z : ℝ × ℝ, z.1 ∈ U → J z = Je z.2)
    (hJe : ContDiff ℝ 2 fun q : ℝ × F ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ t y, ω.Compatible (Je t y))
    {g : (ℝ × ℝ) × F × F → F × F × F →L[ℝ] F} (hg : Continuous g) {c : ℝ}
    (hgU : ∀ (v : ℝ × ℝ → F) (z : ℝ × ℝ), z.1 ∈ U →
      ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v z =
        g ((c, z.2), v z, fderiv ℝ v z (0, 1))) :
    ∃ Ξ : ℝ × F × F × F → F × F × F →L[ℝ] F, Continuous Ξ ∧
    ∃ P : ℝ × F × F × F → (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F), Continuous P ∧
      ∀ (v : ℝ × ℝ → F) (z : ℝ × ℝ), z.1 ∈ U → DifferentiableAt ℝ v z →
        ((G (J z (v z))).inverse.comp
            (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v z)).comp
          (frameJetCoeff (fun w ↦ G (J w (v w))) z) =
          Ξ (z.2, v z, fderiv ℝ v z (1, 0), fderiv ℝ v z (0, 1)) ∧
        (G (J z (v z)), (G (J z (v z))).inverse, fderiv ℝ (fun w ↦ G (J w (v w))) z (1, 0),
          fderiv ℝ (fun w ↦ G (J w (v w))) z (0, 1)) =
          P (z.2, v z, fderiv ℝ v z (1, 0), fderiv ℝ v z (0, 1)) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- The frames along the end data, `κ (t, y) = G (J_e(t, y))`, their inverses and derivatives.
  set κ : ℝ × F → F →L[ℝ] F := fun q ↦ G (Je q.1 q.2)
  have hκ : ContDiff ℝ 2 κ := hGs hJe fun q ↦ hJec q.1 q.2
  have hκinv : ContDiff ℝ 2 fun q ↦ (κ q).inverse :=
    hκ.clm_inverse fun q ↦ hGi _ (hJec q.1 q.2)
  have hdκ : Continuous (fderiv ℝ κ) := hκ.continuous_fderiv (by norm_num)
  set P₁ : ℝ × F × F × F → F →L[ℝ] F := fun q ↦ fderiv ℝ κ (q.1, q.2.1) (0, q.2.2.1)
  set P₂ : ℝ × F × F × F → F →L[ℝ] F := fun q ↦ fderiv ℝ κ (q.1, q.2.1) (1, q.2.2.2)
  have hπ : Continuous fun q : ℝ × F × F × F ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hP₁ : Continuous P₁ :=
    (hdκ.comp hπ).clm_apply (continuous_const.prodMk continuous_snd.snd.fst)
  have hP₂ : Continuous P₂ :=
    (hdκ.comp hπ).clm_apply (continuous_const.prodMk continuous_snd.snd.snd)
  have hκq := hκ.continuous.comp hπ
  -- The operator read in the frames: `Ψ ∘ g ∘` the change of frame by `κ`, `P₁` and `P₂`.
  refine ⟨fun q ↦ ((κ (q.1, q.2.1)).inverse.comp (g ((c, q.1), q.2.1, q.2.2.2))).comp
      ((κ (q.1, q.2.1)).prodMap ((κ (q.1, q.2.1)).prodMap (κ (q.1, q.2.1))) +
        (inr ℝ F (F × F)).comp (((P₁ q).prod (P₂ q)).comp (fst ℝ F (F × F)))),
    ((hκinv.continuous.comp hπ).clm_comp (hg.comp ((continuous_const.prodMk continuous_fst).prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd.snd)))).clm_comp
      (((hκq.prod_mapL ℝ) (hκq.prod_mapL ℝ hκq)).add (continuous_const.clm_comp
        (((ContinuousLinearMap.prodL ℝ).continuous.comp (hP₁.prodMk hP₂)).clm_comp
          continuous_const))),
    fun q ↦ (κ (q.1, q.2.1), (κ (q.1, q.2.1)).inverse, P₁ q, P₂ q),
    hκq.prodMk ((hκinv.continuous.comp hπ).prodMk (hP₁.prodMk hP₂)), fun v z hz hv ↦ ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ :=
    frame_eq_and_fderiv_frame_eq hU hJU (hκ.differentiable (by norm_num)) hz hv
  refine ⟨ContinuousLinearMap.ext fun a ↦ ?_, by simp only [h₀, h₁, h₂, κ, P₁, P₂]⟩
  simp only [ContinuousLinearMap.comp_apply, StripSobolev.frameJetCoeff_apply, h₀, h₁, h₂,
    hgU v z hz, add_apply, κ, P₁, P₂]
  congr 2
  obtain ⟨a₁, a₂, a₃⟩ := a
  simp

/-- **The model of an end.** Over an open set `U` of values of `s` on which the Floer data are
the data `(J_e, 0, H_e)` of an end, the stationary cylinder operator `∂s + i (∂t - T_t)` of a
nondegenerate orbit `x` of `H_e`, read in the loop of unitary frames `G(J_e(t, x(t)))` along it, is
invertible on `W^{1,p}`, `2 ≤ p < ∞`, and it is the operator `D_x` of the stationary map `x(t)`
read in the frames `G(J(z, x(t)))`. -/
private theorem exists_isInvertible_and_stationaryJetCoeff_eq_frame (ω : SymplecticForm F)
    {G : AlmostComplexStructure F → F →L[ℝ] F}
    (hGs : ∀ {K : ℝ × F → AlmostComplexStructure F},
      (ContDiff ℝ 2 fun q ↦ (K q).toLinearMap.toContinuousLinearMap) →
        (∀ q, ω.Compatible (K q)) → ContDiff ℝ 2 fun q ↦ G (K q))
    (hG : ∀ J, ω.Compatible J → (G J).IsInvertible ∧ (∀ v, J (G J v) = G J (Complex.I • v)) ∧
      ∀ v w, ω (G J v) (G J w) = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Je : ℝ → F → AlmostComplexStructure F} {He : ℝ → F → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hJU : ∀ z : ℝ × ℝ, z.1 ∈ U → J z = Je z.2 ∧ Ks z = 0 ∧ Kt z = He z.2)
    (hJe : ContDiff ℝ 2 fun q : ℝ × F ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ t y, ω.Compatible (Je t y)) (hJep : Periodic Je 1)
    (hHe : ContDiff ℝ 3 (uncurry He)) (hHep : Periodic He 1) {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t) (hxp : Periodic x 1)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (He t)) (x t) -
        (0 : ℝ) • (Je t (x t)).toLinearMap.toContinuousLinearMap) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) ≠ 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
          (W1p F p).subtypeL).IsInvertible ∧
      ∀ z : ℝ × ℝ, z.1 ∈ U →
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ T t) z =
        ((G (J z (x z.2))).inverse.comp
            (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
              (fun w ↦ x w.2) z)).comp (frameJetCoeff (fun w ↦ G (J w (x w.2))) z) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  set Φe : ℝ → F →L[ℝ] F := fun t ↦ G (Je t (x t))
  have hx₂ : ContDiff ℝ 2 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHe.of_le (by norm_num)) hx
  have hΦe : ContDiff ℝ 2 Φe :=
    (hGs hJe fun q ↦ hJec q.1 q.2).comp (f := fun t ↦ (t, x t)) (contDiff_id.prodMk hx₂)
  obtain ⟨T, hT, hDT⟩ := exists_loop_isInvertible_jetOperator_stationaryJetCoeff ω hHe hHep hx hxp
    (Je := fun t ↦ Je t (x t)) hΦe (fun t ↦ by simp only [Φe, hxp t, hJep t])
    (fun t ↦ (hG _ (hJec t (x t))).1) (fun t ↦ (hG _ (hJec t (x t))).2.2)
    (fun t ↦ (hG _ (hJec t (x t))).2.1) (fun t ↦ by simp only [hJep t, hxp t]) hdet hp hpt
  refine ⟨T, hDT, fun z hz ↦ ?_⟩
  obtain ⟨hJz, hKs, hKt⟩ := hJU z hz
  have hΦev : (fun w ↦ G (J w (x w.2))) =ᶠ[𝓝 z] fun w ↦ Φe w.2 := by
    filter_upwards [(hU.preimage continuous_fst).mem_nhds hz] with w hw
    simp only [Φe, (hJU w hw).1]
  -- The stationary operator is the operator of `x(t)` read in the frames, with weight `0`.
  have hst := firstOrderJetCoeff_frame_eq_stationaryJetCoeff ω (J := J) (Ks := Ks) (Kt := Kt)
    (u := fun w ↦ x w.2) (c := fun _ ↦ (0 : ℝ)) (Φ := fun w ↦ G (J w (x w.2))) hx
    (Φe := Φe) (fun t ↦ (hG _ (hJec t (x t))).1) (fun t ↦ (hG _ (hJec t (x t))).2.1) hJz hKs hKt
    (Eventually.of_forall fun _ ↦ rfl) rfl hΦev
  rw [← hT] at hst
  have hΨΦ : (G (J z (x z.2))).inverse.comp (G (J z (x z.2))) = ContinuousLinearMap.id ℝ F := by
    rw [hJz]
    exact (hG _ (hJec _ _)).1.inverse_comp_self
  have key := StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff
    (Φ := fun w ↦ G (J w (x w.2))) (Ψ := fun w ↦ (G (J w (x w.2))).inverse)
    (A := fun w ↦ (J w (x w.2)).toLinearMap.toContinuousLinearMap)
    (C := fun w ↦ ω.floerLinearizationCoeff
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt (fun w ↦ x w.2) w -
        (0 : ℝ) • ContinuousLinearMap.id ℝ F) (z := z) hΨΦ
  rw [← hst, ← key, ← floerJetCoeff_sub_smul_fst_eq_firstOrderJetCoeff ω
    (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt (fun w ↦ x w.2) 0 z, zero_smul,
    sub_zero]

/-- **The linearized operator in unitary frames near an end.** Let `G` be the unitary frames of
`exists_unitaryFrame`, and let `U` be an open set of values of `s`, eventually reached along the
filter `l` of an end, over which the Floer data are the data `(J_e, 0, H_e)` of the end and their
coefficient field is a continuous function `g` of the value and the slice velocity at the point
`(c, t)`. Let `u` be a `C¹` map whose loops converge uniformly, along `l`, to a nondegenerate
one-periodic orbit `x` of `H_e`, with `∂s u → 0` and slice defect `∂t u - X_{H_e}(u) → 0`. Read in
the unitary frames `Φ(z)` of the structures `J(z, u z)`, the operator `D_u` then converges along
`l`, uniformly on the strip, to the stationary cylinder operator `∂s + i (∂t - T_t)` of the orbit
read in the loop of frames along it, which is invertible on `W^{1,p}`, `2 ≤ p < ∞`; and the frames,
their inverses and their derivatives converge uniformly on the strip. -/
private theorem tendstoUniformlyOn_frame_and_exists_isInvertible (ω : SymplecticForm F)
    {G : AlmostComplexStructure F → F →L[ℝ] F}
    (hGs : ∀ {K : ℝ × F → AlmostComplexStructure F},
      (ContDiff ℝ 2 fun q ↦ (K q).toLinearMap.toContinuousLinearMap) →
        (∀ q, ω.Compatible (K q)) → ContDiff ℝ 2 fun q ↦ G (K q))
    (hG : ∀ J, ω.Compatible J → (G J).IsInvertible ∧ (∀ v, J (G J v) = G J (Complex.I • v)) ∧
      ∀ v w, ω (G J v) (G J w) = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Je : ℝ → F → AlmostComplexStructure F} {He : ℝ → F → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {l : Filter ℝ} (hlU : ∀ᶠ s in l, s ∈ U)
    (hJU : ∀ z : ℝ × ℝ, z.1 ∈ U → J z = Je z.2 ∧ Ks z = 0 ∧ Kt z = He z.2)
    (hJe : ContDiff ℝ 2 fun q : ℝ × F ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ t y, ω.Compatible (Je t y)) (hJep : Periodic Je 1)
    {g : (ℝ × ℝ) × F × F → F × F × F →L[ℝ] F} (hg : Continuous g) {c : ℝ}
    (hgU : ∀ (v : ℝ × ℝ → F) (z : ℝ × ℝ), z.1 ∈ U →
      ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v z =
        g ((c, z.2), v z, fderiv ℝ v z (0, 1)))
    (hHe : ContDiff ℝ 3 (uncurry He)) (hHep : Periodic He 1) {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t) (hxp : Periodic x 1)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (He t)) (x t) -
        (0 : ℝ) • (Je t (x t)).toLinearMap.toContinuousLinearMap) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) ≠ 0)
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hus : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (1, 0)) 0 l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (He t)) u (s, t)) 0 l (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (∃ f₀ : ℝ → (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F),
      TendstoUniformlyOn (fun s t ↦ (G (J (s, t) (u (s, t))), (G (J (s, t) (u (s, t)))).inverse,
        fderiv ℝ (fun z ↦ G (J z (u z))) (s, t) (1, 0),
        fderiv ℝ (fun z ↦ G (J z (u z))) (s, t) (0, 1))) f₀ l (Icc 0 1)) ∧
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
          (W1p F p).subtypeL).IsInvertible ∧
      ∀ ε > 0, ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖((G (J (s, t) (u (s, t)))).inverse.comp
            (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u
              (s, t))).comp (frameJetCoeff (fun z ↦ G (J z (u z))) (s, t)) -
          Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
            (fun t : ℝ ↦ T t) (s, t)‖ ≤ ε := by
  obtain ⟨Ξ, hΞ, P, hP, heq⟩ := exists_continuous_frame_eq ω hGs (fun J hJ ↦ (hG J hJ).1) hU
    (fun z hz ↦ (hJU z hz).1) hJe hJec hg hgU
  obtain ⟨T, hDT, hmodel⟩ := exists_isInvertible_and_stationaryJetCoeff_eq_frame ω hGs hG hU hJU
    hJe hJec hJep hHe hHep hx hxp hdet hp hpt
  -- Along `u` the value and the two derivatives converge to `(x, 0, x')`.
  have hXc : Continuous (uncurry fun t ↦ ω.hamiltonianVectorField (He t)) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hHe.of_le (by norm_num))).continuous
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hw₀ : Continuous fun t ↦ (x t, (0 : F), ω.hamiltonianVectorField (He t) (x t)) :=
    hxc.prodMk (continuous_const.prodMk (hXc.comp (continuous_id.prodMk hxc)))
  have hw := hux.prodMk_same (hus.prodMk_same
      (tendstoUniformlyOn_fderiv_apply_of_sliceDefect hXc hxc hux hδ))
  have hud (z : ℝ × ℝ) : DifferentiableAt ℝ u z := hu.differentiable one_ne_zero z
  refine ⟨⟨_, tendstoUniformlyOn_of_eventually_eq_comp hP hw₀.continuousOn hw
    (f := fun z ↦ (G (J z (u z)), (G (J z (u z))).inverse,
      fderiv ℝ (fun z ↦ G (J z (u z))) z (1, 0), fderiv ℝ (fun z ↦ G (J z (u z))) z (0, 1)))
    (w := fun z ↦ (u z, fderiv ℝ u z (1, 0), fderiv ℝ u z (0, 1)))
    (hlU.mono fun s hs t ↦ (heq u (s, t) hs (hud _)).2)⟩, T, hDT, fun ε hε ↦ ?_⟩
  -- The model is `Ξ` at the orbit, its zero `s`-derivative and its velocity `x' = X_{H_e}(x)`.
  have hmodel' (z : ℝ × ℝ) (hz : z.1 ∈ U) :
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ T t) z = Ξ (z.2, x z.2, 0, ω.hamiltonianVectorField (He z.2) (x z.2)) := by
    have hxd : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ x w.2) z :=
      ((hx z.2).differentiableAt).comp z differentiableAt_snd
    rw [hmodel z hz, (heq _ z hz hxd).1, fderiv_comp_snd_apply_mk_zero x z 1,
      ← Function.comp_def x Prod.snd, fderiv_comp_snd]
    simp [(hx z.2).hasFDerivAt.fderiv]
  have hconv := tendstoUniformlyOn_of_eventually_eq_comp hΞ hw₀.continuousOn hw
    (w := fun z ↦ (u z, fderiv ℝ u z (1, 0), fderiv ℝ u z (0, 1)))
    (f := fun z ↦ ((G (J z (u z))).inverse.comp
      (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z)).comp
        (frameJetCoeff (fun z ↦ G (J z (u z))) z))
    (hlU.mono fun s hs t ↦ (heq u (s, t) hs (hud _)).1)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv ε hε, hlU] with s hs hsU t ht
  have h := (hs t ht).le
  rw [dist_comm, dist_eq_norm] at h
  rw [hmodel' (s, t) hsU]
  exact h

/-- `tendstoUniformlyOn_frame_and_exists_isInvertible` at the negative end of Floer data
cylindrical near the ends, over `s < -|R|`. -/
private theorem tendstoUniformlyOn_frame_and_exists_isInvertible_atBot (ω : SymplecticForm F)
    {G : AlmostComplexStructure F → F →L[ℝ] F}
    (hGs : ∀ {K : ℝ × F → AlmostComplexStructure F},
      (ContDiff ℝ 2 fun q ↦ (K q).toLinearMap.toContinuousLinearMap) →
        (∀ q, ω.Compatible (K q)) → ContDiff ℝ 2 fun q ↦ G (K q))
    (hG : ∀ J, ω.Compatible J → (G J).IsInvertible ∧ (∀ v, J (G J v) = G J (Complex.I • v)) ∧
      ∀ v w, ω (G J v) (G J w) = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hKs : ContDiff ℝ 2 (uncurry Ks))
    (hKt : ContDiff ℝ 2 (uncurry Kt)) (hJc : ∀ z y, ω.Compatible (J z y))
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hu : ContDiff ℝ 1 u) (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (husm : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (1, 0)) 0 atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (∃ f₀ : ℝ → (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F),
      TendstoUniformlyOn (fun s t ↦ (G (J (s, t) (u (s, t))), (G (J (s, t) (u (s, t)))).inverse,
        fderiv ℝ (fun z ↦ G (J z (u z))) (s, t) (1, 0),
        fderiv ℝ (fun z ↦ G (J z (u z))) (s, t) (0, 1))) f₀ atBot (Icc 0 1)) ∧
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
          (W1p F p).subtypeL).IsInvertible ∧
      ∀ ε > 0, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖((G (J (s, t) (u (s, t)))).inverse.comp
            (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u
              (s, t))).comp (frameJetCoeff (fun z ↦ G (J z (u z))) (s, t)) -
          Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
            (fun t : ℝ ↦ T t) (s, t)‖ ≤ ε := by
  obtain ⟨g, hg, hgeq⟩ := ω.exists_continuous_floerJetCoeff_eq hcyl (hJ.of_le one_le_two) hKs hKt
  have hJmR (t : ℝ) : J (-R, t) = Jm t := hcyl.almostComplex_eq_of_le_neg (-R, t) le_rfl
  have hRm (z : ℝ × ℝ) (hz : z ∈ Prod.fst ⁻¹' Iio (-|R|)) : z.1 ≤ -R :=
    hz.out.le.trans (neg_le_neg (le_abs_self R))
  exact tendstoUniformlyOn_frame_and_exists_isInvertible ω hGs hG (U := Iio (-|R|)) isOpen_Iio
    (eventually_lt_atBot _) (fun z hz ↦ ⟨hcyl.almostComplex_eq_of_le_neg z (hRm z hz),
      hcyl.hamiltonianS_eq_zero z fun h ↦ absurd h.1 (not_lt.2 (hRm z hz)),
      hcyl.hamiltonianT_eq_of_le_neg z (hRm z hz)⟩)
    (hcyl.contDiff_endData_neg hJ hKt).1 (fun t y ↦ hJmR t ▸ hJc (-R, t) y)
    (fun t ↦ by rw [← hJmR, ← hJmR, hJper]) hg (c := -|R|)
    (fun v z hz ↦ by rw [hgeq, projIcc_of_le_left _ hz.out.le]) hHm hHmper hxm hxmper
    (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt hXm
      (hHm.of_le (by norm_num)) hxm hndm _) hu huxm husm hδm hp hpt

/-- `tendstoUniformlyOn_frame_and_exists_isInvertible` at the positive end of Floer data
cylindrical near the ends, over `s > |R|`. -/
private theorem tendstoUniformlyOn_frame_and_exists_isInvertible_atTop (ω : SymplecticForm F)
    {G : AlmostComplexStructure F → F →L[ℝ] F}
    (hGs : ∀ {K : ℝ × F → AlmostComplexStructure F},
      (ContDiff ℝ 2 fun q ↦ (K q).toLinearMap.toContinuousLinearMap) →
        (∀ q, ω.Compatible (K q)) → ContDiff ℝ 2 fun q ↦ G (K q))
    (hG : ∀ J, ω.Compatible J → (G J).IsInvertible ∧ (∀ v, J (G J v) = G J (Complex.I • v)) ∧
      ∀ v w, ω (G J v) (G J w) = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hKs : ContDiff ℝ 2 (uncurry Ks))
    (hKt : ContDiff ℝ 2 (uncurry Kt)) (hJc : ∀ z y, ω.Compatible (J z y))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hu : ContDiff ℝ 1 u) (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (husp : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (1, 0)) 0 atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (∃ f₀ : ℝ → (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F),
      TendstoUniformlyOn (fun s t ↦ (G (J (s, t) (u (s, t))), (G (J (s, t) (u (s, t)))).inverse,
        fderiv ℝ (fun z ↦ G (J z (u z))) (s, t) (1, 0),
        fderiv ℝ (fun z ↦ G (J z (u z))) (s, t) (0, 1))) f₀ atTop (Icc 0 1)) ∧
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
          (W1p F p).subtypeL).IsInvertible ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖((G (J (s, t) (u (s, t)))).inverse.comp
            (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u
              (s, t))).comp (frameJetCoeff (fun z ↦ G (J z (u z))) (s, t)) -
          Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
            (fun t : ℝ ↦ T t) (s, t)‖ ≤ ε := by
  obtain ⟨g, hg, hgeq⟩ := ω.exists_continuous_floerJetCoeff_eq hcyl (hJ.of_le one_le_two) hKs hKt
  have hJpR (t : ℝ) : J (R, t) = Jp t := hcyl.almostComplex_eq_of_le (R, t) le_rfl
  have hRp (z : ℝ × ℝ) (hz : z ∈ Prod.fst ⁻¹' Ioi |R|) : R ≤ z.1 :=
    (le_abs_self R).trans hz.out.le
  exact tendstoUniformlyOn_frame_and_exists_isInvertible ω hGs hG (U := Ioi |R|) isOpen_Ioi
    (eventually_gt_atTop _) (fun z hz ↦ ⟨hcyl.almostComplex_eq_of_le z (hRp z hz),
      hcyl.hamiltonianS_eq_zero z fun h ↦ absurd h.2 (not_lt.2 (hRp z hz)),
      hcyl.hamiltonianT_eq_of_le z (hRp z hz)⟩)
    (hcyl.contDiff_endData_pos hJ hKt).1 (fun t y ↦ hJpR t ▸ hJc (R, t) y)
    (fun t ↦ by rw [← hJpR, ← hJpR, hJper]) hg (c := |R|)
    (fun v z hz ↦ by rw [hgeq, projIcc_of_right_le _ hz.out.le]) hHp hHpper hxp hxpper
    (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt hXp
      (hHp.of_le (by norm_num)) hxp hndp _) hu huxp husp hδp hp hpt

/-- A `C²` frame on the cylinder, of period one in `t`, whose values, inverses and derivatives in
`s` and `t` converge uniformly on `[0, 1]` at both ends, is bounded together with its derivative
and its inverses. -/
private theorem exists_forall_norm_le_of_tendstoUniformlyOn_frame {Φ : ℝ × ℝ → F →L[ℝ] F}
    (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t)) (hΦi : ∀ z, (Φ z).IsInvertible)
    {fm fp : ℝ → (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F)}
    (hfm : TendstoUniformlyOn (fun s t ↦ (Φ (s, t), (Φ (s, t)).inverse,
      fderiv ℝ Φ (s, t) (1, 0), fderiv ℝ Φ (s, t) (0, 1))) fm atBot (Icc 0 1))
    (hfp : TendstoUniformlyOn (fun s t ↦ (Φ (s, t), (Φ (s, t)).inverse,
      fderiv ℝ Φ (s, t) (1, 0), fderiv ℝ Φ (s, t) (0, 1))) fp atTop (Icc 0 1)) :
    ∃ B B' D : ℝ, (∀ z, ‖Φ z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ Φ z‖ ≤ B') ∧
      ∀ z, ‖(Φ z).inverse‖ ≤ D := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- The derivative has period one in `t`, as `Φ` has.
  have hshift : (fun z : ℝ × ℝ ↦ Φ (z + (0, 1))) = Φ := funext fun ⟨s, t⟩ ↦ by
    simpa using hΦp s t
  have hdper (s t : ℝ) : fderiv ℝ Φ (s, t + 1) = fderiv ℝ Φ (s, t) :=
    calc fderiv ℝ Φ (s, t + 1) = fderiv ℝ Φ ((s, t) + (0, 1)) := by simp
      _ = fderiv ℝ Φ (s, t) := by rw [← fderiv_comp_add_right, hshift]
  have hdΦ := hΦ.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn
    (f := fun z ↦ (Φ z, (Φ z).inverse, fderiv ℝ Φ z (1, 0), fderiv ℝ Φ z (0, 1)))
    (hΦ.continuous.prodMk ((hΦ.clm_inverse hΦi).continuous.prodMk
      ((hdΦ.clm_apply continuous_const).prodMk (hdΦ.clm_apply continuous_const))))
    (fun s t ↦ by simp only [hΦp, hdper]) hfm hfp
  refine ⟨C, C + C, C, fun z ↦ (_root_.norm_fst_le _).trans (hC z), fun z ↦ ?_,
    fun z ↦ ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _)).trans (hC z)⟩
  exact (fderiv ℝ Φ z).opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one.trans (add_le_add
    ((((_root_.norm_fst_le _).trans (_root_.norm_snd_le _)).trans
      (_root_.norm_snd_le _)).trans (hC z))
    ((((_root_.norm_snd_le _).trans (_root_.norm_snd_le _)).trans
      (_root_.norm_snd_le _)).trans (hC z)))

/-- **The linearized Floer operator on `W^{1,p}` is Fredholm for every compatible almost complex
structure.** Let `F` be a finite-dimensional complex inner product space whose symplectic form `ω`
is `Im ⟪·, ·⟫`, and let the Floer data `(J, K_s, K_t)` be `C²`, with `J` of period one in `t` and
compatible with `ω`, and cylindrical near the ends: equal to `(J₋_t, 0, H₋_t)` for `s ≤ -R` and to
`(J₊_t, 0, H₊_t)` for `s ≥ R`. Let `H±` be one-periodic, jointly `C³` time-dependent Hamiltonians
whose suspended vector fields are globally Lipschitz, and let `x±` be one-periodic orbits of `H±`
with `x±(0)` a nondegenerate fixed point of the time-one map. If `u` is a `C²` map of period one in
`t` whose loops converge uniformly to `x₋` at `-∞` and to `x₊` at `+∞`, with `∂s u` and the slice
defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the corresponding end, then for every
`2 ≤ p < ∞` the realization `D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` of the linearized Floer
operator is Fredholm. -/
theorem isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_periodic
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hKs : ContDiff ℝ 2 (uncurry Ks))
    (hKt : ContDiff ℝ 2 (uncurry Kt)) (hJc : ∀ z y, ω.Compatible (J z y))
    (hu : ContDiff ℝ 2 u) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (husm : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (1, 0)) 0 atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (husp : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (1, 0)) 0 atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨G, hGs, hGs', hG⟩ := exists_unitaryFrame ω hω
  have hJ₁ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap :=
    hJ.of_le one_le_two
  -- The unitary frames `Φ z = G (J(z, u z))` along `u`.
  set Φ : ℝ × ℝ → F →L[ℝ] F := fun z ↦ G (J z (u z))
  have hΦ : ContDiff ℝ 2 Φ := hGs (hJ.comp (contDiff_id.prodMk hu)) fun z ↦ hJc z (u z)
  have hΦi (z : ℝ × ℝ) : (Φ z).IsInvertible := (hG _ (hJc z (u z))).1
  have hΦJ (z : ℝ × ℝ) (v : F) : J z (u z) (Φ z v) = Φ z (Complex.I • v) :=
    (hG _ (hJc z (u z))).2.1 v
  have hΦp (s t : ℝ) : Φ (s, t + 1) = Φ (s, t) := by simp only [Φ, hJper, hup]
  -- The coefficient field is a continuous function of the value and the slice velocity.
  -- Near each end, `D_u` read in the frames tends to an invertible model.
  obtain ⟨⟨fm, hfm⟩, Tm, hDm, hconvm⟩ := tendstoUniformlyOn_frame_and_exists_isInvertible_atBot ω
    hGs' hG hcyl hJ hJper hKs hKt hJc hXm hHm hHmper hxm hxmper hndm (hu.of_le one_le_two) huxm
    husm hδm hp hpt
  obtain ⟨⟨fp, hfp⟩, Tp, hDp, hconvp⟩ := tendstoUniformlyOn_frame_and_exists_isInvertible_atTop ω
    hGs' hG hcyl hJ hJper hKs hKt hJc hXp hHp hHpper hxp hxpper hndp (hu.of_le one_le_two) huxp
    husp hδp hp hpt
  -- The frames, their inverses and their derivatives are bounded.
  obtain ⟨B, B', D, hB, hB', hD⟩ :=
    exists_forall_norm_le_of_tendstoUniformlyOn_frame hΦ hΦp hΦi hfm hfp
  -- The coefficient field of `D_u` is that of `∂s + J(z, u z) ∂t + A(z)`, and it is bounded.
  have hM := ω.memLp_floerJetCoeff_of_cylindrical hcyl (hu.of_le one_le_two)
    (hcyl.contDiff_endData_neg hJ₁ hKt).2 (hcyl.contDiff_endData_neg hJ₁ hKt).1 huxm hδm
    (hcyl.contDiff_endData_pos hJ₁ hKt).2 (hcyl.contDiff_endData_pos hJ₁ hKt).1 huxp hδp
  have hfo := funext (floerJetCoeff_def ω (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
    Ks Kt u)
  -- Read in the frames, the operator near an end is the operator of the convergence above.
  have hframe (z : ℝ × ℝ) := StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff (Φ := Φ)
    (Ψ := fun z ↦ (Φ z).inverse)
    (A := fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap)
    (C := fun z ↦ ω.floerLinearizationCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      Ks Kt u z) (z := z) (hΦi z).inverse_comp_self
  rw [floerSobolevOperator_def]
  rw [hfo] at hM ⊢
  refine isFredholm_jetOperator_firstOrderJetCoeff_of_frame hpt hΦ hΦp hΦi hB hB' hD hM hΦJ hDm
    hDp (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · obtain ⟨a, ha⟩ := eventually_atBot.1 (hconvm ε hε)
    refine ⟨-a, fun ⟨s, t⟩ ht hs ↦ ?_⟩
    rw [← hframe, ← floerJetCoeff_def ω (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u (s, t)]
    exact ha s (by simp only at hs; linarith) t ht
  · obtain ⟨a, ha⟩ := eventually_atTop.1 (hconvp ε hε)
    refine ⟨a, fun ⟨s, t⟩ ht hs ↦ ?_⟩
    rw [← hframe, ← floerJetCoeff_def ω (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u (s, t)]
    exact ha s hs.le t ht

/-- **The linearized Floer operator along a Floer trajectory is Fredholm on `W^{1,p}` for every
compatible almost complex structure.** Let `F` be a finite-dimensional complex inner product space
whose symplectic form `ω` is `Im ⟪·, ·⟫`, let `J_t(y)` be a `C²` family of `ω`-compatible almost
complex structures of period one in `t`, and let `H` be a one-periodic, jointly `C³` time-dependent
Hamiltonian whose suspended vector field is globally Lipschitz, with one-periodic orbits `x₋` and
`x₊` whose initial points are nondegenerate fixed points of the time-one map. For the
`s`-independent Floer data `(J_t, 0, H_t)` and a `C²` map `u` of period one in `t` whose loops
converge uniformly to `x₋` at `-∞` and to `x₊` at `+∞`, with `∂s u` and the slice defect
`∂t u - X_{H_t}(u)` tending uniformly to zero at both ends, the realization
`D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` of the linearized Floer operator is Fredholm for every
`2 ≤ p < ∞`. -/
theorem isFredholm_floerSobolevOperator_of_compatible_of_periodic (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ → F → AlmostComplexStructure F}
    (hJ : ContDiff ℝ 2 fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : Periodic J 1) (hJc : ∀ t y, ω.Compatible (J t y)) {H : ℝ → F → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (husm : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (1, 0)) 0 atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (husp : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (1, 0)) 0 atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm := by
  have hH₂ : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  exact ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_periodic hω
    (Floer.isCylindricalNearEnds_comp_snd (hJ.of_le one_le_two) hH₂ (R := 0) u)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ t ↦ hJper t) contDiff_const
    (hH₂.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun z ↦ hJc z.2) hu hup hX hH hHper hxm
    hxmper hndm huxm husm hδm hX hH hHper hxp hxpper hndp huxp husp hδp hp hpt

end Lp

end TauCeti.SymplecticForm
