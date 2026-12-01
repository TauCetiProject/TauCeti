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
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The linearized Floer operator in unitary frames, for every compatible structure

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
  (`TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`). The
  parametrix of the cylinder
  (`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`) then makes the
  operator read in the frame Fredholm.

The frame is built from `J` along the map, so `J` is taken `C²` and of period one in `t`, as frames
of the cylinder are.

**The operator on `W^{1,p}`.** The same frames show that the unweighted operator
`D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` is Fredholm for every `2 ≤ p < ∞` and every compatible
`J`, for `C²` maps `u` of period one in `t`
(`SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le`). This is
the exponent range of the nonlinear Floer section.
Here neither reduction above is available: the invariance under the map and the deformation from
`i` to `J` rest on semi-Fredholm estimates that exist only on `W^{1,2}`. A frame along `u` itself
need not be asymptotic to the loops of frames at the ends, since its `s`-derivative involves
`∂s u`, on which there is no hypothesis. Instead `D_u` is read in the frames along a nearby map.

* **The cut-off map.** For `T` large, the map `v` equal to `u` for `|s| ≤ T`, to `x±` for
  `±s ≥ T + 1`, and a convex combination in between (`cutMap`), is uniformly close to `u` beyond
  `|s| = T`, because `u` converges to `x±` there.
* **The frames along `v`.** Read in the unitary frames `Φ` of `J(z, v z)`, which equal the loops of
  frames of the ends far out, `D_u` becomes `M + N`: `M` has the principal part `∂s + i ∂t` and is
  asymptotic to the stationary models, since `u` converges to `x±` with slice defects tending to
  zero; `N = Φ⁻¹ (J(z, u z) - J(z, v z)) Φ ∂t` is a first-order term (`frameError`), small
  everywhere when `T` is large.
* **The parametrix up to a small error.** The parametrix spliced from the inverses of the models
  inverts `M` modulo compact operators, and `N` adds an error of norm less than one as soon as `N`
  is below a bound that depends on the models alone
  (`TauCeti.CylinderSobolev.exists_pos_forall_isFredholm_jetOperator_comp_subtypeL`). Since the
  frames are bounded uniformly in `T` over the values that `v` takes, `T` can be chosen afterwards.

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
`T` on the circle, and the stationary cylinder operator `∂s + i (∂t - T_t)` is an isomorphism
`W^{1,p}(ℝ × S¹, F) ≃ Lᵖ(ℝ × S¹, F)` for every `2 ≤ p < ∞`. -/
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

section EndCoefficient

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The coefficient of `∂t` and the zeroth-order part of the linearized Floer operator of the end
data `(J_t, 0, H_t)`, as functions of the time `t`, the value `y` of the map and its slice defect
`d = ∂t u - X_{H_t}(u)` there. -/
private def endCoeff (ω : SymplecticForm V) (Je : ℝ → V → AlmostComplexStructure V)
    (He : ℝ → V → ℝ) (q : ℝ × V × V) : (V →L[ℝ] V) × (V →L[ℝ] V) :=
  ((Je q.1 q.2.1).toLinearMap.toContinuousLinearMap,
    (fderiv ℝ (fun y ↦ (Je q.1 y).toLinearMap.toContinuousLinearMap) q.2.1).flip q.2.2 -
      (Je q.1 q.2.1).toLinearMap.toContinuousLinearMap.comp
        (fderiv ℝ (ω.hamiltonianVectorField (He q.1)) q.2.1))

/-- The end coefficients are continuous for `C¹` structures and `C²` Hamiltonians. -/
private theorem continuous_endCoeff (ω : SymplecticForm V) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) : Continuous (endCoeff ω Je He) := by
  have hπ : Continuous fun q : ℝ × V × V ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hJp : Continuous fun q : ℝ × V × V ↦ (Je q.1 q.2.1).toLinearMap.toContinuousLinearMap :=
    hJe.continuous.comp hπ
  have hdJ := (continuous_fderiv_slice_right
    (f := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe).comp hπ
  have hdX := (continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (He t))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hHe)).comp hπ
  exact hJp.prodMk ((((flipₗᵢ ℝ V V V).continuous.comp hdJ).clm_apply continuous_snd.snd).sub
    (hJp.clm_comp hdX))

/-- Along a map `v`, the zeroth-order part of the linearized Floer operator of the end data
`(J_t, 0, H_t)` at `z` is the end coefficient at the time, the value and the slice defect of `v`
at `z`. -/
private theorem floerLinearizationCoeff_eq_endCoeff (ω : SymplecticForm V)
    (Je : ℝ → V → AlmostComplexStructure V) (He : ℝ → V → ℝ) (v : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerLinearizationCoeff (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ He w.2) v z =
      (endCoeff ω Je He
        (z.2, v z, sliceDefect (fun t ↦ ω.hamiltonianVectorField (He t)) v z)).2 := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp [floerLinearizationCoeff_apply, endCoeff, sliceDefect_def, stdComplexLineImag_eq,
    hamiltonianVectorField_const]

/-- **The end coefficients near an orbit, uniformly in time.** For a loop `x` continuous on
`[0, 1]`, the end coefficients at points `(t, y, d)` with `y` close to `x t` and `d` small are
uniformly close to those at `(t, x t, 0)`, the coefficients along the stationary cylinder. -/
private theorem exists_pos_forall_dist_endCoeff_lt (ω : SymplecticForm V)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {x : ℝ → V}
    (hx : ContinuousOn x (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y d : V, dist y (x t) < η → ‖d‖ < η →
      dist (endCoeff ω Je He (t, y, d)) (endCoeff ω Je He (t, x t, 0)) < ε := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  set K : Set (ℝ × V × V) := Icc 0 1 ×ˢ Metric.closedBall 0 (B + 1) ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (continuous_endCoeff ω hJe hHe).continuousOn) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun t ht y d hy hd ↦ ?_⟩
  have hxt : ‖x t‖ ≤ B := hB t ht
  have hy' : ‖y‖ ≤ B + 1 := by
    rw [dist_eq_norm] at hy
    linarith [norm_sub_norm_le y (x t), min_le_right δ 1]
  refine hg _ ⟨ht, mem_closedBall_zero_iff.2 hy',
      mem_closedBall_zero_iff.2 (hd.le.trans (min_le_right _ _))⟩ _
    ⟨ht, mem_closedBall_zero_iff.2 (by linarith), mem_closedBall_zero_iff.2 (by simp)⟩ ?_
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right]
  exact max_lt hδ (max_lt (hy.trans_le (min_le_left _ _)) (hd.trans_le (min_le_left _ _)))

end EndCoefficient

section Cut

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `u` cut off to the loop `x₋` for `s ≤ -(T + 1)` and to the loop `x₊` for
`s ≥ T + 1`, along the smooth transition function; it equals `u` for `|s| ≤ T`. -/
private def cutMap (T : ℝ) (u : ℝ × ℝ → V) (xm xp : ℝ → V) (z : ℝ × ℝ) : V :=
  u z + Real.smoothTransition (-z.1 - T) • (xm z.2 - u z) +
    Real.smoothTransition (z.1 - T) • (xp z.2 - u z)

private theorem contDiff_cutMap {n : ℕ∞} {u : ℝ × ℝ → V} {xm xp : ℝ → V} (hu : ContDiff ℝ n u)
    (hxm : ContDiff ℝ n xm) (hxp : ContDiff ℝ n xp) (T : ℝ) :
    ContDiff ℝ n (cutMap T u xm xp) :=
  (hu.add ((Real.smoothTransition.contDiff.comp (contDiff_fst.neg.sub contDiff_const)).smul
    ((hxm.comp contDiff_snd).sub hu))).add
      ((Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).smul
        ((hxp.comp contDiff_snd).sub hu))

private theorem cutMap_periodic {u : ℝ × ℝ → V} {xm xp : ℝ → V}
    (hup : ∀ s t, u (s, t + 1) = u (s, t)) (hxm : Periodic xm 1) (hxp : Periodic xp 1) (T s t : ℝ) :
    cutMap T u xm xp (s, t + 1) = cutMap T u xm xp (s, t) := by
  simp only [cutMap, hup, hxm t, hxp t]

private theorem cutMap_of_abs_le {u : ℝ × ℝ → V} {xm xp : ℝ → V} {T : ℝ} {z : ℝ × ℝ}
    (hz : |z.1| ≤ T) : cutMap T u xm xp z = u z := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hz
  simp only [cutMap, Real.smoothTransition.zero_of_nonpos (show -z.1 - T ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show z.1 - T ≤ 0 by linarith), zero_smul, add_zero]

private theorem cutMap_of_le_neg {u : ℝ × ℝ → V} {xm xp : ℝ → V} {T : ℝ} (hT : 0 ≤ T) {s : ℝ}
    (hs : s ≤ -(T + 1)) (t : ℝ) : cutMap T u xm xp (s, t) = xm t := by
  simp only [cutMap, Real.smoothTransition.one_of_one_le (show 1 ≤ -s - T by linarith),
    Real.smoothTransition.zero_of_nonpos (show s - T ≤ 0 by linarith), one_smul, zero_smul,
    add_zero, add_sub_cancel]

private theorem cutMap_of_le {u : ℝ × ℝ → V} {xm xp : ℝ → V} {T : ℝ} (hT : 0 ≤ T) {s : ℝ}
    (hs : T + 1 ≤ s) (t : ℝ) : cutMap T u xm xp (s, t) = xp t := by
  simp only [cutMap, Real.smoothTransition.zero_of_nonpos (show -s - T ≤ 0 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ s - T by linarith), one_smul, zero_smul,
    add_zero, add_sub_cancel]

/-- On the negative half of the cylinder the cut-off map is a convex combination of `u` and `x₋`,
so it is at least as close to `x₋` as `u` is. -/
private theorem dist_cutMap_le_neg {u : ℝ × ℝ → V} {xm xp : ℝ → V} {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ × ℝ} (hz : z.1 ≤ 0) : dist (cutMap T u xm xp z) (xm z.2) ≤ dist (u z) (xm z.2) := by
  have h₀ := Real.smoothTransition.zero_of_nonpos (show z.1 - T ≤ 0 by linarith)
  have heq : cutMap T u xm xp z - xm z.2 =
      (1 - Real.smoothTransition (-z.1 - T)) • (u z - xm z.2) := by
    simp only [cutMap, h₀, zero_smul, sub_smul, one_smul, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self _ (Real.smoothTransition.nonneg _))

/-- On the positive half of the cylinder the cut-off map is at least as close to `x₊` as `u` is. -/
private theorem dist_cutMap_le_pos {u : ℝ × ℝ → V} {xm xp : ℝ → V} {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ × ℝ} (hz : 0 ≤ z.1) : dist (cutMap T u xm xp z) (xp z.2) ≤ dist (u z) (xp z.2) := by
  have h₀ := Real.smoothTransition.zero_of_nonpos (show -z.1 - T ≤ 0 by linarith)
  have heq : cutMap T u xm xp z - xp z.2 =
      (1 - Real.smoothTransition (z.1 - T)) • (u z - xp z.2) := by
    simp only [cutMap, h₀, zero_smul, sub_smul, one_smul, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self _ (Real.smoothTransition.nonneg _))

/-- The cut-off map is bounded where `u` and the two loops are. -/
private theorem norm_cutMap_le {u : ℝ × ℝ → V} {xm xp : ℝ → V} {T : ℝ} (hT : 0 ≤ T)
    {s t Cu Bm Bp : ℝ} (hu : ‖u (s, t)‖ ≤ Cu) (hm : ‖xm t‖ ≤ Bm) (hp : ‖xp t‖ ≤ Bp) :
    ‖cutMap T u xm xp (s, t)‖ ≤ Cu + 2 * (|Bm| + |Bp|) := by
  have hm' := hm.trans (le_abs_self Bm)
  have hp' := hp.trans (le_abs_self Bp)
  rcases le_total s 0 with hs | hs
  · have h := dist_cutMap_le_neg (u := u) (xm := xm) (xp := xp) hT (z := (s, t)) hs
    rw [dist_eq_norm, dist_eq_norm] at h
    linarith [norm_le_insert' (cutMap T u xm xp (s, t)) (xm t), norm_sub_le (u (s, t)) (xm t),
      abs_nonneg Bp]
  · have h := dist_cutMap_le_pos (u := u) (xm := xm) (xp := xp) hT (z := (s, t)) hs
    rw [dist_eq_norm, dist_eq_norm] at h
    linarith [norm_le_insert' (cutMap T u xm xp (s, t)) (xp t), norm_sub_le (u (s, t)) (xp t),
      abs_nonneg Bm]

end Cut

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

section NearbyFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The coefficient field of `D_u` read in a frame `Φ`: the operator
`∂s + Φ⁻¹ A Φ ∂t + Φ⁻¹ (C Φ + ∂s Φ + A ∂t Φ)` for `A = J(z, u z)` and the zeroth-order part `C`
of `D_u` (`TauCeti.StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff`). -/
private def frameCoeff (ω : SymplecticForm F) (J : ℝ × ℝ → F → AlmostComplexStructure F)
    (Ks Kt : ℝ × ℝ → F → ℝ) (u : ℝ × ℝ → F) (Φ : ℝ × ℝ → F →L[ℝ] F) (z : ℝ × ℝ) :
    F × F × F →L[ℝ] F :=
  firstOrderJetCoeff ((Φ z).inverse.comp
      ((J z (u z)).toLinearMap.toContinuousLinearMap.comp (Φ z)))
    ((Φ z).inverse.comp ((ω.floerLinearizationCoeff
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z).comp (Φ z) +
        fderiv ℝ Φ z (1, 0) +
      (J z (u z)).toLinearMap.toContinuousLinearMap.comp (fderiv ℝ Φ z (0, 1))))

/-- The first-order term `Φ⁻¹ (J(z, u z) - J(z, v z)) Φ ∂t` by which `D_u`, read in a frame `Φ`
carrying `i` to `J(z, v z)`, fails to have the principal part `∂s + i ∂t`. -/
private def frameError (J : ℝ × ℝ → F → AlmostComplexStructure F) (u v : ℝ × ℝ → F)
    (Φ : ℝ × ℝ → F →L[ℝ] F) (z : ℝ × ℝ) : F × F × F →L[ℝ] F :=
  ((Φ z).inverse.comp (((J z (u z)).toLinearMap.toContinuousLinearMap -
    (J z (v z)).toLinearMap.toContinuousLinearMap).comp (Φ z))).comp
      ((snd ℝ F F).comp (snd ℝ F (F × F)))

omit [FiniteDimensional ℂ F] in
/-- Two operators `∂s + Ψ Aᵢ Φ ∂t + Ψ (Cᵢ Φ + a + Aᵢ b)` differ by `Ψ (A₁ - A₂) Φ ∂t` plus the
zeroth-order term `Ψ ((C₁ - C₂) Φ + (A₁ - A₂) b)`. -/
private theorem firstOrderJetCoeff_sub_sub_firstOrderJetCoeff (Ψ Φ a b A₁ A₂ C₁ C₂ : F →L[ℝ] F) :
    firstOrderJetCoeff (Ψ.comp (A₁.comp Φ)) (Ψ.comp (C₁.comp Φ + a + A₁.comp b)) -
        (Ψ.comp ((A₁ - A₂).comp Φ)).comp ((snd ℝ F F).comp (snd ℝ F (F × F))) -
        firstOrderJetCoeff (Ψ.comp (A₂.comp Φ)) (Ψ.comp (C₂.comp Φ + a + A₂.comp b)) =
      (Ψ.comp ((C₁ - C₂).comp Φ + (A₁ - A₂).comp b)).comp (fst ℝ F (F × F)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [sub_apply, firstOrderJetCoeff_apply, ContinuousLinearMap.comp_apply, add_apply,
    map_add, map_sub, coe_snd', coe_fst']
  abel

/-- **The operator along `u` read in a frame along `v`, at a point of an end.** Let the data at
`z` be the end data `(J_t, 0, H_t)`, let `v` agree near `z` with the stationary cylinder over an
orbit `x` of `H`, and let the frame `Φ` agree near `z` with a loop of frames `Φ_t` carrying `i` to
`J_t(x(t))`. Then `D_u` read in `Φ`, minus the first-order term `frameError`, differs from the
stationary model `∂s + i (∂t - T_t)` by at most `‖Φ⁻¹‖ (‖Φ‖ + ‖dΦ‖)` times the distance between the
end coefficients along `u` and along `x`. -/
private theorem norm_frameCoeff_sub_frameError_sub_stationaryJetCoeff_le (ω : SymplecticForm F)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {u v : ℝ × ℝ → F}
    {Φ : ℝ × ℝ → F →L[ℝ] F} {Je : ℝ → F → AlmostComplexStructure F} {He : ℝ → F → ℝ}
    {xe : ℝ → F} (hxe : ∀ t, HasDerivAt xe (ω.hamiltonianVectorField (He t) (xe t)) t)
    {Φe : ℝ → F →L[ℝ] F} (hΦei : ∀ t, (Φe t).IsInvertible)
    (hΦeJ : ∀ t w, Je t (xe t) (Φe t w) = Φe t (Complex.I • w)) {z : ℝ × ℝ}
    (hJz : J z = Je z.2) (hKs : Ks z = 0) (hKt : Kt z = He z.2)
    (hv : v =ᶠ[𝓝 z] fun w ↦ xe w.2) (hΦ : Φ =ᶠ[𝓝 z] fun w ↦ Φe w.2) :
    ‖frameCoeff ω J Ks Kt u Φ z - frameError J u v Φ z -
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (trivializedCoeff Φe fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (He t)) (xe t) -
            (0 : ℝ) • (Je t (xe t)).toLinearMap.toContinuousLinearMap) z‖ ≤
      ‖(Φ z).inverse‖ * (‖Φ z‖ + ‖fderiv ℝ Φ z‖) *
        dist (endCoeff ω Je He
            (z.2, u z, sliceDefect (fun t ↦ ω.hamiltonianVectorField (He t)) u z))
          (endCoeff ω Je He (z.2, xe z.2, 0)) := by
  -- The stationary model is the operator along `v` read in the frame.
  rw [← firstOrderJetCoeff_frame_eq_stationaryJetCoeff ω (u := v) (c := fun _ ↦ 0) hxe hΦei
    hΦeJ hJz hKs hKt hv rfl hΦ]
  set P := endCoeff ω Je He (z.2, u z, sliceDefect (fun t ↦ ω.hamiltonianVectorField (He t)) u z)
  set Q := endCoeff ω Je He (z.2, xe z.2, 0)
  -- At `z` the data are the end data, along which the coefficients are the end coefficients.
  have hdata {w : ℝ × ℝ → F} : ω.floerLinearizationCoeff
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt w z =
      (endCoeff ω Je He
        (z.2, w z, sliceDefect (fun t ↦ ω.hamiltonianVectorField (He t)) w z)).2 :=
    (ω.floerLinearizationCoeff_congr_data w
      (J' := fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun w ↦ He w.2) (by simp only [hJz]) hKs hKt).trans
      (floerLinearizationCoeff_eq_endCoeff ω Je He w z)
  have hCv : (endCoeff ω Je He
      (z.2, v z, sliceDefect (fun t ↦ ω.hamiltonianVectorField (He t)) v z)) = Q := by
    rw [hv.eq_of_nhds, sliceDefect_eq_zero_of_eventuallyEq (hxe z.2) hv]
  have hAu : (J z (u z)).toLinearMap.toContinuousLinearMap = P.1 := by simp only [P, endCoeff, hJz]
  have hAv : (J z (v z)).toLinearMap.toContinuousLinearMap = Q.1 := by
    simp only [Q, endCoeff, hJz, hv.eq_of_nhds]
  simp only [frameCoeff, frameError, hdata, hCv, hAu, hAv, zero_smul, sub_zero]
  rw [firstOrderJetCoeff_sub_sub_firstOrderJetCoeff]
  -- The remaining zeroth-order term is controlled by the distance of the coefficients.
  have hb : ‖fderiv ℝ Φ z (0, 1)‖ ≤ ‖fderiv ℝ Φ z‖ :=
    (le_opNorm _ _).trans_eq (by simp [Prod.norm_def])
  have hPQ₁ : ‖P.1 - Q.1‖ ≤ dist P Q := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hPQ₂ : ‖P.2 - Q.2‖ ≤ dist P Q := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  calc _ ≤ ‖(Φ z).inverse.comp ((P.2 - Q.2).comp (Φ z) + (P.1 - Q.1).comp (fderiv ℝ Φ z (0, 1)))‖ :=
        (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_fst_le ℝ F _))
    _ ≤ ‖(Φ z).inverse‖ * (dist P Q * ‖Φ z‖ + dist P Q * ‖fderiv ℝ Φ z‖) := by
        refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _))
        · exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hPQ₂ (norm_nonneg _))
        · exact (opNorm_comp_le _ _).trans (mul_le_mul hPQ₁ hb (norm_nonneg _) dist_nonneg)
    _ = _ := by ring

end NearbyFrame

section Core

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Unitary frames in a complex inner product space.** When `ω = Im ⟪·, ·⟫`, every
`ω`-compatible structure `J` has a frame `G J`, invertible, symplectic from `Im ⟪·, ·⟫` to `ω` and
carrying `i` to `J`, which depends `C²` on `J` along `C²` families `J(z, y)` over the cylinder and
the target (`TauCeti.SymplecticForm.unitaryFrame` for the inner product `Re ⟪·, ·⟫`). -/
private theorem exists_unitaryFrame (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) :
    ∃ G : AlmostComplexStructure F → F →L[ℝ] F,
      (∀ {K : (ℝ × ℝ) × F → AlmostComplexStructure F},
        (ContDiff ℝ 2 fun q ↦ (K q).toLinearMap.toContinuousLinearMap) →
          (∀ q, ω.Compatible (K q)) → ContDiff ℝ 2 fun q ↦ G (K q)) ∧
      ∀ J, ω.Compatible J → (G J).IsInvertible ∧ (∀ v, J (G J v) = G J (Complex.I • v)) ∧
        ∀ v w, ω (G J v) (G J w) = (inner ℂ v w).im := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hg (v w : F) : ω v (AlmostComplexStructure.ofComplexModule F w) = inner ℝ v w :=
    ω.apply_ofComplexModule_eq_inner hω v w
  refine ⟨ω.unitaryFrame, fun hK hKc ↦ hK.unitaryFrame hKc,
    fun J hJ ↦ ⟨hJ.isInvertible_unitaryFrame, fun v ↦ ?_, fun v w ↦ ?_⟩⟩
  · rw [hJ.apply_unitaryFrame hg, AlmostComplexStructure.ofComplexModule_apply]
  · rw [hJ.apply_unitaryFrame_unitaryFrame hg, hω]

/-- **Fredholm operators read in a unitary frame.** Let `Φ` be a `C²` frame on the cylinder of
period one in `t`, bounded with its derivative and its inverses, carrying `i` to the coefficients
`A(z)` of `∂t` in `∂s + A ∂t + C`. If, read in the frame, the operator is the stationary cylinder
operator `∂s + i (∂t - T±_t)` for `±s > R`, with invertible models, then `∂s + A ∂t + C` is
Fredholm: read in the frame, its principal part is `∂s + i ∂t`, that of its models, so the
parametrix of the cylinder applies. -/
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
        (W1p F p).subtypeL).IsInvertible) {R : ℝ}
    (hm : ∀ z : ℝ × ℝ, z.1 < -R → firstOrderJetCoeff ((Φ z).inverse.comp ((A z).comp (Φ z)))
      ((Φ z).inverse.comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
        (A z).comp (fderiv ℝ Φ z (0, 1)))) =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ Tm t) z)
    (hp : ∀ z : ℝ × ℝ, R < z.1 → firstOrderJetCoeff ((Φ z).inverse.comp ((A z).comp (Φ z)))
      ((Φ z).inverse.comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
        (A z).comp (fderiv ℝ Φ z (0, 1)))) =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ Tp t) z) :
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
  -- Far out on each end it is the model.
  have hzero {M M' : F × F × F →L[ℝ] F} (h : M = M') {ε : ℝ} (hε : 0 < ε) : ‖M - M'‖ ≤ ε := by
    rw [h, sub_self]
    exact ContinuousLinearMap.opNorm_le_bound _ hε.le fun v ↦ by
      simpa using mul_nonneg hε.le (norm_nonneg v)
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
    (fun ε hε ↦ ⟨R, ae_of_all _ fun z hz ↦ hzero (hm z hz) hε⟩)
    (fun ε hε ↦ ⟨R, ae_of_all _ fun z hz ↦ hzero (hp z hz) hε⟩)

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
  obtain ⟨G, hGs, hG⟩ := exists_unitaryFrame ω hω
  set Φ : ℝ × ℝ → F →L[ℝ] F := fun z ↦ G (J z (u z))
  have hΦ : ContDiff ℝ 2 Φ :=
    (hGs (K := fun q ↦ J q.1 q.2) hJ fun q ↦ hJc q.1 q.2).comp (contDiff_id.prodMk hu)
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
  rw [floerWeightedSobolevOperator_def]
  rw [hfo] at hM ⊢
  refine isFredholm_jetOperator_firstOrderJetCoeff_of_frame ENNReal.ofNat_ne_top hΦ hΦp hΦi hB hB'
    hD hM hΦJ hDm hDp
    (R := R) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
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

section NearbyFrameFredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The end asymptotics of `D_u` read in a frame along a nearby map.** Let `u` converge
uniformly along `l` to an orbit `x` of the end Hamiltonian `H`, with slice defect tending to
zero, and let, eventually along `l`, the data be the end data `(J_t, 0, H_t)`, `v` agree with the
stationary cylinder over `x` and the frame `Φ`, bounded with its derivative and its inverses,
agree with a loop of frames carrying `i` to `J_t(x(t))`. Then `D_u` read in `Φ`, minus
`frameError`, tends along `l` to the stationary model, uniformly for `t ∈ [0, 1]`. -/
private theorem eventually_norm_frameCoeff_sub_frameError_sub_stationaryJetCoeff_le
    (ω : SymplecticForm F) {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {u v : ℝ × ℝ → F} {Φ : ℝ × ℝ → F →L[ℝ] F} {Je : ℝ → F → AlmostComplexStructure F}
    (hJe : ContDiff ℝ 1 fun p : ℝ × F ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {He : ℝ → F → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {xe : ℝ → F}
    (hxe : ∀ t, HasDerivAt xe (ω.hamiltonianVectorField (He t) (xe t)) t)
    {Φe : ℝ → F →L[ℝ] F} (hΦei : ∀ t, (Φe t).IsInvertible)
    (hΦeJ : ∀ t w, Je t (xe t) (Φe t w) = Φe t (Complex.I • w)) {l : Filter ℝ}
    (huxe : TendstoUniformlyOn (fun s t ↦ u (s, t)) xe l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (He t)) u (s, t)) 0 l (Icc 0 1))
    {B B' D : ℝ} (hB : ∀ z, ‖Φ z‖ ≤ B) (hB' : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
    (hD : ∀ z, ‖(Φ z).inverse‖ ≤ D)
    (hend : ∀ᶠ s in l, ∀ t, J (s, t) = Je t ∧ Ks (s, t) = 0 ∧ Kt (s, t) = He t ∧
      (v =ᶠ[𝓝 (s, t)] fun w ↦ xe w.2) ∧ Φ =ᶠ[𝓝 (s, t)] fun w ↦ Φe w.2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖frameCoeff ω J Ks Kt u Φ (s, t) - frameError J u v Φ (s, t) -
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (trivializedCoeff Φe fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (He t)) (xe t) -
            (0 : ℝ) • (Je t (xe t)).toLinearMap.toContinuousLinearMap) (s, t)‖ ≤ ε := by
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD (0, 0))
  have hBB : 0 ≤ B + B' :=
    add_nonneg ((norm_nonneg _).trans (hB (0, 0))) (le_trans (by positivity) (hB' (0, 0)))
  have hxec : ContinuousOn xe (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hxe t).continuousAt).continuousOn
  obtain ⟨η, hη, hclose⟩ := exists_pos_forall_dist_endCoeff_lt ω hJe hHe hxec
    (ε := ε / (D * (B + B') + 1)) (by positivity)
  filter_upwards [hend, Metric.tendstoUniformlyOn_iff.1 huxe η hη,
    Metric.tendstoUniformlyOn_iff.1 hδ η hη] with s hs hus hδs t ht
  obtain ⟨hJz, hKs, hKt, hv, hΦ⟩ := hs t
  refine (norm_frameCoeff_sub_frameError_sub_stationaryJetCoeff_le ω (z := (s, t)) hxe hΦei hΦeJ
    hJz hKs hKt hv hΦ).trans ?_
  have hd := hclose t ht (u (s, t)) _ (by rw [dist_comm]; exact hus t ht)
    (by simpa using hδs t ht)
  calc _ ≤ D * (B + B') * (ε / (D * (B + B') + 1)) :=
        mul_le_mul (mul_le_mul (hD _) (add_le_add (hB _) (hB' _)) (by positivity) hD₀) hd.le
          dist_nonneg (by positivity)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hD₀ hBB]

/-- The frames `G (J(z, y))` of a family of structures cylindrical near the ends are bounded, with
their inverses, over the strip `t ∈ [0, 1]` and a ball of target points. -/
private theorem exists_forall_norm_frame_le {G : AlmostComplexStructure F → F →L[ℝ] F}
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hG : ContDiff ℝ 2 fun q : (ℝ × ℝ) × F ↦ G (J q.1 q.2))
    (hGi : ∀ z y, (G (J z y)).IsInvertible) (r : ℝ) :
    ∃ C, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ∀ y : F, ‖y‖ ≤ r →
      ‖G (J z y)‖ ≤ C ∧ ‖(G (J z y)).inverse‖ ≤ C := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  set K : Set ((ℝ × ℝ) × F) := (Icc (-|R|) |R| ×ˢ Icc 0 1) ×ˢ Metric.closedBall 0 r
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    (hG.clm_inverse fun q ↦ hGi q.1 q.2).continuous.continuousOn
  refine ⟨max C₁ C₂, fun ⟨s, t⟩ ht y hy ↦ ?_⟩
  -- The structures at `(s, t)` are those at the nearest point of `[-|R|, |R|] × ℝ`.
  have hmem : (((projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) s : ℝ), t), y) ∈ K :=
    ⟨⟨Subtype.prop _, ht⟩, mem_closedBall_zero_iff.2 hy⟩
  rw [(hcyl.eq_projIcc s t).1]
  exact ⟨(hC₁ _ hmem).trans (le_max_left _ _), (hC₂ _ hmem).trans (le_max_right _ _)⟩

omit [FiniteDimensional ℂ F] in
/-- The projection of a jet `(ξ, ξ_s, ξ_t)` onto `ξ_t` has norm at most one. -/
private theorem norm_snd_comp_snd_le : ‖(snd ℝ F F).comp (snd ℝ F (F × F))‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_snd_le ℝ F F)).trans (norm_snd_le ℝ F (F × F)))

/-- Two target points close to `x t` have close structures `J_t`, by the uniform closeness of the
end coefficients at `d = 0`. -/
private theorem norm_sub_lt_of_dist_lt (ω : SymplecticForm F)
    {Je : ℝ → F → AlmostComplexStructure F} {He : ℝ → F → ℝ} {x : ℝ → F} {η ε t : ℝ}
    (hclose : ∀ y : F, dist y (x t) < η → ‖(0 : F)‖ < η →
      dist (endCoeff ω Je He (t, y, 0)) (endCoeff ω Je He (t, x t, 0)) < ε) (hη : 0 < η)
    {y y' : F} (hy : dist y (x t) < η) (hy' : dist y' (x t) < η) :
    ‖(Je t y).toLinearMap.toContinuousLinearMap - (Je t y').toLinearMap.toContinuousLinearMap‖ <
      2 * ε := by
  have hfst {y : F} (hy : dist y (x t) < η) : dist (Je t y).toLinearMap.toContinuousLinearMap
      (Je t (x t)).toLinearMap.toContinuousLinearMap < ε := by
    have h := hclose y hy (by simpa using hη)
    rw [Prod.dist_eq] at h
    exact (le_max_left _ _).trans_lt h
  rw [← dist_eq_norm]
  linarith [dist_triangle_right ((Je t y).toLinearMap.toContinuousLinearMap)
    ((Je t y').toLinearMap.toContinuousLinearMap) ((Je t (x t)).toLinearMap.toContinuousLinearMap),
    hfst hy, hfst hy']

/-- **Choosing the cut-off.** Let `u` converge uniformly to loops `x₋` and `x₊` at the ends. For
every `ε > 0` there is `T ≥ |R|` such that, along the map `u` cut off to `x±` beyond `|s| = T + 1`
(`cutMap`), the first-order error of `D_u` read in the frames `G (J(z, ·))` along the cut-off map
is at most `ε` on the strip: for `|s| ≤ T` the two maps agree, and beyond both are close to the
loops, where `J` is the structure of an end. -/
private theorem exists_forall_norm_frameError_cutMap_le (ω : SymplecticForm F)
    {G : AlmostComplexStructure F → F →L[ℝ] F} {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hG : ContDiff ℝ 2 fun q : (ℝ × ℝ) × F ↦ G (J q.1 q.2))
    (hGi : ∀ z y, (G (J z y)).IsInvertible) (hu : Continuous u)
    (hJm : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHm : ContDiff ℝ 2 (uncurry Hm)) {xm : ℝ → F} (hxm : Continuous xm)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hJp : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHp : ContDiff ℝ 2 (uncurry Hp)) {xp : ℝ → F} (hxp : Continuous xp)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, |R| ≤ T ∧ ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      ‖(G (J z (cutMap T u xm xp z))).inverse.comp
        (((J z (u z)).toLinearMap.toContinuousLinearMap -
          (J z (cutMap T u xm xp z)).toLinearMap.toContinuousLinearMap).comp
            (G (J z (cutMap T u xm xp z))))‖ ≤ ε := by
  obtain ⟨Cu, hCu⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc hu.continuousOn
    huxm huxp
  obtain ⟨Bm, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hxm.continuousOn
  obtain ⟨Bp, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hxp.continuousOn
  have hCu₀ : 0 ≤ Cu := (norm_nonneg _).trans (hCu 0 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨C, hC⟩ := exists_forall_norm_frame_le hcyl hG hGi (Cu + 2 * (|Bm| + |Bp|))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans
    (hC (0, 0) ⟨le_rfl, zero_le_one⟩ 0 (by rw [norm_zero]; positivity)).1
  have hεA : 0 < ε / (C * C + 1) / 2 := by positivity
  obtain ⟨ηm, hηm, hcm⟩ := exists_pos_forall_dist_endCoeff_lt ω hJm hHm hxm.continuousOn hεA
  obtain ⟨ηp, hηp, hcp⟩ := exists_pos_forall_dist_endCoeff_lt ω hJp hHp hxp.continuousOn hεA
  obtain ⟨Sm, hSm⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 huxm ηm hηm)
  obtain ⟨Sp, hSp⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 huxp ηp hηp)
  have hT₀ : 0 ≤ max |R| (max (-Sm) Sp) := (abs_nonneg R).trans (le_max_left _ _)
  refine ⟨max |R| (max (-Sm) Sp), le_max_left _ _, fun ⟨s, t⟩ ht ↦ ?_⟩
  have hRT := le_max_left |R| (max (-Sm) Sp)
  have hST := le_max_right |R| (max (-Sm) Sp)
  -- The cut-off map stays in a fixed ball, where the frames are bounded by `C`.
  have hv := norm_cutMap_le (xp := xp) hT₀ (hCu s t ht) (hBm t ht) (hBp t ht)
  obtain ⟨hΦ, hΨ⟩ := hC (s, t) ht _ hv
  -- The structures along `u` and along the cut-off map are close.
  have hA : ‖(J (s, t) (u (s, t))).toLinearMap.toContinuousLinearMap -
      (J (s, t) (cutMap (max |R| (max (-Sm) Sp)) u xm xp (s, t))).toLinearMap.toContinuousLinearMap‖
        ≤ 2 * (ε / (C * C + 1) / 2) := by
    rcases le_or_gt |s| (max |R| (max (-Sm) Sp)) with h | h
    · rw [cutMap_of_abs_le h, sub_self, norm_zero]
      positivity
    rcases lt_abs.1 h with h | h
    · have hu' : dist (u (s, t)) (xp t) < ηp := by
        rw [dist_comm]
        exact hSp s (by linarith [le_max_right (-Sm) Sp]) t ht
      rw [hcyl.almostComplex_eq_of_le (s, t) (by simp only; linarith [le_abs_self R])]
      exact (norm_sub_lt_of_dist_lt ω (fun y hy hd ↦ hcp t ht y 0 hy hd) hηp hu'
        ((dist_cutMap_le_pos hT₀ (z := (s, t)) (by simp only; linarith)).trans_lt hu')).le
    · have hu' : dist (u (s, t)) (xm t) < ηm := by
        rw [dist_comm]
        exact hSm s (by linarith [le_max_left (-Sm) Sp]) t ht
      rw [hcyl.almostComplex_eq_of_le_neg (s, t) (by simp only; linarith [le_abs_self R])]
      exact (norm_sub_lt_of_dist_lt ω (fun y hy hd ↦ hcm t ht y 0 hy hd) hηm hu'
        ((dist_cutMap_le_neg hT₀ (z := (s, t)) (by simp only; linarith)).trans_lt hu')).le
  refine (opNorm_comp_le _ _).trans ?_
  calc _ ≤ C * (2 * (ε / (C * C + 1) / 2) * C) :=
        mul_le_mul hΨ ((opNorm_comp_le _ _).trans (mul_le_mul hA hΦ (norm_nonneg _)
          (by positivity))) (norm_nonneg _) hC₀
    _ ≤ ε := by
        rw [mul_div_cancel₀ _ two_ne_zero, ← mul_assoc, mul_comm C, mul_assoc,
          div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_self_nonneg C]

/-- `D_u` read in a `C²` frame, bounded with its derivative and its inverses, has an essentially
bounded coefficient field when `D_u` has. -/
private theorem memLp_frameCoeff (ω : SymplecticForm F)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {u : ℝ × ℝ → F}
    {Φ : ℝ × ℝ → F →L[ℝ] F} (hΦ : ContDiff ℝ 2 Φ) (hΦi : ∀ z, (Φ z).IsInvertible) {B B' D : ℝ}
    (hB : ∀ z, ‖Φ z‖ ≤ B) (hB' : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B') (hD : ∀ z, ‖(Φ z).inverse‖ ≤ D)
    (hAC : MemLp (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      ∞ stripMeasure) :
    MemLp (frameCoeff ω J Ks Kt u Φ) ∞ stripMeasure := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rw [funext (ω.floerJetCoeff_def _ Ks Kt u)] at hAC
  have hΨL : MemLp (fun z ↦ (Φ z).inverse) ∞ stripMeasure :=
    memLp_top_of_bound (hΦ.clm_inverse hΦi).continuous.aestronglyMeasurable D (ae_of_all _ hD)
  have hM' := (hΨL.clm_comp ∞ hAC).clm_comp ∞
    (StripSobolev.memLp_frameJetCoeff (hΦ.of_le one_le_two) hB hB')
  rwa [funext fun z ↦ StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff (Φ := Φ)
    (Ψ := fun z ↦ (Φ z).inverse) (A := fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap)
    (C := fun z ↦ ω.floerLinearizationCoeff
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z)
    (z := z) (hΦi z).inverse_comp_self] at hM'

/-- The first-order error `frameError` is essentially bounded by `ε` when the operator
`Φ⁻¹ (J(z, u z) - J(z, v z)) Φ` is bounded by `ε` on the strip. -/
private theorem memLp_frameError_and_ae_norm_le {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {u v : ℝ × ℝ → F} {Φ : ℝ × ℝ → F →L[ℝ] F}
    (hJ : Continuous fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hu : Continuous u) (hv : Continuous v) (hΦ : Continuous Φ)
    (hΨ : Continuous fun z ↦ (Φ z).inverse) {ε : ℝ}
    (hN : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖(Φ z).inverse.comp
      (((J z (u z)).toLinearMap.toContinuousLinearMap -
        (J z (v z)).toLinearMap.toContinuousLinearMap).comp (Φ z))‖ ≤ ε) :
    MemLp (frameError J u v Φ) ∞ stripMeasure ∧
      ∀ᵐ z ∂stripMeasure, ‖frameError J u v Φ z‖ ≤ ε := by
  have hLc : Continuous fun z ↦ (Φ z).inverse.comp
      (((J z (u z)).toLinearMap.toContinuousLinearMap -
        (J z (v z)).toLinearMap.toContinuousLinearMap).comp (Φ z)) :=
    hΨ.clm_comp (((hJ.comp (continuous_id.prodMk hu)).sub
      (hJ.comp (continuous_id.prodMk hv))).clm_comp hΦ)
  have hLae : ∀ᵐ z ∂stripMeasure, ‖(Φ z).inverse.comp
      (((J z (u z)).toLinearMap.toContinuousLinearMap -
        (J z (v z)).toLinearMap.toContinuousLinearMap).comp (Φ z))‖ ≤ ε := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
    exact hN z hz.2
  refine ⟨(memLp_top_of_bound hLc.aestronglyMeasurable ε hLae).clm_comp ∞ (memLp_top_const _), ?_⟩
  filter_upwards [hLae] with z hz
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    norm_snd_comp_snd_le).trans hz)

/-- Read in a frame `Φ` carrying `i` to `J(z, v z)`, the operator `D_u` minus its first-order
error `frameError` has the principal part `∂s + i ∂t` of every stationary model. -/
private theorem frameCoeff_sub_frameError_apply_zero (ω : SymplecticForm F)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {u v : ℝ × ℝ → F}
    {Φ : ℝ × ℝ → F →L[ℝ] F} {z : ℝ × ℝ} (hΦi : (Φ z).IsInvertible)
    (hJΦ : ∀ b, J z (v z) (Φ z b) = Φ z (Complex.I • b)) (T : ℝ → F →L[ℝ] F) (a b : F) :
    frameCoeff ω J Ks Kt u Φ z (0, a, b) - frameError J u v Φ z (0, a, b) =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) T z
        (0, a, b) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  simp [frameCoeff, frameError, firstOrderJetCoeff_apply, Floer.stationaryJetCoeff_apply, hJΦ,
    hΦi.inverse_apply_self, AlmostComplexStructure.ofComplexModule_apply]
  abel

omit [FiniteDimensional ℂ F] in
/-- A uniform bound for `s` eventually along `atBot` and `t ∈ [0, 1]` is an almost everywhere
bound on the strip far out on the negative end. -/
private theorem exists_ae_norm_le_of_eventually_atBot {M : ℝ × ℝ → F × F × F →L[ℝ] F} {ε : ℝ}
    (h : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖M (s, t)‖ ≤ ε) :
    ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z‖ ≤ ε := by
  obtain ⟨S, hS⟩ := eventually_atBot.1 h
  refine ⟨-S, ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz hzS
  exact hS z.1 (by linarith) z.2 hz.2

omit [FiniteDimensional ℂ F] in
/-- A uniform bound for `s` eventually along `atTop` and `t ∈ [0, 1]` is an almost everywhere
bound on the strip far out on the positive end. -/
private theorem exists_ae_norm_le_of_eventually_atTop {M : ℝ × ℝ → F × F × F →L[ℝ] F} {ε : ℝ}
    (h : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖M (s, t)‖ ≤ ε) :
    ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z‖ ≤ ε := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 h
  refine ⟨S, ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz hzS
  exact hS z.1 hzS.le z.2 hz.2

/-- Far out on the negative end the data are those of the end, and a map and a frame that are
stationary beyond `-R₁` agree near each point with their loops. -/
private theorem eventually_endData_atBot {E : Type*} {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    {v : ℝ × ℝ → F} {xm : ℝ → F} {Φ : ℝ × ℝ → E} {Φm : ℝ → E} {R₁ : ℝ} (hR₁ : R ≤ R₁)
    (hvm : ∀ s ≤ -R₁, ∀ t, v (s, t) = xm t) (hΦm : ∀ s ≤ -R₁, ∀ t, Φ (s, t) = Φm t) :
    ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t ∧ Ks (s, t) = 0 ∧ Kt (s, t) = Hm t ∧
      (v =ᶠ[𝓝 (s, t)] fun w ↦ xm w.2) ∧ Φ =ᶠ[𝓝 (s, t)] fun w ↦ Φm w.2 :=
  eventually_atBot.2 ⟨-R₁ - 1, fun s hs t ↦
    ⟨hcyl.almostComplex_eq_of_le_neg (s, t) (by simp only; linarith),
      hcyl.hamiltonianS_eq_zero (s, t) fun h ↦ by simp only [mem_Ioo] at h; linarith,
      hcyl.hamiltonianT_eq_of_le_neg (s, t) (by simp only; linarith),
      eventuallyEq_comp_snd_of_lt hvm (by simp only; linarith),
      eventuallyEq_comp_snd_of_lt hΦm (by simp only; linarith)⟩⟩

/-- Far out on the positive end the data are those of the end, and a map and a frame that are
stationary beyond `R₁` agree near each point with their loops. -/
private theorem eventually_endData_atTop {E : Type*} {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    {v : ℝ × ℝ → F} {xp : ℝ → F} {Φ : ℝ × ℝ → E} {Φp : ℝ → E} {R₁ : ℝ} (hR₁ : R ≤ R₁)
    (hvp : ∀ s, R₁ ≤ s → ∀ t, v (s, t) = xp t) (hΦp : ∀ s, R₁ ≤ s → ∀ t, Φ (s, t) = Φp t) :
    ∀ᶠ s in atTop, ∀ t, J (s, t) = Jp t ∧ Ks (s, t) = 0 ∧ Kt (s, t) = Hp t ∧
      (v =ᶠ[𝓝 (s, t)] fun w ↦ xp w.2) ∧ Φ =ᶠ[𝓝 (s, t)] fun w ↦ Φp w.2 :=
  eventually_atTop.2 ⟨R₁ + 1, fun s hs t ↦
    ⟨hcyl.almostComplex_eq_of_le (s, t) (by simp only; linarith),
      hcyl.hamiltonianS_eq_zero (s, t) fun h ↦ by simp only [mem_Ioo] at h; linarith,
      hcyl.hamiltonianT_eq_of_le (s, t) (by simp only; linarith),
      eventuallyEq_comp_snd_of_gt hvp (by simp only; linarith),
      eventuallyEq_comp_snd_of_gt hΦp (by simp only; linarith)⟩⟩

/-- **`D_u` read in the frames along a nearby map.** Let `v` be a `C²` map of period one in `t`,
equal to the orbit `x₋` for `s ≤ -R₁` and to `x₊` for `s ≥ R₁`, and let `Φ = G (J(z, v z))` be the
unitary frames along it, which carry `i` to `J(z, v z)`. Read in `Φ`, the linearized operator
`D_u` is `M + N`: an operator `M` with the principal part `∂s + i ∂t` of the stationary models at
the ends and asymptotic to them, and the first-order error `N = frameError`. If `‖N‖ ≤ ε` on the
strip, where `ε` is the bound of
`TauCeti.CylinderSobolev.exists_pos_forall_isFredholm_jetOperator_comp_subtypeL` for the
models, then `D_u` is Fredholm on `W^{1,p}`. -/
private theorem isFredholm_floerSobolevOperator_of_norm_frameError_le (ω : SymplecticForm F)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : Continuous fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hu : ContDiff ℝ 1 u)
    {G : AlmostComplexStructure F → F →L[ℝ] F}
    (hG : ContDiff ℝ 2 fun q : (ℝ × ℝ) × F ↦ G (J q.1 q.2))
    (hGi : ∀ z y, (G (J z y)).IsInvertible ∧ ∀ w, J z y (G (J z y) w) = G (J z y) (Complex.I • w))
    (hJm : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHm : ContDiff ℝ 2 (uncurry Hm)) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hJp : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHp : ContDiff ℝ 2 (uncurry Hp)) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {Tm Tp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hTm : (fun t : ℝ ↦ Tm t) = trivializedCoeff (fun t ↦ G (Jm t (xm t))) fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        (0 : ℝ) • (Jm t (xm t)).toLinearMap.toContinuousLinearMap)
    (hTp : (fun t : ℝ ↦ Tp t) = trivializedCoeff (fun t ↦ G (Jp t (xp t))) fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        (0 : ℝ) • (Jp t (xp t)).toLinearMap.toContinuousLinearMap)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ℝ}
    (hfred : ∀ M N : ℝ × ℝ → F × F × F →L[ℝ] F, MemLp M ∞ stripMeasure →
      MemLp N ∞ stripMeasure →
      (∀ᵐ z ∂stripMeasure, ∀ a b : F, M z (0, a, b) - N z (0, a, b) = Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ Tm t) z (0, a, b)) →
      (∀ᵐ z ∂stripMeasure, ∀ a b : F, M z (0, a, b) - N z (0, a, b) = Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ Tp t) z (0, a, b)) →
      (∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z - N z - Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ Tm t) z‖ ≤ ε) →
      (∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z - N z - Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ Tp t) z‖ ≤ ε) →
      (∀ᵐ z ∂stripMeasure, ‖N z‖ ≤ ε) →
      ((jetOperator p stripMeasure M).comp (W1p F p).subtypeL).IsFredholm)
    {v : ℝ × ℝ → F} (hv : ContDiff ℝ 2 v) (hvper : ∀ s t, v (s, t + 1) = v (s, t)) {R₁ : ℝ}
    (hR₁ : R ≤ R₁) (hvm : ∀ s ≤ -R₁, ∀ t, v (s, t) = xm t)
    (hvp : ∀ s, R₁ ≤ s → ∀ t, v (s, t) = xp t)
    (hN : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖(G (J z (v z))).inverse.comp
      (((J z (u z)).toLinearMap.toContinuousLinearMap -
        (J z (v z)).toLinearMap.toContinuousLinearMap).comp (G (J z (v z))))‖ ≤ ε) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  set Φ : ℝ × ℝ → F →L[ℝ] F := fun z ↦ G (J z (v z)) with hΦ_def
  have hΦ : ContDiff ℝ 2 Φ := hG.comp (contDiff_id.prodMk hv)
  have hΦi (z : ℝ × ℝ) : (Φ z).IsInvertible := (hGi z (v z)).1
  have hΦp (s t : ℝ) : Φ (s, t + 1) = Φ (s, t) := by simp only [Φ, hJper, hvper]
  have hΦm (s : ℝ) (hs : s ≤ -R₁) (t : ℝ) : Φ (s, t) = G (Jm t (xm t)) := by
    simp only [Φ, hcyl.almostComplex_eq_of_le_neg (s, t) (by simp only; linarith), hvm s hs]
  have hΦp' (s : ℝ) (hs : R₁ ≤ s) (t : ℝ) : Φ (s, t) = G (Jp t (xp t)) := by
    simp only [Φ, hcyl.almostComplex_eq_of_le (s, t) (by simp only; linarith), hvp s hs]
  obtain ⟨B, B', D, hB, hB', hD⟩ := exists_forall_norm_le_of_eq_comp_snd (hΦ.of_le one_le_two)
    hΦi hΦp (R := R₁) (fun s hs t ↦ (hΦm s hs t).trans (hΦm (-R₁) le_rfl t).symm)
    (fun s hs t ↦ (hΦp' s hs t).trans (hΦp' R₁ le_rfl t).symm)
  -- `D_u` is Fredholm exactly when it is read in the frames `Φ`.
  have hAC := ω.memLp_floerJetCoeff_of_cylindrical hcyl hu hHm hJm huxm hδm hHp hJp huxp hδp
  have hMf := memLp_frameCoeff ω hΦ hΦi hB hB' hD hAC
  rw [funext (ω.floerJetCoeff_def _ Ks Kt u)] at hAC
  rw [floerSobolevOperator_def, funext (ω.floerJetCoeff_def _ Ks Kt u),
    ← isFredholm_jetOperator_firstOrderJetCoeff_frame_iff hΦ hΦp hB hB' (hΦ.clm_inverse hΦi) hD
      (fun z ↦ (hΦi z).inverse_comp_self) (fun z ↦ (hΦi z).self_comp_inverse) hAC]
  -- Read in the frames it is `frameCoeff`, which differs by the small error `frameError` from an
  -- operator with the principal part of the models and asymptotic to them.
  obtain ⟨hNm, hNae⟩ := memLp_frameError_and_ae_norm_le hJ hu.continuous hv.continuous
    hΦ.continuous (hΦ.clm_inverse hΦi).continuous hN
  have hΦmJ (t : ℝ) (w : F) :
      Jm t (xm t) (G (Jm t (xm t)) w) = G (Jm t (xm t)) (Complex.I • w) := by
    have h := (hGi (-R₁, t) (xm t)).2 w
    rwa [hcyl.almostComplex_eq_of_le_neg (-R₁, t) (by simp only; linarith)] at h
  have hΦpJ (t : ℝ) (w : F) :
      Jp t (xp t) (G (Jp t (xp t)) w) = G (Jp t (xp t)) (Complex.I • w) := by
    have h := (hGi (R₁, t) (xp t)).2 w
    rwa [hcyl.almostComplex_eq_of_le (R₁, t) (by simp only; linarith)] at h
  have hendm := eventually_endData_atBot hcyl hR₁ hvm hΦm
  have hendp := eventually_endData_atTop hcyl hR₁ hvp hΦp'
  rw [hTm, hTp] at hfred
  -- `frameCoeff` unfolds to the coefficient field that the change of frame produced; naming it
  -- lets the error `frameError` and the asymptotics of `frameCoeff - frameError` be stated.
  change ((jetOperator p stripMeasure (frameCoeff ω J Ks Kt u Φ)).comp
    (W1p F p).subtypeL).IsFredholm
  exact hfred _ _ hMf hNm
    (.of_forall fun z a b ↦ frameCoeff_sub_frameError_apply_zero ω (hΦi z) (hGi z (v z)).2 _ a b)
    (.of_forall fun z a b ↦ frameCoeff_sub_frameError_apply_zero ω (hΦi z) (hGi z (v z)).2 _ a b)
    (fun ε' hε' ↦ exists_ae_norm_le_of_eventually_atBot
      (eventually_norm_frameCoeff_sub_frameError_sub_stationaryJetCoeff_le ω hJm hHm hxm
        (fun t ↦ hΦm (-R₁) le_rfl t ▸ hΦi _) hΦmJ huxm hδm hB hB' hD hendm hε'))
    (fun ε' hε' ↦ exists_ae_norm_le_of_eventually_atTop
      (eventually_norm_frameCoeff_sub_frameError_sub_stationaryJetCoeff_le ω hJp hHp hxp
        (fun t ↦ hΦp' R₁ le_rfl t ▸ hΦi _) hΦpJ huxp hδp hB hB' hD hendp hε'))
    hNae

end NearbyFrameFredholm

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

/-- **The model at an end, in unitary frames.** Let the structures `J_t = J(b, t)` of an end be
slices of a `C²` family of compatible structures of period one in `t`, with unitary frames `G`,
and let `x` be a one-periodic orbit of the end Hamiltonian `H` with `x(0)` a nondegenerate fixed
point of the time-one map. Then `S_t = dX_{H_t}(x(t))` read in the loop of frames
`G (J_t(x(t)))` is a loop `T`, and `∂s + i (∂t - T_t)` is invertible on `W^{1,p}` for
`2 ≤ p < ∞`. -/
private theorem exists_loop_isInvertible_of_unitaryFrame (ω : SymplecticForm F)
    {G : AlmostComplexStructure F → F →L[ℝ] F} {J : ℝ × ℝ → F → AlmostComplexStructure F}
    (hG : ContDiff ℝ 2 fun q : (ℝ × ℝ) × F ↦ G (J q.1 q.2))
    (hGi : ∀ J', ω.Compatible J' → (G J').IsInvertible ∧
      (∀ v, J' (G J' v) = G J' (Complex.I • v)) ∧
        ∀ v w, ω (G J' v) (G J' w) = (inner ℂ v w).im)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJc : ∀ z y, ω.Compatible (J z y))
    {Je : ℝ → F → AlmostComplexStructure F} {b : ℝ} (hb : ∀ t, J (b, t) = Je t) {H : ℝ → F → ℝ}
    {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F), (fun t : ℝ ↦ T t) =
        trivializedCoeff (fun t ↦ G (Je t (x t))) (fun t ↦
          fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
            (0 : ℝ) • (Je t (x t)).toLinearMap.toContinuousLinearMap) ∧
      ((jetOperator p stripMeasure (Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
          (W1p F p).subtypeL).IsInvertible := by
  have hx₂ : ContDiff ℝ 2 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hH.of_le (by norm_num)) hx
  have hJec (t : ℝ) : ω.Compatible (Je t (x t)) := hb t ▸ hJc (b, t) (x t)
  have hJeper (t : ℝ) : Je (t + 1) = Je t := by rw [← hb, ← hb, hJper]
  -- The loop of frames is a slice of the frames of the family.
  have hΦ : ContDiff ℝ 2 fun t ↦ G (Je t (x t)) := by
    have heq : (fun t ↦ G (Je t (x t))) =
        (fun q : (ℝ × ℝ) × F ↦ G (J q.1 q.2)) ∘ fun t ↦ ((b, t), x t) :=
      funext fun t ↦ by simp [hb]
    rw [heq]
    exact hG.comp ((contDiff_const.prodMk contDiff_id).prodMk hx₂)
  exact exists_loop_isInvertible_jetOperator_stationaryJetCoeff ω hH hHper hx hxper
    (Je := fun t ↦ Je t (x t)) hΦ (fun t ↦ by simp only [hJeper, hxper t])
    (fun t ↦ (hGi _ (hJec t)).1) (fun t ↦ (hGi _ (hJec t)).2.2) (fun t ↦ (hGi _ (hJec t)).2.1)
    (fun t ↦ by simp only [hJeper, hxper t])
    (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt hX
      (hH.of_le (by norm_num)) hx hnd _) hp hpt

/-- **The linearized Floer operator on the cylinder is Fredholm on `W^{1,p}` for every compatible
almost complex structure.** Let `F` be a finite-dimensional complex inner product space whose
symplectic form `ω` is `Im ⟪·, ·⟫`, and let the Floer data `(J, K_s, K_t)` be `C²`, with `J` of
period one in `t` and compatible with `ω`, and cylindrical near the ends: equal to
`(J₋_t, 0, H₋_t)` for `s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`. Let `H±` be one-periodic,
jointly `C³` time-dependent Hamiltonians whose suspended vector fields are globally Lipschitz, and
let `x±` be one-periodic orbits of `H±` with `x±(0)` a nondegenerate fixed point of the time-one
map. If `u` is a `C²` map of period one in `t` whose loops converge uniformly to `x₋` at `-∞` and
to `x₊` at `+∞`, with slice defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the
corresponding end, then for every `2 ≤ p < ∞` the realization
`D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` of the linearized Floer operator is Fredholm.

For `p = 2` and `C¹` data and maps this is
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`; for `p > 2`
it is the Fredholm property of the derivative of the nonlinear Floer section on `W^{1,p}`. -/
theorem isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJc : ∀ z y, ω.Compatible (J z y))
    (hu : ContDiff ℝ 2 u) (hup : ∀ s t, u (s, t + 1) = u (s, t))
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
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨G, hGs, hG⟩ := exists_unitaryFrame ω hω
  have hGJ := hGs (K := fun q ↦ J q.1 q.2) hJ fun q ↦ hJc q.1 q.2
  have hJm (t : ℝ) : J (-R, t) = Jm t := hcyl.almostComplex_eq_of_le_neg (-R, t) le_rfl
  have hJp (t : ℝ) : J (R, t) = Jp t := hcyl.almostComplex_eq_of_le (R, t) le_rfl
  -- The invertible models at the ends, and the bound `ε` of the parametrix built from them.
  obtain ⟨Tm, hTm, hDm⟩ := exists_loop_isInvertible_of_unitaryFrame ω hGJ hG hJper hJc hJm hXm
    hHm hHmper hxm hxmper hndm hp hpt
  obtain ⟨Tp, hTp, hDp⟩ := exists_loop_isInvertible_of_unitaryFrame ω hGJ hG hJper hJc hJp hXp
    hHp hHpper hxp hxpper hndp hp hpt
  obtain ⟨ε, hε, hfred⟩ := exists_pos_forall_isFredholm_jetOperator_comp_subtypeL hpt
    (Floer.memLp_stationaryJetCoeff continuous_const
      ((map_continuous Tm).comp (AddCircle.continuous_mk' 1)))
    (Floer.memLp_stationaryJetCoeff continuous_const
      ((map_continuous Tp).comp (AddCircle.continuous_mk' 1))) hDm hDp
  -- The structures of the ends are `C²`, as slices of `J`.
  have hJe {Je : ℝ → F → AlmostComplexStructure F} (b : ℝ) (hb : ∀ t, J (b, t) = Je t) :
      ContDiff ℝ 1 fun q : ℝ × F ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap := by
    have heq : (fun q : ℝ × F ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) =
        (fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ∘
          fun q : ℝ × F ↦ ((b, q.1), q.2) := funext fun q ↦ by simp [hb]
    rw [heq]
    exact (hJ.of_le one_le_two).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hxm₂ : ContDiff ℝ 2 xm :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHm.of_le (by norm_num)) hxm
  have hxp₂ : ContDiff ℝ 2 xp :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHp.of_le (by norm_num)) hxp
  -- Cut `u` off to the orbits far enough out that the frames along the cut-off map read `D_u`
  -- with a first-order error below `ε`.
  obtain ⟨T, hRT, hT⟩ := exists_forall_norm_frameError_cutMap_le ω hcyl hGJ
    (fun z y ↦ (hG _ (hJc z y)).1) hu.continuous (hJe (-R) hJm) (hHm.of_le (by norm_num))
    hxm₂.continuous huxm (hJe R hJp) (hHp.of_le (by norm_num)) hxp₂.continuous huxp hε
  have hT₀ : 0 ≤ T := (abs_nonneg R).trans hRT
  exact isFredholm_floerSobolevOperator_of_norm_frameError_le ω hcyl hJ.continuous hJper
    (hu.of_le one_le_two) hGJ (fun z y ↦ ⟨(hG _ (hJc z y)).1, (hG _ (hJc z y)).2.1⟩)
    (hJe (-R) hJm) (hHm.of_le (by norm_num)) hxm huxm hδm (hJe R hJp) (hHp.of_le (by norm_num))
    hxp huxp hδp hTm hTp hfred (contDiff_cutMap hu hxm₂ hxp₂ T)
    (cutMap_periodic hup hxmper hxpper T)
    (R₁ := T + 1) (by linarith [le_abs_self R]) (fun s hs t ↦ cutMap_of_le_neg hT₀ hs t)
    (fun s hs t ↦ cutMap_of_le hT₀ hs t) hT

end Compatible

end TauCeti.SymplecticForm
