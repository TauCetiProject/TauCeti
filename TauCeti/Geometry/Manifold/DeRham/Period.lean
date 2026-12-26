/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DeRham.PathIntegral
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Monodromy
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Integrals of closed `1`-forms along continuous paths, and periods

A closed `C¹` `1`-form `φ` can be integrated along every continuous path, and the integral only
depends on the homotopy class of the path relative to its endpoints. The integral along a path
`γ` from `x` to `y` is `TauCeti.pathClassIntegral φ γ`. It is computed by lifting `γ` to the
covering space `TauCeti.PrimitiveSpace φ` of local primitives: a lift is a primitive of `φ` along
the path, and the integral is the change of its value (`TauCeti.pathClassIntegral_mk_eq_sub`).
Equivalently, the monodromy of the covering along `γ` translates values by the integral
(`TauCeti.PrimitiveSpace.value_monodromy`), which gives homotopy invariance for free. On the
class of a path `γ` it is the integral `TauCeti.monodromyIntegral φ γ` of a `1`-form with local
primitives along `γ` (`TauCeti.monodromyIntegral_eq_pathClassIntegral`).

The integral is additive under concatenation (`TauCeti.pathClassIntegral_trans`), linear in the
form (`TauCeti.pathClassIntegral_smul_add_smul`), natural in the coefficients
(`TauCeti.pathClassIntegral_mapCoeff`), equal to the endpoint difference of a primitive
for exact forms (`TauCeti.pathClassIntegral_mextDeriv_ofFunction`), and equal to the line integral
`TauCeti.pathIntegral` along `C¹` curves (`TauCeti.pathClassIntegral_mk_eq_pathIntegral`, and
`TauCeti.pathClassIntegral_mk_eq_pathIntegral_of_eq_mul_add` over an interval `[a, b]`).

On loops at `x` it is the **period homomorphism** `TauCeti.periodHom φ x` from the fundamental
group to the coefficients. For smooth real closed forms it only depends on the de Rham class, and on
a connected manifold a closed form is exact exactly when all its periods vanish
(`TauCeti.mem_exactForms_one_iff_periodHom_eq_zero`). Hence the periods give an injective linear
map `TauCeti.deRhamCohomology.period` from `H¹_dR(M)` to the homomorphisms `π₁(M, x) → ℝ`. When
`H¹_dR(M)` is finite-dimensional, finitely many smooth loops already suffice: every linear
functional on `H¹_dR(M)` is a finite combination of line integrals along smooth loops at a base
point (`TauCeti.deRhamCohomology.exists_apply_mk_eq_sum_pathIntegral`). Without connectedness the
same holds with smooth loops based anywhere
(`TauCeti.deRhamCohomology.exists_apply_mk_eq_sum_loop_pathIntegral`). So the coordinates of the
de Rham classes of a family of closed forms depend smoothly on a parameter as soon as its line
integrals along smooth loops do.

Periods are natural under pullback: the integral of `f^* θ` along `γ` is the integral of `θ` along
`f ∘ γ` (`TauCeti.pathClassIntegral_mpullback`), so the periods of `f^* θ` at `x` are those of `θ`
at `f x` composed with `f_* : π₁(M, x) → π₁(M', f x)` (`TauCeti.periodHom_mpullback`,
`TauCeti.deRhamCohomology.period_map`). Consequently, for a smooth map `f` from a connected
manifold, `f^* θ` is exact exactly when the periods of `θ` vanish on the image of `f_*`
(`TauCeti.mpullback_mem_exactForms_one_iff_periodHom_map_eq_zero`). For a covering map this image
is the subgroup of loops lifting to loops, so this decides which covers make a closed form exact.

## Main declarations

* `TauCeti.pathClassIntegral φ γ`: the integral of a closed `C¹` `1`-form along a homotopy class
  of paths.
* `TauCeti.monodromyIntegral_eq_pathClassIntegral`: on the class of a path it is the integral
  along the path of a form with local primitives.
* `TauCeti.tendsto_pathIntegral_pathClassIntegral`: along a `C¹` curve on the real line with
  limits at both ends, the line integrals over growing intervals tend to the integral along the path
  class.
* `TauCeti.periodHom φ x`: the period homomorphism of `φ` on the fundamental group at `x`.
* `TauCeti.mem_exactForms_one_iff_periodHom_eq_zero`: a closed smooth real `1`-form on a connected
  manifold is exact exactly when its periods vanish.
* `TauCeti.deRhamCohomology.period`: the periods of de Rham classes in degree one, an injective
  linear map on a connected manifold.
* `TauCeti.deRhamCohomology.exists_apply_mk_eq_sum_pathIntegral`: on a connected manifold with
  finite-dimensional `H¹_dR(M)`, every linear functional on `H¹_dR(M)` is a finite combination of
  line integrals along smooth loops at a base point.
* `TauCeti.deRhamCohomology.exists_apply_mk_eq_sum_loop_pathIntegral`: on any manifold with
  finite-dimensional `H¹_dR(M)`, every linear functional on `H¹_dR(M)` is a finite combination of
  line integrals along smooth loops.
* `TauCeti.pathClassIntegral_mapCoeff`: integration commutes with continuous linear maps of the
  coefficients.
* `TauCeti.pathClassIntegral_mpullback`, `TauCeti.periodHom_mpullback`,
  `TauCeti.deRhamCohomology.period_map`: naturality of integrals and periods under pullback.
* `TauCeti.pathClassIntegral_mk_map_eq_sub_of_isPrimitiveOn_mpullback`: if the pullback of a
  closed form has a global primitive `g`, its integral along the image of a path is the change of
  `g` along the path.
* `TauCeti.mpullback_mem_exactForms_one_iff_periodHom_map_eq_zero`: the pullback of a closed form
  along a smooth map from a connected manifold is exact exactly when the periods vanish on the
  image of the fundamental group.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section *Conservative
  Covector Fields*, and Chapter 17.
* Allen Hatcher, *Algebraic Topology*, Section 1.3 (path lifting and monodromy).
* M. Farber, *Topology of Closed One-Forms*, Section 1.1 (the homomorphism of periods).
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [CompleteSpace F]
  {φ ψ : RoughForm I M F 1} {x y z : M}

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [FiniteDimensional ℝ E'] [T2Space M'] [IsManifold I' ∞ M'] {θ : RoughForm I' M' F 1} {f : M → M'}

open Classical in
/-- The integral of a closed `C¹` `1`-form `φ` along a homotopy class `γ` of paths from `x` to `y`:
the value at the end of the lift of `γ` to the covering space of local primitives of `φ` which
starts at `x` with value `0`. It is `0` when `φ` is not a closed `C¹` form. -/
def pathClassIntegral (φ : RoughForm I M F 1) (γ : Path.Homotopic.Quotient x y) : F :=
  if h : IsSmoothForm I 1 φ ∧ mextDeriv φ = 0 then
    PrimitiveSpace.value φ ((PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl h.1 h.2).monodromy
      γ ⟨PrimitiveSpace.graph φ 0 x, PrimitiveSpace.proj_graph x⟩)
  else 0

/-- The integral of a form which is not a closed `C¹` form is `0` by convention. -/
theorem pathClassIntegral_undef (h : ¬(IsSmoothForm I 1 φ ∧ mextDeriv φ = 0))
    (γ : Path.Homotopic.Quotient x y) : pathClassIntegral φ γ = 0 :=
  dite_eq_right h

/-- **Path classes and continuous paths.** For a closed `C¹` form, the integral along the class of
a path is the integral `TauCeti.monodromyIntegral` along the path, both being the change of value
along a lift to the covering space of local primitives. -/
theorem monodromyIntegral_eq_pathClassIntegral (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (γ : Path x y) :
    monodromyIntegral φ γ = pathClassIntegral φ (.mk γ) := by
  have hp := PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hφ hclosed
  obtain ⟨Γ, hΓγ, hΓ0⟩ :=
    hp.exists_path_lifts γ.toContinuousMap (PrimitiveSpace.graph φ 0 x) (by simp)
  rw [pathClassIntegral, dite_eq_left (⟨hφ, hclosed⟩ : IsSmoothForm I 1 φ ∧ mextDeriv φ = 0),
    hp.monodromy_eq_apply_one hΓγ hΓ0, monodromyIntegral_eq_sub
      (forall_exists_isPrimitiveOn le_rfl hφ hclosed) Γ.continuous (congrFun hΓγ), hΓ0]
  simp

/-- **Integration along a lift.** If `Γ` is a continuous lift of the path `γ` to the covering space
of local primitives of a closed `C¹` form `φ`, then the integral of `φ` along `γ` is the change of
the value of `Γ`. -/
theorem pathClassIntegral_mk_eq_sub (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    {γ : Path x y} {Γ : unitInterval → PrimitiveSpace φ} (hΓ : Continuous Γ)
    (hΓγ : ∀ t, PrimitiveSpace.proj φ (Γ t) = γ t) :
    pathClassIntegral φ (.mk γ) = PrimitiveSpace.value φ (Γ 1) - PrimitiveSpace.value φ (Γ 0) := by
  rw [← monodromyIntegral_eq_pathClassIntegral hφ hclosed]
  exact monodromyIntegral_eq_sub (forall_exists_isPrimitiveOn le_rfl hφ hclosed) hΓ hΓγ

/-- **Integration inside the domain of a primitive.** The integral of a closed `C¹` form along a
path inside an open set `U` is the difference of the values at the endpoints of any primitive of
the form on `U`. -/
theorem pathClassIntegral_mk_eq_sub_of_isPrimitiveOn (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {g : M → F} {U : Set M} (hgU : IsPrimitiveOn φ g U)
    (γ : Path x y) (hγU : ∀ t, γ t ∈ U) :
    pathClassIntegral φ (.mk γ) = g y - g x := by
  rw [← monodromyIntegral_eq_pathClassIntegral hφ hclosed]
  exact hgU.monodromyIntegral_eq_sub (forall_exists_isPrimitiveOn le_rfl hφ hclosed) hγU

/-- The monodromy of the covering space of local primitives along `γ` translates values by the
integral of `φ` along `γ`. -/
theorem PrimitiveSpace.value_monodromy (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (γ : Path.Homotopic.Quotient x y) (e : PrimitiveSpace.proj φ ⁻¹' {x}) :
    PrimitiveSpace.value φ
        ((PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hφ hclosed).monodromy γ e) =
      PrimitiveSpace.value φ e + pathClassIntegral φ γ := by
  have hp := PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hφ hclosed
  induction γ with | mk γ =>
  have he : γ 0 = PrimitiveSpace.proj φ e := γ.source.trans e.property.symm
  rw [pathClassIntegral_mk_eq_sub hφ hclosed (hp.liftPath γ.toContinuousMap e he).continuous
    (fun t ↦ congrFun (hp.liftPath_lifts γ.toContinuousMap e he) t), hp.liftPath_zero,
    ← hp.coe_monodromy_mk γ e]
  abel

/-- The integral along a constant path vanishes. -/
@[simp]
theorem pathClassIntegral_refl (x : M) :
    pathClassIntegral φ (.refl x) = 0 := by
  by_cases h : IsSmoothForm I 1 φ ∧ mextDeriv φ = 0
  · have e := PrimitiveSpace.value_monodromy h.1 h.2 (.refl x)
      ⟨PrimitiveSpace.graph φ 0 x, PrimitiveSpace.proj_graph x⟩
    rw [(PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl h.1 h.2).monodromy_refl, id,
      PrimitiveSpace.value_graph] at e
    simpa using e.symm
  · exact pathClassIntegral_undef h _

/-- Casting the endpoints of a path class does not change the integral. -/
@[simp]
theorem pathClassIntegral_cast (γ : Path.Homotopic.Quotient x y) {x' y' : M} (hx : x' = x)
    (hy : y' = y) : pathClassIntegral φ (γ.cast hx hy) = pathClassIntegral φ γ := by
  subst hx hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The integral along a concatenation of paths is the sum of the integrals. -/
@[simp]
theorem pathClassIntegral_trans (γ : Path.Homotopic.Quotient x y)
    (γ' : Path.Homotopic.Quotient y z) :
    pathClassIntegral φ (γ.trans γ') = pathClassIntegral φ γ + pathClassIntegral φ γ' := by
  by_cases h : IsSmoothForm I 1 φ ∧ mextDeriv φ = 0
  · have hp := PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl h.1 h.2
    have e := PrimitiveSpace.value_monodromy h.1 h.2 (γ.trans γ')
      ⟨PrimitiveSpace.graph φ 0 x, PrimitiveSpace.proj_graph x⟩
    rw [hp.monodromy_trans_apply, PrimitiveSpace.value_monodromy h.1 h.2,
      PrimitiveSpace.value_monodromy h.1 h.2] at e
    simpa using e.symm
  · simp [pathClassIntegral_undef h]

/-- The integral along the reversed path is the negative of the integral. -/
@[simp]
theorem pathClassIntegral_symm (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral φ γ.symm = -pathClassIntegral φ γ := by
  rw [eq_neg_iff_add_eq_zero, ← pathClassIntegral_trans, Path.Homotopic.Quotient.symm_trans,
    pathClassIntegral_refl]

/-- **The fundamental theorem of calculus for path classes.** The integral of the differential of
a `C²` function along a path class is the difference of the values of the function at the
endpoints. -/
theorem pathClassIntegral_mextDeriv_ofFunction {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) 2 g)
    (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral (mextDeriv (RoughForm.ofFunction I g)) γ = g y - g x := by
  induction γ with | mk γ =>
  set φ := mextDeriv (RoughForm.ofFunction I g)
  have hφ : IsSmoothForm I 1 φ :=
    isSmoothForm_mextDeriv (isSmoothForm_ofFunction_iff.mpr hg) (by norm_num)
  have hgU : IsPrimitiveOn φ g univ :=
    isPrimitiveOn_univ_of_mextDeriv_eq (hg.mdifferentiable (by norm_num)) rfl
  exact pathClassIntegral_mk_eq_sub_of_isPrimitiveOn hφ (mextDeriv_mextDeriv_ofFunction hg) hgU γ
    fun _ ↦ mem_univ _

/-- **The fundamental theorem of calculus for path classes**, for a `C²` form `ψ` of degree zero:
the integral of `dψ` along a path class is the difference of the values of `ψ` at the
endpoints. -/
theorem pathClassIntegral_mextDeriv {ψ : RoughForm I M F 0} (hψ : IsSmoothForm I 2 ψ)
    (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral (mextDeriv ψ) γ = ψ y 0 - ψ x 0 := by
  rw [RoughForm.eq_ofFunction ψ, isSmoothForm_ofFunction_iff] at hψ
  have h := pathClassIntegral_mextDeriv_ofFunction hψ γ
  rwa [← RoughForm.eq_ofFunction] at h

/-- **Path classes of smooth curves.** The integral of a closed `C¹` form along the class of a
path which follows a `C¹` curve `c` is the line integral along `c`. -/
theorem pathClassIntegral_mk_eq_pathIntegral (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) {γ : Path x y}
    (hγ : ∀ t : unitInterval, γ t = c t) : pathClassIntegral φ (.mk γ) = pathIntegral φ c 0 1 := by
  rw [← monodromyIntegral_eq_pathClassIntegral hφ hclosed]
  exact monodromyIntegral_eq_pathIntegral
    (forall_exists_isPrimitiveOn le_rfl hφ hclosed) (hφ.of_le (by norm_num)) hc hγ

/-- **Path classes of reparametrized smooth curves.** The integral of a closed `C¹` form along the
class of a path which follows a `C¹` curve `c` over `[a, b]`, reparametrized affinely by `[0, 1]`,
is the line integral along `c` from `a` to `b`. -/
theorem pathClassIntegral_mk_eq_pathIntegral_of_eq_mul_add (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) {a b : ℝ}
    {γ : Path x y} (hγ : ∀ t : unitInterval, γ t = c ((b - a) * t + a)) :
    pathClassIntegral φ (.mk γ) = pathIntegral φ c a b := by
  have hc' : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t : ℝ ↦ c ((b - a) * t + a) :=
    hc.comp (contMDiff_iff_contDiff.mpr ((contDiff_const.mul contDiff_id).add contDiff_const))
  rw [pathClassIntegral_mk_eq_pathIntegral hφ hclosed hc' hγ,
    pathIntegral_comp_mul_add (hφ.of_le (by norm_num)) hc (b - a) a 0 1]
  simp

/-- **Path classes of curves on the real line with limits at both ends.** Let `c : ℝ → M` be a `C¹`
curve and `γ` a path which passes through `c t` at the sigmoid of `t`, such as the path
`Path.ofTendstoAtBotAtTop` from the limit of `c` at `-∞` to its limit at `+∞`. The line integrals of
a closed `C¹` form along `c` from `a` to `b` tend to its integral along the class of `γ` as
`a → -∞` and `b → +∞`. No bound on the velocity of `c` near its ends is needed. -/
theorem tendsto_pathIntegral_pathClassIntegral (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) {γ : Path x y}
    (hγ : ∀ t, γ (unitInterval.sigmoid t) = c t) {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) :
    Tendsto (fun i ↦ pathIntegral φ c (a i) (b i)) l (𝓝 (pathClassIntegral φ (.mk γ))) := by
  obtain ⟨Γ, hΓγ, -⟩ := (PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hφ hclosed
    ).exists_path_lifts γ.toContinuousMap (PrimitiveSpace.graph φ 0 x) (by simp)
  -- The line integral of `φ` along `c` from `a` to `b` is the change of value along the lift `Γ`.
  have hval (a b : ℝ) : pathIntegral φ c a b =
      PrimitiveSpace.value φ (Γ (unitInterval.sigmoid b)) -
        PrimitiveSpace.value φ (Γ (unitInterval.sigmoid a)) := by
    let δ : Path (c a) (c b) :=
      { toFun := fun t ↦ c ((b - a) * t + a)
        continuous_toFun := by have := hc.continuous; fun_prop
        source' := by simp
        target' := by simp }
    rw [← pathClassIntegral_mk_eq_pathIntegral_of_eq_mul_add hφ hclosed hc (γ := δ) fun _ ↦ rfl,
      pathClassIntegral_mk_eq_sub hφ hclosed
        (Γ := fun t ↦ Γ (unitInterval.sigmoid ((b - a) * t + a)))
        (Γ.continuous.comp (unitInterval.continuous_sigmoid.comp (by fun_prop)))
        fun t ↦ (congrFun hΓγ _).trans (hγ _)]
    simp
  have hlim : Continuous fun t ↦ PrimitiveSpace.value φ (Γ t) :=
    (PrimitiveSpace.continuous_value le_rfl hφ hclosed).comp Γ.continuous
  rw [pathClassIntegral_mk_eq_sub hφ hclosed Γ.continuous (congrFun hΓγ)]
  simp only [hval]
  exact ((hlim.tendsto 1).comp (unitInterval.tendsto_sigmoid_atTop.comp hb)).sub
    ((hlim.tendsto 0).comp (unitInterval.tendsto_sigmoid_atBot.comp ha))

/-- Paths which agree pointwise have the same integral, even when their endpoints are written
differently. -/
theorem pathClassIntegral_mk_eq_of_apply_eq {x' y' : M} (γ : Path x y) (γ' : Path x' y')
    (h : ∀ t, γ t = γ' t) : pathClassIntegral φ (.mk γ) = pathClassIntegral φ (.mk γ') := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  rw [Path.ext (funext h)]

/-! ### Linearity in the form -/

/-- Integration along path classes is linear in the closed `C¹` form. -/
theorem pathClassIntegral_smul_add_smul (hφ : IsSmoothForm I 1 φ) (hφc : mextDeriv φ = 0)
    (hψ : IsSmoothForm I 1 ψ) (hψc : mextDeriv ψ = 0) (a b : ℝ)
    (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral (a • φ + b • ψ) γ =
      a • pathClassIntegral φ γ + b • pathClassIntegral ψ γ := by
  induction γ with | mk γ =>
  have hpφ := PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hφ hφc
  have hpψ := PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hψ hψc
  -- lifts of `γ` for `φ` and for `ψ`
  obtain ⟨Γ, hΓγ, -⟩ := hpφ.exists_path_lifts γ.toContinuousMap (PrimitiveSpace.graph φ 0 x)
    (by simp)
  obtain ⟨Δ, hΔγ, -⟩ := hpψ.exists_path_lifts γ.toContinuousMap (PrimitiveSpace.graph ψ 0 x)
    (by simp)
  have hΓγ' (t : unitInterval) : PrimitiveSpace.proj φ (Γ t) = γ t := congrFun hΓγ t
  have hΔγ' (t : unitInterval) : PrimitiveSpace.proj ψ (Δ t) = γ t := congrFun hΔγ t
  have hsmooth : IsSmoothForm I 1 (a • φ + b • ψ) := (hφ.smul a).add (hψ.smul b)
  have hclosed : mextDeriv (a • φ + b • ψ) = 0 := by
    funext p
    rw [mextDeriv_add
      (((hφ.smul a).contDiffWithinAt_inChartAt_self p).differentiableWithinAt one_ne_zero)
      (((hψ.smul b).contDiffWithinAt_inChartAt_self p).differentiableWithinAt one_ne_zero),
      mextDeriv_smul, mextDeriv_smul, hφc, hψc]
    simp
  -- the same linear combination of the values is a lift of `γ` for `a • φ + b • ψ`
  let Λ (t : unitInterval) : PrimitiveSpace (a • φ + b • ψ) :=
    PrimitiveSpace.graph _ (fun _ ↦ a • PrimitiveSpace.value φ (Γ t) +
      b • PrimitiveSpace.value ψ (Δ t)) (γ t)
  have hΛ : Continuous Λ := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    obtain ⟨g, -, U, hxU, hgU, c, hc⟩ :=
      PrimitiveSpace.exists_isPrimitiveOn_eventually_value_eq le_rfl hφ hφc
        Γ.continuous.continuousAt (t := t₀)
    obtain ⟨h, -, V, hxV, hhV, d, hd⟩ :=
      PrimitiveSpace.exists_isPrimitiveOn_eventually_value_eq le_rfl hψ hψc
        Δ.continuous.continuousAt (t := t₀)
    refine PrimitiveSpace.continuousAt_of_eventually_value_eq
      (by simp only [Λ, PrimitiveSpace.proj_graph]; exact γ.continuous.continuousAt)
      (((hgU.const_smul a).add (hhV.const_smul b)).add_const (a • c + b • d))
      (by simp only [Λ, PrimitiveSpace.proj_graph]; rw [hΓγ'] at hxU; rw [hΔγ'] at hxV
          exact ⟨hxU, hxV⟩) ?_
    filter_upwards [hc, hd] with s hcs hds
    simp only [PrimitiveSpace.value_graph, PrimitiveSpace.proj_graph, Λ, hcs.2, hds.2, hΓγ',
      hΔγ', Pi.add_apply, Pi.smul_apply, smul_add]
    abel
  rw [pathClassIntegral_mk_eq_sub hsmooth hclosed hΛ fun t ↦ PrimitiveSpace.proj_graph (γ t),
    pathClassIntegral_mk_eq_sub hφ hφc Γ.continuous hΓγ',
    pathClassIntegral_mk_eq_sub hψ hψc Δ.continuous hΔγ']
  simp only [PrimitiveSpace.value_graph, Λ, smul_sub]
  abel

/-- Integration along path classes is additive in the closed `C¹` form. -/
theorem pathClassIntegral_add (hφ : IsSmoothForm I 1 φ) (hφc : mextDeriv φ = 0)
    (hψ : IsSmoothForm I 1 ψ) (hψc : mextDeriv ψ = 0) (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral (φ + ψ) γ = pathClassIntegral φ γ + pathClassIntegral ψ γ := by
  simpa using pathClassIntegral_smul_add_smul hφ hφc hψ hψc 1 1 γ

/-- The integral of the zero form vanishes. -/
@[simp]
theorem pathClassIntegral_zero (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral (0 : RoughForm I M F 1) γ = 0 := by
  have h0 := IsSmoothForm.zero (I := I) (M := M) (F := F) (k := 1) 1
  simpa using pathClassIntegral_smul_add_smul h0 mextDeriv_zero h0 mextDeriv_zero 0 0 γ

/-- Integration along path classes commutes with real scalar multiplication of the form. -/
@[simp]
theorem pathClassIntegral_smul (a : ℝ) (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral (a • φ) γ = a • pathClassIntegral φ γ := by
  by_cases h : IsSmoothForm I 1 φ ∧ mextDeriv φ = 0
  · simpa using pathClassIntegral_smul_add_smul h.1 h.2 h.1 h.2 a 0 γ
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have h' : ¬(IsSmoothForm I 1 (a • φ) ∧ mextDeriv (a • φ) = 0) := fun h' ↦ h
        ⟨by simpa [ha] using h'.1.smul a⁻¹, by simpa [ha] using h'.2⟩
      rw [pathClassIntegral_undef h, pathClassIntegral_undef h', smul_zero]

section MapCoeff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **Integrals are natural in the coefficients.** A continuous linear map `L` of coefficient
spaces carries the integral of a closed `C¹` form `φ` along a path class to the integral of the
form `L ∘ φ`. -/
theorem pathClassIntegral_mapCoeff (L : F →L[ℝ] G) (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral (RoughForm.mapCoeff L φ) γ = L (pathClassIntegral φ γ) := by
  induction γ with | mk γ =>
  have hp := PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hφ hclosed
  -- A lift `Γ` of `γ` for `φ`; applying `L` to its values gives a lift `Λ` for `L ∘ φ`.
  obtain ⟨Γ, hΓγ, -⟩ := hp.exists_path_lifts γ.toContinuousMap (PrimitiveSpace.graph φ 0 x)
    (by simp)
  have hΓγ' (t : unitInterval) : PrimitiveSpace.proj φ (Γ t) = γ t := congrFun hΓγ t
  let Λ (t : unitInterval) : PrimitiveSpace (RoughForm.mapCoeff L φ) :=
    PrimitiveSpace.graph _ (fun _ ↦ L (PrimitiveSpace.value φ (Γ t))) (γ t)
  have hΛ : Continuous Λ := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    obtain ⟨g, -, U, hxU, hgU, c, hc⟩ :=
      PrimitiveSpace.exists_isPrimitiveOn_eventually_value_eq le_rfl hφ hclosed
        Γ.continuous.continuousAt (t := t₀)
    refine PrimitiveSpace.continuousAt_of_eventually_value_eq
      (by simp only [Λ, PrimitiveSpace.proj_graph]; exact γ.continuous.continuousAt)
      ((hgU.mapCoeff L).add_const (L c)) (by simpa [Λ, hΓγ'] using hxU) ?_
    filter_upwards [hc] with s hcs
    simp [Λ, hcs.2, hΓγ']
  rw [pathClassIntegral_mk_eq_sub (hφ.mapCoeff L)
      (by rw [mextDeriv_mapCoeff L hφ, hclosed, RoughForm.mapCoeff_zero]) hΛ
      fun t ↦ PrimitiveSpace.proj_graph (γ t),
    pathClassIntegral_mk_eq_sub hφ hclosed Γ.continuous hΓγ']
  simp [Λ]

end MapCoeff

/-! ### The period homomorphism -/

variable (φ) in
/-- The **period homomorphism** of a `1`-form `φ` at `x`: the integral of `φ` along loops at `x`,
as a homomorphism from the fundamental group to the coefficients. It is meaningful for closed
`C¹` forms, and `0` otherwise. -/
def periodHom (x : M) : Additive (FundamentalGroup M x) →+ F where
  toFun γ := pathClassIntegral φ (Additive.toMul γ).toPath
  map_zero' := pathClassIntegral_refl x
  map_add' γ γ' := by
    rw [toMul_add, FundamentalGroup.mul_def, add_comm]
    exact pathClassIntegral_trans _ _

@[simp]
theorem periodHom_apply (x : M) (γ : Additive (FundamentalGroup M x)) :
    periodHom φ x γ = pathClassIntegral φ (Additive.toMul γ).toPath :=
  (rfl)

/-- The periods of a sum of closed `C¹` forms are the sums of their periods. -/
theorem periodHom_add (hφ : IsSmoothForm I 1 φ) (hφc : mextDeriv φ = 0)
    (hψ : IsSmoothForm I 1 ψ) (hψc : mextDeriv ψ = 0) (x : M) :
    periodHom (φ + ψ) x = periodHom φ x + periodHom ψ x :=
  AddMonoidHom.ext fun _ ↦ pathClassIntegral_add hφ hφc hψ hψc _

/-- The periods of a real multiple of a form are the multiples of its periods. -/
@[simp]
theorem periodHom_smul (a : ℝ) (x : M) : periodHom (a • φ) x = a • periodHom φ x :=
  AddMonoidHom.ext fun _ ↦ pathClassIntegral_smul a _

/-- The periods of the zero form vanish. -/
@[simp]
theorem periodHom_zero (x : M) : periodHom (0 : RoughForm I M F 1) x = 0 :=
  AddMonoidHom.ext fun _ ↦ pathClassIntegral_zero _

/-- **Periods are natural in the coefficients.** A continuous linear map `L` of coefficient spaces
carries the periods of a closed `C¹` form `φ` to the periods of the form `L ∘ φ`. -/
theorem periodHom_mapCoeff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →L[ℝ] G) (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0) (x : M) :
    periodHom (RoughForm.mapCoeff L φ) x = (L : F →+ G).comp (periodHom φ x) :=
  AddMonoidHom.ext fun _ ↦ pathClassIntegral_mapCoeff L hφ hclosed _

/-- The period of a closed `C¹` form along the class of a `C¹` loop is its line integral. -/
theorem periodHom_ofMul_eq_pathIntegral (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) {γ : Path x x} (hγ : ∀ t : unitInterval, γ t = c t) :
    periodHom φ x (Additive.ofMul (.of (.mk γ))) = pathIntegral φ c 0 1 :=
  pathClassIntegral_mk_eq_pathIntegral hφ hclosed hc hγ

/-! ### Naturality under pullback -/

/-- **Naturality of path class integrals.** The integral of the pullback of a closed `C¹` form `θ`
along a `C²` map `f` over a path class `γ` is the integral of `θ` over the image of `γ`. -/
theorem pathClassIntegral_mpullback (hf : ContMDiff I I' 2 f) (hθ : IsSmoothForm I' 1 θ)
    (hclosed : mextDeriv θ = 0) (γ : Path.Homotopic.Quotient x y) :
    pathClassIntegral (mpullback I I' f θ) γ = pathClassIntegral θ (γ.map ⟨f, hf.continuous⟩) := by
  induction γ with | mk γ =>
  rw [← monodromyIntegral_eq_pathClassIntegral (hθ.mpullback hf)
      (hθ.mextDeriv_mpullback_eq_zero hclosed hf), ← Path.Homotopic.Quotient.mk_map,
    ← monodromyIntegral_eq_pathClassIntegral hθ hclosed]
  exact monodromyIntegral_mpullback
    (forall_exists_isPrimitiveOn le_rfl hθ hclosed) (hf.mdifferentiable (by norm_num)) γ

/-- **Naturality of periods.** The periods of the pullback of a closed `C¹` form `θ` along a `C²`
map `f` are the periods of `θ` composed with the induced map of fundamental groups. -/
theorem periodHom_mpullback (hf : ContMDiff I I' 2 f) (hθ : IsSmoothForm I' 1 θ)
    (hclosed : mextDeriv θ = 0) (x : M) :
    periodHom (mpullback I I' f θ) x =
      (periodHom θ (f x)).comp (FundamentalGroup.map ⟨f, hf.continuous⟩ x).toAdditive :=
  -- `FundamentalGroup.map` acts on the underlying path classes by `Path.Homotopic.Quotient.map`
  AddMonoidHom.ext fun _ ↦ pathClassIntegral_mpullback hf hθ hclosed _

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- **Integration along the image of a path, through a global primitive upstairs.** If `g` is a
primitive on all of `M` of the pullback of a closed `C¹` form `θ` along a differentiable map `f`,
then the integral of `θ` along the image under `f` of a path `γ` from `x` to `y` is `g y - g x`. -/
theorem pathClassIntegral_mk_map_eq_sub_of_isPrimitiveOn_mpullback [IsManifold I 1 M]
    (hf : MDifferentiable I I' f) (hθ : IsSmoothForm I' 1 θ) (hclosed : mextDeriv θ = 0) {g : M → F}
    (hg : IsPrimitiveOn (mpullback I I' f θ) g univ) (γ : Path x y) :
    pathClassIntegral θ (.mk (γ.map hf.continuous)) = g y - g x := by
  rw [← monodromyIntegral_eq_pathClassIntegral hθ hclosed,
    ← monodromyIntegral_mpullback (forall_exists_isPrimitiveOn le_rfl hθ hclosed) hf]
  exact hg.monodromyIntegral_eq_sub (fun _ ↦ ⟨g, univ, mem_univ _, hg⟩) fun _ ↦ mem_univ _

/-! ### Periods of smooth real forms and de Rham cohomology -/

/-- Exact smooth real `1`-forms have vanishing periods. -/
theorem periodHom_eq_zero_of_mem_exactForms {φ : SmoothForm I M ℝ 1}
    (hφ : φ ∈ exactForms I M 1) (x : M) : periodHom (φ : RoughForm I M ℝ 1) x = 0 := by
  rw [exactForms_succ, LinearMap.mem_range] at hφ
  obtain ⟨ψ, rfl⟩ := hφ
  refine AddMonoidHom.ext fun γ ↦ ?_
  rw [periodHom_apply, zero_apply, mextDerivₗ_apply,
    pathClassIntegral_mextDeriv (ψ.isSmoothForm.of_le (by simp)), sub_self]

/-- **Periods detect exactness.** A closed smooth real `1`-form on a connected manifold is exact
exactly when all its periods at a base point `x₀` vanish. -/
theorem mem_exactForms_one_iff_periodHom_eq_zero [PreconnectedSpace M]
    {φ : SmoothForm I M ℝ 1} (hφ : φ ∈ closedForms I M 1) (x₀ : M) :
    φ ∈ exactForms I M 1 ↔ periodHom (φ : RoughForm I M ℝ 1) x₀ = 0 := by
  refine ⟨fun he ↦ periodHom_eq_zero_of_mem_exactForms he x₀, fun h ↦ ?_⟩
  rw [mem_exactForms_one_iff_forall_pathIntegral_eq_zero hφ x₀]
  intro c hc hc₀ hc₁
  -- a smooth loop at `x₀` defines an element of the fundamental group
  let γ : Path x₀ x₀ := ⟨⟨fun t ↦ c t, hc.continuous.comp continuous_subtypeVal⟩, hc₀, hc₁⟩
  rw [← periodHom_ofMul_eq_pathIntegral (φ.isSmoothForm.of_le (by simp))
    ((mem_closedForms I φ).mp hφ) (hc.of_le (by simp)) (γ := γ) fun _ ↦ rfl, h,
    zero_apply]

/-- **Exactness of pullbacks.** The pullback of a closed smooth real `1`-form `θ` along a smooth
map `f` from a connected manifold is exact exactly when the periods of `θ` vanish on the image of
the fundamental group under `f`. For a covering map, this says that `θ` becomes exact on the cover
exactly when its periods vanish on the loops which lift to loops. -/
theorem mpullback_mem_exactForms_one_iff_periodHom_map_eq_zero [PreconnectedSpace M]
    (hf : ContMDiff I I' ∞ f) {θ : SmoothForm I' M' ℝ 1} (hθ : θ ∈ closedForms I' M' 1) (x₀ : M) :
    SmoothForm.mpullback f hf θ ∈ exactForms I M 1 ↔
      ∀ γ : FundamentalGroup M x₀, periodHom (θ : RoughForm I' M' ℝ 1) (f x₀)
        (Additive.ofMul (FundamentalGroup.map ⟨f, hf.continuous⟩ x₀ γ)) = 0 := by
  have hc : SmoothForm.mpullback f hf θ ∈ closedForms I M 1 := by
    simpa using (closedForms.mpullback f hf 1 ⟨θ, hθ⟩).property
  rw [mem_exactForms_one_iff_periodHom_eq_zero hc x₀, SmoothForm.coe_mpullback,
    periodHom_mpullback (hf.of_le (by simp)) (θ.isSmoothForm.of_le (by simp))
      ((mem_closedForms I' θ).mp hθ)]
  exact ⟨fun h γ ↦ DFunLike.congr_fun h (Additive.ofMul γ),
    fun h ↦ AddMonoidHom.ext fun γ ↦ h (Additive.toMul γ)⟩

namespace deRhamCohomology

/-- The periods of closed smooth real `1`-forms, as a linear map. -/
private def periodClosedForms (x : M) :
    closedForms I M 1 →ₗ[ℝ] Additive (FundamentalGroup M x) →+ ℝ where
  toFun φ := periodHom (φ.val : RoughForm I M ℝ 1) x
  map_add' φ ψ :=
    periodHom_add (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property)
      (ψ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp ψ.property) x
  map_smul' a φ := periodHom_smul a x

/-- Exact forms have vanishing periods. -/
private theorem ker_mk_le_ker_periodClosedForms (x : M) :
    LinearMap.ker (mk I (M := M) 1) ≤ LinearMap.ker (periodClosedForms (I := I) x) := by
  intro φ hφ
  rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
  exact periodHom_eq_zero_of_mem_exactForms hφ x

/-- The **periods of a de Rham class** in degree one: the period homomorphism of any closed form
representing it, as a linear map from `H¹_dR(M)` to the homomorphisms from the fundamental group
at `x` to `ℝ`. -/
def period (x : M) : deRhamCohomology I M 1 →ₗ[ℝ] Additive (FundamentalGroup M x) →+ ℝ :=
  LinearMap.liftOfSurjective (R := ℝ) (M := closedForms I M 1)
    (M₂ := deRhamCohomology I M 1) (M₃ := Additive (FundamentalGroup M x) →+ ℝ)
    (f := mk I (M := M) 1) (mk_surjective I 1)
    ⟨periodClosedForms x, ker_mk_le_ker_periodClosedForms x⟩

/-- The periods of the class of a closed form are the periods of the form. -/
@[simp]
theorem period_mk (x : M) (φ : closedForms I M 1) :
    period x (mk I 1 φ) = periodHom (φ.val : RoughForm I M ℝ 1) x :=
  LinearMap.equivOfSurjective_apply _ _

/-- **De Rham classes of degree one are determined by their periods** on a connected manifold. -/
theorem period_injective [PreconnectedSpace M] (x : M) :
    Function.Injective (period (I := I) (M := M) x) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective I 1 c
  rw [period_mk] at hc
  rw [mk_eq_zero_iff, mem_exactForms_one_iff_periodHom_eq_zero φ.property x]
  exact hc

/-- Line integrals along a class of smooth loops span the dual of a finite-dimensional
`H¹_dR(M)` as soon as they detect the vanishing of de Rham classes: if a closed form whose
integrals along all smooth loops satisfying `Q` vanish is exact, then every linear functional on
`H¹_dR(M)` is a finite linear combination of integrals along such loops. -/
private theorem exists_apply_mk_eq_sum_pathIntegral_of_forall
    [FiniteDimensional ℝ (deRhamCohomology I M 1)] (Q : (ℝ → M) → Prop)
    (hQ : ∀ φ : closedForms I M 1, (∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → γ 0 = γ 1 → Q γ →
      pathIntegral (φ.val : RoughForm I M ℝ 1) γ 0 1 = 0) → mk I 1 φ = 0)
    (f : Module.Dual ℝ (deRhamCohomology I M 1)) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M) (c : Fin n → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j) ∧ γ j 0 = γ j 1 ∧ Q (γ j)) ∧
      ∀ φ : closedForms I M 1,
        f (mk I 1 φ) = ∑ j, c j * pathIntegral (φ.val : RoughForm I M ℝ 1) (γ j) 0 1 := by
  -- The period along an admissible smooth loop, as a linear functional on `H¹_dR(M)`.
  let L := {γ : ℝ → M // ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ γ 0 = γ 1 ∧ Q γ}
  let ℓ (γ : L) : Module.Dual ℝ (deRhamCohomology I M 1) :=
    { toFun c := period (γ.val 0) c (Additive.ofMul (.of (.mk
        ⟨⟨fun t ↦ γ.val t, γ.property.1.continuous.comp continuous_subtypeVal⟩, rfl,
          γ.property.2.1.symm⟩)))
      map_add' c d := by simp
      map_smul' r c := by simp }
  have hℓ (γ : L) (φ : closedForms I M 1) :
      ℓ γ (mk I 1 φ) = pathIntegral (φ.val : RoughForm I M ℝ 1) γ.val 0 1 := by
    simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, period_mk]
    exact periodHom_ofMul_eq_pathIntegral (φ.val.isSmoothForm.of_le (by simp))
      ((mem_closedForms I _).mp φ.property) (γ.property.1.of_le (by simp)) fun _ ↦ rfl
  -- A class whose loop integrals all vanish is zero, so `f` is a combination of these functionals.
  obtain ⟨n, p, c, hf⟩ := Module.Dual.exists_eq_sum_smul_of_iInf_ker_le_ker ℓ (f := f) fun z hz ↦ by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hz
    obtain ⟨φ, rfl⟩ := mk_surjective I 1 z
    rw [LinearMap.mem_ker, hQ φ fun γ hγ h₀₁ hγQ ↦ (hℓ ⟨γ, hγ, h₀₁, hγQ⟩ φ).symm.trans (hz _),
      map_zero]
  refine ⟨n, fun j ↦ (p j).val, c, fun j ↦ (p j).property, fun φ ↦ ?_⟩
  simp only [hf, LinearMap.sum_apply, LinearMap.smul_apply, hℓ, smul_eq_mul]

/-- **Line integrals along loops span the dual of `H¹_dR`.** On a connected manifold whose first
de Rham cohomology is finite-dimensional, for instance a compact boundaryless one, every linear
functional `f` on `H¹_dR(M)` is a finite linear combination of line integrals along smooth loops at
a base point `x₀`: there are smooth loops `γ j` at `x₀` and real numbers `c j` with
`f [φ] = ∑ j, c j ∫_{γ j} φ` for every closed form `φ`. -/
theorem exists_apply_mk_eq_sum_pathIntegral [PreconnectedSpace M]
    [FiniteDimensional ℝ (deRhamCohomology I M 1)] (x₀ : M)
    (f : Module.Dual ℝ (deRhamCohomology I M 1)) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M) (c : Fin n → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j) ∧ γ j 0 = x₀ ∧ γ j 1 = x₀) ∧
      ∀ φ : closedForms I M 1,
        f (mk I 1 φ) = ∑ j, c j * pathIntegral (φ.val : RoughForm I M ℝ 1) (γ j) 0 1 := by
  obtain ⟨n, γ, c, hγ, hf⟩ := exists_apply_mk_eq_sum_pathIntegral_of_forall (· 0 = x₀)
    (fun φ h ↦ (mk_eq_zero_iff_forall_pathIntegral_eq_zero φ x₀).2 fun γ hγ h₀ h₁ ↦
      h γ hγ (h₀.trans h₁.symm) h₀) f
  exact ⟨n, γ, c, fun j ↦ ⟨(hγ j).1, (hγ j).2.2, (hγ j).2.1.symm.trans (hγ j).2.2⟩, hf⟩

/-- **Line integrals along loops span the dual of `H¹_dR`, without connectedness.** On a manifold
whose first de Rham cohomology is finite-dimensional, for instance a compact boundaryless one, every
linear functional `f` on `H¹_dR(M)` is a finite linear combination of line integrals along smooth
loops: there are smooth loops `γ j` and real numbers `c j` with `f [φ] = ∑ j, c j ∫_{γ j} φ` for
every closed form `φ`. -/
theorem exists_apply_mk_eq_sum_loop_pathIntegral [FiniteDimensional ℝ (deRhamCohomology I M 1)]
    (f : Module.Dual ℝ (deRhamCohomology I M 1)) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M) (c : Fin n → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j) ∧ γ j 0 = γ j 1) ∧
      ∀ φ : closedForms I M 1,
        f (mk I 1 φ) = ∑ j, c j * pathIntegral (φ.val : RoughForm I M ℝ 1) (γ j) 0 1 := by
  obtain ⟨n, γ, c, hγ, hf⟩ := exists_apply_mk_eq_sum_pathIntegral_of_forall (fun _ ↦ True)
    (fun φ h ↦ (mk_eq_zero_iff_forall_loop_pathIntegral_eq_zero φ).2 fun γ hγ h₀₁ ↦
      h γ hγ h₀₁ trivial) f
  exact ⟨n, γ, c, fun j ↦ ⟨(hγ j).1, (hγ j).2.1⟩, hf⟩

/-- **Naturality of periods of de Rham classes.** The periods of the pullback of a class along a
smooth map `f` are the periods of the class composed with the induced map of fundamental groups. -/
theorem period_map (hf : ContMDiff I I' ∞ f) (x : M) (c : deRhamCohomology I' M' 1) :
    period x (map f hf 1 c) =
      (period (f x) c).comp (FundamentalGroup.map ⟨f, hf.continuous⟩ x).toAdditive := by
  obtain ⟨θ, rfl⟩ := mk_surjective I' 1 c
  rw [map_mk, period_mk, period_mk, closedForms.coe_mpullback, SmoothForm.coe_mpullback]
  exact periodHom_mpullback (hf.of_le (by simp)) (θ.val.isSmoothForm.of_le (by simp))
    ((mem_closedForms I' _).mp θ.property) x

end deRhamCohomology

end TauCeti
