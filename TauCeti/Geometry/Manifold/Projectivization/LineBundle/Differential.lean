/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
public import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
public import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The projective differential of a homogeneous family

A family `p : κ → MvPolynomial (Fin (n + 1)) 𝕜` of homogeneous polynomials of degrees `d : κ → ℕ`
is a global section `Projectivization.homogeneousSumSection d p` of the split bundle `⨁ₗ 𝒪(d l)` on
projective space `ℙ 𝕜 (Fin (n + 1) → 𝕜)`: in the frame of the standard affine open `U_j` its
coordinates are the chart equations `eval (affineChart j ·) (dehomogenize j (p l))`, and it is
analytic (`Projectivization.contMDiff_homogeneousSumSection`).

The *projective differential* `Projectivization.projectiveDifferential d p x` is the intrinsic
linearization of this section at `x` (`TauCeti.sectionLinearization`), a continuous linear map
from the tangent space of `ℙⁿ` at `x` to the fibre of `⨁ₗ 𝒪(d l)` at `x`. At a common zero `x` of
the family it does not depend on any frame: in every ratio chart `j` containing `x` it is the
differential of the chart equations of `p` in that chart, read in the frame of `U_j`
(`Projectivization.twistTransition_mul_projectiveDifferential_apply`), so the differentials of
the chart equations in two charts differ by the transitions `(x i / x j) ^ d l` of the summands
(`Projectivization.mfderiv_eval_dehomogenize_affineChart_apply_eq_twistTransition_mul`).

On the cone, the projective differential is the cone Jacobian: along the image `mfderivMk v w` of
a vector `w` of `𝕜ⁿ⁺¹`, its row `l` is the row `l` of `J_p(v) w`, divided by `v j ^ d l` in the
frame of the chart `j` (`Projectivization.projectiveDifferential_mfderivMk_apply`,
`Projectivization.twistTransition_mul_projectiveDifferential_mfderivMk`). Hence its kernel is the
image of the kernel of the cone Jacobian, and it is onto exactly when the cone Jacobian has full
rank at one, equivalently any, representative.

Over `ℂ`, at the points of a relatively open part `s` of the projective zero locus of `p` on which
the cone Jacobian has full rank, the image of the tangent space of `s` is the kernel of the
projective differential, so the tangent sequence `0 → T s → T ℂℙⁿ → ⨁ₗ 𝒪(d l) → 0` is exact at
`T ℂℙⁿ`. It is exact at `T s` because the inclusion is an immersion, and at `⨁ₗ 𝒪(d l)` because
the projective differential is onto at the points of `s`. The projective differential also
identifies the normal space of `s` with the fibre of `⨁ₗ 𝒪(d l)`.

## Main declarations

* `Projectivization.homogeneousSumSection d p`: the section of `⨁ₗ 𝒪(d l)` defined by `p`.
* `Projectivization.contMDiff_homogeneousSumSection`: it is an analytic section.
* `Projectivization.projectiveDifferential d p x`: the projective differential at `x`.
* `Projectivization.projectiveDifferential_apply`: it is the differential of the chart equations
  in the preferred chart at `x`.
* `Projectivization.twistTransition_mul_projectiveDifferential_apply`: at a zero, it is the
  differential of the chart equations in any ratio chart, read in the frame of that chart.
* `Projectivization.mfderiv_eval_dehomogenize_affineChart_apply_eq_twistTransition_mul`: the
  coordinate-change formula.
* `Projectivization.projectiveDifferential_mfderivMk_apply`: agreement with the cone Jacobian.
* `Projectivization.ker_projectiveDifferential_mk`,
  `Projectivization.surjective_projectiveDifferential_iff`: its kernel and full rank.
* `TauCeti.tangentRange_complexProjectiveZeroLocusEmbedding_eq_ker_projectiveDifferential`,
  `TauCeti.exact_mfderiv_subtypeVal_projectiveDifferential`: the tangent space of a smooth
  projective zero locus is the kernel of the projective differential.
* `TauCeti.surjective_projectiveDifferential_of_mem`: the projective differential is onto at the
  points of a smooth projective zero locus.
* `TauCeti.complexProjectiveZeroLocusNormalSpaceTwistSumEquiv`: its normal space is a fibre of
  `⨁ₗ 𝒪(d l)`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §2
  (submanifolds of projective space cut out by equations of maximal rank) and Chapter 1, §1
  (the line bundles `𝒪(d)`, homogeneous polynomials as their sections, and the normal bundle of a
  hypersurface).
-/

public noncomputable section

open Bundle Set MvPolynomial Filter Matrix
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ} {κ : Type*} [Fintype κ]

/-- The section of `⨁ₗ 𝒪(d l)` defined by a family of polynomials. -/
def homogeneousSumSection (d : κ → ℕ) (p : κ → MvPolynomial (Fin (n + 1)) 𝕜)
    (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) : (twistSumCore (𝕜 := 𝕜) fun l ↦ (d l : ℤ)).Fiber x :=
  fun l ↦ homogeneousSection (d l) (p l) x

variable {d : κ → ℕ} {p : κ → MvPolynomial (Fin (n + 1)) 𝕜}

/-- The component `l` of `homogeneousSumSection d p` is the section of `𝒪(d l)` defined by
`p l`. -/
@[simp]
theorem homogeneousSumSection_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (l : κ) :
    homogeneousSumSection d p x l = homogeneousSection (d l) (p l) x :=
  (rfl)

/-- On the standard affine open `U_j`, the coordinates of `homogeneousSumSection d p` in the
frame of the chart `j` are the chart equations of `p` in that chart. -/
theorem twistSumCore_localTriv_homogeneousSumSection (hp : ∀ l, (p l).IsHomogeneous (d l))
    {j : Fin (n + 1)} {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hx : x ∈ affineOpen j) :
    ((twistSumCore fun l ↦ (d l : ℤ)).localTriv j ⟨x, homogeneousSumSection d p x⟩).2 =
      fun l ↦ eval (affineChart j x) (TauCeti.dehomogenize j (p l)) := by
  funext l
  rw [twistSumCore_localTriv_apply_snd, homogeneousSumSection_apply, twistSumCore_indexAt,
    ← twistCore_indexAt (d l : ℤ)]
  exact homogeneousSection_coord (hp l) hx

/-- In homogeneous coordinates, the coordinate `l` of `homogeneousSumSection d p` at `[v]` in the
frame of the chart `j` is `p l (v) / v j ^ d l`. -/
theorem twistSumCore_localTriv_homogeneousSumSection_mk (hp : ∀ l, (p l).IsHomogeneous (d l))
    (j : Fin (n + 1)) {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    ((twistSumCore fun l ↦ (d l : ℤ)).localTriv j
        ⟨mk 𝕜 v hv, homogeneousSumSection d p (mk 𝕜 v hv)⟩).2 =
      fun l ↦ eval v (p l) / v j ^ d l := by
  funext l
  rw [twistSumCore_localTriv_apply_snd, homogeneousSumSection_apply, twistSumCore_indexAt,
    ← twistCore_indexAt (d l : ℤ)]
  exact twistTransition_mul_homogeneousSection_mk (hp l) j hv

/-- The chart equations of a polynomial family in the chart `j` are `C^r` on its domain. -/
theorem contMDiffOn_eval_dehomogenize_affineChart (p : κ → MvPolynomial (Fin (n + 1)) 𝕜)
    (j : Fin (n + 1)) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, κ → 𝕜) r
      (fun w ↦ fun l ↦ eval (affineChart j w) (TauCeti.dehomogenize j (p l))) (affineOpen j) :=
  ((contDiff_pi.2 fun l ↦ (AnalyticOnNhd.eval_continuousLinearMap
    (ContinuousLinearMap.id 𝕜 (Fin n → 𝕜)) (TauCeti.dehomogenize j (p l))).contDiff).contMDiff
      |>.comp_contMDiffOn (contMDiffOn_affineChart j r) :)

/-- Near a point of the chart `j`, the coordinates of `homogeneousSumSection d p` in the frame of
the chart `j` are the chart equations. -/
theorem eventuallyEq_twistSumCore_localTriv_homogeneousSumSection
    (hp : ∀ l, (p l).IsHomogeneous (d l)) {j : Fin (n + 1)} {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ affineOpen j) :
    (fun y ↦ ((twistSumCore fun l ↦ (d l : ℤ)).localTriv j
        ⟨y, homogeneousSumSection d p y⟩).2) =ᶠ[𝓝 x]
      fun y ↦ fun l ↦ eval (affineChart j y) (TauCeti.dehomogenize j (p l)) := by
  filter_upwards [(isOpen_affineOpen j).mem_nhds hx] with y hy
  exact twistSumCore_localTriv_homogeneousSumSection hp hy

/-- **Homogeneous families are global sections of `⨁ₗ 𝒪(d l)`.** -/
theorem contMDiff_homogeneousSumSection (hp : ∀ l, (p l).IsHomogeneous (d l)) (r : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜)) r
      (fun x ↦ TotalSpace.mk' (κ → 𝕜) (E := (twistSumCore fun l ↦ (d l : ℤ)).Fiber) x
        (homogeneousSumSection d p x)) := by
  intro x
  set j := (twistSumCore (𝕜 := 𝕜) (n := n) fun l ↦ (d l : ℤ)).indexAt x
  have hx : x ∈ affineOpen j := mem_affineOpen_twistSumCore_indexAt _ x
  have : MemTrivializationAtlas
      ((twistSumCore (𝕜 := 𝕜) (n := n) fun l ↦ (d l : ℤ)).localTriv j) := ⟨⟨j, rfl⟩⟩
  rw [((twistSumCore _).localTriv j).contMDiffAt_section_iff
    (by rwa [twistSumCore_localTriv_baseSet])]
  exact ((contMDiffOn_eval_dehomogenize_affineChart p j r).contMDiffAt
    ((isOpen_affineOpen j).mem_nhds hx)).congr_of_eventuallyEq
      (eventuallyEq_twistSumCore_localTriv_homogeneousSumSection hp hx)

/-- The section `homogeneousSumSection d p` vanishes at `[v]` exactly when `v` is a common zero
of the family `p`. -/
@[simp]
theorem homogeneousSumSection_mk_eq_zero_iff (hp : ∀ l, (p l).IsHomogeneous (d l))
    {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    homogeneousSumSection d p (mk 𝕜 v hv) = 0 ↔ ∀ l, eval v (p l) = 0 := by
  refine (funext_iff (f := (homogeneousSumSection d p (mk 𝕜 v hv) : κ → 𝕜)) (g := 0)).trans ?_
  exact forall_congr' fun l ↦ homogeneousSection_mk_eq_zero_iff (hp l) v hv

variable (d p) in
/-- **The projective differential** of a family `p` of homogeneous polynomials of degrees `d` at
a point `x` of projective space: the intrinsic linearization (`TauCeti.sectionLinearization`) of
the section `homogeneousSumSection d p` of `⨁ₗ 𝒪(d l)` at `x`, a continuous linear map from the
tangent space at `x` to the fibre of `⨁ₗ 𝒪(d l)` at `x`. At a common zero of `p` it is the
differential of the chart equations of `p` in any ratio chart, read in the frame of that chart
(`Projectivization.twistTransition_mul_projectiveDifferential_apply`). -/
def projectiveDifferential (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    TangentSpace 𝓘(𝕜, Fin n → 𝕜) x →L[𝕜] (twistSumCore (𝕜 := 𝕜) fun l ↦ (d l : ℤ)).Fiber x :=
  TauCeti.sectionLinearization (F := κ → 𝕜) 𝓘(𝕜, Fin n → 𝕜) id (homogeneousSumSection d p) x

/-- The defining formula of the projective differential. -/
theorem projectiveDifferential_def (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    projectiveDifferential d p x =
      TauCeti.sectionLinearization (F := κ → 𝕜) 𝓘(𝕜, Fin n → 𝕜) id (homogeneousSumSection d p) x :=
  (rfl)

/-- The coordinates of `homogeneousSumSection d p` in the frame of the chart `j` are
differentiable on `U_j`. -/
private theorem mdifferentiableAt_twistSumCore_localTriv_homogeneousSumSection
    (hp : ∀ l, (p l).IsHomogeneous (d l)) {j : Fin (n + 1)} {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ affineOpen j) :
    MDifferentiableAt 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, κ → 𝕜)
      (fun y ↦ ((twistSumCore fun l ↦ (d l : ℤ)).localTriv j
        ⟨y, homogeneousSumSection d p y⟩).2) x :=
  (((contMDiffOn_eval_dehomogenize_affineChart p j 1).contMDiffAt
    ((isOpen_affineOpen j).mem_nhds hx)).mdifferentiableAt one_ne_zero).congr_of_eventuallyEq
      (eventuallyEq_twistSumCore_localTriv_homogeneousSumSection hp hx)

/-- The projective differential is the differential of the coordinates of
`homogeneousSumSection d p` in the preferred trivialization at the point. -/
private theorem projectiveDifferential_apply_eq_mfderiv_trivializationAt
    (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (u : TangentSpace 𝓘(𝕜, Fin n → 𝕜) x) :
    projectiveDifferential d p x u =
      mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, κ → 𝕜) (fun y ↦ (trivializationAt (κ → 𝕜)
        (twistSumCore fun l ↦ (d l : ℤ)).Fiber x ⟨y, homogeneousSumSection d p y⟩).2) x u := by
  rw [projectiveDifferential_def, TauCeti.sectionLinearization_def, ContinuousLinearMap.comp_apply,
    VectorBundleCore.trivializationAt_symmL _ (mem_baseSet_trivializationAt _ _ _),
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  -- The coordinate change from the preferred chart at `x` to itself is the identity.
  exact (twistSumCore _).coordChange_self _ x ((twistSumCore _).mem_baseSet_at x) _

/-- **The projective differential in the preferred chart.** The projective differential at `x` is
the differential of the chart equations `eval (affineChart a ·) (dehomogenize a (p l))` in the
preferred chart `a` at `x`, the chart used by `chartAt`. -/
theorem projectiveDifferential_apply (hp : ∀ l, (p l).IsHomogeneous (d l))
    (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (u : TangentSpace 𝓘(𝕜, Fin n → 𝕜) x) :
    projectiveDifferential d p x u =
      mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, κ → 𝕜)
        (fun w ↦ fun l ↦ eval (affineChart ((twistSumCore fun l ↦ (d l : ℤ)).indexAt x) w)
          (TauCeti.dehomogenize ((twistSumCore fun l ↦ (d l : ℤ)).indexAt x) (p l))) x u := by
  have heq : (fun y ↦ (trivializationAt (κ → 𝕜) (twistSumCore fun l ↦ (d l : ℤ)).Fiber x
      ⟨y, homogeneousSumSection d p y⟩).2) =ᶠ[𝓝 x] _ :=
    eventuallyEq_twistSumCore_localTriv_homogeneousSumSection hp
      (mem_affineOpen_twistSumCore_indexAt _ x)
  rw [projectiveDifferential_apply_eq_mfderiv_trivializationAt, heq.mfderiv_eq]
  -- The two functions agree at `x`, and `tangentSpaceCast` between the tangent spaces at their
  -- values is the identity of `κ → 𝕜`.
  rfl

/-- **The projective differential in a ratio chart.** At a zero `x` of `homogeneousSumSection d p`
in the standard affine open `U_j`, the projective differential, read in the frame of the chart `j`,
is the differential of the chart equations `eval (affineChart j ·) (dehomogenize j (p l))`. -/
theorem twistTransition_mul_projectiveDifferential_apply (hp : ∀ l, (p l).IsHomogeneous (d l))
    {j : Fin (n + 1)} {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hx : x ∈ affineOpen j)
    (hzero : homogeneousSumSection d p x = 0) (u : TangentSpace 𝓘(𝕜, Fin n → 𝕜) x) (l : κ) :
    twistTransition (d l) ((twistSumCore fun l ↦ (d l : ℤ)).indexAt x) j x *
        projectiveDifferential d p x u l =
      mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, κ → 𝕜)
        (fun w ↦ fun l ↦ eval (affineChart j w) (TauCeti.dehomogenize j (p l))) x u l := by
  -- At a zero, the intrinsic linearization may be read in the trivialization of the chart `j`.
  set e := (twistSumCore (𝕜 := 𝕜) (n := n) fun l ↦ (d l : ℤ)).localTriv j
  have : MemTrivializationAtlas e := ⟨⟨j, rfl⟩⟩
  have he : x ∈ e.baseSet := by rwa [twistSumCore_localTriv_baseSet]
  have h := congrArg (fun T ↦ T u l) (TauCeti.continuousLinearMapAt_comp_sectionLinearization
    (F := κ → 𝕜) (IM := 𝓘(𝕜, Fin n → 𝕜)) (b := id) (s := homogeneousSumSection d p)
    continuousAt_id he (mdifferentiableAt_twistSumCore_localTriv_homogeneousSumSection hp hx)
    hzero)
  simp only [ContinuousLinearMap.comp_apply, id_eq] at h
  rw [Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ he, twistSumCore_localTriv_apply_snd,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at h
  -- `tangentSpaceCast` between the tangent spaces at the values of two functions agreeing at `x`
  -- is the identity of `κ → 𝕜`.
  exact h.trans (congrFun (DFunLike.congr_fun
    (eventuallyEq_twistSumCore_localTriv_homogeneousSumSection hp hx).mfderiv_eq u) l)

/-- **The coordinate-change formula.** At a common zero `x` of a homogeneous family in the
standard affine opens `U_i` and `U_j`, the differentials of its chart equations in the charts `i`
and `j` differ, in the row of an equation of degree `d l`, by the transition function
`(x i / x j) ^ d l` of `𝒪(d l)`. -/
theorem mfderiv_eval_dehomogenize_affineChart_apply_eq_twistTransition_mul
    (hp : ∀ l, (p l).IsHomogeneous (d l)) {i j : Fin (n + 1)} {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hi : x ∈ affineOpen i) (hj : x ∈ affineOpen j) (hzero : homogeneousSumSection d p x = 0)
    (u : TangentSpace 𝓘(𝕜, Fin n → 𝕜) x) (l : κ) :
    mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, κ → 𝕜)
        (fun w ↦ fun l ↦ eval (affineChart j w) (TauCeti.dehomogenize j (p l))) x u l =
      twistTransition (d l) i j x * mfderiv 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, κ → 𝕜)
        (fun w ↦ fun l ↦ eval (affineChart i w) (TauCeti.dehomogenize i (p l))) x u l := by
  rw [← twistTransition_mul_projectiveDifferential_apply hp hj hzero,
    ← twistTransition_mul_projectiveDifferential_apply hp hi hzero, ← mul_assoc,
    twistTransition_mul_twistTransition _ _ _ hi]

/-- **The projective differential is the cone Jacobian.** At a common zero `v ≠ 0` of a
homogeneous family `p`, the projective differential at `[v]` along the image `mfderivMk v w` of a
cone vector `w` in the tangent space has the row `l` of the cone Jacobian `J_p(v) w`, divided by
`v a ^ d l` for the coordinate `a` of the preferred chart at `[v]`. The formula holds for every
representative `v` of the point, consistently with the rescaling
`TauCeti.jacobiMatrixAt_smul_apply` of the cone Jacobian and `mfderivMk_smul_smul`. -/
theorem projectiveDifferential_mfderivMk_apply (hp : ∀ l, (p l).IsHomogeneous (d l))
    {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) (hzero : ∀ l, eval v (p l) = 0) (w : Fin (n + 1) → 𝕜)
    (l : κ) :
    projectiveDifferential d p (mk 𝕜 v hv) (mfderivMk v w) l =
      (TauCeti.jacobiMatrixAt p v *ᵥ w) l /
        v ((twistSumCore fun l ↦ (d l : ℤ)).indexAt (mk 𝕜 v hv)) ^ d l := by
  set a := (twistSumCore (𝕜 := 𝕜) (n := n) fun l ↦ (d l : ℤ)).indexAt (mk 𝕜 v hv)
  have ha : v a ≠ 0 := apply_indexAt_twistSumCore_mk_ne_zero _ hv
  -- In homogeneous coordinates the frame coordinates are `w ↦ (eval w (p l) / w a ^ d l)_l`.
  have hF : HasFDerivAt (fun w : Fin (n + 1) → 𝕜 ↦ fun l ↦ eval w (p l) / w a ^ d l)
      (ContinuousLinearMap.pi fun l ↦ (v a ^ d l)⁻¹ •
        ∑ i, eval v (pderiv i (p l)) •
          (ContinuousLinearMap.proj i : (Fin (n + 1) → 𝕜) →L[𝕜] 𝕜)) v := by
    refine hasFDerivAt_pi.2 fun l ↦ ?_
    have hden : DifferentiableAt 𝕜 (fun w : Fin (n + 1) → 𝕜 ↦ (w a ^ d l)⁻¹) v :=
      ((differentiableAt_apply a v).pow (d l)).inv (pow_ne_zero (d l) ha)
    convert! ((p l).hasFDerivAt_eval v).mul hden.hasFDerivAt using 1
    · ext w
      simp only [div_eq_mul_inv, Pi.mul_apply]
    · ext u
      simp [hzero l]
  have hg := mfderiv_mfderivMk_of_eventually_eq hv (E := κ → 𝕜)
    (g := fun y ↦ (trivializationAt (κ → 𝕜) (twistSumCore fun l ↦ (d l : ℤ)).Fiber (mk 𝕜 v hv)
      ⟨y, homogeneousSumSection d p y⟩).2)
    (mdifferentiableAt_twistSumCore_localTriv_homogeneousSumSection hp
      (mem_affineOpen_twistSumCore_indexAt _ _)) hF.differentiableAt
    (Eventually.of_forall fun w hw ↦ twistSumCore_localTriv_homogeneousSumSection_mk hp a hw) w
  refine (congrFun (projectiveDifferential_apply_eq_mfderiv_trivializationAt (mk 𝕜 v hv)
    (mfderivMk v w)) l).trans ((congrFun hg l).trans ?_)
  rw [hF.fderiv]
  simp [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, div_eq_inv_mul, mul_comm]

/-- **The cone Jacobian formula in a ratio chart.** At a common zero `v ≠ 0` of a homogeneous
family `p`, the projective differential at `[v]` along `mfderivMk v w`, read in the frame of the
chart `j`, has the row `l` of the cone Jacobian `J_p(v) w`, divided by `v j ^ d l`. -/
theorem twistTransition_mul_projectiveDifferential_mfderivMk
    (hp : ∀ l, (p l).IsHomogeneous (d l)) {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0)
    (hzero : ∀ l, eval v (p l) = 0) (j : Fin (n + 1)) (w : Fin (n + 1) → 𝕜) (l : κ) :
    twistTransition (d l) ((twistSumCore fun l ↦ (d l : ℤ)).indexAt (mk 𝕜 v hv)) j (mk 𝕜 v hv) *
        projectiveDifferential d p (mk 𝕜 v hv) (mfderivMk v w) l =
      (TauCeti.jacobiMatrixAt p v *ᵥ w) l / v j ^ d l := by
  have ha := apply_indexAt_twistSumCore_mk_ne_zero (fun l ↦ (d l : ℤ)) hv
  rw [projectiveDifferential_mfderivMk_apply hp hv hzero, twistTransition_mk, zpow_natCast,
    div_pow, div_mul_div_comm, mul_comm (v _ ^ d l), mul_div_mul_right _ _ (pow_ne_zero _ ha)]

/-- **The radial direction is killed.** The projective differential at a common zero `[v]`
vanishes on the image of a cone vector `w` exactly when `w` lies in the kernel of the cone
Jacobian `J_p(v)`. -/
theorem projectiveDifferential_mfderivMk_eq_zero_iff (hp : ∀ l, (p l).IsHomogeneous (d l))
    {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) (hzero : ∀ l, eval v (p l) = 0) (w : Fin (n + 1) → 𝕜) :
    projectiveDifferential d p (mk 𝕜 v hv) (mfderivMk v w) = 0 ↔
      TauCeti.jacobiMatrixAt p v *ᵥ w = 0 := by
  have ha := apply_indexAt_twistSumCore_mk_ne_zero (fun l ↦ (d l : ℤ)) hv
  have key (l : κ) : projectiveDifferential d p (mk 𝕜 v hv) (mfderivMk v w) l = 0 ↔
      (TauCeti.jacobiMatrixAt p v *ᵥ w) l = 0 := by
    rw [projectiveDifferential_mfderivMk_apply hp hv hzero, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ ha)]
  exact ⟨fun h ↦ funext fun l ↦ (key l).1 (congrFun h l),
    fun h ↦ funext fun l ↦ (key l).2 (congrFun h l)⟩

/-- **The kernel of the projective differential.** At a common zero `[v]` of a homogeneous family,
the kernel of the projective differential is the image of the kernel of the cone Jacobian under
the derivative of the projection `w ↦ [w]`. -/
theorem ker_projectiveDifferential_mk (hp : ∀ l, (p l).IsHomogeneous (d l))
    {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) (hzero : ∀ l, eval v (p l) = 0) :
    (projectiveDifferential d p (mk 𝕜 v hv)).ker =
      (TauCeti.jacobiMatrixAt p v).mulVecLin.ker.map (mfderivMk v : _ →ₗ[𝕜] Fin n → 𝕜) := by
  ext u
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := surjective_mfderivMk hv u
    exact ⟨w, (projectiveDifferential_mfderivMk_eq_zero_iff hp hv hzero w).1 hu, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (projectiveDifferential_mfderivMk_eq_zero_iff hp hv hzero w).2 hw

/-- **Full rank.** At a common zero `[v]` of a homogeneous family, the projective differential is
surjective exactly when the cone Jacobian `J_p(v)` is. -/
theorem surjective_projectiveDifferential_mk_iff (hp : ∀ l, (p l).IsHomogeneous (d l))
    {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) (hzero : ∀ l, eval v (p l) = 0) :
    Function.Surjective (projectiveDifferential d p (mk 𝕜 v hv)) ↔
      Function.Surjective (TauCeti.jacobiMatrixAt p v).mulVec := by
  set a := (twistSumCore (𝕜 := 𝕜) (n := n) fun l ↦ (d l : ℤ)).indexAt (mk 𝕜 v hv)
  have ha : v a ≠ 0 := apply_indexAt_twistSumCore_mk_ne_zero _ hv
  have hscale : Function.Bijective fun y : κ → 𝕜 ↦ fun l ↦ y l / v a ^ d l := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun y l ↦ y l * v a ^ d l, fun y ↦ ?_, fun y ↦ ?_⟩
    all_goals funext l; field_simp
  have hcomp : (projectiveDifferential d p (mk 𝕜 v hv) ∘ mfderivMk v) =
      (fun y : κ → 𝕜 ↦ fun l ↦ y l / v a ^ d l) ∘ (TauCeti.jacobiMatrixAt p v).mulVec :=
    funext fun w ↦ funext fun l ↦ projectiveDifferential_mfderivMk_apply hp hv hzero w l
  exact ((surjective_mfderivMk hv).of_comp_iff _).symm.trans
    ((congrArg Function.Surjective hcomp).to_iff.trans (Function.Surjective.of_comp_iff' hscale _))

/-- **Full rank on the chosen representative.** At a common zero `x` of a homogeneous family, the
projective differential is surjective exactly when the cone Jacobian at the chosen representative
`x.rep` is; by `TauCeti.mulVec_surjective_jacobiMatrixAt_iff_of_mk_eq_mk` this does not depend on
the representative. -/
theorem surjective_projectiveDifferential_iff (hp : ∀ l, (p l).IsHomogeneous (d l))
    {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hzero : ∀ l, eval x.rep (p l) = 0) :
    Function.Surjective (projectiveDifferential d p x) ↔
      Function.Surjective (TauCeti.jacobiMatrixAt p x.rep).mulVec := by
  conv_lhs => rw [← x.mk_rep]
  exact surjective_projectiveDifferential_mk_iff hp x.rep_ne_zero hzero

/-- The zeros of the section `homogeneousSumSection d p` of `⨁ₗ 𝒪(d l)` on `ℂℙⁿ` form the
projective zero locus of `p`. -/
theorem homogeneousSumSection_eq_zero_iff_mem_complexProjectiveZeroLocus
    {d : κ → ℕ} {p : κ → MvPolynomial (Fin (n + 1)) ℂ} (hp : ∀ l, (p l).IsHomogeneous (d l))
    {x : ℙ ℂ (Fin (n + 1) → ℂ)} :
    homogeneousSumSection d p x = 0 ↔ x ∈ TauCeti.complexProjectiveZeroLocus p := by
  rw [TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep hp,
    ← homogeneousSumSection_mk_eq_zero_iff hp x.rep_ne_zero, mk_rep]

end Projectivization

/-! ### The tangent and normal spaces of a smooth projective zero locus -/

namespace TauCeti

open Projectivization

variable {n : ℕ} {κ : Type*} [Fintype κ] {d : κ → ℕ} {p : κ → MvPolynomial (Fin (n + 1)) ℂ}
  (hp : ∀ l, (p l).IsHomogeneous (d l)) {s V : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
  (hV : IsOpen V) (hs : s = complexProjectiveZeroLocus p ∩ V)
  (hrank : ∀ L ∈ s, Function.Surjective (jacobiMatrixAt p L.rep).mulVec) {r : ℕ∞ω}

/-- **The tangent space of a smooth projective zero locus is the kernel of the projective
differential.** At a point `z` of a relatively open subset `s` of the zero locus on which the cone
Jacobian is surjective, the image of the differential of the inclusion into `ℂℙⁿ` is the kernel
of the projective differential at `z`. Unlike
`TauCeti.tangentRange_complexProjectiveZeroLocusEmbedding`, no chart is chosen. -/
theorem tangentRange_complexProjectiveZeroLocusEmbedding_eq_ker_projectiveDifferential
    (hr : r ≠ 0) (z : s) :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    (complexProjectiveZeroLocusEmbedding hp hV hs hrank r).isImmersion.tangentRange z hr =
      (projectiveDifferential d p z).ker := by
  let := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
  rw [tangentRange_complexProjectiveZeroLocusEmbedding hp hV hs hrank hr z
    (mem_affineOpen_twistSumCore_indexAt (fun l ↦ (d l : ℤ)) _)]
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [projectiveDifferential_apply hp _ u]
  -- The zero of the fibre of `⨁ₗ 𝒪(d l)` is that of its model fibre `κ → ℂ`.
  rfl

include hp hs hrank in
/-- **The projective differential is onto along a smooth projective zero locus.** At a point `z`
of a relatively open subset `s` of the zero locus on which the cone Jacobian is surjective, the
projective differential at `z` is surjective. -/
theorem surjective_projectiveDifferential_of_mem (z : s) :
    Function.Surjective (projectiveDifferential d p z) :=
  (surjective_projectiveDifferential_iff hp
    ((mem_complexProjectiveZeroLocus_iff_eval_rep hp _).1 (hs.subset z.property).1)).2
      (hrank z z.property)

/-- **The tangent sequence of a smooth projective zero locus, with values in `⨁ₗ 𝒪(d l)`.** At a
point `z` of a relatively open subset `s` of the zero locus on which the cone Jacobian is
surjective, the differential of the inclusion into `ℂℙⁿ` and the projective differential form a
sequence `0 → T_z s → T_z ℂℙⁿ → (⨁ₗ 𝒪(d l))_z → 0` exact at `T_z ℂℙⁿ`. It is also exact at
`T_z s`, since the inclusion is an immersion
(`TauCeti.isImmersionOfComplement_subtypeVal_complexProjectiveZeroLocus`), and at
`(⨁ₗ 𝒪(d l))_z` by `TauCeti.surjective_projectiveDifferential_of_mem`. -/
theorem exact_mfderiv_subtypeVal_projectiveDifferential (z : s) :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    Function.Exact (mfderiv 𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ) 𝓘(ℂ, Fin n → ℂ) Subtype.val z)
      (projectiveDifferential d p z) := by
  let := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
  intro u
  rw [projectiveDifferential_apply hp _ u]
  exact exact_mfderiv_subtypeVal_complexProjectiveZeroLocus hp hV hs hrank z
    (mem_affineOpen_twistSumCore_indexAt (fun l ↦ (d l : ℤ)) _) u

/-- **The normal space of a smooth projective zero locus is a fibre of `⨁ₗ 𝒪(d l)`.** At a point
`z` of a relatively open subset `s` of the zero locus on which the cone Jacobian is surjective,
the projective differential induces a continuous linear equivalence from the normal space of `s`
in `ℂℙⁿ` onto the fibre of `⨁ₗ 𝒪(d l)` at `z`
(`TauCeti.complexProjectiveZeroLocusNormalSpaceTwistSumEquiv_normalClass`). It is the
chart-independent form of `TauCeti.complexProjectiveZeroLocusNormalSpaceEquiv`, read in the frame
of the preferred chart at `z`. -/
noncomputable def complexProjectiveZeroLocusNormalSpaceTwistSumEquiv (hr : r ≠ 0) (z : s) :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    (complexProjectiveZeroLocusEmbedding hp hV hs hrank r).isImmersion.NormalSpace z hr ≃L[ℂ]
      (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber z :=
  let := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
  (complexProjectiveZeroLocusNormalSpaceEquiv hp hV hs hrank hr z
    (mem_affineOpen_twistSumCore_indexAt (fun l ↦ (d l : ℤ)) _)).trans
    ((trivializationAt (κ → ℂ) (twistSumCore fun l ↦ (d l : ℤ)).Fiber
      (z : ℙ ℂ (Fin (n + 1) → ℂ))).continuousLinearEquivAt ℂ z
        (mem_baseSet_trivializationAt _ _ _)).symm

/-- The normal-space equivalence of a smooth projective zero locus sends the normal class of an
ambient tangent vector `v` to the projective differential of `v`. -/
@[simp]
theorem complexProjectiveZeroLocusNormalSpaceTwistSumEquiv_normalClass (hr : r ≠ 0) (z : s)
    (v : TangentSpace 𝓘(ℂ, Fin n → ℂ) (z : ℙ ℂ (Fin (n + 1) → ℂ))) :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    complexProjectiveZeroLocusNormalSpaceTwistSumEquiv hp hV hs hrank hr z
        ((complexProjectiveZeroLocusEmbedding hp hV hs hrank r).isImmersion.normalClass z hr v) =
      projectiveDifferential d p z v := by
  let := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
  rw [complexProjectiveZeroLocusNormalSpaceTwistSumEquiv, ContinuousLinearEquiv.trans_apply,
    complexProjectiveZeroLocusNormalSpaceEquiv_normalClass]
  refine (ContinuousLinearEquiv.symm_apply_eq _).2 (funext fun l ↦ ?_)
  rw [Trivialization.continuousLinearEquivAt_apply' _ ⟨_, projectiveDifferential d p z v⟩
    ((trivializationAt _ _ _).mem_source.2 (mem_baseSet_trivializationAt _ _ _))]
  -- In the frame of the preferred chart at `z`, a fibre vector is read as itself.
  have h := twistSumCore_trivializationAt_apply_snd (fun l ↦ (d l : ℤ)) (z : ℙ ℂ (Fin (n + 1) → ℂ))
    z (projectiveDifferential d p z v) l
  rw [twistTransition_self _ (mem_affineOpen_twistSumCore_indexAt _ _), one_mul] at h
  exact (congrFun (projectiveDifferential_apply hp _ v) l).symm.trans h.symm

end TauCeti
