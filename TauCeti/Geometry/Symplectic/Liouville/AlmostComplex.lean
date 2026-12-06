/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Almost complex structures of contact type on a Liouville completion

Let `M` be a completion of the Liouville domain `W ⊆ M` (`TauCeti.IsLiouvilleCompletion`) for the
form `ω` with primitive `α`, let `Z` be its Liouville field (`ι_Z ω = α`), and let
`r = TauCeti.liouvilleRadialCoordinate Z W` be the radial coordinate of its cylindrical end
`M \ W`. An almost complex structure `J` is of **contact type** on a region of the end when
`dr ∘ J = -α` there. For such `J` the function `r ∘ u` is subharmonic along `J`-holomorphic curves
`u`, so holomorphic strips and their continuation families cannot escape into the end
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_strip_boundary_of_le_ends`):
Floer theory of exact Lagrangians in a Liouville completion is set up with compatible almost
complex structures of contact type at infinity.

This file shows that they exist, relative to a prescribed structure on a compact region. Given a
smooth almost complex structure `J₀` compatible with `ω` and `1 < R < R'`, there is a smooth
compatible `J` which equals `J₀` on `{r ≤ R}` and is of contact type on `{r ≥ R'}`, where moreover
`J Z = -X_r` for the Hamiltonian vector field `X_r` of `r`
(`TauCeti.IsLiouvilleCompletion.exists_compatible_eq_and_mvfderiv_apply_eq_neg`). In particular,
on a σ-compact completion there is, for every `R > 1`, a compatible `J` of contact type on
`{r > R}` (`TauCeti.IsLiouvilleCompletion.exists_compatible_mvfderiv_apply_eq_neg`). The structure
`J` is not claimed to be invariant under the Liouville flow.

On the end, `dr(Z) = r`, `α(Z) = 0`, `dr(X_r) = 0` and `α(X_r) = -r`, so `Z` and `X_r` span a plane
whose `ω`-orthogonal complement is `ker α ∩ ker dr`. Let `g₀ = ω(·, J₀ ·)`, let `ψ` be a smooth
transition from `0` on `r ≤ R` to `1` on `r ≥ R'`, and put `w = ψ(r) / r` and
`P = id - w dr ⊗ Z + w α ⊗ X_r`. The bilinear forms

  `g(u, v) = g₀(P u, P v) + w² (dr(u) dr(v) + α(u) α(v))`

form a smooth Riemannian metric, equal to `g₀` on `{r ≤ R}`. On `{r ≥ R'}`, `P` projects onto
`ker α ∩ ker dr` along `Z` and `X_r`, and `g(Z, v) = dr(v) / r`, `g(X_r, v) = -α(v) / r`. The
structure `J` is the polar normalization of `ω` for `g`
(`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure`). On `{r ≤ R}` it is `J₀`, the
polar normalization for the metric of `J₀`. On `{r ≥ R'}` the operator of `ω` for `g` sends `Z` to
`-r X_r` and `X_r` to `r Z`, so `J Z = -X_r`
(`TauCeti.SymplecticForm.polarComplexStructure_apply_eq_neg`), and since `J` is orthogonal,
`dr(J v) = r g(Z, J v) = r g(X_r, v) = -α(v)`.

## Main results

* `TauCeti.IsLiouvilleCompletion.exists_compatible_eq_and_mvfderiv_apply_eq_neg`: a compatible
  almost complex structure equal to a given one on `{r ≤ R}` and of contact type on `{r ≥ R'}`.
* `TauCeti.IsLiouvilleCompletion.exists_compatible_mvfderiv_apply_eq_neg`: a compatible almost
  complex structure of contact type on `{r > R}`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (almost complex structures of contact type on Liouville completions).
* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Section 7.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.5 (polar normalization of a symplectic form against an inner
  product).
-/

public section

open Bundle Filter
open scoped Manifold RealInnerProductSpace Topology

namespace TauCeti.IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {R R' : ℝ}

/-- Mathlib's derived `IsNormableSpace` instance on `TangentSpace I x` is stated with the model
space's `Module` instance, so instance search does not find it; restate it. -/
local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

/-- The weight `ψ(r) / r` of the contact-type metric, where `ψ` is a smooth transition from `0`
on `r ≤ R` to `1` on `r ≥ R'`. -/
private noncomputable def contactWeight (Z : (x : M) → TangentSpace I x) (W : Set M)
    (R R' : ℝ) (x : M) : ℝ :=
  Real.smoothTransition ((liouvilleRadialCoordinate Z W x - R) / (R' - R)) /
    liouvilleRadialCoordinate Z W x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
private theorem contactWeight_of_le {x : M} (hRR' : R < R')
    (hx : liouvilleRadialCoordinate Z W x ≤ R) : contactWeight Z W R R' x = 0 := by
  rw [contactWeight, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_div]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
private theorem contactWeight_of_ge {x : M} (hRR' : R < R')
    (hx : R' ≤ liouvilleRadialCoordinate Z W x) :
    contactWeight Z W R R' x = (liouvilleRadialCoordinate Z W x)⁻¹ := by
  rw [contactWeight, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith)), one_div]

/-- A map which agrees with a smooth map on `{r < R}`, for some `R > 1`, and is smooth at every
point outside `W`, is smooth. -/
private theorem contMDiff_of_eq_of_lt (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R) {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f g : M → N}
    (hf : ∀ x ∉ W, ContMDiffAt I I' (⊤ : ℕ∞) f x) (hg : ContMDiff I I' (⊤ : ℕ∞) g)
    (hfg : ∀ x, liouvilleRadialCoordinate Z W x < R → f x = g x) : ContMDiff I I' (⊤ : ℕ∞) f := by
  intro x
  by_cases hx : x ∈ W
  · have hxR : liouvilleRadialCoordinate Z W x < R := by
      rwa [(h.liouvilleRadialCoordinate_eq_one_iff hZ).2 hx]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (h.continuous_liouvilleRadialCoordinate hZ)
      continuous_const).mem_nhds hxR] with y hy using hfg y hy
  · exact hf x hx

private theorem contMDiff_contactWeight (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R) (hRR' : R < R') :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (contactWeight Z W R R') := by
  refine h.contMDiff_of_eq_of_lt hZ hR (g := fun _ ↦ 0) (fun x hx ↦ ?_) contMDiff_const
    fun x hx ↦ contactWeight_of_le hRR' hx.le
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition ((t - R) / (R' - R)) / t)
      (liouvilleRadialCoordinate Z W x) :=
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt).div contDiffAt_id
      (liouvilleRadialCoordinate_pos Z W x).ne'
  exact hr.comp_contMDiffAt (h.contMDiffAt_liouvilleRadialCoordinate hZ hx)

variable (ω α Z W R R') in
/-- The endomorphism `u ↦ u - w dr(u) Z + w α(u) X_r` of the tangent spaces, for the weight `w` of
`contactWeight`. Where `w = 1 / r`, it projects onto `ker α ∩ ker dr` along `Z` and `X_r`; where
`w = 0`, it is the identity. -/
private noncomputable def contactProjection (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) -
    (contactWeight Z W R R' x • mvfderiv I (liouvilleRadialCoordinate Z W) x).smulRight (Z x) +
    (SmoothForm.degreeOneEquiv α x).smulRight
      (contactWeight Z W R R' x • ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem contactProjection_apply (x : M) (u : TangentSpace I x) :
    contactProjection ω α W Z R R' x u = u -
      (contactWeight Z W R R' x * mvfderiv I (liouvilleRadialCoordinate Z W) x u) • Z x +
      (contactWeight Z W R R' x * α.val x ![u]) •
        ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x := by
  simp only [contactProjection, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_smul]
  rw [smul_eq_mul, mul_comm (α.val x ![u])]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Where the weight `w` vanishes, `contactProjection` is the identity. -/
private theorem contactProjection_apply_of_contactWeight_eq_zero {x : M}
    (hw : contactWeight Z W R R' x = 0) (u : TangentSpace I x) :
    contactProjection ω α W Z R R' x u = u := by
  simp [contactProjection, hw]

variable (ω α Z W R R') in
/-- The bilinear forms `g₀(P u, P v) + w² (dr(u) dr(v) + α(u) α(v))`, for the projection `P` of
`contactProjection` and the weight `w` of `contactWeight`. -/
private noncomputable def contactBilin
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g₀.inner x).bilinearComp (contactProjection ω α W Z R R' x)
      (contactProjection ω α W Z R R' x) +
    (contactWeight Z W R R' x • mvfderiv I (liouvilleRadialCoordinate Z W) x).smulRight
      (contactWeight Z W R R' x • mvfderiv I (liouvilleRadialCoordinate Z W) x) +
    (contactWeight Z W R R' x • SmoothForm.degreeOneEquiv α x).smulRight
      (contactWeight Z W R R' x • SmoothForm.degreeOneEquiv α x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem contactBilin_apply
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v : TangentSpace I x) :
    contactBilin ω α W Z R R' g₀ x u v =
      g₀.inner x (contactProjection ω α W Z R R' x u) (contactProjection ω α W Z R R' x v) +
        contactWeight Z W R R' x * mvfderiv I (liouvilleRadialCoordinate Z W) x u *
          (contactWeight Z W R R' x * mvfderiv I (liouvilleRadialCoordinate Z W) x v) +
        contactWeight Z W R R' x * α.val x ![u] * (contactWeight Z W R R' x * α.val x ![v]) := by
  simp only [contactBilin, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_eq_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem contactBilin_self_pos
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) {x : M}
    {u : TangentSpace I x} (hu : u ≠ 0) : 0 < contactBilin ω α W Z R R' g₀ x u u := by
  have hg (v : TangentSpace I x) : 0 ≤ g₀.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g₀.pos x v hv).le
  rw [contactBilin_apply]
  set w := contactWeight Z W R R' x
  by_cases hd : w * mvfderiv I (liouvilleRadialCoordinate Z W) x u = 0 ∧ w * α.val x ![u] = 0
  · -- Then `P u = u`, and the first term is positive.
    have hP : contactProjection ω α W Z R R' x u = u := by
      rw [contactProjection_apply, hd.1, hd.2]
      simp
    rw [hP, hd.1, hd.2]
    linarith [g₀.pos x u hu]
  · have := hg (contactProjection ω α W Z R R' x u)
    rcases not_and_or.1 hd with hd | hd
    · nlinarith [mul_self_pos.2 hd, mul_self_nonneg (w * α.val x ![u])]
    · nlinarith [mul_self_pos.2 hd,
        mul_self_nonneg (w * mvfderiv I (liouvilleRadialCoordinate Z W) x u)]

private theorem contMDiff_contactBilin (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R) (hRR' : R < R')
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
          (contactBilin ω α W Z R R' g₀ x)) := by
  have hw := h.contMDiff_contactWeight hZ hR hRR'
  -- The weighted differential `w dr` and the weighted field `w X_r` vanish on `{r < R}`.
  have ha : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x
        (contactWeight Z W R R' x • mvfderiv I (liouvilleRadialCoordinate Z W) x)) :=
    h.contMDiff_of_eq_of_lt hZ hR
      (fun x hx ↦ (hw x).smul_section (ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv
        ((h.contMDiffAt_liouvilleRadialCoordinate hZ hx).of_le (by simp))))
      (contMDiff_zeroSection ℝ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
      fun x hx ↦ by simp [contactWeight_of_le hRR' hx.le, zeroSection]
  have hY : ContMDiff I (I.prod 𝓘(ℝ, E)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' E
      (E := fun x : M ↦ TangentSpace I x) x
        (contactWeight Z W R R' x • ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x)) :=
    h.contMDiff_of_eq_of_lt hZ hR
      (fun x hx ↦ (hw x).smul_section
        (h.contMDiffAt_hamiltonianVectorField_liouvilleRadialCoordinate hZ hx))
      (contMDiff_zeroSection ℝ (fun x : M ↦ TangentSpace I x))
      fun x hx ↦ by simp [contactWeight_of_le hRR' hx.le, zeroSection]
  have hα := (SmoothForm.degreeOneEquiv α).contMDiff
  have hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x
        (contactWeight Z W R R' x • SmoothForm.degreeOneEquiv α x)) :=
    fun x ↦ (hw x).smul_section (hα x)
  have hZs := h.contMDiff_of_interior_eq hZ
  have hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (contactProjection ω α W Z R R' x)) :=
    fun x ↦ ((contMDiff_id_endomorphism x).sub_section
      ((ha x).clm_bundle_smulRight (hZs x))).add_section ((hα x).clm_bundle_smulRight (hY x))
  exact fun x ↦ (((g₀.contMDiff x).bilinearComp_bundle (hP x)).add_section
    ((ha x).clm_bundle_smulRight (ha x))).add_section ((hb x).clm_bundle_smulRight (hb x))

/-- The smooth metric `g₀(P u, P v) + w² (dr(u) dr(v) + α(u) α(v))` of `contactBilin`. -/
private noncomputable def contactMetric (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R) (hRR' : R < R')
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x) where
  inner := contactBilin ω α W Z R R' g₀
  symm x u v := by
    rw [contactBilin_apply, contactBilin_apply, g₀.symm]
    ring
  pos _ _ hu := contactBilin_self_pos g₀ hu
  isVonNBounded x := ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos (E := E) _
    fun _ hu ↦ contactBilin_self_pos g₀ hu
  contMDiff := h.contMDiff_contactBilin hZ hR hRR' g₀

/-- Where `r ≥ R'`, the bilinear form `contactBilin` pairs `Z` with `v` to `dr(v) / r` and `X_r`
with `v` to `-α(v) / r`. -/
private theorem contactBilin_apply_of_ge (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R) (hRR' : R < R')
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) {x : M}
    (hx : R' ≤ liouvilleRadialCoordinate Z W x) (v : TangentSpace I x) :
    contactBilin ω α W Z R R' g₀ x (Z x) v =
        (liouvilleRadialCoordinate Z W x)⁻¹ * mvfderiv I (liouvilleRadialCoordinate Z W) x v ∧
      contactBilin ω α W Z R R' g₀ x
          (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x) v =
        -((liouvilleRadialCoordinate Z W x)⁻¹ * α.val x ![v]) := by
  set r := liouvilleRadialCoordinate Z W
  set X := ω.hamiltonianVectorField r x
  have hxW : x ∉ W := (h.one_lt_liouvilleRadialCoordinate_iff hZ).1 (by linarith)
  have hr : r x ≠ 0 := (liouvilleRadialCoordinate_pos Z W x).ne'
  have hw := contactWeight_of_ge (Z := Z) (W := W) hRR' hx
  -- `dr(Z) = r`, `α(Z) = 0`, `dr(X_r) = 0` and `α(X_r) = -r`.
  have hdZ : mvfderiv I r x (Z x) = r x := h.mvfderiv_liouvilleRadialCoordinate_apply hZ hxW
  have hαZ : α.val x ![Z x] = 0 := by
    rw [← hZ, RoughForm.interior_apply, ← SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_self]
  have hdX : mvfderiv I r x X = 0 :=
    (h.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField r).mvfderiv_apply_self x
  have hαX : α.val x ![X] = -r x := h.apply_hamiltonianVectorField_liouvilleRadialCoordinate hZ hxW
  -- The projection kills both `Z` and `X_r`.
  have hPZ : contactProjection ω α W Z R R' x (Z x) = 0 := by
    rw [contactProjection_apply, hw, hdZ, hαZ, inv_mul_cancel₀ hr]
    simp
  have hPX : contactProjection ω α W Z R R' x X = 0 := by
    rw [contactProjection_apply, hw, hdX, hαX, mul_neg, inv_mul_cancel₀ hr]
    simp [X, r]
  constructor
  · rw [contactBilin_apply, hPZ, hw, hdZ, hαZ, inv_mul_cancel₀ hr]
    simp [r]
  · rw [contactBilin_apply, hPX, hw, hdX, hαX, mul_neg, inv_mul_cancel₀ hr]
    simp [r]

section Polar

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- If the metric of `M` is `contactBilin` for the metric `g₀ = ω(·, J₀ ·)`, the polar
normalization of `ω` is `J₀` on `{r ≤ R}`. -/
private theorem polarComplexStructure_apply_of_le (hRR' : R < R')
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (hinner : ∀ x (u v : TangentSpace I x), ⟪u, v⟫ = contactBilin ω α W Z R R' hJ₀.metric x u v)
    {x : M} (hx : liouvilleRadialCoordinate Z W x ≤ R) (v : TangentSpace I x) :
    hJ₀.isNondegenerate.polarComplexStructure x v = J₀ x v := by
  have hω := hJ₀.isNondegenerate
  have hw := contactWeight_of_le (Z := Z) (W := W) (R' := R') hRR' hx
  have hP := contactProjection_apply_of_contactWeight_eq_zero (ω := ω) (α := α) hw
  -- There the metric is the compatible metric of `J₀`, whose polar normalization is `J₀`.
  rw [hω.polarComplexStructure_apply,
    (hω.symplecticFormAt x).polarComplexStructure_eq_of_apply_eq_inner
      (J := J₀.almostComplexStructureAt x) fun u w ↦ ?_]
  · exact J₀.almostComplexStructureAt_apply x v
  · rw [hinner, contactBilin_apply, hP, hP, hw]
    simp only [zero_mul, add_zero]
    rw [SmoothTwoForm.Compatible.metric_inner,
      ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact hω.symplecticFormAt_apply x u _

/-- If the metric of `M` is `contactBilin`, the polar normalization `J` of `ω` is of contact type
on `{r ≥ R'}`: there `J Z = -X_r` and `dr ∘ J = -α`. -/
private theorem polarComplexStructure_apply_of_ge (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R) (hRR' : R < R')
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ x (u v : TangentSpace I x), ⟪u, v⟫ = contactBilin ω α W Z R R' g₀ x u v)
    {x : M} (hx : R' ≤ liouvilleRadialCoordinate Z W x) :
    h.isNondegenerate.polarComplexStructure x (Z x) =
        -ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x ∧
      ∀ v, mvfderiv I (liouvilleRadialCoordinate Z W) x
        (h.isNondegenerate.polarComplexStructure x v) = -α.val x ![v] := by
  have hω := h.isNondegenerate
  have hρ := liouvilleRadialCoordinate_pos Z W x
  have hb := h.contactBilin_apply_of_ge hZ hR hRR' g₀ hx
  -- The operator of `ω_x` for the metric sends `Z` to `-r X_r` and `X_r` to `r Z`.
  have hz (w : TangentSpace I x) : hω.symplecticFormAt x (Z x) w =
      -(liouvilleRadialCoordinate Z W x *
        ⟪ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x, w⟫) := by
    rw [hinner, (hb w).2, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothBundleForm.eval₂_apply, ← hZ, RoughForm.interior_apply]
    field_simp
  have hX (w : TangentSpace I x) :
      hω.symplecticFormAt x (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x) w =
        liouvilleRadialCoordinate Z W x * ⟪Z x, w⟫ := by
    rw [hinner, (hb w).1, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      hω.eval₂_hamiltonianVectorField]
    field_simp
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [hω.polarComplexStructure_apply]
    exact (hω.symplecticFormAt x).polarComplexStructure_apply_eq_neg hρ hz hX
  · -- `dr(J v) = r ⟪Z, J v⟫ = r ⟪X_r, v⟫ = -α(v)`.
    have h₁ := (hb (hω.polarComplexStructure x v)).1
    rw [← hinner, hω.polarComplexStructure_apply,
      (hω.symplecticFormAt x).inner_polarComplexStructure_apply_eq hρ hz hX v, hinner,
      (hb v).2] at h₁
    field_simp at h₁
    rw [hω.polarComplexStructure_apply]
    linarith

end Polar

/-- **Compatible almost complex structures of contact type on a Liouville completion.** Let `r`
be the radial coordinate of a completion of the Liouville domain `W`, and let `J₀` be a smooth
almost complex structure compatible with `ω`. For `1 < R < R'` there is a smooth almost complex
structure `J` compatible with `ω` which equals `J₀` on `{r ≤ R}` and is of contact type on
`{r ≥ R'}`: there `dr ∘ J = -α`, and `J` sends the Liouville field `Z` to `-X_r`, minus the
Hamiltonian vector field of `r`. -/
theorem exists_compatible_eq_and_mvfderiv_apply_eq_neg (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ω.Compatible J₀) (hR : 1 < R) (hRR' : R < R') :
    ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧
      (∀ x, liouvilleRadialCoordinate Z W x ≤ R → ∀ v, J x v = J₀ x v) ∧
      (∀ x, R' ≤ liouvilleRadialCoordinate Z W x →
        J x (Z x) = -ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x) ∧
      ∀ x, R' ≤ liouvilleRadialCoordinate Z W x → ∀ v,
        mvfderiv I (liouvilleRadialCoordinate Z W) x (J x v) = -α.val x ![v] := by
  -- `J` is the polar normalization of `ω` for the metric `contactMetric`.
  let g := contactMetric h hZ hR hRR' hJ₀.metric
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hinner (x : M) (u v : TangentSpace I x) :
      ⟪u, v⟫ = contactBilin ω α W Z R R' hJ₀.metric x u v :=
    Bundle.ContMDiffRiemannianMetric.inner_eq g x u v
  exact ⟨h.isNondegenerate.polarComplexStructure,
    h.isNondegenerate.compatible_polarComplexStructure,
    fun x hx v ↦ polarComplexStructure_apply_of_le hRR' hJ₀ hinner hx v,
    fun x hx ↦ (h.polarComplexStructure_apply_of_ge hZ hR hRR' _ hinner hx).1,
    fun x hx ↦ (h.polarComplexStructure_apply_of_ge hZ hR hRR' _ hinner hx).2⟩

/-- **Existence of compatible almost complex structures of contact type at infinity.** On a
σ-compact completion of the Liouville domain `W`, with radial coordinate `r`, for every `R > 1`
there is a smooth almost complex structure `J` compatible with `ω` which is of contact type on
`{r > R}`, `dr ∘ J = -α`. Such structures satisfy the hypotheses of the no-escape theorem
`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_strip_boundary_of_le_ends`. -/
theorem exists_compatible_mvfderiv_apply_eq_neg [SigmaCompactSpace M]
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R) :
    ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧
      ∀ x, R < liouvilleRadialCoordinate Z W x → ∀ v,
        mvfderiv I (liouvilleRadialCoordinate Z W) x (J x v) = -α.val x ![v] := by
  obtain ⟨J₀, hJ₀⟩ := h.isNondegenerate.exists_compatible
  obtain ⟨J, hJ, -, -, hJR⟩ := h.exists_compatible_eq_and_mvfderiv_apply_eq_neg hZ hJ₀
    (R := (1 + R) / 2) (R' := R) (by linarith) (by linarith)
  exact ⟨J, hJ, fun x hx ↦ hJR x hx.le⟩

end TauCeti.IsLiouvilleCompletion
