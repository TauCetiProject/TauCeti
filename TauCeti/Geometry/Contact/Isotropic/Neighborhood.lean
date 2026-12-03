/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.PrescribedDerivative
public import TauCeti.Geometry.Contact.Flat
public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Representative
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Contact neighbourhood germs of isotropic submanifolds

Let `α` and `β` be one-forms on manifolds `M` and `N`, and let `i : Q → M` and `j : Q → N` be
smooth embeddings which are isotropic, `i^* α = 0` and `j^* β = 0`, with `α` contact along `i(Q)`
and `β` contact along `j(Q)`. At `q : Q` the Levi orthogonal of the tangent image of `i` is

`L_q = {v ∈ T_(i q) M | α(v) = 0 and dα(di_q t, v) = 0 for all t}`,

and the conformal symplectic normal space of `i` at `q` is `L_q ⧸ di_q(T_q Q)`
(`TauCeti.ConformalSymplecticNormal`). This file proves the **isotropic neighbourhood theorem** in
its germ form
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isHorizontalMap`):
given linear maps `C q : T_(i q) M → T_(j q) N`, smooth along `Q`, which map `L_q` into the Levi
orthogonal of `j` and are conformal there, `dβ(C q v, C q w) = c q dα(v, w)` for a smooth
positive function `c`, there is a partial diffeomorphism `φ` from a neighbourhood of `i(Q)` with
`φ ∘ i = j` which pulls `β` back to a positive multiple of `α`. Only the values of `C` on the
Levi orthogonals are used. A lift to the Levi orthogonals of a smooth conformally symplectic
isomorphism of conformal symplectic normal bundles over the identity of `Q` is such a `C`; the
factor `c` is the identification of the contact lines `TM ⧸ ker α` and `TN ⧸ ker β` read in the
trivializations given by `α` and `β`. Neither `Q` nor `M` need be compact. The theorem does not
claim that `φ` induces the map of `C` on conformal symplectic normal spaces.

**The ambient extension.** By the neighbourhood theorem with prescribed first-order data
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul`) it suffices to
build from `C` linear isomorphisms `A q : T_(i q) M → T_(j q) N`, smooth along `Q`, with
`A q ∘ di_q = dj_q`, `β(A q v) = c q α(v)`, and `dβ(A q v, A q w) = c q dα(v, w)` on `ker α`.
They are written down by formulas. Fix Riemannian metrics `g_M` and `g_N`, let `h` be the metric
induced on `Q` along `i`, `P` the `g_M`-tangential part along `i` (`P(di_q t) = t`), `♭` the
contact flat map `v ↦ ι_v dα + α(v) α`, which is invertible at contact points, `R_α` the Reeb
vector and `π v = v - α(v) R_α`. The lift `ρ e = ♭⁻¹ (g_M(di_q e, π ·))` of a tangent vector `e`
of `Q` lies in `ker α`, and `dα(ρ e, w) = h(e, P w)` for `w ∈ ker α`; in particular
`dα(ρ e, di_q t) = h(e, t)`, so `ρ` spans a complement of `L_q` in `ker α`. Every `v ∈ ker α`
is `l + ρ a` with `l ∈ L_q`, where `a = h⁻¹ (dα(v, di_q ·))`. On the side of `j`, the lift `ρ'`
is built in the same way with `g_N` and then normalized so that `dβ(ρ' e, dj_q t) = h(e, t)`, and
`P'` is the `g_N`-tangential part along `j`. With `s = l - di_q (P l)` the normal part of `l`,

`A v = c α(v) R_β + (C s + dj (P l - P' (C s))) + (c ρ' a + ½ dj (P (ρ a) - c P' (ρ' a)))`.

The tangential corrections make `A` carry `dα` to `c dβ` on each pair of blocks: on `L_q × L_q`
by the hypothesis on `C`, since `dα(s, s') = dα(l, l')`; on `L_q × ρ(T_q Q)` because
`dβ(dj x, ρ' e) = -h(e, x)`; and on `ρ(T_q Q) × ρ(T_q Q)` because the pairings `h(e, P (ρ e'))`
and `h(e, P' (ρ' e'))` are antisymmetric in `e` and `e'`. A vector killed by `A` lies in `ker α`
and is `dα`-orthogonal to it, so it vanishes; hence `A` is invertible when `dim M = dim N`. Every
ingredient is a composite of smooth bundle data and inverses of smooth invertible families, so `A`
is smooth along `Q`. The induced metric and the tangential part are the devices of the ambient
extension in the coisotropic embedding theorem
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap`).

## Main results

* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isHorizontalMap`:
  isotropic embeddings whose Levi orthogonals are related by a smooth conformal map have
  neighbourhood germs related by a partial diffeomorphism pulling `β` back to a
  positive multiple of `α`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, which compares two contact structures
  after identifying their first-order data along the submanifold).
-/

public section

noncomputable section

open Bundle Manifold Function Set TopologicalSpace Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E E' H H' M Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]

/-! ### Complements of an isotropic submanifold in the contact hyperplanes -/

section Lift

variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (f : SmoothEmbedding J I ∞ Q M) (α : SmoothForm I M ℝ 1)

/-- The Riemannian metric induced on `Q` by a metric on `M` along an embedding `f`. -/
private abbrev inducedMetric : ContMDiffRiemannianMetric J ∞ E' (fun q : Q ↦ TangentSpace J q) :=
  g.pullback f (f.contMDiff.of_le (by simp)) fun q ↦ f.isImmersion.mfderiv_injective (by simp) q

private theorem inducedMetric_inner_apply (q : Q) (u w : TangentSpace J q) :
    (inducedMetric g f).inner q u w = g.inner (f q) (mfderiv J I f q u) (mfderiv J I f q w) :=
  ContMDiffRiemannianMetric.pullback_inner _ _ _ _ q u w

private theorem isInvertible_inducedMetric_inner (q : Q) :
    ((inducedMetric g f).inner q).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_pos ((inducedMetric g f).pos q)

/-- The tangential part `P w` of an ambient tangent vector `w` along `f`: the tangent vector of
`Q` whose image under `df_q` is the `g`-orthogonal projection of `w` onto the tangent image. -/
private def tangentialPart (q : Q) : TangentSpace I (f q) →L[ℝ] TangentSpace J q :=
  ((inducedMetric g f).inner q).inverse.comp
    (((ContinuousLinearMap.compL ℝ E' E ℝ).flip (mfderiv J I f q)).comp (g.inner (f q)))

private theorem tangentialPart_apply (q : Q) (w : TangentSpace I (f q)) :
    tangentialPart g f q w =
      ((inducedMetric g f).inner q).inverse ((g.inner (f q) w).comp (mfderiv J I f q)) :=
  -- `comp_apply`, `flip_apply` and `compL_apply` hold by `rfl` but cannot be applied here: the
  -- tangent-space instances do not unify with the model-space instances they expect.
  rfl

/-- The induced metric pairs the tangential part of `w` with `u` as `g` pairs `w` with `df_q u`. -/
private theorem inducedMetric_inner_tangentialPart (q : Q) (w : TangentSpace I (f q))
    (u : TangentSpace J q) :
    (inducedMetric g f).inner q (tangentialPart g f q w) u =
      g.inner (f q) w (mfderiv J I f q u) := by
  rw [tangentialPart_apply, (isInvertible_inducedMetric_inner g f q).self_apply_inverse]
  -- The remaining goal is `comp_apply`, which holds by `rfl` but cannot be rewritten with here: the
  -- tangent-space instances do not unify with the model-space instances it expects.
  rfl

private theorem tangentialPart_mfderiv (q : Q) (u : TangentSpace J q) :
    tangentialPart g f q (mfderiv J I f q u) = u := by
  rw [tangentialPart_apply]
  have h : (g.inner (f q) (mfderiv J I f q u)).comp (mfderiv J I f q) =
      (inducedMetric g f).inner q u :=
    ContinuousLinearMap.ext fun w ↦ (inducedMetric_inner_apply g f q u w).symm
  rw [h, (isInvertible_inducedMetric_inner g f q).inverse_apply_self]

/-- The normal part `w - df_q (P w)` of an ambient tangent vector `w` along `f`. -/
private def normalPart (q : Q) : TangentSpace I (f q) →L[ℝ] TangentSpace I (f q) :=
  ContinuousLinearMap.id ℝ (TangentSpace I (f q)) - (mfderiv J I f q).comp (tangentialPart g f q)

private theorem normalPart_apply (q : Q) (w : TangentSpace I (f q)) :
    normalPart g f q w = w - mfderiv J I f q (tangentialPart g f q w) :=
  rfl

private theorem normalPart_mfderiv (q : Q) (u : TangentSpace J q) :
    normalPart g f q (mfderiv J I f q u) = 0 := by
  rw [normalPart_apply, tangentialPart_mfderiv, sub_self]

/-- The projection `v ↦ v - α(v) R_α` of `T_x M` onto the contact hyperplane along the Reeb
vector. -/
private def reebProj (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) -
    (SmoothForm.degreeOneEquiv α x).smulRight (α.reebVectorField x)

private theorem reebProj_apply (x : M) (v : TangentSpace I x) :
    reebProj α x v = v - α.val x ![v] • α.reebVectorField x := by
  simp [reebProj]

/-- The lift `e ↦ ♭⁻¹ (g(df_q e, π ·))` of tangent vectors of `Q` to the contact hyperplane at
`f q`, where `♭` is the contact flat map of `α` and `π` the projection along the Reeb vector. Its
`dα`-pairing with `df_q t` is the induced metric of `e` and `t`. -/
private def contactLift (q : Q) : TangentSpace J q →L[ℝ] TangentSpace I (f q) :=
  (α.contactFlat (f q)).inverse.comp
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip (reebProj α (f q))).comp
      ((g.inner (f q)).comp (mfderiv J I f q)))

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
private theorem contactLift_apply (q : Q) (e : TangentSpace J q) :
    contactLift g f α q e =
      (α.contactFlat (f q)).inverse ((g.inner (f q) (mfderiv J I f q e)).comp
        (reebProj α (f q))) :=
  rfl

/-- The coefficient map `v ↦ h⁻¹ (♭ v ∘ df_q)`, where `h` is the induced metric: the tangent
vector `e` of `Q` with `h(e, ·) = dα(v, df_q ·)` for `v` in the contact hyperplane. -/
private def transverseCoeff (q : Q) : TangentSpace I (f q) →L[ℝ] TangentSpace J q :=
  ((inducedMetric g f).inner q).inverse.comp
    (((ContinuousLinearMap.compL ℝ E' E ℝ).flip (mfderiv J I f q)).comp (α.contactFlat (f q)))

private theorem transverseCoeff_apply (q : Q) (v : TangentSpace I (f q)) :
    transverseCoeff g f α q v =
      ((inducedMetric g f).inner q).inverse ((α.contactFlat (f q) v).comp (mfderiv J I f q)) :=
  rfl

variable {g f α} [FiniteDimensional ℝ E]

/-- At a contact point, the contact flat map takes the value `α(v)` on the Reeb vector. -/
private theorem contactFlat_reebVectorField {x : M} (hx : IsContactFormAt α.val x)
    (v : TangentSpace I x) : α.contactFlat x v (α.reebVectorField x) = α.val x ![v] := by
  rw [SmoothForm.contactFlat_apply, mextDeriv_apply_swap,
    SmoothForm.mextDeriv_reebVectorField_left_of_isContactFormAt hx,
    SmoothForm.apply_reebVectorField_of_isContactFormAt hx, neg_zero, zero_add, mul_one]

private theorem apply_reebProj {x : M} (hx : IsContactFormAt α.val x) (v : TangentSpace I x) :
    α.val x ![reebProj α x v] = 0 := by
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, reebProj_apply, map_sub, map_smul,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.apply_reebVectorField_of_isContactFormAt hx, smul_eq_mul, mul_one, sub_self]

omit [FiniteDimensional ℝ E] in
private theorem reebProj_of_apply_eq_zero {x : M} {v : TangentSpace I x}
    (hv : α.val x ![v] = 0) : reebProj α x v = v := by
  rw [reebProj_apply, hv, zero_smul, sub_zero]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
private theorem contactFlat_contactLift (hα : ∀ q, IsContactFormAt α.val (f q)) (q : Q)
    (e : TangentSpace J q) :
    α.contactFlat (f q) (contactLift g f α q e) =
      (g.inner (f q) (mfderiv J I f q e)).comp (reebProj α (f q)) := by
  rw [contactLift_apply, (SmoothForm.isInvertible_contactFlat_of_isContactFormAt
    (hα q)).self_apply_inverse]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The lift lies in the contact hyperplane. -/
private theorem apply_contactLift (hα : ∀ q, IsContactFormAt α.val (f q)) (q : Q)
    (e : TangentSpace J q) : α.val (f q) ![contactLift g f α q e] = 0 := by
  rw [← contactFlat_reebVectorField (hα q), contactFlat_contactLift hα,
    ContinuousLinearMap.comp_apply, reebProj_apply,
    SmoothForm.apply_reebVectorField_of_isContactFormAt (hα q), one_smul, sub_self, map_zero]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The `dα`-pairing of the lift of `e` with `w` is `g(df_q e, π w)`. -/
private theorem mextDeriv_contactLift_left (hα : ∀ q, IsContactFormAt α.val (f q)) (q : Q)
    (e : TangentSpace J q) (w : TangentSpace I (f q)) :
    mextDeriv α.val (f q) ![contactLift g f α q e, w] =
      g.inner (f q) (mfderiv J I f q e) (reebProj α (f q) w) := by
  have h := congrArg (fun φ ↦ φ w) (contactFlat_contactLift (g := g) hα q e)
  simp only [SmoothForm.contactFlat_apply, apply_contactLift hα, zero_mul, add_zero] at h
  exact h

variable (α) in
/-- The bilinear map `(v, w) ↦ dα(v, w)` at `x`, the flat map of `dα`. -/
private abbrev twoFormL (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  SmoothTwoForm.flat (mextDerivₗ I 1 α) x

omit [FiniteDimensional ℝ E] in
private theorem twoFormL_apply (x : M) (v w : TangentSpace I x) :
    twoFormL α x v w = mextDeriv α.val x ![v, w] := by
  rw [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]

omit [FiniteDimensional ℝ E] in
private theorem twoFormL_swap (x : M) (v w : TangentSpace I x) :
    twoFormL α x v w = -twoFormL α x w v := by
  rw [twoFormL_apply, twoFormL_apply, mextDeriv_apply_swap]

omit [FiniteDimensional ℝ E] in
/-- The induced metric pairs `e` with the tangential part of `w` as `g` pairs `df_q e` with `w`. -/
private theorem inducedMetric_inner_left_tangentialPart (q : Q) (e : TangentSpace J q)
    (w : TangentSpace I (f q)) :
    (inducedMetric g f).inner q e (tangentialPart g f q w) =
      g.inner (f q) (mfderiv J I f q e) w := by
  rw [ContMDiffRiemannianMetric.symm, inducedMetric_inner_tangentialPart, g.symm]

section Horizontal

variable (hf : IsHorizontalMap J α.kerDistribution f)
include hf

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The tangent images of an isotropic map lie in the kernel of `α`. -/
private theorem apply_mfderiv_of_isHorizontalMap (q : Q) (t : TangentSpace J q) :
    α.val (f q) ![mfderiv J I f q t] = 0 :=
  SmoothForm.mem_kerDistribution.1 (isHorizontalMap_iff_range_mfderiv_le.1 hf q ⟨t, rfl⟩)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The tangent images of an isotropic map are isotropic for `dα`. -/
private theorem twoFormL_mfderiv_mfderiv (q : Q) (t t' : TangentSpace J q) :
    twoFormL α (f q) (mfderiv J I f q t) (mfderiv J I f q t') = 0 := by
  have h := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ q t t')
    (SmoothForm.mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap f.contMDiff hf)
  have hv : (fun k ↦ mfderiv J I f q (![t, t'] k)) = ![mfderiv J I f q t, mfderiv J I f q t'] := by
    ext k
    fin_cases k <;> rfl
  rw [twoFormL_apply, ← hv]
  simpa [SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
private theorem contactFlat_mfderiv (q : Q) (v : TangentSpace I (f q)) (t : TangentSpace J q) :
    α.contactFlat (f q) v (mfderiv J I f q t) = twoFormL α (f q) v (mfderiv J I f q t) := by
  rw [SmoothForm.contactFlat_apply, twoFormL_apply, apply_mfderiv_of_isHorizontalMap hf, mul_zero,
    add_zero]

omit [FiniteDimensional ℝ E] in
/-- The coefficient of a vector vanishes exactly when the vector is `dα`-orthogonal to the
tangent image. -/
private theorem transverseCoeff_eq_zero_iff (q : Q) (v : TangentSpace I (f q)) :
    transverseCoeff g f α q v = 0 ↔ ∀ t, twoFormL α (f q) v (mfderiv J I f q t) = 0 := by
  obtain ⟨e, he⟩ := isInvertible_inducedMetric_inner g f q
  rw [transverseCoeff_apply, ← he, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe, e.symm.map_eq_zero_iff, ContinuousLinearMap.ext_iff]
  simp only [ContinuousLinearMap.comp_apply, contactFlat_mfderiv hf, zero_apply]

omit [FiniteDimensional ℝ E] in
private theorem transverseCoeff_mfderiv (q : Q) (t : TangentSpace J q) :
    transverseCoeff g f α q (mfderiv J I f q t) = 0 :=
  (transverseCoeff_eq_zero_iff hf q _).2 fun t' ↦ twoFormL_mfderiv_mfderiv hf q t t'

variable (hα : ∀ q, IsContactFormAt α.val (f q))
include hα

private theorem transverseCoeff_contactLift (q : Q) (e : TangentSpace J q) :
    transverseCoeff g f α q (contactLift g f α q e) = e := by
  rw [transverseCoeff_apply]
  have h : (α.contactFlat (f q) (contactLift g f α q e)).comp (mfderiv J I f q) =
      (inducedMetric g f).inner q e := by
    ext t
    rw [ContinuousLinearMap.comp_apply, contactFlat_contactLift hα, ContinuousLinearMap.comp_apply,
      reebProj_of_apply_eq_zero (apply_mfderiv_of_isHorizontalMap hf q t),
      inducedMetric_inner_apply]
  rw [h, (isInvertible_inducedMetric_inner g f q).inverse_apply_self]

private theorem transverseCoeff_reebProj (q : Q) (v : TangentSpace I (f q)) :
    transverseCoeff g f α q (reebProj α (f q) v) = transverseCoeff g f α q v := by
  rw [transverseCoeff_apply, transverseCoeff_apply]
  congr 1
  ext t
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, reebProj_apply, map_sub,
    map_smul, sub_apply, smul_apply,
    contactFlat_mfderiv hf q (α.reebVectorField (f q)), twoFormL_apply,
    SmoothForm.mextDeriv_reebVectorField_left_of_isContactFormAt (hα q), smul_zero, sub_zero]

omit hf in
/-- For `w` in the contact hyperplane, the `dα`-pairing of the lift of `e` with `w` is the
induced metric of `e` and the tangential part of `w`. -/
private theorem twoFormL_contactLift_left (q : Q) (e : TangentSpace J q) {w : TangentSpace I (f q)}
    (hw : α.val (f q) ![w] = 0) :
    twoFormL α (f q) (contactLift g f α q e) w =
      (inducedMetric g f).inner q e (tangentialPart g f q w) := by
  rw [twoFormL_apply, mextDeriv_contactLift_left hα, reebProj_of_apply_eq_zero hw,
    inducedMetric_inner_left_tangentialPart]

end Horizontal

/-! #### Smoothness -/

section Smooth

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The values of `α` along a smooth map, as linear maps. -/
private theorem contMDiff_degreeOneEquiv_comp {b : Y → M} (hb : ContMDiff IY I ∞ b) :
    ContMDiff IY (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (b y) (SmoothForm.degreeOneEquiv α (b y))) :=
  fun y ↦ SmoothForm.contMDiffAt_sectionAlong_degreeOneEquiv_iff.2 ((α.contMDiff.comp hb) y)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The Reeb vectors of `α` along a smooth map into the contact locus. -/
private theorem contMDiff_reebVectorField_comp {b : Y → M} (hb : ContMDiff IY I ∞ b)
    (hα : ∀ y, IsContactFormAt α.val (b y)) :
    ContMDiff IY (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ (⟨b y, α.reebVectorField (b y)⟩ : TangentBundle I M)) :=
  fun y ↦ SmoothForm.contMDiffAt_sectionAlong_reebVectorField (α := fun _ ↦ α)
    (Filter.Eventually.of_forall hα) ((α.contMDiff.comp hb) y)
    ((SmoothForm.contMDiff_mextDeriv α).comp hb y)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] [FiniteDimensional ℝ E] in
private theorem comp_reebProj (x : M) (φ : TangentSpace I x →L[ℝ] ℝ) :
    φ.comp (reebProj α x) = φ - φ (α.reebVectorField x) • SmoothForm.degreeOneEquiv α x := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, reebProj_apply, map_sub, map_smul, sub_apply,
    smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E'] in
variable (g f α) in
/-- **The lift is smooth** on the tangent bundle of `Q`. -/
private theorem contMDiff_contactLift (hα : ∀ q, IsContactFormAt α.val (f q)) :
    ContMDiff (J.prod 𝓘(ℝ, E')) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : TangentBundle J Q ↦
        (⟨f p.proj, contactLift g f α p.proj p.snd⟩ : TangentBundle I M)) := by
  have hb : ContMDiff (J.prod 𝓘(ℝ, E')) I ∞ (fun p : TangentBundle J Q ↦ f p.proj) :=
    f.contMDiff.comp (contMDiff_proj _)
  have hdf := f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  -- The covector `g(df_q e, ·)`.
  have hg := (g.contMDiff.comp hb).clm_bundle_apply (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) hdf
  have hR := contMDiff_reebVectorField_comp (α := α) hb fun p ↦ hα p.proj
  -- Its value on the Reeb vector.
  have hs : ContMDiff (J.prod 𝓘(ℝ, E')) 𝓘(ℝ) ∞ (fun p : TangentBundle J Q ↦
      g.inner (f p.proj) (mfderiv J I f p.proj p.snd) (α.reebVectorField (f p.proj))) :=
    fun p ↦ (hg p).clm_bundle_apply_scalar (hR p)
  have hθ := hg.sub_sectionAlong (hs.smul_totalSpace (contMDiff_degreeOneEquiv_comp (α := α) hb))
  have hflat : ContMDiff (J.prod 𝓘(ℝ, E')) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : TangentBundle J Q ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (f p.proj)
        (α.contactFlat (f p.proj))) :=
    (SmoothForm.contMDiff_contactFlat α).comp hb
  have hinv := hflat.clm_bundle_inverse (E₁ := fun x : M ↦ TangentSpace I x)
    (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    (ϕ := fun p : TangentBundle J Q ↦ α.contactFlat (f p.proj))
    fun p : TangentBundle J Q ↦ SmoothForm.isInvertible_contactFlat_of_isContactFormAt (hα p.proj)
  exact (hinv.clm_bundle_apply hθ).congr fun p ↦ by
    rw [contactLift_apply, comp_reebProj]

variable (g f α) in
omit [FiniteDimensional ℝ E] in
/-- The tangential part along `f` is smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiff_tangentialPart :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E')) ∞
      (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, tangentialPart g f p.proj p.snd⟩ : TangentBundle J Q)) :=
  have : IsManifold J (∞ + 1) Q := .of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  f.contMDiff_inverse_comp_mfderiv (m := ∞) (by simp) (inducedMetric g f).contMDiff
    (isInvertible_inducedMetric_inner g f) g.contMDiff

variable (g f α) in
omit [FiniteDimensional ℝ E] in
/-- The normal part along `f` is smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiff_normalPart :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, normalPart g f p.proj p.snd⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) :=
  have : IsManifold J (∞ + 1) Q := .of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_proj _,
    f.contMDiff_of_eq_sub_mfderiv_inverse (m := ∞) (by simp) (inducedMetric g f).contMDiff
      (isInvertible_inducedMetric_inner g f) g.contMDiff _ fun _ _ ↦ rfl⟩

variable (g f α) in
omit [FiniteDimensional ℝ E] in
/-- The coefficient map along `f` is smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiff_transverseCoeff :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E')) ∞
      (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, transverseCoeff g f α p.proj p.snd⟩ : TangentBundle J Q)) :=
  have : IsManifold J (∞ + 1) Q := .of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  f.contMDiff_inverse_comp_mfderiv (m := ∞) (by simp) (inducedMetric g f).contMDiff
    (isInvertible_inducedMetric_inner g f) (SmoothForm.contMDiff_contactFlat α)

end Smooth

end Lift

/-! ### The ambient extension -/

section Extension

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {K : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold K ∞ N]
  (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))
  (i : SmoothEmbedding J I ∞ Q M) (j : SmoothEmbedding J K ∞ Q N)
  (α : SmoothForm I M ℝ 1) (β : SmoothForm K N ℝ 1) (c : Q → ℝ)
  (C : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q))

/-- The lift on the side of `j`, normalized so that its `dβ`-pairing with `dj_q t` is the metric
induced along `i`. -/
private def targetLift (q : Q) : TangentSpace J q →L[ℝ] TangentSpace K (j q) :=
  (contactLift gN j β q).comp (((inducedMetric gN j).inner q).inverse.comp
    ((inducedMetric gM i).inner q))

/-- The component of an ambient tangent vector in the Levi orthogonal of the tangent image:
`v ↦ π v - ρ (a v)`, where `ρ` is the lift and `a` the coefficient map. -/
private def leviPart (q : Q) : TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) :=
  reebProj α (i q) - (contactLift gM i α q).comp (transverseCoeff gM i α q)

/-- The extension on the Levi orthogonal: `C` applied to the normal part, corrected along the
tangent image of `j`. -/
private def leviExtension (q : Q) : TangentSpace I (i q) →L[ℝ] TangentSpace K (j q) :=
  (C q).comp (normalPart gM i q) + (mfderiv J K j q).comp (tangentialPart gM i q) -
    (mfderiv J K j q).comp ((tangentialPart gN j q).comp ((C q).comp (normalPart gM i q)))

/-- The extension on the coefficients: `c` times the target lift, corrected along the tangent
image of `j`. -/
private def transverseExtension (q : Q) : TangentSpace J q →L[ℝ] TangentSpace K (j q) :=
  c q • targetLift gM gN i j β q +
    (2⁻¹ : ℝ) • (mfderiv J K j q).comp ((tangentialPart gM i q).comp (contactLift gM i α q)) -
    (c q / 2) • (mfderiv J K j q).comp ((tangentialPart gN j q).comp (targetLift gM gN i j β q))

/-- The **ambient extension** `A q : T_(i q) M → T_(j q) N`. It sends the Reeb vector of `α` to
`c q` times that of `β`, and on the contact hyperplane it is the Levi extension on the Levi
orthogonal part and the transverse extension on the coefficients. -/
private def isotropicExtension (q : Q) : TangentSpace I (i q) →L[ℝ] TangentSpace K (j q) :=
  c q • (SmoothForm.degreeOneEquiv α (i q)).smulRight (β.reebVectorField (j q)) +
    (leviExtension gM gN i j C q).comp (leviPart gM i α q) +
    (transverseExtension gM gN i j α β c q).comp (transverseCoeff gM i α q)

private theorem isotropicExtension_apply (q : Q) (v : TangentSpace I (i q)) :
    isotropicExtension gM gN i j α β c C q v =
      (c q * α.val (i q) ![v]) • β.reebVectorField (j q) +
        leviExtension gM gN i j C q (leviPart gM i α q v) +
        transverseExtension gM gN i j α β c q (transverseCoeff gM i α q v) := by
  simp [isotropicExtension, mul_smul]

private theorem isotropicExtension_apply' (q : Q) (v : TangentSpace I (i q)) :
    isotropicExtension gM gN i j α β c C q v =
      c q • (SmoothForm.degreeOneEquiv α (i q) v • β.reebVectorField (j q)) +
        leviExtension gM gN i j C q (leviPart gM i α q v) +
        transverseExtension gM gN i j α β c q (transverseCoeff gM i α q v) :=
  rfl

private theorem leviPart_apply' (q : Q) (v : TangentSpace I (i q)) :
    leviPart gM i α q v = v - SmoothForm.degreeOneEquiv α (i q) v • α.reebVectorField (i q) -
      contactLift gM i α q (transverseCoeff gM i α q v) :=
  rfl

private theorem leviExtension_apply (q : Q) (v : TangentSpace I (i q)) :
    leviExtension gM gN i j C q v = C q (normalPart gM i q v) +
      mfderiv J K j q (tangentialPart gM i q v) -
      mfderiv J K j q (tangentialPart gN j q (C q (normalPart gM i q v))) :=
  rfl

private theorem transverseExtension_apply (q : Q) (e : TangentSpace J q) :
    transverseExtension gM gN i j α β c q e = c q • targetLift gM gN i j β q e +
      (2⁻¹ : ℝ) • mfderiv J K j q (tangentialPart gM i q (contactLift gM i α q e)) -
      (c q / 2) • mfderiv J K j q (tangentialPart gN j q (targetLift gM gN i j β q e)) :=
  rfl

variable {gM gN i j α β c C} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (hi : IsHorizontalMap J α.kerDistribution i) (hj : IsHorizontalMap J β.kerDistribution j)
  (hα : ∀ q, IsContactFormAt α.val (i q)) (hβ : ∀ q, IsContactFormAt β.val (j q))

include hα in
private theorem apply_leviPart (q : Q) (v : TangentSpace I (i q)) :
    α.val (i q) ![leviPart gM i α q v] = 0 := by
  rw [leviPart, sub_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    apply_reebProj (hα q), ContinuousLinearMap.comp_apply, apply_contactLift hα, sub_zero]

include hi hα in
private theorem transverseCoeff_leviPart (q : Q) (v : TangentSpace I (i q)) :
    transverseCoeff gM i α q (leviPart gM i α q v) = 0 := by
  rw [leviPart, sub_apply, map_sub, transverseCoeff_reebProj hi hα,
    ContinuousLinearMap.comp_apply, transverseCoeff_contactLift hi hα, sub_self]

omit [FiniteDimensional ℝ E] in
/-- A vector of the contact hyperplane is its Levi orthogonal part plus the lift of its
coefficient. -/
private theorem leviPart_add_contactLift {q : Q} {v : TangentSpace I (i q)}
    (hv : α.val (i q) ![v] = 0) :
    leviPart gM i α q v + contactLift gM i α q (transverseCoeff gM i α q v) = v := by
  rw [leviPart, sub_apply, ContinuousLinearMap.comp_apply, reebProj_of_apply_eq_zero hv,
    sub_add_cancel]

omit [FiniteDimensional ℝ E] in
include hβ in
private theorem apply_targetLift (q : Q) (e : TangentSpace J q) :
    β.val (j q) ![targetLift gM gN i j β q e] = 0 :=
  apply_contactLift hβ q _

omit [FiniteDimensional ℝ E] in
include hβ in
/-- For `w` in the contact hyperplane of `β`, the `dβ`-pairing of the target lift of `e` with
`w` is the metric induced along `i` of `e` and the tangential part of `w` along `j`. -/
private theorem twoFormL_targetLift_left (q : Q) (e : TangentSpace J q)
    {w : TangentSpace K (j q)} (hw : β.val (j q) ![w] = 0) :
    twoFormL β (j q) (targetLift gM gN i j β q e) w =
      (inducedMetric gM i).inner q e (tangentialPart gN j q w) := by
  rw [targetLift, ContinuousLinearMap.comp_apply, twoFormL_contactLift_left hβ q _ hw,
    ContinuousLinearMap.comp_apply, (isInvertible_inducedMetric_inner gN j q).self_apply_inverse]

include hi hα in
/-- The Levi orthogonal part lies in the Levi orthogonal of the tangent image. -/
private theorem twoFormL_mfderiv_leviPart (q : Q) (v : TangentSpace I (i q))
    (t : TangentSpace J q) : twoFormL α (i q) (mfderiv J I i q t) (leviPart gM i α q v) = 0 := by
  rw [twoFormL_swap, (transverseCoeff_eq_zero_iff hi q _).1 (transverseCoeff_leviPart hi hα q v),
    neg_zero]

include hα in
/-- For `w` in the contact hyperplane, `dα(w, ρ e) = -h(e, P w)`. -/
private theorem twoFormL_contactLift_right (q : Q) (e : TangentSpace J q)
    {w : TangentSpace I (i q)} (hw : α.val (i q) ![w] = 0) :
    twoFormL α (i q) w (contactLift gM i α q e) =
      -(inducedMetric gM i).inner q e (tangentialPart gM i q w) := by
  rw [twoFormL_swap, twoFormL_contactLift_left hα q e hw]

omit [FiniteDimensional ℝ E] in
include hβ in
private theorem twoFormL_targetLift_right (q : Q) (e : TangentSpace J q)
    {w : TangentSpace K (j q)} (hw : β.val (j q) ![w] = 0) :
    twoFormL β (j q) w (targetLift gM gN i j β q e) =
      -(inducedMetric gM i).inner q e (tangentialPart gN j q w) := by
  rw [twoFormL_swap, twoFormL_targetLift_left hβ q e hw]

variable (hCL : ∀ q v, α.val (i q) ![v] = 0 →
    (∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0) →
      β.val (j q) ![C q v] = 0 ∧ ∀ t, mextDeriv β.val (j q) ![mfderiv J K j q t, C q v] = 0)
  (hCω : ∀ q v w, α.val (i q) ![v] = 0 →
    (∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0) → α.val (i q) ![w] = 0 →
    (∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, w] = 0) →
      mextDeriv β.val (j q) ![C q v, C q w] = c q * mextDeriv α.val (i q) ![v, w])

omit [FiniteDimensional ℝ E] in
include hi in
/-- The normal part of a vector of the Levi orthogonal stays in the Levi orthogonal, with the same
`dα`-pairings. -/
private theorem normalPart_mem_leviOrthogonal {q : Q} {l : TangentSpace I (i q)}
    (hl : α.val (i q) ![l] = 0) (hl' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l = 0) :
    α.val (i q) ![normalPart gM i q l] = 0 ∧
      ∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, normalPart gM i q l] = 0 := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [normalPart_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub,
      SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec, hl,
      apply_mfderiv_of_isHorizontalMap hi, sub_zero]
  · rw [← twoFormL_apply, normalPart_apply, map_sub, hl', twoFormL_mfderiv_mfderiv hi, sub_zero]

omit [FiniteDimensional ℝ E] in
include hi in
private theorem twoFormL_normalPart {q : Q} {l l' : TangentSpace I (i q)}
    (hl' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l = 0)
    (hm' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l' = 0) :
    twoFormL α (i q) (normalPart gM i q l) (normalPart gM i q l') = twoFormL α (i q) l l' := by
  have hl'' (t : TangentSpace J q) : twoFormL α (i q) l (mfderiv J I i q t) = 0 := by
    rw [twoFormL_swap, hl', neg_zero]
  simp only [normalPart_apply, map_sub, sub_apply, hl'', hm', twoFormL_mfderiv_mfderiv hi,
    sub_zero]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
include hi hj hCL hCω in
/-- **The Levi block.** On the Levi orthogonal, the extension carries `dα` to `c dβ`. -/
private theorem twoFormL_leviExtension {q : Q} {l l' : TangentSpace I (i q)}
    (hl : α.val (i q) ![l] = 0) (hl' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l = 0)
    (hm : α.val (i q) ![l'] = 0) (hm' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l' = 0) :
    twoFormL β (j q) (leviExtension gM gN i j C q l) (leviExtension gM gN i j C q l') =
      c q * twoFormL α (i q) l l' := by
  obtain ⟨hs, hs'⟩ := normalPart_mem_leviOrthogonal (gM := gM) hi hl hl'
  obtain ⟨hn, hn'⟩ := normalPart_mem_leviOrthogonal (gM := gM) hi hm hm'
  have hCl := hCL q _ hs hs'
  have hCm := hCL q _ hn hn'
  have h₁ (t : TangentSpace J q) :
      twoFormL β (j q) (C q (normalPart gM i q l)) (mfderiv J K j q t) = 0 := by
    rw [twoFormL_swap, twoFormL_apply, hCl.2 t, neg_zero]
  have h₂ (t : TangentSpace J q) :
      twoFormL β (j q) (mfderiv J K j q t) (C q (normalPart gM i q l')) = 0 := by
    rw [twoFormL_apply, hCm.2 t]
  have h₃ := twoFormL_mfderiv_mfderiv hj (α := β) q
  rw [← twoFormL_normalPart (gM := gM) hi hl' hm']
  simp only [leviExtension, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add,
    map_sub, h₁, h₂, h₃, add_zero, sub_zero, twoFormL_apply, hCω q _ _ hs hs' hn hn']

include hi hj hβ hCL in
/-- **The mixed block.** The extension carries the `dα`-pairing of a Levi orthogonal vector with
a lift to `c` times the `dβ`-pairing of their images. -/
private theorem twoFormL_leviExtension_transverseExtension {q : Q} {l : TangentSpace I (i q)}
    (hl : α.val (i q) ![l] = 0) (hl' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l = 0)
    (hα : ∀ q, IsContactFormAt α.val (i q)) (e : TangentSpace J q) :
    twoFormL β (j q) (leviExtension gM gN i j C q l) (transverseExtension gM gN i j α β c q e) =
      c q * twoFormL α (i q) l (contactLift gM i α q e) := by
  obtain ⟨hs, hs'⟩ := normalPart_mem_leviOrthogonal (gM := gM) hi hl hl'
  have hCl := hCL q _ hs hs'
  have h₁ (t : TangentSpace J q) :
      twoFormL β (j q) (C q (normalPart gM i q l)) (mfderiv J K j q t) = 0 := by
    rw [twoFormL_swap, twoFormL_apply, hCl.2 t, neg_zero]
  have h₂ (t : TangentSpace J q) : twoFormL β (j q) (mfderiv J K j q t)
      (targetLift gM gN i j β q e) = -(inducedMetric gM i).inner q e t := by
    rw [twoFormL_targetLift_right hβ q e (apply_mfderiv_of_isHorizontalMap hj q t),
      tangentialPart_mfderiv]
  have h₃ := twoFormL_mfderiv_mfderiv hj (α := β) q
  rw [twoFormL_contactLift_right hα q e hl]
  simp only [leviExtension, transverseExtension, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, h₁, h₂, h₃,
    twoFormL_targetLift_right hβ q e hCl.1, smul_eq_mul, mul_zero, add_zero, sub_zero]
  ring

include hj hβ in
/-- **The transverse block.** The extension carries the `dα`-pairing of two lifts to `c` times the
`dβ`-pairing of their images. -/
private theorem twoFormL_transverseExtension (hα : ∀ q, IsContactFormAt α.val (i q)) (q : Q)
    (e e' : TangentSpace J q) :
    twoFormL β (j q) (transverseExtension gM gN i j α β c q e)
        (transverseExtension gM gN i j α β c q e') =
      c q * twoFormL α (i q) (contactLift gM i α q e) (contactLift gM i α q e') := by
  have h₁ (t : TangentSpace J q) (e₀ : TangentSpace J q) :
      twoFormL β (j q) (targetLift gM gN i j β q e₀) (mfderiv J K j q t) =
        (inducedMetric gM i).inner q e₀ t := by
    rw [twoFormL_targetLift_left hβ q e₀ (apply_mfderiv_of_isHorizontalMap hj q t),
      tangentialPart_mfderiv]
  have h₂ (t : TangentSpace J q) (e₀ : TangentSpace J q) :
      twoFormL β (j q) (mfderiv J K j q t) (targetLift gM gN i j β q e₀) =
        -(inducedMetric gM i).inner q e₀ t := by
    rw [twoFormL_swap, h₁]
  have h₃ := twoFormL_mfderiv_mfderiv hj (α := β) q
  -- The pairings of two lifts are antisymmetric in the coefficients.
  have hT : twoFormL β (j q) (targetLift gM gN i j β q e) (targetLift gM gN i j β q e') =
      (inducedMetric gM i).inner q e (tangentialPart gN j q (targetLift gM gN i j β q e')) :=
    twoFormL_targetLift_left hβ q e (apply_targetLift hβ q e')
  have hT' : (inducedMetric gM i).inner q e' (tangentialPart gN j q (targetLift gM gN i j β q e)) =
      -(inducedMetric gM i).inner q e (tangentialPart gN j q (targetLift gM gN i j β q e')) := by
    rw [← twoFormL_targetLift_left hβ q e' (apply_targetLift hβ q e), twoFormL_swap, hT]
  have hL : twoFormL α (i q) (contactLift gM i α q e) (contactLift gM i α q e') =
      (inducedMetric gM i).inner q e (tangentialPart gM i q (contactLift gM i α q e')) :=
    twoFormL_contactLift_left hα q e (apply_contactLift hα q e')
  have hL' : (inducedMetric gM i).inner q e' (tangentialPart gM i q (contactLift gM i α q e)) =
      -(inducedMetric gM i).inner q e (tangentialPart gM i q (contactLift gM i α q e')) := by
    rw [← twoFormL_contactLift_left hα q e' (apply_contactLift hα q e), twoFormL_swap, hL]
  rw [hL]
  simp only [transverseExtension, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, h₁, h₂, h₃, hT, hT', hL',
    smul_eq_mul, mul_zero, add_zero, sub_zero, neg_neg]
  ring

omit [FiniteDimensional ℝ E] in
include hi in
private theorem leviPart_mfderiv (q : Q) (t : TangentSpace J q) :
    leviPart gM i α q (mfderiv J I i q t) = mfderiv J I i q t := by
  rw [leviPart, sub_apply, ContinuousLinearMap.comp_apply, transverseCoeff_mfderiv hi q t, map_zero,
    sub_zero, reebProj_of_apply_eq_zero (apply_mfderiv_of_isHorizontalMap hi q t)]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
include hi in
/-- **The ambient extension extends `dj_q ∘ di_q⁻¹`.** -/
private theorem isotropicExtension_mfderiv (q : Q) (t : TangentSpace J q) :
    isotropicExtension gM gN i j α β c C q (mfderiv J I i q t) = mfderiv J K j q t := by
  rw [isotropicExtension_apply, apply_mfderiv_of_isHorizontalMap hi, mul_zero, zero_smul, zero_add,
    leviPart_mfderiv hi, transverseCoeff_mfderiv hi q t, map_zero, add_zero, leviExtension_apply,
    normalPart_mfderiv, map_zero, map_zero, map_zero, zero_add, sub_zero, tangentialPart_mfderiv]

include hi hj hα hβ hCL in
/-- **The ambient extension carries `β` to `c α`.** -/
private theorem apply_isotropicExtension (q : Q) (v : TangentSpace I (i q)) :
    β.val (j q) ![isotropicExtension gM gN i j α β c C q v] = c q * α.val (i q) ![v] := by
  obtain ⟨hs, hs'⟩ := normalPart_mem_leviOrthogonal (gM := gM) hi
    (apply_leviPart (gM := gM) hα q v) (twoFormL_mfderiv_leviPart (gM := gM) hi hα q v)
  have hl := hCL q _ hs hs'
  have hdj (t : TangentSpace J q) : SmoothForm.degreeOneEquiv β (j q) (mfderiv J K j q t) = 0 := by
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, apply_mfderiv_of_isHorizontalMap hj]
  have hT (e : TangentSpace J q) :
      SmoothForm.degreeOneEquiv β (j q) (targetLift gM gN i j β q e) = 0 := by
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, apply_targetLift hβ]
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, isotropicExtension_apply]
  simp only [leviExtension, transverseExtension, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, hdj, hT,
    SmoothForm.degreeOneEquiv_apply_apply_vec, hl.1,
    SmoothForm.apply_reebVectorField_of_isContactFormAt (hβ q), smul_eq_mul, mul_one, mul_zero,
    add_zero, sub_zero]

include hi hj hα hβ hCL hCω in
/-- **The ambient extension carries `dβ` to `c dα` on the contact hyperplane.** -/
private theorem twoFormL_isotropicExtension {q : Q} {v w : TangentSpace I (i q)}
    (hv : α.val (i q) ![v] = 0) (hw : α.val (i q) ![w] = 0) :
    twoFormL β (j q) (isotropicExtension gM gN i j α β c C q v)
        (isotropicExtension gM gN i j α β c C q w) =
      c q * twoFormL α (i q) v w := by
  have hA (u : TangentSpace I (i q)) (hu : α.val (i q) ![u] = 0) :
      isotropicExtension gM gN i j α β c C q u =
        leviExtension gM gN i j C q (leviPart gM i α q u) +
          transverseExtension gM gN i j α β c q (transverseCoeff gM i α q u) := by
    rw [isotropicExtension_apply, hu, mul_zero, zero_smul, zero_add]
  have hl := apply_leviPart (gM := gM) hα q v
  have hl' := apply_leviPart (gM := gM) hα q w
  have hlt := twoFormL_mfderiv_leviPart (gM := gM) hi hα q v
  have hlt' := twoFormL_mfderiv_leviPart (gM := gM) hi hα q w
  -- The mixed block in the other order, by antisymmetry.
  have hUL : twoFormL β (j q) (transverseExtension gM gN i j α β c q (transverseCoeff gM i α q v))
      (leviExtension gM gN i j C q (leviPart gM i α q w)) =
        c q * twoFormL α (i q) (contactLift gM i α q (transverseCoeff gM i α q v))
          (leviPart gM i α q w) := by
    rw [twoFormL_swap, twoFormL_leviExtension_transverseExtension hi hj hβ hCL hl' hlt' hα,
      twoFormL_swap (α := α) (i q) (leviPart gM i α q w)]
    ring
  have hv' := leviPart_add_contactLift (gM := gM) hv
  have hw' := leviPart_add_contactLift (gM := gM) hw
  rw [hA v hv, hA w hw]
  conv_rhs => rw [← hv', ← hw']
  simp only [map_add, add_apply, twoFormL_leviExtension hi hj hCL hCω hl hlt hl' hlt',
    twoFormL_leviExtension_transverseExtension hi hj hβ hCL hl hlt hα, hUL,
    twoFormL_transverseExtension hj hβ hα]
  ring

include hi hj hα hβ hCL hCω in
/-- **The ambient extension is injective**: a vector it kills is in the kernel of `α` by the
first identity, and `dα`-orthogonal to the contact hyperplane by the second. -/
private theorem injective_isotropicExtension (hc : ∀ q, 0 < c q) (q : Q) :
    Injective (isotropicExtension gM gN i j α β c C q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hv₀ : α.val (i q) ![v] = 0 := by
    have h := apply_isotropicExtension (gM := gM) (gN := gN) (c := c) (C := C) hi hj hα hβ hCL q v
    rw [hv, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (hc q).ne'
  have hω (w : TangentSpace I (i q)) (hw : α.val (i q) ![w] = 0) : twoFormL α (i q) v w = 0 := by
    have h := twoFormL_isotropicExtension (gM := gM) (gN := gN) (C := C) hi hj hα hβ hCL hCω hv₀
      hw
    rw [hv, map_zero, zero_apply] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (hc q).ne'
  -- So `v` is killed by the contact flat map, which is invertible.
  have hflat : α.contactFlat (i q) v = 0 := by
    ext w
    rw [SmoothForm.contactFlat_apply, hv₀, zero_mul, add_zero, ← twoFormL_apply, zero_apply]
    have hw : w = reebProj α (i q) w + α.val (i q) ![w] • α.reebVectorField (i q) := by
      rw [reebProj_apply, sub_add_cancel]
    rw [hw, map_add, map_smul, hω _ (apply_reebProj (hα q) w), twoFormL_swap, twoFormL_apply,
      SmoothForm.mextDeriv_reebVectorField_left_of_isContactFormAt (hα q), neg_zero, smul_zero,
      add_zero]
  exact (SmoothForm.isInvertible_contactFlat_of_isContactFormAt (hα q)).bijective.1
    (hflat.trans (map_zero _).symm)

include hα in
/-- The Levi orthogonal part is smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiff_leviPart :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, leviPart gM i α p.proj p.snd⟩ :
          TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)))) := by
  have hbase : ContMDiff (J.prod 𝓘(ℝ, E)) J ∞ (π E ((i : Q → M) *ᵖ (TangentSpace I))) :=
    contMDiff_proj _
  have hib : ContMDiff (J.prod 𝓘(ℝ, E)) I ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ i p.proj) :=
    i.contMDiff.comp hbase
  have hv := Pullback.contMDiff_lift (F := E) (E := TangentSpace I) i i.contMDiff
  have ha : ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        SmoothForm.degreeOneEquiv α (i p.proj) p.snd) :=
    fun p ↦ (contMDiff_degreeOneEquiv_comp (α := α) hib p).clm_bundle_apply_scalar (hv p)
  -- `π v` and the lift of the coefficient of `v`.
  have hπ := hv.sub_sectionAlong (ha.smul_totalSpace
    (contMDiff_reebVectorField_comp (α := α) hib fun p ↦ hα p.proj))
  have hρ := (contMDiff_contactLift gM i α hα).comp (contMDiff_transverseCoeff gM i α)
  exact (Bundle.Pullback.contMDiff_iff i i.contMDiff).2 ⟨hbase, (hπ.sub_sectionAlong hρ).congr
    fun p ↦ congrArg (TotalSpace.mk (i p.proj)) (leviPart_apply' gM i α p.proj p.snd)⟩

omit [FiniteDimensional ℝ F] in
include hα in
/-- The Levi extension of the Levi orthogonal part is smooth, when `C` is. -/
private theorem contMDiff_leviExtension_leviPart
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N))) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        leviExtension gM gN i j C p.proj (leviPart gM i α p.proj p.snd)⟩ : TangentBundle K N)) := by
  have hdj := j.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  have hl := contMDiff_leviPart (gM := gM) hα
  -- `C` applied to the normal part of `l`, also as a vector of the bundle pulled back along `j`.
  have hCl := hC.comp ((contMDiff_normalPart gM i).comp hl)
  have hClj : ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, C p.proj (normalPart gM i p.proj (leviPart gM i α p.proj p.snd))⟩ :
          TotalSpace F ((j : Q → N) *ᵖ (TangentSpace K)))) :=
    (Bundle.Pullback.contMDiff_iff j j.contMDiff).2 ⟨contMDiff_proj _, hCl⟩
  have hPl : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        mfderiv J K j p.proj (tangentialPart gM i p.proj (leviPart gM i α p.proj p.snd))⟩ :
          TangentBundle K N)) :=
    hdj.comp ((contMDiff_tangentialPart gM i).comp hl)
  have hPCl : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        mfderiv J K j p.proj (tangentialPart gN j p.proj
          (C p.proj (normalPart gM i p.proj (leviPart gM i α p.proj p.snd))))⟩ :
          TangentBundle K N)) :=
    hdj.comp ((contMDiff_tangentialPart gN j).comp hClj)
  exact ((hCl.add_sectionAlong hPl).sub_sectionAlong hPCl).congr fun p ↦
    congrArg (TotalSpace.mk (j p.proj)) (leviExtension_apply gM gN i j C p.proj _)

omit [FiniteDimensional ℝ E] in
include hβ in
/-- The target lift of the coefficient is smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiff_targetLift_transverseCoeff :
    ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        targetLift gM gN i j β p.proj (transverseCoeff gM i α p.proj p.snd)⟩ :
          TangentBundle K N)) := by
  -- The vector `h_j⁻¹ (h_i e)` of `Q`, smooth on the tangent bundle of `Q`.
  have hid : ContMDiff (J.prod 𝓘(ℝ, E')) (J.prod 𝓘(ℝ, E')) ∞
      (fun p : TangentBundle J Q ↦ (⟨p.proj, p.snd⟩ : TangentBundle J Q)) := contMDiff_id
  have hhi := ((inducedMetric gM i).contMDiff.comp (contMDiff_proj _)).clm_bundle_apply
    (F₂ := E' →L[ℝ] ℝ) (E₂ := fun q : Q ↦ TangentSpace J q →L[ℝ] ℝ) hid
  have hhj : ContMDiff (J.prod 𝓘(ℝ, E')) (J.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞
      (fun p : TangentBundle J Q ↦ TotalSpace.mk' (E' →L[ℝ] E' →L[ℝ] ℝ)
        (E := fun q : Q ↦ TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ) p.proj
        ((inducedMetric gN j).inner p.proj)) :=
    (inducedMetric gN j).contMDiff.comp (contMDiff_proj _)
  have hm := (hhj.clm_bundle_inverse (E₁ := fun q : Q ↦ TangentSpace J q)
    (E₂ := fun q : Q ↦ TangentSpace J q →L[ℝ] ℝ)
    (ϕ := fun p : TangentBundle J Q ↦ (inducedMetric gN j).inner p.proj)
    fun p : TangentBundle J Q ↦ isInvertible_inducedMetric_inner gN j p.proj).clm_bundle_apply hhi
  exact ((contMDiff_contactLift gN j β hβ).comp hm).comp (contMDiff_transverseCoeff gM i α)

include hα hβ in
/-- The transverse extension of the coefficient is smooth, when `c` is. -/
private theorem contMDiff_transverseExtension_transverseCoeff (hc : ContMDiff J 𝓘(ℝ) ∞ c) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        transverseExtension gM gN i j α β c p.proj (transverseCoeff gM i α p.proj p.snd)⟩ :
          TangentBundle K N)) := by
  have hdj := j.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  have hcb : ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ c p.proj) :=
    hc.comp (contMDiff_proj _)
  have hT := contMDiff_targetLift_transverseCoeff (gM := gM) (gN := gN) (i := i) (α := α) hβ
  -- The lifts, as vectors of the bundles pulled back along `i` and `j`.
  have hρi : ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, contactLift gM i α p.proj (transverseCoeff gM i α p.proj p.snd)⟩ :
          TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)))) :=
    (Bundle.Pullback.contMDiff_iff i i.contMDiff).2 ⟨contMDiff_proj _,
      (contMDiff_contactLift gM i α hα).comp (contMDiff_transverseCoeff gM i α)⟩
  have hTj : ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, targetLift gM gN i j β p.proj (transverseCoeff gM i α p.proj p.snd)⟩ :
          TotalSpace F ((j : Q → N) *ᵖ (TangentSpace K)))) :=
    (Bundle.Pullback.contMDiff_iff j j.contMDiff).2 ⟨contMDiff_proj _, hT⟩
  have hA₁ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        c p.proj • targetLift gM gN i j β p.proj (transverseCoeff gM i α p.proj p.snd)⟩ :
          TangentBundle K N)) :=
    hcb.smul_totalSpace hT
  have hA₂ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        (2⁻¹ : ℝ) • mfderiv J K j p.proj (tangentialPart gM i p.proj
          (contactLift gM i α p.proj (transverseCoeff gM i α p.proj p.snd)))⟩ :
          TangentBundle K N)) :=
    (contMDiff_const (c := (2⁻¹ : ℝ))).smul_totalSpace
      (hdj.comp ((contMDiff_tangentialPart gM i).comp hρi))
  have hA₃ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        (c p.proj / 2) • mfderiv J K j p.proj (tangentialPart gN j p.proj
          (targetLift gM gN i j β p.proj (transverseCoeff gM i α p.proj p.snd)))⟩ :
          TangentBundle K N)) :=
    (hcb.div_const 2).smul_totalSpace (hdj.comp ((contMDiff_tangentialPart gN j).comp hTj))
  exact ((hA₁.add_sectionAlong hA₂).sub_sectionAlong hA₃).congr fun p ↦
    congrArg (TotalSpace.mk (j p.proj)) (transverseExtension_apply gM gN i j α β c p.proj _)

include hα hβ in
/-- **The ambient extension is smooth** on the pulled-back ambient tangent bundle, when `c` is
smooth and `C` is smooth there. -/
private theorem contMDiff_isotropicExtension (hc : ContMDiff J 𝓘(ℝ) ∞ c)
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N))) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, isotropicExtension gM gN i j α β c C p.proj p.snd⟩ : TangentBundle K N)) := by
  have hbase : ContMDiff (J.prod 𝓘(ℝ, E)) J ∞ (π E ((i : Q → M) *ᵖ (TangentSpace I))) :=
    contMDiff_proj _
  have hv := Pullback.contMDiff_lift (F := E) (E := TangentSpace I) i i.contMDiff
  have ha : ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        SmoothForm.degreeOneEquiv α (i p.proj) p.snd) :=
    fun p ↦ (contMDiff_degreeOneEquiv_comp (α := α) (i.contMDiff.comp hbase)
      p).clm_bundle_apply_scalar (hv p)
  -- The Reeb term `c α(v) R_β`.
  have h₁ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        c p.proj • (SmoothForm.degreeOneEquiv α (i p.proj) p.snd •
          β.reebVectorField (j p.proj))⟩ : TangentBundle K N)) :=
    (hc.comp hbase).smul_totalSpace (ha.smul_totalSpace
      (contMDiff_reebVectorField_comp (α := β) (j.contMDiff.comp hbase) fun p ↦ hβ p.proj))
  exact ((h₁.add_sectionAlong (contMDiff_leviExtension_leviPart hα hC)).add_sectionAlong
    (contMDiff_transverseExtension_transverseCoeff hα hβ hc)).congr fun p ↦
    congrArg (TotalSpace.mk (j p.proj)) (isotropicExtension_apply' gM gN i j α β c C p.proj _)

end Extension

/-! ### The neighbourhood theorem -/

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold K ∞ N] [FiniteDimensional ℝ E] [I.Boundaryless] [K.Boundaryless] [J.Boundaryless]
  [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N] [Nonempty Q]
  {α : SmoothForm I M ℝ 1} {β : SmoothForm K N ℝ 1}

/-- **Contact neighbourhood germs of isotropic submanifolds.** Let `i : Q → M` and `j : Q → N` be
smooth embeddings of a nonempty manifold which are isotropic, `i^* α = 0` and `j^* β = 0`, with
the one-forms `α` contact along `i(Q)` and `β` contact along `j(Q)`, where `M` and `N` are
finite-dimensional of the same dimension, boundaryless, Hausdorff and second countable. Let
`C q : T_(i q) M → T_(j q) N` be linear maps, smooth on the pulled-back tangent bundle, which map
the Levi orthogonal `{v | α(v) = 0, dα(di_q ·, v) = 0}` of the tangent image of `i` into that of
`j`, conformally for a smooth positive function `c`: `dβ(C q v, C q w) = c q dα(v, w)` there. A
lift of a smooth conformally symplectic isomorphism of conformal symplectic normal bundles over the
identity of `Q` is such a `C`, with `c` the factor on the contact lines trivialized by `α` and `β`.
Then there is a partial diffeomorphism `φ` from `M` to `N` whose
source contains `i(Q)`, with `φ ∘ i = j`, which pulls `β` back to a positive multiple of `α` at
every point of its source. Neither `Q` nor `M` need be compact. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isHorizontalMap
    (i : SmoothEmbedding J I ∞ Q M) (j : SmoothEmbedding J K ∞ Q N)
    (hi : IsHorizontalMap J α.kerDistribution i) (hj : IsHorizontalMap J β.kerDistribution j)
    (hα : ∀ q, IsContactFormAt α.val (i q)) (hβ : ∀ q, IsContactFormAt β.val (j q))
    (hdim : finrank ℝ E = finrank ℝ F) {c : Q → ℝ} (hc : ContMDiff J 𝓘(ℝ) ∞ c)
    (hc₀ : ∀ q, 0 < c q) {C : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N)))
    (hCL : ∀ q v, α.val (i q) ![v] = 0 →
      (∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0) →
        β.val (j q) ![C q v] = 0 ∧ ∀ t, mextDeriv β.val (j q) ![mfderiv J K j q t, C q v] = 0)
    (hCω : ∀ q v w, α.val (i q) ![v] = 0 →
      (∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0) → α.val (i q) ![w] = 0 →
      (∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, w] = 0) →
        mextDeriv β.val (j q) ![C q v, C q w] = c q * mextDeriv α.val (i q) ![v, w]) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = j ∧
      ∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x := by
  -- Auxiliary smooth Riemannian metrics on `M` and `N`.
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := K.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  obtain ⟨gN⟩ := nonempty_contMDiffRiemannianMetric (IB := K) (n := ⊤) (F := F)
    (E := fun y : N ↦ TangentSpace K y)
  set A := isotropicExtension gM gN i j α β c C
  have hA (q : Q) : ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i j A q) q :=
    Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt i
      (⟨j, j.contMDiff.continuous⟩ : C(Q, N)) (j.contMDiff q) A
      fun _ ↦ contMDiff_isotropicExtension hα hβ hc hC _
  have hAinv (q : Q) : (A q).IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).2
      (injective_isotropicExtension hi hj hα hβ hCL hCω hc₀ q)
  have hAi (q : Q) : (A q).comp (mfderiv J I i q) = mfderiv J K j q :=
    ContinuousLinearMap.ext (isotropicExtension_mfderiv hi q)
  refine i.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul j.contMDiff j.isEmbedding.isInducing
    hA hAinv hAi hα hc₀ (apply_isotropicExtension hi hj hα hβ hCL) fun q v hv w hw ↦ ?_
  rw [RoughForm.mem_ker] at hv hw
  rw [← twoFormL_apply, ← twoFormL_apply]
  exact twoFormL_isotropicExtension hi hj hα hβ hCL hCω hv hw

end TauCeti.SmoothEmbedding
