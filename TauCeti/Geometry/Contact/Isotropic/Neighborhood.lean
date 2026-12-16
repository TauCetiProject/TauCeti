/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.PrescribedDerivative
public import TauCeti.Geometry.Contact.Flat
public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Riemannian
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Contact.PrescribedDerivative.Isotropic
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
`φ ∘ i = j` which pulls `β` back to a positive multiple of `α`, equal to `c q • α` at `i q`. Only
the values of `C` on the Levi orthogonals are used. A lift to the Levi orthogonals of a smooth
conformally symplectic isomorphism of conformal symplectic normal bundles over the identity of `Q`
is such a `C`; the factor `c` is the identification of the contact lines `TM ⧸ ker α` and
`TN ⧸ ker β` read in the trivializations given by `α` and `β`, and `φ` induces exactly this
identification of the contact lines along `Q`. Neither `Q` nor `M` need be compact. The theorem does
not claim that `φ` induces the map of `C` on conformal symplectic normal spaces.

**The conformal symplectic normal map.** When `i(Q)` is closed in `M` and `C` maps the tangent
image `di_q(T_q Q) ⊆ L_q` into `dj_q(T_q Q)`, as a lift of a map of conformal symplectic normal
bundles does, `φ` can moreover be chosen so that `dφ_(i q) v - C q v` lies in `dj_q(T_q Q)` for
every `v ∈ L_q`: it induces exactly the map `L_q ⧸ di_q(T_q Q) → L'_q ⧸ dj_q(T_q Q)` of `C q`
(`exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq_add_of_isHorizontalMap`,
in the namespace `TauCeti.SmoothEmbedding`). For this, the neighbourhood theorem with prescribed
first-order data is replaced by its version along closed isotropic embeddings, whose germ has the
prescribed differential on the contact hyperplanes
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq`).
On `L_q` that differential is the value `C s + dj (P l - P' (C s))` of the ambient extension below,
where `s = l - di_q (P l)`, so it differs from `C l` by a vector of `dj_q(T_q Q)`.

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
is smooth along `Q`. The induced metric and the tangential part
(`TauCeti.SmoothEmbedding.inducedMetric`, `TauCeti.SmoothEmbedding.tangentialPart`) are shared with
the ambient extension in the coisotropic embedding theorem
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap`).

The ambient extension is also available on its own, for any smooth factor `c`
(`TauCeti.SmoothEmbedding.exists_ambientExtension_of_isHorizontalMap`). On the Levi orthogonal
its value `C s + dj (P l - P' (C s))` involves neither `α` nor `β`. So extensions built from
different contact forms agree there, which is what gluing them along a contact structure without a
global contact form requires (`TauCeti.Geometry.Contact.Isotropic.Distribution`).

## Main results

* `TauCeti.SmoothEmbedding.exists_ambientExtension_of_isHorizontalMap`:
  smooth first-order data carrying `α` to `c α` and `dα` to `c dα` on `ker α`, with values on the
  Levi orthogonal independent of `α` and `β`.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isHorizontalMap`:
  isotropic embeddings whose Levi orthogonals are related by a smooth conformal map have
  neighbourhood germs related by a partial diffeomorphism pulling `β` back to a
  positive multiple of `α`, which induces the conformal factor on the contact lines.
* `exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq_add_of_isHorizontalMap`:
  in the namespace `TauCeti.SmoothEmbedding`, for a closed isotropic embedding, the germ can be
  chosen to induce the map of conformal symplectic normal spaces given by `C` as well.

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

/-- The lift `e ↦ ♭⁻¹ (g(df_q e, π ·))` of tangent vectors of `Q` to the contact hyperplane at
`f q`, where `♭` is the contact flat map of `α` and `π` the projection along the Reeb vector. Its
`dα`-pairing with `df_q t` is the induced metric of `e` and `t`. -/
private def contactLift (q : Q) : TangentSpace J q →L[ℝ] TangentSpace I (f q) :=
  (α.contactFlat (f q)).inverse.comp
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip (α.reebProj (f q))).comp
      ((g.inner (f q)).comp (mfderiv J I f q)))

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
private theorem contactLift_apply (q : Q) (e : TangentSpace J q) :
    contactLift g f α q e =
      (α.contactFlat (f q)).inverse ((g.inner (f q) (mfderiv J I f q e)).comp
        (α.reebProj (f q))) :=
  -- `comp_apply`, `flip_apply` and `compL_apply` hold by `rfl` but cannot be applied here: the
  -- tangent-space instances do not unify with the model-space instances they expect.
  rfl

/-- The coefficient map `v ↦ h⁻¹ (♭ v ∘ df_q)`, where `h` is the induced metric: the tangent
vector `e` of `Q` with `h(e, ·) = dα(v, df_q ·)` for `v` in the contact hyperplane. -/
private def transverseCoeff (q : Q) : TangentSpace I (f q) →L[ℝ] TangentSpace J q :=
  ((f.inducedMetric g).inner q).inverse.comp
    (((ContinuousLinearMap.compL ℝ E' E ℝ).flip (mfderiv J I f q)).comp (α.contactFlat (f q)))

private theorem transverseCoeff_apply (q : Q) (v : TangentSpace I (f q)) :
    transverseCoeff g f α q v =
      ((f.inducedMetric g).inner q).inverse ((α.contactFlat (f q) v).comp (mfderiv J I f q)) :=
  -- As for `contactLift_apply`, the tangent-space instances block rewriting with `comp_apply`,
  -- `flip_apply` and `compL_apply`, which hold by `rfl`.
  rfl

variable {g f α} [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
private theorem contactFlat_contactLift (hα : ∀ q, IsContactFormAt α.val (f q)) (q : Q)
    (e : TangentSpace J q) :
    α.contactFlat (f q) (contactLift g f α q e) =
      (g.inner (f q) (mfderiv J I f q e)).comp (α.reebProj (f q)) := by
  rw [contactLift_apply, (SmoothForm.isInvertible_contactFlat_of_isContactFormAt
    (hα q)).self_apply_inverse]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The lift lies in the contact hyperplane. -/
private theorem apply_contactLift (hα : ∀ q, IsContactFormAt α.val (f q)) (q : Q)
    (e : TangentSpace J q) : α.val (f q) ![contactLift g f α q e] = 0 := by
  rw [← SmoothForm.contactFlat_reebVectorField_of_isContactFormAt (hα q),
    contactFlat_contactLift hα, ContinuousLinearMap.comp_apply,
    SmoothForm.reebProj_reebVectorField_of_isContactFormAt (hα q), map_zero]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The `dα`-pairing of the lift of `e` with `w` is `g(df_q e, π w)`. -/
private theorem mextDeriv_contactLift_left (hα : ∀ q, IsContactFormAt α.val (f q)) (q : Q)
    (e : TangentSpace J q) (w : TangentSpace I (f q)) :
    mextDeriv α.val (f q) ![contactLift g f α q e, w] =
      g.inner (f q) (mfderiv J I f q e) (α.reebProj (f q) w) := by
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

section Horizontal

variable (hf : IsHorizontalMap J α.kerDistribution f)
include hf

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The tangent images of an isotropic map are isotropic for `dα`. -/
private theorem twoFormL_mfderiv_mfderiv (q : Q) (t t' : TangentSpace J q) :
    twoFormL α (f q) (mfderiv J I f q t) (mfderiv J I f q t') = 0 := by
  rw [twoFormL_apply]
  exact SmoothForm.mextDeriv_mfderiv_mfderiv_of_isHorizontalMap f.contMDiff hf q t t'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
private theorem contactFlat_mfderiv (q : Q) (v : TangentSpace I (f q)) (t : TangentSpace J q) :
    α.contactFlat (f q) v (mfderiv J I f q t) = twoFormL α (f q) v (mfderiv J I f q t) := by
  rw [SmoothForm.contactFlat_apply, twoFormL_apply,
    SmoothForm.apply_mfderiv_of_isHorizontalMap hf, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] in
/-- The coefficient of a vector vanishes exactly when the vector is `dα`-orthogonal to the
tangent image. -/
private theorem transverseCoeff_eq_zero_iff (q : Q) (v : TangentSpace I (f q)) :
    transverseCoeff g f α q v = 0 ↔ ∀ t, twoFormL α (f q) v (mfderiv J I f q t) = 0 := by
  obtain ⟨e, he⟩ := f.isInvertible_inducedMetric_inner g q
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
      (f.inducedMetric g).inner q e := by
    ext t
    rw [ContinuousLinearMap.comp_apply, contactFlat_contactLift hα, ContinuousLinearMap.comp_apply,
      SmoothForm.reebProj_of_apply_eq_zero (SmoothForm.apply_mfderiv_of_isHorizontalMap hf q t),
      inducedMetric_inner_apply]
  rw [h, (f.isInvertible_inducedMetric_inner g q).inverse_apply_self]

private theorem transverseCoeff_reebProj (q : Q) (v : TangentSpace I (f q)) :
    transverseCoeff g f α q (α.reebProj (f q) v) = transverseCoeff g f α q v := by
  rw [transverseCoeff_apply, transverseCoeff_apply]
  congr 1
  ext t
  simp [SmoothForm.reebProj_apply, contactFlat_mfderiv hf q,
    SmoothForm.mextDeriv_reebVectorField_left_of_isContactFormAt (hα q)]

omit hf in
/-- For `w` in the contact hyperplane, the `dα`-pairing of the lift of `e` with `w` is the
induced metric of `e` and the tangential part of `w`. -/
private theorem twoFormL_contactLift_left (q : Q) (e : TangentSpace J q) {w : TangentSpace I (f q)}
    (hw : α.val (f q) ![w] = 0) :
    twoFormL α (f q) (contactLift g f α q e) w =
      (f.inducedMetric g).inner q e (f.tangentialPart g q w) := by
  rw [twoFormL_apply, mextDeriv_contactLift_left hα, SmoothForm.reebProj_of_apply_eq_zero hw,
    inducedMetric_inner_tangentialPart_right]

end Horizontal

/-! #### Smoothness -/

section Smooth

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
  have hR := SmoothForm.contMDiff_reebVectorField_comp (α := α) hb fun p ↦ hα p.proj
  -- Its value on the Reeb vector.
  have hs : ContMDiff (J.prod 𝓘(ℝ, E')) 𝓘(ℝ) ∞ (fun p : TangentBundle J Q ↦
      g.inner (f p.proj) (mfderiv J I f p.proj p.snd) (α.reebVectorField (f p.proj))) :=
    fun p ↦ (hg p).clm_bundle_apply_scalar (hR p)
  have hθ :=
    hg.sub_sectionAlong (hs.smul_totalSpace (SmoothForm.contMDiff_degreeOneEquiv_comp α hb))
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
    rw [contactLift_apply, SmoothForm.comp_reebProj]

variable (g f α) in
omit [FiniteDimensional ℝ E] in
/-- The coefficient map along `f` is smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiff_transverseCoeff :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E')) ∞
      (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, transverseCoeff g f α p.proj p.snd⟩ : TangentBundle J Q)) :=
  have : IsManifold J (∞ + 1) Q := .of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  f.contMDiff_inverse_comp_mfderiv (m := ∞) (by simp) (f.inducedMetric g).contMDiff
    (f.isInvertible_inducedMetric_inner g) (SmoothForm.contMDiff_contactFlat α)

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
  (contactLift gN j β q).comp (((j.inducedMetric gN).inner q).inverse.comp
    ((i.inducedMetric gM).inner q))

/-- The component of an ambient tangent vector in the Levi orthogonal of the tangent image:
`v ↦ π v - ρ (a v)`, where `ρ` is the lift and `a` the coefficient map. -/
private def leviPart (q : Q) : TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) :=
  α.reebProj (i q) - (contactLift gM i α q).comp (transverseCoeff gM i α q)

/-- The extension on the Levi orthogonal: `C` applied to the normal part, corrected along the
tangent image of `j`. -/
private def leviExtension (q : Q) : TangentSpace I (i q) →L[ℝ] TangentSpace K (j q) :=
  (C q).comp (i.normalPart gM q) + (mfderiv J K j q).comp (i.tangentialPart gM q) -
    (mfderiv J K j q).comp ((j.tangentialPart gN q).comp ((C q).comp (i.normalPart gM q)))

/-- The extension on the coefficients: `c` times the target lift, corrected along the tangent
image of `j`. -/
private def transverseExtension (q : Q) : TangentSpace J q →L[ℝ] TangentSpace K (j q) :=
  c q • targetLift gM gN i j β q +
    (2⁻¹ : ℝ) • (mfderiv J K j q).comp ((i.tangentialPart gM q).comp (contactLift gM i α q)) -
    (c q / 2) • (mfderiv J K j q).comp ((j.tangentialPart gN q).comp (targetLift gM gN i j β q))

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
        transverseExtension gM gN i j α β c q (transverseCoeff gM i α q v) := by
  rw [isotropicExtension_apply, mul_smul, SmoothForm.degreeOneEquiv_apply_apply_vec]

private theorem leviPart_apply' (q : Q) (v : TangentSpace I (i q)) :
    leviPart gM i α q v = v - SmoothForm.degreeOneEquiv α (i q) v • α.reebVectorField (i q) -
      contactLift gM i α q (transverseCoeff gM i α q v) := by
  simp [leviPart, SmoothForm.reebProj_apply]

private theorem leviExtension_apply (q : Q) (v : TangentSpace I (i q)) :
    leviExtension gM gN i j C q v = C q (i.normalPart gM q v) +
      mfderiv J K j q (i.tangentialPart gM q v) -
      mfderiv J K j q (j.tangentialPart gN q (C q (i.normalPart gM q v))) := by
  simp [leviExtension]

private theorem transverseExtension_apply (q : Q) (e : TangentSpace J q) :
    transverseExtension gM gN i j α β c q e = c q • targetLift gM gN i j β q e +
      (2⁻¹ : ℝ) • mfderiv J K j q (i.tangentialPart gM q (contactLift gM i α q e)) -
      (c q / 2) • mfderiv J K j q (j.tangentialPart gN q (targetLift gM gN i j β q e)) := by
  simp [transverseExtension]

variable {gM gN i j α β c C} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (hi : IsHorizontalMap J α.kerDistribution i) (hj : IsHorizontalMap J β.kerDistribution j)
  (hα : ∀ q, IsContactFormAt α.val (i q)) (hβ : ∀ q, IsContactFormAt β.val (j q))

include hα in
private theorem apply_leviPart (q : Q) (v : TangentSpace I (i q)) :
    α.val (i q) ![leviPart gM i α q v] = 0 := by
  simp [leviPart, SmoothForm.apply_reebProj_of_isContactFormAt (hα q), apply_contactLift hα]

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
  rw [leviPart, sub_apply, ContinuousLinearMap.comp_apply, SmoothForm.reebProj_of_apply_eq_zero hv,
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
      (i.inducedMetric gM).inner q e (j.tangentialPart gN q w) := by
  rw [targetLift, ContinuousLinearMap.comp_apply, twoFormL_contactLift_left hβ q _ hw,
    ContinuousLinearMap.comp_apply, (j.isInvertible_inducedMetric_inner gN q).self_apply_inverse]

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
      -(i.inducedMetric gM).inner q e (i.tangentialPart gM q w) := by
  rw [twoFormL_swap, twoFormL_contactLift_left hα q e hw]

omit [FiniteDimensional ℝ E] in
include hβ in
private theorem twoFormL_targetLift_right (q : Q) (e : TangentSpace J q)
    {w : TangentSpace K (j q)} (hw : β.val (j q) ![w] = 0) :
    twoFormL β (j q) w (targetLift gM gN i j β q e) =
      -(i.inducedMetric gM).inner q e (j.tangentialPart gN q w) := by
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
    α.val (i q) ![i.normalPart gM q l] = 0 ∧
      ∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, i.normalPart gM q l] = 0 := by
  refine ⟨?_, fun t ↦ ?_⟩
  · simp [normalPart_apply, hl, SmoothForm.apply_mfderiv_of_isHorizontalMap hi]
  · rw [← twoFormL_apply, normalPart_apply, map_sub, hl', twoFormL_mfderiv_mfderiv hi, sub_zero]

omit [FiniteDimensional ℝ E] in
include hi in
private theorem twoFormL_normalPart {q : Q} {l l' : TangentSpace I (i q)}
    (hl' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l = 0)
    (hm' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l' = 0) :
    twoFormL α (i q) (i.normalPart gM q l) (i.normalPart gM q l') = twoFormL α (i q) l l' := by
  have hl'' (t : TangentSpace J q) : twoFormL α (i q) l (mfderiv J I i q t) = 0 := by
    rw [twoFormL_swap, hl', neg_zero]
  simp only [normalPart_apply, map_sub, sub_apply, hl'', hm', twoFormL_mfderiv_mfderiv hi,
    sub_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
include hi hCL in
/-- `C` maps the normal part of a vector of the Levi orthogonal into the kernel of `β`, and
`dβ`-orthogonally to the tangent image of `j` on both sides. -/
private theorem mem_leviOrthogonal_map_normalPart {q : Q} {l : TangentSpace I (i q)}
    (hl : α.val (i q) ![l] = 0) (hl' : ∀ t, twoFormL α (i q) (mfderiv J I i q t) l = 0) :
    β.val (j q) ![C q (i.normalPart gM q l)] = 0 ∧
      (∀ t, twoFormL β (j q) (mfderiv J K j q t) (C q (i.normalPart gM q l)) = 0) ∧
      ∀ t, twoFormL β (j q) (C q (i.normalPart gM q l)) (mfderiv J K j q t) = 0 := by
  obtain ⟨hs, hs'⟩ := normalPart_mem_leviOrthogonal (gM := gM) hi hl hl'
  have hCl := hCL q _ hs hs'
  refine ⟨hCl.1, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [twoFormL_apply, hCl.2 t]
  · rw [twoFormL_swap, twoFormL_apply, hCl.2 t, neg_zero]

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
  have h₁ := (mem_leviOrthogonal_map_normalPart (gM := gM) hi hCL hl hl').2.2
  have h₂ := (mem_leviOrthogonal_map_normalPart (gM := gM) hi hCL hm hm').2.1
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
  obtain ⟨hCl, -, h₁⟩ := mem_leviOrthogonal_map_normalPart (gM := gM) hi hCL hl hl'
  have h₂ (t : TangentSpace J q) : twoFormL β (j q) (mfderiv J K j q t)
      (targetLift gM gN i j β q e) = -(i.inducedMetric gM).inner q e t := by
    rw [twoFormL_targetLift_right hβ q e (SmoothForm.apply_mfderiv_of_isHorizontalMap hj q t),
      tangentialPart_mfderiv]
  have h₃ := twoFormL_mfderiv_mfderiv hj (α := β) q
  rw [twoFormL_contactLift_right hα q e hl]
  simp only [leviExtension, transverseExtension, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, h₁, h₂, h₃,
    twoFormL_targetLift_right hβ q e hCl, smul_eq_mul, mul_zero, add_zero, sub_zero]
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
        (i.inducedMetric gM).inner q e₀ t := by
    rw [twoFormL_targetLift_left hβ q e₀ (SmoothForm.apply_mfderiv_of_isHorizontalMap hj q t),
      tangentialPart_mfderiv]
  have h₂ (t : TangentSpace J q) (e₀ : TangentSpace J q) :
      twoFormL β (j q) (mfderiv J K j q t) (targetLift gM gN i j β q e₀) =
        -(i.inducedMetric gM).inner q e₀ t := by
    rw [twoFormL_swap, h₁]
  have h₃ := twoFormL_mfderiv_mfderiv hj (α := β) q
  -- The pairings of two lifts are antisymmetric in the coefficients.
  have hT : twoFormL β (j q) (targetLift gM gN i j β q e) (targetLift gM gN i j β q e') =
      (i.inducedMetric gM).inner q e (j.tangentialPart gN q (targetLift gM gN i j β q e')) :=
    twoFormL_targetLift_left hβ q e (apply_targetLift hβ q e')
  have hT' : (i.inducedMetric gM).inner q e' (j.tangentialPart gN q (targetLift gM gN i j β q e)) =
      -(i.inducedMetric gM).inner q e (j.tangentialPart gN q (targetLift gM gN i j β q e')) := by
    rw [← twoFormL_targetLift_left hβ q e' (apply_targetLift hβ q e), twoFormL_swap, hT]
  have hL : twoFormL α (i q) (contactLift gM i α q e) (contactLift gM i α q e') =
      (i.inducedMetric gM).inner q e (i.tangentialPart gM q (contactLift gM i α q e')) :=
    twoFormL_contactLift_left hα q e (apply_contactLift hα q e')
  have hL' : (i.inducedMetric gM).inner q e' (i.tangentialPart gM q (contactLift gM i α q e)) =
      -(i.inducedMetric gM).inner q e (i.tangentialPart gM q (contactLift gM i α q e')) := by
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
    sub_zero,
    SmoothForm.reebProj_of_apply_eq_zero (SmoothForm.apply_mfderiv_of_isHorizontalMap hi q t)]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
include hi in
/-- **The ambient extension extends `dj_q ∘ di_q⁻¹`.** -/
private theorem isotropicExtension_mfderiv (q : Q) (t : TangentSpace J q) :
    isotropicExtension gM gN i j α β c C q (mfderiv J I i q t) = mfderiv J K j q t := by
  simp [isotropicExtension_apply, SmoothForm.apply_mfderiv_of_isHorizontalMap hi,
    leviPart_mfderiv hi, transverseCoeff_mfderiv hi, leviExtension_apply]

include hi hj hα hβ hCL in
/-- **The ambient extension carries `β` to `c α`.** -/
private theorem apply_isotropicExtension (q : Q) (v : TangentSpace I (i q)) :
    β.val (j q) ![isotropicExtension gM gN i j α β c C q v] = c q * α.val (i q) ![v] := by
  have hl := (mem_leviOrthogonal_map_normalPart (gM := gM) hi hCL (apply_leviPart (gM := gM) hα q v)
    (twoFormL_mfderiv_leviPart (gM := gM) hi hα q v)).1
  have hdj (t : TangentSpace J q) : SmoothForm.degreeOneEquiv β (j q) (mfderiv J K j q t) = 0 := by
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.apply_mfderiv_of_isHorizontalMap hj]
  have hT (e : TangentSpace J q) :
      SmoothForm.degreeOneEquiv β (j q) (targetLift gM gN i j β q e) = 0 := by
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, apply_targetLift hβ]
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, isotropicExtension_apply]
  simp only [leviExtension, transverseExtension, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, hdj, hT,
    SmoothForm.degreeOneEquiv_apply_apply_vec, hl,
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
/-- **The ambient extension carries `dβ` to `c dα` on the contact hyperplane**, in the form of the
neighbourhood theorems with prescribed first-order data. -/
private theorem mextDeriv_isotropicExtension {q : Q} {v w : TangentSpace I (i q)}
    (hv : v ∈ RoughForm.ker α.val (i q)) (hw : w ∈ RoughForm.ker α.val (i q)) :
    mextDeriv β.val (j q) ![isotropicExtension gM gN i j α β c C q v,
        isotropicExtension gM gN i j α β c C q w] = c q * mextDeriv α.val (i q) ![v, w] := by
  rw [RoughForm.mem_ker] at hv hw
  rw [← twoFormL_apply, ← twoFormL_apply]
  exact twoFormL_isotropicExtension hi hj hα hβ hCL hCω hv hw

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
    rw [← SmoothForm.reebProj_add_smul_reebVectorField (α := α) (i q) w, map_add, map_smul,
      hω _ (SmoothForm.apply_reebProj_of_isContactFormAt (hα q) w), twoFormL_swap, twoFormL_apply,
      SmoothForm.mextDeriv_reebVectorField_left_of_isContactFormAt (hα q), neg_zero, smul_zero,
      add_zero]
  exact (SmoothForm.isInvertible_contactFlat_of_isContactFormAt (hα q)).bijective.1
    (hflat.trans (map_zero _).symm)

variable (i α) in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The values `α(v)` are smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiff_degreeOneEquiv_pullback :
    ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        SmoothForm.degreeOneEquiv α (i p.proj) p.snd) :=
  fun p ↦ (SmoothForm.contMDiff_degreeOneEquiv_comp α (i.contMDiff.comp (contMDiff_proj _))
    p).clm_bundle_apply_scalar (Pullback.contMDiff_lift (F := E) (E := TangentSpace I) i
      i.contMDiff p)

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
  -- `π v` and the lift of the coefficient of `v`.
  have hπ := hv.sub_sectionAlong ((contMDiff_degreeOneEquiv_pullback i α).smul_totalSpace
    (SmoothForm.contMDiff_reebVectorField_comp (α := α) hib fun p ↦ hα p.proj))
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
  have hCl := hC.comp ((i.contMDiff_normalPart gM).comp hl)
  have hClj : ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, C p.proj (i.normalPart gM p.proj (leviPart gM i α p.proj p.snd))⟩ :
          TotalSpace F ((j : Q → N) *ᵖ (TangentSpace K)))) :=
    (Bundle.Pullback.contMDiff_iff j j.contMDiff).2 ⟨contMDiff_proj _, hCl⟩
  have hPl : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        mfderiv J K j p.proj (i.tangentialPart gM p.proj (leviPart gM i α p.proj p.snd))⟩ :
          TangentBundle K N)) :=
    hdj.comp ((i.contMDiff_tangentialPart gM).comp hl)
  have hPCl : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        mfderiv J K j p.proj (j.tangentialPart gN p.proj
          (C p.proj (i.normalPart gM p.proj (leviPart gM i α p.proj p.snd))))⟩ :
          TangentBundle K N)) :=
    hdj.comp ((j.contMDiff_tangentialPart gN).comp hClj)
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
  have hhi := ((i.inducedMetric gM).contMDiff.comp (contMDiff_proj _)).clm_bundle_apply
    (F₂ := E' →L[ℝ] ℝ) (E₂ := fun q : Q ↦ TangentSpace J q →L[ℝ] ℝ) hid
  have hhj : ContMDiff (J.prod 𝓘(ℝ, E')) (J.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞
      (fun p : TangentBundle J Q ↦ TotalSpace.mk' (E' →L[ℝ] E' →L[ℝ] ℝ)
        (E := fun q : Q ↦ TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ) p.proj
        ((j.inducedMetric gN).inner p.proj)) :=
    (j.inducedMetric gN).contMDiff.comp (contMDiff_proj _)
  have hm := (hhj.clm_bundle_inverse (E₁ := fun q : Q ↦ TangentSpace J q)
    (E₂ := fun q : Q ↦ TangentSpace J q →L[ℝ] ℝ)
    (ϕ := fun p : TangentBundle J Q ↦ (j.inducedMetric gN).inner p.proj)
    fun p : TangentBundle J Q ↦ j.isInvertible_inducedMetric_inner gN p.proj).clm_bundle_apply hhi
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
        (2⁻¹ : ℝ) • mfderiv J K j p.proj (i.tangentialPart gM p.proj
          (contactLift gM i α p.proj (transverseCoeff gM i α p.proj p.snd)))⟩ :
          TangentBundle K N)) :=
    (contMDiff_const (c := (2⁻¹ : ℝ))).smul_totalSpace
      (hdj.comp ((i.contMDiff_tangentialPart gM).comp hρi))
  have hA₃ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        (c p.proj / 2) • mfderiv J K j p.proj (j.tangentialPart gN p.proj
          (targetLift gM gN i j β p.proj (transverseCoeff gM i α p.proj p.snd)))⟩ :
          TangentBundle K N)) :=
    (hcb.div_const 2).smul_totalSpace (hdj.comp ((j.contMDiff_tangentialPart gN).comp hTj))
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
  -- The Reeb term `c α(v) R_β`.
  have h₁ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ (⟨j p.proj,
        c p.proj • (SmoothForm.degreeOneEquiv α (i p.proj) p.snd •
          β.reebVectorField (j p.proj))⟩ : TangentBundle K N)) :=
    (hc.comp hbase).smul_totalSpace ((contMDiff_degreeOneEquiv_pullback i α).smul_totalSpace
      (SmoothForm.contMDiff_reebVectorField_comp (j.contMDiff.comp hbase) fun p ↦ hβ p.proj))
  exact ((h₁.add_sectionAlong (contMDiff_leviExtension_leviPart hα hC)).add_sectionAlong
    (contMDiff_transverseExtension_transverseCoeff hα hβ hc)).congr fun p ↦
    congrArg (TotalSpace.mk (j p.proj)) (isotropicExtension_apply' gM gN i j α β c C p.proj _)

include hα hβ in
/-- **The ambient extension is smooth in tangent coordinates** along `Q`, when `c` is smooth and
`C` is smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiffAt_inTangentCoordinates_isotropicExtension
    (hc : ContMDiff J 𝓘(ℝ) ∞ c)
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N))) (q : Q) :
    ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞
      (inTangentCoordinates I K i j (isotropicExtension gM gN i j α β c C) q) q :=
  Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt i
    (⟨j, j.contMDiff.continuous⟩ : C(Q, N)) (j.contMDiff q) _
    fun _ ↦ contMDiff_isotropicExtension hα hβ hc hC _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
include hi in
/-- On the Levi orthogonal of the tangent image, the ambient extension is the Levi extension
`C s + dj_q (P l - P' (C s))`, where `s = l - di_q (P l)` is the `gM`-normal part of `l`. -/
private theorem isotropicExtension_apply_of_mem {q : Q} {v : TangentSpace I (i q)}
    (hv : α.val (i q) ![v] = 0) (hv' : ∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0) :
    isotropicExtension gM gN i j α β c C q v = C q (i.normalPart gM q v) +
      mfderiv J K j q (i.tangentialPart gM q v) -
        mfderiv J K j q (j.tangentialPart gN q (C q (i.normalPart gM q v))) := by
  have ht : transverseCoeff gM i α q v = 0 := (transverseCoeff_eq_zero_iff hi q v).2 fun t ↦ by
    rw [twoFormL_swap, twoFormL_apply, hv', neg_zero]
  rw [← leviExtension_apply, isotropicExtension_apply, leviPart_apply']
  simp [hv, ht]

variable (gM gN) in
include hi hj hα hβ hCL hCω in
/-- **First-order data along isotropic embeddings with conformal Levi orthogonals.** Let `i` and
`j` be isotropic embeddings, `i^* α = 0` and `j^* β = 0`, with `α` contact along `i(Q)` and `β`
contact along `j(Q)`, and let `C q : T_(i q) M → T_(j q) N` be smooth linear maps which map the
Levi orthogonal `L_q = {v | α(v) = 0, dα(di_q ·, v) = 0}` of the tangent image of `i` into that of
`j`, conformally for a smooth function `c`: `dβ(C q v, C q w) = c q dα(v, w)` on `L_q`. Then there
are linear maps `A q : T_(i q) M → T_(j q) N`, smooth in tangent coordinates, with
`A q ∘ di_q = dj_q`, `β(A q v) = c q α(v)`, and `dβ(A q v, A q w) = c q dα(v, w)` on the contact
hyperplane `ker α`. On `L_q` they are given by a formula in `C` and the metrics `gM` and `gN`
alone: `A q l = C s + dj_q (P l - P' (C s))`, where `s = l - di_q (P l)` is the `gM`-normal part of
`l`, and `P` and `P'` are the tangential parts along `i` and `j` for `gM` and `gN`. In particular
these values do not depend on `α` and `β`, so the maps obtained from different contact forms
agree on `L_q`. -/
theorem exists_ambientExtension_of_isHorizontalMap
    (hc : ContMDiff J 𝓘(ℝ) ∞ c)
    (hC : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N))) :
    ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q),
      (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i j A q) q) ∧
      (∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K j q) ∧
      (∀ q v, β.val (j q) ![A q v] = c q * α.val (i q) ![v]) ∧
      (∀ q v w, α.val (i q) ![v] = 0 → α.val (i q) ![w] = 0 →
        mextDeriv β.val (j q) ![A q v, A q w] = c q * mextDeriv α.val (i q) ![v, w]) ∧
      ∀ q v, α.val (i q) ![v] = 0 → (∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0) →
        A q v = C q (i.normalPart gM q v) + mfderiv J K j q (i.tangentialPart gM q v) -
          mfderiv J K j q (j.tangentialPart gN q (C q (i.normalPart gM q v))) := by
  refine ⟨isotropicExtension gM gN i j α β c C, fun q ↦ ?_,
    fun q ↦ ContinuousLinearMap.ext (isotropicExtension_mfderiv hi q),
    apply_isotropicExtension hi hj hα hβ hCL, fun q v w hv hw ↦ ?_,
    fun q v hv hv' ↦ isotropicExtension_apply_of_mem hi hv hv'⟩
  · exact contMDiffAt_inTangentCoordinates_isotropicExtension hα hβ hc hC q
  · exact mextDeriv_isotropicExtension hi hj hα hβ hCL hCω (RoughForm.mem_ker.2 hv)
      (RoughForm.mem_ker.2 hw)

end Extension

/-! ### The neighbourhood theorem -/

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold K ∞ N] [FiniteDimensional ℝ E] [I.Boundaryless] [K.Boundaryless] [J.Boundaryless]
  [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N] [Nonempty Q]
  {α : SmoothForm I M ℝ 1} {β : SmoothForm K N ℝ 1}

omit [I.Boundaryless] [K.Boundaryless] [J.Boundaryless] [Nonempty Q] in
/-- Auxiliary smooth Riemannian metrics `gM` and `gN` on `M` and `N`, for which the ambient
extension of `C` is smooth in tangent coordinates and invertible. -/
private theorem exists_contMDiffAt_isInvertible_isotropicExtension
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
    ∃ (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y)),
      (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞
        (inTangentCoordinates I K i j (isotropicExtension gM gN i j α β c C) q) q) ∧
      ∀ q, (isotropicExtension gM gN i j α β c C q).IsInvertible := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := K.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  obtain ⟨gN⟩ := nonempty_contMDiffRiemannianMetric (IB := K) (n := ⊤) (F := F)
    (E := fun y : N ↦ TangentSpace K y)
  exact ⟨gM, gN, contMDiffAt_inTangentCoordinates_isotropicExtension hα hβ hc hC,
    fun q ↦ (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).2
      (injective_isotropicExtension hi hj hα hβ hCL hCω hc₀ q)⟩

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
every point of its source, and to exactly `c q • α` at `i q`. So `φ` induces the prescribed
identification `c` of the contact lines along `Q`. Neither `Q` nor `M` need be compact. -/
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
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      ∀ q, TauCeti.mpullback I K φ β.val (i q) = c q • α.val (i q) := by
  obtain ⟨gM, gN, hA, hAinv⟩ :=
    exists_contMDiffAt_isInvertible_isotropicExtension i j hi hj hα hβ hdim hc hc₀ hC hCL hCω
  refine i.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul j.contMDiff j.isEmbedding.isInducing
    hA hAinv (fun q ↦ ContinuousLinearMap.ext (isotropicExtension_mfderiv hi q)) hα hc₀
    (apply_isotropicExtension hi hj hα hβ hCL) fun _ _ hv _ hw ↦
      mextDeriv_isotropicExtension hi hj hα hβ hCL hCω hv hw

/-- **Contact neighbourhood germs of closed isotropic submanifolds realizing a conformal
symplectic normal map.** Let `i : Q → M` and `j : Q → N` be smooth embeddings of a nonempty
manifold which are isotropic, `i^* α = 0` and `j^* β = 0`, with the one-forms `α` contact along
`i(Q)` and `β` contact along `j(Q)`, where `M` and `N` are finite-dimensional of the same
dimension, boundaryless, Hausdorff and second countable, and where `i(Q)` is closed in `M`. Let
`C q : T_(i q) M → T_(j q) N` be linear maps, smooth on the pulled-back tangent bundle, which map
the Levi orthogonal `L_q = {v | α(v) = 0, dα(di_q ·, v) = 0}` of the tangent image of `i` into that
of `j`, conformally for a smooth positive function `c`: `dβ(C q v, C q w) = c q dα(v, w)` there,
and which map the tangent image `di_q(T_q Q) ⊆ L_q` into `dj_q(T_q Q)`. A lift of a smooth
conformally symplectic isomorphism of conformal symplectic normal bundles over the identity of `Q`
is such a `C`. Then there is a partial diffeomorphism `φ` from `M` to `N` whose source contains
`i(Q)`, with `φ ∘ i = j`, which pulls `β` back to a positive multiple of `α` at every point of its
source and to exactly `c q • α` at `i q`, and with `dφ_(i q) v = C q v + dj_q t` for some `t`,
for every `v ∈ L_q`. So `φ` induces the factor `c` on the contact lines and the map
`L_q ⧸ di_q(T_q Q) → L'_q ⧸ dj_q(T_q Q)` induced by `C q` on the conformal symplectic normal
spaces. The condition on the tangent image is necessary, since `φ ∘ i = j` forces
`dφ_(i q) (di_q t) = dj_q t`. Neither `Q` nor `M` need be compact. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq_add_of_isHorizontalMap
    (i : SmoothEmbedding J I ∞ Q M) (j : SmoothEmbedding J K ∞ Q N) (hic : IsClosed (range i))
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
        mextDeriv β.val (j q) ![C q v, C q w] = c q * mextDeriv α.val (i q) ![v, w])
    (hCi : ∀ q t, ∃ t', C q (mfderiv J I i q t) = mfderiv J K j q t') :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = j ∧
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      (∀ q, TauCeti.mpullback I K φ β.val (i q) = c q • α.val (i q)) ∧
      ∀ q v, α.val (i q) ![v] = 0 → (∀ t, mextDeriv α.val (i q) ![mfderiv J I i q t, v] = 0) →
        ∃ t, mfderiv I K φ (i q) v = C q v + mfderiv J K j q t := by
  obtain ⟨gM, gN, hA, hAinv⟩ :=
    exists_contMDiffAt_isInvertible_isotropicExtension i j hi hj hα hβ hdim hc hc₀ hC hCL hCω
  -- The germ has the differential of the ambient extension on the contact hyperplanes.
  obtain ⟨φ, hsrc, hφi, hφ, hφc, hφd⟩ :=
    i.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq hic
      (SmoothForm.apply_mfderiv_of_isHorizontalMap hi) j.contMDiff j.isEmbedding.isInducing hA
      hAinv (fun q ↦ ContinuousLinearMap.ext (isotropicExtension_mfderiv hi q)) hα hc₀
      (apply_isotropicExtension hi hj hα hβ hCL) fun _ _ hv _ hw ↦
        mextDeriv_isotropicExtension hi hj hα hβ hCL hCω hv hw
  refine ⟨φ, hsrc, hφi, hφ, hφc, fun q v hv hv' ↦ ?_⟩
  -- On the Levi orthogonal, the ambient extension is `C` up to the tangent image of `j`.
  obtain ⟨t, ht⟩ := hCi q (i.tangentialPart gM q v)
  refine ⟨i.tangentialPart gM q v - j.tangentialPart gN q (C q (i.normalPart gM q v)) - t, ?_⟩
  rw [hφd q v (RoughForm.mem_ker.2 hv), isotropicExtension_apply_of_mem hi hv hv',
    SmoothEmbedding.normalPart_apply, map_sub (C q), ht]
  simp only [map_sub]
  abel

end TauCeti.SmoothEmbedding
