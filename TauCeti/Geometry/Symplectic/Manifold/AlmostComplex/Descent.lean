/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Glue
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Descending almost complex structures along local diffeomorphisms

Let `q : M → N` be a surjective smooth local diffeomorphism, for instance the projection of a
manifold onto its quotient by a free properly discontinuous group action. A smooth almost complex
structure `J` on `M` descends to `N` when it is compatible with the identifications that `q`
makes: whenever two tangent vectors `v` at `x` and `v'` at `x'` have the same image under the
differentials of `q`, so do `J v` and `J v'`. The descended structure
`TauCeti.SmoothAlmostComplexStructure.descend` is then the unique almost complex structure `K` on
`N` making every differential of `q` complex linear, `K (dq v) = dq (J v)`. It is the gluing
`TauCeti.SmoothAlmostComplexStructure.glue` along the single map `q`, whose smoothness is checked
through a smooth local inverse of `q`, so completeness of the source model space is not required.

The usual source of the compatibility hypothesis is a family of deck transformations: if every
pair of points in a fibre of `q` is related by a chain of maps `g` with `q ∘ g = q` whose
differentials commute with `J`, then `J` descends
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_apply_eq_of_eqvGen`).

Tameness, invariance and compatibility with a two-form `σ` on `N` can all be checked upstairs,
against the pullback `q^* σ`, because `q` is surjective and its differentials are bijective.

Conversely, every smooth almost complex structure `K` on `N` pulls back along any smooth local
diffeomorphism `q`, surjective or not, to the structure
`(q^* K)_x = (dq_x)⁻¹ ∘ K_(q x) ∘ dq_x` on `M`
(`TauCeti.SmoothAlmostComplexStructure.localPullback`). For a diffeomorphism this is the pullback
`TauCeti.SmoothAlmostComplexStructure.pullback`. The pullback commutes with the differential of
every map `g` with `q ∘ g = q`, so a deck transformation of `q` is pseudoholomorphic for it. For
a surjective `q`, pulling back and descending are inverse to each other: the almost complex
structures on `N` are exactly the descents of the `q`-compatible structures on `M`.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.descend`: the almost complex structure on `N` induced by
  a `q`-compatible almost complex structure on `M`.

* `TauCeti.SmoothAlmostComplexStructure.localPullback`: the pullback of an almost complex
  structure on `N` along a local diffeomorphism `q`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.descend_apply_mfderiv`: every differential of `q` is
  complex linear for `J` and its descent.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_descend_family`: a family of structures
  depending smoothly on a parameter descends to a family depending smoothly on the parameter.
* `TauCeti.SmoothAlmostComplexStructure.eq_descend_iff`: the descent is the only almost complex
  structure with this property.
* `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_descend`,
  `TauCeti.SmoothAlmostComplexStructure.eq_descend_iff_isPseudoholomorphic`: equivalently, `q` is
  pseudoholomorphic from `J` to its descent, and the descent is the only almost complex structure
  on `N` with this property.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_apply_eq_of_deck`,
  `TauCeti.SmoothAlmostComplexStructure.mfderiv_apply_eq_of_eqvGen`: deck transformations commuting
  with `J` give the compatibility hypothesis on the equivalence relation they generate.
* `TauCeti.SmoothAlmostComplexStructure.tames_descend_iff`,
  `TauCeti.SmoothAlmostComplexStructure.invariant_descend_iff`,
  `TauCeti.SmoothAlmostComplexStructure.compatible_descend_iff`: tameness, invariance and
  compatibility of the descent with `σ` are those of `J` with `q^* σ`.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_localPullback_apply`,
  `TauCeti.SmoothAlmostComplexStructure.eq_localPullback_iff`: the pullback is the only almost
  complex structure on `M` for which every differential of `q` is complex linear.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_localPullback_apply_of_comp_eq`: maps `g` with
  `q ∘ g = q` are complex linear for the pullback.
* `TauCeti.SmoothAlmostComplexStructure.localPullback_descend`,
  `TauCeti.SmoothAlmostComplexStructure.descend_localPullback`: pulling back and descending along a
  surjective local diffeomorphism are inverse to each other.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.2 (almost complex structures).
-/

public noncomputable section

open Bundle Function Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {q : M → N}

section Deck

/-- Deck transformations commuting with `J` make `J` compatible with the identifications of `q`:
if `g` satisfies `q ∘ g = q`, sends `x` to `x'`, its differential at `x` commutes with `J`
and `q` has injective differential at `x'`, then
any two tangent vectors at `x` and `x'` with the same image under the differentials of `q` are sent
by `J` to two vectors with the same image. -/
theorem mfderiv_apply_eq_of_deck
    (J : SmoothAlmostComplexStructure I M) {g : M → M} {x x' : M}
    (hinj : Injective (mfderiv I I' q x')) (hgx : g x = x')
    (hg : MDifferentiableAt I I g x) (hqg : q ∘ g = q)
    (hgJ : ∀ v, mfderiv I I g x (J x v) = J (g x) (mfderiv I I g x v))
    (v : TangentSpace I x) (v' : TangentSpace I x')
    (hvv' : mfderiv I I' q x v = mfderiv I I' q x' v') :
    mfderiv I I' q x (J x v) = mfderiv I I' q x' (J x' v') := by
  subst hgx
  exact (mfderiv_apply_eq_of_eventuallyEq_comp J J (.of_eq hqg)
    (isPseudoholomorphicAt_iff_mfderiv.2 ⟨hg, hgJ⟩) (mdifferentiableAt_of_mfderiv_injective hinj)
    hinj v' v hvv'.symm).symm

/-- Deck transformations commuting with `J` make `J` compatible with the identifications of `q`
along the equivalence relation they generate: if each step `R x x'` is realized by a map `g` with
`q ∘ g = q`, `g x = x'` and differential at `x` commuting with `J`, then for points related by
`Relation.EqvGen R`, tangent vectors with the same image under the differentials of `q` are sent by
`J` to vectors with the same image. When the generated relation contains the fibres of `q`, this is
the hypothesis of `TauCeti.SmoothAlmostComplexStructure.descend`. -/
theorem mfderiv_apply_eq_of_eqvGen (hq : IsLocalDiffeomorph I I' ∞ q)
    (J : SmoothAlmostComplexStructure I M) {R : M → M → Prop}
    (hR : ∀ x x', R x x' → ∃ g : M → M, g x = x' ∧ MDifferentiableAt I I g x ∧ q ∘ g = q ∧
      ∀ v, mfderiv I I g x (J x v) = J (g x) (mfderiv I I g x v))
    {x x' : M} (hxx' : Relation.EqvGen R x x') (v : TangentSpace I x) (v' : TangentSpace I x')
    (hvv' : mfderiv I I' q x v = mfderiv I I' q x' v') :
    mfderiv I I' q x (J x v) = mfderiv I I' q x' (J x' v') := by
  induction hxx' with
  | rel x x' h =>
    obtain ⟨g, hgx, hg, hqg, hgJ⟩ := hR x x' h
    exact mfderiv_apply_eq_of_deck J ((hq x').isInvertible_mfderiv (by simp)).injective hgx hg
      hqg hgJ v v' hvv'
  | refl x => rw [((hq x).isInvertible_mfderiv (by simp)).injective hvv']
  | symm x x' _ ih => exact (ih v' v hvv'.symm).symm
  | trans x x' x'' _ _ ih ih' =>
    -- Pass through the tangent vector at `x'` with the same image as `v`.
    obtain ⟨w, hw⟩ := ((hq x').isInvertible_mfderiv (by simp)).surjective (mfderiv I I' q x v)
    exact (ih v w hw.symm).trans (ih' w v' (hw.trans hvv'))

end Deck

variable (hq : IsLocalDiffeomorph I I' ∞ q) (hsurj : Surjective q)
  (J : SmoothAlmostComplexStructure I M)
  (hJ : ∀ ⦃x x' : M⦄ (v : TangentSpace I x) (v' : TangentSpace I x'), q x = q x' →
    mfderiv I I' q x v = mfderiv I I' q x' v' →
      mfderiv I I' q x (J x v) = mfderiv I I' q x' (J x' v'))

variable [FiniteDimensional ℝ E'] [IsManifold I' ∞ N]

/-- The almost complex structure on `N` induced by a smooth almost complex structure `J` on `M`
along a surjective smooth local diffeomorphism `q : M → N`, provided that `J` respects the
identifications of `q`: tangent vectors with the same image under the differentials of `q` are
sent by `J` to vectors with the same image. It is characterized by `K (dq v) = dq (J v)`
(`TauCeti.SmoothAlmostComplexStructure.descend_apply_mfderiv`,
`TauCeti.SmoothAlmostComplexStructure.eq_descend_iff`). -/
def descend : SmoothAlmostComplexStructure I' N :=
  glue (M := fun _ : Unit ↦ M) (q := fun _ ↦ q) (fun _ ↦ Set.univ)
    (fun _ ↦ hq.isLocalDiffeomorphOn _) (fun y ↦ ⟨(), (hsurj y).imp fun _ hx ↦ ⟨trivial, hx⟩⟩)
    (fun _ ↦ J) (fun _ _ _ _ _ _ hxx' v v' hvv' ↦ hJ v v' hxx' hvv') fun _ ↦ isOpen_univ

/-- For a family `K λ` of `q`-compatible smooth almost complex structures depending smoothly on a
parameter `λ` in a manifold `Λ`, the descended structures depend smoothly on the parameter:
`(λ, y) ↦ (descend (K λ))_y` is a smooth section of the tangent endomorphism bundle along the
projection `Λ × N → N`. -/
theorem contMDiff_descend_family {EΛ HΛ Λ : Type*} [NormedAddCommGroup EΛ] [NormedSpace ℝ EΛ]
    [TopologicalSpace HΛ] {IΛ : ModelWithCorners ℝ EΛ HΛ} [TopologicalSpace Λ]
    [ChartedSpace HΛ Λ] {K : Λ → SmoothAlmostComplexStructure I M}
    (hK : ∀ (l : Λ) ⦃x x' : M⦄ (v : TangentSpace I x) (v' : TangentSpace I x'), q x = q x' →
      mfderiv I I' q x v = mfderiv I I' q x' v' →
        mfderiv I I' q x (K l x v) = mfderiv I I' q x' (K l x' v'))
    (hKs : ContMDiff (IΛ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2
        ((K r.1).toEndomorphism r.2))) :
    ContMDiff (IΛ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun r : Λ × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) r.2
        ((descend hq hsurj (K r.1) (hK r.1)).toEndomorphism r.2)) :=
  contMDiff_glue_family (M := fun _ : Unit ↦ M) (q := fun _ ↦ q) _ _ _ _ (K := fun l _ ↦ K l)
    (fun l _ _ _ _ _ _ hxx' v v' hvv' ↦ hK l v v' hxx' hvv') fun _ ↦ hKs

/-- Every differential of `q` is complex linear for `J` and its descent:
`K (dq v) = dq (J v)`. -/
@[simp]
theorem descend_apply_mfderiv (x : M) (v : TangentSpace I x) :
    descend hq hsurj J hJ (q x) (mfderiv I I' q x v) = mfderiv I I' q x (J x v) :=
  glue_apply_mfderiv (M := fun _ : Unit ↦ M) (q := fun _ ↦ q) _ _ _ _ _ _ (i := ()) trivial v

/-- The descent of `J` is the only almost complex structure on `N` for which every differential of
`q` is complex linear. -/
theorem eq_descend_iff (K : SmoothAlmostComplexStructure I' N) :
    K = descend hq hsurj J hJ ↔
      ∀ (x : M) (v : TangentSpace I x),
        K (q x) (mfderiv I I' q x v) = mfderiv I I' q x (J x v) :=
  (eq_glue_iff (M := fun _ : Unit ↦ M) (q := fun _ ↦ q) _ _ _ _ _ _ K).trans
    ⟨fun h x ↦ h () x trivial, fun h _ x _ ↦ h x⟩

/-- The map `q` is pseudoholomorphic from `J` to its descent. -/
theorem isPseudoholomorphic_descend : IsPseudoholomorphic J (descend hq hsurj J hJ) q :=
  isPseudoholomorphic_iff.2 fun x ↦
    isPseudoholomorphicAt_glue (M := fun _ : Unit ↦ M) (q := fun _ ↦ q) (J := fun _ ↦ J) _ _ _ _ _
      (i := ()) (x := x) trivial

/-- The descent of `J` is the only almost complex structure on `N` for which `q` is
pseudoholomorphic from `J`. -/
theorem eq_descend_iff_isPseudoholomorphic (K : SmoothAlmostComplexStructure I' N) :
    K = descend hq hsurj J hJ ↔ IsPseudoholomorphic J K q :=
  (eq_glue_iff_isPseudoholomorphicAt (M := fun _ : Unit ↦ M) (q := fun _ ↦ q) _ _ _ _ _ _
    K).trans (isPseudoholomorphic_iff.trans ⟨fun h _ x _ ↦ h x, fun h x ↦ h () x trivial⟩).symm

variable (σ : SmoothTwoForm I' N)

/-- The descent of `J` is tamed by a two-form `σ` exactly when `J` is tamed by `q^* σ`. -/
theorem tames_descend_iff :
    σ.Tames (descend hq hsurj J hJ) ↔
      SmoothTwoForm.Tames (SmoothForm.mpullback q hq.contMDiff σ) J := by
  simp only [SmoothTwoForm.tames_iff, SmoothForm.eval₂_mpullback,
    ← descend_apply_mfderiv hq hsurj J hJ]
  refine ⟨fun h x v hv ↦ h _ _ ?_, fun h y w hw ↦ ?_⟩
  · exact fun h0 ↦ hv ((hq.isInvertible_mfderiv (by simp) x).injective
      (h0.trans (map_zero _).symm))
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨v, rfl⟩ := (hq.isInvertible_mfderiv (by simp) x).surjective w
    exact h x v fun h0 ↦ hw (by rw [h0, map_zero])

/-- The descent of `J` leaves a two-form `σ` invariant exactly when `J` leaves `q^* σ`
invariant. -/
theorem invariant_descend_iff :
    σ.Invariant (descend hq hsurj J hJ) ↔
      SmoothTwoForm.Invariant (SmoothForm.mpullback q hq.contMDiff σ) J := by
  simp only [SmoothTwoForm.invariant_iff, SmoothForm.eval₂_mpullback,
    ← descend_apply_mfderiv hq hsurj J hJ]
  refine ⟨fun h x v w ↦ h _ _ _, fun h y w w' ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨v, rfl⟩ := (hq.isInvertible_mfderiv (by simp) x).surjective w
  obtain ⟨v', rfl⟩ := (hq.isInvertible_mfderiv (by simp) x).surjective w'
  exact h x v v'

/-- The descent of `J` is compatible with a two-form `σ` exactly when `J` is compatible with
`q^* σ`. -/
theorem compatible_descend_iff :
    σ.Compatible (descend hq hsurj J hJ) ↔
      SmoothTwoForm.Compatible (SmoothForm.mpullback q hq.contMDiff σ) J :=
  ⟨fun h ↦ ⟨(invariant_descend_iff hq hsurj J hJ σ).1 h.invariant,
      (tames_descend_iff hq hsurj J hJ σ).1 h.tames⟩,
    fun h ↦ ⟨(invariant_descend_iff hq hsurj J hJ σ).2 h.invariant,
      (tames_descend_iff hq hsurj J hJ σ).2 h.tames⟩⟩

end TauCeti.SmoothAlmostComplexStructure

/-! ### Pulling back along a local diffeomorphism -/

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {q : M → N} (hq : IsLocalDiffeomorph I I' ∞ q) (K : SmoothAlmostComplexStructure I' N)

/-- The endomorphism `(dq_x)⁻¹ ∘ K_(q x) ∘ dq_x` of the tangent space at `x`. -/
private def localPullbackEndomorphism (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (hq.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap ∘L
    (K.toEndomorphism (q x) ∘L mfderiv I I' q x)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem mfderiv_localPullbackEndomorphism_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I' q x (localPullbackEndomorphism hq K x v) = K (q x) (mfderiv I I' q x v) := by
  conv_lhs => rw [← IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe hq (by simp) x]
  exact (hq.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem localPullbackEndomorphism_comp_square (x : M) :
    (localPullbackEndomorphism hq K x).comp (localPullbackEndomorphism hq K x) =
      -ContinuousLinearMap.id ℝ _ := by
  ext v
  apply (hq.isInvertible_mfderiv (by simp) x).injective
  simp only [ContinuousLinearMap.comp_apply, mfderiv_localPullbackEndomorphism_apply, apply_apply,
    map_neg, _root_.neg_apply, ContinuousLinearMap.id_apply]

private theorem contMDiff_localPullbackEndomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (localPullbackEndomorphism hq K x)) := by
  intro x₀
  refine (TauCeti.contMDiffAt_hom_bundle_iff _ x₀).2 fun v₀ ↦ ?_
  have hx₀ := hq x₀
  set s := hx₀.localInverse
  -- Near `x₀`, read the pullback through the local inverse `s`: `v ↦ ds (K (dq v))`.
  have hTq : ContMDiff I.tangent I'.tangent ∞ (tangentMap I I' q) :=
    hq.contMDiff.contMDiff_tangentMap (by simp)
  have hK' : ContMDiff I'.tangent I'.tangent ∞
      (fun w : TangentBundle I' N ↦ TotalSpace.mk' E' w.proj (K w.proj w.snd)) :=
    (K.toEndomorphism.contMDiff.comp (contMDiff_proj (TangentSpace I'))).clm_bundle_apply
      contMDiff_id
  have hTs : ContMDiffAt I'.tangent I.tangent ∞ (tangentMap I' I s)
      (TotalSpace.mk' E' (q x₀) (K (q x₀) (mfderiv I I' q x₀ v₀))) :=
    hx₀.contMDiffAt_localInverse.contMDiffAt_tangentMap (by simp)
  have hC := hTs.comp (⟨x₀, v₀⟩ : TangentBundle I M) ((hK' _).comp _ (hTq _))
  refine hC.congr_of_eventuallyEq ?_
  -- Over the target of `s`, `s ∘ q` is the identity.
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds
    (s.open_target.mem_nhds hx₀.localInverse_mem_target)] with ⟨x, v⟩ hx
  have hsx : s (q x) = x := hx₀.localInverse_left_inv hx
  have hv : mfderiv I' I s (q x) (K (q x) (mfderiv I I' q x v)) =
      localPullbackEndomorphism hq K x v := by
    rw [← mfderiv_localPullbackEndomorphism_apply,
      hx₀.mfderiv_localInverse_apply_mfderiv_apply (by simp) hx]
  -- Move the base point from `x` to `s (q x)`. The fibres over the two points are both the model
  -- space `E`, so the second components agree as they stand.
  exact TotalSpace.ext hsx.symm (heq_of_eq hv.symm)

/-- The pullback `q^* K`, with `(q^* K)_x = (dq_x)⁻¹ ∘ K_(q x) ∘ dq_x`, of a smooth almost complex
structure along a smooth local diffeomorphism `q : M → N`. It is the only almost complex structure
on `M` for which every differential of `q` is complex linear
(`TauCeti.SmoothAlmostComplexStructure.eq_localPullback_iff`). -/
def localPullback : SmoothAlmostComplexStructure I M where
  toEndomorphism := ⟨localPullbackEndomorphism hq K, contMDiff_localPullbackEndomorphism hq K⟩
  square_neg := localPullbackEndomorphism_comp_square hq K

/-- The pullback at `x` is `(dq_x)⁻¹ ∘ K_(q x) ∘ dq_x`. -/
theorem localPullback_apply (x : M) (v : TangentSpace I x) :
    localPullback hq K x v =
      (hq.mfderivToContinuousLinearEquiv (by simp) x).symm (K (q x) (mfderiv I I' q x v)) :=
  (rfl)

/-- Every differential of `q` is complex linear for the pullback and `K`:
`dq (q^* K v) = K (dq v)`. -/
@[simp]
theorem mfderiv_localPullback_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I' q x (localPullback hq K x v) = K (q x) (mfderiv I I' q x v) :=
  mfderiv_localPullbackEndomorphism_apply hq K x v

/-- The pullback is the only almost complex structure on `M` for which every differential of `q`
is complex linear. -/
theorem eq_localPullback_iff (J : SmoothAlmostComplexStructure I M) :
    J = localPullback hq K ↔
      ∀ (x : M) (v : TangentSpace I x),
        mfderiv I I' q x (J x v) = K (q x) (mfderiv I I' q x v) := by
  refine ⟨fun h x v ↦ by rw [h, mfderiv_localPullback_apply], fun h ↦ ext fun x v ↦ ?_⟩
  apply (hq.isInvertible_mfderiv (by simp) x).injective
  rw [h, mfderiv_localPullback_apply]

/-- The map `q` is pseudoholomorphic from the pullback of `K` to `K`. -/
theorem isPseudoholomorphic_localPullback : IsPseudoholomorphic (localPullback hq K) K q :=
  isPseudoholomorphic_iff.2 fun x ↦ isPseudoholomorphicAt_iff_mfderiv.2
    ⟨(hq x).mdifferentiableAt (by simp), fun v ↦ mfderiv_localPullback_apply hq K x v⟩

/-- The pullback of `K` is the only almost complex structure on `M` from which `q` is
pseudoholomorphic to `K`. -/
theorem eq_localPullback_iff_isPseudoholomorphic (J : SmoothAlmostComplexStructure I M) :
    J = localPullback hq K ↔ IsPseudoholomorphic J K q := by
  refine ⟨fun h ↦ h ▸ isPseudoholomorphic_localPullback hq K, fun h ↦ ?_⟩
  exact (eq_localPullback_iff hq K J).2 fun x v ↦
    ((isPseudoholomorphic_iff.1 h x).mfderiv_apply_commute v)

/-- Along a diffeomorphism, the pullback is `TauCeti.SmoothAlmostComplexStructure.pullback`. -/
@[simp]
theorem localPullback_eq_pullback [FiniteDimensional ℝ E'] (h : M ≃ₘ⟮I, I'⟯ N) :
    localPullback h.isLocalDiffeomorph K = pullback h K :=
  ((eq_localPullback_iff _ K _).2 fun x v ↦ mfderiv_pullback_apply h K x v).symm

/-- A map `g` with `q ∘ g = q`, such as a deck transformation of a covering map `q`, is complex
linear for the pullback of `K` at every point where it is differentiable. -/
theorem mfderiv_localPullback_apply_of_comp_eq {g : M → M} {x : M}
    (hg : MDifferentiableAt I I g x) (hqg : q ∘ g = q) (v : TangentSpace I x) :
    mfderiv I I g x (localPullback hq K x v) = localPullback hq K (g x) (mfderiv I I g x v) := by
  -- The chain rule for `q ∘ g = q` identifies `dq_x` with `dq_(g x) ∘ dg_x`.
  have hchain (w : TangentSpace I x) :
      mfderiv I I' q (g x) (mfderiv I I g x w) = mfderiv I I' q x w :=
    mfderiv_apply_mfderiv_of_eventuallyEq_comp (.of_eq hqg)
      ((hq.contMDiff (g x)).mdifferentiableAt (by simp)) hg w
  have hqx : q (g x) = q x := congrFun hqg x
  apply (hq.isInvertible_mfderiv (by simp) (g x)).injective
  rw [hchain, mfderiv_localPullback_apply, mfderiv_localPullback_apply, hchain]
  -- The base points `q x` and `q (g x)` agree, so both sides are `K` at that point.
  exact K.apply_congr hqx.symm _

/-- The pullback of `K` respects the identifications of `q`: tangent vectors with the same image
under the differentials of `q` are sent by the pullback to vectors with the same image. This is
the hypothesis of `TauCeti.SmoothAlmostComplexStructure.descend`. -/
theorem mfderiv_localPullback_apply_eq {x x' : M} (v : TangentSpace I x)
    (v' : TangentSpace I x') (hxx' : q x = q x')
    (hvv' : mfderiv I I' q x v = mfderiv I I' q x' v') :
    mfderiv I I' q x (localPullback hq K x v) = mfderiv I I' q x' (localPullback hq K x' v') := by
  rw [mfderiv_localPullback_apply, mfderiv_localPullback_apply, ← hvv']
  -- The base points `q x` and `q x'` agree, so both sides are `K` at that point.
  exact K.apply_congr hxx' _

/-- Descending the pullback of `K` along a surjective local diffeomorphism recovers `K`. -/
@[simp]
theorem descend_localPullback [FiniteDimensional ℝ E'] (hsurj : Surjective q) :
    descend hq hsurj (localPullback hq K)
        (fun _ _ v v' hxx' hvv' ↦ mfderiv_localPullback_apply_eq hq K v v' hxx' hvv') = K :=
  ((eq_descend_iff hq hsurj _ _ K).2 fun x v ↦ (mfderiv_localPullback_apply hq K x v).symm).symm

/-- Pulling back the descent of a `q`-compatible structure `J` recovers `J`. -/
@[simp]
theorem localPullback_descend [FiniteDimensional ℝ E'] (hsurj : Surjective q)
    (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ ⦃x x' : M⦄ (v : TangentSpace I x) (v' : TangentSpace I x'), q x = q x' →
      mfderiv I I' q x v = mfderiv I I' q x' v' →
        mfderiv I I' q x (J x v) = mfderiv I I' q x' (J x' v')) :
    localPullback hq (descend hq hsurj J hJ) = J :=
  ((eq_localPullback_iff hq _ J).2 fun x v ↦ (descend_apply_mfderiv hq hsurj J hJ x v).symm).symm

end TauCeti.SmoothAlmostComplexStructure

/-! ### Maps out of the target of a pseudoholomorphic local diffeomorphism -/

namespace TauCeti

variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]
  [IsManifold I'' ∞ P] {J : SmoothAlmostComplexStructure I M}
  {K : SmoothAlmostComplexStructure I' N} {L : SmoothAlmostComplexStructure I'' P} {q : M → N}
  {v : N → P} {x : M}

/-- **Pseudoholomorphic maps out of the target of a local diffeomorphism.** Let `q` be a local
diffeomorphism at `x`, pseudoholomorphic there from `J` to `K`. For a map `v` out of the target of
`q`, `v ∘ q` is pseudoholomorphic at `x` exactly when `v` is pseudoholomorphic at `q x`: near `q x`,
`v` is `v ∘ q` read through the local inverse of `q`, which is pseudoholomorphic. -/
theorem _root_.IsLocalDiffeomorphAt.isPseudoholomorphicAt_comp_iff
    (hq : IsLocalDiffeomorphAt I I' ∞ q x) (hJK : IsPseudoholomorphicAt J K q x) :
    IsPseudoholomorphicAt J L (v ∘ q) x ↔ IsPseudoholomorphicAt K L v (q x) := by
  refine ⟨fun hvq ↦ ?_, fun hv ↦ hv.comp hJK⟩
  set s := hq.localInverse
  have hsx : s (q x) = x := hq.localInverse_left_inv hq.localInverse_mem_target
  -- The local inverse `s` is pseudoholomorphic at `q x`, since `q ∘ s` is the identity near `q x`
  -- and `q` has injective differential.
  have hs : IsPseudoholomorphicAt K J s (q x) := by
    refine IsPseudoholomorphicAt.of_comp ((isPseudoholomorphicAt_id K (q x)).congr_of_eventuallyEq
      hq.localInverse_eventuallyEq_right) (by rwa [hsx]) ?_
      (hq.mdifferentiableAt_localInverse (by simp))
    rw [hsx]
    exact (hq.isInvertible_mfderiv (by simp)).injective
  have hvq' : IsPseudoholomorphicAt J L (v ∘ q) (s (q x)) := by rwa [hsx]
  -- Near `q x`, the map `v` is `(v ∘ q) ∘ s`.
  refine (hvq'.comp hs).congr_of_eventuallyEq ?_
  filter_upwards [hq.localInverse_eventuallyEq_right] with y hy
  simp only [Function.comp_apply, id_eq] at hy ⊢
  rw [hy]

end TauCeti
