/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.InvariantForm.Average
public import TauCeti.Geometry.Manifold.Groupoid.Action.ActionGroupoid

/-!
# Differential forms invariant under a smooth groupoid action

Let a Lie groupoid `C` act smoothly on a manifold `X` along an anchor `p : X → C`
(`TauCeti.IsLieGroupoidAction`). A form `φ` on `X` is **invariant** when its pullbacks along the two
maps `(a, x) ↦ x` and `(a, x) ↦ a · x` from the action domain `{(a, x) | a.left = p x}` to `X` agree
(`TauCeti.IsLieGroupoidAction.invariantForms`). Equivalently, every smooth family of arrows moves
every smooth family of points without changing the pullback of `φ`
(`TauCeti.IsLieGroupoidAction.mpullback_act_eq_of_mem`).

When `C` is proper étale, these are the invariant forms on the objects of the action groupoid
`C ⋉ X` (`TauCeti.IsLieGroupoidAction.mpullback_objEquiv_symm_mem_invariantForms_iff`), which is
again proper étale (`TauCeti.GroupoidAction.ActionGroupoid.isProperEtaleGroupoid`). So averaging
over the arrows makes forms on `X` invariant. The average used here
(`TauCeti.IsLieGroupoidAction.cutoffAverage`) takes its weights from a smooth cutoff function `c`
of `C`, not of `C ⋉ X`: the weight `c (p (a · x))` is constant along the fibres of `p`. Two
properties rest on this choice.

* The average commutes with pullback along every smooth equivariant map over `C`
  (`TauCeti.IsLieGroupoidAction.mpullback_cutoffAverage`), in particular with every symmetry of `X`
  that commutes with the arrows, such as the right translations of a principal bundle.
* On vectors tangent to a fibre of `p` the average is a weighted sum of the values of `φ` at the
  translates, with weights adding up to `1`
  (`TauCeti.IsLieGroupoidAction.cutoffAverage_apply_mfderiv`). So a normalization of `φ` along
  the fibres which the arrows preserve survives averaging.

These are what is needed to average connection forms on principal bundles.

## Main definitions

* `TauCeti.IsLieGroupoidAction.invariantForms`: the forms invariant under a smooth action.
* `TauCeti.IsLieGroupoidAction.cutoffAverage`: the average of a form over the arrows, for a cutoff
  function of the groupoid that acts.

## Main results

* `TauCeti.IsLieGroupoidAction.mpullback_act_eq_of_mem`: invariance on smooth families.
* `TauCeti.IsLieGroupoidAction.mpullback_mem_invariantForms`: forms pulled back along a map constant
  on the orbits are invariant.
* `TauCeti.IsLieGroupoidAction.mpullback_objEquiv_symm_mem_invariantForms_iff`: the invariant forms
  are those of the action groupoid.
* `TauCeti.IsLieGroupoidAction.mpullback_objEquiv_symm_cutoffAverage`: read on the objects of
  `C ⋉ X`, the average is the cutoff average over `C ⋉ X`.
* `TauCeti.IsLieGroupoidAction.cutoffAverage_mem_invariantForms`,
  `TauCeti.IsLieGroupoidAction.cutoffAverage_eq_self_iff`: the average is invariant, and averaging
  fixes exactly the invariant forms.
* `TauCeti.IsLieGroupoidAction.mpullback_cutoffAverage`: averaging commutes with pullback along
  smooth equivariant maps.
* `TauCeti.IsLieGroupoidAction.cutoffAverage_apply_mfderiv`: the values of the average on vectors
  tangent to the fibres of the anchor.

## References

* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2 (cutoff functions and averaging over
  proper groupoids).
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Series 213, Cambridge University Press, 2005, Section 1.6 (smooth groupoid actions
  and action groupoids).
-/

public section

noncomputable section

open CategoryTheory Function Module Set
open scoped Manifold ContDiff

namespace TauCeti.IsLieGroupoidAction

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  (K : ModelWithCorners ℝ EX HX) [K.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  (p : X → C) [GroupoidAction C p]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ)

section Lie

variable [IsLieGroupoid I J C] [IsLieGroupoidAction I J K p]

/-- The smooth `V`-valued `k`-forms on `X` **invariant** under a smooth action of a Lie groupoid
`C` along `p : X → C`: those whose pullbacks along `(a, x) ↦ x` and `(a, x) ↦ a · x` agree on the
action domain, the manifold of pairs with `a.left = p x`. -/
def invariantForms : Submodule ℝ (SmoothForm K X V k) :=
  letI := IsLieGroupoid.actionDomainChartedSpace I J (contMDiff_anchor (I := I) (J := J) (K := K)
    (p := p))
  haveI := IsLieGroupoid.isManifold_actionDomain I J (contMDiff_anchor (I := I) (J := J) (K := K)
    (p := p))
  LinearMap.eqLocus
    (SmoothForm.mpullback (fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦ q.val.2)
      (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
        (contMDiff_anchor J)).contMDiff.snd)
    (SmoothForm.mpullback _ (contMDiff_act (I := I) (J := J) (K := K) (p := p)))

variable {I J K p V k}

/-- A form is invariant exactly when its pullbacks along `(a, x) ↦ x` and `(a, x) ↦ a · x` to the
action domain agree. -/
theorem mem_invariantForms_iff {φ : SmoothForm K X V k} :
    letI := IsLieGroupoid.actionDomainChartedSpace I J (contMDiff_anchor (I := I) (J := J) (K := K)
      (p := p))
    φ ∈ invariantForms I J K p V k ↔
      mpullback (F := V) 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
        (fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦ q.val.2) φ.val =
      mpullback (F := V) 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
        (fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
          GroupoidAction.act q.val.1 q.val.2 q.property) φ.val := by
  let := IsLieGroupoid.actionDomainChartedSpace I J (contMDiff_anchor (I := I) (J := J) (K := K)
    (p := p))
  have := IsLieGroupoid.isManifold_actionDomain I J (contMDiff_anchor (I := I) (J := J) (K := K)
    (p := p))
  rw [invariantForms, LinearMap.mem_eqLocus, Subtype.ext_iff, SmoothForm.coe_mpullback,
    SmoothForm.coe_mpullback]

/-- **Invariance on smooth families.** Let `φ` be invariant, and let the arrows `a y` and the points
`x y` over their sources depend smoothly on `y`. Then `φ` has the same pullback along
`y ↦ a y · x y` as along `x`. -/
theorem mpullback_act_eq_of_mem {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {L : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {φ : SmoothForm K X V k} (hφ : φ ∈ invariantForms I J K p V k) {a : N → Quiver.Total C}
    {x : N → X} (ha : ContMDiff L J ∞ a) (hx : ContMDiff L K ∞ x)
    (h : ∀ y, (a y).left = p (x y)) :
    mpullback (F := V) L K (fun y ↦ GroupoidAction.act (a y) (x y) (h y)) φ.val =
      mpullback (F := V) L K x φ.val := by
  have hp := contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have hq := (IsLieGroupoid.contMDiff_actionDomain_iff I J hp le_rfl
    (f := fun y ↦ ⟨(a y, x y), h y⟩)).2 ⟨ha, hx⟩
  have hsnd := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff.snd
  have hact := contMDiff_act (I := I) (J := J) (K := K) (p := p)
  have := congrArg (mpullback (F := V) L _ fun y ↦ (⟨(a y, x y), h y⟩ :
    {q : Quiver.Total C × X // q.1.left = p q.2})) (mem_invariantForms_iff.1 hφ)
  rw [← mpullback_comp (hq.mdifferentiable (by simp)) (hsnd.mdifferentiable (by simp)),
    ← mpullback_comp (hq.mdifferentiable (by simp)) (hact.mdifferentiable (by simp))] at this
  exact this.symm

/-- **Forms pulled back along an invariant map are invariant.** If a smooth map `f : X → M` is
constant on the orbits of the action, `f (a · x) = f x`, then the pullback along `f` of every form
on `M` is invariant. -/
theorem mpullback_mem_invariantForms {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {L : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold L ∞ M] {f : X → M} (hf : ContMDiff K L ∞ f)
    (hfa : ∀ (a : Quiver.Total C) (x : X) (h : a.left = p x), f (GroupoidAction.act a x h) = f x)
    (η : SmoothForm L M V k) : SmoothForm.mpullback f hf η ∈ invariantForms I J K p V k := by
  have hp := contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have hsnd := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff.snd
  have hact := contMDiff_act (I := I) (J := J) (K := K) (p := p)
  rw [mem_invariantForms_iff, SmoothForm.coe_mpullback,
    ← mpullback_comp (hsnd.mdifferentiable (by simp)) (hf.mdifferentiable (by simp)),
    ← mpullback_comp (hact.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))]
  exact congrArg (mpullback (F := V) _ L · η.val) (funext fun q ↦ (hfa _ _ q.property).symm)

end Lie

section Etale

open GroupoidAction GroupoidAction.ActionGroupoid

variable [IsProperEtaleGroupoid I J C] [IsLieGroupoidAction I J K p]

variable {I J K p V k}

/-- **The invariant forms of an action are those of its action groupoid.** For a smooth action of a
proper étale Lie groupoid `C` on `p : X → C`, a form on `X` is invariant exactly when, read on the
objects of `C ⋉ X`, its pullbacks along the source and the target of `C ⋉ X` agree. -/
theorem mpullback_objEquiv_symm_mem_invariantForms_iff
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (hp : Continuous p)
    (hl : letI := chartedSpaceArrows (HX := HX) hs hp
      ContMDiff K K ∞ (Quiver.Total.left : Quiver.Total (ActionGroupoid C p) → ActionGroupoid C p))
    (hr : letI := chartedSpaceArrows (HX := HX) hs hp
      ContMDiff K K ∞ (Quiver.Total.right : Quiver.Total (ActionGroupoid C p) → ActionGroupoid C p))
    {φ : SmoothForm K X V k} :
    letI := chartedSpaceArrows (HX := HX) hs hp
    haveI := isManifold_arrows (K := K) hs hp
    SmoothForm.mpullback _ (objDiffeomorph K C p).symm.contMDiff φ ∈
        Quiver.invariantForms K K hl hr V k ↔
      φ ∈ invariantForms I J K p V k := by
  let := chartedSpaceArrows (HX := HX) hs hp
  have := isManifold_arrows (K := K) hs hp
  have hps := contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  have hsC := IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := C)
  have he := (objDiffeomorph K C p).symm.contMDiff
  rw [Quiver.mem_invariantForms_iff, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    Subtype.ext_iff, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  refine ⟨fun h ↦ mem_invariantForms_iff.2 ?_, fun h ↦ ?_⟩
  · -- Pull back along the smooth family of arrows parametrized by the action domain.
    let := IsLieGroupoid.actionDomainChartedSpace I J hps
    have hq := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hps).contMDiff
    have hs' := contMDiff_arrow (K := K) hs hp hq.fst.continuous hq.snd fun q ↦ q.property
    have h' := congrArg (mpullback (F := V)
      𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ) K
      fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
        arrow q.val.1 q.val.2 q.property) h
    rw [← mpullback_comp (hs'.mdifferentiable (by simp)) ((he.comp hl).mdifferentiable (by simp)),
      ← mpullback_comp (hs'.mdifferentiable (by simp)) ((he.comp hr).mdifferentiable (by simp))]
      at h'
    convert h' using 3
    · funext q
      simp
    · funext q
      simp
  · have h' := mpullback_act_eq_of_mem h (contMDiff_total_π hsC hps) (he.comp hl)
      fun a ↦ by simp [anchor_objEquiv_symm]
    refine h'.symm.trans (congrArg (mpullback (F := V) K K · φ.val) (funext fun a ↦ ?_))
    simp [right_eq_objEquiv_act a]

variable [T2Space X] [SecondCountableTopology X] {c : C → ℝ}

omit [T2Space X] [SecondCountableTopology X] in
include I J K in
/-- A cutoff function of `C` pulls back to one of the action groupoid. -/
theorem isCutoff_obj (hc : Quiver.IsCutoff c) :
    Quiver.IsCutoff fun z : ActionGroupoid C p ↦ c z.obj := by
  have := IsLieGroupoid.t2Space_objects (I := I) (J := J) (C := C)
  have hps := contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hps
  exact isCutoff_comp_obj hc (IsLieGroupoid.contMDiff_source I J C).continuous hps.continuous
    (contMDiff_act (I := I) (J := J) (K := K) (p := p)).continuous

omit [T2Space X] [SecondCountableTopology X] in
include J in
/-- A smooth function on the objects of `C` pulls back to a smooth function on the objects of the
action groupoid. -/
theorem contMDiff_comp_obj (hcs : CMDiff ∞ c) :
    ContMDiff K 𝓘(ℝ) ∞ fun z : ActionGroupoid C p ↦ c z.obj := by
  have h := (hcs.comp (contMDiff_anchor (I := I) (J := J) (K := K) (p := p))).comp
    (objDiffeomorph K C p).symm.contMDiff
  exact h.congr fun z ↦ by simp [anchor_objEquiv_symm]

variable (I J p) in
/-- The **cutoff average** of forms on `X` over a smooth action of a proper étale Lie groupoid `C`
on `p : X → C`, for a smooth cutoff function `c` of `C`. It is the cutoff average
(`TauCeti.SmoothForm.cutoffAverage`) over the action groupoid `C ⋉ X`, for the cutoff function
`c ∘ p`, read on `X`. -/
def cutoffAverage (hc : Quiver.IsCutoff c) (hcs : CMDiff ∞ c) :
    SmoothForm K X V k →ₗ[ℝ] SmoothForm K X V k :=
  have hs := (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J)
    (C := C)).isLocalHomeomorph
  have hp := (contMDiff_anchor (I := I) (J := J) (K := K) (p := p)).continuous
  letI := chartedSpaceArrows (HX := HX) hs hp
  haveI := isManifold_arrows (K := K) hs hp
  haveI := isProperEtaleGroupoid (I := I) (J := J) (K := K) hs hp
  haveI := IsProperEtaleGroupoid.t2Space_arrows (I := K) (J := K) (C := ActionGroupoid C p)
  SmoothForm.mpullback _ (objDiffeomorph K C p).contMDiff ∘ₗ
    SmoothForm.cutoffAverage (isLocalDiffeomorph_source (K := K) hs hp)
      IsProperEtaleGroupoid.isLocalDiffeomorph_target (isCutoff_obj (I := I) (J := J) (K := K) hc)
      (contMDiff_comp_obj (J := J) hcs) ∘ₗ
    SmoothForm.mpullback _ (objDiffeomorph K C p).symm.contMDiff

variable (hc : Quiver.IsCutoff c) (hcs : CMDiff ∞ c) (φ : SmoothForm K X V k)

/-- **The cutoff average on the action groupoid.** Read on the objects of `C ⋉ X`, the average of
`φ` is the cutoff average (`TauCeti.SmoothForm.cutoffAverage`) over `C ⋉ X` of `φ` read there, for
the cutoff function `c ∘ obj`. -/
theorem mpullback_objEquiv_symm_cutoffAverage :
    have hs := (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J)
      (C := C)).isLocalHomeomorph
    have hp := (contMDiff_anchor (I := I) (J := J) (K := K) (p := p)).continuous
    letI := chartedSpaceArrows (HX := HX) hs hp
    haveI := isManifold_arrows (K := K) hs hp
    haveI := isProperEtaleGroupoid (I := I) (J := J) (K := K) hs hp
    haveI := IsProperEtaleGroupoid.t2Space_arrows (I := K) (J := K) (C := ActionGroupoid C p)
    SmoothForm.mpullback _ (objDiffeomorph K C p).symm.contMDiff (cutoffAverage I J p hc hcs φ) =
      SmoothForm.cutoffAverage (isLocalDiffeomorph_source (K := K) hs hp)
        IsProperEtaleGroupoid.isLocalDiffeomorph_target (isCutoff_obj (I := I) (J := J) (K := K) hc)
        (contMDiff_comp_obj (J := J) hcs)
        (SmoothForm.mpullback _ (objDiffeomorph K C p).symm.contMDiff φ) := by
  simp only [cutoffAverage, LinearMap.comp_apply]
  rw [Subtype.ext_iff, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact mpullback_symm_mpullback (by simp) (objDiffeomorph K C p) _

/-- **The cutoff average is invariant** under the action. -/
theorem cutoffAverage_mem_invariantForms :
    cutoffAverage I J p hc hcs φ ∈ invariantForms I J K p V k := by
  have hs := (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J)
    (C := C)).isLocalHomeomorph
  have hp := (contMDiff_anchor (I := I) (J := J) (K := K) (p := p)).continuous
  let := chartedSpaceArrows (HX := HX) hs hp
  have := isManifold_arrows (K := K) hs hp
  have := isProperEtaleGroupoid (I := I) (J := J) (K := K) hs hp
  have := IsProperEtaleGroupoid.t2Space_arrows (I := K) (J := K) (C := ActionGroupoid C p)
  have hl := isLocalDiffeomorph_source (K := K) hs hp
  have hr := IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := K) (J := K)
    (C := ActionGroupoid C p)
  rw [← mpullback_objEquiv_symm_mem_invariantForms_iff hs hp hl.contMDiff hr.contMDiff,
    mpullback_objEquiv_symm_cutoffAverage]
  exact SmoothForm.cutoffAverage_mem_invariantForms hl hr _ _ _

/-- **Averaging fixes exactly the invariant forms.** -/
theorem cutoffAverage_eq_self_iff {φ : SmoothForm K X V k} :
    cutoffAverage I J p hc hcs φ = φ ↔ φ ∈ invariantForms I J K p V k := by
  refine ⟨fun h ↦ h ▸ cutoffAverage_mem_invariantForms hc hcs φ, fun h ↦ ?_⟩
  have hs := (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J)
    (C := C)).isLocalHomeomorph
  have hp := (contMDiff_anchor (I := I) (J := J) (K := K) (p := p)).continuous
  let := chartedSpaceArrows (HX := HX) hs hp
  have := isManifold_arrows (K := K) hs hp
  have := isProperEtaleGroupoid (I := I) (J := J) (K := K) hs hp
  have := IsProperEtaleGroupoid.t2Space_arrows (I := K) (J := K) (C := ActionGroupoid C p)
  have hl := isLocalDiffeomorph_source (K := K) hs hp
  have hr := IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := K) (J := K)
    (C := ActionGroupoid C p)
  rw [← mpullback_objEquiv_symm_mem_invariantForms_iff hs hp hl.contMDiff hr.contMDiff,
    ← SmoothForm.cutoffAverage_eq_self_iff hl hr (isCutoff_obj (I := I) (J := J) (K := K) hc)
      (contMDiff_comp_obj (J := J) hcs)] at h
  refine (congrArg (SmoothForm.mpullback _ (objDiffeomorph K C p).contMDiff) h).trans ?_
  rw [Subtype.ext_iff, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact mpullback_symm_mpullback (by simp) (objDiffeomorph K C p).symm _

/-- Averaging commutes with continuous linear maps of the coefficients. -/
theorem mapCoeff_cutoffAverage {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (L : V →L[ℝ] V') :
    SmoothForm.mapCoeff L (cutoffAverage I J p hc hcs φ) =
      cutoffAverage I J p hc hcs (SmoothForm.mapCoeff L φ) := by
  simp only [cutoffAverage, LinearMap.comp_apply, ← SmoothForm.mpullback_mapCoeff,
    SmoothForm.mapCoeff_cutoffAverage]

/-- **Averaging commutes with pullback along equivariant maps.** If `f : Y → X` is a smooth map over
`C` commuting with smooth actions of `C` on `q : Y → C` and `p : X → C`, the pullback along `f` of
the average of `φ` is the average of `f^* φ`, for the same cutoff function of `C`. -/
theorem mpullback_cutoffAverage {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [FiniteDimensional ℝ EY] [TopologicalSpace HY] {L : ModelWithCorners ℝ EY HY} [L.Boundaryless]
    [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold L ∞ Y] [T2Space Y]
    [SecondCountableTopology Y] {q : Y → C} [GroupoidAction C q] [IsLieGroupoidAction I J L q]
    {f : Y → X} (hf : IsEquivariant q p f) (hfs : ContMDiff L K ∞ f) :
    SmoothForm.mpullback f hfs (cutoffAverage I J p hc hcs φ) =
      cutoffAverage I J q hc hcs (SmoothForm.mpullback f hfs φ) := by
  have hs := (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J)
    (C := C)).isLocalHomeomorph
  have hp := (contMDiff_anchor (I := I) (J := J) (K := K) (p := p)).continuous
  have hq := (contMDiff_anchor (I := I) (J := J) (K := L) (p := q)).continuous
  let := chartedSpaceArrows (HX := HX) hs hp
  let := chartedSpaceArrows (HX := HY) hs hq
  have := isManifold_arrows (K := K) hs hp
  have := isManifold_arrows (K := L) hs hq
  have := isProperEtaleGroupoid (I := I) (J := J) (K := K) hs hp
  have := isProperEtaleGroupoid (I := I) (J := J) (K := L) hs hq
  have := IsProperEtaleGroupoid.t2Space_arrows (I := K) (J := K) (C := ActionGroupoid C p)
  have := IsProperEtaleGroupoid.t2Space_arrows (I := L) (J := L) (C := ActionGroupoid C q)
  have hobj := contMDiff_map_obj hf hfs
  simp only [cutoffAverage, LinearMap.comp_apply]
  -- The functor of action groupoids induced by `f` is `f`, read through the two diffeomorphisms.
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hfs _ (objDiffeomorph L C q).contMDiff hobj
      (funext fun y ↦ by simp),
    SmoothForm.mpullback_cutoffAverage (c' := fun z ↦ c z.obj) _ _ _ _ _ _ hobj
      (contMDiff_map_mapTotal hs hq hf hfs hp) (bijective_star_map hf)
      (fun z ↦ congrArg c (obj_map_obj hf z)) (isCutoff_obj (I := I) (J := J) (K := L) hc)
      (contMDiff_comp_obj (J := J) hcs),
    SmoothForm.mpullback_mpullback_of_comp_eq hobj _ (objDiffeomorph L C q).symm.contMDiff hfs
      (funext fun y ↦ by simp)]

/-- **Values of the average along the fibres of the anchor.** Let `γ : N → X` be a smooth map into
the fibre of `p` over `m`. An arrow `f : m ⟶ n` moves it to the smooth map `y ↦ f · γ y` into the
fibre over `n`, and the average of `φ` at `γ y`, on the images of tangent vectors `wᵢ` under `dγ`,
is the sum over the arrows `f` out of `m` of `c n` times the value of `φ` at `f · γ y` on the images
of the `wᵢ` under the derivative of `y ↦ f · γ y`. -/
theorem cutoffAverage_apply_mfderiv {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {L : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {γ : N → X} (hγ : ContMDiff L K ∞ γ) {m : C} (hm : ∀ y, p (γ y) = m) (y : N)
    (w : Fin k → TangentSpace L y) :
    (cutoffAverage I J p hc hcs φ).val (γ y) (fun i ↦ mfderiv L K γ y (w i)) =
      ∑ᶠ f : Σ n, (m ⟶ n), c f.1 • φ.val (act ⟨m, f.1, f.2⟩ (γ y) (hm y).symm)
        (fun i ↦ mfderiv L K (fun y ↦ act ⟨m, f.1, f.2⟩ (γ y) (hm y).symm) y (w i)) := by
  have hs := (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J)
    (C := C)).isLocalHomeomorph
  have hp := (contMDiff_anchor (I := I) (J := J) (K := K) (p := p)).continuous
  let := chartedSpaceArrows (HX := HX) hs hp
  have := isManifold_arrows (K := K) hs hp
  have := isProperEtaleGroupoid (I := I) (J := J) (K := K) hs hp
  have := IsProperEtaleGroupoid.t2Space_arrows (I := K) (J := K) (C := ActionGroupoid C p)
  have hl := isLocalDiffeomorph_source (K := K) hs hp
  have hr := IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := K) (J := K)
    (C := ActionGroupoid C p)
  have he := contMDiff_objEquiv (K := K) (C := C) (p := p)
  obtain rfl := hm y
  simp only [cutoffAverage, LinearMap.comp_apply, SmoothForm.coe_mpullback]
  rw [mpullback_apply, coe_objDiffeomorph]
  refine (SmoothForm.cutoffAverage_apply hl hr _ _ _ _ _).trans
    ((finsum_comp_equiv (Equiv.ofBijective _ (bijective_arrow (γ y)))).symm.trans
      (finsum_congr fun f ↦ ?_))
  -- The arrows `f : γ y' ⟶ f · γ y'`, as `y'` varies, form a smooth family `β`.
  let β : N → Quiver.Total (ActionGroupoid C p) := fun y' ↦
    arrow ⟨p (γ y), f.1, f.2⟩ (γ y') (hm y').symm
  have hβ : ContMDiff L K ∞ β := contMDiff_arrow hs hp continuous_const hγ _
  let A : N → X := fun y' ↦ act ⟨p (γ y), f.1, f.2⟩ (γ y') (hm y').symm
  have hA : ContMDiff L K ∞ A := (contMDiff_objEquiv_symm.comp (hr.contMDiff.comp hβ)).congr
    fun y' ↦ ((objEquiv C p).symm_apply_apply _).symm
  have hact (v : TangentSpace L y) : (Orbibundle.tangent K K (ActionGroupoid C p) hl).act (β y).hom
      (mfderiv K K (objEquiv C p) (γ y) (mfderiv L K γ y v)) =
        mfderiv L K (objEquiv C p ∘ A) y v :=
    (congrArg _ (DFunLike.congr_fun (mfderiv_comp y (he.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp))) v).symm).trans
      (Orbibundle.tangent_act_apply_mfderiv_left_comp hl (hβ.mdifferentiableAt (by simp)) v)
  refine congrArg₂ (· • ·) (congrArg c ((obj_objEquiv _).trans (p_act _ _ _))) ?_
  have h := DFunLike.congr_fun (congrFun (mpullback_comp (F := V)
    ((contMDiff_objEquiv.comp hA).mdifferentiable (by simp))
    ((contMDiff_objEquiv_symm (K := K) (C := C) (p := p)).mdifferentiable (by simp)) φ.val) y) w
  rw [show (objEquiv C p).symm ∘ (objEquiv C p ∘ A) = A from
    funext fun _ ↦ (objEquiv C p).symm_apply_apply _, mpullback_apply, mpullback_apply] at h
  rw [SmoothForm.coe_mpullback, coe_objDiffeomorph_symm]
  exact (congrArg _ (funext fun i ↦ hact (w i))).trans h.symm

end Etale

end TauCeti.IsLieGroupoidAction
