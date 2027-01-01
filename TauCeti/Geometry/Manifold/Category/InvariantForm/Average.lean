/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.Category.Orbibundle.Tangent
public import TauCeti.Topology.CategoryTheory.Cutoff
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Averaging differential forms over a proper étale groupoid

Let `C` be a Lie groupoid whose source and target are local diffeomorphisms. A form `φ` on the
objects is invariant, `s^* φ = t^* φ` (`TauCeti.Quiver.invariantForms`), exactly when every arrow
`a : x ⟶ y`, acting on tangent vectors by `T_x C → T_y C` (`TauCeti.Orbibundle.tangent`), carries
`φ_y` to `φ_x` (`TauCeti.Quiver.mem_invariantForms_iff_tangent_act`). For a smooth cutoff function
`c` (`TauCeti.Quiver.IsCutoff`), the **cutoff average** of a form `φ` is

`φ̂_x (v₁, …, v_k) = ∑_{a : x ⟶ y} c y · φ_y (a • v₁, …, a • v_k)`,

a sum over all arrows out of `x`, isotropy included, with finitely many nonzero terms
(`TauCeti.SmoothForm.cutoffAverage`). This file shows that it is a linear projection of the smooth
forms onto the invariant ones, natural in the coefficients and in the groupoid.

* **It is smooth.** Near an object `x₀` the arrows that contribute lie on finitely many local
  sections `σ` of the source, and the arrow `σ y` acts on tangent vectors by the derivative of
  `t ∘ σ`. So near `x₀` the average is the finite sum of the forms `(c ∘ t ∘ σ) · (t ∘ σ)^* φ`.
* **It is invariant.** For `b : x ⟶ x'`, precomposition with `b` is a bijection from the arrows
  out of `x'` onto the arrows out of `x` which preserves targets.
* **It fixes the invariant forms.** The values of the cutoff function at the targets of the arrows
  out of `x` sum to `1`.
* **It is natural.** A functor `K : D ⥤ C` of Lie groupoids which is bijective on the arrows out
  of each object, such as the projection of an action groupoid, pulls the average of `φ` back to
  the average of `K^* φ`, for the cutoff function `c ∘ K`.

The same average for fibre metrics is `TauCeti.Orbibundle.averageMetric`.

## Main definitions

* `TauCeti.SmoothForm.cutoffAverage`: the cutoff average, as a linear map on smooth forms.

## Main results

* `TauCeti.Quiver.mem_invariantForms_iff_tangent_act`: a form is invariant when every arrow
  preserves it through the tangent action.
* `TauCeti.SmoothForm.cutoffAverage_mem_invariantForms`: the cutoff average is invariant.
* `TauCeti.SmoothForm.cutoffAverage_eq_self_iff`: averaging fixes exactly the invariant forms.
* `TauCeti.SmoothForm.mapCoeff_cutoffAverage`: averaging commutes with continuous linear maps of
  the coefficients.
* `TauCeti.SmoothForm.mpullback_cutoffAverage`: averaging commutes with pullback along functors
  that are bijective on the arrows out of each object.

## References

* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2 (cutoff functions and averaging over
  proper groupoids).
* I. Moerdijk, [*Orbifolds as groupoids: an introduction*](https://arxiv.org/abs/math/0203100),
  Sections 2 and 3 (differential forms on an orbifold groupoid).
-/

public section

noncomputable section

open Bundle CategoryTheory Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **Invariance in terms of the tangent action.** For a Lie groupoid whose source is a local
diffeomorphism, a form `φ` on the objects satisfies `s^* φ = t^* φ` exactly when
`φ_y (a • v₁, …, a • v_k) = φ_x (v₁, …, v_k)` for every arrow `a : x ⟶ y` and all tangent vectors
`vᵢ` at `x`, where `a` acts by the tangent orbibundle. -/
theorem Quiver.mem_invariantForms_iff_tangent_act
    {hl : ContMDiff J I ∞ (Quiver.Total.left : Quiver.Total C → C)}
    {hr : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C)} {φ : SmoothForm I C V k} :
    φ ∈ invariantForms I J hl hr V k ↔
      ∀ ⦃x y : C⦄ (a : x ⟶ y) (v : Fin k → TangentSpace I x),
        φ.val y (fun i ↦ (Orbibundle.tangent I J C hs).act a (v i)) = φ.val x v := by
  rw [mem_invariantForms_iff, Subtype.ext_iff, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  refine ⟨fun h x y a v ↦ ?_, fun h ↦ ?_⟩
  · choose w hw using fun i ↦ ((hs (⟨x, y, a⟩ : Quiver.Total C)).isInvertible_mfderiv
      (by simp)).surjective (v i)
    have := DFunLike.congr_fun (congrFun h (⟨x, y, a⟩ : Quiver.Total C)) w
    simp only [mpullback_apply] at this
    obtain rfl : v = fun i ↦ mfderiv J I Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total C) (w i) :=
      funext fun i ↦ (hw i).symm
    exact (congrArg (φ.val y) (funext fun i ↦
      Orbibundle.tangent_act_apply_mfderiv_left hs a (w i))).trans this.symm
  · funext ⟨x, y, a⟩
    ext w
    rw [mpullback_apply, mpullback_apply]
    exact (h a _).symm.trans (congrArg (φ.val y) (funext fun i ↦
      Orbibundle.tangent_act_apply_mfderiv_left hs a (w i)))

namespace SmoothForm

variable {c : C → ℝ}

/-- The cutoff average of a form, as a rough form. -/
private def roughCutoffAverage (c : C → ℝ) (φ : SmoothForm I C V k) : RoughForm I C V k := fun x ↦
  ∑ᶠ p : Σ y, (x ⟶ y), c p.1 •
    (φ.val p.1).compContinuousLinearMap ((Orbibundle.tangent I J C hs).act p.2)

private theorem roughCutoffAverage_apply (hc : Quiver.IsCutoff c) (φ : SmoothForm I C V k) (x : C)
    (v : Fin k → TangentSpace I x) :
    roughCutoffAverage hs c φ x v = ∑ᶠ p : Σ y, (x ⟶ y), c p.1 •
      φ.val p.1 (fun i ↦ (Orbibundle.tangent I J C hs).act p.2 (v i)) := by
  have hfin := hc.finite_support_sigma hs.isLocalHomeomorph x
  rw [roughCutoffAverage, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_]
  · simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  · exact fun p hp ↦ hfin.mem_toFinset.2 (support_smul_subset_left _ _ hp)
  · exact fun p hp ↦ hfin.mem_toFinset.2 (support_smul_subset_left _ _ hp)

/-- Along a local section `σ` of the source, smooth at `y`, the action of the arrow `σ y` on
tangent vectors is the derivative of the target of `σ`. -/
private theorem tangent_act_eq_mfderiv_right_comp {σ : C → Quiver.Total C} {y : C}
    (hσ : ContMDiffAt I J ∞ σ y) (hσs : ∀ᶠ z in 𝓝 y, (σ z).left = z) :
    ((Orbibundle.tangent I J C hs).act (σ y).hom : E →L[ℝ] E) =
      mfderiv I I (Quiver.Total.right ∘ σ) y := by
  ext v
  have hid : mfderiv I I (Quiver.Total.left ∘ σ) y = ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    (Filter.EventuallyEq.mfderiv_eq (f₁ := Quiver.Total.left ∘ σ) (f := id) hσs).trans mfderiv_id
  have h := Orbibundle.tangent_act_apply_mfderiv_left_comp hs (hσ.mdifferentiableAt (by simp)) v
  rw [hid] at h
  exact h

variable [T2Space C] [T2Space (Quiver.Total C)]

/-- Near each object, the cutoff average is a fixed finite sum of weighted pullbacks of the form
along the targets of local sections of the source. -/
private theorem exists_eventually_roughCutoffAverage_eq_sum
    (ht : IsLocalDiffeomorph J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hc : Quiver.IsCutoff c) (φ : SmoothForm I C V k) (x₀ : C) :
    ∃ S : Finset (Quiver.Total C), (∀ a ∈ S, a.left = x₀) ∧
      ∀ᶠ y in 𝓝 x₀, roughCutoffAverage hs c φ y = ∑ a ∈ S,
        c ((hs a).localInverse y).right •
          TauCeti.mpullback I I (Quiver.Total.right ∘ (hs a).localInverse) φ.val y := by
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  -- The summand, as a function on the total arrows with values in the model fibre.
  let f : Quiver.Total C → (E [⋀^Fin k]→L[ℝ] V) := fun a ↦ c a.right •
    (φ.val a.right : E [⋀^Fin k]→L[ℝ] V).compContinuousLinearMap
      ((Orbibundle.tangent I J C hs).act a.hom : E →L[ℝ] E)
  have hsupp (L : Set C) (hL : IsCompact L) :
      IsCompact (Quiver.Total.left ⁻¹' L ∩ tsupport f) :=
    (hc.isCompact_preimage_left_inter_tsupport_comp ht.isLocalHomeomorph.continuous hL
      ).of_isClosed_subset ((hL.isClosed.preimage hs.isLocalHomeomorph.continuous).inter
        (isClosed_tsupport f)) (inter_subset_inter_right _ (tsupport_smul_subset_left _ _))
  have hσs (a : Quiver.Total C) : ∀ᶠ y in 𝓝 a.left, ((hs a).localInverse y).left = y :=
    (hs a).localInverse_eventuallyEq_right
  obtain ⟨S, hS, hev⟩ := hs.isLocalHomeomorph.eventually_finsum_mem_preimage_singleton_eq_sum hsupp
    (σ := fun a ↦ (hs a).localInverse) (fun a ↦ (hs a).continuousAt_localInverse)
    (fun a ↦ (hs a).localInverse_left_inv (hs a).localInverse_mem_target) hσs x₀
  have hsec : ∀ᶠ y in 𝓝 x₀, ∀ a ∈ S, (∀ᶠ z in 𝓝 y, ((hs a).localInverse z).left = z) ∧
      ContMDiffAt I J ∞ (hs a).localInverse y := by
    refine (Filter.eventually_all_finset S).2 fun a ha ↦ ?_
    rw [← hS a ha]
    refine (hσs a).eventually_nhds.and ?_
    filter_upwards [(hs a).localInverse_open_source.mem_nhds (hs a).localInverse_mem_source]
      with y hy using (hs a).contMDiffOn_localInverse.contMDiffAt
        ((hs a).localInverse_open_source.mem_nhds hy)
  refine ⟨S, hS, ?_⟩
  filter_upwards [hev, hsec] with y hy hsec
  refine ((Quiver.Total.finsum_mem_preimage_left_singleton f y).symm.trans hy).trans
    (Finset.sum_congr rfl fun a ha ↦ congrArg (c ((hs a).localInverse y).right • ·) ?_)
  rw [tangent_act_eq_mfderiv_right_comp hs (hsec a ha).2 (hsec a ha).1]
  ext v
  exact (TauCeti.mpullback_apply (I := I) (I' := I) (F := V)
    (Quiver.Total.right ∘ (hs a).localInverse) φ.val y v).symm

/-- The cutoff average of a smooth form is smooth. -/
private theorem isSmoothForm_roughCutoffAverage
    (ht : IsLocalDiffeomorph J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hc : Quiver.IsCutoff c) (hcs : CMDiff ∞ c) (φ : SmoothForm I C V k) :
    IsSmoothForm I ∞ (roughCutoffAverage hs c φ) := by
  rw [isSmoothForm_def]
  intro x₀
  obtain ⟨S, hS, hev⟩ := exists_eventually_roughCutoffAverage_eq_sum hs ht hc φ x₀
  have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] V)) ∞ (fun y ↦
      TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] V)
        (E := fun y : C ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial C V y) y
        (∑ a ∈ S, c ((hs a).localInverse y).right •
          TauCeti.mpullback I I (Quiver.Total.right ∘ (hs a).localInverse) φ.val y)) x₀ := by
    refine ContMDiffAt.sum_section fun a ha ↦ ?_
    have hr : ContMDiffAt I I ∞ (Quiver.Total.right ∘ (hs a).localInverse) x₀ := by
      rw [← hS a ha]
      exact ht.contMDiff.contMDiffAt.comp a.left (hs a).contMDiffAt_localInverse
    exact ((hcs _).comp x₀ hr).smul_section ((φ.contMDiff _).mpullback_form hr (by simp))
  exact hsum.congr_of_eventuallyEq (hev.mono fun y hy ↦ congrArg _ hy)

variable (ht : IsLocalDiffeomorph J I ∞ (Quiver.Total.right : Quiver.Total C → C))
  (hc : Quiver.IsCutoff c) (hcs : CMDiff ∞ c)

/-- The **cutoff average** of smooth forms on the objects of a Lie groupoid with locally
diffeomorphic source and target, as a linear map: at `x` it is the sum over the arrows `a : x ⟶ y`
of `c y · φ_y (a • v₁, …, a • v_k)` (`TauCeti.SmoothForm.cutoffAverage_apply`). -/
def cutoffAverage : SmoothForm I C V k →ₗ[ℝ] SmoothForm I C V k where
  toFun φ := ⟨roughCutoffAverage hs c φ,
    (isSmoothForm_roughCutoffAverage hs ht hc hcs φ).mem_smoothBundleForms⟩
  map_add' φ ψ := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    have hfin := hc.finite_support_sigma hs.isLocalHomeomorph x
    simp only [Submodule.coe_add, Pi.add_apply, _root_.add_apply,
      roughCutoffAverage_apply hs hc, smul_add]
    exact finsum_add_distrib (hfin.subset (support_smul_subset_left _ _))
      (hfin.subset (support_smul_subset_left _ _))
  map_smul' r φ := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply, RingHom.id_apply,
      roughCutoffAverage_apply hs hc, smul_finsum]
    exact finsum_congr fun p ↦ smul_comm _ _ _

/-- The cutoff average at `x` is the weighted sum over the arrows `a : x ⟶ y` of the values of
the form at `y` on the images of the tangent vectors under `a`. -/
theorem cutoffAverage_apply (φ : SmoothForm I C V k) (x : C) (v : Fin k → TangentSpace I x) :
    (cutoffAverage hs ht hc hcs φ).val x v = ∑ᶠ p : Σ y, (x ⟶ y), c p.1 •
      φ.val p.1 (fun i ↦ (Orbibundle.tangent I J C hs).act p.2 (v i)) :=
  roughCutoffAverage_apply hs hc φ x v

/-- **The cutoff average is invariant** under all the arrows of the groupoid. -/
theorem cutoffAverage_mem_invariantForms (φ : SmoothForm I C V k) :
    cutoffAverage hs ht hc hcs φ ∈ Quiver.invariantForms I J hs.contMDiff ht.contMDiff V k := by
  refine (Quiver.mem_invariantForms_iff_tangent_act hs).2 fun x x' b v ↦ ?_
  simp only [cutoffAverage_apply, ← Orbibundle.act_comp_apply]
  rw [← finsum_comp_equiv (Equiv.sigmaCongrRight fun _ ↦ (asIso b).homFromEquiv.symm)]
  refine finsum_congr fun p ↦ ?_
  rw [Equiv.sigmaCongrRight_apply]
  simp only [Iso.homFromEquiv_symm_apply, asIso_hom]

/-- **Averaging fixes exactly the invariant forms.** -/
theorem cutoffAverage_eq_self_iff {φ : SmoothForm I C V k} :
    cutoffAverage hs ht hc hcs φ = φ ↔
      φ ∈ Quiver.invariantForms I J hs.contMDiff ht.contMDiff V k := by
  refine ⟨fun h ↦ h ▸ cutoffAverage_mem_invariantForms hs ht hc hcs φ, fun h ↦ ?_⟩
  rw [Quiver.mem_invariantForms_iff_tangent_act hs] at h
  refine SmoothBundleForm.ext fun x v ↦ ?_
  simp only [cutoffAverage_apply, h]
  rw [← finsum_smul, hc.finsum_sigma_eq_one x, one_smul]

/-- Averaging commutes with continuous linear maps of the coefficients. -/
theorem mapCoeff_cutoffAverage {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (L : V →L[ℝ] V') (φ : SmoothForm I C V k) :
    mapCoeff L (cutoffAverage hs ht hc hcs φ) = cutoffAverage hs ht hc hcs (mapCoeff L φ) := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  have hfin := hc.finite_support_sigma hs.isLocalHomeomorph x
  rw [coe_mapCoeff, RoughForm.mapCoeff_apply, cutoffAverage_apply, cutoffAverage_apply]
  refine (L.toLinearMap.toAddMonoidHom.map_finsum
    (hfin.subset (support_smul_subset_left _ _))).trans (finsum_congr fun p ↦ ?_)
  rw [coe_mapCoeff, RoughForm.mapCoeff_apply]
  exact L.map_smul _ _

section Functor

variable {F G F' G' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {I' : ModelWithCorners ℝ F G} [I'.Boundaryless]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless]
  {D : Type*} [Category D] [IsGroupoid D]
  [TopologicalSpace D] [ChartedSpace G D] [IsManifold I' ∞ D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  [IsManifold J' ∞ (Quiver.Total D)] [IsLieGroupoid I' J' D]
  [T2Space D] [T2Space (Quiver.Total D)]
  (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
  (ht' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))

/-- **Averaging commutes with pullback along functors bijective on stars.** Let `K : D ⥤ C` be a
functor of Lie groupoids, smooth on objects and arrows, which for every object `x` of `D` maps the
arrows out of `x` bijectively onto the arrows out of `K x`. For cutoff functions with
`c ∘ K = c'`, the pullback along `K` of the average of `φ` is the average of `K^* φ`. -/
theorem mpullback_cutoffAverage {K : D ⥤ C} (hK : ContMDiff I' I ∞ K.obj)
    (hK₁ : ContMDiff J' J ∞ K.toPrefunctor.mapTotal)
    (hstar : ∀ x, Bijective (K.toPrefunctor.star x)) {c' : D → ℝ} (hcc' : ∀ x, c (K.obj x) = c' x)
    (hc' : Quiver.IsCutoff c') (hcs' : CMDiff ∞ c') (φ : SmoothForm I C V k) :
    SmoothForm.mpullback K.obj hK (cutoffAverage hs ht hc hcs φ) =
      cutoffAverage hs' ht' hc' hcs' (SmoothForm.mpullback K.obj hK φ) := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  rw [coe_mpullback, TauCeti.mpullback_apply, cutoffAverage_apply, cutoffAverage_apply]
  refine (finsum_comp_equiv (Equiv.ofBijective _ (hstar x))).symm.trans (finsum_congr fun p ↦ ?_)
  rw [coe_mpullback, TauCeti.mpullback_apply, ← hcc']
  -- The derivative of `K` intertwines the tangent actions.
  exact congrArg (c (K.obj p.1) • φ.val (K.obj p.1) ·) (funext fun i ↦ DFunLike.congr_fun
    (Orbibundle.tangent_act_map_comp_mfderiv hs hs' p.2 (hK₁.mdifferentiableAt (by simp))) (v i))

end Functor

end SmoothForm

end TauCeti
