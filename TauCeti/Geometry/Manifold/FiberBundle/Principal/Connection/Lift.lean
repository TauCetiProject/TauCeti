/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Prod
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback

/-!
# Lifting a pair of connections along a map into a fibre product

Let `R` be a smooth principal `K`-bundle over `B`, let `P` and `Q` be smooth principal `G`- and
`H`-bundles over `B`, and let `f : R → P ×_B Q` be a smooth map of total spaces covering the
identity of `B` and equivariant along a homomorphism `φ : K →* G × H` whose differential at the
identity is a linear isomorphism `e : 𝔨 ≃ 𝔤 × 𝔥`. Connection forms `A` on `P` and `A'` on `Q` then
lift to the connection form

`e⁻¹ ∘ f^* (A, A')`

on `R` (`TauCeti.PrincipalBundle.FiberProd.liftForm`,
`TauCeti.PrincipalBundle.IsConnectionForm.liftForm`), the pullback of the product connection
`(pr₁^* A, pr₂^* A')` of `TauCeti.PrincipalBundle.FiberProd.prodForm` read in `𝔨` through `e`.

**Components.** The two components of the lift under `e` are the pullbacks `f^* pr₁^* A` and
`f^* pr₂^* A'` (`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_liftForm`,
`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_liftForm`). So `f` composed with the first
projection relates the lift and `A` along the first component of `φ`, and the connections they
induce on associated bundles agree. Since `e` is injective, these two components determine the
lift: it is the only `𝔨`-valued one-form on `R` with these components
(`TauCeti.PrincipalBundle.FiberProd.eq_liftForm_iff`).

**Changing one of the two connections.** Two connection forms on `Q` differ by a form pulled back
from the base when `H` is abelian; changing `A'` to `A' + π_Q^* a` for an `𝔥`-valued one-form `a`
on `B` changes the lift by the pullback of `a` to `R`, read in `𝔨` through `e⁻¹ (0, ·)`
(`TauCeti.PrincipalBundle.FiberProd.liftForm_add_mpullback_proj_right`). The same holds for `A`
and `e⁻¹ (·, 0)` (`TauCeti.PrincipalBundle.FiberProd.liftForm_add_mpullback_proj_left`). This
uses only that `f` covers the identity of `B`.

**Curvature.** If the two components of `e` carry the bracket of `𝔨` to those of `𝔤` and `𝔥`, as
the differentials of homomorphisms do, the components of the curvature `F` of the lift under `e`
are the pullbacks `f^* pr₁^* F_A` and `f^* pr₂^* F_A'` of the curvatures of `A` and `A'`
(`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_gaugeCurvature_liftForm`,
`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_gaugeCurvature_liftForm`): the curvature
commutes with coefficient maps preserving brackets and with pullback.

For `Spinᶜ(n)`, `SO(n) × U(1)` and `[s, z] ↦ (π(s), z²)` this is the `Spinᶜ` connection of an
`SO(n)`-connection and a unitary connection on the determinant line, treated in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.SpinC`.

## Main definitions

* `TauCeti.PrincipalBundle.FiberProd.liftForm`: the lift `e⁻¹ ∘ f^* (A, A')` of a pair of one-forms
  along a map into a fibre product.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.liftForm`: the lift of connection forms is a
  connection form.
* `TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_liftForm`,
  `TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_liftForm`: the components of the lift are
  the pullbacks of the two forms.
* `TauCeti.PrincipalBundle.FiberProd.eq_liftForm_iff`: the lift is the only one-form with these
  components.
* `TauCeti.PrincipalBundle.FiberProd.mpullback_mpullback_mpullback_eq_mpullback_proj`: if `f`
  covers the identity of `B`, forms pulled back from `B` through the fibre product pull back along
  `f` to forms pulled back from `B` to `R`.
* `TauCeti.PrincipalBundle.FiberProd.liftForm_add_mpullback_proj_left`,
  `TauCeti.PrincipalBundle.FiberProd.liftForm_add_mpullback_proj_right`: changing one connection
  by a form from the base changes the lift by its pullback.
* `TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_gaugeCurvature_liftForm`,
  `TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_gaugeCurvature_liftForm`: the components of
  the curvature of the lift under `e` are the pullbacks of the curvatures of `A` and `A'`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap)

namespace TauCeti.PrincipalBundle

variable {B K G H : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q]
  [IsManifold IB ∞ B] [LieGroup IK ∞ K] [LieGroup IG ∞ G] [LieGroup IH ∞ H]
  [ContMDiffFiberBundle ∞ K R IB IK] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffFiberBundle ∞ H Q IB IH]
  {f : ManifoldTotalSpace K R → ManifoldTotalSpace (G × H) (FiberProd P Q)}

namespace FiberProd

/-- The **lift of a pair of one-forms** `A` on `P` and `A'` on `Q` along a smooth map `f` from the
total space of `R` into the fibre product `P ×_B Q`: the one-form `e⁻¹ ∘ f^* (pr₁^* A, pr₂^* A')`
on `R`, with values in `EK` through the linear isomorphism `e : EK ≃ EG × EH`. When `f` is
equivariant along a homomorphism with differential `e` at the identity, it carries connection forms
to a connection form (`TauCeti.PrincipalBundle.IsConnectionForm.liftForm`). -/
def liftForm (hf : ContMDiff (IB.prod IK) (IB.prod (IG.prod IH)) ∞ f) (e : EK ≃L[ℝ] EG × EH)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1) :
    SmoothForm (IB.prod IK) (ManifoldTotalSpace K R) EK 1 :=
  SmoothForm.mapCoeff (e.symm : EG × EH →L[ℝ] EK) (SmoothForm.mpullback f hf (prodForm A A'))

variable (hf : ContMDiff (IB.prod IK) (IB.prod (IG.prod IH)) ∞ f) (e : EK ≃L[ℝ] EG × EH)
  (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  (A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1)

theorem liftForm_def :
    liftForm hf e A A' =
      SmoothForm.mapCoeff (e.symm : EG × EH →L[ℝ] EK) (SmoothForm.mpullback f hf (prodForm A A')) :=
  (rfl)

/-- The value of the lift on a tangent vector `v` of `R` at `x` is `e⁻¹` of the value of the
product form on its image `df(v)`. -/
theorem liftForm_apply (x : ManifoldTotalSpace K R) (v : TangentSpace (IB.prod IK) x) :
    (liftForm hf e A A').val x ![v] =
      e.symm ((prodForm A A').val (f x) ![mfderiv (IB.prod IK) (IB.prod (IG.prod IH)) f x v]) := by
  rw [liftForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.mpullback_apply_one,
    ContinuousLinearEquiv.coe_coe]

/-- **Reading the lift through `e`.** Applying `e` to the lift gives the pullback of the product
form. -/
theorem mapCoeff_liftForm :
    SmoothForm.mapCoeff (e : EK →L[ℝ] EG × EH) (liftForm hf e A A') =
      SmoothForm.mpullback f hf (prodForm A A') := by
  rw [liftForm, SmoothForm.mapCoeff_mapCoeff, ContinuousLinearEquiv.coe_comp_coe_symm,
    SmoothForm.mapCoeff_id, LinearMap.id_apply]

/-- **The `𝔤`-component of the lift.** The first component `pr₁ ∘ e` of the lift is the pullback
`f^* pr₁^* A` of the first form. -/
theorem mapCoeff_fst_comp_liftForm :
    SmoothForm.mapCoeff ((ContinuousLinearMap.fst ℝ EG EH).comp (e : EK →L[ℝ] EG × EH))
        (liftForm hf e A A') =
      SmoothForm.mpullback f hf (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A) := by
  rw [← SmoothForm.mapCoeff_mapCoeff, mapCoeff_liftForm, ← SmoothForm.mpullback_mapCoeff,
    mapCoeff_fst_prodForm]

/-- **The `𝔥`-component of the lift.** The second component `pr₂ ∘ e` of the lift is the
pullback `f^* pr₂^* A'` of the second form. -/
theorem mapCoeff_snd_comp_liftForm :
    SmoothForm.mapCoeff ((ContinuousLinearMap.snd ℝ EG EH).comp (e : EK →L[ℝ] EG × EH))
        (liftForm hf e A A') =
      SmoothForm.mpullback f hf (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A') := by
  rw [← SmoothForm.mapCoeff_mapCoeff, mapCoeff_liftForm, ← SmoothForm.mpullback_mapCoeff,
    mapCoeff_snd_prodForm]

/-- **The lift is determined by its components.** An `EK`-valued one-form `C` on `R` is the lift
of `A` and `A'` exactly when its two components under `e` are the pullbacks `f^* pr₁^* A` and
`f^* pr₂^* A'`. -/
theorem eq_liftForm_iff {C : SmoothForm (IB.prod IK) (ManifoldTotalSpace K R) EK 1} :
    C = liftForm hf e A A' ↔
      SmoothForm.mapCoeff ((ContinuousLinearMap.fst ℝ EG EH).comp (e : EK →L[ℝ] EG × EH)) C =
          SmoothForm.mpullback f hf (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A) ∧
        SmoothForm.mapCoeff ((ContinuousLinearMap.snd ℝ EG EH).comp (e : EK →L[ℝ] EG × EH)) C =
          SmoothForm.mpullback f hf (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A') := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ SmoothBundleForm.ext_eval₁ fun x v ↦ e.injective ?_⟩
  · rintro rfl
    exact ⟨mapCoeff_fst_comp_liftForm hf e A A', mapCoeff_snd_comp_liftForm hf e A A'⟩
  · -- Compare the two components of `e` applied to the values at `v`.
    have h₁' := congrArg (fun φ : SmoothForm _ _ EG 1 ↦ φ.val x ![v])
      (h₁.trans (mapCoeff_fst_comp_liftForm hf e A A').symm)
    have h₂' := congrArg (fun φ : SmoothForm _ _ EH 1 ↦ φ.val x ![v])
      (h₂.trans (mapCoeff_snd_comp_liftForm hf e A A').symm)
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe]
      at h₁' h₂'
    exact Prod.ext h₁' h₂'

/-- **Forms from the base pull back to forms from the base.** If `f` covers the identity of `B`
and a smooth map `g` from the fibre product to a manifold `M` covers the identity of `B` through
`p : M → B`, then pulling a form `b` on `B` back along `p`, `g` and `f` gives its pullback `π_R^* b`
to `R`. -/
theorem mpullback_mpullback_mpullback_eq_mpullback_proj {EM HM M F : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hproj : ∀ x, ManifoldTotalSpace.proj (G × H) (FiberProd P Q) (f x) =
      ManifoldTotalSpace.proj K R x)
    {g : ManifoldTotalSpace (G × H) (FiberProd P Q) → M} {p : M → B}
    (hg : ContMDiff (IB.prod (IG.prod IH)) IM ∞ g) (hp : ContMDiff IM IB ∞ p)
    (hgp : ∀ y, p (g y) = ManifoldTotalSpace.proj (G × H) (FiberProd P Q) y)
    (b : SmoothForm IB B F 1) :
    SmoothForm.mpullback f hf (SmoothForm.mpullback g hg (SmoothForm.mpullback p hp b)) =
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ K R IB IK) b := by
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext fun x ↦ (hgp (f x)).trans (hproj x)) _

/-- **Changing the first connection by a form from the base.** If `f` covers the identity of `B`,
then replacing `A` by `A + π_P^* b` for an `EG`-valued one-form `b` on `B` adds to the lift the
pullback `π_R^* b` of `b` to `R`, read in `EK` through `e⁻¹ (·, 0)`. -/
theorem liftForm_add_mpullback_proj_left
    (hproj : ∀ x, ManifoldTotalSpace.proj (G × H) (FiberProd P Q) (f x) =
      ManifoldTotalSpace.proj K R x)
    (b : SmoothForm IB B EG 1) :
    liftForm hf e (A + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) b)
        A' =
      liftForm hf e A A' +
        SmoothForm.mapCoeff ((e.symm : EG × EH →L[ℝ] EK).comp (ContinuousLinearMap.inl ℝ EG EH))
          (SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ K R IB IK) b) := by
  have key := mpullback_mpullback_mpullback_eq_mpullback_proj hf hproj contMDiff_fiberwiseMap_fst
    (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) (fun y ↦ by
      simp only [ManifoldTotalSpace.proj, ManifoldTotalSpace.homeomorph_symm_fiberwiseMap]) b
  rw [liftForm, liftForm, prodForm_add_left, map_add, map_add, SmoothForm.mpullback_mapCoeff, key,
    SmoothForm.mapCoeff_mapCoeff]

/-- **Changing the second connection by a form from the base.** If `f` covers the identity of
`B`, then replacing `A'` by `A' + π_Q^* a` for an `EH`-valued one-form `a` on `B` adds to the lift
the pullback `π_R^* a` of `a` to `R`, read in `EK` through `e⁻¹ (0, ·)`. -/
theorem liftForm_add_mpullback_proj_right
    (hproj : ∀ x, ManifoldTotalSpace.proj (G × H) (FiberProd P Q) (f x) =
      ManifoldTotalSpace.proj K R x)
    (a : SmoothForm IB B EH 1) :
    liftForm hf e A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ H Q IB IH) a) =
      liftForm hf e A A' +
        SmoothForm.mapCoeff ((e.symm : EG × EH →L[ℝ] EK).comp (ContinuousLinearMap.inr ℝ EG EH))
          (SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ K R IB IK) a) := by
  have key := mpullback_mpullback_mpullback_eq_mpullback_proj hf hproj contMDiff_fiberwiseMap_snd
    (ManifoldTotalSpace.contMDiff_proj ∞ H Q IB IH) (fun y ↦ by
      simp only [ManifoldTotalSpace.proj, ManifoldTotalSpace.homeomorph_symm_fiberwiseMap]) a
  rw [liftForm, liftForm, prodForm_add_right, map_add, map_add, SmoothForm.mpullback_mapCoeff, key,
    SmoothForm.mapCoeff_mapCoeff]

/-- **The `𝔤`-component of the curvature of the lift.** If the first component `pr₁ ∘ e` of `e`
carries the bracket `βK` of `EK` to the bracket `β` of `EG`, as the differential of a
homomorphism `K → G` does, then the `𝔤`-component of the curvature of the lift is the pullback
`f^* pr₁^* F_A` of the curvature of `A`. -/
theorem mapCoeff_fst_comp_gaugeCurvature_liftForm {βK : EK →L[ℝ] EK →L[ℝ] EK}
    {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b, (e (βK a b)).1 = β (e a).1 (e b).1) :
    SmoothForm.mapCoeff ((ContinuousLinearMap.fst ℝ EG EH).comp (e : EK →L[ℝ] EG × EH))
        (gaugeCurvature βK (liftForm hf e A A')) =
      SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst (gaugeCurvature β A)) := by
  rw [mapCoeff_gaugeCurvature βK β _ hβ, ← SmoothForm.mapCoeff_mapCoeff, mapCoeff_liftForm,
    ← SmoothForm.mpullback_mapCoeff, mapCoeff_fst_prodForm, mpullback_gaugeCurvature,
    mpullback_gaugeCurvature]

/-- **The `𝔥`-component of the curvature of the lift.** If the second component `pr₂ ∘ e` of `e`
carries the bracket `βK` of `EK` to the bracket `β'` of `EH`, then the `𝔥`-component of the
curvature of the lift is the pullback `f^* pr₂^* F_A'` of the curvature of `A'`. -/
theorem mapCoeff_snd_comp_gaugeCurvature_liftForm {βK : EK →L[ℝ] EK →L[ℝ] EK}
    {β' : EH →L[ℝ] EH →L[ℝ] EH}
    (hβ' : ∀ a b, (e (βK a b)).2 = β' (e a).2 (e b).2) :
    SmoothForm.mapCoeff ((ContinuousLinearMap.snd ℝ EG EH).comp (e : EK →L[ℝ] EG × EH))
        (gaugeCurvature βK (liftForm hf e A A')) =
      SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd (gaugeCurvature β' A')) := by
  rw [mapCoeff_gaugeCurvature βK β' _ hβ', ← SmoothForm.mapCoeff_mapCoeff, mapCoeff_liftForm,
    ← SmoothForm.mpullback_mapCoeff, mapCoeff_snd_prodForm, mpullback_gaugeCurvature,
    mpullback_gaugeCurvature]

end FiberProd

namespace IsConnectionForm

variable [∀ b, MulAction Kᵐᵒᵖ (R b)] [PrincipalBundle K R]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}

/-- **Lifting a pair of connection forms.** If `f : R → P ×_B Q` is smooth and equivariant along a
homomorphism `φ : K →* G × H` whose differential at the identity is the linear isomorphism `e`,
then for connection forms `A` on `P` and `A'` on `Q` the lift `e⁻¹ ∘ f^* (A, A')` is a connection
form on `R`. -/
theorem liftForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (φ : K →* G × H)
    (hf : ContMDiff (IB.prod IK) (IB.prod (IG.prod IH)) ∞ f)
    (hfφ : ∀ (g : K) (x : ManifoldTotalSpace K R), f (op g • x) = op (φ g) • f x)
    (e : EK ≃L[ℝ] EG × EH)
    (he : (e : EK →L[ℝ] EG × EH) = φ.groupLieAlgebraMap IK (IG.prod IH)) :
    IsConnectionForm (FiberProd.liftForm hf e A A') :=
  (hA.prodForm hA').mapCoeff_symm_mpullback φ hf hfφ e he

end IsConnectionForm

end TauCeti.PrincipalBundle
