/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Prod
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Prod

/-!
# Connection forms on fibre products of principal bundles

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle over the same base
`B`, and let `P ×_B Q` be their fibre product (`TauCeti.PrincipalBundle.FiberProd`), a principal
`(G × H)`-bundle whose Lie algebra is `𝔤 × 𝔥`. Write `pr₁ : P ×_B Q → P` and `pr₂ : P ×_B Q → Q`
for the projections `(p, q) ↦ p` and `(p, q) ↦ q`. Connection forms `A` on `P` and `A'` on `Q`
combine to the one-form

`(A, A') = (pr₁^* A, pr₂^* A')`

on the fibre product, with values in `𝔤 × 𝔥` (`TauCeti.PrincipalBundle.FiberProd.prodForm`),
and it is a connection form (`TauCeti.PrincipalBundle.IsConnectionForm.prodForm`). Indeed `pr₁` is
equivariant along the projection `G × H → G`, so `pr₁^* A` takes the value `ξ` on the fundamental
vector field of `(ξ, η)` and transforms by `Ad(g⁻¹)` under right translation by `(g, h)`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_rightFundamentalVectorField`,
`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_mfderiv_op_smul`), and likewise for
`pr₂^* A'`. The adjoint action of `G × H` is componentwise
(`TauCeti.Lie.adjointContinuousLinearMap_prod`), so the pair has both laws of a connection form.

The components of `(A, A')` are `pr₁^* A` and `pr₂^* A'`
(`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_prodForm`,
`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_prodForm`), so for brackets on `𝔤 × 𝔥`
which are componentwise, the components of its curvature `F_{(A, A')}` are the pullbacks `pr₁^* F_A`
and `pr₂^* F_A'` of the curvatures of `A` and `A'`
(`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_gaugeCurvature_prodForm`,
`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_gaugeCurvature_prodForm`).

This is the connection used to build the `Spinᶜ` connection of a Riemannian four-manifold: the
`Spinᶜ` frame bundle is a double cover of the fibre product of the oriented orthonormal frame bundle
and the determinant circle bundle, along the covering homomorphism `Spinᶜ(n) → SO(n) × U(1)`, and
the product of the Levi-Civita connection and a unitary connection lifts to it
(`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`).

## Main definitions

* `TauCeti.PrincipalBundle.FiberProd.prodForm A A'`: the one-form `(pr₁^* A, pr₂^* A')` on
  the fibre product.

## Main results

* `TauCeti.PrincipalBundle.FiberProd.prodForm_apply`: its value on a tangent vector `v` is
  `(A (d pr₁ v), A' (d pr₂ v))`.
* `TauCeti.PrincipalBundle.FiberProd.eq_prodForm_iff`: it is the only one-form on the fibre
  product whose components are `pr₁^* A` and `pr₂^* A'`.
* `TauCeti.PrincipalBundle.FiberProd.mapCoeff_prodForm`: a coefficient map
  `(ξ, η) ↦ N₁ ξ + N₂ η` sends it to `pr₁^* (N₁ A) + pr₂^* (N₂ A')`.
* `TauCeti.PrincipalBundle.FiberProd.prodForm_add_left`,
  `TauCeti.PrincipalBundle.FiberProd.prodForm_add_right`: it is additive in each factor.
* `TauCeti.PrincipalBundle.IsConnectionForm.prodForm`: it is a connection form when `A` and `A'`
  are.
* `TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_gaugeCurvature_prodForm`,
  `TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_gaugeCurvature_prodForm`: the components of
  its curvature are the pullbacks of the curvatures of `A` and `A'`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D (connections on `Spinᶜ` bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap)

namespace TauCeti.PrincipalBundle

variable {B G H : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IH ∞ H]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ H Q IB IH]

namespace FiberProd

/-- The **product of one-forms** `A` on `P` and `A'` on `Q`: the `𝔤 × 𝔥`-valued one-form
`(pr₁^* A, pr₂^* A')` on the fibre product `P ×_B Q`, where `pr₁ (p, q) = p` and `pr₂ (p, q) = q`.
For connection forms `A` and `A'` it is a connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.prodForm`). -/
def prodForm (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1) :
    SmoothForm (IB.prod (IG.prod IH)) (ManifoldTotalSpace (G × H) (FiberProd P Q)) (EG × EH) 1 :=
  SmoothForm.mapCoeff (ContinuousLinearMap.inl ℝ EG EH)
      (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A) +
    SmoothForm.mapCoeff (ContinuousLinearMap.inr ℝ EG EH)
      (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A')

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  (A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1)

/-- The value of the product of one-forms on a tangent vector `v` of the fibre product is
`(A (d pr₁ v), A' (d pr₂ v))`. -/
theorem prodForm_apply (z : ManifoldTotalSpace (G × H) (FiberProd P Q))
    (v : TangentSpace (IB.prod (IG.prod IH)) z) :
    (prodForm A A').val z ![v] =
      ((SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A).val z ![v],
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A').val z ![v]) := by
  rw [prodForm, Submodule.coe_add, Pi.add_apply, add_apply,
    SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    RoughForm.mapCoeff_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add]

/-- The `𝔤`-component of the product of one-forms is the pullback `pr₁^* A`. -/
@[simp]
theorem mapCoeff_fst_prodForm :
    SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH) (prodForm A A') =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A :=
  SmoothBundleForm.ext_eval₁ fun z v ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, prodForm_apply,
      ContinuousLinearMap.coe_fst']

/-- The `𝔥`-component of the product of one-forms is the pullback `pr₂^* A'`. -/
@[simp]
theorem mapCoeff_snd_prodForm :
    SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH) (prodForm A A') =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A' :=
  SmoothBundleForm.ext_eval₁ fun z v ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, prodForm_apply,
      ContinuousLinearMap.coe_snd']

/-- **Coefficient maps of a product of one-forms.** If a linear map `N` on `𝔤 × 𝔥` is
`N (ξ, η) = N₁ ξ + N₂ η`, then applying it to the values of `(pr₁^* A, pr₂^* A')` gives
`pr₁^* (N₁ A) + pr₂^* (N₂ A')`. -/
theorem mapCoeff_prodForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : EG × EH →L[ℝ] V} {N₁ : EG →L[ℝ] V} {N₂ : EH →L[ℝ] V}
    (hN : ∀ ξ η, N (ξ, η) = N₁ ξ + N₂ η) :
    SmoothForm.mapCoeff N (prodForm A A') =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst (SmoothForm.mapCoeff N₁ A) +
        SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd (SmoothForm.mapCoeff N₂ A') := by
  refine SmoothBundleForm.ext_eval₁ fun z v ↦ ?_
  rw [SmoothForm.mpullback_mapCoeff, SmoothForm.mpullback_mapCoeff, Submodule.coe_add,
    Pi.add_apply, add_apply]
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rw [prodForm_apply, hN]

/-- Adding a one-form `C` to the first factor adds its pullback `pr₁^* C`, placed in the first
coordinate, to the product of one-forms. -/
theorem prodForm_add_left (C : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    prodForm (A + C) A' = prodForm A A' +
      SmoothForm.mapCoeff (ContinuousLinearMap.inl ℝ EG EH)
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst C) := by
  rw [prodForm, prodForm, map_add, map_add, add_right_comm]

/-- Adding a one-form `C` to the second factor adds its pullback `pr₂^* C`, placed in the second
coordinate, to the product of one-forms. -/
theorem prodForm_add_right (C : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1) :
    prodForm A (A' + C) = prodForm A A' +
      SmoothForm.mapCoeff (ContinuousLinearMap.inr ℝ EG EH)
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd C) := by
  rw [prodForm, prodForm, map_add, map_add, add_assoc]

/-- **The product of one-forms is determined by its components.** A `𝔤 × 𝔥`-valued one-form on
the fibre product is the product of `A` and `A'` exactly when its two components are the pullbacks
`pr₁^* A` and `pr₂^* A'`. -/
theorem eq_prodForm_iff
    {C : SmoothForm (IB.prod (IG.prod IH)) (ManifoldTotalSpace (G × H) (FiberProd P Q))
      (EG × EH) 1} :
    C = prodForm A A' ↔
      SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH) C =
          SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst A ∧
        SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH) C =
          SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd A' := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨mapCoeff_fst_prodForm A A', mapCoeff_snd_prodForm A A'⟩
  · refine Subtype.ext <| funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [show v = ![v 0] from (FinVec.etaExpand_eq v).symm, prodForm_apply, ← h₁, ← h₂]
    simp [RoughForm.mapCoeff_apply]

/-- **The `𝔤`-component of the curvature of a product.** If the bracket `βprod` on `𝔤 × 𝔥` has
first component the bracket `β` of `𝔤` on first components, then the `𝔤`-component of the
curvature `F_{(A, A')}` is the pullback `pr₁^* F_A` of the curvature of `A`. -/
theorem mapCoeff_fst_gaugeCurvature_prodForm {β : EG →L[ℝ] EG →L[ℝ] EG}
    {βprod : EG × EH →L[ℝ] EG × EH →L[ℝ] EG × EH} (hβ : ∀ a b, (βprod a b).1 = β a.1 b.1) :
    SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH)
        (gaugeCurvature βprod (prodForm A A')) =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst (gaugeCurvature β A) := by
  rw [mapCoeff_gaugeCurvature βprod β _ hβ, mapCoeff_fst_prodForm,
    mpullback_gaugeCurvature]

/-- **The `𝔥`-component of the curvature of a product.** If the bracket `βprod` on `𝔤 × 𝔥` has
second component the bracket `β'` of `𝔥` on second components, then the `𝔥`-component of the
curvature `F_{(A, A')}` is the pullback `pr₂^* F_A'` of the curvature of `A'`. -/
theorem mapCoeff_snd_gaugeCurvature_prodForm {β' : EH →L[ℝ] EH →L[ℝ] EH}
    {βprod : EG × EH →L[ℝ] EG × EH →L[ℝ] EG × EH} (hβ : ∀ a b, (βprod a b).2 = β' a.2 b.2) :
    SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH)
        (gaugeCurvature βprod (prodForm A A')) =
      SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd (gaugeCurvature β' A') := by
  rw [mapCoeff_gaugeCurvature βprod β' _ hβ, mapCoeff_snd_prodForm,
    mpullback_gaugeCurvature]

end FiberProd

namespace IsConnectionForm

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}

/-- **Connection forms on fibre products.** For connection forms `A` on the principal `G`-bundle
`P` and `A'` on the principal `H`-bundle `Q`, the product `(pr₁^* A, pr₂^* A')` is a connection
form on the principal `(G × H)`-bundle `P ×_B Q`. -/
theorem prodForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    IsConnectionForm (FiberProd.prodForm A A') where
  apply_rightFundamentalVectorField z ζ := by
    rw [FiberProd.prodForm_apply,
      hA.mpullback_apply_rightFundamentalVectorField (MonoidHom.fst G H) _
        FiberProd.fiberwiseMap_fst_op_smul mdifferentiableAt_fst,
      hA'.mpullback_apply_rightFundamentalVectorField (MonoidHom.snd G H) _
        FiberProd.fiberwiseMap_snd_op_smul mdifferentiableAt_snd,
      MonoidHom.groupLieAlgebraMap_fst, MonoidHom.groupLieAlgebraMap_snd]
    -- `GroupLieAlgebra (IG.prod IH) (G × H)` is `GroupLieAlgebra IG G × GroupLieAlgebra IH H` by
    -- definition, so `ContinuousLinearMap.fst` and `snd` applied to `ζ` are `ζ.1` and `ζ.2`.
    exact Prod.mk.eta
  apply_mfderiv_op_smul g z v := by
    rw [FiberProd.prodForm_apply, FiberProd.prodForm_apply,
      hA.mpullback_apply_mfderiv_op_smul (MonoidHom.fst G H) _
        FiberProd.fiberwiseMap_fst_op_smul,
      hA'.mpullback_apply_mfderiv_op_smul (MonoidHom.snd G H) _
        FiberProd.fiberwiseMap_snd_op_smul,
      Lie.adjointContinuousLinearMap_prod, MonoidHom.coe_fst, MonoidHom.coe_snd]
    -- `prodMap` acts componentwise by definition. Mathlib's `coe_prodMap'` cannot be rewritten
    -- here: the values of the forms lie in the coefficient spaces `EG` and `EH`, which are
    -- `GroupLieAlgebra IG G` and `GroupLieAlgebra IH H` only by definition.
    rfl

end IsConnectionForm

end TauCeti.PrincipalBundle
