/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Prod

/-!
# The product connection on a fibre product of principal bundles

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle over the same base
`B`. Their fibre product `P ×_B Q` (`TauCeti.PrincipalBundle.FiberProd P Q`) is a smooth principal
`(G × H)`-bundle, whose total space projects onto those of `P` and `Q`
(`TauCeti.PrincipalBundle.FiberProd.totalSpaceFst`,
`TauCeti.PrincipalBundle.FiberProd.totalSpaceSnd`).
These projections are smooth and equivariant along the projections `G × H → G` and `G × H → H`.

The Lie algebra of `G × H` is `𝔤 × 𝔥`. For connection forms `A` on `P` and `A'` on `Q`, the
**product connection form** (`TauCeti.PrincipalBundle.FiberProd.connectionForm A A'`) is

`A ⊕ A' = (pr₁^* A, pr₂^* A')`,

the `𝔤 × 𝔥`-valued one-form whose components are the pullbacks of `A` and `A'`. It is a connection
form (`TauCeti.PrincipalBundle.IsConnectionForm.fiberProd`): on the fundamental vector field of
`(ξ, η)` the two pullbacks take the values `ξ` and `η`, because each projection carries it to the
fundamental vector field of the corresponding component; and the adjoint action of `G × H` is the
product of the adjoint actions of `G` and `H` (`TauCeti.Lie.adjointContinuousLinearMap_prod`), so
the equivariance of the two components is the equivariance of the pair.

The product connection form is the only one-form on `P ×_B Q` compatible with both `A` and `A'`,
in the sense that its two components are the pullbacks of `A` and `A'`
(`TauCeti.PrincipalBundle.FiberProd.eq_connectionForm_iff`). For the bracket of `𝔤 × 𝔥`, taken
componentwise, its curvature `F = d(A ⊕ A') + ½ [(A ⊕ A') ∧ (A ⊕ A')]` is the pair
`(pr₁^* F_A, pr₂^* F_A')` of the pulled-back curvatures
(`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_gaugeCurvature_connectionForm`,
`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_gaugeCurvature_connectionForm`), since the
curvature commutes with pullbacks and with coefficient maps preserving brackets.

This is the connection of the fibre product of the frame bundle of a Riemannian manifold with the
circle bundle of a Hermitian line `L`. A `Spinᶜ` structure on the manifold covers that fibre product
along the double cover `Spinᶜ(n) → SO(n) × U(1)`, which has invertible differential, so the product
of the Levi-Civita connection and a unitary connection on `L` lifts to the `Spinᶜ` structure
(`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`): this lift induces the `Spinᶜ`
connection on the spinor bundle compatible with both connections.

## Main definitions

* `TauCeti.PrincipalBundle.FiberProd.totalSpaceFst`,
  `TauCeti.PrincipalBundle.FiberProd.totalSpaceSnd`: the projections of the total space of the
  fibre product onto those of the factors.
* `TauCeti.PrincipalBundle.FiberProd.connectionForm`: the product `(pr₁^* A, pr₂^* A')` of two
  one-forms.

## Main results

* `TauCeti.PrincipalBundle.FiberProd.contMDiff_totalSpaceFst`,
  `TauCeti.PrincipalBundle.FiberProd.totalSpaceFst_op_smul`: the first projection is smooth and
  equivariant along `G × H → G`; similarly for the second.
* `TauCeti.PrincipalBundle.IsConnectionForm.fiberProd`: the product of two connection forms is a
  connection form.
* `TauCeti.PrincipalBundle.FiberProd.eq_connectionForm_iff`: a one-form on the fibre product is the
  product connection form exactly when its components are the pullbacks of `A` and `A'`.
* `TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_gaugeCurvature_connectionForm`,
  `TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_gaugeCurvature_connectionForm`: the components of
  the curvature of the product connection are the pullbacks of the curvatures of `A` and `A'`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D (`Spinᶜ` connections from a connection on the determinant line).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold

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

namespace FiberProd

/-! ### The projections onto the factors -/

variable (G H P Q) in
/-- The projection of the total space of the fibre product `P ×_B Q` onto the total space of
`P`, `(b, (p, q)) ↦ (b, p)`. -/
def totalSpaceFst (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) : ManifoldTotalSpace G P :=
  ManifoldTotalSpace.homeomorph G P
    ⟨((ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).symm z).proj,
      ((ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).symm z).snd.fst⟩

variable (G H P Q) in
/-- The projection of the total space of the fibre product `P ×_B Q` onto the total space of
`Q`, `(b, (p, q)) ↦ (b, q)`. -/
def totalSpaceSnd (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) : ManifoldTotalSpace H Q :=
  ManifoldTotalSpace.homeomorph H Q
    ⟨((ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).symm z).proj,
      ((ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).symm z).snd.snd⟩

omit [TopologicalSpace B] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] in
/-- The first projection sends the point `(b, (p, q))` of the fibre product to `(b, p)`. -/
@[simp]
theorem totalSpaceFst_homeomorph (z : TotalSpace (G × H) (FiberProd P Q)) :
    totalSpaceFst G H P Q (ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) z) =
      ManifoldTotalSpace.homeomorph G P ⟨z.proj, z.snd.fst⟩ := by
  rw [totalSpaceFst, Homeomorph.symm_apply_apply]

omit [TopologicalSpace B] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] in
/-- The second projection sends the point `(b, (p, q))` of the fibre product to `(b, q)`. -/
@[simp]
theorem totalSpaceSnd_homeomorph (z : TotalSpace (G × H) (FiberProd P Q)) :
    totalSpaceSnd G H P Q (ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) z) =
      ManifoldTotalSpace.homeomorph H Q ⟨z.proj, z.snd.snd⟩ := by
  rw [totalSpaceSnd, Homeomorph.symm_apply_apply]

/-- The projection of the fibre product onto the total space of `P` is smooth. -/
theorem contMDiff_totalSpaceFst :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IG) ∞ (totalSpaceFst G H P Q) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  Bundle.Prod.contMDiff_totalSpaceMk_fst (P := P) (Q := Q)

/-- The projection of the fibre product onto the total space of `Q` is smooth. -/
theorem contMDiff_totalSpaceSnd :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IH) ∞ (totalSpaceSnd G H P Q) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  Bundle.Prod.contMDiff_totalSpaceMk_snd (P := P) (Q := Q)

section Action

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Hᵐᵒᵖ (Q b)]

omit [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] in
/-- The first projection is equivariant along the projection `G × H → G`. -/
@[simp]
theorem totalSpaceFst_op_smul (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
    totalSpaceFst G H P Q (op g • z) = op g.1 • totalSpaceFst G H P Q z := by
  rw [totalSpaceFst, totalSpaceFst, ManifoldTotalSpace.smul_homeomorph,
    ManifoldTotalSpace.homeomorph_symm_smul]
  simp only [fst_smul, unop_op]

omit [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] in
/-- The second projection is equivariant along the projection `G × H → H`. -/
@[simp]
theorem totalSpaceSnd_op_smul (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
    totalSpaceSnd G H P Q (op g • z) = op g.2 • totalSpaceSnd G H P Q z := by
  rw [totalSpaceSnd, totalSpaceSnd, ManifoldTotalSpace.smul_homeomorph,
    ManifoldTotalSpace.homeomorph_symm_smul]
  simp only [snd_smul, unop_op]

end Action

/-! ### The product connection form -/

variable [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IH ∞ H]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ H Q IB IH]

/-- The **product** of a `𝔤`-valued one-form `A` on the total space of `P` and an `𝔥`-valued
one-form `A'` on the total space of `Q`: the `𝔤 × 𝔥`-valued one-form `(pr₁^* A, pr₂^* A')` on the
total space of the fibre product `P ×_B Q`. For connection forms it is a connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.fiberProd`). -/
def connectionForm (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1) :
    SmoothForm (IB.prod (IG.prod IH)) (ManifoldTotalSpace (G × H) (FiberProd P Q)) (EG × EH) 1 :=
  SmoothForm.mapCoeff (ContinuousLinearMap.inl ℝ EG EH)
      (SmoothForm.mpullback (totalSpaceFst G H P Q) contMDiff_totalSpaceFst A) +
    SmoothForm.mapCoeff (ContinuousLinearMap.inr ℝ EG EH)
      (SmoothForm.mpullback (totalSpaceSnd G H P Q) contMDiff_totalSpaceSnd A')

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}

/-- The product connection form evaluated on a tangent vector `v` of the fibre product: the pair of
the values on `v` of the pullbacks of `A` and `A'` along the two projections, that is of the values
of `A` and `A'` on the images of `v` (`TauCeti.SmoothForm.mpullback_apply_one`). -/
@[simp]
theorem connectionForm_apply (z : ManifoldTotalSpace (G × H) (FiberProd P Q))
    (v : TangentSpace (IB.prod (IG.prod IH)) z) :
    (connectionForm A A').val z ![v] =
      ((SmoothForm.mpullback (totalSpaceFst G H P Q) contMDiff_totalSpaceFst A).val z ![v],
        (SmoothForm.mpullback (totalSpaceSnd G H P Q) contMDiff_totalSpaceSnd A').val z ![v]) := by
  rw [connectionForm, Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    RoughForm.mapCoeff_apply]
  simp

/-- The first component of the product connection form is the pullback of `A` along the first
projection. -/
@[simp]
theorem mapCoeff_fst_connectionForm :
    SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH) (connectionForm A A') =
      SmoothForm.mpullback (totalSpaceFst G H P Q) contMDiff_totalSpaceFst A :=
  Subtype.ext <| funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, connectionForm_apply,
      ContinuousLinearMap.coe_fst']

/-- The second component of the product connection form is the pullback of `A'` along the second
projection. -/
@[simp]
theorem mapCoeff_snd_connectionForm :
    SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH) (connectionForm A A') =
      SmoothForm.mpullback (totalSpaceSnd G H P Q) contMDiff_totalSpaceSnd A' :=
  Subtype.ext <| funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, connectionForm_apply,
      ContinuousLinearMap.coe_snd']

/-- **The product connection form is determined by its components.** A `𝔤 × 𝔥`-valued one-form on
the fibre product is the product connection form of `A` and `A'` exactly when its two components
are the pullbacks of `A` and `A'` along the two projections. -/
theorem eq_connectionForm_iff
    {C : SmoothForm (IB.prod (IG.prod IH)) (ManifoldTotalSpace (G × H) (FiberProd P Q))
      (EG × EH) 1} :
    C = connectionForm A A' ↔
      SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH) C =
          SmoothForm.mpullback (totalSpaceFst G H P Q) contMDiff_totalSpaceFst A ∧
        SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH) C =
          SmoothForm.mpullback (totalSpaceSnd G H P Q) contMDiff_totalSpaceSnd A' := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨mapCoeff_fst_connectionForm, mapCoeff_snd_connectionForm⟩
  · refine Subtype.ext <| funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, connectionForm_apply, ← h₁, ← h₂]
    simp [RoughForm.mapCoeff_apply]

/-- **The curvature of the product connection, first component.** For a bracket `β` on `𝔤 × 𝔥`
whose first component is a bracket `β₁` on `𝔤` evaluated on the first components, the first
component of the curvature of `(pr₁^* A, pr₂^* A')` is the pullback of the curvature of `A`. -/
theorem mapCoeff_fst_gaugeCurvature_connectionForm {β : (EG × EH) →L[ℝ] (EG × EH) →L[ℝ] EG × EH}
    {β₁ : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b, (β a b).1 = β₁ a.1 b.1) :
    SmoothForm.mapCoeff (ContinuousLinearMap.fst ℝ EG EH) (gaugeCurvature β (connectionForm A A')) =
      SmoothForm.mpullback (totalSpaceFst G H P Q) contMDiff_totalSpaceFst
        (gaugeCurvature β₁ A) := by
  rw [mapCoeff_gaugeCurvature β β₁ _ hβ, mapCoeff_fst_connectionForm, mpullback_gaugeCurvature]

/-- **The curvature of the product connection, second component.** For a bracket `β` on `𝔤 × 𝔥`
whose second component is a bracket `β₂` on `𝔥` evaluated on the second components, the second
component of the curvature of `(pr₁^* A, pr₂^* A')` is the pullback of the curvature of `A'`. -/
theorem mapCoeff_snd_gaugeCurvature_connectionForm {β : (EG × EH) →L[ℝ] (EG × EH) →L[ℝ] EG × EH}
    {β₂ : EH →L[ℝ] EH →L[ℝ] EH} (hβ : ∀ a b, (β a b).2 = β₂ a.2 b.2) :
    SmoothForm.mapCoeff (ContinuousLinearMap.snd ℝ EG EH) (gaugeCurvature β (connectionForm A A')) =
      SmoothForm.mpullback (totalSpaceSnd G H P Q) contMDiff_totalSpaceSnd
        (gaugeCurvature β₂ A') := by
  rw [mapCoeff_gaugeCurvature β β₂ _ hβ, mapCoeff_snd_connectionForm, mpullback_gaugeCurvature]

end FiberProd

namespace IsConnectionForm

open FiberProd

variable [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IH ∞ H]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ H Q IB IH]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle G P]
  [PrincipalBundle H Q]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}

/-- **The product connection on a fibre product of principal bundles.** For connection forms `A`
on a principal `G`-bundle `P` and `A'` on a principal `H`-bundle `Q` over the same base, the
product `(pr₁^* A, pr₂^* A')` is a connection form on the fibre product `P ×_B Q`, a principal
`(G × H)`-bundle. -/
theorem fiberProd (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    IsConnectionForm (connectionForm A A') := by
  -- The projections are equivariant along the homomorphisms `G × H → G` and `G × H → H`, which
  -- are differentiable at the identity, with differentials the linear projections.
  have hfst (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
      totalSpaceFst G H P Q (op g • z) = op (MonoidHom.fst G H g) • totalSpaceFst G H P Q z := by
    rw [totalSpaceFst_op_smul, MonoidHom.coe_fst]
  have hsnd (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
      totalSpaceSnd G H P Q (op g • z) = op (MonoidHom.snd G H g) • totalSpaceSnd G H P Q z := by
    rw [totalSpaceSnd_op_smul, MonoidHom.coe_snd]
  have h₁ : MDifferentiableAt (IG.prod IH) IG (MonoidHom.fst G H) 1 := by
    rw [MonoidHom.coe_fst]
    exact mdifferentiableAt_fst
  have h₂ : MDifferentiableAt (IG.prod IH) IH (MonoidHom.snd G H) 1 := by
    rw [MonoidHom.coe_snd]
    exact mdifferentiableAt_snd
  refine ⟨fun z ξ ↦ ?_, fun g z v ↦ ?_⟩
  · rw [connectionForm_apply,
      hA.mpullback_apply_rightFundamentalVectorField _ contMDiff_totalSpaceFst hfst h₁,
      hA'.mpullback_apply_rightFundamentalVectorField _ contMDiff_totalSpaceSnd hsnd h₂,
      MonoidHom.groupLieAlgebraMap_fst, MonoidHom.groupLieAlgebraMap_snd]
    -- The Lie algebra `GroupLieAlgebra (IG.prod IH) (G × H)` is the product `EG × EH` of the model
    -- spaces by definition, and `(ξ.1, ξ.2) = ξ` there; `simp` does not see through that
    -- identification of types.
    rfl
  · rw [connectionForm_apply, connectionForm_apply,
      hA.mpullback_apply_mfderiv_op_smul _ contMDiff_totalSpaceFst hfst,
      hA'.mpullback_apply_mfderiv_op_smul _ contMDiff_totalSpaceSnd hsnd,
      ← Prod.mk.eta (p := g⁻¹), Lie.adjointContinuousLinearMap_prod]
    -- As above, the pair of the two adjoint actions acts on the Lie algebra `EG × EH` of `G × H`
    -- componentwise by definition of `ContinuousLinearMap.prodMap`.
    rfl

end IsConnectionForm

end TauCeti.PrincipalBundle
