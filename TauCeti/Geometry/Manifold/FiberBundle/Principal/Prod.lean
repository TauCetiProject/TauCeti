/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Geometry.Manifold.FiberBundle.Prod
public import TauCeti.Topology.FiberBundle.Principal.Prod

/-!
# Smooth fibre products of principal bundles

`TauCeti.PrincipalBundle.FiberProd.instContMDiffFiberBundle` specializes
`Bundle.Prod.instContMDiffFiberBundle` to the principal-bundle fibre product.

The total space of the fibre product `P ×_B Q` projects onto those of `P` and `Q`
(`TauCeti.PrincipalBundle.FiberProd.totalSpaceFst`,
`TauCeti.PrincipalBundle.FiberProd.totalSpaceSnd`). These projections are smooth
(`TauCeti.PrincipalBundle.FiberProd.contMDiff_totalSpaceFst`,
`TauCeti.PrincipalBundle.FiberProd.contMDiff_totalSpaceSnd`) and equivariant along the projections
`G × H → G` and `G × H → H` (`TauCeti.PrincipalBundle.FiberProd.totalSpaceFst_op_smul`,
`TauCeti.PrincipalBundle.FiberProd.totalSpaceSnd_op_smul`).
-/

public section

open Bundle MulOpposite
open scoped Manifold ContDiff

variable {𝕜 B G H : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB EG EH : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [NormedAddCommGroup EH] [NormedSpace 𝕜 EH]
  {HB HG HH : Type*} [TopologicalSpace HB] [TopologicalSpace HG] [TopologicalSpace HH]
  {IB : ModelWithCorners 𝕜 EB HB} {IG : ModelWithCorners 𝕜 EG HG}
  {IH : ModelWithCorners 𝕜 EH HH}
  [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace H] [ChartedSpace HH H]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]

namespace TauCeti.PrincipalBundle.FiberProd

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

omit [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] in
/-- The first projection sends the point `(b, (p, q))` of the fibre product to `(b, p)`. -/
@[simp]
theorem totalSpaceFst_homeomorph (z : TotalSpace (G × H) (FiberProd P Q)) :
    totalSpaceFst G H P Q (ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) z) =
      ManifoldTotalSpace.homeomorph G P ⟨z.proj, z.snd.fst⟩ := by
  rw [totalSpaceFst, Homeomorph.symm_apply_apply]

omit [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] in
/-- The second projection sends the point `(b, (p, q))` of the fibre product to `(b, q)`. -/
@[simp]
theorem totalSpaceSnd_homeomorph (z : TotalSpace (G × H) (FiberProd P Q)) :
    totalSpaceSnd G H P Q (ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) z) =
      ManifoldTotalSpace.homeomorph H Q ⟨z.proj, z.snd.snd⟩ := by
  rw [totalSpaceSnd, Homeomorph.symm_apply_apply]

section Action

variable [Group G] [Group H] [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Hᵐᵒᵖ (Q b)]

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

/-! ### Smoothness -/

variable [One G] [One H]

/-- The principal-bundle fibre product inherits the smooth atlas of the fibrewise product. -/
instance instContMDiffFiberBundle [ContMDiffFiberBundle n G P IB IG]
    [ContMDiffFiberBundle n H Q IB IH] :
    ContMDiffFiberBundle n (G × H) (FiberProd P Q) IB (IG.prod IH) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  inferInstanceAs (ContMDiffFiberBundle n (G × H) (P ×ᵇ Q) IB (IG.prod IH))

/-- The projection of the fibre product onto the total space of `P` is smooth. -/
theorem contMDiff_totalSpaceFst :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IG) n (totalSpaceFst G H P Q) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  Bundle.Prod.contMDiff_totalSpaceMk_fst (P := P) (Q := Q)

/-- The projection of the fibre product onto the total space of `Q` is smooth. -/
theorem contMDiff_totalSpaceSnd :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IH) n (totalSpaceSnd G H P Q) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  Bundle.Prod.contMDiff_totalSpaceMk_snd (P := P) (Q := Q)

end TauCeti.PrincipalBundle.FiberProd
