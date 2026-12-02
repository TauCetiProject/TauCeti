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

The two projections `(p, q) ↦ p` and `(p, q) ↦ q` from the total space of the fibre product to
those of the factors are smooth (`TauCeti.PrincipalBundle.FiberProd.contMDiff_fiberwiseMap_fst`,
`TauCeti.PrincipalBundle.FiberProd.contMDiff_fiberwiseMap_snd`), and they are equivariant along
the projections of `G × H` onto its factors
(`TauCeti.PrincipalBundle.FiberProd.fiberwiseMap_fst_op_smul`,
`TauCeti.PrincipalBundle.FiberProd.fiberwiseMap_snd_op_smul`).
-/

public section

open Bundle MulOpposite
open scoped Manifold ContDiff
open TauCeti.ManifoldTotalSpace (fiberwiseMap)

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

variable [One G] [One H]

/-- The principal-bundle fibre product inherits the smooth atlas of the fibrewise product. -/
instance instContMDiffFiberBundle [ContMDiffFiberBundle n G P IB IG]
    [ContMDiffFiberBundle n H Q IB IH] :
    ContMDiffFiberBundle n (G × H) (FiberProd P Q) IB (IG.prod IH) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  inferInstanceAs (ContMDiffFiberBundle n (G × H) (P ×ᵇ Q) IB (IG.prod IH))

/-- The projection `(p, q) ↦ p` from the total space of the fibre product to that of `P` is
smooth. -/
theorem contMDiff_fiberwiseMap_fst :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IG) n
      (fiberwiseMap (F := G × H) (F' := G) fun b (z : FiberProd P Q b) ↦ z.fst) := by
  let : ∀ b, Zero (P b) := zeroFromOne (G := G)
  let : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  rw [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Bundle.Prod.contMDiff_totalSpaceMk_fst (P := P) (Q := Q)

/-- The projection `(p, q) ↦ q` from the total space of the fibre product to that of `Q` is
smooth. -/
theorem contMDiff_fiberwiseMap_snd :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IH) n
      (fiberwiseMap (F := G × H) (F' := H) fun b (z : FiberProd P Q b) ↦ z.snd) := by
  let : ∀ b, Zero (P b) := zeroFromOne (G := G)
  let : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  rw [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Bundle.Prod.contMDiff_totalSpaceMk_snd (P := P) (Q := Q)

end TauCeti.PrincipalBundle.FiberProd

namespace TauCeti.PrincipalBundle.FiberProd

omit [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]

variable [Group G] [Group H] [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Hᵐᵒᵖ (Q b)]

/-- The projection `(p, q) ↦ p` is equivariant along the projection `G × H → G`:
`(p · g, q · h) ↦ p · g`. -/
theorem fiberwiseMap_fst_op_smul (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
    fiberwiseMap (F := G × H) (F' := G) (fun b (z : FiberProd P Q b) ↦ z.fst) (op g • z) =
      op g.1 • fiberwiseMap (F := G × H) (F' := G) (fun b (z : FiberProd P Q b) ↦ z.fst) z := by
  obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).surjective z
  simp only [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.fiberwiseMap_homeomorph,
    fst_smul, unop_op]

/-- The projection `(p, q) ↦ q` is equivariant along the projection `G × H → H`:
`(p · g, q · h) ↦ q · h`. -/
theorem fiberwiseMap_snd_op_smul (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
    fiberwiseMap (F := G × H) (F' := H) (fun b (z : FiberProd P Q b) ↦ z.snd) (op g • z) =
      op g.2 • fiberwiseMap (F := G × H) (F' := H) (fun b (z : FiberProd P Q b) ↦ z.snd) z := by
  obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).surjective z
  simp only [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.fiberwiseMap_homeomorph,
    snd_smul, unop_op]

end TauCeti.PrincipalBundle.FiberProd
