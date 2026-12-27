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

Conversely, fibrewise maps `φ : R → P` and `ψ : R → Q` from a third bundle `R` combine to the map
`r ↦ (φ r, ψ r)` into the fibre product, which is smooth exactly when `φ` and `ψ` are
(`TauCeti.PrincipalBundle.FiberProd.contMDiff_fiberwiseMap_mk_iff`), and equivariant along
`(ρ, χ) : K →* G × H` when `φ` is equivariant along `ρ` and `ψ` along `χ`
(`TauCeti.PrincipalBundle.FiberProd.fiberwiseMap_mk_op_smul`).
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

section Pair

variable {K EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace 𝕜 EK] [TopologicalSpace HK]
  {IK : ModelWithCorners 𝕜 EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R] {φ : ∀ b, R b → P b} {ψ : ∀ b, R b → Q b}

/-- **Smooth maps into the fibre product.** For fibrewise maps `φ : R → P` and `ψ : R → Q` over
the identity of the base, `r ↦ (φ r, ψ r)` is smooth on total spaces exactly when `φ` and `ψ`
are. -/
theorem contMDiff_fiberwiseMap_mk_iff :
    ContMDiff (IB.prod IK) (IB.prod (IG.prod IH)) n
        (fiberwiseMap (F := K) (F' := G × H) fun b (r : R b) ↦ mk (φ b r) (ψ b r)) ↔
      ContMDiff (IB.prod IK) (IB.prod IG) n (fiberwiseMap (F := K) (F' := G) φ) ∧
        ContMDiff (IB.prod IK) (IB.prod IH) n (fiberwiseMap (F := K) (F' := H) ψ) := by
  let : ∀ b, Zero (P b) := zeroFromOne (G := G)
  let : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  simp only [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Bundle.Prod.contMDiff_iff (P := P) (Q := Q)

/-- Pairing two total-space families over the same base, `x ↦ p x` in `P` and `x ↦ q x` in `Q`,
each differentiable at a point, is differentiable there, as a family in the fibre product. -/
theorem _root_.MDifferentiableAt.totalSpaceMk_fiberProdMk [ContMDiffFiberBundle 1 G P IB IG]
    [ContMDiffFiberBundle 1 H Q IB IH] {M EM HM : Type*} [NormedAddCommGroup EM]
    [NormedSpace 𝕜 EM] [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] {g : M → B} {p : ∀ x, P (g x)} {q : ∀ x, Q (g x)} {x₀ : M}
    (hp : MDifferentiableAt IM (IB.prod IG)
      (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨g x, p x⟩) x₀)
    (hq : MDifferentiableAt IM (IB.prod IH)
      (fun x ↦ ManifoldTotalSpace.homeomorph H Q ⟨g x, q x⟩) x₀) :
    MDifferentiableAt IM (IB.prod (IG.prod IH))
      (fun x ↦ ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) ⟨g x, mk (p x) (q x)⟩) x₀ := by
  -- The base point and the fibre coordinates in the preferred trivializations at `g x₀` are
  -- differentiable at `x₀`.
  have hg : MDifferentiableAt IM IB g x₀ :=
    ((ManifoldTotalSpace.mdifferentiableAt_proj _).comp x₀ hp).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp)
  have hcP := ManifoldTotalSpace.mdifferentiableAt_trivializationAt_snd hp
  have hcQ := ManifoldTotalSpace.mdifferentiableAt_trivializationAt_snd hq
  -- The pair is the `C¹` inverse of the preferred trivialization of the fibre product at `g x₀`
  -- applied to these coordinates.
  set e := trivializationAt (G × H) (FiberProd P Q) (g x₀)
  have hx₀ : g x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hsymm := ((ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := 1) (IB := IB)
    (IF := IG.prod IH) e).contMDiffAt (e.open_target.mem_nhds (e.mem_target
      (x := (g x₀, (trivializationAt G P (g x₀) ⟨g x₀, p x₀⟩).2,
        (trivializationAt H Q (g x₀) ⟨g x₀, q x₀⟩).2)).2 hx₀))).mdifferentiableAt one_ne_zero
  refine (hsymm.comp x₀ (hg.prodMk (hcP.prodMk hcQ))).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with x hx
  exact congrArg (ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q))
    (e.symm_apply_mk_proj (x := ⟨g x, mk (p x) (q x)⟩) (e.mem_source.2 hx)).symm

end Pair

end TauCeti.PrincipalBundle.FiberProd

namespace TauCeti.PrincipalBundle.FiberProd

omit [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]

variable [Group G] [Group H] [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Hᵐᵒᵖ (Q b)]

/-- The projection `(p, q) ↦ p` is equivariant along the projection `G × H → G`:
`(p · g, q · h) ↦ p · g`. -/
theorem fiberwiseMap_fst_op_smul (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
    fiberwiseMap (F := G × H) (F' := G) (fun b (z : FiberProd P Q b) ↦ z.fst) (op g • z) =
      op g.1 • fiberwiseMap (F := G × H) (F' := G) (fun b (z : FiberProd P Q b) ↦ z.fst) z :=
  ManifoldTotalSpace.fiberwiseMap_smul (f := fun a : (G × H)ᵐᵒᵖ ↦ op (unop a).1)
    (fun _ _ _ ↦ fst_smul _ _) (op g) z

/-- The projection `(p, q) ↦ q` is equivariant along the projection `G × H → H`:
`(p · g, q · h) ↦ q · h`. -/
theorem fiberwiseMap_snd_op_smul (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
    fiberwiseMap (F := G × H) (F' := H) (fun b (z : FiberProd P Q b) ↦ z.snd) (op g • z) =
      op g.2 • fiberwiseMap (F := G × H) (F' := H) (fun b (z : FiberProd P Q b) ↦ z.snd) z :=
  ManifoldTotalSpace.fiberwiseMap_smul (f := fun a : (G × H)ᵐᵒᵖ ↦ op (unop a).2)
    (fun _ _ _ ↦ snd_smul _ _) (op g) z

/-- **Equivariance of a pair of maps into the fibre product.** If `φ : R → P` is equivariant along
`ρ : K →* G` and `ψ : R → Q` along `χ : K →* H`, then `r ↦ (φ r, ψ r)` is equivariant along
`(ρ, χ) : K →* G × H` on the charted total spaces. -/
theorem fiberwiseMap_mk_op_smul {K : Type*} [Group K] {R : B → Type*}
    [∀ b, MulAction Kᵐᵒᵖ (R b)] [TopologicalSpace (TotalSpace K R)] {ρ : K →* G} {χ : K →* H}
    {φ : ∀ b, R b → P b} {ψ : ∀ b, R b → Q b}
    (hφ : ∀ b (r : R b) (k : K), φ b (op k • r) = op (ρ k) • φ b r)
    (hψ : ∀ b (r : R b) (k : K), ψ b (op k • r) = op (χ k) • ψ b r) (k : K)
    (x : ManifoldTotalSpace K R) :
    fiberwiseMap (F := K) (F' := G × H) (fun b (r : R b) ↦ mk (φ b r) (ψ b r)) (op k • x) =
      op (ρ.prod χ k) •
        fiberwiseMap (F := K) (F' := G × H) (fun b (r : R b) ↦ mk (φ b r) (ψ b r)) x :=
  ManifoldTotalSpace.fiberwiseMap_smul (f := fun a : Kᵐᵒᵖ ↦ op (ρ.prod χ (unop a)))
    (fun _ _ a ↦ by
      induction a using MulOpposite.rec'
      simp only [hφ, hψ, unop_op, MonoidHom.prod_apply, op_smul_mk]) (op k) x

end TauCeti.PrincipalBundle.FiberProd
