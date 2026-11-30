/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Topology.FiberBundle.Principal.Prod
public import TauCeti.Topology.FiberBundle.Prod

/-!
# Smooth fibre products of principal bundles

`Bundle.instContMDiffFiberBundle` gives a smooth product atlas using
`Trivialization.coordChange_prod`. It induces the smooth structure on
`TauCeti.PrincipalBundle.FiberProd`. The existing smooth projection and action are
`TauCeti.ManifoldTotalSpace.contMDiff_proj` and `TauCeti.PrincipalBundle.contMDiff_op_smul`.
The component criteria `contMDiffWithinAt_iff` and `contMDiff_iff` give the smooth
universal property `existsUnique_contMDiff_of_proj_eq`.

See D. Husemoller, *Fibre Bundles*, 3rd ed., Chapter 4, §4.
-/

public section

open Bundle Set TauCeti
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

/-- The product atlas of two `C^n` fibre bundles is `C^n`, for any off-domain values. -/
instance Bundle.instContMDiffFiberBundle [∀ b, Zero (P b)] [∀ b, Zero (Q b)]
    [ContMDiffFiberBundle n G P IB IG] [ContMDiffFiberBundle n H Q IB IH] :
    ContMDiffFiberBundle n (G × H) (P ×ᵇ Q) IB (IG.prod IH) := by
  constructor
  intro t t' ht ht'
  obtain ⟨e, d, he, hd, rfl⟩ := ht.out
  obtain ⟨e', d', he', hd', rfl⟩ := ht'.out
  let s : Set (B × (G × H)) := ((e.baseSet ∩ d.baseSet) ∩ (e'.baseSet ∩ d'.baseSet)) ×ˢ univ
  have hG : ContMDiffOn (IB.prod (IG.prod IH)) IG n
      (fun p : B × (G × H) ↦ e.coordChange e' p.1 p.2.1) s :=
    (ContMDiffFiberBundle.contMDiffOn_coordChange e e').comp
      ((contMDiff_fst.prodMk contMDiff_snd.fst).contMDiffOn)
      (fun _ h ↦ ⟨⟨h.1.1.1, h.1.2.1⟩, mem_univ _⟩)
  have hH : ContMDiffOn (IB.prod (IG.prod IH)) IH n
      (fun p : B × (G × H) ↦ d.coordChange d' p.1 p.2.2) s :=
    (ContMDiffFiberBundle.contMDiffOn_coordChange d d').comp
      ((contMDiff_fst.prodMk contMDiff_snd.snd).contMDiffOn)
      (fun _ h ↦ ⟨⟨h.1.1.2, h.1.2.2⟩, mem_univ _⟩)
  exact (hG.prodMk hH).congr fun p hp ↦
    Trivialization.coordChange_prod e e' d d' hp.1.1.1 hp.1.1.2 p.2

namespace TauCeti.PrincipalBundle.FiberProd

variable [One G] [One H]

/-- The principal-bundle fibre product inherits the smooth atlas of the fibrewise product. -/
instance instContMDiffFiberBundle [ContMDiffFiberBundle n G P IB IG]
    [ContMDiffFiberBundle n H Q IB IH] :
    ContMDiffFiberBundle n (G × H) (FiberProd P Q) IB (IG.prod IH) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  inferInstanceAs (ContMDiffFiberBundle n (G × H) (P ×ᵇ Q) IB (IG.prod IH))

variable {M EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]

open ManifoldTotalSpace
/-- A map is `C^n` within a set at a point into the fibre product exactly when both total-space
components are `C^n` there. This uses the charts through the fibre. -/
theorem contMDiffWithinAt_iff {f : M → TotalSpace (G × H) (FiberProd P Q)} {s : Set M} {x : M} :
    ContMDiffWithinAt IM (IB.prod (IG.prod IH)) n
        (fun y ↦ homeomorph (G × H) (FiberProd P Q) (f y)) s x ↔
      ContMDiffWithinAt IM (IB.prod IG) n
          (fun y ↦ homeomorph G P ⟨(f y).proj, (f y).snd.fst⟩) s x ∧
        ContMDiffWithinAt IM (IB.prod IH) n
          (fun y ↦ homeomorph H Q ⟨(f y).proj, (f y).snd.snd⟩) s x := by
  simp only [ManifoldTotalSpace.contMDiffWithinAt_iff]
  rw [contMDiffWithinAt_prod_iff]
  tauto

/-- A map into the fibre product is `C^n` exactly when both of its total-space components
are `C^n`. -/
theorem contMDiff_iff {f : M → TotalSpace (G × H) (FiberProd P Q)} :
    ContMDiff IM (IB.prod (IG.prod IH)) n
        (fun y ↦ homeomorph (G × H) (FiberProd P Q) (f y)) ↔
      ContMDiff IM (IB.prod IG) n (fun y ↦ homeomorph G P ⟨(f y).proj, (f y).snd.fst⟩) ∧
        ContMDiff IM (IB.prod IH) n (fun y ↦ homeomorph H Q ⟨(f y).proj, (f y).snd.snd⟩) := by
  simp only [← contMDiffOn_univ, ContMDiffOn, contMDiffWithinAt_iff, forall_and]

local notation "ProdSpace" => ManifoldTotalSpace (G × H) (FiberProd P Q)

local notation "fromProd" => Homeomorph.symm (homeomorph (G × H) (FiberProd P Q))

/-- The first total-space component of the fibre product is smooth. -/
theorem contMDiff_totalSpaceMk_fst :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IG) n
      (fun z : ProdSpace ↦ homeomorph G P ⟨(fromProd z).proj, (fromProd z).snd.fst⟩) :=
  ((contMDiff_iff (f := fromProd)).1
    ((contMDiff_id (I := IB.prod (IG.prod IH)) (M := ProdSpace)).congr
      (fun z ↦ (homeomorph (G × H) (FiberProd P Q)).apply_symm_apply z))).1

/-- The second total-space component of the fibre product is smooth. -/
theorem contMDiff_totalSpaceMk_snd :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IH) n
      (fun z : ProdSpace ↦ homeomorph H Q ⟨(fromProd z).proj, (fromProd z).snd.snd⟩) :=
  ((contMDiff_iff (f := fromProd)).1
    ((contMDiff_id (I := IB.prod (IG.prod IH)) (M := ProdSpace)).congr
      (fun z ↦ (homeomorph (G × H) (FiberProd P Q)).apply_symm_apply z))).2

variable {f : M → B} {p : ∀ x, P (f x)} {q : ∀ x, Q (f x)} {s : Set M} {x₀ : M}

/-- Pairing two smooth total-space families over the same base is smooth within a set. -/
theorem _root_.ContMDiffWithinAt.totalSpaceMk_fiberProdMk
    (hp : ContMDiffWithinAt IM (IB.prod IG) n (fun x ↦ homeomorph G P ⟨f x, p x⟩) s x₀)
    (hq : ContMDiffWithinAt IM (IB.prod IH) n (fun x ↦ homeomorph H Q ⟨f x, q x⟩) s x₀) :
    ContMDiffWithinAt IM (IB.prod (IG.prod IH)) n
      (fun x ↦ homeomorph (G × H) (FiberProd P Q) ⟨f x, mk (p x) (q x)⟩) s x₀ :=
  contMDiffWithinAt_iff.2 ⟨hp, hq⟩

/-- Pairing two smooth total-space families over the same base is smooth at a point. -/
theorem _root_.ContMDiffAt.totalSpaceMk_fiberProdMk
    (hp : ContMDiffAt IM (IB.prod IG) n (fun x ↦ homeomorph G P ⟨f x, p x⟩) x₀)
    (hq : ContMDiffAt IM (IB.prod IH) n (fun x ↦ homeomorph H Q ⟨f x, q x⟩) x₀) :
    ContMDiffAt IM (IB.prod (IG.prod IH)) n
      (fun x ↦ homeomorph (G × H) (FiberProd P Q) ⟨f x, mk (p x) (q x)⟩) x₀ :=
  ContMDiffWithinAt.totalSpaceMk_fiberProdMk hp hq

/-- Pairing two smooth total-space families over the same base is smooth on a set. -/
theorem _root_.ContMDiffOn.totalSpaceMk_fiberProdMk
    (hp : ContMDiffOn IM (IB.prod IG) n (fun x ↦ homeomorph G P ⟨f x, p x⟩) s)
    (hq : ContMDiffOn IM (IB.prod IH) n (fun x ↦ homeomorph H Q ⟨f x, q x⟩) s) :
    ContMDiffOn IM (IB.prod (IG.prod IH)) n
      (fun x ↦ homeomorph (G × H) (FiberProd P Q) ⟨f x, mk (p x) (q x)⟩) s :=
  fun x hx ↦ (hp x hx).totalSpaceMk_fiberProdMk (hq x hx)

/-- Pairing two smooth total-space families over the same base is smooth. -/
theorem _root_.ContMDiff.totalSpaceMk_fiberProdMk
    (hp : ContMDiff IM (IB.prod IG) n (fun x ↦ homeomorph G P ⟨f x, p x⟩))
    (hq : ContMDiff IM (IB.prod IH) n (fun x ↦ homeomorph H Q ⟨f x, q x⟩)) :
    ContMDiff IM (IB.prod (IG.prod IH)) n
      (fun x ↦ homeomorph (G × H) (FiberProd P Q) ⟨f x, mk (p x) (q x)⟩) :=
  contMDiff_iff.2 ⟨hp, hq⟩

/-- Two `C^n` maps with the same base projection have a unique `C^n` lift to `FiberProd`
whose components are the given maps. -/
theorem existsUnique_contMDiff_of_proj_eq {f : M → TotalSpace G P} {g : M → TotalSpace H Q}
    (hfg : ∀ x, (f x).proj = (g x).proj)
    (hf : ContMDiff IM (IB.prod IG) n (fun x ↦ homeomorph G P (f x)))
    (hg : ContMDiff IM (IB.prod IH) n (fun x ↦ homeomorph H Q (g x))) :
    ∃! u : M → TotalSpace (G × H) (FiberProd P Q),
      ContMDiff IM (IB.prod (IG.prod IH)) n
          (fun x ↦ homeomorph (G × H) (FiberProd P Q) (u x)) ∧
        (fun x ↦ (⟨(u x).proj, (u x).snd.fst⟩ : TotalSpace G P)) = f ∧
        (fun x ↦ (⟨(u x).proj, (u x).snd.snd⟩ : TotalSpace H Q)) = g := by
  let u : M → TotalSpace (G × H) (FiberProd P Q) := fun x ↦
    ⟨(f x).proj, mk (f x).snd (cast (congrArg Q (hfg x).symm) (g x).snd)⟩
  have hl : (fun x ↦ (⟨(u x).proj, (u x).snd.fst⟩ : TotalSpace G P)) = f := by
    funext x
    exact TotalSpace.eta (f x)
  have hr : (fun x ↦ (⟨(u x).proj, (u x).snd.snd⟩ : TotalSpace H Q)) = g := by
    funext x
    exact (TotalSpace.mk_cast (hfg x).symm (g x).snd).trans (TotalSpace.eta (g x))
  refine ⟨u, ⟨contMDiff_iff.2 ⟨?_, ?_⟩, hl, hr⟩, ?_⟩
  · rwa [congrArg (fun k x ↦ homeomorph G P (k x)) hl]
  · rwa [congrArg (fun k x ↦ homeomorph H Q (k x)) hr]
  · intro v hv
    funext x
    exact FiberBundle.Prod.isEmbedding_diag.injective
      (Prod.ext (congrFun (hv.2.1.trans hl.symm) x) (congrFun (hv.2.2.trans hr.symm) x))

end TauCeti.PrincipalBundle.FiberProd
