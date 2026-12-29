/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Topology.FiberBundle.Prod

/-!
# Smooth fibrewise products of bundles

`Bundle.Prod.instContMDiffFiberBundle` constructs the smooth product atlas using
`Trivialization.coordChange_prod`. The component criteria `Bundle.Prod.contMDiffWithinAt_iff`
and `Bundle.Prod.contMDiff_iff` give the smooth lifting property
`Bundle.Prod.existsUnique_contMDiff_of_proj_eq`. Pairing two families differentiable at a point
gives a family differentiable there (`MDifferentiableAt.totalSpaceMk_prodMk`).

See D. Husemoller, *Fibre Bundles*, 3rd ed., Chapter 4, §4.
-/

public section

open Bundle Set TauCeti
open scoped Manifold ContDiff

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {EF₁ HF₁ : Type*} [NormedAddCommGroup EF₁] [NormedSpace 𝕜 EF₁] [TopologicalSpace HF₁]
  {EF₂ HF₂ : Type*} [NormedAddCommGroup EF₂] [NormedSpace 𝕜 EF₂] [TopologicalSpace HF₂]
  {IB : ModelWithCorners 𝕜 EB HB}
  {IF₁ : ModelWithCorners 𝕜 EF₁ HF₁} {IF₂ : ModelWithCorners 𝕜 EF₂ HF₂}
  [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace F₁] [ChartedSpace HF₁ F₁]
  [TopologicalSpace F₂] [ChartedSpace HF₂ F₂]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace F₁ P)] [∀ b, TopologicalSpace (P b)] [FiberBundle F₁ P]
  [TopologicalSpace (TotalSpace F₂ Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle F₂ Q]

namespace Bundle.Prod

variable [∀ b, Zero (P b)] [∀ b, Zero (Q b)]

/-- The product atlas of two `C^n` fibre bundles is `C^n`, for any off-domain values. -/
instance instContMDiffFiberBundle
    [ContMDiffFiberBundle n F₁ P IB IF₁] [ContMDiffFiberBundle n F₂ Q IB IF₂] :
    ContMDiffFiberBundle n (F₁ × F₂) (P ×ᵇ Q) IB (IF₁.prod IF₂) := by
  constructor
  intro t t' ht ht'
  obtain ⟨e, d, he, hd, rfl⟩ := ht.out
  obtain ⟨e', d', he', hd', rfl⟩ := ht'.out
  let s : Set (B × (F₁ × F₂)) := ((e.baseSet ∩ d.baseSet) ∩ (e'.baseSet ∩ d'.baseSet)) ×ˢ univ
  have hG : ContMDiffOn (IB.prod (IF₁.prod IF₂)) IF₁ n
      (fun p : B × (F₁ × F₂) ↦ e.coordChange e' p.1 p.2.1) s :=
    (ContMDiffFiberBundle.contMDiffOn_coordChange e e').comp
      ((contMDiff_fst.prodMk contMDiff_snd.fst).contMDiffOn)
      (fun _ h ↦ ⟨⟨h.1.1.1, h.1.2.1⟩, mem_univ _⟩)
  have hH : ContMDiffOn (IB.prod (IF₁.prod IF₂)) IF₂ n
      (fun p : B × (F₁ × F₂) ↦ d.coordChange d' p.1 p.2.2) s :=
    (ContMDiffFiberBundle.contMDiffOn_coordChange d d').comp
      ((contMDiff_fst.prodMk contMDiff_snd.snd).contMDiffOn)
      (fun _ h ↦ ⟨⟨h.1.1.2, h.1.2.2⟩, mem_univ _⟩)
  exact (hG.prodMk hH).congr fun p hp ↦
    Trivialization.coordChange_prod e e' d d' hp.1.1.1 hp.1.1.2 p.2

variable {M EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]

open ManifoldTotalSpace

/-- A map is `C^n` within a set at a point into the fibre product exactly when both total-space
components are `C^n` there. This uses the charts through the fibre. -/
theorem contMDiffWithinAt_iff {f : M → TotalSpace (F₁ × F₂) (P ×ᵇ Q)} {s : Set M} {x : M} :
    ContMDiffWithinAt IM (IB.prod (IF₁.prod IF₂)) n
        (fun y ↦ homeomorph (F₁ × F₂) (P ×ᵇ Q) (f y)) s x ↔
      ContMDiffWithinAt IM (IB.prod IF₁) n
          (fun y ↦ homeomorph F₁ P ⟨(f y).proj, (f y).snd.1⟩) s x ∧
        ContMDiffWithinAt IM (IB.prod IF₂) n
          (fun y ↦ homeomorph F₂ Q ⟨(f y).proj, (f y).snd.2⟩) s x := by
  simp only [ManifoldTotalSpace.contMDiffWithinAt_iff]
  rw [contMDiffWithinAt_prod_iff]
  tauto

/-- A map into the fibre product is `C^n` exactly when both of its total-space components
are `C^n`. -/
theorem contMDiff_iff {f : M → TotalSpace (F₁ × F₂) (P ×ᵇ Q)} :
    ContMDiff IM (IB.prod (IF₁.prod IF₂)) n
        (fun y ↦ homeomorph (F₁ × F₂) (P ×ᵇ Q) (f y)) ↔
      ContMDiff IM (IB.prod IF₁) n (fun y ↦ homeomorph F₁ P ⟨(f y).proj, (f y).snd.1⟩) ∧
        ContMDiff IM (IB.prod IF₂) n (fun y ↦ homeomorph F₂ Q ⟨(f y).proj, (f y).snd.2⟩) := by
  simp only [← contMDiffOn_univ, ContMDiffOn, contMDiffWithinAt_iff, forall_and]

local notation "ProdSpace" => ManifoldTotalSpace (F₁ × F₂) (P ×ᵇ Q)

local notation "fromProd" => Homeomorph.symm (homeomorph (F₁ × F₂) (P ×ᵇ Q))

/-- The diagonal map from a fibrewise product to the product of total spaces is smooth. -/
theorem contMDiff_diag :
    ContMDiff (IB.prod (IF₁.prod IF₂)) ((IB.prod IF₁).prod (IB.prod IF₂)) n
      (fun z : ProdSpace ↦ (homeomorph F₁ P ⟨(fromProd z).proj, (fromProd z).snd.1⟩,
        homeomorph F₂ Q ⟨(fromProd z).proj, (fromProd z).snd.2⟩)) := by
  obtain ⟨h₁, h₂⟩ := (contMDiff_iff (f := fromProd)).1
    ((contMDiff_id (I := IB.prod (IF₁.prod IF₂)) (M := ProdSpace)).congr
      (fun z ↦ (homeomorph (F₁ × F₂) (P ×ᵇ Q)).apply_symm_apply z))
  exact h₁.prodMk h₂

/-- The first total-space component of the fibrewise product is smooth. -/
theorem contMDiff_totalSpaceMk_fst :
    ContMDiff (IB.prod (IF₁.prod IF₂)) (IB.prod IF₁) n
      (fun z : ProdSpace ↦ homeomorph F₁ P ⟨(fromProd z).proj, (fromProd z).snd.1⟩) :=
  contMDiff_diag.fst

/-- The second total-space component of the fibrewise product is smooth. -/
theorem contMDiff_totalSpaceMk_snd :
    ContMDiff (IB.prod (IF₁.prod IF₂)) (IB.prod IF₂) n
      (fun z : ProdSpace ↦ homeomorph F₂ Q ⟨(fromProd z).proj, (fromProd z).snd.2⟩) :=
  contMDiff_diag.snd
variable {f : M → B} {p : ∀ x, P (f x)} {q : ∀ x, Q (f x)} {s : Set M} {x₀ : M}

/-- Pairing two smooth total-space families over the same base is smooth within a set. -/
theorem _root_.ContMDiffWithinAt.totalSpaceMk_prodMk
    (hp : ContMDiffWithinAt IM (IB.prod IF₁) n (fun x ↦ homeomorph F₁ P ⟨f x, p x⟩) s x₀)
    (hq : ContMDiffWithinAt IM (IB.prod IF₂) n (fun x ↦ homeomorph F₂ Q ⟨f x, q x⟩) s x₀) :
    ContMDiffWithinAt IM (IB.prod (IF₁.prod IF₂)) n
      (fun x ↦ homeomorph (F₁ × F₂) (P ×ᵇ Q) ⟨f x, (p x, q x)⟩) s x₀ :=
  contMDiffWithinAt_iff.2 ⟨hp, hq⟩

/-- Pairing two smooth total-space families over the same base is smooth at a point. -/
theorem _root_.ContMDiffAt.totalSpaceMk_prodMk
    (hp : ContMDiffAt IM (IB.prod IF₁) n (fun x ↦ homeomorph F₁ P ⟨f x, p x⟩) x₀)
    (hq : ContMDiffAt IM (IB.prod IF₂) n (fun x ↦ homeomorph F₂ Q ⟨f x, q x⟩) x₀) :
    ContMDiffAt IM (IB.prod (IF₁.prod IF₂)) n
      (fun x ↦ homeomorph (F₁ × F₂) (P ×ᵇ Q) ⟨f x, (p x, q x)⟩) x₀ :=
  ContMDiffWithinAt.totalSpaceMk_prodMk hp hq

/-- Pairing two smooth total-space families over the same base is smooth on a set. -/
theorem _root_.ContMDiffOn.totalSpaceMk_prodMk
    (hp : ContMDiffOn IM (IB.prod IF₁) n (fun x ↦ homeomorph F₁ P ⟨f x, p x⟩) s)
    (hq : ContMDiffOn IM (IB.prod IF₂) n (fun x ↦ homeomorph F₂ Q ⟨f x, q x⟩) s) :
    ContMDiffOn IM (IB.prod (IF₁.prod IF₂)) n
      (fun x ↦ homeomorph (F₁ × F₂) (P ×ᵇ Q) ⟨f x, (p x, q x)⟩) s :=
  fun x hx ↦ (hp x hx).totalSpaceMk_prodMk (hq x hx)

/-- Pairing two smooth total-space families over the same base is smooth. -/
theorem _root_.ContMDiff.totalSpaceMk_prodMk
    (hp : ContMDiff IM (IB.prod IF₁) n (fun x ↦ homeomorph F₁ P ⟨f x, p x⟩))
    (hq : ContMDiff IM (IB.prod IF₂) n (fun x ↦ homeomorph F₂ Q ⟨f x, q x⟩)) :
    ContMDiff IM (IB.prod (IF₁.prod IF₂)) n
      (fun x ↦ homeomorph (F₁ × F₂) (P ×ᵇ Q) ⟨f x, (p x, q x)⟩) :=
  contMDiff_iff.2 ⟨hp, hq⟩

/-- Pairing two total-space families over the same base, each differentiable at a point, is
differentiable there. -/
theorem _root_.MDifferentiableAt.totalSpaceMk_prodMk [ContMDiffFiberBundle 1 F₁ P IB IF₁]
    [ContMDiffFiberBundle 1 F₂ Q IB IF₂]
    (hp : MDifferentiableAt IM (IB.prod IF₁) (fun x ↦ homeomorph F₁ P ⟨f x, p x⟩) x₀)
    (hq : MDifferentiableAt IM (IB.prod IF₂) (fun x ↦ homeomorph F₂ Q ⟨f x, q x⟩) x₀) :
    MDifferentiableAt IM (IB.prod (IF₁.prod IF₂))
      (fun x ↦ homeomorph (F₁ × F₂) (P ×ᵇ Q) ⟨f x, (p x, q x)⟩) x₀ := by
  -- The base point and the fibre coordinates in the preferred trivializations at `f x₀` are
  -- differentiable at `x₀`.
  have hf : MDifferentiableAt IM IB f x₀ :=
    ((mdifferentiableAt_proj _).comp x₀ hp).congr_of_eventuallyEq (.of_forall fun x ↦ by simp)
  have hcP := mdifferentiableAt_trivializationAt_snd hp
  have hcQ := mdifferentiableAt_trivializationAt_snd hq
  -- The pair is the `C¹` inverse of the preferred trivialization of the product at `f x₀`
  -- applied to these coordinates.
  set e := trivializationAt (F₁ × F₂) (P ×ᵇ Q) (f x₀)
  have hx₀ : f x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hsymm := ((contMDiffOn_trivialization_symm (n := 1) (IB := IB) (IF := IF₁.prod IF₂)
    e).contMDiffAt (e.open_target.mem_nhds (e.mem_target
      (x := (f x₀, (trivializationAt F₁ P (f x₀) ⟨f x₀, p x₀⟩).2,
        (trivializationAt F₂ Q (f x₀) ⟨f x₀, q x₀⟩).2)).2 hx₀))).mdifferentiableAt one_ne_zero
  refine (hsymm.comp x₀ (hf.prodMk (hcP.prodMk hcQ))).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with x hx
  exact congrArg (homeomorph (F₁ × F₂) (P ×ᵇ Q))
    (e.symm_apply_mk_proj (x := ⟨f x, (p x, q x)⟩) (e.mem_source.2 hx)).symm

/-- Two `C^n` maps with the same base projection have a unique `C^n` lift to the fibrewise product
whose components are the given maps. -/
theorem existsUnique_contMDiff_of_proj_eq {f : M → TotalSpace F₁ P} {g : M → TotalSpace F₂ Q}
    (hfg : ∀ x, (f x).proj = (g x).proj)
    (hf : ContMDiff IM (IB.prod IF₁) n (fun x ↦ homeomorph F₁ P (f x)))
    (hg : ContMDiff IM (IB.prod IF₂) n (fun x ↦ homeomorph F₂ Q (g x))) :
    ∃! u : M → TotalSpace (F₁ × F₂) (P ×ᵇ Q),
      ContMDiff IM (IB.prod (IF₁.prod IF₂)) n
          (fun x ↦ homeomorph (F₁ × F₂) (P ×ᵇ Q) (u x)) ∧
        (fun x ↦ (⟨(u x).proj, (u x).snd.1⟩ : TotalSpace F₁ P)) = f ∧
        (fun x ↦ (⟨(u x).proj, (u x).snd.2⟩ : TotalSpace F₂ Q)) = g := by
  let u : M → TotalSpace (F₁ × F₂) (P ×ᵇ Q) := fun x ↦
    ⟨(f x).proj, ((f x).snd, cast (congrArg Q (hfg x).symm) (g x).snd)⟩
  have hl : (fun x ↦ (⟨(u x).proj, (u x).snd.1⟩ : TotalSpace F₁ P)) = f := by
    funext x
    simp only [u, TotalSpace.eta]
  have hr : (fun x ↦ (⟨(u x).proj, (u x).snd.2⟩ : TotalSpace F₂ Q)) = g := by
    funext x
    simp only [u]
    exact (TotalSpace.mk_cast (hfg x).symm (g x).snd).trans (TotalSpace.eta (g x))
  refine ⟨u, ⟨contMDiff_iff.2 ⟨?_, ?_⟩, hl, hr⟩, ?_⟩
  · rwa [congrArg (fun k x ↦ homeomorph F₁ P (k x)) hl]
  · rwa [congrArg (fun k x ↦ homeomorph F₂ Q (k x)) hr]
  · intro v hv
    funext x
    exact FiberBundle.Prod.isEmbedding_diag.injective
      (_root_.Prod.ext (congrFun (hv.2.1.trans hl.symm) x) (congrFun (hv.2.2.trans hr.symm) x))

end Bundle.Prod
