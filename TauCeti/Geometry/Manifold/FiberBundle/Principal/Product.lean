/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Topology.FiberBundle.Principal.Prod

/-!
# Smooth fibre products of principal bundles

The topological fibre product `TauCeti.PrincipalBundle.FiberProd P Q` of bundles over a common
base is smooth when both factors are smooth
(`TauCeti.PrincipalBundle.FiberProd.instContMDiffFiberBundle`): the transition maps of product
trivializations act componentwise (`Bundle.Trivialization.coordChange_prod`).
For principal bundles, the existing principal structure uses the componentwise right action.
The smooth projection and, for smooth group multiplication, the smooth right action then follow
from `TauCeti.ManifoldTotalSpace.contMDiff_proj` and
`TauCeti.PrincipalBundle.contMDiff_op_smul`, respectively.

Smoothness of maps into the product can be tested on the two components
(`TauCeti.PrincipalBundle.FiberProd.contMDiffWithinAt_iff` and
`TauCeti.PrincipalBundle.FiberProd.contMDiff_iff`). The smooth universal property is
`TauCeti.PrincipalBundle.FiberProd.existsUnique_contMDiff_of_proj_eq`.

See D. Husemoller, *Fibre Bundles*, 3rd ed., Chapter 4, §4.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

section

variable {B F G : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace G]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace F P)] [TopologicalSpace (TotalSpace G Q)]
  [∀ b, Zero (P b)] [∀ b, Zero (Q b)]

/-- On the source base set, the transition between product trivializations is the pair of the
transitions of the factors. -/
@[simp]
theorem Bundle.Trivialization.coordChange_prod (e e' : Trivialization F (π F P))
    (d d' : Trivialization G (π G Q)) {b : B} (he : b ∈ e.baseSet) (hd : b ∈ d.baseSet)
    (v : F × G) :
    (e.prod d).coordChange (e'.prod d') b v =
      (e.coordChange e' b v.1, d.coordChange d' b v.2) := by
  rw [Trivialization.coordChange, Trivialization.coordChange, Trivialization.coordChange,
    ← e.mk_symm he, ← d.mk_symm hd]
  rfl

end

namespace TauCeti.PrincipalBundle.FiberProd

variable {𝕜 B G H : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB EG EH : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [NormedAddCommGroup EH] [NormedSpace 𝕜 EH]
  {HB HG HH : Type*} [TopologicalSpace HB] [TopologicalSpace HG] [TopologicalSpace HH]
  {IB : ModelWithCorners 𝕜 EB HB} {IG : ModelWithCorners 𝕜 EG HG}
  {IH : ModelWithCorners 𝕜 EH HH}
  [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace H] [ChartedSpace HH H] [One G] [One H]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]

/-- The fibre product of `C^n` bundles is `C^n`, with fibre model `IG.prod IH`. No action or
smooth multiplication on the model fibres is needed for this atlas result. -/
instance instContMDiffFiberBundle [ContMDiffFiberBundle n G P IB IG]
    [ContMDiffFiberBundle n H Q IB IH] :
    ContMDiffFiberBundle n (G × H) (FiberProd P Q) IB (IG.prod IH) := by
  constructor
  intro t t' ht ht'
  obtain ⟨e, d, he, hd, rfl⟩ := ht.out
  obtain ⟨e', d', he', hd', rfl⟩ := ht'.out
  let s : Set (B × (G × H)) := ((e.baseSet ∩ d.baseSet) ∩ (e'.baseSet ∩ d'.baseSet)) ×ˢ univ
  have hg : ContMDiffOn (IB.prod (IG.prod IH)) (IB.prod IG) n
      (fun p : B × (G × H) ↦ (p.1, p.2.1)) s :=
    (contMDiff_fst.prodMk contMDiff_snd.fst).contMDiffOn
  have hh : ContMDiffOn (IB.prod (IG.prod IH)) (IB.prod IH) n
      (fun p : B × (G × H) ↦ (p.1, p.2.2)) s :=
    (contMDiff_fst.prodMk contMDiff_snd.snd).contMDiffOn
  have hG : ContMDiffOn (IB.prod (IG.prod IH)) IG n
      (fun p : B × (G × H) ↦ e.coordChange e' p.1 p.2.1) s :=
    (ContMDiffFiberBundle.contMDiffOn_coordChange e e').comp hg
      (fun _ h ↦ ⟨⟨h.1.1.1, h.1.2.1⟩, mem_univ _⟩)
  have hH : ContMDiffOn (IB.prod (IG.prod IH)) IH n
      (fun p : B × (G × H) ↦ d.coordChange d' p.1 p.2.2) s :=
    (ContMDiffFiberBundle.contMDiffOn_coordChange d d').comp hh
      (fun _ h ↦ ⟨⟨h.1.1.2, h.1.2.2⟩, mem_univ _⟩)
  -- Use the same off-domain values as the fibre bundle instance on `FiberProd`.
  let _ : ∀ b, Zero (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
  let _ : ∀ b, Zero (Q b) := fun b ↦ ⟨(FiberBundle.homeomorphAt H Q b).symm 1⟩
  exact (hG.prodMk hH).congr fun p hp ↦
    e.coordChange_prod e' d d' hp.1.1.1 hp.1.1.2 p.2

variable {M EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]

open ManifoldTotalSpace in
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

open ManifoldTotalSpace in
/-- A map into the fibre product is `C^n` exactly when both of its total-space components
are `C^n`. -/
theorem contMDiff_iff {f : M → TotalSpace (G × H) (FiberProd P Q)} :
    ContMDiff IM (IB.prod (IG.prod IH)) n
        (fun y ↦ homeomorph (G × H) (FiberProd P Q) (f y)) ↔
      ContMDiff IM (IB.prod IG) n (fun y ↦ homeomorph G P ⟨(f y).proj, (f y).snd.fst⟩) ∧
        ContMDiff IM (IB.prod IH) n (fun y ↦ homeomorph H Q ⟨(f y).proj, (f y).snd.snd⟩) := by
  simp only [← contMDiffOn_univ, ContMDiffOn, contMDiffWithinAt_iff, forall_and]

open ManifoldTotalSpace in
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
  · simpa only [Function.comp_def] using (hl.symm ▸ hf :
      ContMDiff IM (IB.prod IG) n (homeomorph G P ∘ _))
  · simpa only [Function.comp_def] using (hr.symm ▸ hg :
      ContMDiff IM (IB.prod IH) n (homeomorph H Q ∘ _))
  · intro v hv
    funext x
    have hp := congrFun (hv.2.1.trans hl.symm) x
    have hq := congrFun (hv.2.2.trans hr.symm) x
    generalize v x = a at hp hq ⊢
    generalize u x = a' at hp hq ⊢
    obtain ⟨b, p⟩ := a
    obtain ⟨b_, q⟩ := a'
    have hb : b = b_ := congrArg TotalSpace.proj hp
    subst b_
    exact congrArg (TotalSpace.mk b)
      (FiberProd.ext (TotalSpace.mk_injective _ hp) (TotalSpace.mk_injective _ hq))

end TauCeti.PrincipalBundle.FiberProd
