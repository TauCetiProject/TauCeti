/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Prod
public import TauCeti.Topology.FiberBundle.Principal.Prod

/-!
# Smooth fibrewise products of principal bundles

`TauCeti.PrincipalBundle.FiberProd.instContMDiffFiberBundle` gives the smooth bundle structure
on the fibrewise product of two principal bundles. It uses `TauCeti.ContMDiffFiberBundle.prod`
with `TauCeti.PrincipalBundle.FiberProd.fiberZero`, as in the principal product atlas. The product
action is supplied by `TauCeti.PrincipalBundle.FiberProd.instPrincipalBundle`.

`TauCeti.PrincipalBundle.FiberProd.contMDiff_fst` and
`TauCeti.PrincipalBundle.FiberProd.contMDiff_snd` give smoothness of the projections.
`TauCeti.PrincipalBundle.FiberProd.contMDiff_iff` detects smoothness by those projections, and
`TauCeti.PrincipalBundle.FiberProd.existsUnique_contMDiff_of_proj_eq` gives the unique smooth lift
of two smooth maps with equal base projections. They use the corresponding results for general
fibrewise products in `TauCeti.ManifoldTotalSpace`.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.PrincipalBundle.FiberProd

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {B G H : Type*} [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] {HH : Type*} [TopologicalSpace HH]
  {IH : ModelWithCorners 𝕜 EH HH} [ChartedSpace HH H]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G P] [FiberBundle H Q] [One G] [One H]

/-- The fibrewise product of two `C^n` principal bundles is a `C^n` bundle for the
product group (Husemoller, *Fibre Bundles*, 3rd ed., Chapter 4, §4). -/
instance instContMDiffFiberBundle
    [ContMDiffFiberBundle n G P IB IG] [ContMDiffFiberBundle n H Q IB IH] :
    ContMDiffFiberBundle n (G × H) (FiberProd P Q) IB (IG.prod IH) :=
  let := fiberZero G P
  let := fiberZero H Q
  ContMDiffFiberBundle.prod

/-- The first projection of a principal fibre product is `C^n` on charted total spaces,
without smoothness assumptions on the bundle transitions. -/
theorem contMDiff_fst :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IG) n
      (fun z : ManifoldTotalSpace (G × H) (FiberProd P Q) ↦
        ManifoldTotalSpace.homeomorph G P
          ⟨((ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).symm z).proj,
            FiberProd.fst
              ((ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).symm z).snd⟩) := by
  let := fiberZero G P
  let := fiberZero H Q
  exact ManifoldTotalSpace.contMDiff_prod_fst

/-- The second projection of a principal fibre product is `C^n` on charted total spaces,
without smoothness assumptions on the bundle transitions. -/
theorem contMDiff_snd :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IH) n
      (fun z : ManifoldTotalSpace (G × H) (FiberProd P Q) ↦
        ManifoldTotalSpace.homeomorph H Q
          ⟨((ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).symm z).proj,
            FiberProd.snd
              ((ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)).symm z).snd⟩) := by
  let := fiberZero G P
  let := fiberZero H Q
  exact ManifoldTotalSpace.contMDiff_prod_snd

variable {M EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [ChartedSpace HM M]

/-- A map into the charted total space of a principal fibre product is `C^n` if and only if
both of its projections are `C^n`. No smoothness of the bundle transitions is required. -/
theorem contMDiff_iff {f : M → TotalSpace (G × H) (FiberProd P Q)} :
    ContMDiff IM (IB.prod (IG.prod IH)) n
      (fun x ↦ ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) (f x)) ↔
      ContMDiff IM (IB.prod IG) n
        (fun x ↦ ManifoldTotalSpace.homeomorph G P ⟨(f x).proj, (f x).snd.fst⟩) ∧
      ContMDiff IM (IB.prod IH) n
        (fun x ↦ ManifoldTotalSpace.homeomorph H Q ⟨(f x).proj, (f x).snd.snd⟩) := by
  let := fiberZero G P
  let := fiberZero H Q
  exact ManifoldTotalSpace.contMDiff_prod_iff (E₁ := P) (E₂ := Q)

/-- Two `C^n` maps to the charted total spaces of the factors with equal base projections have
a unique `C^n` lift to the principal fibre product (Husemoller, *Fibre Bundles*, 3rd ed.,
Chapter 4, §4). -/
theorem existsUnique_contMDiff_of_proj_eq {p : M → TotalSpace G P} {q : M → TotalSpace H Q}
    (hp : ContMDiff IM (IB.prod IG) n (fun x ↦ ManifoldTotalSpace.homeomorph G P (p x)))
    (hq : ContMDiff IM (IB.prod IH) n (fun x ↦ ManifoldTotalSpace.homeomorph H Q (q x)))
    (hproj : ∀ x, (p x).proj = (q x).proj) :
    ∃! f : M → TotalSpace (G × H) (FiberProd P Q),
      ContMDiff IM (IB.prod (IG.prod IH)) n
        (fun x ↦ ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) (f x)) ∧
      ∀ x, ((⟨(f x).proj, (f x).snd.fst⟩ : TotalSpace G P),
        (⟨(f x).proj, (f x).snd.snd⟩ : TotalSpace H Q)) = (p x, q x) := by
  let := fiberZero G P
  let := fiberZero H Q
  exact ManifoldTotalSpace.existsUnique_contMDiff_of_proj_eq hp hq hproj

end TauCeti.PrincipalBundle.FiberProd
