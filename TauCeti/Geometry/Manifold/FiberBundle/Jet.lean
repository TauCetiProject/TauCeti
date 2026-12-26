/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Jet.Equivalence
public import TauCeti.Analysis.Calculus.Jet.Symmetric
public import TauCeti.Geometry.Manifold.FiberBundle.Core
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.FiberBundle.CoordChange
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The bundle of `r`-jets of a fibre bundle

Let `V → M` be a `C^r` fibre bundle over a boundaryless `C^r` manifold modelled on `E`, over `ℝ`
or `ℂ`, whose model fibre `F` is a normed space but whose transition functions
`(b, v) ↦ eᵢ.coordChange eⱼ b v` are arbitrary `C^r` maps, not necessarily linear in `v`. Its
jet bundle `JʳV` records the value and the derivatives up to order `r` of local sections. We
construct it as a fibre bundle over `M` with model fibre the symmetric `r`-jets
`TauCeti.SymmetricJet 𝕜 E F r`. Over the domain of the preferred chart `φᵢ` of `M` and the preferred
trivialization `eᵢ` of `V` at a point `i`, an `r`-jet at `y` is the tuple of iterated derivatives
at `φᵢ y` of the local representative `z ↦ eᵢ (s (φᵢ⁻¹ z))` of a section `s`
(`TauCeti.FirstJetBundle.localRep`). Changing from `i` to `j` transforms these tuples by the
higher-order chain rule for the change of charts and the nonlinear coordinate change of `V`,
`TauCeti.SymmetricJet.map`. These transitions are not linear, so `JʳV` is a fibre bundle and not
a vector bundle: no zero jet or vector space structure is selected on its fibres, and the
identification of a fibre with `SymmetricJet 𝕜 E F r` depends on the chart.

When `V` is a vector bundle, its transition functions are fibre-linear and the transitions of
`JʳV` are those of the vector bundle of jets `TauCeti.JetBundle`
(`TauCeti.SymmetricJet.map_eq_symmetricJetCoordChange`).

## Main definitions and results

* `TauCeti.FiberJetBundle.fiberCoordChange`: the coordinate change of `V` written in a chart of
  `M`, a base-dependent nonlinear map of `F`, which is `C^n` when `M` and `V` are
  (`TauCeti.FiberJetBundle.contDiffAt_fiberCoordChange`).
* `TauCeti.FiberJetBundle.coordChange`: the coordinate changes of `r`-jets, with the identity and
  cocycle laws `TauCeti.FiberJetBundle.coordChange_self_apply` and
  `TauCeti.FiberJetBundle.coordChange_comp_apply`. They are `C^n` jointly in the base point and the
  jet when `V` and `M` are `C^(n+r)` (`TauCeti.FiberJetBundle.contMDiffOn_coordChange`), and they
  commute with truncation (`TauCeti.FiberJetBundle.truncate_coordChange`).
* `TauCeti.fiberJetBundleCore` and `TauCeti.FiberJetBundle`: the fibre bundle core and the jet
  bundle itself, a `C^n` fibre bundle when `V` and `M` are `C^(n+r)`
  (`TauCeti.FiberJetBundle.contMDiffFiberBundle`), smooth or analytic when they are.
* `TauCeti.FiberJetBundle.jet`: the `r`-jet `jʳs(x)` of a section. For a section that is `C^r` at
  the base point it is the tuple of iterated derivatives of the local representative at `x`
  (`TauCeti.FiberJetBundle.toJets_jet`), and in every chart it is the tuple of iterated derivatives
  of the local representative in that chart
  (`TauCeti.FiberJetBundle.toJets_trivializationAt_jet`). Two `C^r` sections have the same `r`-jet
  at `y` exactly when their local representatives in any chart around `y` have the same derivatives
  up to order `r` (`TauCeti.FiberJetBundle.jet_eq_jet_iff_sameJetAt`). The jet is local
  (`TauCeti.FiberJetBundle.jet_congr_of_eventuallyEq`), its value is the value of the section read
  in the preferred trivialization (`TauCeti.FiberJetBundle.valueL_jet`), and truncation sends
  `jʳs(x)` to `jʳ's(x)` (`TauCeti.FiberJetBundle.truncate_jet`).
* Holonomic prolongation: the `r`-jet `x ↦ jʳs(x)` of a section that is `C^(n+r)` on an open set
  is a section of `JʳV` that is `C^n` there (`TauCeti.FiberJetBundle.contMDiffOn_jet`, with
  `TauCeti.FiberJetBundle.contMDiff_jet` and `TauCeti.FiberJetBundle.contMDiff_infty_jet` for
  global sections). Conversely every `r`-jet is the jet of a local section: one that is `C^n` at
  the base point for every `n` (`TauCeti.FiberJetBundle.exists_contMDiffAt_jet_eq`), and `C^n` on
  the chart domain when `M` and `V` are `C^n` (`TauCeti.FiberJetBundle.exists_contMDiffOn_jet_eq`).
  In the chart and trivialization at the base point it is the Taylor polynomial of the jet.
* `TauCeti.FiberJetBundle.truncate`: the truncation `JʳV → Jʳ'V`, read in every chart as the
  truncation of symmetric jets (`TauCeti.FiberJetBundle.trivializationAt_truncate`). It is onto in
  every fibre (`TauCeti.FiberJetBundle.truncate_surjective`), a `C^n` map of total spaces for
  every `n` (`TauCeti.FiberJetBundle.contMDiff_totalSpace_truncate`), and truncations compose
  (`TauCeti.FiberJetBundle.truncate_truncate`).

## Implementation notes

The construction follows the vector bundle of jets `TauCeti.JetBundle`, with the linear coordinate
changes `TauCeti.symmetricJetCoordChange` replaced by the nonlinear ones `TauCeti.SymmetricJet.map`
and Mathlib's `VectorBundleCore` replaced by `FiberBundleCore`. Iterated derivatives are taken on
the whole model space, which is why the base is assumed boundaryless.

## References

* Ian M. Anderson, *The Variational Bicomplex*, Chapter 1, §A.
* D. J. Saunders, *The Geometry of Jet Bundles*, London Mathematical Society Lecture Note Series
  142, Cambridge University Press, 1989, Chapter 6.
* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, §12.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

open SymmetricJet
open FirstJetBundle (mem_baseSet_iff mem_extChartAt_source_of_mem_baseSet
  eventually_extChartAt_symm_mem_baseSet_nhds contDiffAt_ext_coord_change_of_mem_baseSet
  contDiffAt_localRep)

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] (r : ℕ)

namespace FiberJetBundle

/-! ### Coordinate changes -/

/-- The coordinate change of `V` from the trivialization at `i` to the one at `j`, written in the
extended chart of `M` at `j`: a base-dependent, possibly nonlinear map of the model fibre. -/
def fiberCoordChange (i j : M) (p : E × F) : F :=
  (trivializationAt F V i).coordChange (trivializationAt F V j) ((extChartAt I j).symm p.1) p.2

omit [NormedSpace 𝕜 F] in
/-- `fiberCoordChange` is the coordinate change of `V` at the point with chart coordinate `p.1`. -/
theorem fiberCoordChange_apply (i j : M) (p : E × F) :
    fiberCoordChange I F V i j p =
      (trivializationAt F V i).coordChange (trivializationAt F V j) ((extChartAt I j).symm p.1)
        p.2 :=
  (rfl)

/-- The change of `r`-jet coordinates at `y` from the chart and trivialization at `i` to the ones
at `j`: the nonlinear coordinate change of symmetric jets along the change of charts from `j` to
`i` and the coordinate change of `V` from `i` to `j`, written in the chart at `j`. -/
def coordChange (i j y : M) (A : SymmetricJet 𝕜 E F r) : SymmetricJet 𝕜 E F r :=
  SymmetricJet.map (extChartAt I i ∘ (extChartAt I j).symm) (fiberCoordChange I F V i j)
    (extChartAt I j y) A

/-- Unfolding the coordinate change of `r`-jets. -/
theorem coordChange_def (i j y : M) (A : SymmetricJet 𝕜 E F r) :
    coordChange I F V r i j y A =
      SymmetricJet.map (extChartAt I i ∘ (extChartAt I j).symm) (fiberCoordChange I F V i j)
        (extChartAt I j y) A :=
  (rfl)

variable {I F V r}

omit [NormedSpace 𝕜 F] in
/-- At the image of a point of the chart domain, `fiberCoordChange` is the coordinate change of
`V` at that point. -/
theorem fiberCoordChange_extChartAt {i j y : M} (hy : y ∈ (chartAt H j).source) (v : F) :
    fiberCoordChange I F V i j (extChartAt I j y, v) =
      (trivializationAt F V i).coordChange (trivializationAt F V j) y v := by
  rw [fiberCoordChange_apply, (extChartAt I j).left_inv (by rwa [extChartAt_source])]

/-- **The value of a jet transforms by the coordinate change of `V`.** -/
theorem valueL_coordChange {i j y : M} (hy : y ∈ (chartAt H j).source)
    (A : SymmetricJet 𝕜 E F r) :
    valueL 𝕜 E F r (coordChange I F V r i j y A) =
      (trivializationAt F V i).coordChange (trivializationAt F V j) y (valueL 𝕜 E F r A) := by
  rw [coordChange_def, valueL_map, fiberCoordChange_extChartAt hy]

/-- **Truncation commutes with the coordinate changes of `r`-jets.** -/
theorem truncate_coordChange {r' : ℕ} (hr : r' ≤ r) (i j y : M) (A : SymmetricJet 𝕜 E F r) :
    truncate 𝕜 E F hr (coordChange I F V r i j y A) =
      coordChange I F V r' i j y (truncate 𝕜 E F hr A) :=
  truncate_map hr _ _ _ A

variable [I.Boundaryless]

/-- On a boundaryless manifold, the coordinate change of `V`, written in a chart, is `C^n` at the
image of a point of the chart domains, jointly in the chart coordinate and the fibre coordinate,
when `M` and `V` are. -/
theorem contDiffAt_fiberCoordChange {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffFiberBundle n F V I 𝓘(𝕜, F)] {i j y : M}
    (hi : y ∈ (trivializationAt F V i).baseSet) (hj : y ∈ FirstJetBundle.baseSet (H := H) F V j)
    (v : F) : ContDiffAt 𝕜 n (fiberCoordChange I F V i j) (extChartAt I j y, v) := by
  have hy := mem_extChartAt_source_of_mem_baseSet I hj
  -- The coordinate change of `V` is `C^n` on the product manifold `M × F`.
  have h₁ : ContMDiffAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n
      (fun p : M × F ↦ (trivializationAt F V i).coordChange (trivializationAt F V j) p.1 p.2)
      ((extChartAt I j).symm (extChartAt I j y), v) := by
    rw [(extChartAt I j).left_inv hy]
    exact Trivialization.contMDiffAt_coordChange _ _ ⟨hi, ((mem_baseSet_iff F V).1 hj).1⟩ v
  -- Reading the base point through the inverse of the extended chart is `C^n`.
  have hsymm : ContMDiffAt 𝓘(𝕜, E) I n (extChartAt I j).symm (extChartAt I j y) :=
    (contMDiffOn_extChartAt_symm j).contMDiffAt
      ((isOpen_extChartAt_target j).mem_nhds ((extChartAt I j).map_source hy))
  have h₂ : ContMDiffAt (𝓘(𝕜, E).prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n
      (fun p : E × F ↦ ((extChartAt I j).symm p.1, p.2)) (extChartAt I j y, v) :=
    (hsymm.comp (extChartAt I j y, v) contMDiffAt_fst).prodMk contMDiffAt_snd
  have h := h₁.comp (extChartAt I j y, v) h₂
  rw [contMDiffAt_prod_modelWithCornersSelf_iff, contMDiffAt_iff_contDiffAt] at h
  exact h

/-- The `r`-jet coordinate change from a chart to itself is the identity. -/
theorem coordChange_self_apply {i y : M} (hy : y ∈ FirstJetBundle.baseSet (H := H) F V i)
    (A : SymmetricJet 𝕜 E F r) : coordChange I F V r i i y A = A := by
  have hy' := mem_extChartAt_source_of_mem_baseSet I hy
  -- Near the image of `y`, the change of charts is the identity and the coordinate change of `V`
  -- is the second projection.
  have hh : extChartAt I i ∘ (extChartAt I i).symm =ᶠ[𝓝 (extChartAt I i y)] id := by
    filter_upwards [extChartAt_target_mem_nhds' ((extChartAt I i).map_source hy')] with z hz
    exact (extChartAt I i).right_inv hz
  have hg : fiberCoordChange I F V i i =ᶠ[𝓝 (extChartAt I i y, valueL 𝕜 E F r A)] Prod.snd := by
    filter_upwards [(eventually_extChartAt_symm_mem_baseSet_nhds I hy
      ((mem_baseSet_iff F V).1 hy).2).prod_inl_nhds (valueL 𝕜 E F r A)] with p hp
    exact (trivializationAt F V i).coordChange_same_apply ((mem_baseSet_iff F V).1 hp).1 p.2
  rw [coordChange_def, SymmetricJet.map_congr A hh hg, SymmetricJet.map_id]

section Laws

variable [IsManifold I r M] [ContMDiffFiberBundle r F V I 𝓘(𝕜, F)]

/-- **Cocycle law for `r`-jet coordinate changes**. -/
theorem coordChange_comp_apply {i j k y : M} (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i)
    (hj : y ∈ FirstJetBundle.baseSet (H := H) F V j)
    (hk : y ∈ FirstJetBundle.baseSet (H := H) F V k) (A : SymmetricJet 𝕜 E F r) :
    coordChange I F V r j k y (coordChange I F V r i j y A) = coordChange I F V r i k y A := by
  have hk' := mem_extChartAt_source_of_mem_baseSet I hk
  -- The point of the chart at `j` is the change of charts of the point of the chart at `k`.
  have hjk : extChartAt I j y = (extChartAt I j ∘ (extChartAt I k).symm) (extChartAt I k y) := by
    rw [Function.comp_apply, (extChartAt I k).left_inv hk']
  have hhij : ContDiffAt 𝕜 r (extChartAt I i ∘ (extChartAt I j).symm)
      ((extChartAt I j ∘ (extChartAt I k).symm) (extChartAt I k y)) := by
    rw [← hjk]
    exact contDiffAt_ext_coord_change_of_mem_baseSet I hi hj
  have hgij : ContDiffAt 𝕜 r (fiberCoordChange I F V i j)
      ((extChartAt I j ∘ (extChartAt I k).symm) (extChartAt I k y), valueL 𝕜 E F r A) := by
    rw [← hjk]
    exact contDiffAt_fiberCoordChange ((mem_baseSet_iff F V).1 hi).1 hj _
  -- Near the image of `y` in the chart at `k`, the composite coordinate changes are the ones
  -- from `i` to `k`.
  have hk₂ := ((mem_baseSet_iff F V).1 hk).2
  have hnear := eventually_extChartAt_symm_mem_baseSet_nhds I hj hk₂
  have hnear_i := eventually_extChartAt_symm_mem_baseSet_nhds I hi hk₂
  have hnear_k := eventually_extChartAt_symm_mem_baseSet_nhds I hk hk₂
  have hh : (extChartAt I i ∘ (extChartAt I j).symm) ∘ (extChartAt I j ∘ (extChartAt I k).symm)
      =ᶠ[𝓝 (extChartAt I k y)] extChartAt I i ∘ (extChartAt I k).symm := by
    filter_upwards [hnear] with z hz
    simp only [Function.comp_apply,
      (extChartAt I j).left_inv (mem_extChartAt_source_of_mem_baseSet I hz)]
  have hg : (fun p : E × F ↦ fiberCoordChange I F V j k
        (p.1, fiberCoordChange I F V i j ((extChartAt I j ∘ (extChartAt I k).symm) p.1, p.2)))
      =ᶠ[𝓝 (extChartAt I k y, valueL 𝕜 E F r A)] fiberCoordChange I F V i k := by
    filter_upwards [(hnear.and (hnear_i.and hnear_k)).prod_inl_nhds (valueL 𝕜 E F r A)] with p hp
    obtain ⟨hzj, hzi, -⟩ := hp
    simp only [fiberCoordChange_apply, Function.comp_apply,
      (extChartAt I j).left_inv (mem_extChartAt_source_of_mem_baseSet I hzj)]
    exact Trivialization.coordChange_coordChange _ _ _ ((mem_baseSet_iff F V).1 hzi).1
      ((mem_baseSet_iff F V).1 hzj).1 p.2
  rw [coordChange_def, coordChange_def, hjk,
    SymmetricJet.map_comp (by simp) hhij (contDiffAt_ext_coord_change_of_mem_baseSet I hj hk) hgij
      (contDiffAt_fiberCoordChange ((mem_baseSet_iff F V).1 hj).1 hk _),
    SymmetricJet.map_congr A hh hg, ← coordChange_def]

end Laws

/-- The `r`-jet coordinate changes of a `C^(n+r)` fibre bundle over a `C^(n+r)` manifold are
`C^n`, jointly in the base point and the jet. -/
theorem contMDiffOn_coordChange {n : ℕ∞ω} [IsManifold I (n + r) M]
    [ContMDiffFiberBundle (n + r) F V I 𝓘(𝕜, F)] (i j : M) :
    ContMDiffOn (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) 𝓘(𝕜, SymmetricJet 𝕜 E F r) n
      (fun p : M × SymmetricJet 𝕜 E F r ↦ coordChange I F V r i j p.1 p.2)
      ((FirstJetBundle.baseSet (H := H) F V i ∩ FirstJetBundle.baseSet (H := H) F V j) ×ˢ
        univ) := by
  have : IsManifold I n M := .of_le (n := n + r) le_self_add
  set U := FirstJetBundle.baseSet (H := H) F V i ∩ FirstJetBundle.baseSet (H := H) F V j
  -- The domain of the coordinate change, read in the chart at `j`, is open.
  set T := (extChartAt I j).target ∩ (extChartAt I j).symm ⁻¹' U
  have hT : IsOpen T := (continuousOn_extChartAt_symm j).isOpen_inter_preimage
    (isOpen_extChartAt_target j) ((FirstJetBundle.isOpen_baseSet F V i).inter
      (FirstJetBundle.isOpen_baseSet F V j))
  have hTpt : ∀ z ∈ T, extChartAt I j ((extChartAt I j).symm z) = z := fun z hz ↦
    (extChartAt I j).right_inv hz.1
  have hh : ContDiffOn 𝕜 (n + r) (extChartAt I i ∘ (extChartAt I j).symm) T := fun z hz ↦ by
    rw [← hTpt z hz]
    exact (contDiffAt_ext_coord_change_of_mem_baseSet I hz.2.1 hz.2.2).contDiffWithinAt
  have hg : ContDiffOn 𝕜 (n + r) (fiberCoordChange I F V i j) (T ×ˢ univ) := by
    rintro ⟨z, v⟩ hz
    rw [← hTpt z hz.1]
    exact (contDiffAt_fiberCoordChange ((mem_baseSet_iff F V).1 hz.1.2.1).1 hz.1.2.2
      v).contDiffWithinAt
  -- In the chart at `j`, the coordinate change is `C^n` jointly in the point and the jet.
  have hΨ := contMDiffOn_prod_modelWithCornersSelf_iff.2 (contMDiffOn_iff_contDiffOn.2
    (SymmetricJet.contDiffOn_map (r := r) (m := n) hT (hT.prod isOpen_univ) hh hg le_rfl))
  have hφ : ContMDiffOn (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r))
      (𝓘(𝕜, E).prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) n
      (fun p : M × SymmetricJet 𝕜 E F r ↦ (extChartAt I j p.1, p.2)) (U ×ˢ univ) :=
    (contMDiffOn_extChartAt.comp (s := U ×ˢ univ) contMDiffOn_fst fun p hp ↦
      ((mem_baseSet_iff F V).1 hp.1.2).2).prodMk contMDiffOn_snd
  have hmaps : MapsTo (fun p : M × SymmetricJet 𝕜 E F r ↦ (extChartAt I j p.1, p.2)) (U ×ˢ univ)
      {p | p.1 ∈ T ∧ (p.1, valueL 𝕜 E F r p.2) ∈ T ×ˢ univ} := fun p hp ↦ by
    have hp' := mem_extChartAt_source_of_mem_baseSet I hp.1.2
    have hT' : extChartAt I j p.1 ∈ T :=
      ⟨(extChartAt I j).map_source hp', by
        rw [mem_preimage, (extChartAt I j).left_inv hp']
        exact hp.1⟩
    exact ⟨hT', hT', mem_univ _⟩
  exact hΨ.comp hφ hmaps

end FiberJetBundle

variable [I.Boundaryless]

section

variable [IsManifold I r M] [ContMDiffFiberBundle r F V I 𝓘(𝕜, F)]

/-- The fibre bundle core of the bundle of `r`-jets of `V`, indexed by the points of `M`. Over
the chart at `i`, an `r`-jet is described by the iterated derivatives up to order `r` of the local
representative of a section in the chart and the preferred trivialization of `V` at `i`. -/
def fiberJetBundleCore : FiberBundleCore M M (SymmetricJet 𝕜 E F r) where
  baseSet := FirstJetBundle.baseSet F V
  isOpen_baseSet := FirstJetBundle.isOpen_baseSet F V
  indexAt := id
  mem_baseSet_at := FirstJetBundle.mem_baseSet_self F V
  coordChange := FiberJetBundle.coordChange I F V r
  coordChange_self _ _ hy v := FiberJetBundle.coordChange_self_apply hy v
  continuousOn_coordChange i j := by
    have : IsManifold I (0 + r) M := by simpa
    have : ContMDiffFiberBundle (0 + r) F V I 𝓘(𝕜, F) := by simpa
    exact (FiberJetBundle.contMDiffOn_coordChange (n := 0) i j).continuousOn
  coordChange_comp _ _ _ _ hy v := FiberJetBundle.coordChange_comp_apply hy.1.1 hy.1.2 hy.2 v

/-- The `r`-jet chart domains are the domains of `FirstJetBundle.baseSet`. -/
@[simp]
theorem fiberJetBundleCore_baseSet :
    (fiberJetBundleCore I F V r).baseSet = FirstJetBundle.baseSet (H := H) F V := (rfl)

/-- The `r`-jet chart at a point is the one indexed by that point. -/
@[simp]
theorem fiberJetBundleCore_indexAt (x : M) : (fiberJetBundleCore I F V r).indexAt x = x := (rfl)

/-- The coordinate changes of `fiberJetBundleCore` are `FiberJetBundle.coordChange`. -/
@[simp]
theorem fiberJetBundleCore_coordChange :
    (fiberJetBundleCore I F V r).coordChange = FiberJetBundle.coordChange I F V r := (rfl)

/-- The bundle `JʳV` of `r`-jets of a fibre bundle `V`. Its fibre over `x` is the space of
symmetric `r`-jets `SymmetricJet 𝕜 E F r`, read as the iterated derivatives up to order `r` of the
local representative of a section in the preferred chart of `M` and the preferred trivialization
of `V` at `x`. -/
abbrev FiberJetBundle : M → Type _ :=
  (fiberJetBundleCore I F V r).Fiber

end

/-- The bundle of `r`-jets of a `C^(n+r)` fibre bundle over a `C^(n+r)` manifold is a `C^n`
fibre bundle. -/
theorem FiberJetBundle.contMDiffFiberBundle {n : ℕ∞ω} [IsManifold I (n + r) M]
    [ContMDiffFiberBundle (n + r) F V I 𝓘(𝕜, F)] :
    haveI : IsManifold I r M := .of_le (n := n + r) le_add_self
    haveI : ContMDiffFiberBundle r F V I 𝓘(𝕜, F) := .of_le (n := n + r) le_add_self
    ContMDiffFiberBundle n (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) I
      𝓘(𝕜, SymmetricJet 𝕜 E F r) := by
  have : IsManifold I r M := .of_le (n := n + r) le_add_self
  have : ContMDiffFiberBundle r F V I 𝓘(𝕜, F) := .of_le (n := n + r) le_add_self
  exact (fiberJetBundleCore I F V r).contMDiffFiberBundle FiberJetBundle.contMDiffOn_coordChange

/-- The bundle of `r`-jets of a smooth fibre bundle over a smooth manifold is smooth. -/
instance [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ F V I 𝓘(𝕜, F)] :
    ContMDiffFiberBundle ∞ (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) I
      𝓘(𝕜, SymmetricJet 𝕜 E F r) := by
  have h : (∞ : ℕ∞ω) + r = ∞ := by exact_mod_cast top_add (r : ℕ∞)
  have : IsManifold I (∞ + r) M := by rw [h]; infer_instance
  have : ContMDiffFiberBundle (∞ + r) F V I 𝓘(𝕜, F) := by rw [h]; infer_instance
  exact FiberJetBundle.contMDiffFiberBundle I F V r

/-- The bundle of `r`-jets of an analytic fibre bundle over an analytic manifold is analytic. -/
instance [IsManifold I ω M] [ContMDiffFiberBundle ω F V I 𝓘(𝕜, F)] :
    ContMDiffFiberBundle ω (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) I
      𝓘(𝕜, SymmetricJet 𝕜 E F r) := by
  have h : (ω : ℕ∞ω) + r = ω := by simp
  have : IsManifold I (ω + r) M := by rw [h]; infer_instance
  have : ContMDiffFiberBundle (ω + r) F V I 𝓘(𝕜, F) := by rw [h]; infer_instance
  exact FiberJetBundle.contMDiffFiberBundle I F V r

namespace FiberJetBundle

variable {I F V r}

/-! ### Jets of sections -/

variable [IsManifold I r M] [ContMDiffFiberBundle r F V I 𝓘(𝕜, F)]

variable (I F r) in
/-- The `r`-jet `jʳs(x)` of a section `s` of `V` at `x`: the iterated derivatives up to order `r`
at `x` of the local representative of `s` in the chart and trivialization at `x`
(`TauCeti.FiberJetBundle.toJets_jet`). They are symmetrized, which does nothing when `s` is `C^r`
at `x`, so that `jʳs(x)` is a symmetric jet whatever the regularity of `s`. -/
def jet (s : ∀ x, V x) (x : M) : FiberJetBundle I F V r x :=
  symmetrizeJets 𝕜 E F r fun k : Fin (r + 1) ↦
    iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s x) (extChartAt I x x)

variable (I F r) in
/-- Unfolding the `r`-jet of a section: the symmetrization of the iterated derivatives of its
local representative in the chart and trivialization at `x`. -/
theorem jet_def (s : ∀ x, V x) (x : M) :
    jet I F r s x = symmetrizeJets 𝕜 E F r fun k : Fin (r + 1) ↦
      iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s x) (extChartAt I x x) :=
  (rfl)

/-- The `r`-jet of a section that is `C^r` at `x` is the tuple of iterated derivatives at `x` of
its local representative in the chart and trivialization at `x`. -/
theorem toJets_jet {s : ∀ x, V x} {x : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun x ↦ TotalSpace.mk' F x (s x)) x) :
    toJets 𝕜 E F r (jet I F r s x) = fun k : Fin (r + 1) ↦
      iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s x) (extChartAt I x x) := by
  rw [jet]
  exact toJets_symmetrizeJets_iteratedFDeriv
    (contDiffAt_localRep I F hs (FirstJetBundle.mem_baseSet_self F V x)) (by simp)

/-- **The value of a jet is the value of the section.** The component of order zero of the
`r`-jet of a section at `x` is the value of the section at `x`, read in the trivialization at
`x`. -/
@[simp]
theorem valueL_jet (s : ∀ x, V x) (x : M) :
    valueL 𝕜 E F r (jet I F r s x) = (trivializationAt F V x ⟨x, s x⟩).2 := by
  rw [jet, valueL_symmetrizeJets]
  exact (iteratedFDeriv_zero_apply _).trans
    (FirstJetBundle.localRep_extChartAt I F s (mem_chart_source H x))

/-- The `r`-jet of a section at `x` is the symmetrization of the iterated derivatives at
`extChartAt I x x`, of orders at most `r`, of any function `g` agreeing with the local
representative of the section near that point. -/
theorem jet_eq_symmetrizeJets_of_eventuallyEq {s : ∀ x, V x} {x : M} {g : E → F}
    (hg : FirstJetBundle.localRep I F s x =ᶠ[𝓝 (extChartAt I x x)] g) :
    jet I F r s x = symmetrizeJets 𝕜 E F r fun k : Fin (r + 1) ↦
      iteratedFDeriv 𝕜 k.val g (extChartAt I x x) := by
  rw [jet]
  congr 1
  funext k
  exact (hg.iteratedFDeriv 𝕜 k.val).eq_of_nhds

/-- **The `r`-jet is local**: two sections that agree near `x` have the same `r`-jet at `x`. -/
theorem jet_congr_of_eventuallyEq {s t : ∀ x, V x} {x : M} (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    jet I F r s x = jet I F r t x := by
  have h := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at h
  have hloc : FirstJetBundle.localRep I F s x =ᶠ[𝓝 (extChartAt I x x)]
      FirstJetBundle.localRep I F t x := by
    filter_upwards [h.eventually hst] with z hz
    simp only [FirstJetBundle.localRep_apply, hz]
  rw [jet_eq_symmetrizeJets_of_eventuallyEq hloc, jet]

/-- The preferred trivialization of `JʳV` at `i` reads an `r`-jet at `x` in the chart and
trivialization of `V` at `i`. -/
theorem trivializationAt_mk_snd (i x : M) (A : FiberJetBundle I F V r x) :
    (trivializationAt (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) i ⟨x, A⟩).2 =
      coordChange I F V r x i x A :=
  -- The preferred trivialization of a bundle glued from a core is the local trivialization of
  -- the core at the chart of the point, which is the point itself here.
  congrArg Prod.snd ((fiberJetBundleCore I F V r).localTriv_apply (i := i) ⟨x, A⟩)

/-- The base set of the preferred trivialization of `JʳV` at `i` is the first-jet chart domain at
`i`. -/
@[simp]
theorem baseSet_trivializationAt (i : M) :
    (trivializationAt (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) i).baseSet =
      FirstJetBundle.baseSet (H := H) F V i :=
  (rfl)

/-- **The `r`-jet in an arbitrary chart.** In the preferred trivialization of `JʳV` at `i`, the
`r`-jet of a section that is `C^r` at `y` is the tuple of iterated derivatives at the image of `y`
of the local representative of the section in the chart and trivialization at `i`. -/
theorem toJets_trivializationAt_jet {s : ∀ x, V x} {y : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun x ↦ TotalSpace.mk' F x (s x)) y) {i : M}
    (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i) :
    toJets 𝕜 E F r (trivializationAt (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) i
        ⟨y, jet I F r s y⟩).2 = fun k : Fin (r + 1) ↦
      iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s i) (extChartAt I i y) := by
  have hy := FirstJetBundle.mem_baseSet_self (H := H) F V y
  have hyi := mem_extChartAt_source_of_mem_baseSet I hi
  -- The point of the chart at `y` is the change of charts of the point of the chart at `i`.
  have hx : (extChartAt I y ∘ (extChartAt I i).symm) (extChartAt I i y) = extChartAt I y y := by
    rw [Function.comp_apply, (extChartAt I i).left_inv hyi]
  have hrep : ContDiffAt 𝕜 r (FirstJetBundle.localRep I F s y)
      ((extChartAt I y ∘ (extChartAt I i).symm) (extChartAt I i y)) := by
    rw [hx]
    exact contDiffAt_localRep I F hs hy
  have hjet : jet I F r s y = mk (fun k : Fin (r + 1) ↦ iteratedFDeriv 𝕜 k.val
      (FirstJetBundle.localRep I F s y) ((extChartAt I y ∘ (extChartAt I i).symm)
        (extChartAt I i y))) (iteratedFDeriv_mem_symmetricJets hrep (by simp)) := by
    refine toJets_injective ?_
    rw [toJets_jet hs, toJets_mk, hx]
  rw [trivializationAt_mk_snd]
  -- The jet lies in the fibre `FiberJetBundle I F V r y`, which is `SymmetricJet 𝕜 E F r` only
  -- after unfolding `FiberBundleCore.Fiber`, so it is replaced by its tuple through `congrArg`.
  refine (congrArg (fun A : SymmetricJet 𝕜 E F r ↦ toJets 𝕜 E F r (coordChange I F V r y i y A))
    hjet).trans ?_
  rw [coordChange_def, toJets_map_mk_iteratedFDeriv hrep (by simp)
    (contDiffAt_ext_coord_change_of_mem_baseSet I hy hi)
    (contDiffAt_fiberCoordChange ((mem_baseSet_iff F V).1 hy).1 hi _)]
  -- Near the image of `y`, the local representative at `i` is the transformed local
  -- representative at `y`.
  have hloc := FirstJetBundle.localRep_eventuallyEq_coordChange_nhds I F s hy hi
  funext k
  exact ((hloc.iteratedFDeriv 𝕜 k.val).eq_of_nhds).symm

/-- The `r`-jet coordinate change at `y` from the chart and trivialization at `y` to those at any
`i` defined at `y` is injective: it is inverted by the coordinate change back from `i` to `y`. -/
theorem coordChange_injective {i y : M} (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i) :
    Function.Injective (coordChange I F V r y i y) := by
  have hy := FirstJetBundle.mem_baseSet_self (H := H) F V y
  intro A B hAB
  have h := congrArg (coordChange I F V r i y y) hAB
  rwa [coordChange_comp_apply hy hi hy, coordChange_comp_apply hy hi hy, coordChange_self_apply hy,
    coordChange_self_apply hy] at h

/-- **Equality of jets is equality of derivatives in any chart.** Two sections that are `C^r` at
`y` have the same `r`-jet at `y` exactly when their local representatives in the chart and
trivialization at any `i` defined at `y` have the same derivatives up to order `r` at the image of
`y`. In particular the latter condition does not depend on the chart. -/
theorem jet_eq_jet_iff_sameJetAt {s t : ∀ x, V x} {y : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (ht : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun x ↦ TotalSpace.mk' F x (t x)) y) {i : M}
    (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i) :
    jet I F r s y = jet I F r t y ↔ SameJetAt 𝕜 r (extChartAt I i y)
      (FirstJetBundle.localRep I F s i) (FirstJetBundle.localRep I F t i) := by
  have hs' := toJets_trivializationAt_jet hs hi
  have ht' := toJets_trivializationAt_jet ht hi
  rw [trivializationAt_mk_snd] at hs' ht'
  rw [sameJetAt_iff]
  -- The jets lie in the fibre `FiberJetBundle I F V r y`, which is `SymmetricJet 𝕜 E F r` only
  -- after unfolding `FiberBundleCore.Fiber`, so equations between them are transported by
  -- `congrArg` and `Eq.trans` rather than rewritten.
  refine ⟨fun h k hk ↦ ?_, fun h ↦ coordChange_injective (I := I) hi (toJets_injective ?_)⟩
  · have hst := congrArg (fun A : SymmetricJet 𝕜 E F r ↦
      toJets 𝕜 E F r (coordChange I F V r y i y A)) h
    exact congrFun (hs'.symm.trans (hst.trans ht')) ⟨k, Nat.lt_succ_of_le hk⟩
  · exact hs'.trans ((funext fun k ↦ h k.val (Nat.le_of_lt_succ k.isLt)).trans ht'.symm)

/-! ### Realization of jets by sections -/

variable (I F) in
/-- The section of `V` that reads, in the chart and trivialization at `x`, as the Taylor
polynomial at `x` of the `r`-jet `A`. -/
private def taylorSection [∀ y, Nonempty (V y)] (x : M) (A : FiberJetBundle I F V r x) (y : M) :
    V y :=
  (trivializationAt F V x).symm y
    (finiteJetPolynomial r (toJets 𝕜 E F r A) (extChartAt I x x) (extChartAt I x y))

/-- In the trivialization at `x`, the section `taylorSection I F x A` reads as the Taylor
polynomial of `A` in the chart at `x`. -/
private theorem trivializationAt_taylorSection [∀ y, Nonempty (V y)] {x y : M}
    (A : FiberJetBundle I F V r x) (hy : y ∈ (trivializationAt F V x).baseSet) :
    (trivializationAt F V x ⟨y, taylorSection I F x A y⟩).2 =
      finiteJetPolynomial r (toJets 𝕜 E F r A) (extChartAt I x x) (extChartAt I x y) := by
  rw [taylorSection, (trivializationAt F V x).apply_mk_symm hy]

/-- The section `taylorSection I F x A` is `C^n` at `x` for every `n`. -/
private theorem contMDiffAt_taylorSection [∀ y, Nonempty (V y)] {n : ℕ∞ω} (x : M)
    (A : FiberJetBundle I F V r x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (taylorSection I F x A y)) x := by
  rw [Bundle.contMDiffAt_section_iff]
  exact ((contDiff_finiteJetPolynomial r _ _).contMDiff.contMDiffAt.comp x
    contMDiffAt_extChartAt).congr_of_eventuallyEq
    (eventually_of_mem ((trivializationAt F V x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x)) fun y hy ↦ trivializationAt_taylorSection A hy)

/-- The `r`-jet at `x` of the section `taylorSection I F x A` is `A`. -/
private theorem jet_taylorSection [∀ y, Nonempty (V y)] (x : M) (A : FiberJetBundle I F V r x) :
    jet I F r (taylorSection I F x A) x = A := by
  refine toJets_injective ?_
  have hx := FirstJetBundle.mem_baseSet_self (H := H) F V x
  -- Near the image of `x`, the local representative is the Taylor polynomial of `A`.
  have hrep : FirstJetBundle.localRep I F (taylorSection I F x A) x
      =ᶠ[𝓝 (extChartAt I x x)] finiteJetPolynomial r (toJets 𝕜 E F r A) (extChartAt I x x) := by
    filter_upwards [eventually_extChartAt_symm_mem_baseSet_nhds I hx
      ((mem_baseSet_iff F V).1 hx).2, extChartAt_target_mem_nhds x] with z hz hzt
    rw [FirstJetBundle.localRep_apply,
      trivializationAt_taylorSection A ((mem_baseSet_iff F V).1 hz).1,
      (extChartAt I x).right_inv hzt]
  rw [toJets_jet (contMDiffAt_taylorSection x A)]
  funext k
  rw [(hrep.iteratedFDeriv 𝕜 k.val).eq_of_nhds]
  exact iteratedFDeriv_finiteJetPolynomial_self r _ _ k (mem_symmetricJets.1 (toJets_mem A) k)

/-- **Every `r`-jet is the `r`-jet of a section that is `C^n` at the base point**, for every `n`.
In the chart and trivialization at `x`, the section is the Taylor polynomial of the jet. -/
theorem exists_contMDiffAt_jet_eq {n : ℕ∞ω} (x : M) (A : FiberJetBundle I F V r x) :
    ∃ s : ∀ y, V y, ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (s y)) x ∧
      jet I F r s x = A :=
  have := nonempty_fiber_of_nonempty F V
  ⟨taylorSection I F x A, contMDiffAt_taylorSection x A, jet_taylorSection x A⟩

/-- **Every `r`-jet is the `r`-jet of a section that is `C^n` near the base point**, when `M` and
`V` are `C^n`. The section is `C^n` on the domain `TauCeti.FirstJetBundle.baseSet F V x` of the
chart and trivialization at `x`, an open neighbourhood of `x`, and in these coordinates it is the
Taylor polynomial of the jet. -/
theorem exists_contMDiffOn_jet_eq {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffFiberBundle n F V I 𝓘(𝕜, F)] (x : M) (A : FiberJetBundle I F V r x) :
    ∃ s : ∀ y, V y, ContMDiffOn I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (s y))
      (FirstJetBundle.baseSet (H := H) F V x) ∧ jet I F r s x = A := by
  have := nonempty_fiber_of_nonempty F V
  set e := trivializationAt F V x
  refine ⟨taylorSection I F x A, ?_, jet_taylorSection x A⟩
  -- On the chart domain, the section is the inverse of `e` applied to the Taylor polynomial of
  -- `A` read in the chart at `x`.
  have hP : ContMDiffOn I 𝓘(𝕜, F) n (fun y ↦ finiteJetPolynomial r (toJets 𝕜 E F r A)
      (extChartAt I x x) (extChartAt I x y)) (FirstJetBundle.baseSet (H := H) F V x) :=
    ((contDiff_finiteJetPolynomial r _ _).contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt).mono fun y hy ↦ ((mem_baseSet_iff F V).1 hy).2
  refine ((ManifoldTotalSpace.contMDiff_homeomorph_symm n F V I).comp_contMDiffOn
    ((ManifoldTotalSpace.contMDiffOn_trivialization_symm (IB := I) (IF := 𝓘(𝕜, F)) e).comp
      (contMDiffOn_id.prodMk hP) fun y hy ↦ e.mem_target.2 ((mem_baseSet_iff F V).1 hy).1)).congr
    fun y hy ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply, id,
    ← e.mk_symm ((mem_baseSet_iff F V).1 hy).1, taylorSection]

/-! ### Truncation -/

variable {r' : ℕ} [IsManifold I r' M] [ContMDiffFiberBundle r' F V I 𝓘(𝕜, F)]

/-- The truncation `JʳV → Jʳ'V` of `r`-jets to `r'`-jets over `x`, for `r' ≤ r`, forgetting the
derivatives of order greater than `r'`. It reads in every chart as the truncation of symmetric
jets (`TauCeti.FiberJetBundle.trivializationAt_truncate`). -/
def truncate (hr : r' ≤ r) (x : M) (A : FiberJetBundle I F V r x) : FiberJetBundle I F V r' x :=
  SymmetricJet.truncate 𝕜 E F hr A

/-- Unfolding the truncation of jets. -/
theorem truncate_def (hr : r' ≤ r) (x : M) (A : FiberJetBundle I F V r x) :
    truncate hr x A = SymmetricJet.truncate 𝕜 E F hr A :=
  (rfl)

/-- Truncating to the same order is the identity. -/
@[simp]
theorem truncate_rfl (x : M) (A : FiberJetBundle I F V r x) : truncate (le_refl r) x A = A :=
  DFunLike.congr_fun SymmetricJet.truncate_rfl A

/-- **Truncations compose.** -/
@[simp]
theorem truncate_truncate {r'' : ℕ} [IsManifold I r'' M] [ContMDiffFiberBundle r'' F V I 𝓘(𝕜, F)]
    (hr' : r'' ≤ r') (hr : r' ≤ r) (x : M) (A : FiberJetBundle I F V r x) :
    truncate hr' x (truncate hr x A) = truncate (hr'.trans hr) x A :=
  DFunLike.congr_fun (SymmetricJet.truncate_comp_truncate hr' hr) A

/-- In every chart, the truncation of jets is the truncation of symmetric jets. -/
@[simp]
theorem trivializationAt_truncate (hr : r' ≤ r) (i x : M) (A : FiberJetBundle I F V r x) :
    (trivializationAt (SymmetricJet 𝕜 E F r') (FiberJetBundle I F V r') i
        ⟨x, truncate hr x A⟩).2 =
      SymmetricJet.truncate 𝕜 E F hr
        (trivializationAt (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) i ⟨x, A⟩).2 :=
  (trivializationAt_mk_snd i x (truncate hr x A)).trans
    ((truncate_coordChange hr x i x A).symm.trans
      (congrArg (SymmetricJet.truncate 𝕜 E F hr) (trivializationAt_mk_snd i x A).symm))

/-- **Truncation is onto** in every fibre: every `r'`-jet at `x` is the truncation of an `r`-jet
at `x`. -/
theorem truncate_surjective (hr : r' ≤ r) (x : M) :
    Function.Surjective (truncate (I := I) (F := F) (V := V) hr x) :=
  SymmetricJet.truncate_surjective hr

/-- **The truncation `JʳV → Jʳ'V` is smooth**: it is a `C^n` map of total spaces for every `n`,
since in the preferred trivializations at any point it is the constant map
`SymmetricJet.truncate`. -/
theorem contMDiff_totalSpace_truncate {n : ℕ∞ω} (hr : r' ≤ r) :
    ContMDiff (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r')) n
      (fun p : TotalSpace (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) ↦
        TotalSpace.mk' (SymmetricJet 𝕜 E F r') (E := FiberJetBundle I F V r') p.proj
          (truncate hr p.proj p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun x ↦ truncate hr x)
    (SymmetricJet.truncate 𝕜 E F hr) fun a x _ A ↦ trivializationAt_truncate hr a x A

/-- **Truncation of jets of sections.** The truncation of the `r`-jet of a section is its
`r'`-jet. -/
@[simp]
theorem truncate_jet (hr : r' ≤ r) (s : ∀ x, V x) (x : M) :
    truncate hr x (jet I F r s x) = jet I F r' s x := by
  rw [truncate_def, jet_def, jet_def]
  -- Truncating the derivatives up to order `r` leaves the derivatives up to order `r'`. The term
  -- relies on the derivative order `(Fin.castLE _ k).val` produced by `jetTruncate_apply`
  -- reducing to `k.val`.
  exact (truncate_symmetrizeJets hr _).trans (congrArg (symmetrizeJets 𝕜 E F r')
    (funext fun k ↦ jetTruncate_apply hr _ k))

end FiberJetBundle

/-! ### Smoothness of the holonomic prolongation -/

namespace FiberJetBundle

variable {I F V r}

/-- **The `r`-jet of a section that is `C^(n+r)` on an open set is `C^n` there.** If a section
`s` of `V` is `C^(n+r)` on an open set `U`, then its holonomic prolongation `x ↦ jʳs(x)` is a
section of `JʳV` that is `C^n` on `U`. -/
theorem contMDiffOn_jet {n : ℕ∞ω} [IsManifold I (n + r) M]
    [ContMDiffFiberBundle (n + r) F V I 𝓘(𝕜, F)] {s : ∀ x, V x} {U : Set M} (hU : IsOpen U)
    (hs : ContMDiffOn I (I.prod 𝓘(𝕜, F)) (n + r) (fun x ↦ TotalSpace.mk' F x (s x)) U) :
    haveI : IsManifold I r M := .of_le (n := n + r) le_add_self
    haveI : ContMDiffFiberBundle r F V I 𝓘(𝕜, F) := .of_le (n := n + r) le_add_self
    ContMDiffOn I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) n
      (fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r) (E := FiberJetBundle I F V r) x
        (jet I F r s x)) U := by
  have : IsManifold I r M := .of_le (n := n + r) le_add_self
  have : ContMDiffFiberBundle r F V I 𝓘(𝕜, F) := .of_le (n := n + r) le_add_self
  intro x₀ hx₀
  have hx₀b := FirstJetBundle.mem_baseSet_self (H := H) F V x₀
  have hrep := contDiffAt_localRep I F (hs.contMDiffAt (hU.mem_nhds hx₀)) hx₀b
  -- In the chart at `x₀`, the jet is the symmetrized tuple of iterated derivatives of the local
  -- representative at `x₀`, a `C^n` function of the chart coordinate.
  set Φ : E → SymmetricJet 𝕜 E F r := fun z ↦ symmetrizeJets 𝕜 E F r fun k : Fin (r + 1) ↦
    iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s x₀) z
  have hΦ : ContDiffAt 𝕜 n Φ (extChartAt I x₀ x₀) :=
    (symmetrizeJets 𝕜 E F r).contDiff.contDiffAt.comp _ (contDiffAt_pi.2 fun k ↦
      hrep.iteratedFDeriv_right (add_le_add_right (by exact_mod_cast k.is_le) n))
  refine ContMDiffAt.contMDiffWithinAt ((Bundle.contMDiffAt_section_iff x₀).2 ?_)
  refine (hΦ.contMDiffAt.comp x₀ contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx₀, (FirstJetBundle.isOpen_baseSet F V x₀).mem_nhds hx₀b]
    with x hxU hxb
  have hsx := ((hs x hxU).contMDiffAt (hU.mem_nhds hxU)).of_le
    (le_add_self : (r : ℕ∞ω) ≤ n + r)
  refine toJets_injective ?_
  rw [toJets_trivializationAt_jet hsx hxb, Function.comp_apply]
  exact (toJets_symmetrizeJets_iteratedFDeriv (contDiffAt_localRep I F hsx hxb) (by simp)).symm

/-- **The `r`-jet of a `C^(n+r)` section is a `C^n` section of `JʳV`.** -/
theorem contMDiff_jet {n : ℕ∞ω} [IsManifold I (n + r) M]
    [ContMDiffFiberBundle (n + r) F V I 𝓘(𝕜, F)] {s : ∀ x, V x}
    (hs : ContMDiff I (I.prod 𝓘(𝕜, F)) (n + r) fun x ↦ TotalSpace.mk' F x (s x)) :
    haveI : IsManifold I r M := .of_le (n := n + r) le_add_self
    haveI : ContMDiffFiberBundle r F V I 𝓘(𝕜, F) := .of_le (n := n + r) le_add_self
    ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) n
      fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r) (E := FiberJetBundle I F V r) x
        (jet I F r s x) := by
  rw [← contMDiffOn_univ] at hs ⊢
  exact contMDiffOn_jet isOpen_univ hs

/-- **The `r`-jet of a smooth section is a smooth section of `JʳV`.** -/
theorem contMDiff_infty_jet [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ F V I 𝓘(𝕜, F)]
    {s : ∀ x, V x} (hs : ContMDiff I (I.prod 𝓘(𝕜, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)) :
    ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) ∞
      fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r) (E := FiberJetBundle I F V r) x
        (jet I F r s x) := by
  have h : (∞ : ℕ∞ω) + r = ∞ := by exact_mod_cast top_add (r : ℕ∞)
  have : IsManifold I (∞ + r) M := by rw [h]; infer_instance
  have : ContMDiffFiberBundle (∞ + r) F V I 𝓘(𝕜, F) := by rw [h]; infer_instance
  exact contMDiff_jet (n := ∞) (by rw [h]; exact hs)

end FiberJetBundle

end TauCeti
