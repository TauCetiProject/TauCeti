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
  eventually_extChartAt_symm_mem_baseSet_nhds contDiffAt_ext_coord_change_of_mem_baseSet)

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

omit [NormedSpace 𝕜 F] in
/-- **Transformation law for local representatives.** Near the image of a point `y` of the
first-jet chart domains at `i` and `j`, the local representative at `j` is the coordinate change of
`V` from `i` to `j` applied to the local representative at `i` after the change of charts. -/
theorem localRep_eventuallyEq_fiberCoordChange (s : ∀ x, V x) {i j y : M}
    (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i)
    (hj : y ∈ FirstJetBundle.baseSet (H := H) F V j) :
    FirstJetBundle.localRep I F s j =ᶠ[𝓝 (extChartAt I j y)] fun z ↦ fiberCoordChange I F V i j
      (z, FirstJetBundle.localRep I F s i ((extChartAt I i ∘ (extChartAt I j).symm) z)) := by
  have hj₂ := ((mem_baseSet_iff F V).1 hj).2
  filter_upwards [eventually_extChartAt_symm_mem_baseSet_nhds I hi hj₂] with z hzi
  obtain ⟨hzi₁, hzi₂⟩ := (mem_baseSet_iff F V).1 hzi
  rw [Function.comp_apply, FirstJetBundle.localRep_extChartAt I F s hzi₂, fiberCoordChange_apply,
    FirstJetBundle.localRep_apply]
  exact (Trivialization.coordChange_apply_snd _ _
    (p := (⟨_, s ((extChartAt I j).symm z)⟩ : TotalSpace F V)) hzi₁).symm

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
    exact (ContMDiffFiberBundle.contMDiffOn_coordChange _ _).contMDiffAt
      ((((trivializationAt F V i).open_baseSet.inter
        (trivializationAt F V j).open_baseSet).prod isOpen_univ).mem_nhds
          ⟨⟨hi, ((mem_baseSet_iff F V).1 hj).1⟩, mem_univ v⟩)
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

/-- **Local representatives of smooth sections are smooth.** The local representative of a section
that is `C^n` at `y`, in any chart and trivialization defined at `y`, is `C^n` at the image of `y`,
when `M` and `V` are. -/
theorem contDiffAt_localRep {n : ℕ∞ω} [IsManifold I n M] [ContMDiffFiberBundle n F V I 𝓘(𝕜, F)]
    {s : ∀ x, V x} {i y : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i) :
    ContDiffAt 𝕜 n (FirstJetBundle.localRep I F s i) (extChartAt I i y) := by
  have hy := mem_extChartAt_source_of_mem_baseSet I hi
  -- The fibre coordinate of `s` in the trivialization at `y` is `C^n` at `y`, hence so is its
  -- fibre coordinate in the trivialization at `i`, which is its coordinate change.
  have hσ := (Bundle.contMDiffAt_section_iff y).1 hs
  have hc : ContMDiffAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n
      (fun p : M × F ↦ (trivializationAt F V y).coordChange (trivializationAt F V i) p.1 p.2)
      (y, (trivializationAt F V y ⟨y, s y⟩).2) :=
    (ContMDiffFiberBundle.contMDiffOn_coordChange _ _).contMDiffAt
      ((((trivializationAt F V y).open_baseSet.inter
        (trivializationAt F V i).open_baseSet).prod isOpen_univ).mem_nhds
          ⟨⟨mem_baseSet_trivializationAt F V y, ((mem_baseSet_iff F V).1 hi).1⟩, mem_univ _⟩)
  have hτ : ContMDiffAt I 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F V i ⟨x, s x⟩).2) y := by
    refine (hc.comp y (contMDiffAt_id.prodMk hσ)).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F V y).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V y)] with x hx
    exact (Trivialization.coordChange_apply_snd _ _ (p := (⟨x, s x⟩ : TotalSpace F V)) hx).symm
  -- The local representative reads this fibre coordinate through the inverse of the chart.
  have hsymm : ContMDiffAt 𝓘(𝕜, E) I n (extChartAt I i).symm (extChartAt I i y) :=
    (contMDiffOn_extChartAt_symm i).contMDiffAt
      ((isOpen_extChartAt_target i).mem_nhds ((extChartAt I i).map_source hy))
  have hrep : FirstJetBundle.localRep I F s i =
      (fun x ↦ (trivializationAt F V i ⟨x, s x⟩).2) ∘ (extChartAt I i).symm :=
    funext fun z ↦ FirstJetBundle.localRep_apply I F s i z
  rw [← (extChartAt I i).left_inv hy] at hτ
  rw [hrep, ← contMDiffAt_iff_contDiffAt]
  exact hτ.comp _ hsymm

variable [IsManifold I r M] [ContMDiffFiberBundle r F V I 𝓘(𝕜, F)]

variable (I F r) in
/-- The `r`-jet `jʳs(x)` of a section `s` of `V` at `x`: the iterated derivatives up to order `r`
at `x` of the local representative of `s` in the chart and trivialization at `x`
(`TauCeti.FiberJetBundle.toJets_jet`). They are symmetrized, which does nothing when `s` is `C^r`
at `x`, so that `jʳs(x)` is a symmetric jet whatever the regularity of `s`. -/
def jet (s : ∀ x, V x) (x : M) : FiberJetBundle I F V r x :=
  symmetrizeJets 𝕜 E F r fun k : Fin (r + 1) ↦
    iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s x) (extChartAt I x x)

/-- The `r`-jet of a section that is `C^r` at `x` is the tuple of iterated derivatives at `x` of
its local representative in the chart and trivialization at `x`. -/
theorem toJets_jet {s : ∀ x, V x} {x : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun x ↦ TotalSpace.mk' F x (s x)) x) :
    toJets 𝕜 E F r (jet I F r s x) = fun k : Fin (r + 1) ↦
      iteratedFDeriv 𝕜 k.val (FirstJetBundle.localRep I F s x) (extChartAt I x x) := by
  rw [jet]
  exact toJets_symmetrizeJets_iteratedFDeriv
    (contDiffAt_localRep hs (FirstJetBundle.mem_baseSet_self F V x)) (by simp)

/-- **The value of a jet is the value of the section.** The component of order zero of the
`r`-jet of a section at `x` is the value of the section at `x`, read in the trivialization at
`x`. -/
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
    exact contDiffAt_localRep hs hy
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
  have hloc := localRep_eventuallyEq_fiberCoordChange (I := I) s hy hi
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

/-- In every chart, the truncation of jets is the truncation of symmetric jets. -/
theorem trivializationAt_truncate (hr : r' ≤ r) (i x : M) (A : FiberJetBundle I F V r x) :
    (trivializationAt (SymmetricJet 𝕜 E F r') (FiberJetBundle I F V r') i
        ⟨x, truncate hr x A⟩).2 =
      SymmetricJet.truncate 𝕜 E F hr
        (trivializationAt (SymmetricJet 𝕜 E F r) (FiberJetBundle I F V r) i ⟨x, A⟩).2 :=
  (trivializationAt_mk_snd i x (truncate hr x A)).trans
    ((truncate_coordChange hr x i x A).symm.trans
      (congrArg (SymmetricJet.truncate 𝕜 E F hr) (trivializationAt_mk_snd i x A).symm))

/-- **Truncation of jets of sections.** The truncation of the `r`-jet of a section is its
`r'`-jet. -/
theorem truncate_jet (hr : r' ≤ r) (s : ∀ x, V x) (x : M) :
    truncate hr x (jet I F r s x) = jet I F r' s x :=
  (truncate_symmetrizeJets hr _).trans (congrArg (symmetrizeJets 𝕜 E F r')
    (funext fun k ↦ jetTruncate_apply hr _ k))

end FiberJetBundle

end TauCeti
