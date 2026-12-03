/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Basic

/-!
# The truncations of jet bundles are smooth

Let `V → M` be a vector bundle with bundles of jets `JᵣV`. Forgetting the derivatives of order
greater than `r'` is the truncation `JᵣV → Jᵣ'V` for `r' ≤ r`, and keeping only the value is the
projection `JᵣV → V`. For `r' = r - 1` they fit in the truncation sequence

`0 → Sym^r T*M ⊗ V → JᵣV → Jᵣ₋₁V → 0`,

which is exact in each fibre (`TauCeti.JetBundle.range_ofTop`,
`TauCeti.JetBundle.truncate_surjective`). This file shows that the truncations and the projection
are smooth bundle maps, with no regularity beyond the order that the jet bundles need:

* the truncation `JᵣV → Jᵣ'V` is a `C^n` section of `Hom(JᵣV, Jᵣ'V)` for every `n`
  (`TauCeti.JetBundle.contMDiff_truncate`), hence a `C^n` map of total spaces
  (`TauCeti.JetBundle.contMDiff_totalSpace_truncate`);
* the projection `JᵣV → V` is a `C^n` map of total spaces for every `n`
  (`TauCeti.JetBundle.contMDiff_totalSpace_value`).

No connection is needed. The coordinate changes of jets commute with the truncation of symmetric
jets (`TauCeti.JetBundle.coordChange_truncate`), so in the preferred trivializations of `JᵣV` and
`Jᵣ'V` at any point the truncation is the constant map `TauCeti.SymmetricJet.truncate`. The value
of a jet transforms by the coordinate change of `V`
(`TauCeti.JetBundle.toJets_coordChange_zero`), since the component of order zero of a transformed
Taylor polynomial is its value; so in the trivializations of `JᵣV` and `V` at any point, the
projection reads `A ↦ A₀`, the component of order zero (`TauCeti.JetBundle.trivializationAt_value`).

For `r = 1` the projection is the projection of the first-jet bundle
(`TauCeti.JetBundle.value_firstJetBundleEquiv`), whose smoothness is
`TauCeti.FirstJetBundle.contMDiff_totalSpace_value`.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.2–12.5 and 12.16–12.17.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.JetBundle

open SymmetricJet
open FirstJetBundle (mem_baseSet_iff)

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommMonoid (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {r r' : ℕ} [IsManifold I r M] [ContMDiffVectorBundle r F V I]
  [IsManifold I r' M] [ContMDiffVectorBundle r' F V I] {n : ℕ∞ω}

/-! ### The truncation -/

/-- **The truncation `JᵣV → Jᵣ'V` is a `C^n` bundle morphism.** For every `n`, the truncations
form a `C^n` section of `Hom(JᵣV, Jᵣ'V)`: in the preferred trivializations at any point they are
the constant map `SymmetricJet.truncate`. -/
theorem contMDiff_truncate (hr : r' ≤ r) :
    ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E F r')) n
      (fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E F r')
        (E := fun x ↦ JetBundle I F V r x →L[𝕜] JetBundle I F V r' x) x (truncate hr x)) := by
  -- In each fibre the truncation is `SymmetricJet.truncate`.
  have htrunc (x : M) : truncate (I := I) (F := F) (V := V) hr x = SymmetricJet.truncate 𝕜 E F hr :=
    ContinuousLinearMap.ext (truncate_apply hr x)
  refine ((jetBundleCore I F V r).contMDiff_hom_const_of_coordChange (I := I)
    (jetBundleCore I F V r')
    (funext fun x ↦ by rw [jetBundleCore_indexAt, jetBundleCore_indexAt])
    (by rw [jetBundleCore_baseSet, jetBundleCore_baseSet]) (SymmetricJet.truncate 𝕜 E F hr)
    fun A hi hj ↦ ?_).congr fun x ↦ by rw [htrunc]
  rw [jetBundleCore_baseSet] at hi hj
  rw [jetBundleCore_coordChange, jetBundleCore_coordChange]
  exact coordChange_truncate hr hi hj A

/-- In the preferred trivializations at `x₀`, the truncation of a jet over a point `y` of the jet
chart domain at `x₀` is the truncation of its coordinates. -/
theorem trivializationAt_truncate (hr : r' ≤ r) {x₀ y : M}
    (hy : y ∈ FirstJetBundle.baseSet (H := H) F V x₀) (j : JetBundle I F V r y) :
    (trivializationAt (SymmetricJet 𝕜 E F r') (JetBundle I F V r') x₀ ⟨y, truncate hr y j⟩).2 =
      SymmetricJet.truncate 𝕜 E F hr
        (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) x₀ ⟨y, j⟩).2 := by
  rw [trivializationAt_apply_snd, trivializationAt_apply_snd, truncate_apply]
  exact coordChange_truncate (I := I) hr (FirstJetBundle.mem_baseSet_self F V y) hy j

/-- **The truncation `JᵣV → Jᵣ'V` is smooth**: it is a `C^n` map of total spaces, for every
`n`. -/
theorem contMDiff_totalSpace_truncate (hr : r' ≤ r) :
    ContMDiff (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r')) n
      (fun p : TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r) ↦
        TotalSpace.mk' (SymmetricJet 𝕜 E F r') (E := JetBundle I F V r') p.proj
          (truncate hr p.proj p.snd)) := by
  intro p₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj _, ?_⟩
  -- The coordinates of jets in the jet chart at the base point of `p₀`.
  refine ((SymmetricJet.truncate 𝕜 E F hr).contMDiff.contMDiffAt.comp p₀
    (contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2).congr_of_eventuallyEq ?_
  filter_upwards [FirstJetBundle.eventually_proj_mem_baseSet (H := H) F V p₀] with p hp
  exact trivializationAt_truncate hr hp p.snd

/-! ### The projection to `V` -/

/-- **The value of a jet transforms by the coordinate change of `V`.** The component of order
zero of the coordinate change of an `r`-jet, from the chart and trivialization at `i` to the ones at
`j`, is the coordinate change of `V` from `i` to `j` applied to its component of order zero. -/
theorem toJets_coordChange_zero {i j y : M} (hi : y ∈ FirstJetBundle.baseSet (H := H) F V i)
    (hj : y ∈ FirstJetBundle.baseSet (H := H) F V j) (A : SymmetricJet 𝕜 E F r) :
    toJets 𝕜 E F r (coordChange I F V r i j y A) 0 0 =
      (trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) y
        (toJets 𝕜 E F r A 0 0) := by
  rw [toJets_coordChange hi hj]
  refine (linearJetCoordChange_apply_zero _ _ _ _ _ _).trans ?_
  rw [FirstJetBundle.fiberCoordChange_extChartAt ((mem_baseSet_iff F V).1 hj).2,
    ContinuousLinearEquiv.coe_coe]

/-- In the trivialization of `V` at `x₀`, the value of an `r`-jet over a point `y` of the jet chart
domain at `x₀` is the component of order zero of the jet in the jet chart at `x₀`. -/
theorem trivializationAt_value {x₀ y : M} (hy : y ∈ FirstJetBundle.baseSet (H := H) F V x₀)
    (j : JetBundle I F V r y) :
    (trivializationAt F V x₀ ⟨y, value y j⟩).2 =
      toJets 𝕜 E F r (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) x₀ ⟨y, j⟩).2 0
        0 := by
  rw [trivializationAt_apply_snd]
  refine Eq.trans ?_ (toJets_coordChange_zero (FirstJetBundle.mem_baseSet_self F V y) hy j).symm
  rw [value_apply, Trivialization.coordChangeL_apply _ _
    ⟨mem_baseSet_trivializationAt F V y, ((mem_baseSet_iff F V).1 hy).1⟩]

/-- **The projection `JᵣV → V` is smooth**: the value of `r`-jets is a `C^n` map of total spaces,
for every `n`. -/
theorem contMDiff_totalSpace_value :
    ContMDiff (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) (I.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r) ↦
        TotalSpace.mk' F p.proj (value p.proj p.snd)) := by
  intro p₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj _, ?_⟩
  -- The component of order zero of the coordinates of jets in the jet chart at the base point of
  -- `p₀`.
  let L : SymmetricJet 𝕜 E F r →L[𝕜] F := ContinuousMultilinearMap.apply 𝕜 _ F 0 ∘L
    ContinuousLinearMap.proj (R := 𝕜) (φ := fun k : Fin (r + 1) ↦ E [×k.val]→L[𝕜] F) 0 ∘L
    toJets 𝕜 E F r
  refine (L.contMDiff.contMDiffAt.comp p₀
    (contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2).congr_of_eventuallyEq ?_
  filter_upwards [FirstJetBundle.eventually_proj_mem_baseSet (H := H) F V p₀] with p hp
  exact trivializationAt_value hp p.snd

end TauCeti.JetBundle
