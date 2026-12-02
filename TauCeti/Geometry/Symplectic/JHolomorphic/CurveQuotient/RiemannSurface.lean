/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.LocalPower
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Topology.Covering.LocalPower
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Regular

/-!
# The Riemann surface structure of the quotient by coincident branches

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C²`,
with the finite preimage `B = u⁻¹(u(Crit u))` of its critical values. In McDuff–Salamon's
construction of the simple curve underlying `u` (Proposition 2.5.1), `u` factors as `u = v ∘ π`
through the quotient map `π : S → S / Γ` by the closure `Γ` of the coincident-branch relation
(`TauCeti.CoincidentBranchQuotient`). This file makes the whole quotient `S / Γ`, including the
finitely many points of `π(B)`, a Riemann surface for which `π` is holomorphic with local degree
`e_z = TauCeti.coincidentBranchMultiplicity I u z` at `z`.

* **The charts.** A homeomorphism `e` from an open subset of `S / Γ` onto an open subset of `ℂ` is
  a holomorphic chart (`TauCeti.CoincidentBranchQuotient.IsHolomorphicChart`) when `e ∘ π` is
  holomorphic at every point of `π⁻¹(e.source)`. The atlas
  `TauCeti.CoincidentBranchQuotient.chartedSpace` consists of all of them, so it depends on no
  choice of coordinates or of branch products.
* **Charts exist at every point.** At `π z` the local branch product of a centred chart over the
  quotient fibres, which reads as `w ↦ χ(w) ^ e_z` in a centred chart `χ` of `S`, is a
  holomorphic chart (`TauCeti.CoincidentBranchQuotient.exists_isHolomorphicChart_eq_pow`). It is
  injective near `π z` because, off `B`, the `e_z` points of a fibre near `z` exhaust the `e_z`
  solutions `w` of `χ(w) ^ e_z = c`. In particular `π` is locally the `e_z`-th power map
  (`TauCeti.CoincidentBranchQuotient.isLocalPowerAt_mk`).
* **Transition maps are holomorphic.** Over a point of `(S / Γ) \ π(B)` a local section of `π`
  composed with the inverse of one chart is holomorphic, since `π` is injective near points off
  `B`; over the finitely many points of `π(B)` the transition maps are continuous, so holomorphic
  by Riemann's removable singularity theorem
  (`TauCeti.CoincidentBranchQuotient.IsHolomorphicChart.differentiableOn_symm_trans`,
  `TauCeti.CoincidentBranchQuotient.isManifold`).
* **The quotient map.** `π` is holomorphic (`TauCeti.CoincidentBranchQuotient.mdifferentiable_mk`),
  a finite holomorphic map (`TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`) with local
  multiplicity `e_z` at `z` (`TauCeti.CoincidentBranchQuotient.localMultiplicity_mk`), and the
  charts of the maximal atlas are exactly the holomorphic charts
  (`TauCeti.CoincidentBranchQuotient.mem_maximalAtlas_iff`).
* **The curve.** The continuous map `v : S / Γ → N` with `u = v ∘ π` is pseudoholomorphic off
  `π(B)` (`TauCeti.CoincidentBranchQuotient.isPseudoholomorphicAt_curve`). Its extension across
  the points of `π(B)` is not treated here.

The holomorphy of `e ∘ π` is needed at every point of `π⁻¹(e.source)`, not only near one point of
each fibre. It propagates from one point of a fibre to the others: off `B` along the holomorphic
local deck transformations of `π`, and at the points of `B` by the removable singularity theorem
(`TauCeti.CoincidentBranchQuotient.mdifferentiableAt_comp_mk_of_mem_image`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*, arXiv:1011.1690,
  Proposition 4.3.
-/

public section

open Set Filter Topology IsManifold
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] {u : S → N}

/-! ### Holomorphic charts of the quotient -/

/-- A homeomorphism `e` from an open subset of `S / Γ` onto an open subset of `ℂ` is a
**holomorphic chart** of `S / Γ` when its pullback `e ∘ π` along the quotient map is holomorphic at
every point of `π⁻¹(e.source)`. These are the charts of the Riemann surface structure
`TauCeti.CoincidentBranchQuotient.chartedSpace`. -/
def IsHolomorphicChart (e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ) : Prop :=
  ∀ z, mk I u z ∈ e.source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ mk I u) z

/-- Unfolding `TauCeti.CoincidentBranchQuotient.IsHolomorphicChart`. -/
theorem isHolomorphicChart_iff {e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} :
    IsHolomorphicChart e ↔
      ∀ z, mk I u z ∈ e.source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ mk I u) z :=
  Iff.rfl

/-- Let `χ` be a chart of `S` centred at `z` in which a function `f` on `S / Γ` reads as
`f (π w) = χ(w) ^ k`. Two points `w₁, w₂` of `χ.source` with `χ(w₁) ^ k = χ(w₂) ^ k` lie in one
fibre of `π`, provided `w₁` is either `z` or a point whose fibre meets `χ.source` in exactly `k`
points. -/
private theorem mk_eq_mk_of_pow_eq {k : ℕ} (hk : 0 < k) {z : S}
    {f : CoincidentBranchQuotient I u → ℂ}
    {χ : OpenPartialHomeomorph S ℂ} (hzχ : z ∈ χ.source) (hχ0 : χ z = 0)
    (hpow : ∀ w ∈ χ.source, f (mk I u w) = χ w ^ k) {w₁ w₂ : S} (hw₁ : w₁ ∈ χ.source)
    (hw₂ : w₂ ∈ χ.source) (hcount : w₁ ≠ z → (χ.source ∩ mk I u ⁻¹' {mk I u w₁}).ncard = k)
    (h : χ w₁ ^ k = χ w₂ ^ k) : mk I u w₁ = mk I u w₂ := by
  classical
  by_cases hz : w₁ = z
  · subst hz
    have h₂ : χ w₂ = 0 := by
      rwa [hχ0, zero_pow hk.ne', eq_comm, pow_eq_zero_iff hk.ne'] at h
    rw [χ.injOn hw₁ hw₂ (hχ0.trans h₂.symm)]
  -- The fibre of `π w₁` in `χ.source` has `k` points, all solving `χ(y) ^ k = χ(w₁) ^ k`, which
  -- has at most `k` solutions in `χ.source`; so the fibre is the whole solution set.
  set F := χ.source ∩ mk I u ⁻¹' {mk I u w₁}
  set R := χ.source ∩ {y | χ y ^ k = χ w₁ ^ k}
  have hFR : F ⊆ R := fun y ⟨hy, hyq⟩ ↦ by
    have hyq' : mk I u y = mk I u w₁ := by simpa using hyq
    exact ⟨hy, by rw [mem_ofPred_eq, ← hpow y hy, ← hpow w₁ hw₁, hyq']⟩
  have hR : R ⊆ χ.symm '' ↑(Polynomial.nthRootsFinset k (χ w₁ ^ k)) := fun y ⟨hy, hyk⟩ ↦
    ⟨χ y, (Polynomial.mem_nthRootsFinset hk _).2 hyk, χ.left_inv hy⟩
  have hRfin : R.Finite := ((Polynomial.nthRootsFinset k _).finite_toSet.image _).subset hR
  have hRcard : R.ncard ≤ F.ncard := by
    rw [hcount hz]
    calc R.ncard ≤ (χ.symm '' ↑(Polynomial.nthRootsFinset k (χ w₁ ^ k))).ncard :=
          ncard_le_ncard hR ((Polynomial.nthRootsFinset k _).finite_toSet.image _)
      _ ≤ (Polynomial.nthRootsFinset k (χ w₁ ^ k)).card :=
          (ncard_image_le (Polynomial.nthRootsFinset k _).finite_toSet).trans
            (ncard_coe_finset _).le
      _ ≤ k := by
          rw [Polynomial.nthRootsFinset_def]
          exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hw₂F : w₂ ∈ F := (eq_of_subset_of_ncard_le hFR hRcard hRfin).symm ▸ ⟨hw₂, h.symm⟩
  exact (mem_singleton_iff.1 hw₂F.2).symm

variable [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ N] {J : SmoothAlmostComplexStructure I N}
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]

/-! ### Holomorphy along the fibres of `π` -/

section Fibre

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Off `B`, holomorphy of a pullback along `π` passes from one point of a fibre to another along
a holomorphic local deck transformation. -/
private theorem mdifferentiableAt_comp_mk_of_notMem (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {f : CoincidentBranchQuotient I u → Y} {D : Set S}
    (hf : ∀ w ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) w) {z : S}
    (hz : z ∉ criticalValuePreimage I u) (hzD : mk I u z ∈ mk I u '' D) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) z := by
  obtain ⟨w, hwD, hw⟩ := hzD
  obtain ⟨φ, hφz, hφd, hφmk⟩ :=
    exists_mdifferentiableAt_mk_comp_eventuallyEq hu hJu hne hz hw.symm
  have hw' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) (φ z) := hφz ▸ hf w hwD
  refine (hw'.comp z hφd.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [hφmk] with y hy
  simp only [Function.comp_apply] at hy ⊢
  rw [hy]

/-- **Holomorphy of a pullback along `π` spreads over the fibres.** If `f ∘ π` is holomorphic at
every point of an open set `D ⊆ S`, then it is holomorphic at every point of `π⁻¹(π(D))`. Off `B`
this follows from the holomorphic local deck transformations of `π`; at the finitely many points
of `B` the map `f ∘ π` is continuous, so holomorphic by the removable singularity theorem. -/
theorem mdifferentiableAt_comp_mk_of_mem_image [IsManifold 𝓘(ℂ) 1 Y]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {f : CoincidentBranchQuotient I u → Y} {D : Set S} (hD : IsOpen D)
    (hf : ∀ w ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) w) {z : S}
    (hz : mk I u z ∈ mk I u '' D) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) z := by
  by_cases hzB : z ∉ criticalValuePreimage I u
  · exact mdifferentiableAt_comp_mk_of_notMem hu hJu hne hf hzB hz
  obtain ⟨w, hwD, hw⟩ := hz
  -- `f` is continuous at `π w = π z`, since `π` is open and `f ∘ π` is continuous at `w`.
  have hfc : ContinuousAt f (mk I u w) := by
    rw [ContinuousAt, ← (isOpenMap_mk hu hJu hne).map_nhds_eq continuous_mk.continuousAt]
    exact tendsto_map'_iff.2 (hf w hwD).continuousAt
  have hc : ContinuousAt (f ∘ mk I u) z := (hw ▸ hfc).comp continuous_mk.continuousAt
  have hopen : IsOpen (mk I u ⁻¹' (mk I u '' D)) :=
    (isOpenMap_mk hu hJu hne D hD).preimage continuous_mk
  refine mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE hc ?_
  filter_upwards [eventually_nhdsNE_notMem_criticalValuePreimage (hu.of_le one_le_two) hJu hne z,
    nhdsWithin_le_nhds (hopen.mem_nhds (show mk I u z ∈ mk I u '' D from ⟨w, hwD, hw⟩))]
    with y hyB hyD
  exact mdifferentiableAt_comp_mk_of_notMem hu hJu hne hf hyB hyD

end Fibre

/-! ### Existence of holomorphic charts -/

/-- A function `f` on `S / Γ` with `f (π w) = χ(w) ^ k` on an open subset `D` of the source of a
holomorphic chart `χ`, and injective on `π(D)`, restricts to a holomorphic chart with source
`π(D)`. -/
private theorem exists_isHolomorphicChart_of_injOn (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {k : ℕ} (hk : k ≠ 0) {χ : OpenPartialHomeomorph S ℂ} (hχ : χ ∈ maximalAtlas 𝓘(ℂ) 1 S)
    {D : Set S} (hDo : IsOpen D) (hDχ : D ⊆ χ.source) {f : CoincidentBranchQuotient I u → ℂ}
    (hfD : ∀ w ∈ D, f (mk I u w) = χ w ^ k) (hinj : InjOn f (mk I u '' D)) (hD : D.Nonempty) :
    ∃ e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ, IsHolomorphicChart e ∧
      e.source = mk I u '' D ∧ ∀ q, e q = f q := by
  -- `f` is continuous on `π(D)`, since `π` is open and `f ∘ π = χ ^ k` on `D`.
  have hcont : ContinuousOn f (mk I u '' D) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← (isOpenMap_mk hu hJu hne).map_nhds_eq continuous_mk.continuousAt]
    refine tendsto_map'_iff.2 (((χ.continuousAt (hDχ hw)).pow k).congr ?_)
    filter_upwards [hDo.mem_nhds hw] with y hy
    exact (hfD y hy).symm
  -- `f` maps open subsets of `π(D)` to open sets, as `w ↦ χ(w) ^ k` does on `D`.
  have hopen : IsOpenMap ((mk I u '' D).domRestrict f) := by
    intro U hU
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
    rw [image_domRestrict]
    have himage : f '' (O ∩ mk I u '' D) = (· ^ k) '' (χ '' (D ∩ mk I u ⁻¹' O)) := by
      ext t
      constructor
      · rintro ⟨_, ⟨hO', w, hw, rfl⟩, rfl⟩
        exact ⟨χ w, ⟨w, ⟨hw, hO'⟩, rfl⟩, (hfD w hw).symm⟩
      · rintro ⟨_, ⟨w, ⟨hw, hO'⟩, rfl⟩, rfl⟩
        exact ⟨mk I u w, ⟨hO', w, hw, rfl⟩, hfD w hw⟩
    rw [himage]
    have : NeZero k := ⟨hk⟩
    exact (Complex.isOpenQuotientMap_pow k).isOpenMap _ (χ.isOpen_image_of_subset_source
      (hDo.inter (hO.preimage continuous_mk)) (inter_subset_left.trans hDχ))
  have : Nonempty (CoincidentBranchQuotient I u) := ⟨mk I u hD.some⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f _) hcont hopen
    (isOpenMap_mk hu hJu hne D hDo), fun w hw ↦ ?_, rfl, fun _ ↦ rfl⟩
  -- `e ∘ π = χ ^ k` on `D`, and holomorphy spreads over the fibres of `π`.
  refine mdifferentiableAt_comp_mk_of_mem_image hu hJu hne hDo (fun y hy ↦ ?_) hw
  refine ((mdifferentiableAt_of_mem_maximalAtlas hχ (hDχ hy)).pow k).congr_of_eventuallyEq ?_
  filter_upwards [hDo.mem_nhds hy] with y' hy'
  exact hfD y' hy'

/-- **The holomorphic charts at a point of `S / Γ`.** For every `z ∈ S` there are a holomorphic
chart `e` of `S / Γ` and a holomorphic chart `χ` of `S` centred at `z` such that `π` maps the source
of `χ` into the source of `e` and reads `e (π w) = χ(w) ^ e_z` there, where `e_z` is the local
multiplicity `TauCeti.coincidentBranchMultiplicity I u z` of the coincident-branch relation. The
chart `e` is the local branch product of a centred chart of `S`
(`TauCeti.CoincidentBranchQuotient.exists_isOpen_branchProduct_eq_pow`) on a small neighbourhood of
`π z` (McDuff–Salamon, Proposition 2.5.1). -/
theorem exists_isHolomorphicChart_eq_pow (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (z : S) :
    ∃ (e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ)
      (χ : OpenPartialHomeomorph S ℂ), IsHolomorphicChart e ∧ χ ∈ maximalAtlas 𝓘(ℂ) 1 S ∧
        z ∈ χ.source ∧ χ z = 0 ∧ MapsTo (mk I u) χ.source e.source ∧
        ∀ w ∈ χ.source, e (mk I u w) = χ w ^ coincidentBranchMultiplicity I u z := by
  have hk := coincidentBranchMultiplicity_pos hu hJu hne z
  obtain ⟨φ, hφ, hzφ, hφ0, -⟩ := exists_mem_maximalAtlas_eq_zero z univ_mem
  obtain ⟨W₀, hW₀, hcount⟩ :=
    exists_mem_nhds_forall_eventually_ncard_inter_preimage_mk_eq hu hJu hne z
  obtain ⟨V, hVW, -, -, -, -, -, -, χ, hχ, hzχ, hχ0, hχV, hpow⟩ :=
    exists_isOpen_branchProduct_eq_pow hu hJu hne hφ hzφ hφ0 hW₀
  -- Near `z`, a point other than `z` lies off `B`, and its fibre meets `χ.source` in `e_z` points.
  have hN : ∀ᶠ w in 𝓝 z, w ≠ z →
      (χ.source ∩ mk I u ⁻¹' {mk I u w}).ncard = coincidentBranchMultiplicity I u z := by
    filter_upwards [continuous_mk.continuousAt.tendsto.eventually
        (hcount χ.source (χ.open_source.mem_nhds hzχ) (hχV.trans hVW)),
      eventually_ne_imp_notMem_criticalValuePreimage (hu.of_le one_le_two) hJu hne z]
      with w hw hwB hwz
    refine hw fun hmem ↦ hwB hwz ?_
    rwa [← mem_preimage, preimage_image_mk_criticalValuePreimage hu.continuous] at hmem
  obtain ⟨D, hDsub, hDo, hzD⟩ := mem_nhds_iff.1 (inter_mem (χ.open_source.mem_nhds hzχ) hN)
  have hDχ : D ⊆ χ.source := fun w hw ↦ (hDsub hw).1
  have hinj : InjOn (branchProduct V φ) (mk I u '' D) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ h
    rw [hpow w₁ (hDχ hw₁), hpow w₂ (hDχ hw₂)] at h
    exact mk_eq_mk_of_pow_eq hk hzχ hχ0 hpow (hDχ hw₁) (hDχ hw₂) (hDsub hw₁).2 h
  obtain ⟨e, he, hesource, hef⟩ := exists_isHolomorphicChart_of_injOn hu hJu hne hk.ne' hχ hDo
    hDχ (fun w hw ↦ hpow w (hDχ hw)) hinj ⟨z, hzD⟩
  refine ⟨e, χ.restr D, he, restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ)) hχ hDo,
    ⟨hDχ hzD, ?_⟩, hχ0, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rwa [hDo.interior_eq]
  · rw [hesource]
    exact ⟨w, by simpa [hDo.interior_eq] using hw.2, rfl⟩
  · rw [hef, hpow w (by simpa using hw.1)]
    simp

/-- Every point of `S / Γ` lies in the source of a holomorphic chart. -/
theorem exists_isHolomorphicChart_mem_source (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (q : CoincidentBranchQuotient I u) :
    ∃ e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ,
      IsHolomorphicChart e ∧ q ∈ e.source := by
  obtain ⟨z, rfl⟩ := mk_surjective q
  obtain ⟨e, χ, he, -, hzχ, -, hmaps, -⟩ := exists_isHolomorphicChart_eq_pow hu hJu hne z
  exact ⟨e, he, hmaps hzχ⟩

/-- **The quotient map `π` is locally the power map `w ↦ w ^ e_z` at `z`**, in topological charts
centred at `z` and `π z`, where `e_z` is the local multiplicity
`TauCeti.coincidentBranchMultiplicity I u z` of the coincident-branch relation. -/
theorem isLocalPowerAt_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (z : S) : IsLocalPowerAt (mk I u) z (coincidentBranchMultiplicity I u z) := by
  obtain ⟨e, χ, -, -, hzχ, hχ0, hmaps, hpow⟩ := exists_isHolomorphicChart_eq_pow hu hJu hne z
  refine isLocalPowerAt_iff.2 ⟨χ, e, hzχ, hmaps, hχ0, ?_, fun t ht ↦ ?_⟩
  · rw [hpow z hzχ, hχ0, zero_pow (coincidentBranchMultiplicity_pos hu hJu hne z).ne']
  · rw [hpow _ (χ.map_target ht), χ.right_inv ht]

/-! ### The transition maps -/

/-- Over a point off `π(B)`, the transition map between two holomorphic charts is holomorphic: it
is the second chart composed with `π` and with a local section of `π`, and that local section is
holomorphic because composed with the injective holomorphic map `e ∘ π` it is the identity. -/
private theorem differentiableAt_symm_trans_of_notMem (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e e' : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} (he : IsHolomorphicChart e)
    (he' : IsHolomorphicChart e') {t : ℂ} (ht : t ∈ e.target) (ht' : e.symm t ∈ e'.source)
    (hB : e.symm t ∉ mk I u '' criticalValuePreimage I u) :
    DifferentiableAt ℂ (e' ∘ e.symm) t := by
  obtain ⟨w, hw⟩ := mk_surjective (e.symm t)
  have hwB : w ∉ criticalValuePreimage I u := fun h ↦ hB ⟨w, h, hw⟩
  obtain ⟨Φ, hwΦ, hΦ⟩ := isLocalHomeomorphOn_mk hu hJu hne w hwB
  have hqΦ : e.symm t ∈ Φ.target := by
    rw [← hw, hΦ]
    exact Φ.map_source hwΦ
  -- The local section `σ = Φ⁻¹ ∘ e⁻¹` of `π ∘ e⁻¹`.
  set σ : ℂ → S := Φ.symm ∘ e.symm
  have hσt : σ t = w := by
    simp only [σ, Function.comp_apply, ← hw, hΦ, Φ.left_inv hwΦ]
  have hσc : ContinuousAt σ t := (Φ.continuousAt_symm hqΦ).comp (e.continuousAt_symm ht)
  have hmkσ : ∀ᶠ t' in 𝓝 t, t' ∈ e.target ∧ mk I u (σ t') = e.symm t' := by
    filter_upwards [e.open_target.mem_nhds ht,
      (e.continuousAt_symm ht).preimage_mem_nhds (Φ.open_target.mem_nhds hqΦ)] with t' ht'e ht'Φ
    refine ⟨ht'e, ?_⟩
    rw [hΦ]
    exact Φ.right_inv ht'Φ
  have hwe : w ∈ mk I u ⁻¹' e.source := by
    rw [mem_preimage, hw]
    exact e.map_target ht
  have hσ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ t := by
    refine mdifferentiableAt_of_comp_of_injOn (g := e ∘ mk I u) hσc ?_ ?_ ?_
    · rw [hσt]
      filter_upwards [(e.open_source.preimage continuous_mk).mem_nhds hwe] with y hy
      exact he y hy
    · obtain ⟨U, hU, hUinj⟩ := exists_mem_nhds_injOn_mk (hu.of_le one_le_two) hJu hwB
      refine ⟨U ∩ mk I u ⁻¹' e.source, hσt ▸ inter_mem hU
        ((e.open_source.preimage continuous_mk).mem_nhds hwe), fun y₁ hy₁ y₂ hy₂ h ↦ ?_⟩
      exact hUinj hy₁.1 hy₂.1 (e.injOn hy₁.2 hy₂.2 h)
    · -- `(e ∘ π) ∘ σ` is the identity near `t`.
      filter_upwards [eventually_eventually_nhds.2 hmkσ] with t' ht'
      refine mdifferentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [ht'] with t'' ht''
      simp only [Function.comp_apply, ht''.2, e.right_inv ht''.1, id_eq]
  have he'w : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e' ∘ mk I u) (σ t) := hσt ▸ he' w (by rwa [hw])
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((e' ∘ mk I u) ∘ σ) t := he'w.comp t hσ
  refine mdifferentiableAt_iff_differentiableAt.1 (hcomp.congr_of_eventuallyEq ?_)
  filter_upwards [hmkσ] with t' ht'
  simp only [Function.comp_apply, ht'.2]

/-- **The transition maps between holomorphic charts of `S / Γ` are holomorphic.** Over the points
off the finite set `π(B)` this follows from the holomorphy of the local sections of `π`; over the
points of `π(B)` the transition map is continuous, so holomorphic by the removable singularity
theorem. -/
theorem IsHolomorphicChart.differentiableOn_symm_trans (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e e' : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} (he : IsHolomorphicChart e)
    (he' : IsHolomorphicChart e') : DifferentiableOn ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  have := t2Space hu hJu hne
  have hfin : (mk I u '' criticalValuePreimage I u).Finite :=
    (finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).image _
  intro t ht
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at ht
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hB : e.symm t ∉ mk I u '' criticalValuePreimage I u
  · exact differentiableAt_symm_trans_of_notMem hu hJu hne he he' ht.1 ht.2 hB
  -- Over a point of `π(B)`, the nearby points are off `π(B)`.
  have hc : ContinuousAt (e' ∘ e.symm) t :=
    (e'.continuousAt ht.2).comp (e.continuousAt_symm ht.1)
  have hnear : ∀ᶠ q in 𝓝 (e.symm t), q ≠ e.symm t → q ∉ mk I u '' criticalValuePreimage I u := by
    filter_upwards [(hfin.sdiff (t := {e.symm t})).isClosed.compl_mem_nhds
      fun h ↦ h.2 rfl] with q hq hqt hqB
    exact hq ⟨hqB, hqt⟩
  have hev : ∀ᶠ t' in 𝓝[≠] t, DifferentiableAt ℂ (e' ∘ e.symm) t' := by
    have hopen := (e.symm ≫ₕ e').open_source
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hopen
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht),
      nhdsWithin_le_nhds ((e.continuousAt_symm ht.1).eventually hnear),
      nhdsWithin_le_nhds (e.open_target.mem_nhds ht.1), self_mem_nhdsWithin]
      with t' ht' hB' ht'e ht't
    exact differentiableAt_symm_trans_of_notMem hu hJu hne he he' ht'.1 ht'.2
      (hB' fun h ↦ ht't (e.symm.injOn ht'e ht.1 h))
  exact mdifferentiableAt_iff_differentiableAt.1
    (mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE hc
      (hev.mono fun _ h ↦ h.mdifferentiableAt))

/-! ### The Riemann surface `S / Γ` -/

/-- **The holomorphic atlas of `S / Γ`**, for a nonconstant `C²` pseudoholomorphic map from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold: its charts are
the holomorphic charts `TauCeti.CoincidentBranchQuotient.IsHolomorphicChart`, the homeomorphisms
`e` from open subsets of `S / Γ` onto open subsets of `ℂ` with `e ∘ π` holomorphic on
`π⁻¹(e.source)`. -/
@[instance_reducible]
noncomputable def chartedSpace (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ChartedSpace ℂ (CoincidentBranchQuotient I u) where
  atlas := {e | IsHolomorphicChart e}
  chartAt q := (exists_isHolomorphicChart_mem_source hu hJu hne q).choose
  mem_chart_source q := (exists_isHolomorphicChart_mem_source hu hJu hne q).choose_spec.2
  chart_mem_atlas q := (exists_isHolomorphicChart_mem_source hu hJu hne q).choose_spec.1

/-- The charts of the atlas `TauCeti.CoincidentBranchQuotient.chartedSpace` are the holomorphic
charts. -/
theorem mem_atlas_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} :
    letI := chartedSpace hu hJu hne
    e ∈ atlas ℂ (CoincidentBranchQuotient I u) ↔ IsHolomorphicChart e :=
  Iff.rfl

/-- **`S / Γ` is a Riemann surface**, for the holomorphic atlas
`TauCeti.CoincidentBranchQuotient.chartedSpace`. -/
theorem isManifold (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (n : ℕ∞ω) :
    letI := chartedSpace hu hJu hne
    IsManifold 𝓘(ℂ) n (CoincidentBranchQuotient I u) := by
  let := chartedSpace hu hJu hne
  refine isManifold_of_contDiffOn 𝓘(ℂ) n _ fun e e' he he' ↦ ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, Function.id_comp, Function.comp_id]
  exact (he.differentiableOn_symm_trans hu hJu hne he').contDiffOn (e.symm ≫ₕ e').open_source

/-- **The quotient map `π : S → S / Γ` is holomorphic**: in a holomorphic chart `e` of `S / Γ`,
it reads as the holomorphic map `e ∘ π`. -/
theorem mdifferentiable_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (mk I u) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  intro z
  set c := chartAt ℂ (mk I u z)
  refine mdifferentiableAt_of_comp_of_injOn (g := c) continuous_mk.continuousAt ?_
    ⟨c.source, c.open_source.mem_nhds (mem_chart_source ℂ _), c.injOn⟩ ?_
  · filter_upwards [c.open_source.mem_nhds (mem_chart_source ℂ _)] with q hq
    exact mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hq
  · filter_upwards [(c.open_source.preimage continuous_mk).mem_nhds
      (mem_chart_source ℂ (mk I u z))] with y hy
    exact chart_mem_atlas ℂ (mk I u z) y hy

/-- **The quotient map `π : S → S / Γ` is smooth**, as a holomorphic map of Riemann surfaces. -/
theorem contMDiff_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (n : ℕ∞ω) :
    letI := chartedSpace hu hJu hne
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (mk I u) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  exact (mdifferentiable_mk hu hJu hne).contMDiff

/-- **The charts of the maximal holomorphic atlas of `S / Γ` are exactly the holomorphic charts**
`TauCeti.CoincidentBranchQuotient.IsHolomorphicChart`, so the atlas
`TauCeti.CoincidentBranchQuotient.chartedSpace` is maximal. -/
theorem mem_maximalAtlas_iff (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {n : ℕ∞ω} (hn : n ≠ 0) {e : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ} :
    letI := chartedSpace hu hJu hne
    e ∈ maximalAtlas 𝓘(ℂ) n (CoincidentBranchQuotient I u) ↔ IsHolomorphicChart e := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne n
  have := isManifold hu hJu hne 1
  refine ⟨fun he z hz ↦ ?_, fun he ↦ subset_maximalAtlas he⟩
  rw [IsManifold.maximalAtlas_eq_of_ne_zero hn one_ne_zero] at he
  exact (mdifferentiableAt_of_mem_maximalAtlas he hz).comp z (mdifferentiable_mk hu hJu hne z)

/-- **The quotient map `π : S → S / Γ` as a finite holomorphic map**: it is holomorphic, it takes
two distinct values since `u` does, and its fibres are finite. -/
noncomputable def finiteHolomorphicMap (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    FiniteHolomorphicMap S (CoincidentBranchQuotient I u) :=
  letI := chartedSpace hu hJu hne
  { toFun := mk I u
    holomorphic := mdifferentiable_mk hu hJu hne
    nonconstant := by
      obtain ⟨x₁, x₂, h⟩ := hne
      exact ⟨x₁, x₂, fun h' ↦ h (apply_eq_of_mk_eq hu.continuous h')⟩
    finite_fiber := finite_preimage_mk (hu.of_le one_le_two) hJu hne }

/-- The finite holomorphic map `TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap` is the
quotient map `π`. -/
@[simp]
theorem coe_finiteHolomorphicMap (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    ⇑(finiteHolomorphicMap hu hJu hne) = mk I u :=
  (rfl)

/-- **The local multiplicity of `π` at `z` is `e_z`**, the local multiplicity
`TauCeti.coincidentBranchMultiplicity I u z` of the coincident-branch relation at `z`: in the
charts of `TauCeti.CoincidentBranchQuotient.exists_isHolomorphicChart_eq_pow`, `π` reads as
`w ↦ w ^ e_z`. -/
theorem localMultiplicity_mk (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (z : S) :
    letI := chartedSpace hu hJu hne
    localMultiplicity (mk I u) z = coincidentBranchMultiplicity I u z := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  obtain ⟨e, χ, he, hχ, hzχ, hχ0, hmaps, hpow⟩ := exists_isHolomorphicChart_eq_pow hu hJu hne z
  refine localMultiplicity_eq_of_coordinate_eventuallyEq_pow_zero hχ (subset_maximalAtlas he) hzχ
    (hmaps hzχ) (.of_forall (mdifferentiable_mk hu hJu hne)) hχ0 ?_ ?_
  · rw [hpow z hzχ, hχ0, zero_pow (coincidentBranchMultiplicity_pos hu hJu hne z).ne']
  · filter_upwards [χ.open_target.mem_nhds (hχ0 ▸ χ.map_source hzχ)] with t ht
    rw [hpow _ (χ.map_target ht), χ.right_inv ht]

/-- **The curve `v : S / Γ → N` with `u = v ∘ π` is pseudoholomorphic off `π(B)`**, for the
Riemann surface structure `TauCeti.CoincidentBranchQuotient.chartedSpace`: near a point off `π(B)`,
`π` is a local biholomorphism and `v` is `u` composed with its holomorphic local inverse. -/
theorem isPseudoholomorphicAt_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {q : CoincidentBranchQuotient I u} (hq : q ∉ mk I u '' criticalValuePreimage I u) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne ∞
    IsPseudoholomorphicAt (ofComplexManifold ℂ (CoincidentBranchQuotient I u)) J
      (curve I hu.continuous) q := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  have := isManifold hu hJu hne 1
  obtain ⟨w, rfl⟩ := mk_surjective q
  have hwB : w ∉ criticalValuePreimage I u := fun h ↦ hq ⟨w, h, rfl⟩
  have hmd : ∀ᶠ y in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (mk I u) y :=
    .of_forall (mdifferentiable_mk hu hJu hne)
  have hπ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) 1 (mk I u) w :=
    (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt hmd).1
      ((localMultiplicity_eq_one_iff hmd).2
        (exists_mem_nhds_injOn_mk (hu.of_le one_le_two) hJu hwB))
  -- Near `π w`, `v` is `u` composed with the holomorphic local inverse `L` of `π`.
  refine ((isPseudoholomorphic_iff.1 hJu _).comp (isPseudoholomorphicAt_ofComplexManifold_iff.2
    (hπ.mdifferentiableAt_localInverse one_ne_zero))).congr_of_eventuallyEq ?_
  filter_upwards [hπ.localInverse_eventuallyEq_right] with q hq
  simp only [Function.comp_apply, id_eq] at hq ⊢
  conv_lhs => rw [← hq]
  exact curve_mk hu.continuous _

end TauCeti.CoincidentBranchQuotient
