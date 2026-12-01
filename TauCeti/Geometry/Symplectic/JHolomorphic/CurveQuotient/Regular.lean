/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The Riemann surface structure of the quotient by coincident branches off the critical values

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C²`,
with the finite preimage `B = u⁻¹(u(Crit u))` of its critical values. In McDuff–Salamon's
construction of the simple curve underlying `u` (Proposition 2.5.1), `u` factors as `u = v ∘ π`
through the quotient map `π : S → S / Γ` by the closure `Γ` of the coincident-branch relation
(`TauCeti.CoincidentBranchQuotient`). This file makes the **regular part** `(S / Γ) \ π(B)` a
Riemann surface, for which `π` is a local biholomorphism on `S \ B` and `v` is pseudoholomorphic.

* **The deck transformations of `π` off `B` are holomorphic.** If `z ∉ B` and `π z = π w`, the
  branch of `u` at `z` factors holomorphically through its branch at `w`
  (`TauCeti.CoincidentBranchQuotient.mk_eq_mk_iff_of_notMem`): `u = u ∘ φ` near `z` for a map
  `φ`, holomorphic near `z`, with `φ z = w`. This `φ` relates every point `y` near `z` to `φ y`, so
  `π ∘ φ = π` near `z`
  (`TauCeti.CoincidentBranchQuotient.exists_mdifferentiableAt_mk_comp_eventuallyEq`).
* **The charts.** `π` restricts to a surjective local homeomorphism `π°` from the regular part
  `TauCeti.CoincidentBranchQuotient.regularSource` of `S` onto the regular part
  `TauCeti.CoincidentBranchQuotient.regularLocus` of `S / Γ`
  (`TauCeti.CoincidentBranchQuotient.isLocalHomeomorph_regularMk`), and the charts of `S` pushed
  forward along local inverses of `π°`
  (`TauCeti.CoincidentBranchQuotient.regularLocus.chartedSpace`) have holomorphic transition maps,
  since two local inverses differ by a deck transformation
  (`TauCeti.CoincidentBranchQuotient.regularLocus.isManifold`). The map `π°` is a local
  biholomorphism (`TauCeti.CoincidentBranchQuotient.isLocalDiffeomorph_regularMk`), and every chart
  of the regular part is a local section of `π°` followed by a chart of `S`
  (`TauCeti.CoincidentBranchQuotient.regularLocus.exists_trans_eq_of_mem_atlas`).
* **The curve.** Near each point of the regular part, `v` is `u` composed with a holomorphic local
  inverse of `π°`, so `v` is pseudoholomorphic there
  (`TauCeti.CoincidentBranchQuotient.isPseudoholomorphic_curve_comp_subtypeVal`).

The holomorphic charts of `S / Γ` at the finitely many points of `π(B)`, and the extension of `v`
across them, are not constructed here.

The regular part of `S` is defined as the complement of the closure of `B`, an open set with no
hypothesis on `u`; when `B` is finite it is `S \ B`
(`TauCeti.CoincidentBranchQuotient.coe_regularSource`), and the regular part of `S / Γ` is then
`(S / Γ) \ π(B)` (`TauCeti.CoincidentBranchQuotient.regularLocus_eq_compl_image`).

## Main definitions

* `TauCeti.CoincidentBranchQuotient.regularSource`: the open set `S \ B`.
* `TauCeti.CoincidentBranchQuotient.regularLocus`: the regular part `(S / Γ) \ π(B)`.
* `TauCeti.CoincidentBranchQuotient.regularMk`: the restriction `π° : S \ B → (S / Γ) \ π(B)`
  of `π`.
* `TauCeti.CoincidentBranchQuotient.regularLocus.chartedSpace`: the charts of the regular part,
  pushed forward from `S` along local inverses of `π°`.

## Main results

* `TauCeti.CoincidentBranchQuotient.exists_mdifferentiableAt_mk_comp_eventuallyEq`: the local deck
  transformations of `π` off `B` are holomorphic.
* `TauCeti.CoincidentBranchQuotient.isLocalHomeomorph_regularMk`: `π°` is a local homeomorphism.
* `TauCeti.CoincidentBranchQuotient.regularLocus.isManifold`: the regular part is a Riemann
  surface.
* `TauCeti.CoincidentBranchQuotient.isLocalDiffeomorph_regularMk`: `π°` is a local
  biholomorphism.
* `TauCeti.CoincidentBranchQuotient.regularLocus.exists_trans_eq_of_mem_atlas`: the charts of the
  regular part are local sections of `π°` followed by charts of `S`.
* `TauCeti.CoincidentBranchQuotient.isPseudoholomorphic_curve_comp_subtypeVal`: `v` is
  pseudoholomorphic on the regular part.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*, arXiv:1011.1690,
  Proposition 4.3.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

namespace CoincidentBranchQuotient

/-! ### The deck transformations of `π` off the critical values -/

/-- **The local deck transformations of `π` off the critical values are holomorphic.** Let `u` be
a nonconstant `C²` pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold. If `z ∉ B = u⁻¹(u(Crit u))` and `π z = π w`, there is a map
`φ`, holomorphic near `z`, with `φ z = w` and `π ∘ φ = π` near `z`. -/
theorem exists_mdifferentiableAt_mk_comp_eventuallyEq [CompactSpace S] [PreconnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {z w : S} (hz : z ∉ criticalValuePreimage I u) (h : mk I u z = mk I u w) :
    ∃ φ : S → S, φ z = w ∧ (∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) ∧
      mk I u ∘ φ =ᶠ[𝓝 z] mk I u := by
  obtain ⟨φ, hφz, hφd, hφu⟩ := germFactorsThrough_iff.1 ((mk_eq_mk_iff_of_notMem hu hJu hne hz).1 h)
  refine ⟨φ, hφz, hφd, ?_⟩
  -- The points near `z` lie outside the finite set `B`, and the factorization `u = u ∘ φ` relates
  -- each of them to its image under `φ`.
  have hB : (criticalValuePreimage I u)ᶜ ∈ 𝓝 z :=
    (finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).isClosed.compl_mem_nhds hz
  filter_upwards [hφd.eventually_nhds, hφu.eventuallyEq_nhds, hB] with y hyd hyu hyB
  exact (mk_eq_mk_of_mem_coincidentBranchClosure
    (mem_coincidentBranchClosure_of_germFactorsThrough hyB
      (germFactorsThrough_iff.2 ⟨φ, rfl, hyd, hyu⟩))).symm

/-! ### The regular parts of `S` and of `S / Γ` -/

variable (I u) in
/-- **The regular part of `S`**: the complement of the closure of `B = u⁻¹(u(Crit u))`, as an open
set of `S`. When `B` is finite, as for a nonconstant pseudoholomorphic map from a compact connected
Riemann surface, this is `S \ B` (`TauCeti.CoincidentBranchQuotient.coe_regularSource`). -/
def regularSource : Opens S :=
  ⟨(closure (criticalValuePreimage I u))ᶜ, isClosed_closure.isOpen_compl⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem mem_regularSource {z : S} :
    z ∈ regularSource I u ↔ z ∉ closure (criticalValuePreimage I u) :=
  Iff.rfl

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The points of the regular part of `S` lie outside `B = u⁻¹(u(Crit u))`. -/
theorem notMem_criticalValuePreimage_of_mem_regularSource {z : S} (hz : z ∈ regularSource I u) :
    z ∉ criticalValuePreimage I u :=
  fun h ↦ hz (subset_closure h)

/-- **The regular part of `S` is `S \ B`**, for a nonconstant `C¹` pseudoholomorphic map from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold, since `B` is
then finite. -/
theorem coe_regularSource [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    (regularSource I u : Set S) = (criticalValuePreimage I u)ᶜ := by
  ext z
  rw [SetLike.mem_coe, mem_regularSource,
    (finite_criticalValuePreimage hu hJu hne).isClosed.closure_eq]
  exact Iff.rfl

variable (I u) in
/-- **The regular part of `S / Γ`**: the image under `π` of the regular part of `S`. For a
nonconstant `C²` pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold this is the complement of the finite set `π(B)`
(`TauCeti.CoincidentBranchQuotient.regularLocus_eq_compl_image`), and it is a Riemann surface for
the charts `TauCeti.CoincidentBranchQuotient.regularLocus.chartedSpace`. -/
def regularLocus : Set (CoincidentBranchQuotient I u) :=
  mk I u '' regularSource I u

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem mem_regularLocus {q : CoincidentBranchQuotient I u} :
    q ∈ regularLocus I u ↔ ∃ z ∈ regularSource I u, mk I u z = q :=
  Iff.rfl

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
@[simp]
theorem mk_mem_regularLocus {z : S} (hz : z ∈ regularSource I u) :
    mk I u z ∈ regularLocus I u :=
  mem_image_of_mem _ hz

/-- **The regular part of `S / Γ` is `(S / Γ) \ π(B)`**, for a nonconstant `C¹` pseudoholomorphic
map from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold. -/
theorem regularLocus_eq_compl_image [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    regularLocus I u = (mk I u '' criticalValuePreimage I u)ᶜ := by
  -- `B` is a union of fibres of the surjection `π`, so `π` maps its complement onto the complement
  -- of `π(B)`.
  rw [regularLocus, coe_regularSource hu hJu hne]
  conv_lhs => rw [← preimage_image_mk_criticalValuePreimage hu.continuous]
  rw [image_compl_preimage, mk_surjective.range_eq, compl_eq_univ_sdiff]

/-- **The regular part of `S / Γ` is open**, for a nonconstant `C²` pseudoholomorphic map from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold: `π` is an
open map. -/
theorem isOpen_regularLocus [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) : IsOpen (regularLocus I u) :=
  isOpenMap_mk hu hJu hne _ (regularSource I u).isOpen

variable (I u) in
/-- **The restriction `π° : S \ B → (S / Γ) \ π(B)` of the quotient map** to the regular parts. -/
def regularMk (z : regularSource I u) : regularLocus I u :=
  ⟨mk I u z, mk_mem_regularLocus z.property⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
@[simp]
theorem coe_regularMk (z : regularSource I u) :
    (regularMk I u z : CoincidentBranchQuotient I u) = mk I u z :=
  (rfl)

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem regularMk_surjective : Function.Surjective (regularMk I u) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem continuous_regularMk : Continuous (regularMk I u) :=
  (continuous_mk.comp continuous_subtypeVal).subtype_mk _

/-- **`π°` is a local homeomorphism**, for a nonconstant `C²` pseudoholomorphic map from a compact
connected Hausdorff Riemann surface into a Hausdorff almost complex manifold. -/
theorem isLocalHomeomorph_regularMk [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    IsLocalHomeomorph (regularMk I u) := by
  refine .of_comp (g := Subtype.val)
    ?_ (isOpen_regularLocus hu hJu hne).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    continuous_regularMk
  -- Followed by the inclusion, `π°` is `π` on the open set `S \ B`.
  have hπ : Subtype.val ∘ regularMk I u = mk I u ∘ Subtype.val := rfl
  rw [hπ, isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact (isLocalHomeomorphOn_mk hu hJu hne).comp
    (regularSource I u).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
    fun z _ ↦ notMem_criticalValuePreimage_of_mem_regularSource z.property

/-- The local deck transformations of `π°` are holomorphic: those of `π`, restricted to the open set
`S \ B` that they preserve near each point. -/
private theorem regularMk_deck [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z w : regularSource I u)
    (h : regularMk I u z = regularMk I u w) :
    ∃ φ : regularSource I u → regularSource I u, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ φ z ∧ φ z = w ∧
      regularMk I u ∘ φ =ᶠ[𝓝 z] regularMk I u := by
  obtain ⟨φ, hφz, hφd, hφmk⟩ := exists_mdifferentiableAt_mk_comp_eventuallyEq hu hJu hne
    (notMem_criticalValuePreimage_of_mem_regularSource z.property) (congrArg Subtype.val h)
  -- Near `z`, the map `φ` takes its values in the open set `S \ B`, where it restricts.
  have hφU : ∀ᶠ y : regularSource I u in 𝓝 z, φ y ∈ regularSource I u :=
    continuousAt_subtypeVal.preimage_mem_nhds (hφd.self_of_nhds.continuousAt.preimage_mem_nhds
      ((regularSource I u).isOpen.mem_nhds (hφz ▸ w.property)))
  classical
  let ψ : regularSource I u → regularSource I u :=
    fun y ↦ if hy : φ y ∈ regularSource I u then ⟨φ y, hy⟩ else y
  have hψ : Subtype.val ∘ ψ =ᶠ[𝓝 z] φ ∘ Subtype.val := by
    filter_upwards [hφU] with y hy
    simp [ψ, hy]
  refine ⟨ψ, ?_, by simp [ψ, hφz, w.property], ?_⟩
  · rw [← ContMDiffAt.subtypeVal_comp_iff]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hψ
    exact contMDiffAt_subtype_iff.2
      ((contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 hφd)
  · filter_upwards [hψ, continuousAt_subtypeVal.eventually hφmk] with y hy hyφ
    exact Subtype.ext ((congrArg (mk I u) hy).trans hyφ)

/-! ### The charts of the regular part of `S / Γ` -/

namespace regularLocus

/-- **The holomorphic charts of the regular part `(S / Γ) \ π(B)`**, for a nonconstant `C²`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold: the charts of `S \ B` pushed forward along local inverses of the local
homeomorphism `π°` (`IsLocalHomeomorph.chartedSpace`). -/
@[instance_reducible]
noncomputable def chartedSpace [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) : ChartedSpace ℂ (regularLocus I u) :=
  (isLocalHomeomorph_regularMk hu hJu hne).chartedSpace regularMk_surjective

/-- **The regular part of `S / Γ` is a Riemann surface**, for a nonconstant `C²` pseudoholomorphic
map `u` from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex
manifold: two local inverses of `π°` differ by a deck transformation of `π`, which is holomorphic,
so the transition maps of the charts are holomorphic. -/
theorem isManifold [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    IsManifold 𝓘(ℂ) ∞ (regularLocus I u) :=
  (isLocalHomeomorph_regularMk hu hJu hne).isManifold_chartedSpaceOfRightInverse
    regularMk_surjective.hasRightInverse.choose_spec
    (regularMk_deck hu hJu hne)

/-- **Every chart of the regular part of `S / Γ` is a local section of `π°` followed by a chart of
`S \ B`**, for the charts `TauCeti.CoincidentBranchQuotient.regularLocus.chartedSpace`. -/
theorem exists_trans_eq_of_mem_atlas [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    ∀ e ∈ atlas ℂ (regularLocus I u),
      ∃ (s : OpenPartialHomeomorph (regularLocus I u) (regularSource I u))
        (z : regularSource I u), s.trans (chartAt ℂ z) = e ∧
          ∀ q ∈ s.source, regularMk I u (s q) = q := by
  have hf := isLocalHomeomorph_regularMk hu hJu hne
  intro e he
  rw [hf.atlas_chartedSpaceOfRightInverse regularMk_surjective.hasRightInverse.choose_spec] at he
  obtain ⟨q, rfl⟩ := he
  exact ⟨_, _, rfl, fun x hx ↦ hf.apply_localInverseAt_of_mem hx⟩

end regularLocus

/-- **`π°` is a local biholomorphism**, for the charts
`TauCeti.CoincidentBranchQuotient.regularLocus.chartedSpace` of the regular part of `S / Γ`. -/
theorem isLocalDiffeomorph_regularMk [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := regularLocus.chartedSpace hu hJu hne
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (regularMk I u) :=
  (isLocalHomeomorph_regularMk hu hJu hne).isLocalDiffeomorph_chartedSpaceOfRightInverse
    regularMk_surjective.hasRightInverse.choose_spec
    (regularMk_deck hu hJu hne)

/-- **The curve `v` is pseudoholomorphic on the regular part of `S / Γ`**, for a nonconstant `C²`
pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold. Near each point, `v` is `u` composed with a holomorphic local inverse of `π°`. -/
theorem isPseudoholomorphic_curve_comp_subtypeVal [CompactSpace S] [PreconnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := regularLocus.chartedSpace hu hJu hne
    haveI := regularLocus.isManifold hu hJu hne
    IsPseudoholomorphic (ofComplexManifold ℂ (regularLocus I u)) J
      (curve I hu.continuous ∘ Subtype.val) := by
  let := regularLocus.chartedSpace hu hJu hne
  have := regularLocus.isManifold hu hJu hne
  refine isPseudoholomorphic_iff.2 fun q ↦ ?_
  obtain ⟨z, rfl⟩ := regularMk_surjective q
  have hπ := isLocalDiffeomorph_regularMk hu hJu hne z
  have hu' : IsPseudoholomorphic (ofComplexManifold ℂ (regularSource I u)) J (u ∘ Subtype.val) :=
    hJu.comp (isPseudoholomorphic_ofComplexManifold_subtype_val _)
  -- Near `π° z`, `v` is `u` composed with the holomorphic local inverse `L` of `π°`, since every
  -- point there is `π°` of its image under `L`.
  refine ((isPseudoholomorphic_iff.1 hu' _).comp (isPseudoholomorphicAt_ofComplexManifold_iff.2
    (hπ.mdifferentiableAt_localInverse (by simp)))).congr_of_eventuallyEq ?_
  filter_upwards [hπ.localInverse_eventuallyEq_right] with q hq
  simp only [Function.comp_apply, id_eq] at hq ⊢
  conv_lhs => rw [← hq]
  exact curve_mk hu.continuous _

end CoincidentBranchQuotient

end TauCeti
