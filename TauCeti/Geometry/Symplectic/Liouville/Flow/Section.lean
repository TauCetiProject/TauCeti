/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Flow.BoundaryTime
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Symplectic.Liouville.Symplectization

/-!
# Sections of the Liouville flow

Let `Z` be a complete smooth vector field on `M` with flow `ψ` and skeleton
`𝔠 = TauCeti.liouvilleSkeleton Z`, for instance the Liouville field of a completion of a Liouville
domain (`TauCeti.IsLiouvilleCompletion`). A **section of the flow** (`TauCeti.IsLiouvilleSection`)
is an immersed hypersurface `ι : S → M` off the skeleton which is transverse to `Z` and meets every
trajectory off the skeleton exactly once. The boundary of every Liouville domain with completion `M`
is one (`TauCeti.IsLiouvilleCompletion.isLiouvilleSection`).

The definition allows `S` to have boundary. From here on `S` is a boundaryless manifold. The
flow-out `(t, s) ↦ ψₜ(ι s)` of a section is then a diffeomorphism from `ℝ × S` onto `M \ 𝔠`
(`TauCeti.IsLiouvilleSection.symplectizationPartialDiffeomorph`). Its inverse sends `x` to
`(c(x), π(x))`, where `ι (π x)` is the point at which the trajectory of `x` meets the section
(`TauCeti.IsLiouvilleSection.projection`) and `c(x)` is the time it takes to flow from there to `x`
(`TauCeti.IsLiouvilleSection.crossingTime`). When `Z` is the Liouville field of a Liouville form
`α`, the flow-out pulls `α` back to `eᵗ ι^* α`
(`TauCeti.mpullback_globalFlow_comp_eq_symplectization`), so it identifies `M \ 𝔠` with the
symplectization of `(S, ι^* α)`, and `ι^* α` is a contact form
(`TauCeti.IsLiouvilleSection.isContactForm_mpullback`).

Following the trajectories from one section `ι : S → M` to another, `ι' : S' → M`, is a
diffeomorphism `S ≃ S'` (`TauCeti.IsLiouvilleSection.transition`). So every section is a Liouville
graph over every other, `ι' ∘ e = j_f` with `j_f(s) = ψ_{log f(s)}(ι s)` for a smooth positive
function `f` (`TauCeti.IsLiouvilleSection.comp_transition`), and conversely every such graph is a
section (`TauCeti.IsLiouvilleSection.liouvilleGraph`). Since `j_f^* α = f ι^* α`, the transition
preserves the cooriented contact structures `ker ι^* α` and `ker ι'^* α`
(`TauCeti.IsLiouvilleSection.preservesCoorientation_transition`).

## Main definitions

* `TauCeti.IsLiouvilleSection J Z ι`: `ι` is a section of the flow of `Z` off its skeleton.
* `TauCeti.IsLiouvilleSection.projection`, `TauCeti.IsLiouvilleSection.crossingTime`: the point at
  which a trajectory meets the section, and the time from there.
* `TauCeti.IsLiouvilleSection.openProjection`: the projection to the section, as a map on the open
  submanifold off the skeleton.
* `TauCeti.IsLiouvilleSection.symplectizationPartialDiffeomorph`: the flow-out of a section, as a
  diffeomorphism from `ℝ × S` onto the complement of the skeleton.
* `TauCeti.IsLiouvilleSection.transition`: the diffeomorphism between two sections along the flow.
* `TauCeti.IsLiouvilleSection.transitionFactor`: the function whose Liouville graph over the first
  section is the second.

## Main results

* `TauCeti.IsLiouvilleCompletion.isLiouvilleSection`: the boundary of a Liouville domain is a
  section.
* `TauCeti.IsLiouvilleSection.isContactForm_mpullback`: the Liouville form restricts to a
  contact form on every section.
* `TauCeti.IsLiouvilleSection.mpullback_flowOf_comp`: the flow-out of a section pulls the symplectic
  form back to the symplectization form.
* `TauCeti.IsLiouvilleSection.mfderiv_openProjection_mfderiv_flowOf_comp`: in the coordinates
  `(t, s) ↦ ψₜ(ι s)` the differential of the projection to the section is the projection to `TS`.
* `TauCeti.IsLiouvilleSection.frequently_openProjection_eq`: on a completion, the projection to a
  section takes every value outside every compact set.
* `TauCeti.IsLiouvilleSection.comp_diffeomorph`: a section composed with a diffeomorphism is a
  section.
* `TauCeti.IsLiouvilleSection.comp_transition`, `TauCeti.IsLiouvilleSection.liouvilleGraph`,
  `TauCeti.IsLiouvilleSection.transitionFactor_liouvilleGraph`: the sections are the Liouville
  graphs of the smooth positive functions over a given one, and the function is recovered from the
  graph.
* `TauCeti.IsLiouvilleSection.transition_trans`,
  `TauCeti.IsLiouvilleSection.transitionFactor_trans`: the transitions between three sections
  compose, and their factors multiply.
* `TauCeti.IsLiouvilleSection.preservesCoorientation_transition`: the transition between two
  sections preserves the cooriented contact structures.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.2.
* J. Hedicke, E. Shelukhin, *Non-orderability and the contact Hofer norm*, Duke Math. J. 175
  (2026), Section 2.3.
-/

public section

open Filter Function Module Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}
  {E'' H'' S' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J' : ModelWithCorners ℝ E'' H''} [TopologicalSpace S'] [ChartedSpace H'' S'] {ι' : S' → M}

/-- A smooth map `ι : S → M` is a **section of the flow** of the vector field `Z` off its skeleton
when it is an immersed hypersurface in the complement of the skeleton, transverse to `Z`, which
meets every trajectory off the skeleton exactly once. For the Liouville field of a completion, the
boundary of every Liouville domain with that completion is a section
(`TauCeti.IsLiouvilleCompletion.isLiouvilleSection`). It follows that `ι` is injective
(`TauCeti.IsLiouvilleSection.injective`).

The manifold `S` may have boundary, but the main results assume that it has none: the interval
`[0, 2π)`, wrapped once around the unit circle of `ℂ`, is a section of the flow of the radial field
whose flow-out is not a diffeomorphism. -/
structure IsLiouvilleSection (J : ModelWithCorners ℝ E' H') (Z : (x : M) → TangentSpace I x)
    (ι : S → M) : Prop where
  /-- A section is smooth. -/
  contMDiff : ContMDiff J I (⊤ : ℕ∞) ι
  /-- A section is an immersion. -/
  injective_mfderiv (s : S) : Injective (mfderiv J I ι s)
  /-- A section is a hypersurface. -/
  finrank_eq : finrank ℝ E = finrank ℝ E' + 1
  /-- A section is transverse to the vector field. -/
  isTransverseAlong : IsTransverseAlong J Z ι
  /-- A section lies off the skeleton. -/
  notMem_liouvilleSkeleton (s : S) : ι s ∉ liouvilleSkeleton Z
  /-- A section meets every trajectory off the skeleton exactly once. -/
  existsUnique_flowOf_eq {x : M} (hx : x ∉ liouvilleSkeleton Z) : ∃! s, ∃ t, flowOf Z t (ι s) = x

namespace IsLiouvilleSection

/-! ### The projection to a section and the crossing time -/

section Projection

variable (hσ : IsLiouvilleSection J Z ι)

/-- The **projection to a section** of the flow: the parameter of the point at which the
trajectory of a point off the skeleton meets the section. -/
noncomputable def projection (x : ↥(liouvilleSkeleton Z)ᶜ) : S :=
  (hσ.existsUnique_flowOf_eq x.property).choose

/-- The **crossing time** of a point `x` off the skeleton for a section of the flow: the time it
takes to flow from the section to `x`, so that `ψ_{c(x)}(ι (π x)) = x`. For the boundary of a
Liouville domain it is the boundary time (`TauCeti.liouvilleBoundaryTime`). -/
noncomputable def crossingTime (x : ↥(liouvilleSkeleton Z)ᶜ) : ℝ :=
  (hσ.existsUnique_flowOf_eq x.property).choose_spec.1.choose

-- Not a `simp` lemma: `flowOf_apply` rewrites the left-hand side.
/-- Flowing from the section for the crossing time of `x` gives `x` back. -/
theorem flowOf_crossingTime_projection (x : ↥(liouvilleSkeleton Z)ᶜ) :
    flowOf Z (hσ.crossingTime x) (ι (hσ.projection x)) = x :=
  (hσ.existsUnique_flowOf_eq x.property).choose_spec.1.choose_spec

/-- The projection of `x` to a section is `s` exactly when `x` lies on the trajectory of `ι s`. -/
theorem projection_eq_iff {x : ↥(liouvilleSkeleton Z)ᶜ} {s : S} :
    hσ.projection x = s ↔ ∃ t, flowOf Z t (ι s) = x :=
  ⟨by rintro rfl; exact ⟨_, hσ.flowOf_crossingTime_projection x⟩,
    fun hs ↦ (hσ.existsUnique_flowOf_eq x.property).unique
      ⟨_, hσ.flowOf_crossingTime_projection x⟩ hs⟩

/-- A point of the section projects to its own parameter. -/
@[simp]
theorem projection_apply (s : S) : hσ.projection ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ = s :=
  hσ.projection_eq_iff.2 ⟨0, flowOf_zero Z _⟩

/-- **The projection to a section on the open submanifold off the skeleton**: the map
`TauCeti.IsLiouvilleSection.projection`, with domain a manifold, so that it has a differential. -/
noncomputable def openProjection (x : liouvilleSkeletonCompl Z) : S :=
  hσ.projection ⟨x, notMem_liouvilleSkeleton_of_mem_liouvilleSkeletonCompl x.property⟩

/-- The value of the projection on the open submanifold off the skeleton. -/
theorem openProjection_apply (x : liouvilleSkeletonCompl Z) :
    hσ.openProjection x =
      hσ.projection ⟨x, notMem_liouvilleSkeleton_of_mem_liouvilleSkeletonCompl x.property⟩ :=
  (rfl)

/-- A point of the section, in the open submanifold off the skeleton, projects to its own
parameter. -/
@[simp]
theorem openProjection_mk {s : S} (hx : ι s ∈ liouvilleSkeletonCompl Z) :
    hσ.openProjection ⟨ι s, hx⟩ = s :=
  (hσ.openProjection_apply _).trans (hσ.projection_apply s)

-- Not a `simp` lemma: `flowOf_apply` rewrites the left-hand side.
/-- The projection to a section sends the point `ψₜ(ι s)` of the flow-out to `s`. -/
theorem openProjection_flowOf {t : ℝ} {s : S} (hx : flowOf Z t (ι s) ∈ liouvilleSkeletonCompl Z) :
    hσ.openProjection ⟨_, hx⟩ = s :=
  (hσ.openProjection_apply _).trans (hσ.projection_eq_iff.2 ⟨t, rfl⟩)

include hσ in
/-- A manifold whose vector field has a section is finite-dimensional. -/
theorem finiteDimensional : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_eq_succ hσ.finrank_eq

include hσ in
/-- A section is injective. -/
theorem injective : Injective ι := fun s s' hs ↦ by
  rw [← hσ.projection_apply s, ← hσ.projection_apply s']
  simp only [hs]

end Projection

/-! ### The projection and the crossing time along the flow -/

section Flow

variable [IsManifold I 1 M] [T2Space M]
  (hσ : IsLiouvilleSection J Z ι) (hσ' : IsLiouvilleSection J' Z ι')
  (hZ : ContMDiff I I.tangent 1 (T% Z)) (hc : IsCompleteVectorField Z)

include hσ hZ hc in
/-- **The flow is free along a section**: the flow-out `(t, s) ↦ ψₜ(ι s)` of a section is
injective. -/
theorem injective_flowOf_comp : Injective fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2) := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ hp
  dsimp only at hp
  obtain rfl := (hσ.existsUnique_flowOf_eq ((flowOf_mem_liouvilleSkeleton_iff hZ t).not.2
    (hσ.notMem_liouvilleSkeleton s))).unique ⟨t, rfl⟩ ⟨t', hp.symm⟩
  -- Otherwise `ι s` would be a periodic point, and so lie in the skeleton.
  by_contra hne
  refine hσ.notMem_liouvilleSkeleton s (mem_liouvilleSkeleton_of_flowOf_eq hZ
    (hc.mem_flowDomain (-t' + t) _) ?_ fun h0 ↦ hne ?_)
  · rw [← flowOf_flowOf hZ hc, hp, flowOf_flowOf hZ hc, neg_add_cancel, flowOf_zero Z]
  · rw [neg_add_eq_zero.1 h0]

include hσ hZ in
/-- **The complement of the skeleton is the flow-out of a section.** -/
theorem range_flowOf_comp :
    range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) = (liouvilleSkeleton Z)ᶜ := by
  refine Subset.antisymm (range_subset_iff.2 fun p ↦ ?_) fun x hx ↦
    ⟨(hσ.crossingTime ⟨x, hx⟩, hσ.projection ⟨x, hx⟩), hσ.flowOf_crossingTime_projection ⟨x, hx⟩⟩
  exact (flowOf_mem_liouvilleSkeleton_iff hZ p.1).not.2 (hσ.notMem_liouvilleSkeleton p.2)

include hZ hc in
/-- The crossing time and the projection of `x` are the only pair `(t, s)` with
`ψₜ(ι s) = x`. -/
theorem flowOf_eq_iff {x : ↥(liouvilleSkeleton Z)ᶜ} {t : ℝ} {s : S} :
    flowOf Z t (ι s) = x ↔ hσ.crossingTime x = t ∧ hσ.projection x = s := by
  rw [← hσ.flowOf_crossingTime_projection x, eq_comm (a := flowOf Z t (ι s)),
    (hσ.injective_flowOf_comp hZ hc).eq_iff (a := (_, _)) (b := (t, s)), Prod.mk.injEq]

include hZ hc in
/-- Flowing `x` back for its crossing time gives the point of the section on its trajectory. -/
theorem flowOf_neg_crossingTime (x : ↥(liouvilleSkeleton Z)ᶜ) :
    flowOf Z (-hσ.crossingTime x) x = ι (hσ.projection x) := by
  conv_lhs => rw [← hσ.flowOf_crossingTime_projection x]
  exact flowOf_neg_flowOf hZ (hc.mem_flowDomain _ _)

include hZ hc in
/-- **The projection to a section is constant along the flow.** -/
theorem projection_flowOf (x : ↥(liouvilleSkeleton Z)ᶜ) {t : ℝ}
    (hx : flowOf Z t x ∉ liouvilleSkeleton Z) :
    hσ.projection ⟨flowOf Z t x, hx⟩ = hσ.projection x :=
  hσ.projection_eq_iff.2 ⟨t + hσ.crossingTime x, by
    rw [← flowOf_flowOf hZ hc, hσ.flowOf_crossingTime_projection]⟩

include hZ hc in
/-- **The crossing time grows at unit speed along the flow**: `c(ψₜ(x)) = c(x) + t`. -/
theorem crossingTime_flowOf (x : ↥(liouvilleSkeleton Z)ᶜ) {t : ℝ}
    (hx : flowOf Z t x ∉ liouvilleSkeleton Z) :
    hσ.crossingTime ⟨flowOf Z t x, hx⟩ = hσ.crossingTime x + t :=
  ((hσ.flowOf_eq_iff hZ hc (s := hσ.projection x)).1 (by
    rw [add_comm, ← flowOf_flowOf hZ hc, hσ.flowOf_crossingTime_projection])).1

include hZ hc in
/-- The crossing time of a point of the section is `0`. -/
theorem crossingTime_apply (s : S) :
    hσ.crossingTime ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ = 0 :=
  ((hσ.flowOf_eq_iff hZ hc).1 (flowOf_zero Z _)).1

/-- The **transition factor** between two sections `ι : S → M` and `ι' : S' → M` of the flow: the
positive function `f` on `S` whose Liouville graph `s ↦ ψ_{log f(s)}(ι s)` is the second section
(`TauCeti.IsLiouvilleSection.comp_transition`). For a Liouville field with Liouville form `α` it is
the ratio of the contact forms `ι'^* α` and `ι^* α`
(`TauCeti.IsLiouvilleSection.mpullback_transition_mpullback_apply`). -/
noncomputable def transitionFactor (s : S) : ℝ :=
  Real.exp (-hσ'.crossingTime ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩)

omit [IsManifold I 1 M] [T2Space M] in
/-- The transition factor is `e^{-c'}`, for the crossing time `c'` of the second section. -/
theorem transitionFactor_def (s : S) :
    hσ.transitionFactor hσ' s =
      Real.exp (-hσ'.crossingTime ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩) :=
  (rfl)

omit [IsManifold I 1 M] [T2Space M] in
/-- The transition factor is positive. -/
theorem transitionFactor_pos (s : S) : 0 < hσ.transitionFactor hσ' s :=
  Real.exp_pos _

include hZ hc in
/-- The transition factor from a section to itself is `1`. -/
theorem transitionFactor_self (s : S) : hσ.transitionFactor hσ s = 1 := by
  rw [transitionFactor_def, hσ.crossingTime_apply hZ hc, neg_zero, Real.exp_zero]

include hσ hZ hc in
/-- **The Liouville graph over a section determines the positive function.** -/
theorem liouvilleGraph_inj {f g : S → ℝ} (hf : ∀ s, 0 < f s) (hg : ∀ s, 0 < g s) :
    TauCeti.liouvilleGraph Z ι f = TauCeti.liouvilleGraph Z ι g ↔ f = g := by
  refine ⟨fun hfg ↦ funext fun s ↦ ?_, congrArg _⟩
  have := congrFun hfg s
  rw [liouvilleGraph_apply, liouvilleGraph_apply] at this
  exact Real.log_injOn_pos (hf s) (hg s) (Prod.ext_iff.1 (hσ.injective_flowOf_comp hZ hc
    (a₁ := (Real.log (f s), s)) (a₂ := (Real.log (g s), s)) this)).1

end Flow

/-! ### The flow-out of a section -/

section FlowOut

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  (hσ : IsLiouvilleSection J Z ι) (hσ' : IsLiouvilleSection J' Z ι')
  (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z)) (hc : IsCompleteVectorField Z)

include hc in
omit [BoundarylessManifold I M] in
/-- **For the boundary of a Liouville domain, the crossing time is the boundary time.** The manifold
need not be a completion of the domain. -/
theorem crossingTime_eq_liouvilleBoundaryTime {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    {W : Set M} (h : IsLiouvilleDomain ω α W) (hZα : RoughForm.interior Z ω.val = α.val)
    (hιW : range ι ⊆ frontier W) (x : ↥(liouvilleSkeleton Z)ᶜ) :
    hσ.crossingTime x = liouvilleBoundaryTime Z W x := by
  conv_rhs => rw [← hσ.flowOf_crossingTime_projection x]
  rw [h.liouvilleBoundaryTime_flowOf_of_mem_frontier hZα hc (hιW (mem_range_self _))]

include hσ hZ hc in
/-- **A Liouville graph over a section is a section**: if `ι` is a section and `f` is a smooth
nowhere vanishing function on `S`, for instance a positive one, then `s ↦ ψ_{log f(s)}(ι s)` is a
section. -/
theorem liouvilleGraph {f : S → ℝ} (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f) (hf₀ : ∀ s, f s ≠ 0) :
    IsLiouvilleSection J Z (TauCeti.liouvilleGraph Z ι f) := by
  have := hσ.finiteDimensional
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  have hιd := hσ.contMDiff.mdifferentiable (by simp)
  have hfd := hf.mdifferentiable (by simp)
  refine ⟨contMDiff_liouvilleGraph le_top hZ hc hσ.contMDiff hf hf₀,
    fun s ↦ injective_mfderiv_liouvilleGraph hZ1 hc (hιd s) (hfd s) (hf₀ s)
      (hσ.injective_mfderiv s) hσ.isTransverseAlong, hσ.finrank_eq,
    isTransverseAlong_liouvilleGraph hZ1 hc hιd hfd hf₀ hσ.injective_mfderiv
      hσ.isTransverseAlong, fun s ↦ ?_, fun {x} hx ↦ ?_⟩
  · rw [liouvilleGraph_apply, flowOf_mem_liouvilleSkeleton_iff hZ1]
    exact hσ.notMem_liouvilleSkeleton s
  · -- The graph meets the same trajectories as `ι`, at the same parameters.
    refine (existsUnique_congr fun s ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t - Real.log (f s), ?_⟩, fun ⟨t, ht⟩ ↦
      ⟨t + Real.log (f s), ?_⟩⟩).1 (hσ.existsUnique_flowOf_eq hx)
    · rw [liouvilleGraph_apply, flowOf_flowOf hZ1 hc, sub_add_cancel, ht]
    · rwa [liouvilleGraph_apply, flowOf_flowOf hZ1 hc] at ht

/-- **The transition factor from a section to a Liouville graph over it is the function**: a smooth
positive function is recovered from its Liouville graph. -/
@[simp]
theorem transitionFactor_liouvilleGraph {f : S → ℝ} (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f)
    (hf₀ : ∀ s, 0 < f s) :
    hσ.transitionFactor (hσ.liouvilleGraph hZ hc hf fun s ↦ (hf₀ s).ne') = f := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  refine funext fun s ↦ ?_
  have hgr := hσ.liouvilleGraph hZ hc hf fun s ↦ (hf₀ s).ne'
  rw [transitionFactor_def, ((hgr.flowOf_eq_iff hZ1 hc (t := -Real.log (f s)) (s := s)).1
    (by rw [liouvilleGraph_apply, flowOf_neg_flowOf hZ1 (hc.mem_flowDomain _ _)])).1, neg_neg,
    Real.exp_log (hf₀ s)]

variable [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
  [IsManifold J' (⊤ : ℕ∞) S'] [BoundarylessManifold J' S']

include hσ hZ hc in
/-- The flow-out `(t, s) ↦ ψₜ(ι s)` of a section is a local diffeomorphism `ℝ × S → M`. -/
theorem isLocalDiffeomorph_flowOf_comp :
    IsLocalDiffeomorph (𝓘(ℝ).prod J) I (⊤ : ℕ∞) fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2) := by
  have := hσ.finiteDimensional
  rw [flowOf_eq_globalFlow (hZ.of_le (by simp)) hc]
  exact isLocalDiffeomorph_globalFlow_comp hc le_top hZ hσ.contMDiff hσ.injective_mfderiv
    hσ.isTransverseAlong hσ.finrank_eq

/-- **The complement of the skeleton is the symplectization of a section.** Let `Z` be a complete
smooth vector field with flow `ψ`, and let `ι : S → M` be a section of the flow, with `S`
boundaryless. Then `(t, s) ↦ ψₜ(ι s)` is a diffeomorphism from `ℝ × S` onto the complement of the
skeleton. For a Liouville field it pulls the Liouville form `α` back to `eᵗ ι^* α`
(`TauCeti.mpullback_globalFlow_comp_eq_symplectization`), and for the boundary of a Liouville domain
it is the all-times version of
`TauCeti.IsLiouvilleCompletion.cylindricalEndPartialDiffeomorph` (`(0, ∞) × S ≅ M \ W`). -/
noncomputable def symplectizationPartialDiffeomorph [Nonempty S] :
    PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M (⊤ : ℕ∞) :=
  ((hσ.isLocalDiffeomorph_flowOf_comp hZ hc).isLocalDiffeomorphOn _).partialDiffeomorphOfInjOn
    isOpen_univ (hσ.injective_flowOf_comp (hZ.of_le (by simp)) hc).injOn

/-- The diffeomorphism `symplectizationPartialDiffeomorph` is the flow-out of the section. -/
@[simp]
theorem coe_symplectizationPartialDiffeomorph [Nonempty S] :
    ⇑(hσ.symplectizationPartialDiffeomorph hZ hc) = fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2) :=
  IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..

/-- The source of `symplectizationPartialDiffeomorph` is the whole symplectization `ℝ × S`. -/
@[simp]
theorem symplectizationPartialDiffeomorph_source [Nonempty S] :
    (hσ.symplectizationPartialDiffeomorph hZ hc).source = univ :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..

/-- The target of `symplectizationPartialDiffeomorph` is the complement of the skeleton. -/
@[simp]
theorem symplectizationPartialDiffeomorph_target [Nonempty S] :
    (hσ.symplectizationPartialDiffeomorph hZ hc).target = (liouvilleSkeleton Z)ᶜ := by
  rw [symplectizationPartialDiffeomorph,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, image_univ,
    hσ.range_flowOf_comp (hZ.of_le (by simp))]

/-- **The inverse of the flow-out of a section** sends a point off the skeleton to its crossing time
and its projection to the section. The left-hand side is the `simp` normal form of `Φ.symm x` for a
partial diffeomorphism `Φ` (`PartialDiffeomorph.symm_toPartialEquiv`), so `simp` computes `Φ.symm x`
as well. -/
@[simp]
theorem symplectizationPartialDiffeomorph_symm_apply [Nonempty S] {x : M}
    (hx : x ∉ liouvilleSkeleton Z) :
    (hσ.symplectizationPartialDiffeomorph hZ hc).toPartialEquiv.symm x =
      (hσ.crossingTime ⟨x, hx⟩, hσ.projection ⟨x, hx⟩) := by
  have hΦ := (hσ.symplectizationPartialDiffeomorph hZ hc).apply_symm_apply (y := x)
    (by rwa [symplectizationPartialDiffeomorph_target])
  rw [coe_symplectizationPartialDiffeomorph] at hΦ
  exact Prod.ext_iff.2 (((hσ.flowOf_eq_iff (x := ⟨x, hx⟩) (hZ.of_le (by simp)) hc).1 hΦ).imp
    Eq.symm Eq.symm)

variable {E₁ H₁ N : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N] {g : N → M}
  {m : ℕ∞}

include hZ hc in
/-- The crossing time and the projection to a section are smooth off the skeleton: their composites
with a `C^m` map `g : N → M` which avoids the skeleton are `C^m`. -/
theorem contMDiff_crossingTime_prodMk_projection_comp (hg : ContMDiff K I m g)
    (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) :
    ContMDiff K (𝓘(ℝ).prod J) m
      fun n ↦ (hσ.crossingTime ⟨g n, hgZ n⟩, hσ.projection ⟨g n, hgZ n⟩) := by
  intro n
  have : Nonempty S := ⟨hσ.projection ⟨g n, hgZ n⟩⟩
  set Φ := hσ.symplectizationPartialDiffeomorph hZ hc
  have hΦ : ContMDiffAt I (𝓘(ℝ).prod J) (⊤ : ℕ∞) Φ.symm (g n) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds
      (by rw [symplectizationPartialDiffeomorph_target]; exact hgZ n))
  refine ((hΦ.of_le (by exact_mod_cast le_top)).comp n (hg n)).congr_of_eventuallyEq
    (.of_forall fun n' ↦ ?_)
  rw [comp_apply, PartialDiffeomorph.symm_toPartialEquiv,
    hσ.symplectizationPartialDiffeomorph_symm_apply hZ hc (hgZ n')]

include hZ hc in
/-- The projection to a section is smooth off the skeleton: its composite with a `C^m` map
`g : N → M` which avoids the skeleton is `C^m`. -/
theorem contMDiff_projection_comp (hg : ContMDiff K I m g)
    (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) :
    ContMDiff K J m fun n ↦ hσ.projection ⟨g n, hgZ n⟩ :=
  contMDiff_snd.comp (hσ.contMDiff_crossingTime_prodMk_projection_comp hZ hc hg hgZ)

include hZ hc in
/-- The crossing time of a section is smooth off the skeleton: its composite with a `C^m` map
`g : N → M` which avoids the skeleton is `C^m`. -/
theorem contMDiff_crossingTime_comp (hg : ContMDiff K I m g)
    (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) :
    ContMDiff K 𝓘(ℝ) m fun n ↦ hσ.crossingTime ⟨g n, hgZ n⟩ :=
  contMDiff_fst.comp (hσ.contMDiff_crossingTime_prodMk_projection_comp hZ hc hg hgZ)

include hσ hZ hc in
/-- The complement of the skeleton is open when the flow has a section: it is the range of the
flow-out, a local diffeomorphism. -/
theorem isOpen_compl_liouvilleSkeleton : IsOpen (liouvilleSkeleton Z)ᶜ := by
  rw [← hσ.range_flowOf_comp (hZ.of_le (by simp))]
  exact (hσ.isLocalDiffeomorph_flowOf_comp hZ hc).isOpen_range

include hZ hc in
/-- The projection to a boundaryless section is smooth on the open submanifold off the skeleton. -/
theorem contMDiff_openProjection : ContMDiff I J (⊤ : ℕ∞) hσ.openProjection :=
  hσ.contMDiff_projection_comp hZ hc contMDiff_subtypeVal
    fun x ↦ notMem_liouvilleSkeleton_of_mem_liouvilleSkeletonCompl x.property

include hZ hc in
/-- The differential of the projection to a boundaryless section undoes the flow-out
`(t, s) ↦ ψₜ(ι s)`: it sends the image of a tangent vector of `ℝ × S` to its component along `S`. -/
theorem mfderiv_openProjection_mfderiv_flowOf_comp {p : ℝ × S}
    (hp : flowOf Z p.1 (ι p.2) ∈ liouvilleSkeletonCompl Z)
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    mfderiv I J hσ.openProjection ⟨_, hp⟩
      ((Manifold.tangentSpaceOpenEquiv (I := I) ⟨_, hp⟩).symm
        (mfderiv (𝓘(ℝ).prod J) I (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) p v)) =
      (Manifold.tangentSpaceProdEquiv p v).2 := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  have hmem (p : ℝ × S) : flowOf Z p.1 (ι p.2) ∉ liouvilleSkeleton Z :=
    (flowOf_mem_liouvilleSkeleton_iff hZ1 p.1).not.2 (hσ.notMem_liouvilleSkeleton p.2)
  have hcl := isOpen_compl_iff.1 (hσ.isOpen_compl_liouvilleSkeleton hZ hc)
  let g : ℝ × S → liouvilleSkeletonCompl Z := fun p ↦
    ⟨_, (mem_liouvilleSkeletonCompl_iff_notMem hcl).2 (hmem p)⟩
  have hg : ContMDiff (𝓘(ℝ).prod J) I (⊤ : ℕ∞) g :=
    (ContMDiff.subtypeVal_comp_iff _ g).1 (hσ.isLocalDiffeomorph_flowOf_comp hZ hc).contMDiff
  have hval : mfderiv (𝓘(ℝ).prod J) I (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) p v =
      Manifold.tangentSpaceOpenEquiv (I := I) (g p) (mfderiv (𝓘(ℝ).prod J) I g p v) :=
    (Manifold.mfderiv_subtype_val_comp_apply (f := g) v).trans
      (Manifold.tangentSpaceOpenEquiv_apply _ _).symm
  have hsnd : hσ.openProjection ∘ g = Prod.snd :=
    funext fun p ↦ hσ.openProjection_flowOf (g p).property
  rw [hval, ContinuousLinearEquiv.symm_apply_apply, ← mfderiv_comp_apply p
    ((hσ.contMDiff_openProjection hZ hc).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp)), hsnd, mfderiv_snd_apply, Manifold.tangentSpaceProdEquiv_apply]

include hZ hc in
/-- The projection to a section is continuous on the complement of the skeleton. -/
theorem continuous_projection : Continuous hσ.projection :=
  (hσ.contMDiff_projection_comp hZ hc (m := 0) (contMDiff_subtypeVal
    (U := ⟨_, hσ.isOpen_compl_liouvilleSkeleton hZ hc⟩)) fun x ↦ x.property).continuous

include hZ hc in
/-- The crossing time of a section is continuous on the complement of the skeleton. -/
theorem continuous_crossingTime : Continuous hσ.crossingTime :=
  (hσ.contMDiff_crossingTime_comp hZ hc (m := 0) (contMDiff_subtypeVal
    (U := ⟨_, hσ.isOpen_compl_liouvilleSkeleton hZ hc⟩)) fun x ↦ x.property).continuous

/-! ### The transition between two sections -/

/-- **The transition between two sections of the flow** of a complete smooth vector field: the
diffeomorphism `S ≃ S'`, for `S` and `S'` boundaryless, which follows the trajectory of a point of
the first section to the second. -/
noncomputable def transition : S ≃ₘ^(⊤ : ℕ∞)⟮J, J'⟯ S' where
  toFun s := hσ'.projection ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩
  invFun s := hσ.projection ⟨ι' s, hσ'.notMem_liouvilleSkeleton s⟩
  left_inv s := hσ.projection_eq_iff.2 ⟨_,
    hσ'.flowOf_neg_crossingTime (hZ.of_le (by simp)) hc ⟨ι s, _⟩⟩
  right_inv s := hσ'.projection_eq_iff.2 ⟨_,
    hσ.flowOf_neg_crossingTime (hZ.of_le (by simp)) hc ⟨ι' s, _⟩⟩
  contMDiff_toFun := hσ'.contMDiff_projection_comp hZ hc hσ.contMDiff _
  contMDiff_invFun := hσ.contMDiff_projection_comp hZ hc hσ'.contMDiff _

/-- The transition sends a point of the first section to its projection to the second. -/
@[simp]
theorem transition_apply (s : S) :
    hσ.transition hσ' hZ hc s = hσ'.projection ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ :=
  (rfl)

/-- The transition from the second section to the first is the inverse of the transition from the
first to the second. -/
@[simp]
theorem transition_symm : (hσ.transition hσ' hZ hc).symm = hσ'.transition hσ hZ hc :=
  (rfl)

/-- The transition from a section to itself is the identity. -/
@[simp]
theorem transition_self : hσ.transition hσ hZ hc = Diffeomorph.refl J S (⊤ : ℕ∞) :=
  Diffeomorph.ext fun s ↦ hσ.projection_apply s

/-- The transition from a section to a Liouville graph over it is the identity of the parameters. -/
@[simp]
theorem transition_liouvilleGraph {f : S → ℝ} (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f)
    (hf₀ : ∀ s, f s ≠ 0) :
    hσ.transition (hσ.liouvilleGraph hZ hc hf hf₀) hZ hc = Diffeomorph.refl J S (⊤ : ℕ∞) :=
  Diffeomorph.ext fun s ↦ (hσ.liouvilleGraph hZ hc hf hf₀).projection_eq_iff.2
    ⟨-Real.log (f s), by
      rw [liouvilleGraph_apply]
      exact flowOf_neg_flowOf (hZ.of_le (by simp)) (hc.mem_flowDomain _ _)⟩

section Composition

variable {E₃ H₃ S₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {J₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace S₃] [ChartedSpace H₃ S₃] {ι₃ : S₃ → M}
  [IsManifold J₃ (⊤ : ℕ∞) S₃] [BoundarylessManifold J₃ S₃] (hσ₃ : IsLiouvilleSection J₃ Z ι₃)

/-- The transitions between three sections compose: following the trajectories from the first
section to the second and then to the third is following them from the first to the third. -/
@[simp]
theorem transition_trans :
    (hσ.transition hσ' hZ hc).trans (hσ'.transition hσ₃ hZ hc) = hσ.transition hσ₃ hZ hc := by
  refine Diffeomorph.ext fun s ↦ ?_
  simp only [Diffeomorph.coe_trans, comp_apply, transition_apply]
  -- The point `ι' (π' (ι s))` lies on the trajectory of `ι s`, along which `π₃` is constant.
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  simp only [← hσ'.flowOf_neg_crossingTime hZ1 hc,
    hσ₃.projection_flowOf hZ1 hc ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩]

end Composition

omit [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S] in
include hZ hc in
/-- The transition factor is smooth. -/
theorem contMDiff_transitionFactor :
    ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (hσ.transitionFactor hσ') :=
  Real.contDiff_exp.contMDiff.comp (hσ'.contMDiff_crossingTime_comp hZ hc hσ.contMDiff _).neg

/-- **The transition factors between three sections multiply** along the transition from the first
section to the second. -/
theorem transitionFactor_trans {E₃ H₃ S₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {J₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace S₃]
    [ChartedSpace H₃ S₃] {ι₃ : S₃ → M} (hσ₃ : IsLiouvilleSection J₃ Z ι₃) (s : S) :
    hσ.transitionFactor hσ₃ s =
      hσ.transitionFactor hσ' s * hσ'.transitionFactor hσ₃ (hσ.transition hσ' hZ hc s) := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  simp only [transitionFactor_def, transition_apply, ← hσ'.flowOf_neg_crossingTime hZ1 hc,
    hσ₃.crossingTime_flowOf hZ1 hc ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩, ← Real.exp_add,
    neg_add_rev, neg_neg, neg_add_cancel_left]

-- Not a `simp` lemma: `transition_apply` rewrites the left-hand side.
/-- The transition factor in the opposite direction is the inverse, along the transition. -/
theorem transitionFactor_transition (s : S) :
    hσ'.transitionFactor hσ (hσ.transition hσ' hZ hc s) = (hσ.transitionFactor hσ' s)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    rw [← hσ.transitionFactor_trans hσ' hZ hc hσ, hσ.transitionFactor_self (hZ.of_le (by simp)) hc]

/-- **Every section is a Liouville graph over every other**: along the transition, the second
section is the Liouville graph of the transition factor over the first. -/
theorem comp_transition :
    ι' ∘ hσ.transition hσ' hZ hc = TauCeti.liouvilleGraph Z ι (hσ.transitionFactor hσ') := by
  funext s
  rw [comp_apply, liouvilleGraph_apply, transitionFactor_def, Real.log_exp, transition_apply]
  exact (hσ'.flowOf_neg_crossingTime (hZ.of_le (by simp)) hc
    ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩).symm

end FlowOut

/-! ### The projection to a section near infinity -/

/-- **The projection to a section takes every value outside every compact set** of a completion,
since the trajectories off the skeleton escape to infinity. -/
theorem frequently_openProjection_eq [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
    [I.Boundaryless] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
    (hσ : IsLiouvilleSection J Z ι) (h : IsLiouvilleCompletion ω α W)
    (hZα : RoughForm.interior Z ω.val = α.val) (s : S) :
    ∃ᶠ x in cocompact M, ∃ hx : x ∈ liouvilleSkeletonCompl Z,
      hσ.openProjection ⟨x, hx⟩ = s := by
  refine (h.frequently_exists_flowOf_eq hZα (hσ.notMem_liouvilleSkeleton s)).mono ?_
  rintro _ ⟨hx, t, rfl⟩
  exact ⟨hx, hσ.openProjection_flowOf hx⟩

/-! ### Reparametrization of a section -/

section Reparametrization

variable {J₁ : ModelWithCorners ℝ E' H''} {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H'' S₁]
  (hσ : IsLiouvilleSection J Z ι) (e : S₁ ≃ₘ^(⊤ : ℕ∞)⟮J₁, J⟯ S)

include hσ in
/-- **A reparametrized section is a section**: if `ι : S → M` is a section of the flow and
`e : S₁ ≃ S` is a diffeomorphism, with `S₁` modelled on the same vector space as `S`, then `ι ∘ e`
is a section of the flow. -/
theorem comp_diffeomorph : IsLiouvilleSection J₁ Z (ι ∘ e) := by
  have hd (s : S₁) : mfderiv J₁ I (ι ∘ e) s = (mfderiv J I ι (e s)).comp (mfderiv J₁ J e s) :=
    mfderiv_comp s (hσ.contMDiff.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) _)
  refine ⟨hσ.contMDiff.comp e.contMDiff, fun s ↦ ?_, hσ.finrank_eq,
    isTransverseAlong_iff.2 fun s ↦ ?_, fun s ↦ hσ.notMem_liouvilleSkeleton _, fun {x} hx ↦ ?_⟩
  · rw [hd]
    exact (hσ.injective_mfderiv _).comp (e.isInvertible_mfderiv (by simp)).injective
  · rw [hd]
    exact fun ⟨v, hv⟩ ↦ isTransverseAlong_iff.1 hσ.isTransverseAlong (e s)
      ⟨mfderiv J₁ J e s v, by
        simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, comp_apply]
          using hv⟩
  · exact e.bijective.existsUnique_iff.1 (hσ.existsUnique_flowOf_eq hx)

/-- The projection to a reparametrized section is the projection to the section, read in the new
parameter. -/
@[simp]
theorem projection_comp_diffeomorph (x : ↥(liouvilleSkeleton Z)ᶜ) :
    (hσ.comp_diffeomorph e).projection x = e.symm (hσ.projection x) :=
  (hσ.comp_diffeomorph e).projection_eq_iff.2
    ⟨hσ.crossingTime x, by
      simpa only [comp_apply, Diffeomorph.apply_symm_apply]
        using hσ.flowOf_crossingTime_projection x⟩

/-- The projection to a reparametrized section on the open submanifold off the skeleton is the
projection to the section, read in the new parameter. -/
@[simp]
theorem openProjection_comp_diffeomorph (x : liouvilleSkeletonCompl Z) :
    (hσ.comp_diffeomorph e).openProjection x = e.symm (hσ.openProjection x) := by
  rw [openProjection_apply, openProjection_apply, projection_comp_diffeomorph]

/-- Reparametrizing a section does not change the crossing time. -/
@[simp]
theorem crossingTime_comp_diffeomorph (x : ↥(liouvilleSkeleton Z)ᶜ) :
    (hσ.comp_diffeomorph e).crossingTime x = hσ.crossingTime x := by
  -- The chosen time depends only on the point at which the trajectory of `x` meets the section.
  have key (a b : M) (hab : a = b) (ha : ∃ t, flowOf Z t a = x) (hb : ∃ t, flowOf Z t b = x) :
      ha.choose = hb.choose := by
    subst hab
    rfl
  rw [crossingTime, crossingTime]
  exact key ((ι ∘ e) ((hσ.comp_diffeomorph e).projection x)) (ι (hσ.projection x))
    (by rw [comp_apply, projection_comp_diffeomorph, Diffeomorph.apply_symm_apply]) _ _

end Reparametrization

/-! ### The contact forms of the sections of a Liouville flow -/

section ContactForm

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
  [IsManifold J' (⊤ : ℕ∞) S'] [BoundarylessManifold J' S']
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  (hσ : IsLiouvilleSection J Z ι) (hσ' : IsLiouvilleSection J' Z ι')
  (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z)) (hc : IsCompleteVectorField Z)

omit [T2Space M] [I.Boundaryless] [BoundarylessManifold J S] in
include hσ in
/-- **The Liouville form restricts to a contact form on every section** of the Liouville flow. -/
theorem isContactForm_mpullback (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hZα : RoughForm.interior Z ω.val = α.val) :
    (SmoothForm.mpullback ι hσ.contMDiff α).IsContactForm :=
  hω.isContactForm_mpullback_of_interior_eq hσ.contMDiff hσ.injective_mfderiv
    hσ.finrank_eq.symm (fun s ↦ congrFun hα (ι s)) (z := fun s ↦ Z (ι s))
    (isTransverseAlong_iff.1 hσ.isTransverseAlong) fun s v ↦ by
      simpa only [RoughForm.interior_apply] using congrArg (fun β ↦ β (ι s) ![v]) hZα

include hσ in
/-- The flow-out of a section pulls the symplectic form back to the symplectization form. -/
theorem mpullback_flowOf_comp (hα : mextDeriv α.val = ω.val)
    (hZα : RoughForm.interior Z ω.val = α.val) :
    SmoothForm.mpullback (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2))
        (hσ.isLocalDiffeomorph_flowOf_comp hZ hc).contMDiff ω =
      mextDerivₗ (𝓘(ℝ).prod J) 1 (SmoothForm.mpullback ι hσ.contMDiff α).symplectization := by
  have := hσ.finiteDimensional
  have hω : ω = mextDerivₗ I 1 α := Subtype.ext (by rw [mextDerivₗ_apply, hα])
  rw [← mpullback_globalFlow_comp_mextDerivₗ hc hZ (hα ▸ hZα) hσ.contMDiff, ← hω]
  simp only [flowOf_eq_globalFlow (hZ.of_le (by simp)) hc]

/-- **The projection to a section pulls the contact form back to a positive multiple of the
Liouville form**: `(π ∘ g)^* ι^* α = e^{-c ∘ g} g^* α`, for the projection `π` and the crossing time
`c` of a section `ι` of the flow of a complete Liouville field, tested on a smooth map `g : N → M`
which avoids the skeleton. -/
theorem mpullback_projection_comp_mpullback_apply {E₁ H₁ N : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N]
    [ChartedSpace H₁ N] [IsManifold K (⊤ : ℕ∞) N] {g : N → M} (hα : mextDeriv α.val = ω.val)
    (hZα : RoughForm.interior Z ω.val = α.val) (hg : ContMDiff K I (⊤ : ℕ∞) g)
    (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) (n : N) :
    (SmoothForm.mpullback _ (hσ.contMDiff_projection_comp hZ hc hg hgZ)
      (SmoothForm.mpullback ι hσ.contMDiff α)).val n =
      Real.exp (-hσ.crossingTime ⟨g n, hgZ n⟩) • (SmoothForm.mpullback g hg α).val n := by
  have := hσ.finiteDimensional
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  have hf := Real.contDiff_exp.contMDiff.comp (hσ.contMDiff_crossingTime_comp hZ hc hg hgZ).neg
  -- `ι ∘ π ∘ g` is the Liouville graph of `e^{-c ∘ g}` over `g`.
  have hgraph : ι ∘ (fun n ↦ hσ.projection ⟨g n, hgZ n⟩) =
      TauCeti.liouvilleGraph Z g fun n ↦ Real.exp (-hσ.crossingTime ⟨g n, hgZ n⟩) := by
    funext n
    rw [comp_apply, liouvilleGraph_apply, Real.log_exp]
    exact (hσ.flowOf_neg_crossingTime hZ1 hc ⟨g n, hgZ n⟩).symm
  rw [SmoothForm.mpullback_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hgraph]
  exact mpullback_liouvilleGraph_apply hZ1 α.mdifferentiable hα hZα (hc.mem_flowDomain _ _)
    (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) (Real.exp_pos _)

/-- **The contact forms of two sections differ by the transition factor**: `e^* ι'^* α = f ι^* α`
for the transition `e` and the transition factor `f` between sections of a Liouville flow. -/
theorem mpullback_transition_mpullback_apply (hα : mextDeriv α.val = ω.val)
    (hZα : RoughForm.interior Z ω.val = α.val) (s : S) :
    (SmoothForm.mpullback (hσ.transition hσ' hZ hc) (hσ.transition hσ' hZ hc).contMDiff
      (SmoothForm.mpullback ι' hσ'.contMDiff α)).val s =
      hσ.transitionFactor hσ' s • (SmoothForm.mpullback ι hσ.contMDiff α).val s := by
  rw [transitionFactor_def]
  -- The transition is defined as the projection to the second section, composed with `ι`.
  exact hσ'.mpullback_projection_comp_mpullback_apply hZ hc hα hZα hσ.contMDiff
    hσ.notMem_liouvilleSkeleton s

/-- **The cooriented contact structure of a section does not depend on the section**: the transition
between two sections preserves the cooriented contact structures `ker ι^* α` and `ker ι'^* α`. -/
theorem preservesCoorientation_transition (hα : mextDeriv α.val = ω.val)
    (hZα : RoughForm.interior Z ω.val = α.val) :
    (hσ.transition hσ' hZ hc).PreservesCoorientation (SmoothForm.mpullback ι hσ.contMDiff α)
      (SmoothForm.mpullback ι' hσ'.contMDiff α) :=
  Diffeomorph.preservesCoorientation_def.2 fun s ↦ ⟨_, hσ.transitionFactor_pos hσ' s,
    hσ.mpullback_transition_mpullback_apply hσ' hZ hc hα hZα s⟩

end ContactForm

end IsLiouvilleSection

/-- **The boundary of a Liouville domain is a section of the Liouville flow.** Let `M` be a
completion of the Liouville domain `W`, and let `ι : S → M` be a smooth injective immersion onto the
boundary of `W`, from a manifold of one dimension less. Then `ι` is a section of the Liouville
flow. -/
theorem IsLiouvilleCompletion.isLiouvilleSection [IsManifold I (⊤ : ℕ∞) M]
    [T2Space M] [I.Boundaryless] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι) (himm : ∀ s, Injective (mfderiv J I ι s))
    (hιinj : Injective ι) (hιW : range ι = frontier W) (hdim : finrank ℝ E = finrank ℝ E' + 1) :
    IsLiouvilleSection J Z ι :=
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  { contMDiff := hι
    injective_mfderiv := himm
    finrank_eq := hdim
    isTransverseAlong := h.isTransverseAlong hZ (hι.mdifferentiable (by simp))
      fun s ↦ hιW ▸ mem_range_self s
    notMem_liouvilleSkeleton s :=
      h.notMem_liouvilleSkeleton_of_mem_frontier hZ (hιW ▸ mem_range_self s)
    existsUnique_flowOf_eq {x} hx := by
      rw [← mem_compl_iff, ← h.range_flowOf_comp hZ hιW] at hx
      obtain ⟨⟨t, s⟩, rfl⟩ := hx
      exact ⟨s, ⟨t, rfl⟩, fun s' ⟨t', ht'⟩ ↦ congrArg Prod.snd
        (h.injective_flowOf_comp hZ (h.isCompleteVectorField hZ) hιinj
          (fun s ↦ hιW ▸ mem_range_self s) (a₁ := (t', s')) (a₂ := (t, s)) ht')⟩ }

end TauCeti
