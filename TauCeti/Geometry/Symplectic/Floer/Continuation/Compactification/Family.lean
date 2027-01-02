/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactification
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.Family.Space

/-!
# Compactified parametrized moduli spaces of continuation cylinders

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, let `Q ⊆ M` be compact, and let
`(G_p, J_p)` be a smooth family of homotopies of Floer data, which all run from `(H₀, J₀)` to
`(H₁, J₁)`. The parameters `p` range over a compact set `K`. The parametrized moduli space consists
of the pairs `(p, u)` of a parameter `p ∈ K` and a continuation cylinder `u` for the data of `p`.
For `K = [0, 1]` it defines a chain homotopy between the continuation maps of the two homotopies at
`p = 0` and `p = 1`. This file constructs its compactification by broken cylinders, for cylinders
with values in `Q` and in every dimension, together with its composition maps, and describes its
boundary.

## The construction

The case of one homotopy is in `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactification`.
Here the flow is the translation flow on the space of shifted cylinders of the family
(`TauCeti.SmoothTwoForm.shiftedCylinderFamilySpace`), whose points over `±∞` do not remember the
parameter. So a broken cylinder consists of Floer trajectories of `(H₀, J₀)`, one continuation
cylinder for the data of some `p ∈ K`, and Floer trajectories of `(H₁, J₁)`, and only the
continuation cylinder has a parameter. One tilt `m` of the action serves all parameters, and the
levels are those of `TauCeti.Floer.tiltedLevels`. Hence the spaces of broken Floer trajectories of
the two ends are the same as for a single homotopy.

The compactified space maps continuously to `K`. Its fiber over `p` is the compactified moduli space
of the homotopy `(G_p, J_p)`, and the inclusions of the fibers commute with the composition maps.
For `K = [0, 1]`, the spaces of this file, their composition maps and the inclusions of the fibers
over `0` and `1` are of the form assumed of a parametrized chain system
(`TauCeti.ParametrizedChainSystem`).

The boundary in this file is the set of broken cylinders that are not unbroken. The fibers over the
boundary of `K` are not part of it. As for one homotopy, no transversality is assumed, and nothing
is said about manifold charts or about which broken cylinders are limits of unbroken ones.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `IsTiltedFloerHomotopyFamily`: the data of a family, the levels at its ends, and a large tilt.
* `IsTiltedFloerHomotopyFamily.brokenContinuationSpace`: the compactified parametrized moduli space,
  and `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceBoundary`: its boundary.
* `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceIncl`: the inclusion of the compactified
  moduli space of one parameter.
* `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceParameter`: the map to the parameters.
* `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceSourceComp`,
  `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceTargetComp`: the composition maps, breaking
  over `-∞` and over `+∞`.

## Main results

In the same namespace:

* `IsFloerHomotopyFamily.exists_forall_isTiltedFloerHomotopyFamily`: every large tilt is admissible,
  for bounded levels that avoid the actions of the orbits in `Q`.
* `IsTiltedFloerHomotopyFamily.isCompact_brokenContinuationSpace`: the compactified space is
  compact, if both ends have finitely many one-periodic orbits in `Q` and there are countably many
  levels.
* `IsTiltedFloerHomotopyFamily.isClosedEmbedding_brokenContinuationSpaceSourceComp`,
  `IsTiltedFloerHomotopyFamily.isClosedEmbedding_brokenContinuationSpaceTargetComp`: under the same
  conditions, the composition maps are closed embeddings.
* `IsTiltedFloerHomotopyFamily.range_brokenContinuationSpaceIncl`,
  `IsTiltedFloerHomotopyFamily.isClosedEmbedding_brokenContinuationSpaceIncl`: the moduli space of
  a parameter `p` is embedded as the fiber of the parameter map over `p`.
* `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceIncl_mem_brokenContinuationSpaceBoundary_iff`:
  the boundary of the moduli space of a parameter is the part of the boundary in this fiber.
* `IsTiltedFloerHomotopyFamily.compl_brokenContinuationSpaceBoundary_eq_iUnion_range`: the
  complement of the boundary consists of the continuation cylinders for the data of the parameters.
* `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceIncl_sourceComp`,
  `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceIncl_targetComp`: the inclusions of the
  fibers commute with the composition maps.
* `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceSourceComp_assoc`,
  `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceTargetComp_sourceComp`,
  `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceTargetComp_assoc`: the composition maps are
  associative.
* `IsTiltedFloerHomotopyFamily.brokenContinuationSpaceBoundary_eq_iUnion_range`: the boundary is the
  union of the images of the two kinds of composition maps, if the levels of each end separate the
  actions of its orbits in `Q`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on parametrized moduli spaces.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on homotopies of homotopies.
-/

public section

open Filter Function Set Topology
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm

open Floer

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {r : ℝ≥0} {G : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K : Set P} {Q : Set M}
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {ι₀ ι₁ : Type*} {c₀ : ι₀ → ℝ} {c₁ : ι₁ → ℝ} {m : ℝ} {p : P}

/-- **A family of homotopies of Floer data with a tilt.** The homotopies `(G_p, J_p)` of a smooth
family all run from `(H₀, J₀)` to `(H₁, J₁)`, and the parameters range over a nonempty compact set
`K`. The tilt `m` is admissible for the homotopy at every `p ∈ K`
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy`), for the same levels `c₀` and
`c₁`. -/
structure IsNondegenerate.IsTiltedFloerHomotopyFamily [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate) (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : P → ℝ × ℝ → M → ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (K : Set P) (Q : Set M)
    (H₀ : ℝ → M → ℝ) (J₀ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (H₁ : ℝ → M → ℝ) (J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (c₀ : ι₀ → ℝ) (c₁ : ι₁ → ℝ) (m : ℝ) : Prop extends hω.IsFloerHomotopyFamily r G J where
  /-- The data over `-∞` are `(H₀, J₀)` for every parameter. -/
  left : ∀ p, IsFloerEnd r (G p) (J p) ⊥ H₀ J₀
  /-- The data over `+∞` are `(H₁, J₁)` for every parameter. -/
  right : ∀ p, IsFloerEnd r (G p) (J p) ⊤ H₁ J₁
  /-- The set of parameters is compact. -/
  isCompact_parameters : IsCompact K
  /-- There is a parameter. -/
  nonempty_parameters : K.Nonempty
  /-- The tilt is admissible for every parameter. -/
  isTiltedFloerHomotopy : ∀ p ∈ K,
    hω.IsTiltedFloerHomotopy α r (G p) (J p) Q H₀ J₀ H₁ J₁ c₀ c₁ m

variable [FiniteDimensional ℝ E] [I.Boundaryless] {hω : ω.IsNondegenerate}

/-- **Every large tilt is admissible for a family.** Let `(G_p, J_p)` be a smooth family of
homotopies of Floer data from `(H₀, J₀)` to `(H₁, J₁)` for the exact form `ω = dα`, let the set `K`
of parameters and the set `Q` be compact, and let `c₀` and `c₁` be bounded families of levels that
contain no action of a one-periodic orbit in `Q` of the respective end. Then one bound serves all
parameters: the conditions of
`TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopyFamily` hold for all large `m`. That
the tilt is admissible for the homotopy of every parameter in `K` is
`TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopyFamily.exists_forall_isTiltedFloerHomotopy`;
this theorem adds the remaining fields of the family. -/
theorem IsNondegenerate.IsFloerHomotopyFamily.exists_forall_isTiltedFloerHomotopyFamily [T2Space M]
    [FiniteDimensional ℝ P] (h : hω.IsFloerHomotopyFamily r G J)
    (h₀ : ∀ p, IsFloerEnd r (G p) (J p) ⊥ H₀ J₀) (h₁ : ∀ p, IsFloerEnd r (G p) (J p) ⊤ H₁ J₁)
    (hα : mextDeriv α.val = ω.val) (hK : IsCompact K) (hKne : K.Nonempty) (hQ : IsCompact Q)
    (hc₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      (∀ t, x t ∈ Q) → ∀ i, c₀ i ≠ exactLoopAction α.val H₀ x)
    (hc₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      (∀ t, x t ∈ Q) → ∀ i, c₁ i ≠ exactLoopAction α.val H₁ x)
    (hb₀ : Bornology.IsBounded (range c₀)) (hb₁ : Bornology.IsBounded (range c₁)) :
    ∃ m₀, ∀ m > m₀, hω.IsTiltedFloerHomotopyFamily α r G J K Q H₀ J₀ H₁ J₁ c₀ c₁ m := by
  obtain ⟨m₀, hm₀⟩ := h.exists_forall_isTiltedFloerHomotopy h₀ h₁ hα hK hQ hc₀ hc₁ hb₀ hb₁
  exact ⟨m₀, fun m hm ↦ ⟨h, h₀, h₁, hK, hKne, hm₀ m hm⟩⟩

namespace IsNondegenerate.IsTiltedFloerHomotopyFamily

variable (h : hω.IsTiltedFloerHomotopyFamily α r G J K Q H₀ J₀ H₁ J₁ c₀ c₁ m)

/-! ### The ends and the fibers inside the space of shifted cylinders -/

omit [I.Boundaryless] in
include h in
/-- **The shifted cylinders of one parameter inside those of the family.** The inclusion commutes
with the translations and preserves the tilted action and its levels. -/
theorem isLevelEmbedding_incl (hp : p ∈ K) :
    Flow.IsLevelEmbedding (shiftedCylinderFlow ω r (G p) (J p) Q)
      (fun x ↦ tiltedAction α r (G p) m x.val) (tiltedLevels c₀ c₁ m)
      (shiftedCylinderFamilyFlow ω r G J K Q) (fun x ↦ familyTiltedAction α r G m x.val)
      (tiltedLevels c₀ c₁ m) (shiftedCylinderFamilyIncl hp) id 0 where
  isEmbedding := isEmbedding_shiftedCylinderFamilyIncl hp
  map_flow := shiftedCylinderFamilyIncl_shiftedCylinderFlow hp
  apply_eq y := by rw [familyTiltedAction_shiftedCylinderFamilyIncl h.left h.right, add_zero]
  injective_levelIndex := injective_id
  level_eq _ := (add_zero _).symm
  mem_range_of_level_mem_Ioo _ := mem_range_self _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A broken orbit whose two ends lie over the same shift stays over this shift. -/
private theorem forall_fst_snd_eq {k : ℕ}
    {y : Fin (k + 1) → shiftedCylinderFamilySpace ω r G J K Q}
    {z : Fin k → shiftedCylinderFamilySpace ω r G J K Q}
    (hb : Flow.IsBrokenOrbit (shiftedCylinderFamilyFlow ω r G J K Q) y z)
    (he : (y 0).val.2.1 = (y (Fin.last k)).val.2.1) :
    (∀ j, (y j).val.2.1 = (y 0).val.2.1) ∧ ∀ j, (z j).val.2.1 = (y 0).val.2.1 := by
  refine hb.forall_apply_eq_of_apply_eq (h := fun x ↦ x.val.2.1) (fun {a b x} hx ↦ ?_) he
  rcases fst_snd_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet hx with h | h | h <;>
    simp [h]

/-- The tilted action of the family on a cylinder of an end `σ`, whose data do not depend on the
parameter, is the tilted action for the data of any parameter `p ∈ K`. -/
theorem familyTiltedAction_endCylinder_eq_tiltedAction {σ : EReal} {H' : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hE : ∀ p, IsFloerEnd r (G p) (J p) σ H' J') (hp : p ∈ K) (u : floerCylinderSpace ω H' J' Q) :
    familyTiltedAction α r G m (h.endCylinder hE h.nonempty_parameters u).val =
      tiltedAction α r (G p) m ((h.isFloerHomotopy p).endCylinder (hE p) u).val := by
  rw [← h.shiftedCylinderFamilyIncl_endCylinder hE h.nonempty_parameters hp,
    familyTiltedAction_shiftedCylinderFamilyIncl h.left h.right]

/-- **The embedding of an end into the shifted cylinders of a family preserves broken orbits** if
the embedding into the shifted cylinders of one parameter does. -/
private theorem isBrokenOrbitEmbedding_endCylinder {σ : EReal} {H' : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hE : ∀ p, IsFloerEnd r (G p) (J p) σ H' J') (hp : p ∈ K) {ι : Type*} {c : ι → ℝ}
    {j : ι → ι₀ ⊕ Unit ⊕ ι₁} {a : ℝ}
    (he : Flow.IsBrokenOrbitEmbedding (floerCylinderFlow ω H' J' Q)
      (fun u ↦ exactLoopAction α.val H' fun t ↦ u.val (0, t)) c
      (shiftedCylinderFlow ω r (G p) (J p) Q) (fun x ↦ tiltedAction α r (G p) m x.val)
      (tiltedLevels c₀ c₁ m) ((h.isFloerHomotopy p).endCylinder (hE p)) j a) :
    Flow.IsBrokenOrbitEmbedding (floerCylinderFlow ω H' J' Q)
      (fun u ↦ exactLoopAction α.val H' fun t ↦ u.val (0, t)) c
      (shiftedCylinderFamilyFlow ω r G J K Q) (fun x ↦ familyTiltedAction α r G m x.val)
      (tiltedLevels c₀ c₁ m) (h.endCylinder hE h.nonempty_parameters) j a := by
  have hval := h.familyTiltedAction_endCylinder_eq_tiltedAction hE hp
  exact
    { isEmbedding := h.isEmbedding_endCylinder hE _
      map_flow := h.endCylinder_floerCylinderFlow hE _
      apply_eq := fun u ↦ (hval u).trans (he.apply_eq u)
      injective_levelIndex := he.injective_levelIndex
      level_eq := he.level_eq
      mem_range_of_level_mem_Ioo := fun hi ↦ he.mem_range_of_level_mem_Ioo <| by
        simpa only [hval] using hi
      mem_range_of_isBrokenOrbit := fun hb h0 hl ↦ by
        simp only [h.mem_range_endCylinder_iff] at h0 hl ⊢
        simpa only [h0] using forall_fst_snd_eq hb (h0.trans hl.symm) }

/-- **The Floer cylinders of the end `-∞` inside the shifted cylinders of a family.** Broken Floer
trajectories of `(H₀, J₀)` are broken orbits of shifted cylinders over `-∞`. -/
theorem isBrokenOrbitEmbedding_left : Flow.IsBrokenOrbitEmbedding (floerCylinderFlow ω H₀ J₀ Q)
    (fun u ↦ exactLoopAction α.val H₀ fun t ↦ u.val (0, t)) c₀
    (shiftedCylinderFamilyFlow ω r G J K Q) (fun x ↦ familyTiltedAction α r G m x.val)
    (tiltedLevels c₀ c₁ m) (h.endCylinder h.left h.nonempty_parameters) Sum.inl m :=
  have ⟨p, hp⟩ := h.nonempty_parameters
  h.isBrokenOrbitEmbedding_endCylinder h.left hp
    (h.isTiltedFloerHomotopy p hp).isBrokenOrbitEmbedding_left

/-- **The Floer cylinders of the end `+∞` inside the shifted cylinders of a family.** Broken Floer
trajectories of `(H₁, J₁)` are broken orbits of shifted cylinders over `+∞`. -/
theorem isBrokenOrbitEmbedding_right : Flow.IsBrokenOrbitEmbedding (floerCylinderFlow ω H₁ J₁ Q)
    (fun u ↦ exactLoopAction α.val H₁ fun t ↦ u.val (0, t)) c₁
    (shiftedCylinderFamilyFlow ω r G J K Q) (fun x ↦ familyTiltedAction α r G m x.val)
    (tiltedLevels c₀ c₁ m) (h.endCylinder h.right h.nonempty_parameters) (Sum.inr ∘ Sum.inr) (-m) :=
  have ⟨p, hp⟩ := h.nonempty_parameters
  h.isBrokenOrbitEmbedding_endCylinder h.right hp
    (h.isTiltedFloerHomotopy p hp).isBrokenOrbitEmbedding_right

include h in
/-- Every parameter sees all rest points: these are rest points among its shifted cylinders. -/
private theorem exists_incl_eq_of_forall_eq (hp : p ∈ K)
    {x : shiftedCylinderFamilySpace ω r G J K Q}
    (hx : ∀ c, shiftedCylinderFamilyFlow ω r G J K Q c x = x) :
    ∃ y : shiftedCylinderSpace ω r (G p) (J p) Q,
      (∀ c, shiftedCylinderFlow ω r (G p) (J p) Q c y = y) ∧
        shiftedCylinderFamilyIncl hp y = x := by
  suffices ∃ y, shiftedCylinderFamilyIncl (G := G) (J := J) hp y = x by
    obtain ⟨y, rfl⟩ := this
    exact ⟨y, (forall_shiftedCylinderFamilyFlow_incl_eq_iff hp).1 hx, rfl⟩
  rcases h.exists_endCylinder_eq_of_forall_eq h.left h.right h.nonempty_parameters hx with
    ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
  exact ⟨_, h.shiftedCylinderFamilyIncl_endCylinder _ _ hp _⟩

include h in
/-- No level is the tilted action of a rest point. -/
theorem tiltedLevels_ne (x : shiftedCylinderFamilySpace ω r G J K Q)
    (hx : ∀ c, shiftedCylinderFamilyFlow ω r G J K Q c x = x) (i : ι₀ ⊕ Unit ⊕ ι₁) :
    tiltedLevels c₀ c₁ m i ≠ familyTiltedAction α r G m x.val := by
  obtain ⟨p, hp⟩ := h.nonempty_parameters
  obtain ⟨y, hy, rfl⟩ := h.exists_incl_eq_of_forall_eq hp hx
  rw [familyTiltedAction_shiftedCylinderFamilyIncl h.left h.right]
  exact (h.isTiltedFloerHomotopy p hp).tiltedLevels_ne y hy i

omit [I.Boundaryless] in
include h in
/-- The tilted action decreases strictly along the orbits that are not rest points. -/
private theorem familyTiltedAction_lt (x : shiftedCylinderFamilySpace ω r G J K Q) (c : ℝ)
    (hc : 0 < c) (hx : shiftedCylinderFamilyFlow ω r G J K Q c x ≠ x) :
    familyTiltedAction α r G m (shiftedCylinderFamilyFlow ω r G J K Q c x).val <
      familyTiltedAction α r G m x.val :=
  familyTiltedAction_shiftedCylinderFamilyFlow_lt h.left h.right
    (fun p hp ↦ (h.isTiltedFloerHomotopy p hp).tiltedAction_lt) x c hc hx

/-! ### The compactified space and its composition maps -/

/-- **The compactified parametrized moduli space of continuation cylinders** with values in `Q` and
parameters in `K`, from a Floer cylinder `u` over `-∞` to a Floer cylinder `v` over `+∞`, which are
stationary if the space is not empty. It is the space of broken orbits of the flow of shifted
cylinders of the family, recorded on the levels `TauCeti.Floer.tiltedLevels` of the tilted action: a
broken orbit consists of Floer trajectories of `(H₀, J₀)`, one continuation cylinder for the data of
a parameter `p ∈ K`, and Floer trajectories of `(H₁, J₁)`. -/
noncomputable def brokenContinuationSpace (u : floerCylinderSpace ω H₀ J₀ Q)
    (v : floerCylinderSpace ω H₁ J₁ Q) :
    Set (tiltedLevels c₀ c₁ m ⁻¹'
      Ioo (familyTiltedAction α r G m (h.endCylinder h.right h.nonempty_parameters v).val)
        (familyTiltedAction α r G m (h.endCylinder h.left h.nonempty_parameters u).val) →
          shiftedCylinderFamilySpace ω r G J K Q) :=
  Flow.brokenOrbitSpace (shiftedCylinderFamilyFlow ω r G J K Q)
    (fun x ↦ familyTiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m)
    (h.endCylinder h.left h.nonempty_parameters u) (h.endCylinder h.right h.nonempty_parameters v)

/-- **The boundary of the compactified space**: its broken cylinders that are not unbroken. The
parameters in the boundary of `K` are not part of it. -/
noncomputable def brokenContinuationSpaceBoundary (u : floerCylinderSpace ω H₀ J₀ Q)
    (v : floerCylinderSpace ω H₁ J₁ Q) : Set (h.brokenContinuationSpace u v) :=
  Flow.brokenOrbitSpaceBoundary (shiftedCylinderFamilyFlow ω r G J K Q)
    (fun x ↦ familyTiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m)
    (h.endCylinder h.left h.nonempty_parameters u) (h.endCylinder h.right h.nonempty_parameters v)

variable {u : floerCylinderSpace ω H₀ J₀ Q} {v : floerCylinderSpace ω H₁ J₁ Q}

/-- The compactified space is the space of broken orbits of the flow of shifted cylinders. -/
theorem brokenContinuationSpace_eq_brokenOrbitSpace :
    h.brokenContinuationSpace u v = Flow.brokenOrbitSpace (shiftedCylinderFamilyFlow ω r G J K Q)
      (fun x ↦ familyTiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m)
      (h.endCylinder h.left h.nonempty_parameters u)
      (h.endCylinder h.right h.nonempty_parameters v) :=
  (rfl)

/-- A point of the compactified space lies in the boundary exactly when it is not the record of one
orbit of the flow of shifted cylinders. -/
@[simp]
theorem mem_brokenContinuationSpaceBoundary {w : h.brokenContinuationSpace u v} :
    w ∈ h.brokenContinuationSpaceBoundary u v ↔
      w.val ∉ Flow.orbitRecords (shiftedCylinderFamilyFlow ω r G J K Q)
        (fun x ↦ familyTiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m)
        (h.endCylinder h.left h.nonempty_parameters u)
        (h.endCylinder h.right h.nonempty_parameters v) :=
  Flow.mem_brokenOrbitSpaceBoundary

/-! ### The fibers over the parameters -/

/-- **The compactified moduli space of one parameter** `p ∈ K` inside the compactified parametrized
moduli space. For the two ends of an interval `K` of parameters, these are the maps `j₀` and `j₁` of
a parametrized chain system (`TauCeti.ParametrizedChainSystem`). -/
noncomputable def brokenContinuationSpaceIncl (hp : p ∈ K) (u : floerCylinderSpace ω H₀ J₀ Q)
    (v : floerCylinderSpace ω H₁ J₁ Q) :
    C((h.isTiltedFloerHomotopy p hp).brokenContinuationSpace u v, h.brokenContinuationSpace u v) :=
  (h.isLevelEmbedding_incl hp).brokenOrbitSpaceMap
    (h.shiftedCylinderFamilyIncl_endCylinder h.left h.nonempty_parameters hp u)
    (h.shiftedCylinderFamilyIncl_endCylinder h.right h.nonempty_parameters hp v)

/-- The record of a broken cylinder of the parameter `p` in the parametrized moduli space has the
same points, as shifted cylinders of the family. -/
@[simp]
theorem coe_brokenContinuationSpaceIncl_apply (hp : p ∈ K)
    (w : (h.isTiltedFloerHomotopy p hp).brokenContinuationSpace u v) {i : ι₀ ⊕ Unit ⊕ ι₁}
    (hi : tiltedLevels c₀ c₁ m i ∈
      Ioo (familyTiltedAction α r G m (h.endCylinder h.right h.nonempty_parameters v).val)
        (familyTiltedAction α r G m (h.endCylinder h.left h.nonempty_parameters u).val)) :
    (h.brokenContinuationSpaceIncl hp u v w).val ⟨i, hi⟩ =
      shiftedCylinderFamilyIncl hp (w.val ⟨i, by
        rwa [h.familyTiltedAction_endCylinder_eq_tiltedAction h.left hp,
          h.familyTiltedAction_endCylinder_eq_tiltedAction h.right hp] at hi⟩) :=
  (h.isLevelEmbedding_incl hp).coe_brokenOrbitSpaceMap_apply _ _ w (k := i) hi

/-- **The boundary of the compactified moduli space of one parameter** `p` consists of its broken
cylinders that lie in the boundary of the compactified parametrized moduli space. -/
theorem brokenContinuationSpaceIncl_mem_brokenContinuationSpaceBoundary_iff (hp : p ∈ K)
    {w : (h.isTiltedFloerHomotopy p hp).brokenContinuationSpace u v} :
    h.brokenContinuationSpaceIncl hp u v w ∈ h.brokenContinuationSpaceBoundary u v ↔
      w ∈ (h.isTiltedFloerHomotopy p hp).brokenContinuationSpaceBoundary u v :=
  ((h.isLevelEmbedding_incl hp).brokenOrbitSpaceMap_mem_brokenOrbitSpaceBoundary_iff
    (h.shiftedCylinderFamilyIncl_endCylinder h.left h.nonempty_parameters hp u)
    (h.shiftedCylinderFamilyIncl_endCylinder h.right h.nonempty_parameters hp v)
    ⟨.inr (.inl ()), by
      simpa using (h.isTiltedFloerHomotopy p hp).zero_mem_Ioo_tiltedAction_endCylinder u v⟩).trans
    (Flow.mem_brokenOrbitSpaceBoundary.trans
      (h.isTiltedFloerHomotopy p hp).mem_brokenContinuationSpaceBoundary.symm)

/-- **The level `0` lies between the tilted actions over the two ends**, so it indexes a point of
every record in the compactified space. -/
theorem zero_mem_Ioo_familyTiltedAction_endCylinder (u : floerCylinderSpace ω H₀ J₀ Q)
    (v : floerCylinderSpace ω H₁ J₁ Q) :
    (0 : ℝ) ∈ Ioo (familyTiltedAction α r G m (h.endCylinder h.right h.nonempty_parameters v).val)
      (familyTiltedAction α r G m (h.endCylinder h.left h.nonempty_parameters u).val) := by
  obtain ⟨p, hp⟩ := h.nonempty_parameters
  rw [h.familyTiltedAction_endCylinder_eq_tiltedAction h.left hp,
    h.familyTiltedAction_endCylinder_eq_tiltedAction h.right hp]
  exact (h.isTiltedFloerHomotopy p hp).zero_mem_Ioo_tiltedAction_endCylinder u v

/-- The point on the level `0` of a broken cylinder. -/
private def zeroPoint (w : h.brokenContinuationSpace u v) :
    shiftedCylinderFamilySpace ω r G J K Q :=
  w.val ⟨.inr (.inl ()), by
    simpa using h.zero_mem_Ioo_familyTiltedAction_endCylinder u v⟩

/-- The point on the level `0` of a broken cylinder has a finite shift. -/
private theorem fst_snd_zeroPoint_ne (w : h.brokenContinuationSpace u v) :
    ¬((h.zeroPoint w).val.2.1 = ⊥ ∨ (h.zeroPoint w).val.2.1 = ⊤) := by
  obtain ⟨-, _, _, _, -, -, -, hrec⟩ := Flow.mem_brokenOrbitSpace.1 w.property
  have hw : familyTiltedAction α r G m (h.zeroPoint w).val = 0 :=
    (hrec _).1.trans (tiltedLevels_inr_inl _ _ _ _)
  rintro (hσ | hσ)
  · obtain ⟨u', hu'⟩ := (h.mem_range_endCylinder_iff h.left h.nonempty_parameters).2 hσ
    exact (h.zero_mem_Ioo_familyTiltedAction_endCylinder u' v).2.ne' (hu' ▸ hw)
  · obtain ⟨v', hv'⟩ := (h.mem_range_endCylinder_iff h.right h.nonempty_parameters).2 hσ
    exact (h.zero_mem_Ioo_familyTiltedAction_endCylinder u v').1.ne (hv' ▸ hw)

/-- **The parameter of a broken continuation cylinder**: the parameter of its component at finite
shifts, to which the point on the level `0` belongs. It depends continuously on the broken
cylinder. -/
noncomputable def brokenContinuationSpaceParameter (u : floerCylinderSpace ω H₀ J₀ Q)
    (v : floerCylinderSpace ω H₁ J₁ Q) : C(h.brokenContinuationSpace u v, K) where
  toFun w := ⟨curveParameter (h.zeroPoint w).val.1 (h.zeroPoint w).val.2.1, by
    obtain ⟨p, hp, he, -⟩ := mem_shiftedCylinderFamilySpace.1 (h.zeroPoint w).property
    rwa [he, curveParameter_parameterCurve p (h.fst_snd_zeroPoint_ne w)]⟩
  continuous_toFun := by
    have hz : Continuous fun w : h.brokenContinuationSpace u v ↦ (h.zeroPoint w).val :=
      continuous_subtypeVal.comp ((continuous_apply _).comp continuous_subtypeVal)
    simp only [curveParameter_def]
    exact (((continuous_parameterWeight.comp hz.snd.fst).inv₀ fun w ↦
      parameterWeight_eq_zero_iff.not.2 (h.fst_snd_zeroPoint_ne w)).smul
        ((continuous_eval_const (0 : ℝ)).comp hz.fst)).subtype_mk _

private theorem coe_brokenContinuationSpaceParameter (w : h.brokenContinuationSpace u v) :
    (h.brokenContinuationSpaceParameter u v w).val =
      curveParameter (h.zeroPoint w).val.1 (h.zeroPoint w).val.2.1 :=
  (rfl)

/-- The broken cylinders of the parameter `p` have the parameter `p`. -/
@[simp]
theorem brokenContinuationSpaceParameter_incl (hp : p ∈ K)
    (w : (h.isTiltedFloerHomotopy p hp).brokenContinuationSpace u v) :
    h.brokenContinuationSpaceParameter u v (h.brokenContinuationSpaceIncl hp u v w) = ⟨p, hp⟩ := by
  obtain ⟨y, hy⟩ : ∃ y, h.zeroPoint (h.brokenContinuationSpaceIncl hp u v w) =
      shiftedCylinderFamilyIncl hp y := ⟨_, h.coe_brokenContinuationSpaceIncl_apply hp w _⟩
  have hne := h.fst_snd_zeroPoint_ne (h.brokenContinuationSpaceIncl hp u v w)
  refine Subtype.ext ?_
  rw [hy, coe_shiftedCylinderFamilyIncl] at hne
  rw [coe_brokenContinuationSpaceParameter, hy, coe_shiftedCylinderFamilyIncl]
  exact curveParameter_parameterCurve p hne

section Fiber

variable [T2Space M]

include h in
/-- All points of a broken orbit from `-∞` to `+∞` belong to one parameter, since only one of its
components has finite shifts. -/
private theorem exists_forall_mem_range_incl {k : ℕ}
    {y : Fin (k + 1) → shiftedCylinderFamilySpace ω r G J K Q}
    {z : Fin k → shiftedCylinderFamilySpace ω r G J K Q}
    (hb : Flow.IsBrokenOrbit (shiftedCylinderFamilyFlow ω r G J K Q) y z) (hk : k ≠ 0) :
    ∃ (p : P) (hp : p ∈ K), (∀ i, y i ∈ range (shiftedCylinderFamilyIncl (G := G) (J := J) hp)) ∧
      ∀ i, z i ∈ range (shiftedCylinderFamilyIncl (G := G) (J := J) hp) := by
  have hy {p : P} (hp : p ∈ K) (i) : y i ∈ range (shiftedCylinderFamilyIncl hp) :=
    have ⟨y', _, hy'⟩ := h.exists_incl_eq_of_forall_eq hp (hb.fixed hk i)
    ⟨y', hy'⟩
  have hend {p : P} (hp : p ∈ K) {x : shiftedCylinderFamilySpace ω r G J K Q}
      (hx : x.val.2.1 = ⊥ ∨ x.val.2.1 = ⊤) : x ∈ range (shiftedCylinderFamilyIncl hp) := by
    rcases hx with hx | hx
    · obtain ⟨u, rfl⟩ := (h.mem_range_endCylinder_iff h.left h.nonempty_parameters).2 hx
      exact ⟨_, h.shiftedCylinderFamilyIncl_endCylinder _ _ hp u⟩
    · obtain ⟨u, rfl⟩ := (h.mem_range_endCylinder_iff h.right h.nonempty_parameters).2 hx
      exact ⟨_, h.shiftedCylinderFamilyIncl_endCylinder _ _ hp u⟩
  have hσ i := fst_snd_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet (hb.rel i)
  by_cases hz : ∀ i, (z i).val.2.1 = ⊥ ∨ (z i).val.2.1 = ⊤
  · obtain ⟨p, hp⟩ := h.nonempty_parameters
    exact ⟨p, hp, hy hp, fun i ↦ hend hp (hz i)⟩
  obtain ⟨j, hj⟩ := not_forall.1 hz
  obtain ⟨p, hp, x, hx⟩ := exists_shiftedCylinderFamilyIncl_eq (z j)
  -- The shifts lie over `-∞` before `z j` and over `+∞` after it.
  have hj' : ∃ s : ℝ, (z j).val.2.1 = s := by
    rcases hσ j with h' | h' | h'
    exacts [(hj (.inl h'.1)).elim, h'.1, (hj (.inr h'.1)).elim]
  obtain ⟨-, -, hlt, hgt⟩ := EReal.forall_le_eq_bot_and_forall_gt_eq_top_of_eq_coe
    (a := fun i ↦ (y i).val.2.1) (b := fun i ↦ (z i).val.2.1) hσ hj'
  refine ⟨p, hp, hy hp, fun i ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  exacts [hend hp (.inl (hlt i hij)), ⟨x, hx⟩, hend hp (.inr (hgt i hij))]

/-- **The compactified parametrized moduli space is the union of the compactified moduli spaces of
the parameters**, which are disjoint: the image of the space of one parameter `p` is the fiber over
`p` of the parameter map. -/
theorem range_brokenContinuationSpaceIncl (hp : p ∈ K) :
    range (h.brokenContinuationSpaceIncl hp u v) =
      h.brokenContinuationSpaceParameter u v ⁻¹' {⟨p, hp⟩} := by
  refine subset_antisymm (range_subset_iff.2 (h.brokenContinuationSpaceParameter_incl hp))
    fun w hw ↦ ?_
  obtain ⟨hne, k, y, z, hb, hy0, hyl, hrec⟩ := Flow.mem_brokenOrbitSpace.1 w.property
  have hk : k ≠ 0 := by
    rintro rfl
    exact hne (hy0.symm.trans hyl)
  obtain ⟨p', hp', hy, hz⟩ := h.exists_forall_mem_range_incl hb hk
  obtain ⟨w', rfl⟩ : w ∈ range (h.brokenContinuationSpaceIncl hp' u v) :=
    (h.isLevelEmbedding_incl hp').mem_range_brokenOrbitSpaceMap _ _ hb hy0 hyl
      (fun i ↦ (hrec i).2) hy hz
  obtain rfl : p' = p := by simpa using hw
  exact mem_range_self w'

/-- **The compactified moduli space of one parameter is a closed subspace** of the compactified
parametrized moduli space. -/
theorem isClosedEmbedding_brokenContinuationSpaceIncl (hp : p ∈ K) :
    IsClosedEmbedding (h.brokenContinuationSpaceIncl hp u v) :=
  ⟨(h.isLevelEmbedding_incl hp).isEmbedding_brokenOrbitSpaceMap _ _,
    h.range_brokenContinuationSpaceIncl hp ▸ isClosed_singleton.preimage (map_continuous _)⟩

/-- **The unbroken points of the compactified parametrized moduli space are the pairs `(p, x)`** of
a parameter `p ∈ K` and a continuation cylinder `x` for the data of `p`. Let `u` and `v` be rest
points over `-∞` and `+∞`. The complement of the boundary is the union over `p ∈ K` of the images of
the moduli spaces of continuation cylinders from the loop of `u` to the loop of `v`. -/
theorem compl_brokenContinuationSpaceBoundary_eq_iUnion_range
    (u : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (v : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}) :
    (h.brokenContinuationSpaceBoundary u.val v.val)ᶜ =
      ⋃ p : K, range (h.brokenContinuationSpaceIncl p.property u.val v.val ∘
        (h.isTiltedFloerHomotopy p p.property).continuationCylinderRecord u v) := by
  simp only [range_comp, IsTiltedFloerHomotopy.range_continuationCylinderRecord]
  refine subset_antisymm (fun w hw ↦ ?_) (iUnion_subset fun p ↦ ?_)
  · obtain ⟨p, hp⟩ : ∃ p, h.brokenContinuationSpaceParameter u.val v.val w = p := ⟨_, rfl⟩
    obtain ⟨w, rfl⟩ : w ∈ range (h.brokenContinuationSpaceIncl p.property u.val v.val) := by
      rw [h.range_brokenContinuationSpaceIncl p.property]
      exact hp
    exact mem_iUnion.2 ⟨p, mem_image_of_mem _ fun hw' ↦
      hw ((h.brokenContinuationSpaceIncl_mem_brokenContinuationSpaceBoundary_iff _).2 hw')⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact fun hw' ↦
      hw ((h.brokenContinuationSpaceIncl_mem_brokenContinuationSpaceBoundary_iff _).1 hw')

end Fiber

/-! ### The composition maps -/

variable [T2Space M] [FiniteDimensional ℝ P]

include h in
/-- The tilted action is continuous on the space of shifted cylinders. -/
private theorem continuous_tilted :
    Continuous fun x : shiftedCylinderFamilySpace ω r G J K Q ↦
      familyTiltedAction α r G m x.val := by
  have ⟨p, hp⟩ := h.nonempty_parameters
  exact h.continuous_familyTiltedAction h.left h.right (h.isTiltedFloerHomotopy p hp).mextDeriv_eq
    h.isCompact_parameters (h.isTiltedFloerHomotopy p hp).isCompact m

/-- **The composition maps breaking over `-∞`**: a broken Floer trajectory of `(H₀, J₀)` from `u` to
a rest point `z`, followed by a broken continuation cylinder of the family from `z` to `v`. -/
noncomputable def brokenContinuationSpaceSourceComp (u : floerCylinderSpace ω H₀ J₀ Q)
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z}) (v : floerCylinderSpace ω H₁ J₁ Q) :
    C(floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ u z.val × h.brokenContinuationSpace z.val v,
      h.brokenContinuationSpace u v) :=
  h.isBrokenOrbitEmbedding_left.concatLeft h.familyTiltedAction_lt h.continuous_tilted
    (h.tiltedLevels_ne _ (h.isBrokenOrbitEmbedding_left.forall_flow_apply_eq_iff.2 z.property)) u _

/-- **The composition maps breaking over `+∞`**: a broken continuation cylinder of the family from
`u` to a rest point `z`, followed by a broken Floer trajectory of `(H₁, J₁)` from `z` to `v`. -/
noncomputable def brokenContinuationSpaceTargetComp (u : floerCylinderSpace ω H₀ J₀ Q)
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}) (v : floerCylinderSpace ω H₁ J₁ Q) :
    C(h.brokenContinuationSpace u z.val × floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val v,
      h.brokenContinuationSpace u v) :=
  h.isBrokenOrbitEmbedding_right.concatRight h.familyTiltedAction_lt h.continuous_tilted
    (h.tiltedLevels_ne _ (h.isBrokenOrbitEmbedding_right.forall_flow_apply_eq_iff.2 z.property)) _ v

/-- The record of a composite breaking over `-∞` is the concatenation of the two records, the first
one viewed as a record of shifted cylinders over `-∞`. -/
@[simp]
theorem coe_brokenContinuationSpaceSourceComp_apply
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (w : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ u z.val × h.brokenContinuationSpace z.val v) :
    (h.brokenContinuationSpaceSourceComp u z v w).val =
      concatLevelRecords (tiltedLevels c₀ c₁ m) (h.tiltedLevels_ne _
        (h.isBrokenOrbitEmbedding_left.forall_flow_apply_eq_iff.2 z.property))
        (h.isBrokenOrbitEmbedding_left.brokenOrbitSpaceHomeomorph u z.val w.1).val w.2.val :=
  (congrArg Subtype.val (Flow.IsBrokenOrbitEmbedding.concatLeft_apply _ _ _ _ w)).trans
    (Flow.coe_brokenOrbitSpaceConcat_apply _ _ _ _)

/-- The record of a composite breaking over `+∞` is the concatenation of the two records, the second
one viewed as a record of shifted cylinders over `+∞`. -/
@[simp]
theorem coe_brokenContinuationSpaceTargetComp_apply
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (w : h.brokenContinuationSpace u z.val × floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val v) :
    (h.brokenContinuationSpaceTargetComp u z v w).val =
      concatLevelRecords (tiltedLevels c₀ c₁ m) (h.tiltedLevels_ne _
        (h.isBrokenOrbitEmbedding_right.forall_flow_apply_eq_iff.2 z.property)) w.1.val
        (h.isBrokenOrbitEmbedding_right.brokenOrbitSpaceHomeomorph z.val v w.2).val :=
  (congrArg Subtype.val (Flow.IsBrokenOrbitEmbedding.concatRight_apply _ _ _ _ w)).trans
    (Flow.coe_brokenOrbitSpaceConcat_apply _ _ _ _)

/-- **The inclusions of the moduli spaces of the parameters are compatible with the composition maps
breaking over `-∞`**, in the form of the hypotheses `hj₀κ` and `hj₁κ` of
`TauCeti.cubicalChainDifferential_parametrizedChainSum`. -/
theorem brokenContinuationSpaceIncl_sourceComp (hp : p ∈ K)
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (a : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ u z.val)
    (b : (h.isTiltedFloerHomotopy p hp).brokenContinuationSpace z.val v) :
    h.brokenContinuationSpaceIncl hp u v
        ((h.isTiltedFloerHomotopy p hp).brokenContinuationSpaceSourceComp u z v (a, b)) =
      h.brokenContinuationSpaceSourceComp u z v
        (a, h.brokenContinuationSpaceIncl hp z.val v b) := by
  have hm := h.isTiltedFloerHomotopy p hp
  rw [hm.brokenContinuationSpaceSourceComp_eq_concatLeft]
  exact hm.isBrokenOrbitEmbedding_left.brokenOrbitSpaceMap_concatLeft
    (h.isLevelEmbedding_incl hp) h.isBrokenOrbitEmbedding_left
    (h.shiftedCylinderFamilyIncl_endCylinder h.left h.nonempty_parameters hp) (fun _ ↦ rfl) _ _ _ _
    a b

/-- **The inclusions of the moduli spaces of the parameters are compatible with the composition maps
breaking over `+∞`**, in the form of the hypotheses `hj₀κ'` and `hj₁κ'` of
`TauCeti.cubicalChainDifferential_parametrizedChainSum`. -/
theorem brokenContinuationSpaceIncl_targetComp (hp : p ∈ K)
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (a : (h.isTiltedFloerHomotopy p hp).brokenContinuationSpace u z.val)
    (b : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val v) :
    h.brokenContinuationSpaceIncl hp u v
        ((h.isTiltedFloerHomotopy p hp).brokenContinuationSpaceTargetComp u z v (a, b)) =
      h.brokenContinuationSpaceTargetComp u z v
        (h.brokenContinuationSpaceIncl hp u z.val a, b) := by
  have hm := h.isTiltedFloerHomotopy p hp
  rw [hm.brokenContinuationSpaceTargetComp_eq_concatRight]
  exact hm.isBrokenOrbitEmbedding_right.brokenOrbitSpaceMap_concatRight
    (h.isLevelEmbedding_incl hp) h.isBrokenOrbitEmbedding_right
    (h.shiftedCylinderFamilyIncl_endCylinder h.right h.nonempty_parameters hp) (fun _ ↦ rfl) _ _ _
    _ a b

/-- Breaking off Floer trajectories over `-∞` does not change the parameter. -/
@[simp]
theorem brokenContinuationSpaceParameter_sourceComp
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (a : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ u z.val) (b : h.brokenContinuationSpace z.val v) :
    h.brokenContinuationSpaceParameter u v (h.brokenContinuationSpaceSourceComp u z v (a, b)) =
      h.brokenContinuationSpaceParameter z.val v b := by
  obtain ⟨⟨p, hp⟩, hb⟩ : ∃ q, h.brokenContinuationSpaceParameter z.val v b = q := ⟨_, rfl⟩
  obtain ⟨b, rfl⟩ : b ∈ range (h.brokenContinuationSpaceIncl hp z.val v) := by
    rw [h.range_brokenContinuationSpaceIncl hp]
    exact hb
  rw [← h.brokenContinuationSpaceIncl_sourceComp hp z a b, brokenContinuationSpaceParameter_incl,
    brokenContinuationSpaceParameter_incl]

/-- Breaking off Floer trajectories over `+∞` does not change the parameter. -/
@[simp]
theorem brokenContinuationSpaceParameter_targetComp
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}) (a : h.brokenContinuationSpace u z.val)
    (b : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val v) :
    h.brokenContinuationSpaceParameter u v (h.brokenContinuationSpaceTargetComp u z v (a, b)) =
      h.brokenContinuationSpaceParameter u z.val a := by
  obtain ⟨⟨p, hp⟩, ha⟩ : ∃ q, h.brokenContinuationSpaceParameter u z.val a = q := ⟨_, rfl⟩
  obtain ⟨a, rfl⟩ : a ∈ range (h.brokenContinuationSpaceIncl hp u z.val) := by
    rw [h.range_brokenContinuationSpaceIncl hp]
    exact ha
  rw [← h.brokenContinuationSpaceIncl_targetComp hp z a b, brokenContinuationSpaceParameter_incl,
    brokenContinuationSpaceParameter_incl]

/-- **The composition maps breaking over `-∞` are associative** with the concatenation of broken
Floer trajectories of `(H₀, J₀)`. That concatenation is defined from the data `(H₀, J₀)` only, for
which `hlt` and `hcont` hold by
`TauCeti.SmoothTwoForm.IsNondegenerate.exactLoopAction_floerCylinderFlow_lt` and
`TauCeti.SmoothTwoForm.IsNondegenerate.continuous_exactLoopAction_floerCylinderSpace`. -/
theorem brokenContinuationSpaceSourceComp_assoc
    (hlt : ∀ (u : floerCylinderSpace ω H₀ J₀ Q) (c : ℝ), 0 < c →
      floerCylinderFlow ω H₀ J₀ Q c u ≠ u →
        exactLoopAction α.val H₀ (fun t ↦ (floerCylinderFlow ω H₀ J₀ Q c u).val (0, t)) <
          exactLoopAction α.val H₀ fun t ↦ u.val (0, t))
    (hcont : Continuous fun u : floerCylinderSpace ω H₀ J₀ Q ↦
      exactLoopAction α.val H₀ fun t ↦ u.val (0, t))
    (z z' : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (hz : ∀ i, c₀ i ≠ exactLoopAction α.val H₀ fun t ↦ z.val.val (0, t))
    (a : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ u z.val)
    (b : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ z.val z'.val)
    (d : h.brokenContinuationSpace z'.val v) :
    h.brokenContinuationSpaceSourceComp u z' v
        (Flow.brokenOrbitSpaceConcat hlt hcont hz (a, b), d) =
      h.brokenContinuationSpaceSourceComp u z v
        (a, h.brokenContinuationSpaceSourceComp z.val z' v (b, d)) :=
  h.isBrokenOrbitEmbedding_left.concatLeft_concat h.familyTiltedAction_lt h.continuous_tilted
    _ _ a b d

/-- **The two kinds of composition maps commute.** -/
theorem brokenContinuationSpaceTargetComp_sourceComp
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (z' : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (a : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ u z.val)
    (b : h.brokenContinuationSpace z.val z'.val)
    (d : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z'.val v) :
    h.brokenContinuationSpaceTargetComp u z' v
        (h.brokenContinuationSpaceSourceComp u z z'.val (a, b), d) =
      h.brokenContinuationSpaceSourceComp u z v
        (a, h.brokenContinuationSpaceTargetComp z.val z' v (b, d)) :=
  h.isBrokenOrbitEmbedding_left.concatRight_concatLeft h.familyTiltedAction_lt h.continuous_tilted
    h.isBrokenOrbitEmbedding_right _ _ a b d

/-- **The composition maps breaking over `+∞` are associative** with the concatenation of broken
Floer trajectories of `(H₁, J₁)`. That concatenation is defined from the data `(H₁, J₁)` only, for
which `hlt` and `hcont` hold by
`TauCeti.SmoothTwoForm.IsNondegenerate.exactLoopAction_floerCylinderFlow_lt` and
`TauCeti.SmoothTwoForm.IsNondegenerate.continuous_exactLoopAction_floerCylinderSpace`. -/
theorem brokenContinuationSpaceTargetComp_assoc
    (hlt : ∀ (u : floerCylinderSpace ω H₁ J₁ Q) (c : ℝ), 0 < c →
      floerCylinderFlow ω H₁ J₁ Q c u ≠ u →
        exactLoopAction α.val H₁ (fun t ↦ (floerCylinderFlow ω H₁ J₁ Q c u).val (0, t)) <
          exactLoopAction α.val H₁ fun t ↦ u.val (0, t))
    (hcont : Continuous fun u : floerCylinderSpace ω H₁ J₁ Q ↦
      exactLoopAction α.val H₁ fun t ↦ u.val (0, t))
    (z z' : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (hz' : ∀ i, c₁ i ≠ exactLoopAction α.val H₁ fun t ↦ z'.val.val (0, t))
    (a : h.brokenContinuationSpace u z.val)
    (b : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val z'.val)
    (d : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z'.val v) :
    h.brokenContinuationSpaceTargetComp u z' v
        (h.brokenContinuationSpaceTargetComp u z z'.val (a, b), d) =
      h.brokenContinuationSpaceTargetComp u z v
        (a, Flow.brokenOrbitSpaceConcat hlt hcont hz' (b, d)) :=
  h.isBrokenOrbitEmbedding_right.concatRight_concatRight h.familyTiltedAction_lt h.continuous_tilted
    _ _ a b d

/-! ### Compactness -/

include h in
/-- The topological conditions for the compactness of the space of broken orbits. -/
private theorem compactSpace_and_metrizableSpace :
    CompactSpace (shiftedCylinderFamilySpace ω r G J K Q) ∧
      TopologicalSpace.MetrizableSpace (shiftedCylinderFamilySpace ω r G J K Q) := by
  obtain ⟨p, hp⟩ := h.nonempty_parameters
  have hm := h.isTiltedFloerHomotopy p hp
  exact ⟨h.compactSpace_shiftedCylinderFamilySpace hm.mextDeriv_eq h.isCompact_parameters
    hm.isCompact, metrizableSpace_shiftedCylinderFamilySpace hm.isCompact⟩

section Compact

variable [Countable ι₀] [Countable ι₁]
  (hfin₀ :
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 | ∀ t, x t ∈ Q}.Finite)
  (hfin₁ :
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 | ∀ t, x t ∈ Q}.Finite)

include h hfin₀ hfin₁

/-- **The compactified parametrized moduli space of continuation cylinders is compact**, if there
are finitely many one-periodic orbits in `Q` at both ends and there are countably many levels. No
transversality is assumed. -/
theorem isCompact_brokenContinuationSpace : IsCompact (h.brokenContinuationSpace u v) := by
  obtain ⟨_, _⟩ := h.compactSpace_and_metrizableSpace
  exact Flow.isCompact_brokenOrbitSpace h.familyTiltedAction_lt h.continuous_tilted
    h.tiltedLevels_ne
    (h.finite_setOf_forall_shiftedCylinderFamilyFlow_eq h.left h.right hfin₀ hfin₁)

/-- **The composition maps breaking over `-∞` are closed embeddings**, if both ends have finitely
many one-periodic orbits in `Q` and there are countably many levels. -/
theorem isClosedEmbedding_brokenContinuationSpaceSourceComp
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z}) :
    IsClosedEmbedding (h.brokenContinuationSpaceSourceComp u z v) := by
  obtain ⟨_, _⟩ := h.compactSpace_and_metrizableSpace
  exact h.isBrokenOrbitEmbedding_left.isClosedEmbedding_concatLeft h.familyTiltedAction_lt
    h.continuous_tilted h.tiltedLevels_ne
    (h.finite_setOf_forall_shiftedCylinderFamilyFlow_eq h.left h.right hfin₀ hfin₁) _ u _

/-- **The composition maps breaking over `+∞` are closed embeddings**, if both ends have finitely
many one-periodic orbits in `Q` and there are countably many levels. -/
theorem isClosedEmbedding_brokenContinuationSpaceTargetComp
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}) :
    IsClosedEmbedding (h.brokenContinuationSpaceTargetComp u z v) := by
  obtain ⟨_, _⟩ := h.compactSpace_and_metrizableSpace
  exact h.isBrokenOrbitEmbedding_right.isClosedEmbedding_concatRight h.familyTiltedAction_lt
    h.continuous_tilted h.tiltedLevels_ne
    (h.finite_setOf_forall_shiftedCylinderFamilyFlow_eq h.left h.right hfin₀ hfin₁) _ _ v

end Compact

/-! ### The boundary -/

section Boundary

variable
  (hsep₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1, (∀ t, x t ∈ Q) →
    ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1, (∀ t, y t ∈ Q) →
      exactLoopAction α.val H₀ x < exactLoopAction α.val H₀ y →
        ∃ i, c₀ i ∈ Ioo (exactLoopAction α.val H₀ x) (exactLoopAction α.val H₀ y))
  (hsep₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1, (∀ t, x t ∈ Q) →
    ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1, (∀ t, y t ∈ Q) →
      exactLoopAction α.val H₁ x < exactLoopAction α.val H₁ y →
        ∃ i, c₁ i ∈ Ioo (exactLoopAction α.val H₁ x) (exactLoopAction α.val H₁ y))

include h hsep₀ hsep₁

omit [T2Space M] [FiniteDimensional ℝ P] in
/-- **The levels separate the tilted actions of the rest points** if the levels of both ends
separate the actions of the one-periodic orbits in `Q`. -/
theorem exists_tiltedLevels_mem_Ioo (x y : shiftedCylinderFamilySpace ω r G J K Q)
    (hx : ∀ c, shiftedCylinderFamilyFlow ω r G J K Q c x = x)
    (hy : ∀ c, shiftedCylinderFamilyFlow ω r G J K Q c y = y)
    (hxy : familyTiltedAction α r G m x.val < familyTiltedAction α r G m y.val) :
    ∃ i, tiltedLevels c₀ c₁ m i ∈
      Ioo (familyTiltedAction α r G m x.val) (familyTiltedAction α r G m y.val) := by
  obtain ⟨p, hp⟩ := h.nonempty_parameters
  obtain ⟨x, hx', rfl⟩ := h.exists_incl_eq_of_forall_eq hp hx
  obtain ⟨y, hy', rfl⟩ := h.exists_incl_eq_of_forall_eq hp hy
  simp only [familyTiltedAction_shiftedCylinderFamilyIncl h.left h.right] at hxy ⊢
  exact (h.isTiltedFloerHomotopy p hp).exists_tiltedLevels_mem_Ioo hsep₀ hsep₁ x y hx' hy' hxy

/-- **The boundary of the compactified space is the union of its product faces.** Let the levels
separate the actions of the one-periodic orbits in `Q` at both ends. A broken continuation cylinder
of the family from `u` to `v` is not unbroken exactly when it is a broken Floer trajectory of
`(H₀, J₀)` from `u` to a rest point followed by a broken continuation cylinder of the family, or a
broken continuation cylinder of the family to a rest point followed by a broken Floer trajectory of
`(H₁, J₁)` to `v`. -/
theorem brokenContinuationSpaceBoundary_eq_iUnion_range :
    h.brokenContinuationSpaceBoundary u v =
      (⋃ z, range (h.brokenContinuationSpaceSourceComp u z v)) ∪
        ⋃ z, range (h.brokenContinuationSpaceTargetComp u z v) := by
  refine Flow.IsBrokenOrbitEmbedding.brokenOrbitSpaceBoundary_eq_iUnion_range_concatLeft_union
    h.isBrokenOrbitEmbedding_left h.familyTiltedAction_lt h.continuous_tilted
    h.isBrokenOrbitEmbedding_right h.tiltedLevels_ne (h.exists_tiltedLevels_mem_Ioo hsep₀ hsep₁)
    (fun x hx ↦ ?_) u v
  exact (h.exists_endCylinder_eq_of_forall_eq h.left h.right h.nonempty_parameters hx).imp
    (fun ⟨z, hz⟩ ↦ ⟨z, hz⟩) fun ⟨z, hz⟩ ↦ ⟨z, hz⟩

/-- **The boundary is closed** in the compactified space, if there are countably many levels and
finitely many one-periodic orbits in `Q` at both ends, and the levels of each end separate the
actions of its orbits in `Q`. -/
theorem isClosed_brokenContinuationSpaceBoundary [Countable ι₀] [Countable ι₁]
    (hfin₀ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 | ∀ t, x t ∈ Q}.Finite)
    (hfin₁ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 | ∀ t, x t ∈ Q}.Finite) :
    IsClosed (h.brokenContinuationSpaceBoundary u v) := by
  obtain ⟨_, _⟩ := h.compactSpace_and_metrizableSpace
  exact Flow.isClosed_brokenOrbitSpaceBoundary h.familyTiltedAction_lt h.continuous_tilted
    h.tiltedLevels_ne (h.exists_tiltedLevels_mem_Ioo hsep₀ hsep₁)
    (h.finite_setOf_forall_shiftedCylinderFamilyFlow_eq h.left h.right hfin₀ hfin₁)

end Boundary

end IsNondegenerate.IsTiltedFloerHomotopyFamily

end TauCeti.SmoothTwoForm
