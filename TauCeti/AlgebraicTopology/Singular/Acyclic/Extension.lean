/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Acyclic.FundamentalGroup
import TauCeti.AlgebraicTopology.PathComponent
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.OpenCover
import TauCeti.AlgebraicTopology.Singular.Acyclic.HomotopyPushout

/-!
# Extending maps along acyclic maps

Let `f : X → Y` be an acyclic map, that is, a map whose homotopy fibres are acyclic spaces. This
file proves that maps out of `Y` are determined up to homotopy by their composites with `f`, and
that a map `g : X → Z` extends along `f`, up to homotopy, exactly when it kills the kernel of `f` on
fundamental groups. The target `Z` is an arbitrary space; `Y` has CW type, and for the existence
statement `X` is a path-connected space of CW type.

The textbook proof is by obstruction theory with local coefficients. We use homotopy pushouts
instead. Let `D` be the double mapping cylinder of the span `Z ← X → Y` formed by `g` and `f`.

* **Existence.** If `g` kills the kernel of `f`, then the inclusion `Z → D` is a weak homotopy
  equivalence (`ContinuousMap.IsAcyclicMap.isWeakHomotopyEquivalence_segmentInl_iff`). As `Y` has CW
  type, the inclusion `Y → D` lifts up to homotopy to a map `k : Y → Z`. The maps `k ∘ f` and `g`
  become homotopic in `D`, so they are homotopic, as `X` has CW type. If `Z` is not path-connected,
  this applies to the path component which contains the image of `g`.
* **Uniqueness.** Take `g = f`. The folding map `D → Y` is a retraction of both inclusions `Y → D`.
  So the first inclusion is injective on fundamental groups; being acyclic, it is a weak homotopy
  equivalence. Hence so is the folding map, and the two inclusions are homotopic because `Y` has CW
  type. Two maps `h₀, h₁ : Y → Z` with a homotopy from `h₀ ∘ f` to `h₁ ∘ f` glue to a map `D → Z`,
  whose composites with the two inclusions are `h₀` and `h₁`.

## Main results

* `ContinuousMap.IsAcyclicMap.homotopic_of_comp_homotopic`,
  `ContinuousMap.IsAcyclicMap.comp_homotopic_comp_iff`: uniqueness.
* `ContinuousMap.IsAcyclicMap.exists_comp_homotopic_iff`: existence.

## References

* C. Weibel, *The K-book*, Chapter IV, Theorem 1.5.
* J.-C. Hausmann and D. Husemoller, *Acyclic maps*, Enseign. Math. (2) 25 (1979), 53–75.
-/

public section

open TauCeti TauCeti.GraphOfSpaces

universe u

namespace ContinuousMap.IsAcyclicMap

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Y)} [CWType Y]

/-- The two inclusions of the target of an acyclic map into its double mapping cylinder with itself
are homotopic. -/
private theorem segmentInl_homotopic_segmentInr (hf : f.IsAcyclicMap) :
    (GraphOfSpaces.segmentInl f f).Homotopic (GraphOfSpaces.segmentInr f f) := by
  -- Both inclusions are sections of the folding map `d`.
  let d : C((segment f f).TotalSpace, Y) :=
    segmentLift f f (.id Y) (.id Y) (f.comp .fst) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hl : d.comp (GraphOfSpaces.segmentInl f f) = .id Y := segmentLift_comp_segmentInl ..
  have hr : d.comp (GraphOfSpaces.segmentInr f f) = .id Y := segmentLift_comp_segmentInr ..
  have hinl : (GraphOfSpaces.segmentInl f f).IsWeakHomotopyEquivalence :=
    (hf.segmentInl f).isWeakHomotopyEquivalence_iff.2 fun y ↦
      Homotopic.fundamentalGroup_map_injective_of_comp_homotopic_id (r := d) (by rw [hl]) y
  have hd : d.IsWeakHomotopyEquivalence :=
    hinl.of_precomp (hl ▸ IsWeakHomotopyEquivalence.id)
  exact hd.homotopic_of_comp_homotopic (by rw [hl, hr])

/-- **Extensions along an acyclic map are unique up to homotopy.** If `f : X → Y` is acyclic and `Y`
has CW type, then two maps `h₀, h₁ : Y → Z` are homotopic as soon as `h₀ ∘ f` and `h₁ ∘ f` are. -/
theorem homotopic_of_comp_homotopic (hf : f.IsAcyclicMap) {h₀ h₁ : C(Y, Z)}
    (h : (h₀.comp f).Homotopic (h₁.comp f)) : h₀.Homotopic h₁ := by
  obtain ⟨H⟩ := h
  let k : C((segment f f).TotalSpace, Z) :=
    segmentLift f f h₀ h₁ (H.toContinuousMap.comp .prodSwap) (fun _ ↦ by simp) (fun _ ↦ by simp)
  have h₀k : k.comp (GraphOfSpaces.segmentInl f f) = h₀ := segmentLift_comp_segmentInl ..
  have h₁k : k.comp (GraphOfSpaces.segmentInr f f) = h₁ := segmentLift_comp_segmentInr ..
  rw [← h₀k, ← h₁k]
  exact (Homotopic.refl k).comp hf.segmentInl_homotopic_segmentInr

/-- Two maps out of the target of an acyclic map are homotopic exactly when their composites with
the acyclic map are. -/
theorem comp_homotopic_comp_iff (hf : f.IsAcyclicMap) {h₀ h₁ : C(Y, Z)} :
    (h₀.comp f).Homotopic (h₁.comp f) ↔ h₀.Homotopic h₁ :=
  ⟨hf.homotopic_of_comp_homotopic, fun h ↦ h.comp (.refl f)⟩

variable [CWType X] [PathConnectedSpace X]

/-- The existence part of `exists_comp_homotopic_iff` for a path-connected target. -/
private theorem exists_comp_homotopic_of_pathConnectedSpace [PathConnectedSpace Z]
    (hf : f.IsAcyclicMap) (g : C(X, Z)) (x : X)
    (h : (FundamentalGroup.map f x).ker ≤ (FundamentalGroup.map g x).ker) :
    ∃ k : C(Y, Z), (k.comp f).Homotopic g := by
  have hw := (hf.isWeakHomotopyEquivalence_segmentInl_iff g x).2 h
  obtain ⟨k, hk⟩ := hw.exists_comp_homotopic (GraphOfSpaces.segmentInr g f)
  refine ⟨k, hw.homotopic_of_comp_homotopic ?_⟩
  rw [← comp_assoc]
  exact (hk.comp (.refl f)).trans (homotopic_segmentInl_comp_segmentInr_comp g f).symm

/-- **Extension along acyclic maps.** Let `f : X → Y` be an acyclic map between spaces of CW type,
with `X` path-connected. A map `g : X → Z` extends along `f` up to homotopy exactly when it kills
the kernel of `f` on fundamental groups. -/
theorem exists_comp_homotopic_iff (hf : f.IsAcyclicMap) (g : C(X, Z)) (x : X) :
    (∃ k : C(Y, Z), (k.comp f).Homotopic g) ↔
      (FundamentalGroup.map f x).ker ≤ (FundamentalGroup.map g x).ker := by
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk.ker_fundamentalGroupMap, FundamentalGroup.map_comp, ← MonoidHom.comap_ker]
    exact MonoidHom.ker_le_comap _ _
  · intro h
    -- The image of `g` lies in one path component of `Z`, with the same fundamental group.
    obtain ⟨z, hz⟩ : ∃ z, g x = z := ⟨_, rfl⟩
    have hg := g.subtypeVal_comp_codRestrictPathComponent hz
    generalize g.codRestrictPathComponent hz = g' at hg
    clear hz
    subst hg
    rw [FundamentalGroup.map_comp, MonoidHom.ker_comp_of_injective _ _
      (FundamentalGroup.map_subtypeVal_pathComponent_injective z (g' x))] at h
    obtain ⟨k, hk⟩ := hf.exists_comp_homotopic_of_pathConnectedSpace g' x h
    refine ⟨(ContinuousMap.subtypeVal _).comp k, ?_⟩
    rw [comp_assoc]
    exact (Homotopic.refl _).comp hk

end ContinuousMap.IsAcyclicMap
