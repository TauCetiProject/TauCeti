/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Covering

/-!
# Short paths in the universal cover

A point of the universal cover `UniversalCover x₀` is a point `x` together with a homotopy class of
paths from `x₀` to `x`. This file describes the points near the class of the constant path at `x₀`
by *short* paths, those which stay in a small neighbourhood `V` of `x₀`.

* The class of a path which stays near `x₀` is near the class of the constant path
  (`TauCeti.UniversalCover.exists_mem_nhds_forall_mk_mem`).
* When `X` is locally path-connected and semilocally simply connected, the endpoint projection is a
  local homeomorphism, so conversely a point near the class of the constant path is the class of
  *every* path from `x₀` to its endpoint which stays in `V`
  (`TauCeti.UniversalCover.exists_mem_nhds_eventually_forall_eq_mk`).

So a function on the universal cover given by a formula on the classes of some short paths, one for
each endpoint near `x₀`, is controlled near the class of the constant path by this formula. This is
used to check the continuity of a homomorphism out of the universal cover of a topological group.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace TauCeti.UniversalCover

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- **Short paths have classes near the class of the constant path.** Every neighbourhood `W` of the
class of the constant path at `x₀` contains the classes of all the paths from `x₀` which stay in
some neighbourhood `V` of `x₀`. -/
theorem exists_mem_nhds_forall_mk_mem {W : Set (UniversalCover x₀)}
    (hW : W ∈ 𝓝 (mk x₀ (Path.Homotopic.Quotient.refl x₀))) :
    ∃ V ∈ 𝓝 x₀, ∀ {y : X} (p : Path x₀ y), (∀ t, p t ∈ V) → mk y (.mk p) ∈ W := by
  -- The class of a based path depends continuously on it, for the compact-open topology.
  have hrefl : ofBasedPath x₀ (BasedPath.refl x₀) = mk x₀ (Path.Homotopic.Quotient.refl x₀) := by
    rw [← BasedPath.ofPath_refl, ofBasedPath_ofPath, Path.Homotopic.Quotient.mk_refl]
  have hcomap := (continuous_ofBasedPath x₀).continuousAt (x := BasedPath.refl x₀)
    |>.preimage_mem_nhds (hrefl ▸ hW)
  have hind : IsInducing fun γ : BasedPath x₀ ↦ γ.val := ⟨rfl⟩
  obtain ⟨O, hO, hOW⟩ := hind.nhds_eq_comap _ ▸ hcomap
  -- The maps near the constant map contain those with values in a neighbourhood of `x₀`.
  obtain ⟨V, hV, hVO⟩ : ∃ V ∈ 𝓝 x₀, ∀ f : C(I, X), (∀ t, f t ∈ V) → f ∈ O := by
    have hconst : (BasedPath.refl x₀).val = ContinuousMap.const I x₀ := by
      ext t
      simp [← BasedPath.ofPath_refl]
    rw [hconst, ContinuousMap.mem_nhds_iff] at hO
    obtain ⟨S, hS, hSx, hSO⟩ := hO
    refine ⟨⋂ s ∈ {s ∈ S | s.1.Nonempty}, s.2, (biInter_mem (hS.sep _)).2 ?_, fun f hf ↦
      hSO fun K U hKU t ht ↦ mem_iInter₂.1 (hf t) (K, U) ⟨hKU, t, ht⟩⟩
    rintro ⟨K, U⟩ ⟨hKU, t, ht⟩
    exact (hSx K U hKU).2.1.mem_nhds ((hSx K U hKU).2.2 ht)
  exact ⟨V, hV, fun {y} p hp ↦ by
    rw [← ofBasedPath_ofPath]
    exact hOW (hVO p.toContinuousMap hp)⟩

/-- **Points near the class of the constant path are the classes of short paths.** Let `X` be
locally path-connected and semilocally simply connected. There is a neighbourhood `V` of `x₀` such
that every point `u` of the universal cover close enough to the class of the constant path at `x₀`
is the class of every path from `x₀` to the endpoint of `u` which stays in `V`. -/
theorem exists_mem_nhds_eventually_forall_eq_mk [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    ∃ V ∈ 𝓝 x₀, ∀ᶠ u in 𝓝 (mk x₀ (Path.Homotopic.Quotient.refl x₀)),
      ∀ p : Path x₀ u.proj, (∀ t, p t ∈ V) → u = mk u.proj (.mk p) := by
  -- The projection is injective on a neighbourhood `O` of the class of the constant path.
  obtain ⟨O, hO, h₀O, hinj⟩ := (isCoveringMap x₀).isLocalHomeomorph.isLocallyInjective
    (mk x₀ (Path.Homotopic.Quotient.refl x₀))
  obtain ⟨V, hV, hVO⟩ := exists_mem_nhds_forall_mk_mem (hO.mem_nhds h₀O)
  exact ⟨V, hV, eventually_of_mem (hO.mem_nhds h₀O) fun u hu p hp ↦ hinj hu (hVO p hp) rfl⟩

end TauCeti.UniversalCover
