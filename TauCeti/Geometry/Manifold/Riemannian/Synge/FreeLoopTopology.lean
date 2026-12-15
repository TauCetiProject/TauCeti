/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.FreeLoop

/-!
# A noncontractible free loop from a nontrivial fundamental group

A path-connected non-simply-connected space has a nonidentity loop class at every basepoint.
Choosing a representative loop, its circle map is not freely homotopic to a constant.
-/

public section

open Set Topology

noncomputable section

namespace TauCeti.Manifold.Synge

/-- A path-connected non-simply-connected space has a nontrivial fundamental-group element at every
basepoint. -/
theorem exists_ne_one_fundamentalGroup {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (h : ¬ SimplyConnectedSpace X) :
    ∃ x : X, ∃ g : FundamentalGroup X x, g ≠ 1 := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  have hns : ¬ Subsingleton (FundamentalGroup X x) := by
    intro hs
    have : Subsingleton (FundamentalGroup X x) := hs
    exact h (TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup x)
  classical
  obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup X x, g ≠ 1 := by
    by_contra hno
    apply hns
    refine ⟨fun a b => ?_⟩
    have ha : a = 1 := by
      by_contra ha
      exact hno ⟨a, ha⟩
    have hb : b = 1 := by
      by_contra hb
      exact hno ⟨b, hb⟩
    rw [ha, hb]
  exact ⟨x, g, hg⟩

/-- A non-simply-connected path-connected space has a loop which is not freely homotopic to a
constant loop. -/
theorem exists_noncontractible_loop_of_not_simplyConnected
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (h : ¬ SimplyConnectedSpace X) :
    ∃ γ : C(Circle, X), γ ∉ TauCeti.contractibleLoops X := by
  obtain ⟨x, g, hg⟩ := exists_ne_one_fundamentalGroup h
  let γ : Path x x := Quotient.out (FundamentalGroup.toPath g)
  have hrepr : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    FundamentalGroup.fromPath_mk_out g
  have hnot : γ.toCircle ∉ TauCeti.contractibleLoops X := by
    intro hmem
    have hjoin : Joined γ.toCircle (Path.refl x).toCircle := by
      have hmem' := (TauCeti.mem_contractibleLoops_iff_joined_const).1 hmem
      simpa [Path.toCircle_refl x, Path.toCircle_one γ] using hmem'
    have hconj := (Path.joined_toCircle_iff_isConj (γ₀ := γ) (γ₁ := Path.refl x)).1 hjoin
    have hconj' : IsConj g 1 := by
      rw [hrepr] at hconj
      simpa [FundamentalGroup.one_def] using hconj
    exact hg (isConj_one_left.mp hconj')
  exact ⟨γ.toCircle, hnot⟩

end TauCeti.Manifold.Synge
