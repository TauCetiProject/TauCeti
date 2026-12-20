/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Gluing sections with a common generic value

An injective evaluation on nonempty opens detects agreement on overlaps. If evaluation
factors through each stalk, membership in every stalk image characterizes regular sections.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

/-- On an irreducible scheme a generic value comes from a section exactly when it comes
from a germ at every point. The maps to the common target need no additive structure. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.mem_range_sections_iff_forall_mem_range_stalk
    {X : Scheme.{u}} [IrreducibleSpace X] (F : Scheme.Modules X) {A : Type*}
    (ev : ∀ V : X.Opens, [Nonempty V] → Γ(F, V) → A)
    (st : ∀ x : X, F.presheaf.stalk x → A)
    (hinj : ∀ V : X.Opens, [Nonempty V] → Function.Injective (ev V))
    (hg : ∀ (x : X) (V : X.Opens) [Nonempty V] (hx : x ∈ V) (s : Γ(F, V)),
      st x (F.presheaf.germ V x hx s) = ev V s)
    {U : X.Opens} [Nonempty U] (q : A) :
    q ∈ Set.range (ev U) ↔ ∀ x ∈ U, q ∈ Set.range (st x) := by
  constructor
  · rintro ⟨s, rfl⟩ x hx
    exact ⟨_, hg x U hx s⟩
  intro hq
  have res {V W : X.Opens} [Nonempty V] [Nonempty W] (i : W ⟶ V) (s : Γ(F, V)) :
      ev W (F.presheaf.map i.op s) = ev V s := by
    obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty W›
    rw [← hg x W hx, F.presheaf.germ_res_apply, hg]
  have localLift : ∀ x : U, ∃ (V : X.Opens) (_ : Nonempty V) (_ : (x : X) ∈ V)
      (_ : V ≤ U) (s : Γ(F, V)), ev V s = q := by
    intro x
    obtain ⟨m, hm⟩ := hq x x.property
    obtain ⟨V, hVU, hxV, t, rfl⟩ := F.presheaf.exists_le_germ_eq m x.property
    have hne : Nonempty V := ⟨⟨x.val, hxV⟩⟩
    exact ⟨V, hne, hxV, hVU, t, (hg x V hxV t).symm.trans hm⟩
  choose V hneV hxV hVU t ht using localLift
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf V t := fun x y ↦ by
    have : Nonempty (V x ⊓ V y : X.Opens) :=
      ⟨⟨genericPoint X, Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩⟩
    exact hinj (V x ⊓ V y) (by
      rw [res (Opens.infLELeft _ _), res (Opens.infLERight _ _), ht x, ht y])
  obtain ⟨tU, htU, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) V U (fun x ↦ homOfLE (hVU x))
    (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩) t hcompat
  obtain ⟨x⟩ := ‹Nonempty U›
  have := hneV x
  exact ⟨tU, by rw [← res (homOfLE (hVU x)) tU,
    show F.presheaf.map (homOfLE (hVU x)).op tU = t x from htU x, ht x]⟩

end TauCeti.AlgebraicGeometry
