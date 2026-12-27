/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Semiregular bipartite graphs

A locally finite graph is bipartite semiregular if it admits a two-colouring with constant
degree on each colour class. This includes regular bipartite graphs, as in Brouwer and
Haemers, *Spectra of Graphs* (2012), Corollary 3.9.2.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]

/-- A proper two-colouring exists with degrees constant on each colour class.
The two degrees may coincide. -/
def IsBipartiteSemiregular (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ c : G.Coloring Bool, Function.FactorsThrough (fun v ↦ G.degree v) c

theorem isBipartiteSemiregular_iff :
    G.IsBipartiteSemiregular ↔
      ∃ c : G.Coloring Bool, Function.FactorsThrough (fun v ↦ G.degree v) c := Iff.rfl

theorem IsBipartiteSemiregular.isBipartite (h : G.IsBipartiteSemiregular) : G.IsBipartite := by
  obtain ⟨c, _⟩ := h
  simpa [IsBipartite] using c.colorable

theorem IsBipartite.isBipartiteSemiregular (h : G.IsBipartite) {d : ℕ}
    (hd : G.IsRegularOfDegree d) : G.IsBipartiteSemiregular :=
  ⟨h.toColoring (by simp), fun x y _ ↦ (hd x).trans (hd y).symm⟩

theorem IsBipartiteSemiregular.of_iso (h : G.IsBipartiteSemiregular) (e : H ≃g G) :
    H.IsBipartiteSemiregular := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.comap e.toHom, ?_⟩
  simpa [Function.comp_def] using hc.comp_right e

theorem Iso.isBipartiteSemiregular_iff (e : G ≃g H) :
    G.IsBipartiteSemiregular ↔ H.IsBipartiteSemiregular :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

end SimpleGraph
