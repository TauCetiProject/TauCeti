/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Path.Power
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Data.List.Nodup

/-!
# Simplicity of paths in a finite path space

If there are only finitely many paths between two fixed vertices, every such path visits
each vertex at most once. No acyclicity assumption on the whole quiver is needed: cycles
outside the paths between the chosen endpoints are allowed.

`Quiver.Path.finite_of_comp` transfers finiteness to the paths between intermediate vertices
by adjoining fixed initial and final paths. Together with `Quiver.Path.eq_nil_of_finite`,
it rules out nontrivial closed subpaths and gives `Quiver.Path.vertices_nodup_of_finite`.
This simplicity property is used when exchanging tails of intersecting paths: a vertex
strictly before the exchange cannot also occur after it on the same path.
-/

public section

namespace Quiver.Path

universe u v

variable {V : Type u} [Quiver.{v} V] {a b c d : V}

/-- If there are finitely many paths from `a` to `d`, adjoining a fixed path from `a` to `b`
and one from `c` to `d` shows that there are finitely many paths from `b` to `c`. -/
theorem finite_of_comp (p : Path a b) (q : Path c d) [Finite (Path a d)] :
    Finite (Path b c) :=
  Finite.of_injective (fun r : Path b c ↦ (p.comp r).comp q)
    (q.comp_injective_left.comp p.comp_injective_right)

/-- A path in a finite path space visits each vertex at most once, even if the quiver
has directed cycles elsewhere. -/
theorem vertices_nodup_of_finite (p : Path a b) [Finite (Path a b)] :
    p.vertices.Nodup := by
  -- The endpoint changes when passing to a prefix, so generalize its finiteness instance.
  revert ‹Finite (Path a b)›
  induction p with
  | nil => intro; simp
  | @cons b c p e ih =>
    intro hfinite
    have := finite_of_comp (nil : Path a a) e.toPath
    rw [vertices_cons, List.nodup_concat]
    refine ⟨fun hc ↦ ?_, ih⟩
    obtain ⟨p₁, p₂, -⟩ := p.exists_eq_comp_of_mem_vertices hc
    have := finite_of_comp p₁ (nil : Path c c)
    exact cons_ne_nil p₂ e (p₂.cons e).eq_nil_of_finite

end Quiver.Path
