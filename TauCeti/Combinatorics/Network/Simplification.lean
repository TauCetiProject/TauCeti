/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Walk

/-!
# Simplifying an arrow family for vertex-disjoint paths

`TauCeti.SimplificationHom Q` keeps one arrow for each ordered pair joined by an arrow of `Q`,
including loops. This is the reduction used in `TauCeti.exists_paths_vertexSeparator_sum_eq`:
even if some arrow types are infinite, the simplified ones are finite.

`TauCeti.ArrowWalk.toSimplification` forgets the choice of parallel arrows and
`TauCeti.ArrowWalk.liftSimplification` chooses a representative for each inhabited arrow type. Both
preserve the entire vertex list. Thus an indexed packing can be moved in either direction without
changing the indices using each vertex, even if some walks coincide. By
`TauCeti.reachableAvoiding_simplificationHom_iff`, the vertex separators are also unchanged.

For internally disjoint paths between distinct terminals the only possible collisions are between
direct arrows. These must be counted separately in the adjacent-terminal form of Menger's theorem.
-/

public section

namespace TauCeti

universe u v

variable {V : Type u} {Q : V → V → Type v} {s t x : V}

variable (Q) in
/-- The arrow family with a single arrow from `s` to `t` if `Q s t` is inhabited and none
otherwise. The abbreviation lets instance search see the subsingleton and finite arrow types. -/
abbrev SimplificationHom (s t : V) : Type := PLift (Nonempty (Q s t))

namespace ArrowWalk

/-! ### Projection -/

private abbrev projectionPrefunctor : @Prefunctor V ⟨Q⟩ V ⟨SimplificationHom Q⟩ :=
  @Prefunctor.mk V ⟨Q⟩ V ⟨SimplificationHom Q⟩ id fun e ↦ ⟨⟨e⟩⟩

/-- Forget which arrow was used at each step of a walk. -/
def toSimplification (p : ArrowWalk Q s t) : ArrowWalk (SimplificationHom Q) s t :=
  @Prefunctor.mapPath V ⟨Q⟩ V ⟨SimplificationHom Q⟩ projectionPrefunctor s t p

@[simp]
theorem toSimplification_nil (s : V) : (nil (Q := Q) s).toSimplification = nil s :=
  @Prefunctor.mapPath_nil V ⟨Q⟩ V ⟨SimplificationHom Q⟩ projectionPrefunctor s

@[simp]
theorem toSimplification_cons (p : ArrowWalk Q s t) (e : Q t x) :
    (p.cons e).toSimplification = p.toSimplification.cons ⟨⟨e⟩⟩ :=
  @Prefunctor.mapPath_cons V ⟨Q⟩ V ⟨SimplificationHom Q⟩ projectionPrefunctor s t x p e

@[simp]
theorem toSimplification_comp (p : ArrowWalk Q s t) (q : ArrowWalk Q t x) :
    (p.comp q).toSimplification = p.toSimplification.comp q.toSimplification :=
  @Prefunctor.mapPath_comp V ⟨Q⟩ V ⟨SimplificationHom Q⟩ projectionPrefunctor s t p x q

@[simp]
theorem length_toSimplification (p : ArrowWalk Q s t) :
    p.toSimplification.length = p.length :=
  @Prefunctor.length_mapPath V V ⟨Q⟩ ⟨SimplificationHom Q⟩ projectionPrefunctor s t p

/-- Projecting a walk keeps its vertices in order, including repetitions. -/
@[simp]
theorem vertices_toSimplification (p : ArrowWalk Q s t) :
    p.toSimplification.vertices = p.vertices :=
  vertices_mapPath_of_obj_eq_id projectionPrefunctor rfl p

@[simp]
theorem isPath_toSimplification_iff (p : ArrowWalk Q s t) :
    p.toSimplification.IsPath ↔ p.IsPath := by
  simp only [isPath_def, vertices_toSimplification]

@[simp]
theorem internallyDisjoint_toSimplification_iff (p q : ArrowWalk Q s t) :
    p.toSimplification.InternallyDisjoint q.toSimplification ↔ p.InternallyDisjoint q := by
  simp only [internallyDisjoint_def, vertices_toSimplification]

/-- Projection identifies exactly the walks with the same vertex sequence. -/
@[simp]
theorem toSimplification_eq_iff {p q : ArrowWalk Q s t} :
    p.toSimplification = q.toSimplification ↔ p.vertices = q.vertices := by
  rw [← vertices_injective.eq_iff, vertices_toSimplification, vertices_toSimplification]

/-! ### Lifting -/

private noncomputable abbrev liftingPrefunctor : @Prefunctor V ⟨SimplificationHom Q⟩ V ⟨Q⟩ :=
  @Prefunctor.mk V ⟨SimplificationHom Q⟩ V ⟨Q⟩ id fun e ↦ Classical.choice e.down

/-- Lift a simplified walk using one fixed representative of each inhabited arrow type. -/
noncomputable def liftSimplification (p : ArrowWalk (SimplificationHom Q) s t) : ArrowWalk Q s t :=
  @Prefunctor.mapPath V ⟨SimplificationHom Q⟩ V ⟨Q⟩ liftingPrefunctor s t p

@[simp]
theorem liftSimplification_nil (s : V) :
    (nil (Q := SimplificationHom Q) s).liftSimplification = nil s :=
  @Prefunctor.mapPath_nil V ⟨SimplificationHom Q⟩ V ⟨Q⟩ liftingPrefunctor s

@[simp]
theorem liftSimplification_cons (p : ArrowWalk (SimplificationHom Q) s t)
    (e : SimplificationHom Q t x) :
    (p.cons e).liftSimplification = p.liftSimplification.cons (Classical.choice e.down) :=
  @Prefunctor.mapPath_cons V ⟨SimplificationHom Q⟩ V ⟨Q⟩ liftingPrefunctor s t x p e

@[simp]
theorem liftSimplification_comp (p : ArrowWalk (SimplificationHom Q) s t)
    (q : ArrowWalk (SimplificationHom Q) t x) :
    (p.comp q).liftSimplification = p.liftSimplification.comp q.liftSimplification :=
  @Prefunctor.mapPath_comp V ⟨SimplificationHom Q⟩ V ⟨Q⟩ liftingPrefunctor s t p x q

@[simp]
theorem length_liftSimplification (p : ArrowWalk (SimplificationHom Q) s t) :
    p.liftSimplification.length = p.length :=
  @Prefunctor.length_mapPath V V ⟨SimplificationHom Q⟩ ⟨Q⟩ liftingPrefunctor s t p

/-- Lifting a walk keeps its vertices in order, including repetitions. -/
@[simp]
theorem vertices_liftSimplification (p : ArrowWalk (SimplificationHom Q) s t) :
    p.liftSimplification.vertices = p.vertices :=
  vertices_mapPath_of_obj_eq_id liftingPrefunctor rfl p

@[simp]
theorem isPath_liftSimplification_iff (p : ArrowWalk (SimplificationHom Q) s t) :
    p.liftSimplification.IsPath ↔ p.IsPath := by
  simp only [isPath_def, vertices_liftSimplification]

@[simp]
theorem internallyDisjoint_liftSimplification_iff (p q : ArrowWalk (SimplificationHom Q) s t) :
    p.liftSimplification.InternallyDisjoint q.liftSimplification ↔ p.InternallyDisjoint q := by
  simp only [internallyDisjoint_def, vertices_liftSimplification]

/-- Projecting a lift recovers the simplified walk. Lifting a projection can change arrows. -/
@[simp]
theorem toSimplification_liftSimplification (p : ArrowWalk (SimplificationHom Q) s t) :
    p.liftSimplification.toSimplification = p := by
  apply vertices_injective
  rw [vertices_toSimplification, vertices_liftSimplification]

/-- Distinct simplified walks always have distinct lifts. -/
theorem liftSimplification_injective :
    Function.Injective (liftSimplification : ArrowWalk (SimplificationHom Q) s t → _) :=
  Function.LeftInverse.injective (g := toSimplification) toSimplification_liftSimplification

@[simp]
theorem liftSimplification_inj {p q : ArrowWalk (SimplificationHom Q) s t} :
    p.liftSimplification = q.liftSimplification ↔ p = q :=
  liftSimplification_injective.eq_iff

/-! ### Direct arrows and vertex separators -/

/-- An internally disjoint walk can have the same projection as a path between distinct terminals
exactly when both consist of a single direct arrow. -/
theorem InternallyDisjoint.toSimplification_eq_iff {p q : ArrowWalk Q s t}
    (h : p.InternallyDisjoint q) (hst : s ≠ t) (hp : p.IsPath) :
    p.toSimplification = q.toSimplification ↔
      (∃ e : Q s t, p = (nil s).cons e) ∧ (∃ e : Q s t, q = (nil s).cons e) := by
  rw [ArrowWalk.toSimplification_eq_iff]
  constructor
  · intro heq
    have direct (r : ArrowWalk Q s t) (hr : r.vertices = p.vertices) :
        ∃ e : Q s t, r = (nil s).cons e := by
      have hrp : r.IsPath := by rwa [isPath_def, hr, ← isPath_def]
      obtain ⟨x, y, e, he, hx, hy⟩ := r.exists_mem_arrows_source_mem_target_notMem
        (C := {t}ᶜ) hst (by simp)
      have hxp := r.source_mem_vertices_of_mem_arrows he
      rw [hr] at hxp
      obtain rfl : x = s := (internallyDisjoint_def.mp h x hxp (heq ▸ hxp)).resolve_right hx
      obtain rfl : y = t := by simpa using hy
      exact ⟨e, hrp.eq_cons_of_mem_arrows he⟩
    exact ⟨direct p rfl, direct q heq.symm⟩
  · rintro ⟨⟨e, rfl⟩, ⟨f, rfl⟩⟩
    simp only [vertices_cons, vertices_nil]

end ArrowWalk

/-- Simplification preserves reachability after deleting any vertex set, hence also the vertex
separators between any two terminal sets. -/
@[simp]
theorem reachableAvoiding_simplificationHom_iff {X : Set V} :
    ReachableAvoiding (SimplificationHom Q) X s t ↔ ReachableAvoiding Q X s t := by
  rw [reachableAvoiding_def, reachableAvoiding_def]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.liftSimplification, by rwa [ArrowWalk.vertices_liftSimplification]⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.toSimplification, by rwa [ArrowWalk.vertices_toSimplification]⟩

end TauCeti
