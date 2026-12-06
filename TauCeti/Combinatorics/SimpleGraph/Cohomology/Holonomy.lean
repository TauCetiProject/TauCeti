/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Basic
public import TauCeti.Combinatorics.SimpleGraph.ComponentRoot

/-!
# Holonomy of graph cochains along walks

The **holonomy** of a `1`-cochain `σ` of a simple graph along a walk is the product of the values of
`σ` on the darts of the walk. It is multiplicative under concatenation, inverted by reversal, and
along a walk from `u` to `v` the holonomy of the coboundary of `φ` is `φ v / φ u`.

Holonomy detects first cohomology: a cochain is a coboundary exactly when its holonomy along every
closed walk is trivial, so two cochains have the same class in `H¹(G, A)` exactly when they have the
same holonomy along every closed walk. On a forest a path is determined by its endpoints, so every
cochain is a coboundary and the first cohomology is trivial.

These are the invariants classifying parameter families attached to the edges of a graph up to a
change of vertex scalars, such as the leading units of the parameters of a simply laced quiver Hecke
algebra.

## Main definitions

* `SimpleGraph.Walk.holonomy`: the holonomy of a cochain along a walk, as a homomorphism in the
  cochain.

## Main results

* `SimpleGraph.Walk.holonomy_append`, `SimpleGraph.Walk.holonomy_reverse`: behaviour under
  concatenation and reversal.
* `SimpleGraph.Walk.holonomy_coboundary`: the holonomy of a coboundary telescopes.
* `SimpleGraph.FirstCohomology.mk_eq_one_of_forall_isPath`: a cochain whose holonomy along paths
  depends only on their endpoints is a coboundary.
* `SimpleGraph.FirstCohomology.mk_eq_one_iff_forall_holonomy`: a cochain is a coboundary exactly
  when its holonomy along every closed walk is trivial.
* `SimpleGraph.FirstCohomology.mk_eq_mk_iff_forall_holonomy`: two cochains have the same class
  exactly when they have the same holonomy along every closed walk.
* `SimpleGraph.IsAcyclic.mk_eq_one`, `SimpleGraph.IsAcyclic.subsingleton_firstCohomology`: the
  first cohomology of a forest is trivial.

## References

C. Couture, *Skew-Zigzag Algebras*, Section 4, https://arxiv.org/abs/1509.08405, for the first
cohomology of a graph with coefficients in the units of a field, and the integration of a cochain
along paths from a root of every connected component.

The proof of `SimpleGraph.FirstCohomology.mk_eq_one_of_forall_isPath` restates for graph cochains
the integration of transition factors along the paths `SimpleGraph.componentPath` that Tau Ceti
first gave for skew-zigzag parameters, as `isGaugeEquivalent_one_of_walkTransition_eq` in
`TauCeti/RepresentationTheory/Quiver/Zigzag/Potential.lean`; that file now derives its results
from this one.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A : Type*} [CommGroup A]

namespace Walk

/-- The **holonomy** of a `1`-cochain along a walk: the product of its values on the darts of the
walk. It is a homomorphism in the cochain. -/
def holonomy {u v : V} (p : G.Walk u v) : G.oneCochains A →* A where
  toFun σ := (p.darts.map (σ : G.Dart → A)).prod
  map_one' := by simp [Pi.one_def]
  map_mul' σ τ := by simp [Pi.mul_def, List.prod_map_mul]

theorem holonomy_apply {u v : V} (p : G.Walk u v) (σ : G.oneCochains A) :
    p.holonomy σ = (p.darts.map (σ : G.Dart → A)).prod := (rfl)

@[simp]
theorem holonomy_nil {u : V} (σ : G.oneCochains A) : (nil : G.Walk u u).holonomy σ = 1 := by
  simp [holonomy_apply]

@[simp]
theorem holonomy_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (σ : G.oneCochains A) :
    (cons h p).holonomy σ = (σ : G.Dart → A) ⟨(u, v), h⟩ * p.holonomy σ := by
  simp [holonomy_apply]

@[simp]
theorem holonomy_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (σ : G.oneCochains A) :
    (p.append q).holonomy σ = p.holonomy σ * q.holonomy σ := by
  simp [holonomy_apply]

@[simp]
theorem holonomy_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) (σ : G.oneCochains A) :
    (p.concat h).holonomy σ = p.holonomy σ * (σ : G.Dart → A) ⟨(v, w), h⟩ := by
  simp [concat_eq_append]

theorem holonomy_toWalk {u v : V} (h : G.Adj u v) (σ : G.oneCochains A) :
    h.toWalk.holonomy σ = (σ : G.Dart → A) ⟨(u, v), h⟩ := by
  simp [holonomy_apply]

/-- Reversing a walk inverts the holonomy, since reversing a dart inverts the value of a cochain. -/
@[simp]
theorem holonomy_reverse {u v : V} (p : G.Walk u v) (σ : G.oneCochains A) :
    p.reverse.holonomy σ = (p.holonomy σ)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp [ih, mul_comm, ← oneCochains_apply_symm σ ⟨(_, _), h⟩]

/-- **The holonomy of a coboundary telescopes**: along a walk from `u` to `v` it is the quotient of
the values at `v` and at `u`. -/
@[simp]
theorem holonomy_coboundary {u v : V} (p : G.Walk u v) (φ : V → A) :
    p.holonomy (G.coboundary A φ) = φ v / φ u := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

end Walk

namespace FirstCohomology

/-- **A cochain whose holonomy along paths depends only on their endpoints is a coboundary**: the
holonomy along a path from the root of the connected component of a vertex is a vertex function
whose coboundary is the cochain. -/
theorem mk_eq_one_of_forall_isPath {σ : G.oneCochains A}
    (hσ : ∀ ⦃u v : V⦄ (p q : G.Walk u v), p.IsPath → q.IsPath → p.holonomy σ = q.holonomy σ) :
    mk G A σ = 1 := by
  classical
  have hpot {r w : V} (hr : componentRoot G w = r) (q : G.Walk r w) (hq : q.IsPath) :
      (componentPath G w).holonomy σ = q.holonomy σ := by
    subst hr
    exact hσ _ _ (isPath_componentPath G w) hq
  refine mk_eq_one_iff.mpr ⟨fun v ↦ (componentPath G v).holonomy σ, Subtype.ext (funext ?_)⟩
  rintro ⟨⟨v, w⟩, h⟩
  simp only [coboundary_apply]
  have hroot : componentRoot G w = componentRoot G v :=
    (componentRoot_eq_componentRoot_iff G).2 h.reachable.symm
  by_cases hw : w ∈ (componentPath G v).support
  -- The path to `v` runs through `w`, and its part after `w` is the reversed edge.
  · have hsplit := congrArg (fun p ↦ p.holonomy σ) ((componentPath G v).take_spec hw)
    rw [Walk.holonomy_append, ← hpot hroot _ ((isPath_componentPath G v).takeUntil hw),
      hσ _ h.symm.toWalk ((isPath_componentPath G v).dropUntil hw) h.symm.isPath_toWalk] at hsplit
    simp [← hsplit, ← oneCochains_apply_symm σ ⟨(w, v), h.symm⟩]
  -- Otherwise the path to `v` extended by the edge is a path to `w`.
  · simp [hpot hroot _ ((isPath_componentPath G v).concat hw h)]

/-- **A cochain is a coboundary exactly when its holonomy along every closed walk is trivial.** -/
theorem mk_eq_one_iff_forall_holonomy {σ : G.oneCochains A} :
    mk G A σ = 1 ↔ ∀ ⦃u : V⦄ (p : G.Walk u u), p.holonomy σ = 1 := by
  constructor
  · rintro h u p
    obtain ⟨φ, rfl⟩ := mk_eq_one_iff.mp h
    simp
  · refine fun h ↦ mk_eq_one_of_forall_isPath fun u v p q _ _ ↦ ?_
    have := h (p.append q.reverse)
    rwa [Walk.holonomy_append, Walk.holonomy_reverse, mul_inv_eq_one] at this

/-- **Two cochains have the same cohomology class exactly when they have the same holonomy along
every closed walk.** -/
theorem mk_eq_mk_iff_forall_holonomy {σ τ : G.oneCochains A} :
    mk G A σ = mk G A τ ↔ ∀ ⦃u : V⦄ (p : G.Walk u u), p.holonomy σ = p.holonomy τ := by
  rw [← div_eq_one, ← map_div, mk_eq_one_iff_forall_holonomy]
  simp only [map_div, div_eq_one]

end FirstCohomology

/-- **Every cochain on a forest is a coboundary**, since a path in a forest is determined by its
endpoints. -/
theorem IsAcyclic.mk_eq_one (hG : G.IsAcyclic) (σ : G.oneCochains A) :
    FirstCohomology.mk G A σ = 1 :=
  FirstCohomology.mk_eq_one_of_forall_isPath fun u v p q hp hq ↦
    congrArg (fun r : G.Path u v ↦ r.val.holonomy σ)
      ((hG.subsingleton_path u v).allEq ⟨p, hp⟩ ⟨q, hq⟩)

/-- **The first cohomology of a forest is trivial.** -/
theorem IsAcyclic.subsingleton_firstCohomology (hG : G.IsAcyclic) :
    Subsingleton (G.FirstCohomology A) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := FirstCohomology.mk_surjective x
  obtain ⟨τ, rfl⟩ := FirstCohomology.mk_surjective y
  rw [hG.mk_eq_one σ, hG.mk_eq_one τ]

end SimpleGraph
