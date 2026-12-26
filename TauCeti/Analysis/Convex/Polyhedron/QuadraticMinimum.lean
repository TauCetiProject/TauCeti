/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import TauCeti.Analysis.Convex.QuadraticMinimizer

/-!
# The minimum of a positive semidefinite quadratic form on a polyhedron

Let `V` be a module over a linearly ordered field `R`, and let
`C = {x | ∀ j, c j ≤ f j x}` (`TauCeti.polyhedron`) be cut out by finitely many linear functionals
`f j`. Let `g` be an affine map of finite rank from `V` to a space with a positive semidefinite
quadratic form `Q`. If `C` is nonempty, the function `x ↦ Q (g x)` attains its minimum
on `C` (`TauCeti.exists_isMinOn_polyhedron`).

Neither compactness of `C` nor completeness of `R` is needed. On an affine subspace the minimum is
attained by orthogonal projection (`QuadraticMap.exists_isMinOn_affineSubspace`). On `C` one argues
by induction on the faces: a segment from a point of `C` to the minimum on the affine span leaves
`C`, if at all, through a proper face, and the function does not increase along it.

## Main results

* `TauCeti.exists_isMinOn_polyhedron`: the minimum over a nonempty polyhedron is
  attained.

## References

* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics
  Quarterly 3 (1956), Appendix (i).
-/

public section

namespace TauCeti

variable {R V W κ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **A positive semidefinite quadratic form composed with an affine map of finite rank attains its
minimum on a nonempty polyhedron.** Let `g` be an affine map of finite rank to a space with a
positive semidefinite quadratic form `Q`. If the polyhedron
`C = {x | ∀ j, c j ≤ f j x}` is nonempty, the function `x ↦ Q (g x)` has a minimum on `C`. -/
theorem exists_isMinOn_polyhedron [Finite κ] {Q : QuadraticForm R W} (hQ : ∀ x, 0 ≤ Q x)
    (g : V →ᵃ[R] W) [FiniteDimensional R g.linear.range] {f : κ → Module.Dual R V} {c : κ → R}
    (hC : (polyhedron f c).Nonempty) :
    ∃ p ∈ polyhedron f c, IsMinOn (fun x ↦ Q (g x)) (polyhedron f c) p := by
  simp only [isMinOn_iff]
  -- Prove it for the face `F J` on which the constraints in `J` are active, by downward induction
  -- on `J`.
  let F (J : Set κ) : Set V := {x | x ∈ polyhedron f c ∧ ∀ k ∈ J, f k x = c k}
  suffices H : ∀ J, (F J).Nonempty → ∃ p ∈ F J, ∀ q ∈ F J, Q (g p) ≤ Q (g q) by
    simpa [F, -mem_polyhedron] using H ∅ (by simpa [F, -mem_polyhedron] using hC)
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  rintro ⟨x, hx, hxJ⟩
  -- The minimum, at `m`, on the affine subspace `S` where the constraints in `J` are active.
  let S : AffineSubspace R V := .mk' x (⨅ k ∈ J, LinearMap.ker (f k))
  have hmem (q : V) : q ∈ S ↔ ∀ k ∈ J, f k q = c k := by
    simp only [S, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_iInf, LinearMap.mem_ker,
      map_sub, sub_eq_zero]
    exact forall₂_congr fun k hk ↦ by rw [hxJ k hk]
  have : FiniteDimensional R (S.map g).direction := Submodule.finiteDimensional_of_le <|
    (S.map_direction g).trans_le LinearMap.map_le_range
  obtain ⟨_, hmap, hm⟩ := QuadraticMap.exists_isMinOn_affineSubspace hQ (S := S.map g)
    ⟨g x, AffineSubspace.mem_map_of_mem g ((hmem x).mpr hxJ)⟩
  obtain ⟨m, hmS, rfl⟩ := AffineSubspace.mem_map.mp hmap
  have hmin (q : V) (hq : ∀ k ∈ J, f k q = c k) : Q (g m) ≤ Q (g q) :=
    isMinOn_iff.mp hm _ (AffineSubspace.mem_map_of_mem g ((hmem q).mpr hq))
  rw [hmem] at hmS
  by_cases hmC : m ∈ polyhedron f c
  · exact ⟨m, ⟨hmC, hmS⟩, fun q hq ↦ hmin q hq.2⟩
  -- On the segment from a point `q` of the face to `m`, the last point of the face lies on a proper
  -- face, and the function is there at most its value at `q`.
  have hdesc (q : V) (hq : q ∈ F J) : ∃ k ∉ J, ∃ r ∈ F (insert k J), Q (g r) ≤ Q (g q) := by
    obtain ⟨k, hk, t, ht0, ht1, htC, htk⟩ := exists_lineMap_mem_polyhedron_mem_activeSet hq.1 hmC
    refine ⟨k, fun hkJ ↦ hk.ne (hmS k hkJ), AffineMap.lineMap q m t, ⟨htC, ?_⟩, ?_⟩
    · rintro l (rfl | hl)
      · exact mem_activeSet.mp htk
      · simp [AffineMap.lineMap_apply_module', hq.2 l hl, hmS l hl]
    · rw [AffineMap.apply_lineMap]
      exact (((QuadraticMap.convexOn_of_nonneg hQ).convex_le (Q (g q))).lineMap_mem
        ⟨Set.mem_univ _, le_rfl⟩ ⟨Set.mem_univ _, hmin q hq.2⟩ ⟨ht0, ht1⟩).2
  -- So the minimum is the least of the minima on the finitely many proper faces.
  obtain ⟨k₀, hk₀, r₀, hr₀, -⟩ := hdesc x ⟨hx, hxJ⟩
  choose! p hp hpmin using fun (k : κ) (hk : k ∉ J ∧ (F (insert k J)).Nonempty) ↦
    ih (insert k J) (Set.ssubset_insert hk.1) hk.2
  obtain ⟨k, hk, hkmin⟩ := Set.exists_min_image {k | k ∉ J ∧ (F (insert k J)).Nonempty}
    (fun k ↦ Q (g (p k))) (Set.toFinite _) ⟨k₀, hk₀, r₀, hr₀⟩
  refine ⟨p k, ⟨(hp k hk).1, fun l hl ↦ (hp k hk).2 l (Set.mem_insert_of_mem k hl)⟩,
    fun q hq ↦ ?_⟩
  obtain ⟨k', hk', r, hr, hrq⟩ := hdesc q hq
  exact ((hkmin k' ⟨hk', r, hr⟩).trans (hpmin k' ⟨hk', r, hr⟩ r hr)).trans hrq

end TauCeti
