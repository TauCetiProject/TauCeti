/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Convex quadratic functions attain their minimum on a polyhedron

Let `V` be a module over a linearly ordered field `R`, and let
`C = {x | ∀ j, c j ≤ f j x}` (`TauCeti.polyhedron`) be cut out by finitely many linear functionals
`f j`. Let `g` be an affine map from `V` to a finite-dimensional space with a positive
semidefinite quadratic form `Q`. If `C` is nonempty, the function `x ↦ Q (g x)` attains its minimum
on `C` (`TauCeti.exists_isMinOn_polyhedron`).

Neither compactness of `C` nor completeness of `R` is needed. On an affine subspace the minimum is
attained by orthogonal projection. On `C` one argues by induction on the faces: a segment from a
point of `C` to the minimum on the affine span leaves `C`, if at all, through a proper face, and the
function does not increase along it.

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

/-- The square `B v v` of a positive definite form is convex along a segment, so it is at most its
value at one end when that value is the larger one. -/
private lemma apply_lineMap_le {B : LinearMap.BilinForm R W} (hB : LinearMap.IsSymm B)
    (hpos : B.toQuadraticMap.PosDef) {v w : W} (hwv : B w w ≤ B v v) {t : R} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : B (AffineMap.lineMap v w t) (AffineMap.lineMap v w t) ≤ B v v := by
  have hsub : 0 ≤ B (w - v) (w - v) := hpos.nonneg _
  have hsymm : B w v = B v w := (hB.eq w v)
  simp only [AffineMap.lineMap_apply_module', map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hsymm] at hsub ⊢
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg h0 (sub_nonneg.mpr hwv),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) hsub]

variable [FiniteDimensional R W]

/-- **The minimum on an affine subspace** `x + U` is attained, by orthogonal projection. -/
private lemma exists_forall_apply_le_of_sub_mem {B : LinearMap.BilinForm R W}
    (hB : LinearMap.IsSymm B) (hpos : B.toQuadraticMap.PosDef)
    (g : V →ᵃ[R] W) (x : V) (U : Submodule R V) :
    ∃ p, p - x ∈ U ∧ ∀ q, q - x ∈ U → B (g p) (g p) ≤ B (g q) (g q) := by
  have hcompl := B.isCompl_orthogonal_iff_disjoint (W := U.map g.linear) hB.isRefl |>.mpr <|
    Submodule.disjoint_def.mpr fun v hv hv' ↦ by
      by_contra h
      exact (hpos v h).ne' (hv' v hv)
  obtain ⟨_, ⟨u, hu, rfl⟩, n, hn, hun⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ Submodule.mem_top : g x ∈ U.map g.linear ⊔ B.orthogonal (U.map g.linear))
  have hgn : g (x - u) = n := by
    rw [← add_left_inj (g.linear u), ← g.map_add_eq_add_linear, sub_add_cancel, ← hun, add_comm]
  refine ⟨x - u, by simpa using hu, fun q hq ↦ ?_⟩
  have hq' : g q = n + g.linear (q - x + u) := by
    rw [← hgn, ← g.map_add_eq_add_linear]
    congr 1
    abel
  have hperp : B (g.linear (q - x + u)) n = 0 :=
    hn _ (Submodule.mem_map_of_mem (add_mem hq hu))
  have hperp' : B n (g.linear (q - x + u)) = 0 := hB.isRefl _ _ hperp
  rw [hgn, hq']
  generalize g.linear (q - x + u) = y at hperp hperp' ⊢
  simpa [hperp, hperp'] using hpos.nonneg y

/-- The case of a positive definite form of `exists_isMinOn_polyhedron`. -/
private lemma exists_isMinOn_polyhedron_of_posDef [Finite κ] {B : LinearMap.BilinForm R W}
    (hB : LinearMap.IsSymm B) (hpos : B.toQuadraticMap.PosDef) (g : V →ᵃ[R] W)
    {f : κ → Module.Dual R V} {c : κ → R} (hC : (polyhedron f c).Nonempty) :
    ∃ p ∈ polyhedron f c, IsMinOn (fun x ↦ B (g x) (g x)) (polyhedron f c) p := by
  simp only [isMinOn_iff]
  -- Prove it for the face `F J` on which the constraints in `J` are active, by downward induction
  -- on `J`.
  let F (J : Set κ) : Set V := {x | x ∈ polyhedron f c ∧ ∀ k ∈ J, f k x = c k}
  suffices H : ∀ J, (F J).Nonempty → ∃ p ∈ F J, ∀ q ∈ F J, B (g p) (g p) ≤ B (g q) (g q) by
    simpa [F, -mem_polyhedron] using H ∅ (by simpa [F, -mem_polyhedron] using hC)
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  rintro ⟨x, hx, hxJ⟩
  -- The minimum `m` on the affine subspace where the constraints in `J` are active.
  obtain ⟨m, hmx, hm⟩ := exists_forall_apply_le_of_sub_mem hB hpos g x
    (⨅ k ∈ J, LinearMap.ker (f k))
  have hmem (q : V) : q - x ∈ (⨅ k ∈ J, LinearMap.ker (f k)) ↔ ∀ k ∈ J, f k q = c k := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact forall₂_congr fun k hk ↦ by rw [hxJ k hk]
  rw [hmem] at hmx
  by_cases hmC : m ∈ polyhedron f c
  · exact ⟨m, ⟨hmC, hmx⟩, fun q hq ↦ hm q ((hmem q).mpr hq.2)⟩
  -- On the segment from a point `q` of the face to `m`, the last point of the face lies on a proper
  -- face, and the function is there at most its value at `q`.
  have hdesc (q : V) (hq : q ∈ F J) :
      ∃ k ∉ J, ∃ r ∈ F (insert k J), B (g r) (g r) ≤ B (g q) (g q) := by
    obtain ⟨k, hk, t, ht0, ht1, htC, htk⟩ := exists_lineMap_mem_polyhedron_mem_activeSet hq.1 hmC
    refine ⟨k, fun hkJ ↦ hk.ne (hmx k hkJ), AffineMap.lineMap q m t, ⟨htC, ?_⟩, ?_⟩
    · rintro l (rfl | hl)
      · exact mem_activeSet.mp htk
      · simp [AffineMap.lineMap_apply_module', hq.2 l hl, hmx l hl]
    · rw [AffineMap.apply_lineMap]
      exact apply_lineMap_le hB hpos (hm q ((hmem q).mpr hq.2)) ht0 ht1
  -- So the minimum is the least of the minima on the finitely many proper faces.
  obtain ⟨k₀, hk₀, r₀, hr₀, -⟩ := hdesc x ⟨hx, hxJ⟩
  choose! p hp hpmin using fun (k : κ) (hk : k ∉ J ∧ (F (insert k J)).Nonempty) ↦
    ih (insert k J) (Set.ssubset_insert hk.1) hk.2
  obtain ⟨k, hk, hkmin⟩ := Set.exists_min_image {k | k ∉ J ∧ (F (insert k J)).Nonempty}
    (fun k ↦ B (g (p k)) (g (p k))) (Set.toFinite _) ⟨k₀, hk₀, r₀, hr₀⟩
  refine ⟨p k, ⟨(hp k hk).1, fun l hl ↦ (hp k hk).2 l (Set.mem_insert_of_mem k hl)⟩,
    fun q hq ↦ ?_⟩
  obtain ⟨k', hk', r, hr, hrq⟩ := hdesc q hq
  exact ((hkmin k' ⟨hk', r, hr⟩).trans (hpmin k' ⟨hk', r, hr⟩ r hr)).trans hrq

/-- **A convex quadratic function attains its minimum on a polyhedron.** Let `g` be an affine map to
a finite-dimensional space with a positive semidefinite quadratic form `Q`. If the polyhedron
`C = {x | ∀ j, c j ≤ f j x}` is nonempty, the function `x ↦ Q (g x)` has a minimum on `C`. -/
theorem exists_isMinOn_polyhedron [Finite κ] {Q : QuadraticForm R W} (hQ : ∀ x, 0 ≤ Q x)
    (g : V →ᵃ[R] W) {f : κ → Module.Dual R V} {c : κ → R} (hC : (polyhedron f c).Nonempty) :
    ∃ p ∈ polyhedron f c, IsMinOn (fun x ↦ Q (g x)) (polyhedron f c) p := by
  obtain ⟨B, hB, rfl⟩ := Q.exists_isSymm_toQuadraticMap_eq two_ne_zero.isUnit
  simp only [LinearMap.BilinMap.toQuadraticMap_apply] at hQ ⊢
  -- The form is positive definite on a complement `C` of its kernel, and `B x x` only depends on
  -- the component `L x` of `x` in `C`.
  obtain ⟨C, hC'⟩ := exists_isCompl (LinearMap.ker B)
  let B' : LinearMap.BilinForm R C := B.domRestrict₁₂ C C
  let L : W →ₗ[R] C := C.projectionOnto _ hC'.symm
  have hpos : B'.toQuadraticMap.PosDef := fun x hx ↦
    (hQ x).lt_of_ne' fun h ↦ hx <| Subtype.ext <| Submodule.disjoint_def.mp hC'.disjoint x
      ((B.apply_apply_same_eq_zero_iff hQ hB).mp h) x.property
  have hL (x : W) : B' (L x) (L x) = B x x := by
    have hker : B (x - L x) = 0 := LinearMap.mem_ker.mp (Submodule.sub_projection_mem hC'.symm x)
    rw [map_sub, sub_eq_zero] at hker
    have hsymm : B x (L x) = B (L x) x := hB.eq x (L x)
    calc B (L x) (L x) = B x (L x) := by rw [hker]
      _ = B x x := by rw [hsymm, hker]
  obtain ⟨p, hp, hmin⟩ := exists_isMinOn_polyhedron_of_posDef (B := B')
    ⟨fun x y ↦ hB.eq x y⟩ hpos (L.toAffineMap.comp g) hC
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  simpa [hL] using hmin hq

end TauCeti
