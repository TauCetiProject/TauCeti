/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.MvPolynomial.SignSets
import TauCeti.Geometry.PolynomialPartitioning.Circles
import TauCeti.Geometry.PolynomialPartitioning.Lines
import TauCeti.RingTheory.MvPolynomial.Bezout.LineIntersection

/-!
# Families of lines and circles against the zero set of a polynomial

A subset of the Euclidean plane is a line or a circle, `Set.IsLineOrCircle`, if it is an affine
subspace whose direction has dimension one or a circle of positive radius. As subsets of the plane,
lines and circles can occur in one family. This file combines the counts for lines and for circles
against polynomials in two variables into counts for such a family.

## Main definitions

* `Set.IsLineOrCircle`: a subset of the Euclidean plane is a line or a circle of positive radius.

## Main results

* `Set.isLineOrCircle_iff`: a set is a line or a circle if and only if it is equal to an affine
  subspace whose direction has dimension one or to a sphere of positive radius.
* `Set.IsLineOrCircle.encard_setOf_inter_signClass_nonempty_le`: a line or a circle meets at most
  `2 * ∑ j, deg (f j) + 1` sign classes of a finite family of polynomials `f j`.
* `Set.IsLineOrCircle.encard_inter_zeroSet_le`: a line or a circle that is not contained in the zero
  set of `f` meets it in at most `2 * deg f` points.
* `MvPolynomial.two_mul_card_le_three_mul_totalDegree_of_isLineOrCircle`: the zero set of a nonzero
  polynomial `f` contains at most `3 / 2 * deg f` lines and circles.

## References

* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517, §2 and §4, for algebraic curves of bounded degree in the place of lines and circles.
-/

public section

open Metric Module MvPolynomial
open scoped Finset

/-- A subset of the Euclidean plane is a line or a circle: it is an affine subspace whose direction
has dimension one, or a circle of positive radius. -/
inductive Set.IsLineOrCircle : Set (EuclideanSpace ℝ (Fin 2)) → Prop
  /-- An affine subspace whose direction has dimension one is a line. -/
  | line {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : finrank ℝ ℓ.direction = 1) :
    IsLineOrCircle (ℓ : Set (EuclideanSpace ℝ (Fin 2)))
  /-- A sphere of positive radius in the plane is a circle. -/
  | circle (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) : IsLineOrCircle (sphere c r)

variable {γ : Set (EuclideanSpace ℝ (Fin 2))} {Γ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}

/-- A subset of the Euclidean plane is a line or a circle if and only if it is equal to an affine
subspace whose direction has dimension one or to a sphere of positive radius. -/
theorem Set.isLineOrCircle_iff : γ.IsLineOrCircle ↔
    (∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      finrank ℝ ℓ.direction = 1 ∧ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) = γ) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ sphere c r = γ := by
  constructor
  · rintro (hℓ | ⟨c, hr⟩)
    · exact .inl ⟨_, hℓ, rfl⟩
    · exact .inr ⟨c, _, hr, rfl⟩
  · rintro (⟨ℓ, hℓ, rfl⟩ | ⟨c, r, hr, rfl⟩)
    · exact .line hℓ
    · exact .circle c hr

/-- A line or a circle meets at most `2 * ∑ j, deg (f j) + 1` sign classes of a finite family `f` of
polynomials in two variables. -/
theorem Set.IsLineOrCircle.encard_setOf_inter_signClass_nonempty_le (hγ : γ.IsLineOrCircle)
    {ι : Type*} [Fintype ι] (f : ι → MvPolynomial (Fin 2) ℝ) :
    {ε | (γ ∩ WithLp.ofLp ⁻¹' signClass f ε).Nonempty}.encard ≤
      (2 * ∑ j, (f j).totalDegree + 1 : ℕ) := by
  cases hγ with
  | line hℓ =>
    exact (encard_setOf_line_inter_signClass_nonempty_le
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv.toAffineMap hℓ f).trans
        (Nat.cast_le.2 (by omega))
  | circle c hr =>
    exact (encard_setOf_sphere_inter_signClass_nonempty_le c _ f).trans
      (Nat.cast_le.2 (by omega))

/-- A line or a circle that is not contained in the zero set of a polynomial `f` in two variables
meets it in at most `2 * deg f` points. -/
theorem Set.IsLineOrCircle.encard_inter_zeroSet_le (hγ : γ.IsLineOrCircle)
    {f : MvPolynomial (Fin 2) ℝ} (hf : ¬ γ ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    (γ ∩ WithLp.ofLp ⁻¹' zeroSet f).encard ≤ (2 * f.totalDegree : ℕ) := by
  cases hγ with
  | line hℓ =>
    exact (encard_line_inter_zeroSet_le
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv.toAffineMap hℓ hf).trans
        (Nat.cast_le.2 (by omega))
  | circle c hr => exact encard_sphere_inter_zeroSet_le hf

namespace MvPolynomial

/-- The zero set of a nonzero polynomial `f` contains at most `deg f` lines, given as sets. -/
private theorem card_le_totalDegree_of_forall_line
    (hΓ : ∀ γ ∈ Γ, ∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      finrank ℝ ℓ.direction = 1 ∧ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) = γ)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hΓf : ∀ γ ∈ Γ, γ ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    #Γ ≤ f.totalDegree := by
  classical
  choose! ℓ hℓ hℓγ using hΓ
  have hinj : Set.InjOn ℓ Γ := fun γ hγ γ' hγ' h => by rw [← hℓγ γ hγ, ← hℓγ γ' hγ', h]
  rw [← Finset.card_image_of_injOn hinj]
  refine card_lines_le_totalDegree (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv hf ?_ ?_
  · exact Finset.forall_mem_image.2 hℓ
  · exact Finset.forall_mem_image.2 fun γ hγ => (hℓγ γ hγ).trans_subset (hΓf γ hγ)

/-- The zero set of a nonzero polynomial `f` contains at most `deg f / 2` circles, given as
sets. -/
private theorem two_mul_card_le_totalDegree_of_forall_sphere
    (hΓ : ∀ γ ∈ Γ, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ sphere c r = γ)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hΓf : ∀ γ ∈ Γ, γ ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    2 * #Γ ≤ f.totalDegree := by
  classical
  choose! c r hr hγ using hΓ
  let S (γ : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨c γ, r γ⟩
  have hinj : Set.InjOn S Γ := fun γ h γ' h' hS => (hγ γ h).symm.trans <|
    (congrArg (fun T : EuclideanGeometry.Sphere _ => sphere T.center T.radius) hS).trans (hγ γ' h')
  rw [← Finset.card_image_of_injOn hinj]
  refine two_mul_card_spheres_le_totalDegree hf ?_ ?_
  · exact Finset.forall_mem_image.2 hr
  · exact Finset.forall_mem_image.2 fun γ h => (hγ γ h).trans_subset (hΓf γ h)

/-- The zero set of a nonzero polynomial `f` in two variables contains at most `3 / 2 * deg f` lines
and circles. -/
theorem two_mul_card_le_three_mul_totalDegree_of_isLineOrCircle
    (hΓ : ∀ γ ∈ Γ, γ.IsLineOrCircle) {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0)
    (hΓf : ∀ γ ∈ Γ, γ ⊆ WithLp.ofLp ⁻¹' zeroSet f) : 2 * #Γ ≤ 3 * f.totalDegree := by
  classical
  let IsLine (γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      finrank ℝ ℓ.direction = 1 ∧ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) = γ
  have h₁ := card_le_totalDegree_of_forall_line (Γ := {γ ∈ Γ | IsLine γ})
    (fun γ hγ => (Finset.mem_filter.1 hγ).2) hf fun γ hγ => hΓf γ (Finset.mem_filter.1 hγ).1
  have h₂ := two_mul_card_le_totalDegree_of_forall_sphere (Γ := {γ ∈ Γ | ¬ IsLine γ})
    (fun γ hγ => by
      obtain ⟨hγΓ, hγℓ⟩ := Finset.mem_filter.1 hγ
      exact (Set.isLineOrCircle_iff.1 (hΓ γ hγΓ)).resolve_left hγℓ) hf
    fun γ hγ => hΓf γ (Finset.mem_filter.1 hγ).1
  have := Finset.card_filter_add_card_filter_not (s := Γ) fun γ => IsLine γ
  omega

end MvPolynomial
