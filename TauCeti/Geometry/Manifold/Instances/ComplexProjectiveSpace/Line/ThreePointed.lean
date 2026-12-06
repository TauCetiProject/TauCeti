/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Incidence
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation

import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Projectivization.OnePoint

/-!
# Three-pointed stable maps in the line class are marked lines

Let `u` be a genus-zero stable map to `CPⁿ⁺¹` in the line class `L`, with three marks: a map from
the normalization of a marked nodal curve whose components `C i` are Riemann spheres, through
biholomorphisms `e i : ℂℙ¹ ≃ C i`, and whose Serre graph is a tree, holomorphic on every component,
of class `v_*[S²]` for a sphere `v` of Fubini–Study area `1`, every component on which it is
constant carrying at least three special points. Suppose that the marks have pairwise distinct
images, which is an open condition on the evaluation at the marks. This file proves that `u` is
then the marked line of exactly one point of the space of three-pointed lines
`TauCeti.markedLineSpace ℂ (n + 1)`, an open subset of `ℙ²ⁿ⁺³`
(`TauCeti.ComplexProjectiveSpace.existsUnique_mem_markedLineSpace_of_normalizationClass_eq`):

* the curve has a single component `i₀` and no node
  (`TauCeti.ComplexProjectiveSpace.exists_forall_eq_and_isEmpty_of_normalizationClass_eq`);
* there are a point `[A]` of `TauCeti.markedLineSpace ℂ (n + 1)`, the homogeneous coordinates of an
  injective linear map `A : ℂ² → ℂⁿ⁺²` (`TauCeti.markedLineCoords`), and a Möbius transformation
  `g` carrying `0`, `1`, `∞` to the marks, read on the Riemann sphere through `e i₀`, after which
  `u` is the map `[x] ↦ [A x]`;
* the point `[A]` is unique: the evaluation of marked lines at their marked points is injective on
  the space of marked lines (`TauCeti.injOn_markedLineEval`), and it sends `[A]` to the images of
  the marks of `u` (`TauCeti.ComplexProjectiveSpace.markedLineEval_eq_of_forall_eq_map`).

The existence part is the description of genus-zero maps in the line class: exactly one component
is not contracted, and on it the map is a line, reparametrized by the Möbius transformation
carrying `0`, `1`, `∞` to the marks
(`TauCeti.ComplexProjectiveSpace.exists_eq_map_and_point_eq_of_normalizationClass_eq`). Its
homogeneous coordinates `A` are a point of the space of marked lines, determined up to a nonzero
scalar, which does not change the map `[x] ↦ [A x]`.

So every three-pointed genus-zero stable map in the class `L` with marks of distinct images
determines a unique point of the space of marked lines, and the evaluation of the stable map at its
marks is the evaluation `TauCeti.markedLineEval` at that point, the map whose transversality to
`H × {p} × {q}` is `TauCeti.range_mfderiv_markedLineEval_sup_eq_top`. The converse, that every
point of the space of marked lines comes from such a stable map, and the compactification by the
stable maps with contracted components are not treated here.

## Main results

* `TauCeti.ComplexProjectiveSpace.markedLineEval_eq_of_forall_eq_map`: a marked line which is a
  reparametrization of a component of `u` is sent by the evaluation to the images of the marks.
* `TauCeti.ComplexProjectiveSpace.existsUnique_mem_markedLineSpace_of_normalizationClass_eq`: a
  three-pointed stable map in the line class whose marks have distinct images is the marked line
  of exactly one point of the space of marked lines.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the moduli
  space of three-pointed lines of projective space and its evaluation map).
-/

public section

open Function HomotopyGroup
open scoped Manifold ContDiff TauCeti.ComplexManifold LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

open NodalGluing

attribute [local instance] Complex.finrank_real_complex_fact

variable {n : ℕ} {ι : Type} {Flag : Type*} {C : ι → Type} [∀ i, TopologicalSpace (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)]
  [∀ i, CompactSpace (C i)] [Finite ι] {k : ℕ∞ω} [NeZero k]
  (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i) {d : FlagPairData ι Flag C}
  {u : C((Σ i, C i), ComplexProjectiveSpace (n + 1))}
  {v : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
  (hu : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) fun z : C i ↦ u ⟨i, z⟩)
  (hv : sphereIntegral (fubiniStudyForm (n + 1)).val (v OnePoint.infty)
    (map v rfl ⟦riemannSphereSquare⟧) = 1)
  (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
    Complex.finrank_real_complex v)
  (hT : (serreGraph d).IsTree)

omit [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)] [∀ i, CompactSpace (C i)] [Finite ι]
  [NeZero k] in
/-- **The evaluation of a marked line read on a component.** Let `[A]` be a point of the space of
marked lines of `CPⁿ⁺¹` and `g` a Möbius transformation such that `u ∘ e i₀ ∘ g` is the map
`[x] ↦ [A x]` and the marks are `g • 0`, `g • 1` and `g • ∞` on the component `i₀`. Then the
evaluation of marked lines sends `[A]` to the images of the three marks. -/
theorem markedLineEval_eq_of_forall_eq_map {x : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)}
    (hx : x ∈ markedLineSpace ℂ (n + 1)) {m : Marking d (Fin 3)} {i₀ : ι} {g : GL (Fin 2) ℂ}
    (hline : ∀ z, homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ (g • z)⟩) =
      Projectivization.map (markedLineCoords ℂ (n + 1) x.rep) ((mem_markedLineSpace_iff x).1 hx)
        (OnePoint.equivProjectivization ℂ z))
    (h₀ : m.point 0 = ⟨i₀, e i₀ (g • ((0 : ℂ) : OnePoint ℂ))⟩)
    (h₁ : m.point 1 = ⟨i₀, e i₀ (g • ((1 : ℂ) : OnePoint ℂ))⟩)
    (h₂ : m.point 2 = ⟨i₀, e i₀ (g • OnePoint.infty)⟩) :
    markedLineEval ℂ (n + 1) x =
      (homeomorphProjectivization (n + 1) (u (m.point 0)),
        homeomorphProjectivization (n + 1) (u (m.point 1)),
        homeomorphProjectivization (n + 1) (u (m.point 2))) := by
  conv_lhs => rw [← Projectivization.mk_rep x]
  rw [markedLineEval_mk x.rep_ne_zero ((mem_markedLineSpace_iff x).1 hx), h₀, h₁, h₂, hline,
    hline, hline, OnePoint.equivProjectivization_apply_zero,
    OnePoint.equivProjectivization_apply_one,
    OnePoint.equivProjectivization_apply_infinity_eq_mk_single]

include e hu hv h hT in
/-- **Three-pointed stable maps in the line class are marked lines.** Let `u` be a genus-zero
stable map to `CPⁿ⁺¹` with three marks, in the class `v_*[S²]` of a sphere `v` of Fubini–Study
area `1`: its components are Riemann spheres, through biholomorphisms `e i`, its Serre graph is a
tree, it is holomorphic on every component, and every component on which it is constant carries at
least three special points. If the marks of `u` have pairwise distinct images, then there is
exactly one point `[A]` of the space of marked lines `TauCeti.markedLineSpace ℂ (n + 1)` such that,
for a component `i₀` and a Möbius transformation `g` carrying `0`, `1`, `∞` to the marks, read on
the Riemann sphere through `e i₀`, `u ∘ e i₀ ∘ g` is the map `[x] ↦ [A x]`. The curve then has the
single component `i₀` and no node
(`TauCeti.ComplexProjectiveSpace.exists_forall_eq_and_isEmpty_of_normalizationClass_eq`), and the
evaluation of marked lines sends `[A]` to the images of the marks
(`TauCeti.ComplexProjectiveSpace.markedLineEval_eq_of_forall_eq_map`). -/
theorem existsUnique_mem_markedLineSpace_of_normalizationClass_eq {m : Marking d (Fin 3)}
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard)
    (hm : Injective (u ∘ m.point)) :
    ∃! x : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ), ∃ hx : x ∈ markedLineSpace ℂ (n + 1),
      ∃ (i₀ : ι) (g : GL (Fin 2) ℂ),
        (∀ z, homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ (g • z)⟩) =
          Projectivization.map (markedLineCoords ℂ (n + 1) x.rep)
            ((mem_markedLineSpace_iff x).1 hx) (OnePoint.equivProjectivization ℂ z)) ∧
        m.point 0 = ⟨i₀, e i₀ (g • ((0 : ℂ) : OnePoint ℂ))⟩ ∧
        m.point 1 = ⟨i₀, e i₀ (g • ((1 : ℂ) : OnePoint ℂ))⟩ ∧
        m.point 2 = ⟨i₀, e i₀ (g • OnePoint.infty)⟩ := by
  obtain ⟨i₀, g, A, hA, -, -, hline, hm₀, hm₁, hm₂⟩ :=
    exists_eq_map_and_point_eq_of_normalizationClass_eq e hu hv h hT hstab hm
  -- The homogeneous coordinates of `A` give a point of the space of marked lines; a
  -- representative of it differs from them by a nonzero scalar, which does not change the map.
  have hv₀ : (markedLineCoords ℂ (n + 1)).symm A ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 (LinearMap.ne_zero_of_injective hA)
  set x := Projectivization.mk ℂ _ hv₀
  have hx : x ∈ markedLineSpace ℂ (n + 1) := by
    rw [mk_mem_markedLineSpace_iff, LinearEquiv.apply_symm_apply]
    exact hA
  have hmap : Projectivization.map (markedLineCoords ℂ (n + 1) x.rep)
      ((mem_markedLineSpace_iff x).1 hx) = Projectivization.map A hA := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ hv₀
    funext P
    induction P using Projectivization.ind with | h t ht =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨a, ?_⟩
    rw [← ha, Units.smul_def, map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply]
  have hlineₓ (z : OnePoint ℂ) : homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ (g • z)⟩) =
      Projectivization.map (markedLineCoords ℂ (n + 1) x.rep) ((mem_markedLineSpace_iff x).1 hx)
        (OnePoint.equivProjectivization ℂ z) := by
    rw [hmap, hline]
  refine ⟨x, ⟨hx, i₀, g, hlineₓ, hm₀, hm₁, hm₂⟩, ?_⟩
  -- Uniqueness: the evaluation is injective on the space of marked lines, and sends every such
  -- point to the images of the marks.
  rintro y ⟨hy, i₁, g₁, hline₁, h₀, h₁, h₂⟩
  exact injOn_markedLineEval hy hx ((markedLineEval_eq_of_forall_eq_map e hy hline₁ h₀ h₁ h₂).trans
    (markedLineEval_eq_of_forall_eq_map e hx hlineₓ hm₀ hm₁ hm₂).symm)

end TauCeti.ComplexProjectiveSpace
