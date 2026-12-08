/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Incidence

/-!
# Stable maps in the line class with contracted components

Let `u` be a genus-zero stable map to `CPⁿ⁺¹` in the line class, with marks labelled by a type `L`:
a map from the normalization of a marked nodal curve whose components `C i` are Riemann
spheres, through biholomorphisms `e i : ℂℙ¹ ≃ C i`, and whose Serre graph is a tree, holomorphic on
every component, of class `v_*[S²]` for a sphere `v` of Fubini–Study area `1`, every component on
which it is constant carrying at least three special points. Exactly one component `i₀` of `u` is
not contracted, and `u` is injective on it
(`TauCeti.ComplexProjectiveSpace.exists_injective_and_forall_eq_of_normalizationClass_eq`). This
file bounds the stable maps with contracted components, the points added to the space of maps from
the Riemann sphere when it is compactified.

* The number of components, the number of branches of nodes on `i₀` and the number of marks on
  `i₀` add up to at most one more than the number of marks
  (`ComplexProjectiveSpace.exists_natCard_add_degree_add_encard_le_of_normalizationClass_eq`),
  by the stability bound on trees of components
  (`TauCeti.NodalGluing.Marking.natCard_add_degree_add_encard_le`).
* So the curve has at most as many components as marks, or one component
  (`TauCeti.ComplexProjectiveSpace.natCard_le_max_of_normalizationClass_eq`). For three-pointed
  stable maps, the stable maps of the three-point count `⟨x, xⁿ⁺¹, xⁿ⁺¹⟩_L` of the hyperplane
  class `x`, the curve has at most three components; when it has a node, the line `i₀` carries a
  branch, so `#ι + #(marks on i₀) ≤ 3` (`TauCeti.NodalGluing.Marking.natCard_add_encard_le_of_ne`):
  with two components at most one mark lies on the line, and with three components none does.
* The curve has a single component exactly when the marks have pairwise distinct images
  (`TauCeti.ComplexProjectiveSpace.injective_comp_point_iff_subsingleton_of_normalizationClass_eq`):
  the stable maps with contracted components are exactly those whose evaluation at the marks is
  not injective. For three marks, the stable maps with a single component are the marked lines
  (`TauCeti.ComplexProjectiveSpace.existsUnique_mem_markedLineSpace_of_normalizationClass_eq`).

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §1 and §10, for
  stable maps, their contracted components and the three-pointed stable maps of degree one to
  projective space.
-/

public section

open Function HomotopyGroup
open scoped Manifold ContDiff TauCeti.ComplexManifold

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
  (hT : (serreGraph d).IsTree) {L : Type*} {m : Marking d L}

include e hu hv h hT in
/-- **The stability bound for stable maps in the line class.** Let `u` be a genus-zero stable map
to `CPⁿ⁺¹` in the class `v_*[S²]` of a sphere `v` of Fubini–Study area `1`, with marks labelled
by `L`: its components are Riemann spheres, through biholomorphisms `e i`, its Serre graph is a
tree, it is holomorphic on every component, and every component on which it is constant carries
at least three special points. Then `u` is injective on one component `i₀` and constant on the
others, and the number of components, the degree of `i₀` in the Serre graph and the number of
marks on `i₀` add up to at most one more than the number of marks. -/
theorem exists_natCard_add_degree_add_encard_le_of_normalizationClass_eq
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) :
    ∃ i₀, Injective (fun z : C i₀ ↦ u ⟨i₀, z⟩) ∧ (∀ j ≠ i₀, ∀ z z' : C j, u ⟨j, z⟩ = u ⟨j, z'⟩) ∧
      (Nat.card ι : ℕ∞) + (serreGraph d).degree i₀ + {l | (m.point l).1 = i₀}.encard ≤
        ENat.card L + 1 := by
  obtain ⟨i₀, hinj, hconst⟩ := exists_injective_and_forall_eq_of_normalizationClass_eq e hu hv h
  exact ⟨i₀, hinj, hconst,
    m.natCard_add_degree_add_encard_le hT fun i hi ↦ hstab i (hconst i hi)⟩

include e hu hv h hT in
/-- **Stable maps in the line class have at most as many components as marks.** Under the
hypotheses of
`TauCeti.ComplexProjectiveSpace.exists_natCard_add_degree_add_encard_le_of_normalizationClass_eq`,
the curve has a single component or at most as many components as marks. In particular a
three-pointed stable map in the line class has at most three components. -/
theorem natCard_le_max_of_normalizationClass_eq [Finite L]
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) :
    Nat.card ι ≤ max 1 (Nat.card L) := by
  obtain ⟨i₀, -, hconst⟩ := exists_injective_and_forall_eq_of_normalizationClass_eq e hu hv h
  by_cases hj : ∃ j, j ≠ i₀
  · obtain ⟨j, hj⟩ := hj
    have := m.natCard_add_encard_le_of_ne hT hj fun i hi ↦ hstab i (hconst i hi)
    rw [ENat.card_eq_coe_natCard] at this
    exact le_max_of_le_right (ENat.natCast_le_natCast.1 (le_trans le_self_add this))
  · push Not at hj
    have : Subsingleton ι := ⟨fun i j ↦ (hj i).trans (hj j).symm⟩
    exact le_max_of_le_left (Finite.card_le_one_iff_subsingleton.2 this)

include e hu hv h hT in
/-- **Stable maps in the line class are irreducible exactly when the marks have distinct images.**
Under the hypotheses of
`TauCeti.ComplexProjectiveSpace.exists_natCard_add_degree_add_encard_le_of_normalizationClass_eq`,
with any marks, `u` takes pairwise distinct values at the marks exactly when the curve has a single
component. -/
theorem injective_comp_point_iff_subsingleton_of_normalizationClass_eq
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) :
    Injective (u ∘ m.point) ↔ Subsingleton ι := by
  refine ⟨fun hm ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨i₀, hall, -⟩ :=
      exists_forall_eq_and_isEmpty_of_normalizationClass_eq e hu hv h hT hstab hm
    exact ⟨fun i j ↦ (hall i).trans (hall j).symm⟩
  · -- All marks lie on the single component, on which `u` is injective.
    obtain ⟨i₀, hinj, -⟩ := exists_injective_and_forall_eq_of_normalizationClass_eq e hu hv h
    have key : ∀ σ τ : Σ i, C i, u σ = u τ → σ = τ := by
      rintro ⟨i, z⟩ ⟨j, z'⟩ hzz'
      obtain rfl := Subsingleton.elim i i₀
      obtain rfl := Subsingleton.elim j i
      exact congrArg _ (hinj hzz')
    exact fun l l' hll' ↦ m.point_injective (key _ _ hll')

end TauCeti.ComplexProjectiveSpace
