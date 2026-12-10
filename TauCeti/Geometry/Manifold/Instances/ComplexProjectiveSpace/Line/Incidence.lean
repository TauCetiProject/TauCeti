/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Irreducible
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class
public import TauCeti.LinearAlgebra.Projectivization.MarkedLine
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Projectivization.OnePoint

/-!
# Stable maps in the line class through a hyperplane and two points

Let `u` be a genus-zero stable map to `CPⁿ⁺¹` in the line class `L`, with three marks: a map from
the normalization of a marked nodal curve whose components `C i` are Riemann spheres, through
biholomorphisms `e i : ℂℙ¹ ≃ C i`, and whose Serre graph is a tree, holomorphic on every component,
of class `v_*[S²]` for a sphere `v` of Fubini–Study area `1`, every component on which it is
constant carrying at least three special points. Let `H = ℙ(ker φ)` be a hyperplane and `p ≠ q`
two points off `H`, and suppose that `u` sends the three marks into `H`, to `p` and to `q`. This
file proves that `u` is the line through `p` and `q` marked at its point on `H`: the curve has a
single component and no node, and on that component, after the Möbius transformation `g` carrying
`0`, `1`, `∞` to the marks, `u` is the map `[x] ↦ [M x]` of the marked line
`M = TauCeti.markedLine φ p.rep q.rep`
(`TauCeti.ComplexProjectiveSpace.exists_eq_map_markedLine_of_normalizationClass_eq`). Without the
incidence conditions, every three-pointed stable map in the line class whose marks have distinct
images still has a single component and no node, and is a line `[x] ↦ [A x]` after the Möbius
transformation carrying `0`, `1`, `∞` to the marks
(`TauCeti.ComplexProjectiveSpace.exists_eq_map_and_point_eq_of_normalizationClass_eq`).

So the evaluation of the three-pointed genus-zero stable maps in the class `L` meets
`H × {p} × {q}` only at the marked line through `p` and `q`. No stable map with a contracted
component meets it: such a map is a line on one component and constant on the others
(`TauCeti.ComplexProjectiveSpace.exists_injective_and_forall_eq_of_normalizationClass_eq`), and the
marks, sent to three distinct points, cannot share a contracted component, which leaves the
contracted components too few special points
(`TauCeti.ComplexProjectiveSpace.exists_forall_eq_and_isEmpty_of_normalizationClass_eq`, from
`TauCeti.NodalGluing.eq_of_isTree_of_injective_comp_point`). On the remaining stratum, of maps from
the Riemann sphere with three distinct marks, the marked line is the only solution
(`TauCeti.existsUnique_markedLine`), at which the evaluation is transverse to `H × {p} × {q}` with
sign `+1` (`TauCeti.range_mfderiv_markedLineEval_sup_eq_top`,
`TauCeti.map_complexOrientation_markedLineNormalEquiv`). These are the geometric inputs of the
three-point count `⟨x, xⁿ⁺¹, xⁿ⁺¹⟩_L = 1` of the hyperplane class `x` of `CPⁿ⁺¹`.

## Main results

* `TauCeti.ComplexProjectiveSpace.exists_forall_eq_and_isEmpty_of_normalizationClass_eq`: a stable
  map in the line class whose marks have pairwise distinct images has a single component and no
  node.
* `TauCeti.ComplexProjectiveSpace.exists_eq_map_and_point_eq_of_normalizationClass_eq`: such a
  stable map is a line, up to the Möbius transformation carrying `0`, `1`, `∞` to the marks.
* `TauCeti.ComplexProjectiveSpace.exists_eq_map_markedLine_of_normalizationClass_eq`: a stable map
  in the line class sending its three marks into `H`, to `p` and to `q` is the marked line through
  `p` and `q`, up to the Möbius transformation carrying `0`, `1`, `∞` to the marks.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the lines
  through two points meeting a hyperplane in the quantum cohomology of projective space).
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

include e hu hv h hT in
/-- **Stable maps in the line class with marks of distinct images are irreducible.** Let `u` be a
genus-zero stable map to `CPⁿ⁺¹` in the class `v_*[S²]` of a sphere `v` of Fubini–Study area `1`:
its components are Riemann spheres, through biholomorphisms `e i`, its Serre graph is a tree, it is
holomorphic on every component, and every component on which it is constant carries at least three
special points. If `u` takes pairwise distinct values at the marks, then the curve has a single
component and no node. -/
theorem exists_forall_eq_and_isEmpty_of_normalizationClass_eq {L : Type*} {m : Marking d L}
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard)
    (hm : Injective (u ∘ m.point)) : ∃ i₀ : ι, (∀ i, i = i₀) ∧ IsEmpty Flag := by
  obtain ⟨i₀, -, hconst⟩ := exists_injective_and_forall_eq_of_normalizationClass_eq e hu hv h
  exact ⟨i₀, eq_of_isTree_of_injective_comp_point hT hm hconst fun i hi ↦ hstab i (hconst i hi),
    isEmpty_of_isTree_of_injective_comp_point hT hm hconst fun i hi ↦ hstab i (hconst i hi)⟩

include e hu hv h hT in
/-- **Three-pointed stable maps in the line class with marks of distinct images are lines.** Let `u`
be a genus-zero stable map to `CPⁿ⁺¹` with three marks, in the class `v_*[S²]` of a sphere `v` of
Fubini–Study area `1`, as in
`TauCeti.ComplexProjectiveSpace.exists_forall_eq_and_isEmpty_of_normalizationClass_eq`, whose marks
have pairwise distinct images. Then the curve has a single component `i₀` and no node, and there
are an injective linear map `A : ℂ² → ℂⁿ⁺²` and a Möbius transformation `g` carrying `0`, `1`, `∞`
to the marks, read on the Riemann sphere through `e i₀`, after which `u` is the line
`[x] ↦ [A x]`. -/
theorem exists_eq_map_and_point_eq_of_normalizationClass_eq {m : Marking d (Fin 3)}
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard)
    (hm : Injective (u ∘ m.point)) :
    ∃ (i₀ : ι) (g : GL (Fin 2) ℂ) (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A),
      (∀ i, i = i₀) ∧ IsEmpty Flag ∧
      (∀ x, homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ (g • x)⟩) =
        Projectivization.map A hA (OnePoint.equivProjectivization ℂ x)) ∧
      m.point 0 = ⟨i₀, e i₀ (g • ((0 : ℂ) : OnePoint ℂ))⟩ ∧
      m.point 1 = ⟨i₀, e i₀ (g • ((1 : ℂ) : OnePoint ℂ))⟩ ∧
      m.point 2 = ⟨i₀, e i₀ (g • OnePoint.infty)⟩ := by
  classical
  obtain ⟨i₀, hall, hflag⟩ :=
    exists_forall_eq_and_isEmpty_of_normalizationClass_eq e hu hv h hT hstab hm
  -- Each mark is a point of the component `i₀`, read on the Riemann sphere through `e i₀`.
  have hz (l : Fin 3) : ∃ z, m.point l = ⟨i₀, e i₀ z⟩ := by
    generalize m.point l = σ
    obtain ⟨j, y⟩ := σ
    obtain rfl := hall j
    exact ⟨(e j).symm y, by simp⟩
  choose z hz using hz
  have hzinj : Injective z := fun l l' hll' ↦ m.point_injective (by rw [hz, hz, hll'])
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := OnePoint.exists_smul_zero_one_infty_eq
    (hzinj.ne (by decide : (0 : Fin 3) ≠ 1)) (hzinj.ne (by decide : (0 : Fin 3) ≠ 2))
    (hzinj.ne (by decide : (1 : Fin 3) ≠ 2))
  -- The component `i₀` is not contracted, so it is a line `[x] ↦ [A x]`, and so is its
  -- reparametrization by `g`, of `A ∘ g`.
  have hi : ¬ ∀ z z' : C i₀, u ⟨i₀, z⟩ = u ⟨i₀, z'⟩ := fun hc ↦
    hm.ne (by decide : (0 : Fin 3) ≠ 1) (by simp only [comp_apply, hz]; exact hc _ _)
  obtain ⟨A, hA, hline⟩ := exists_eq_map_of_normalizationClass_eq e hu hv h hi
  have hA' : Injective (A.comp (DistribMulAction.toLinearEquiv ℂ (Fin 2 → ℂ) g).toLinearMap) :=
    hA.comp (DistribMulAction.toLinearEquiv ℂ (Fin 2 → ℂ) g).injective
  refine ⟨i₀, g, _, hA', hall, hflag, fun x ↦ ?_, by rw [hz, hg₀], by rw [hz, hg₁],
    by rw [hz, hg₂]⟩
  rw [hline, OnePoint.equivProjectivization_smul, Projectivization.map_smul_eq_map_comp]

include e hu hv h hT in
/-- **The stable maps in the line class through a hyperplane and two points.** Let `u` be a
genus-zero stable map to `CPⁿ⁺¹` with three marks, in the class `v_*[S²]` of a sphere `v` of
Fubini–Study area `1`, as in
`TauCeti.ComplexProjectiveSpace.exists_forall_eq_and_isEmpty_of_normalizationClass_eq`. Let
`H = ℙ(ker φ)` be a hyperplane and `p ≠ q` two points off `H`, and suppose that `u` sends its marks
`0`, `1`, `2` into `H`, to `p` and to `q`. Then the curve has a single component `i₀` and no node,
and there is a Möbius transformation `g` carrying `0`, `1`, `∞` to the marks, read on the Riemann
sphere through `e i₀`, after which `u` is the marked line `[x] ↦ [M x]` through `p` and `q`,
`M = TauCeti.markedLine φ p.rep q.rep`. -/
theorem exists_eq_map_markedLine_of_normalizationClass_eq {m : Marking d (Fin 3)}
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard)
    {φ : Module.Dual ℂ (Fin (n + 2) → ℂ)} {p q : ℙ ℂ (Fin (n + 2) → ℂ)} (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    (h₀ : homeomorphProjectivization (n + 1) (u (m.point 0)) ∈ (LinearMap.ker φ).projectivization)
    (h₁ : homeomorphProjectivization (n + 1) (u (m.point 1)) = p)
    (h₂ : homeomorphProjectivization (n + 1) (u (m.point 2)) = q) :
    ∃ (i₀ : ι) (g : GL (Fin 2) ℂ), (∀ i, i = i₀) ∧ IsEmpty Flag ∧
      (∀ x, homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ (g • x)⟩) =
        Projectivization.map (markedLine φ p.rep q.rep) (markedLine_rep_injective hpq hp hq)
          (OnePoint.equivProjectivization ℂ x)) ∧
      m.point 0 = ⟨i₀, e i₀ (g • ((0 : ℂ) : OnePoint ℂ))⟩ ∧
      m.point 1 = ⟨i₀, e i₀ (g • ((1 : ℂ) : OnePoint ℂ))⟩ ∧
      m.point 2 = ⟨i₀, e i₀ (g • OnePoint.infty)⟩ := by
  -- The marks have pairwise distinct images: the first on `H`, the others at `p` and `q`.
  have hm : Injective (u ∘ m.point) := Injective.of_comp (f := homeomorphProjectivization (n + 1))
    (injective_of_mem_ker_of_ne hpq hp hq (P := homeomorphProjectivization (n + 1) ∘ u ∘ m.point)
      h₀ h₁ h₂)
  obtain ⟨i₀, g, A, hA, hall, hflag, hline, hm₀, hm₁, hm₂⟩ :=
    exists_eq_map_and_point_eq_of_normalizationClass_eq e hu hv h hT hstab hm
  -- The line sends `0 = [0 : 1]` into `H`, `1 = [1 : 1]` to `p` and `∞ = [1 : 0]` to `q`, so it is
  -- the marked line.
  have hmk (l : Fin 3) (x : OnePoint ℂ) (hx : m.point l = ⟨i₀, e i₀ (g • x)⟩) :
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x) =
        homeomorphProjectivization (n + 1) (u (m.point l)) := by
    rw [← hline, hx]
  have heq := map_eq_map_markedLine hpq hp hq hA
    (by rw [← OnePoint.equivProjectivization_apply_zero, hmk 0 _ hm₀]; exact h₀)
    (by rw [← OnePoint.equivProjectivization_apply_one, hmk 1 _ hm₁, h₁])
    (by rw [← OnePoint.equivProjectivization_apply_infinity_eq_mk_single, hmk 2 _ hm₂, h₂])
  exact ⟨i₀, g, hall, hflag, fun x ↦ by rw [hline, heq], hm₀, hm₁, hm₂⟩

end TauCeti.ComplexProjectiveSpace
