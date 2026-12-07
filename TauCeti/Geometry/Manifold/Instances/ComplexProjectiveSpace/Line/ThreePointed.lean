/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Incidence
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Map
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation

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
`H × {p} × {q}` is `TauCeti.range_mfderiv_markedLineEval_sup_eq_top`.

Conversely, every point `[A]` of the space of marked lines comes from such a stable map: the line
`[x] ↦ [A x]` (`TauCeti.ComplexProjectiveSpace.line`) on the Riemann sphere with a single component
and no node, marked at `0`, `1` and `∞`, is holomorphic, in the class of any line, nonconstant, and
separates its marks, and `[A]` is the point attached to it, with the Möbius transformation `1`
(`TauCeti.ComplexProjectiveSpace.exists_normalizationClass_eq_and_markedLineEval_eq`). So the
assignment of a point of the space of marked lines to each such stable map is onto. In
particular, for a hyperplane `H` and two points `p ≠ q` off `H`, the marked line through `p` and `q`
is such a stable map sending its marks into `H`, to `p` and to `q`
(`TauCeti.ComplexProjectiveSpace.exists_normalizationClass_eq_and_mem_and_eq_and_eq`), and by
`TauCeti.ComplexProjectiveSpace.exists_eq_map_markedLine_of_normalizationClass_eq` every such stable
map is this marked line, up to a Möbius reparametrization of its single component. The
compactification by the stable maps with contracted components is not treated here.

## Main results

* `TauCeti.ComplexProjectiveSpace.markedLineEval_eq_of_forall_eq_map`: a marked line which is a
  reparametrization of a component of `u` is sent by the evaluation to the images of the marks.
* `TauCeti.ComplexProjectiveSpace.existsUnique_mem_markedLineSpace_of_normalizationClass_eq`: a
  three-pointed stable map in the line class whose marks have distinct images is the marked line
  of exactly one point of the space of marked lines.
* `TauCeti.ComplexProjectiveSpace.exists_normalizationClass_eq_and_markedLineEval_eq`: every point
  of the space of marked lines is the marked line of a three-pointed stable map in the line class.
* `TauCeti.ComplexProjectiveSpace.exists_normalizationClass_eq_and_mem_and_eq_and_eq`: the marked
  line through two points off a hyperplane is a three-pointed stable map in the line class through
  the hyperplane and the two points.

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
    have hrep : markedLineCoords ℂ (n + 1) x.rep = (a : ℂ) • A := by
      rw [← ha, Units.smul_def, map_smul, LinearEquiv.apply_symm_apply]
    generalize (mem_markedLineSpace_iff x).1 hx = hf
    revert hf
    rw [hrep]
    exact Projectivization.map_smul_eq_map hA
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

/-! ### Marked lines are three-pointed stable maps -/

section MarkedLine

variable {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

/-- The Riemann sphere, as a nodal curve with a single component and no node, marked at `0`, `1`
and `∞`. -/
private def riemannSphereMarking : Marking (default : FlagPairData Unit Empty fun _ ↦ OnePoint ℂ)
    (Fin 3) where
  point := ![⟨(), (0 : ℂ)⟩, ⟨(), (1 : ℂ)⟩, ⟨(), OnePoint.infty⟩]
  point_injective := by
    intro l l' h
    fin_cases l <;> fin_cases l' <;> simp_all
  point_notMem_flagPointSet _ := by simp

/-- The line of `A` on the Riemann sphere with one component has the class of the line of any
`B`. -/
private theorem normalizationClass_sigma_line (hA : Injective A) (hB : Injective B) :
    normalizationClass (ContinuousMap.sigma fun _ : Unit ↦ line A hA) =
      (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
        (line B hB) :=
  normalizationClass_eq_of_eq_map (fun _ ↦ Diffeomorph.refl 𝓘(ℂ, ℂ) (OnePoint ℂ) 1) (i₀ := ())
    hA hB (homeomorphProjectivization_line hA) (fun j hj ↦ absurd (Subsingleton.elim j ()) hj)
    (homeomorphProjectivization_line hB)

/-- **Every marked line is a three-pointed stable map in the line class.** Let `[A]` be a point of
the space of marked lines `TauCeti.markedLineSpace ℂ (n + 1)`. Then the line `[x] ↦ [A x]`, on the
Riemann sphere with a single component and no node, marked at `0`, `1` and `∞`, is a genus-zero
stable map to `CPⁿ⁺¹` in the class of any line `B`: it is holomorphic, its class is that of the line
of `B`, its Serre graph is a tree, it satisfies the stability condition (it is constant on no
component), and its marks have pairwise distinct images. The evaluation of marked lines sends
`[A]` to the images of the marks. This is the converse of
`TauCeti.ComplexProjectiveSpace.existsUnique_mem_markedLineSpace_of_normalizationClass_eq`: `[A]` is
the point which that theorem attaches to this stable map, with the Möbius transformation `1`. -/
theorem exists_normalizationClass_eq_and_markedLineEval_eq
    {x : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ)} (hx : x ∈ markedLineSpace ℂ (n + 1))
    (hB : Injective B) :
    ∃ (d : FlagPairData Unit Empty fun _ ↦ OnePoint ℂ) (m : Marking d (Fin 3))
      (w : C((Σ _ : Unit, OnePoint ℂ), ComplexProjectiveSpace (n + 1))),
      (∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) fun z : OnePoint ℂ ↦ w ⟨i, z⟩) ∧
      normalizationClass w = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex (line B hB) ∧
      (serreGraph d).IsTree ∧
      (∀ i, (∀ z z' : OnePoint ℂ, w ⟨i, z⟩ = w ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) ∧
      Injective (w ∘ m.point) ∧
      (∀ z, homeomorphProjectivization (n + 1) (w ⟨(), z⟩) =
        Projectivization.map (markedLineCoords ℂ (n + 1) x.rep) ((mem_markedLineSpace_iff x).1 hx)
          (OnePoint.equivProjectivization ℂ z)) ∧
      m.point 0 = ⟨(), (0 : ℂ)⟩ ∧ m.point 1 = ⟨(), (1 : ℂ)⟩ ∧ m.point 2 = ⟨(), OnePoint.infty⟩ ∧
      markedLineEval ℂ (n + 1) x =
        (homeomorphProjectivization (n + 1) (w (m.point 0)),
          homeomorphProjectivization (n + 1) (w (m.point 1)),
          homeomorphProjectivization (n + 1) (w (m.point 2))) := by
  have hA := (mem_markedLineSpace_iff x).1 hx
  set w := ContinuousMap.sigma fun _ : Unit ↦ line _ hA
  have hw (i : Unit) (z : OnePoint ℂ) : w ⟨i, z⟩ = line _ hA z := ContinuousMap.sigma_apply _ _
  have hline (z : OnePoint ℂ) : homeomorphProjectivization (n + 1) (w ⟨(), z⟩) =
      Projectivization.map _ hA (OnePoint.equivProjectivization ℂ z) := by
    rw [hw, homeomorphProjectivization_line]
  -- The line is injective, so it is constant on no component and separates the marks.
  have hinj : Injective (w ∘ riemannSphereMarking.point) := by
    have : w ∘ riemannSphereMarking.point = line _ hA ∘ Sigma.snd ∘ riemannSphereMarking.point :=
      funext fun _ ↦ hw _ _
    rw [this]
    exact (line_injective hA).comp fun l l' h ↦ riemannSphereMarking.point_injective
      (Sigma.ext rfl (heq_of_eq h))
  refine ⟨_, riemannSphereMarking, w, fun i ↦ by simpa only [hw] using mdifferentiable_line hA,
    normalizationClass_sigma_line hA hB,
    isTree_serreGraph_iff_of_isEmpty.2 ⟨inferInstance, inferInstance⟩,
    fun i hc ↦ (OnePoint.coe_ne_infty (0 : ℂ)
      (line_injective hA ((hw i _).symm.trans ((hc (0 : ℂ) OnePoint.infty).trans (hw i _))))).elim,
    hinj, hline, rfl, rfl, rfl, ?_⟩
  exact markedLineEval_eq_of_forall_eq_map (fun _ ↦ Diffeomorph.refl 𝓘(ℂ, ℂ) (OnePoint ℂ) 1) hx
    (g := 1) (fun z ↦ by rw [one_smul, Diffeomorph.coe_refl, id]; exact hline z)
    (by simp [riemannSphereMarking]) (by simp [riemannSphereMarking])
    (by simp [riemannSphereMarking])

/-- **A stable map in the line class through a hyperplane and two points.** Let `H = ℙ(ker φ)` be a
hyperplane of `CPⁿ⁺¹` and `p ≠ q` two points off `H`. Then the line through `p` and `q`, on the
Riemann sphere with a single component and no node, marked at its point on `H`, at `p` and at `q`,
is a genus-zero stable map in the class of any line `B` which sends its three marks into `H`, to `p`
and to `q`. This is the existence counterpart of
`TauCeti.ComplexProjectiveSpace.exists_eq_map_markedLine_of_normalizationClass_eq`, by which every
such stable map is this marked line, up to a Möbius reparametrization of its single component. -/
theorem exists_normalizationClass_eq_and_mem_and_eq_and_eq
    {φ : Module.Dual ℂ (Fin (n + 2) → ℂ)} {p q : ℙ ℂ (Fin (n + 2) → ℂ)} (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    (hB : Injective B) :
    ∃ (d : FlagPairData Unit Empty fun _ ↦ OnePoint ℂ) (m : Marking d (Fin 3))
      (w : C((Σ _ : Unit, OnePoint ℂ), ComplexProjectiveSpace (n + 1))),
      (∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) fun z : OnePoint ℂ ↦ w ⟨i, z⟩) ∧
      normalizationClass w = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex (line B hB) ∧
      (serreGraph d).IsTree ∧
      (∀ i, (∀ z z' : OnePoint ℂ, w ⟨i, z⟩ = w ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) ∧
      homeomorphProjectivization (n + 1) (w (m.point 0)) ∈ (LinearMap.ker φ).projectivization ∧
      homeomorphProjectivization (n + 1) (w (m.point 1)) = p ∧
      homeomorphProjectivization (n + 1) (w (m.point 2)) = q := by
  -- The homogeneous coordinates of the marked line through `p` and `q` give a point of the space of
  -- marked lines, the only one which the evaluation sends into `H × {p} × {q}`.
  set v₀ := (markedLineCoords ℂ (n + 1)).symm (markedLine φ p.rep q.rep)
  have h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ p.rep q.rep :=
    LinearEquiv.apply_symm_apply _ _
  have hv₀ : v₀ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2
    (LinearMap.ne_zero_of_injective (markedLine_rep_injective hpq hp hq))
  have hmem := (markedLineSpace_inter_preimage_markedLineEval hpq hp hq hv₀ h₀).ge rfl
  obtain ⟨d, m, w, hw, hclass, hT, hstab, -, -, -, -, -, heval⟩ :=
    exists_normalizationClass_eq_and_markedLineEval_eq hmem.1 hB
  have hev := hmem.2
  rw [Set.mem_preimage, heval] at hev
  obtain ⟨h₀, h₁, h₂⟩ := hev
  exact ⟨d, m, w, hw, hclass, hT, hstab, h₀, h₁, h₂⟩

end MarkedLine

end TauCeti.ComplexProjectiveSpace
