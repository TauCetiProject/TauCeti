/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ContractedMarks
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
  `i₀` add up to at most one more than the number of marks, by the stability bound on trees of
  components (`TauCeti.NodalGluing.Marking.natCard_add_degree_add_encard_le`), since every
  component other than `i₀` is contracted.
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

When `u` also takes the same value at the two points of every node, the marks of shared image are
the ones that bubble off on contracted components.

* A mark lies on the line `i₀` exactly when no other mark has the same image
  (`TauCeti.ComplexProjectiveSpace.point_fst_eq_iff_forall_ne_apply_ne_of_normalizationClass_eq`).
  A mark on a contracted component shares its image with another mark, by the stability of the
  contracted components (`TauCeti.NodalGluing.Marking.exists_ne_apply_eq_of_isTree`). Conversely
  a mark on the line is not a flag point, and `u` is injective on the line, while the contracted
  components sit at flag points of the line
  (`TauCeti.NodalGluing.exists_flagPoint_fst_eq_and_apply_eq`).
* So when the marks do not have pairwise distinct images, the number of components and the number
  of marks of unshared image add up to at most the number of marks
  (`natCard_add_encard_le_of_not_injective_of_normalizationClass_eq`).

For three marks this describes the two boundary strata. If exactly two marks have the same image,
the third mark lies on the line and the two others do not, and the curve has exactly two components
(`natCard_eq_two_of_not_injective_of_forall_ne_apply_ne_of_normalizationClass_eq`): the two marks
lie on one contracted component, attached to the line at the point of their common image. If all
three marks have the same image, none of them lies on the line.

## Main results

* `TauCeti.ComplexProjectiveSpace.natCard_le_max_of_normalizationClass_eq`: a line-class stable map
  has a single component or at most as many components as marks.
* `TauCeti.ComplexProjectiveSpace.injective_comp_point_iff_subsingleton_of_normalizationClass_eq`:
  it is irreducible exactly when its marks have pairwise distinct images.
* `TauCeti.ComplexProjectiveSpace.point_fst_eq_iff_forall_ne_apply_ne_of_normalizationClass_eq`:
  a mark lies on the line exactly when no other mark has the same image.
* `TauCeti.ComplexProjectiveSpace.natCard_add_encard_le_of_not_injective_of_normalizationClass_eq`:
  on the boundary, the components and the marks of unshared image number at most the marks.
* `natCard_eq_two_of_not_injective_of_forall_ne_apply_ne_of_normalizationClass_eq`:
  a three-pointed stable map with exactly one mark of unshared image has exactly two components.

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

omit [∀ i, ChartedSpace ℂ (C i)] [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)]
  [∀ i, CompactSpace (C i)] [Finite ι] in
/-- Two points with the same image of a component on which `u` is injective are equal. -/
private theorem eq_of_apply_eq_of_injective {i₀ : ι} (hinj : Injective fun z : C i₀ ↦ u ⟨i₀, z⟩)
    {σ τ : Σ i, C i} (hσ : σ.1 = i₀) (hτ : τ.1 = i₀) (hστ : u σ = u τ) : σ = τ := by
  obtain ⟨_, z⟩ := σ
  obtain ⟨_, z'⟩ := τ
  subst hσ hτ
  exact congrArg _ (hinj hστ)

include e hu hv h hT in
/-- **Stable maps in the line class have at most as many components as marks.** Let `u` be a
genus-zero stable map to `CPⁿ⁺¹` in the class `v_*[S²]` of a sphere `v` of Fubini–Study area `1`,
with finitely many marks labelled by `L`: its components are Riemann spheres, through
biholomorphisms `e i`, its Serre graph is a tree, it is holomorphic on every component, and every
component on which it is constant carries at least three special points. Then the curve has a
single component or at most as many components as marks. In particular a three-pointed stable map
in the line class has at most three components. -/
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
Under the hypotheses of `TauCeti.ComplexProjectiveSpace.natCard_le_max_of_normalizationClass_eq`,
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
    exact fun l l' hll' ↦ m.point_injective
      (eq_of_apply_eq_of_injective hinj (Subsingleton.elim _ _) (Subsingleton.elim _ _) hll')

include e hu hv h hT in
/-- **A mark lies on the line exactly when its image is not shared.** Let `u` be a genus-zero
stable map to `CPⁿ⁺¹` in the class `v_*[S²]` of a sphere `v` of Fubini–Study area `1`, as in
`TauCeti.ComplexProjectiveSpace.natCard_le_max_of_normalizationClass_eq`, taking the same value at
the two points of every node, and let `i₀` be its component on which it is not constant, the line.
Then a mark `l` lies on `i₀` exactly when no other mark has the same image as `l`. -/
theorem point_fst_eq_iff_forall_ne_apply_ne_of_normalizationClass_eq
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard)
    (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f)) {i₀ : ι}
    (hi₀ : ¬ ∀ z z' : C i₀, u ⟨i₀, z⟩ = u ⟨i₀, z'⟩) (l : L) :
    (m.point l).1 = i₀ ↔ ∀ l' ≠ l, u (m.point l') ≠ u (m.point l) := by
  obtain ⟨i₁, hinj, hconst⟩ := exists_injective_and_forall_eq_of_normalizationClass_eq e hu hv h
  obtain rfl : i₀ = i₁ := by_contra fun hne ↦ hi₀ (hconst i₀ hne)
  refine ⟨fun hl l' hl' heq ↦ ?_, fun hl ↦ ?_⟩
  · by_cases hl'₀ : (m.point l').1 = i₀
    · exact hl' (m.point_injective (eq_of_apply_eq_of_injective hinj hl'₀ hl heq))
    · -- The other mark lies on a contracted component, which sits at a flag point of the line,
      -- so the mark `l` would be that flag point.
      obtain ⟨p, hp, hp'⟩ :=
        exists_flagPoint_fst_eq_and_apply_eq
          ((serreGraph d).connected_iff.1 hT.connected).2 hnode hconst hl'₀
      refine m.point_notMem_flagPointSet l ?_
      rw [flagPointSet_eq_range]
      exact ⟨p, eq_of_apply_eq_of_injective hinj hp hl (hp'.symm.trans heq)⟩
  · by_contra hl₀
    obtain ⟨l', hne, heq⟩ := m.exists_ne_apply_eq_of_isTree hT hnode hconst
      (fun i hi ↦ hstab i (hconst i hi)) hl₀
    exact hl l' hne heq

include e hu hv h hT in
/-- **Components and marks of unshared image on the boundary.** Let `u` be a genus-zero stable map
to `CPⁿ⁺¹` in the line class, as in
`TauCeti.ComplexProjectiveSpace.point_fst_eq_iff_forall_ne_apply_ne_of_normalizationClass_eq`,
whose marks do not have pairwise distinct images. Then the number of components and the number of
marks whose image no other mark shares add up to at most the number of marks. -/
theorem natCard_add_encard_le_of_not_injective_of_normalizationClass_eq
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard)
    (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f)) (hm : ¬ Injective (u ∘ m.point)) :
    (Nat.card ι : ℕ∞) + {l | ∀ l' ≠ l, u (m.point l') ≠ u (m.point l)}.encard ≤
      ENat.card L := by
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_not_forall_eq_of_normalizationClass_eq e hu hv h
  -- The curve is not irreducible, so it has a component other than the line.
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i₀ := by
    by_contra! hall
    exact hm ((injective_comp_point_iff_subsingleton_of_normalizationClass_eq e hu hv h hT
      hstab).2 ⟨fun a b ↦ (hall a).trans (hall b).symm⟩)
  have hset : {l | ∀ l' ≠ l, u (m.point l') ≠ u (m.point l)} = {l | (m.point l).1 = i₀} :=
    Set.ext fun l ↦
      (point_fst_eq_iff_forall_ne_apply_ne_of_normalizationClass_eq e hu hv h hT hstab hnode hi₀
        l).symm
  rw [hset]
  exact m.natCard_add_encard_le_of_ne hT hj fun i hi ↦
    hstab i (not_not.1 fun hnc ↦ hi (huniq i hnc))

include e hu hv h hT in
/-- **The boundary stratum of three-pointed stable maps with two marks of equal image.** Let `u` be
a genus-zero stable map to `CPⁿ⁺¹` in the line class with three marks, as in
`TauCeti.ComplexProjectiveSpace.point_fst_eq_iff_forall_ne_apply_ne_of_normalizationClass_eq`,
whose marks do not have pairwise distinct images. If some mark has an image that no other mark
shares, then the curve has exactly two components. By
`TauCeti.ComplexProjectiveSpace.point_fst_eq_iff_forall_ne_apply_ne_of_normalizationClass_eq`, that
mark lies on the line and the two marks of equal image on the other, contracted, component. -/
theorem natCard_eq_two_of_not_injective_of_forall_ne_apply_ne_of_normalizationClass_eq
    {m : Marking d (Fin 3)}
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard)
    (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f)) (hm : ¬ Injective (u ∘ m.point)) {l : Fin 3}
    (hl : ∀ l' ≠ l, u (m.point l') ≠ u (m.point l)) : Nat.card ι = 2 := by
  have hle :=
    natCard_add_encard_le_of_not_injective_of_normalizationClass_eq e hu hv h hT hstab hnode hm
  have h1 : 1 ≤ {l | ∀ l' ≠ l, u (m.point l') ≠ u (m.point l)}.encard :=
    Set.one_le_encard_iff_nonempty.2 ⟨l, hl⟩
  have h3 : (Nat.card ι : ℕ∞) + 1 ≤ 3 :=
    (add_le_add_right h1 _).trans (hle.trans_eq (by simp))
  -- The curve is not irreducible, so it has at least two components.
  have h2 : 1 < Nat.card ι := by
    rw [Finite.one_lt_card_iff_nontrivial, ← not_subsingleton_iff_nontrivial]
    exact fun hs ↦ hm ((injective_comp_point_iff_subsingleton_of_normalizationClass_eq e hu hv h
      hT hstab).2 hs)
  have : Nat.card ι + 1 ≤ 3 := by exact_mod_cast h3
  omega

end TauCeti.ComplexProjectiveSpace
