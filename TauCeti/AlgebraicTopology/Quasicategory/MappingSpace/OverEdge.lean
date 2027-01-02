/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Basic

/-!
# Two-sided mapping spaces over an edge of the base

Let `p : X ⟶ S` be a map of simplicial sets and `σ : Δ[1] ⟶ S` an edge of `S`. For vertices `x`
and `y` of `X`, the space `Hom_X(x, y)_σ` of maps from `x` to `y` lying over `σ` is the subcomplex
of `Fun(Δ[1], X)` of the families of edges from `x` to `y` whose image in `S` is constant at `σ`.

Let `τ : Δ[2] ⟶ S` be a triangle of `S`, and `h : x ⟶ x'` an edge of `X` lying over its first edge.
The space `Tri(h, y)_τ` consists of the triangles of `X` over `τ` whose first edge is `h` and whose
last vertex is `y`. Restriction to the edge `1 ⟶ 2` and to the long edge gives maps
`Hom_X(x', y)_{δ₀τ} ⟵ Tri(h, y)_τ ⟶ Hom_X(x, y)_{δ₁τ}`, which present precomposition with `h`. If
`p` is an inner fibration, the first map is a trivial fibration, by the lifting property against
inner horns. If moreover `h` is `p`-coCartesian, then the second one is also a trivial fibration,
by the lifting property of coCartesian edges against the horns `Λ[2, 0]`. So precomposition with a
`p`-coCartesian edge is an equivalence `Hom_X(x', y)_{δ₀τ} ≃ Hom_X(x, y)_{δ₁τ}`.

## Main definitions

* `SSet.mappingSpaceOver p σ x y`: the space of maps from `x` to `y` lying over `σ`.
* `SSet.triangleSpaceOver p τ h y`: the space of triangles over `τ` with first edge `h` and last
  vertex `y`.

## Main results

* `SSet.triangleSpaceOver.rlp_edge₁₂`: along an inner fibration, restriction to the edge `1 ⟶ 2` is
  a trivial fibration.
* `SSet.triangleSpaceOver.rlp_edge₀₂`: if `h` is `p`-coCartesian, restriction to the long edge is a
  trivial fibration.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.3.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Opposite
  Simplicial MorphismProperty

universe u

namespace SSet

variable {X S : SSet.{u}} (p : X ⟶ S)

/-- The space `Hom_X(x, y)_σ` of maps from `x` to `y` lying over the edge `σ : Δ[1] ⟶ S`. -/
noncomputable def mappingSpaceOver (σ : Δ[1] ⟶ S) (x y : X _⦋0⦌) :
    ((ihom Δ[1]).obj X).Subcomplex :=
  X.mappingSpace x y ⊓ ihomOver p σ

/-- The space of triangles of `X` over `τ : Δ[2] ⟶ S` with first edge `h` and last vertex `y`. -/
noncomputable def triangleSpaceOver (τ : Δ[2] ⟶ S) (h : Δ[1] ⟶ X) (y : X _⦋0⦌) :
    ((ihom Δ[2]).obj X).Subcomplex :=
  fiber ((pre (stdSimplex.δ 2)).app X) ((ihomObj₀Equiv _ X).symm h) ⊓
    fiber ((pre ((stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 0)).app X)
      ((ihomObj₀Equiv _ X).symm (const y)) ⊓ ihomOver p τ

variable {p}

/-- A family of edges of `X` lies in `Hom_X(x, y)_σ` exactly when it starts at `x`, ends at `y` and
lies over `σ`. -/
lemma range_le_mappingSpaceOver_iff {σ : Δ[1] ⟶ S} {x y : X _⦋0⦌} {Z : SSet.{u}}
    (g : Z ⟶ (ihom Δ[1]).obj X) :
    Subcomplex.range g ≤ mappingSpaceOver p σ x y ↔
      (stdSimplex.δ 1 ▷ Z ≫ uncurry g = const x ∧ stdSimplex.δ 0 ▷ Z ≫ uncurry g = const y) ∧
        uncurry g ≫ p = fst _ _ ≫ σ := by
  rw [mappingSpaceOver, le_inf_iff, range_le_mappingSpace_iff, range_le_ihomOver_iff]

/-- A family of triangles of `X` lies in `Tri(h, y)_τ` exactly when its first edges are `h`, its
last vertices are `y`, and it lies over `τ`. -/
lemma range_le_triangleSpaceOver_iff {τ : Δ[2] ⟶ S} {h : Δ[1] ⟶ X} {y : X _⦋0⦌} {Z : SSet.{u}}
    (g : Z ⟶ (ihom Δ[2]).obj X) :
    Subcomplex.range g ≤ triangleSpaceOver p τ h y ↔
      (stdSimplex.δ 2 ▷ Z ≫ uncurry g = fst _ _ ≫ h ∧
        ((stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 0) ▷ Z ≫ uncurry g = const y) ∧
        uncurry g ≫ p = fst _ _ ≫ τ := by
  rw [triangleSpaceOver, le_inf_iff, le_inf_iff, range_le_ihomOver_iff, range_le_fiber_iff,
    range_le_fiber_iff, const_ihomObj₀Equiv_symm, const_ihomObj₀Equiv_symm, eq_curry_iff,
    eq_curry_iff, uncurry_pre_app, uncurry_pre_app, comp_const]

/-- The maps from `x` to `y` lying over `σ` are maps from `x` to `y`. -/
lemma mappingSpaceOver_le (p : X ⟶ S) (σ : Δ[1] ⟶ S) (x y : X _⦋0⦌) :
    mappingSpaceOver p σ x y ≤ X.mappingSpace x y :=
  inf_le_left

namespace mappingSpaceOver

variable {σ : Δ[1] ⟶ S} {x y : X _⦋0⦌} {Z Z' : SSet.{u}}

/-- The map to `Hom_X(x, y)_σ` classifying a family of edges from `x` to `y` over `σ`. -/
noncomputable def lift (g : Δ[1] ⊗ Z ⟶ X) (h₁ : stdSimplex.δ 1 ▷ Z ≫ g = const x)
    (h₀ : stdSimplex.δ 0 ▷ Z ≫ g = const y) (hp : g ≫ p = fst _ _ ≫ σ) :
    Z ⟶ (mappingSpaceOver p σ x y : SSet.{u}) :=
  Subcomplex.lift (curry g) ((range_le_mappingSpaceOver_iff _).2 (by
    rw [uncurry_curry]
    exact ⟨⟨h₁, h₀⟩, hp⟩))

/-- The family of edges classified by a map to `Hom_X(x, y)_σ`. -/
noncomputable def family (φ : Z ⟶ (mappingSpaceOver p σ x y : SSet.{u})) : Δ[1] ⊗ Z ⟶ X :=
  uncurry (φ ≫ (mappingSpaceOver p σ x y).ι)

/-- The defining formula of `SSet.mappingSpaceOver.family`. -/
lemma family_eq (φ : Z ⟶ (mappingSpaceOver p σ x y : SSet.{u})) :
    family φ = uncurry (φ ≫ (mappingSpaceOver p σ x y).ι) :=
  (rfl)

@[simp]
lemma family_lift (g : Δ[1] ⊗ Z ⟶ X) (h₁ : stdSimplex.δ 1 ▷ Z ≫ g = const x)
    (h₀ : stdSimplex.δ 0 ▷ Z ≫ g = const y) (hp : g ≫ p = fst _ _ ≫ σ) :
    family (lift g h₁ h₀ hp) = g := by
  rw [family, lift, Subcomplex.lift_ι, uncurry_curry]

lemma hom_ext {φ ψ : Z ⟶ (mappingSpaceOver p σ x y : SSet.{u})} (h : family φ = family ψ) :
    φ = ψ :=
  (cancel_mono (mappingSpaceOver p σ x y).ι).1 (uncurry_injective h)

@[simp]
lemma family_comp (f : Z' ⟶ Z) (φ : Z ⟶ (mappingSpaceOver p σ x y : SSet.{u})) :
    family (f ≫ φ) = Δ[1] ◁ f ≫ family φ := by
  rw [family, family, Category.assoc, uncurry_natural_left]

lemma family_spec (φ : Z ⟶ (mappingSpaceOver p σ x y : SSet.{u})) :
    (stdSimplex.δ 1 ▷ Z ≫ family φ = const x ∧ stdSimplex.δ 0 ▷ Z ≫ family φ = const y) ∧
      family φ ≫ p = fst _ _ ≫ σ :=
  (range_le_mappingSpaceOver_iff _).1
    ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)

end mappingSpaceOver

namespace triangleSpaceOver

variable {τ : Δ[2] ⟶ S} {h : Δ[1] ⟶ X} {y : X _⦋0⦌} {Z Z' : SSet.{u}}

/-- The map to `Tri(h, y)_τ` classifying a family of triangles over `τ` with first edge `h` and
last vertex `y`. -/
noncomputable def lift (g : Δ[2] ⊗ Z ⟶ X) (h₂ : stdSimplex.δ 2 ▷ Z ≫ g = fst _ _ ≫ h)
    (h₀ : ((stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 0) ▷ Z ≫ g = const y)
    (hp : g ≫ p = fst _ _ ≫ τ) : Z ⟶ (triangleSpaceOver p τ h y : SSet.{u}) :=
  Subcomplex.lift (curry g) ((range_le_triangleSpaceOver_iff _).2 (by
    rw [uncurry_curry]
    exact ⟨⟨h₂, h₀⟩, hp⟩))

/-- The family of triangles classified by a map to `Tri(h, y)_τ`. -/
noncomputable def family (φ : Z ⟶ (triangleSpaceOver p τ h y : SSet.{u})) : Δ[2] ⊗ Z ⟶ X :=
  uncurry (φ ≫ (triangleSpaceOver p τ h y).ι)

@[simp]
lemma family_lift (g : Δ[2] ⊗ Z ⟶ X) (h₂ : stdSimplex.δ 2 ▷ Z ≫ g = fst _ _ ≫ h)
    (h₀ : ((stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 0) ▷ Z ≫ g = const y)
    (hp : g ≫ p = fst _ _ ≫ τ) : family (lift g h₂ h₀ hp) = g := by
  rw [family, lift, Subcomplex.lift_ι, uncurry_curry]

lemma hom_ext {φ ψ : Z ⟶ (triangleSpaceOver p τ h y : SSet.{u})} (h : family φ = family ψ) :
    φ = ψ :=
  (cancel_mono (triangleSpaceOver p τ _ y).ι).1 (uncurry_injective h)

@[simp]
lemma family_comp (f : Z' ⟶ Z) (φ : Z ⟶ (triangleSpaceOver p τ h y : SSet.{u})) :
    family (f ≫ φ) = Δ[2] ◁ f ≫ family φ := by
  rw [family, family, Category.assoc, uncurry_natural_left]

lemma family_spec (φ : Z ⟶ (triangleSpaceOver p τ h y : SSet.{u})) :
    (stdSimplex.δ 2 ▷ Z ≫ family φ = fst _ _ ≫ h ∧
      ((stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 0) ▷ Z ≫ family φ = const y) ∧
      family φ ≫ p = fst _ _ ≫ τ :=
  (range_le_triangleSpaceOver_iff _).1
    ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)

variable (p τ h y) in
/-- The restriction of a triangle with first edge `h : x ⟶ x'` to its edge `1 ⟶ 2`. -/
noncomputable def edge₁₂ {σ : Δ[1] ⟶ S} (hσ : stdSimplex.δ 0 ≫ τ = σ) {x' : X _⦋0⦌}
    (hx' : stdSimplex.δ 0 ≫ h = const x') :
    (triangleSpaceOver p τ h y : SSet.{u}) ⟶
      (mappingSpaceOver p σ x' y : SSet.{u}) :=
  mappingSpaceOver.lift (stdSimplex.δ 0 ▷ _ ≫ family (𝟙 _))
    (by
      have e : (stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ.{u} 0 ≫ stdSimplex.δ 2 :=
        (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 1) (by simp)).symm
      rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, (family_spec _).1.1,
        whiskerRight_fst_assoc, hx', comp_const])
    (by rw [← comp_whiskerRight_assoc, (family_spec _).1.2])
    (by rw [Category.assoc, (family_spec _).2, whiskerRight_fst_assoc, hσ])

variable (p τ h y) in
/-- The restriction of a triangle with first edge `h : x ⟶ x'` to its long edge. -/
noncomputable def edge₀₂ {σ : Δ[1] ⟶ S} (hσ : stdSimplex.δ 1 ≫ τ = σ) {x : X _⦋0⦌}
    (hx : stdSimplex.δ 1 ≫ h = const x) :
    (triangleSpaceOver p τ h y : SSet.{u}) ⟶
      (mappingSpaceOver p σ x y : SSet.{u}) :=
  mappingSpaceOver.lift (stdSimplex.δ 1 ▷ _ ≫ family (𝟙 _))
    (by
      have e : (stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ.{u} 1 ≫ stdSimplex.δ 2 := stdSimplex.δ_comp_δ_self
      rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, (family_spec _).1.1,
        whiskerRight_fst_assoc, hx, comp_const])
    (by
      have e : (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ.{u} 0 ≫ stdSimplex.δ 0 := stdSimplex.δ_comp_δ_self.symm
      rw [← comp_whiskerRight_assoc, e, (family_spec _).1.2])
    (by rw [Category.assoc, (family_spec _).2, whiskerRight_fst_assoc, hσ])

lemma family_comp_edge₁₂ {σ : Δ[1] ⟶ S} (hσ : stdSimplex.δ 0 ≫ τ = σ) {x' : X _⦋0⦌}
    (hx' : stdSimplex.δ 0 ≫ h = const x')
    (φ : Z ⟶ (triangleSpaceOver p τ h y : SSet.{u})) :
    mappingSpaceOver.family (φ ≫ edge₁₂ p τ h y hσ hx') = stdSimplex.δ 0 ▷ _ ≫ family φ := by
  rw [mappingSpaceOver.family_comp, edge₁₂, mappingSpaceOver.family_lift, whisker_exchange_assoc,
    ← family_comp, Category.comp_id]

lemma family_comp_edge₀₂ {σ : Δ[1] ⟶ S} (hσ : stdSimplex.δ 1 ≫ τ = σ) {x : X _⦋0⦌}
    (hx : stdSimplex.δ 1 ≫ h = const x)
    (φ : Z ⟶ (triangleSpaceOver p τ h y : SSet.{u})) :
    mappingSpaceOver.family (φ ≫ edge₀₂ p τ h y hσ hx) = stdSimplex.δ 1 ▷ _ ≫ family φ := by
  rw [mappingSpaceOver.family_comp, edge₀₂, mappingSpaceOver.family_lift, whisker_exchange_assoc,
    ← family_comp, Category.comp_id]

section lifting

/-- Pushout squares of simplicial sets are preserved by the product with a parameter space. -/
private lemma isPushout_whiskerRight {A B C D : SSet.{u}} {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D}
    {d : C ⟶ D} (sq : IsPushout a b c d) (Z : SSet.{u}) :
    IsPushout (a ▷ Z) (b ▷ Z) (c ▷ Z) (d ▷ Z) :=
  sq.map (tensorRight Z)

variable (p τ) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]

/-- Families of inner horns `Λ[2, 1]` over `τ` extend along an inner fibration to families of
triangles over `τ`, compatibly with a given extension over a simplicial subset of parameters. -/
private lemma exists_extension_horn_one [InnerFibration p] (t : Δ[2] ⊗ A ⟶ X)
    (k : (Λ[2, 1] : SSet.{u}) ⊗ B ⟶ X) (ht : t ≫ p = fst _ _ ≫ τ)
    (hk : k ≫ p = fst _ _ ≫ Λ[2, 1].ι ≫ τ) (w : Λ[2, 1].ι ▷ A ≫ t = _ ◁ i ≫ k) :
    ∃ l : Δ[2] ⊗ B ⟶ X, Λ[2, 1].ι ▷ B ≫ l = k ∧ _ ◁ i ≫ l = t ∧ l ≫ p = fst _ _ ≫ τ := by
  have hΛ : innerAnodyneExtensions (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) := fun _ _ q hq ↦
    hq _ (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  have hr := ihomOver.rlp_pre_of_pushoutObjObjι (p := p) (f := τ) fun {_ _ _} _ t ↦
    innerAnodyneExtensions_pushoutObjObjι' t hΛ p (mem_innerFibrations p)
  have := hr i (monomorphisms.infer_property i)
  have sq : CommSq (ihomOver.homEquiv.symm ⟨t, ht⟩) i (ihomOver.pre Λ[2, 1].ι)
      (ihomOver.homEquiv.symm ⟨k, hk⟩) := ⟨ihomOver.homEquiv.injective (Subtype.ext (by
    rw [ihomOver.homEquiv_comp_pre_coe, ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, w]))⟩
  refine ⟨(ihomOver.homEquiv sq.lift).val, ?_, ?_, (ihomOver.homEquiv sq.lift).property⟩
  · rw [← ihomOver.homEquiv_comp_pre_coe, sq.fac_right, Equiv.apply_symm_apply]
  · rw [← ihomOver.homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]

/-- Families of horns `Λ[2, 0]` over `τ` whose first edges are `p`-coCartesian extend to families
of triangles over `τ`, compatibly with a given extension over a simplicial subset of parameters. -/
private lemma exists_extension_horn_zero [InnerFibration p] (t : Δ[2] ⊗ A ⟶ X)
    (k : (Λ[2, 0] : SSet.{u}) ⊗ B ⟶ X) (ht : t ≫ p = fst _ _ ≫ τ)
    (hk : k ≫ p = fst _ _ ≫ Λ[2, 0].ι ≫ τ) (w : Λ[2, 0].ι ▷ A ≫ t = _ ◁ i ≫ k)
    (hc : (Edge.mk' (yonedaEquiv h)).IsCoCartesian p) (hkh : horn₂₀.ι₀₁ ▷ B ≫ k = fst _ _ ≫ h) :
    ∃ l : Δ[2] ⊗ B ⟶ X, Λ[2, 0].ι ▷ B ≫ l = k ∧ _ ◁ i ≫ l = t ∧ l ≫ p = fst _ _ ≫ τ := by
  obtain ⟨l, h₁, h₂⟩ := exists_lift_ihomOver_pre_horn_zero (m := 0) p τ i
    (ihomOver.homEquiv.symm ⟨t, ht⟩) (ihomOver.homEquiv.symm ⟨k, hk⟩)
    (ihomOver.homEquiv.injective (Subtype.ext (by
      rw [ihomOver.homEquiv_comp_pre_coe, ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, w])))
    fun z ↦ by
      refine hc.of_edge_eq ?_
      rw [ihomOver.obj₀Equiv_app_coe, Equiv.apply_symm_apply, Edge.mk'_edge, Edge.mk'_edge,
        horn.edge_two_zero_eq_ι_app]
      have e : horn₂₀.ι₀₁ ≫ CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ k = h := by
        have e' : horn₂₀.ι₀₁ ≫ CartesianMonoidalCategory.lift (𝟙 (Λ[2, 0] : SSet.{u})) (const z) =
            CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ horn₂₀.ι₀₁ ▷ B := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [reassoc_of% e', hkh, lift_fst_assoc, Category.id_comp]
      rw [← e]
      rfl
  refine ⟨(ihomOver.homEquiv l).val, ?_, ?_, (ihomOver.homEquiv l).property⟩
  · rw [← ihomOver.homEquiv_comp_pre_coe, h₂, Equiv.apply_symm_apply]
  · rw [← ihomOver.homEquiv_comp_coe, h₁, Equiv.apply_symm_apply]

end lifting

/-- **Triangles are determined by their edges `0 ⟶ 1` and `1 ⟶ 2`**: along an inner fibration, the
restriction of the triangles over `τ` with first edge `h : x ⟶ x'` to the edge `1 ⟶ 2` is a trivial
fibration `Tri(h, y)_τ ⟶ Hom_X(x', y)_{δ₀τ}`. -/
theorem rlp_edge₁₂ [InnerFibration p] {σ : Δ[1] ⟶ S} (hσ : stdSimplex.δ 0 ≫ τ = σ)
    {x' : X _⦋0⦌} (hx' : stdSimplex.δ 0 ≫ h = const x')
    (hh : h ≫ p = stdSimplex.δ 2 ≫ τ) :
    (monomorphisms SSet.{u}).rlp (edge₁₂ p τ h y hσ hx') := by
  intro A B i (_ : Mono i)
  refine ⟨fun {t b} sq ↦ ?_⟩
  -- The family over `B` of horns `Λ[2, 1]` with edges `h` and those of `b`.
  have P := isPushout_whiskerRight horn₂₁.isPushout.{u}
  have hb := mappingSpaceOver.family_spec b
  let k : (Λ[2, 1] : SSet.{u}) ⊗ B ⟶ X := (P B).desc (fst _ _ ≫ h) (mappingSpaceOver.family b)
    (by rw [whiskerRight_fst_assoc, hx', comp_const, hb.1.1])
  have hk₀₁ : horn₂₁.ι₀₁ ▷ B ≫ k = fst _ _ ≫ h := (P B).inl_desc _ _ _
  have hk₁₂ : horn₂₁.ι₁₂ ▷ B ≫ k = mappingSpaceOver.family b := (P B).inr_desc _ _ _
  obtain ⟨l, h₁, h₂, h₃⟩ := exists_extension_horn_one p τ i (family t) k (family_spec t).2
    ((P B).hom_ext
      (by rw [reassoc_of% hk₀₁, whiskerRight_fst_assoc, horn.ι_ι_assoc, hh])
      (by rw [reassoc_of% hk₁₂, whiskerRight_fst_assoc, horn.ι_ι_assoc, hb.2, hσ]))
    ((P A).hom_ext
      (by
        rw [← comp_whiskerRight_assoc, horn.ι_ι, (family_spec t).1.1,
          ← whisker_exchange_assoc, hk₀₁, whiskerLeft_fst_assoc])
      (by
        rw [← comp_whiskerRight_assoc, horn.ι_ι, ← family_comp_edge₁₂ hσ hx',
          ← whisker_exchange_assoc, hk₁₂, sq.w, mappingSpaceOver.family_comp]))
  have hl₂ : stdSimplex.δ 2 ▷ B ≫ l = fst _ _ ≫ h := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), comp_whiskerRight_assoc, h₁, hk₀₁]
  have hl₀ : stdSimplex.δ 0 ▷ B ≫ l = mappingSpaceOver.family b := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), comp_whiskerRight_assoc, h₁, hk₁₂]
  refine ⟨⟨{ l := lift l hl₂ (by rw [comp_whiskerRight_assoc, hl₀, hb.1.2]) h₃
             fac_left := hom_ext ?_
             fac_right := mappingSpaceOver.hom_ext ?_ }⟩⟩
  · rw [family_comp, family_lift, h₂]
  · rw [family_comp_edge₁₂, family_lift, hl₀]

/-- **Precomposition with a coCartesian edge**: if `h : x ⟶ x'` is `p`-coCartesian, the restriction
of the triangles over `τ` with first edge `h` to their long edge is a trivial fibration
`Tri(h, y)_τ ⟶ Hom_X(x, y)_{δ₁τ}`. -/
theorem rlp_edge₀₂ [InnerFibration p] {σ : Δ[1] ⟶ S} (hσ : stdSimplex.δ 1 ≫ τ = σ)
    {x : X _⦋0⦌} (hx : stdSimplex.δ 1 ≫ h = const x)
    (hh : h ≫ p = stdSimplex.δ 2 ≫ τ) (hc : (Edge.mk' (yonedaEquiv h)).IsCoCartesian p) :
    (monomorphisms SSet.{u}).rlp (edge₀₂ p τ h y hσ hx) := by
  intro A B i (_ : Mono i)
  refine ⟨fun {t b} sq ↦ ?_⟩
  -- The family over `B` of horns `Λ[2, 0]` with edges `h` and those of `b`.
  have P := isPushout_whiskerRight horn₂₀.isPushout.{u}
  have hb := mappingSpaceOver.family_spec b
  let k : (Λ[2, 0] : SSet.{u}) ⊗ B ⟶ X := (P B).desc (fst _ _ ≫ h) (mappingSpaceOver.family b)
    (by rw [whiskerRight_fst_assoc, hx, comp_const, hb.1.1])
  have hk₀₁ : horn₂₀.ι₀₁ ▷ B ≫ k = fst _ _ ≫ h := (P B).inl_desc _ _ _
  have hk₀₂ : horn₂₀.ι₀₂ ▷ B ≫ k = mappingSpaceOver.family b := (P B).inr_desc _ _ _
  obtain ⟨l, h₁, h₂, h₃⟩ := exists_extension_horn_zero p τ i (family t) k (family_spec t).2
    ((P B).hom_ext
      (by rw [reassoc_of% hk₀₁, whiskerRight_fst_assoc, horn.ι_ι_assoc, hh])
      (by rw [reassoc_of% hk₀₂, whiskerRight_fst_assoc, horn.ι_ι_assoc, hb.2, hσ]))
    ((P A).hom_ext
      (by
        rw [← comp_whiskerRight_assoc, horn.ι_ι, (family_spec t).1.1,
          ← whisker_exchange_assoc, hk₀₁, whiskerLeft_fst_assoc])
      (by
        rw [← comp_whiskerRight_assoc, horn.ι_ι, ← family_comp_edge₀₂ hσ hx,
          ← whisker_exchange_assoc, hk₀₂, sq.w, mappingSpaceOver.family_comp])) hc hk₀₁
  have hl₂ : stdSimplex.δ 2 ▷ B ≫ l = fst _ _ ≫ h := by
    rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), comp_whiskerRight_assoc, h₁, hk₀₁]
  have hl₁ : stdSimplex.δ 1 ▷ B ≫ l = mappingSpaceOver.family b := by
    rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), comp_whiskerRight_assoc, h₁, hk₀₂]
  have e : (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ.{u} 0 ≫ stdSimplex.δ 1 := stdSimplex.δ_comp_δ_self
  refine ⟨⟨{ l := lift l hl₂ (by rw [e, comp_whiskerRight_assoc, hl₁, hb.1.2]) h₃
             fac_left := hom_ext ?_
             fac_right := mappingSpaceOver.hom_ext ?_ }⟩⟩
  · rw [family_comp, family_lift, h₂]
  · rw [family_comp_edge₀₂, family_lift, hl₁]

end triangleSpaceOver

end SSet
