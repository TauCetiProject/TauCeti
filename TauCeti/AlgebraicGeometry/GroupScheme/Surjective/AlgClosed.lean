/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Homomorphisms with open image onto connected group schemes over an algebraically closed field

Let `K` be an algebraically closed field and `f : G ⟶ H` a homomorphism of group schemes locally
of finite type over `K`. If the image of `f` is open and `H` is connected, then `f` is
surjective.

The image `U` of `f` is open, and so are its translates `a · U` by the `K`-points `a` of `H`. Two
translates which meet are equal: they share a `K`-point, which lifts to `K`-points of `G` through
the two translates of `f` since `K` is algebraically closed, so that `a` and `b` differ by a
`K`-point of the image of `f`. Every `K`-point `a` of `H` lies in its translate `a · U`, and every
nonempty closed subset of `H` contains a `K`-point, so the translates cover `H`. Thus `U` and the
union of the translates disjoint from `U` are complementary open sets, and `U`, which contains the
identity, is all of `H` by connectedness.

This is the topological half of Lang's theorem: the Lang map of a commutative group scheme over a
finite field is étale, hence open, and so is its base change to an algebraic closure, which is
therefore surjective when the group scheme is geometrically connected.

## Main results

* `TauCeti.GroupScheme.surjective_inv_mul_of_isOpen_range`: if the orbit maps
  `x ↦ (f₁ x)⁻¹ * a * f₂ x` of two homomorphisms have open images in a connected group scheme,
  then `x ↦ (f₁ x)⁻¹ * f₂ x` is surjective.
* `TauCeti.GroupScheme.surjective_of_isOpen_range`: a homomorphism with open image of group
  schemes locally of finite type over an algebraically closed field, onto a connected group
  scheme, is surjective.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Proposition 1.34 (open
  subgroups of algebraic groups are closed) and the proof of Theorem 16.1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

section Translate

variable {G H : Over (Spec (CommRingCat.of K))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (f : G ⟶ H) [IsMonHom f]

omit [IsAlgClosed K] [GrpObj G] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
  [IsMonHom f] in
/-- The image of `f` translated by a `K`-point `a` of `H`, the image of `x ↦ a * f x`, is open if
the image of `f` is. -/
private theorem isOpen_range_mul (hf : IsOpen (Set.range f.left))
    (a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H) :
    IsOpen (Set.range ((toUnit G ≫ a) * f).left) := by
  have h : Set.range ((toUnit G ≫ a) * f).left =
      (leftTranslation a).hom.left '' Set.range f.left := by
    simp only [← comp_leftTranslation_hom, Over.comp_left, Scheme.Hom.comp_base,
      TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp]
  rw [h]
  exact (leftTranslation a).hom.left.isOpenMap _ hf

omit [IsAlgClosed K] [GrpObj G] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
  [IsMonHom f] in
/-- On a `K`-point `x` of `G`, the orbit map `x ↦ (f₁ x)⁻¹ * a * f₂ x`. -/
private theorem comp_inv_mul_mul (f₁ f₂ : G ⟶ H)
    (a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H)
    (x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) :
    x ≫ (f₁⁻¹ * (toUnit G ≫ a) * f₂) = (x ≫ f₁)⁻¹ * a * (x ≫ f₂) := by
  simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
    toUnit_unique (x ≫ toUnit G) (𝟙 _), Category.id_comp]

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] in
/-- The orbit of a point of the orbit of `a` is contained in, and equal to, the orbit of `a`. -/
private theorem range_inv_mul_mul_comp (f₁ f₂ : G ⟶ H) [IsMonHom f₁] [IsMonHom f₂]
    (a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H)
    (c : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) :
    Set.range (f₁⁻¹ * (toUnit G ≫ c ≫ (f₁⁻¹ * (toUnit G ≫ a) * f₂)) * f₂).left =
      Set.range (f₁⁻¹ * (toUnit G ≫ a) * f₂).left := by
  have hf (f : G ⟶ H) [IsMonHom f] :
      (leftTranslation c).hom ≫ f = (toUnit G ≫ c ≫ f) * f := by
    rw [leftTranslation_hom_comp, comp_leftTranslation_hom]
  have h : f₁⁻¹ * (toUnit G ≫ c ≫ (f₁⁻¹ * (toUnit G ≫ a) * f₂)) * f₂ =
      (leftTranslation c).hom ≫ (f₁⁻¹ * (toUnit G ≫ a) * f₂) := by
    rw [comp_inv_mul_mul]
    simp only [MonObj.comp_mul, GrpObj.comp_inv, hf, mul_inv_rev, _root_.mul_assoc,
      ← Category.assoc, toUnit_unique ((leftTranslation c).hom ≫ toUnit G) (toUnit G)]
  have hsurj : Function.Surjective (leftTranslation c).hom.left :=
    ((Over.forget _).mapIso (leftTranslation c)).hom.surjective
  simp only [h, Over.comp_left, Scheme.Hom.comp_base, TopCat.hom_comp,
    ContinuousMap.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]

/-- **Open orbits fill a connected group scheme.** Let `f₁ f₂ : G ⟶ H` be homomorphisms of group
schemes locally of finite type over an algebraically closed field `K`, with `H` connected. If for
every `K`-point `a` of `H` the image of the orbit map `x ↦ (f₁ x)⁻¹ * a * f₂ x` is open, then the
map `x ↦ (f₁ x)⁻¹ * f₂ x` is surjective. -/
theorem surjective_inv_mul_of_isOpen_range (f₁ f₂ : G ⟶ H) [IsMonHom f₁] [IsMonHom f₂]
    [ConnectedSpace H.left]
    (hf : ∀ a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H,
      IsOpen (Set.range (f₁⁻¹ * (toUnit G ≫ a) * f₂).left)) :
    Surjective (f₁⁻¹ * f₂).left := by
  let T (a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H) : Set H.left :=
    Set.range (f₁⁻¹ * (toUnit G ≫ a) * f₂).left
  have hT_one : T 1 = Set.range (f₁⁻¹ * f₂).left := by
    simp only [T, MonObj.comp_one, _root_.mul_one]
  -- Every `K`-point `a` of `H` lies in the orbit of `a`, as the image of the identity.
  have hT_mem (a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H) :
      a.left (IsLocalRing.closedPoint K) ∈ T a := by
    have h : (1 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) ≫
        (f₁⁻¹ * (toUnit G ≫ a) * f₂) = a := by
      simp only [comp_inv_mul_mul, MonObj.one_comp, inv_one, _root_.one_mul, _root_.mul_one]
    exact ⟨_, congrArg (fun g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H ↦
      g.left (IsLocalRing.closedPoint K)) h⟩
  -- A `K`-point of an orbit has the same orbit.
  have hT_eq (a z : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H)
      (hz : z.left (IsLocalRing.closedPoint K) ∈ T a) : T z = T a := by
    let M := f₁⁻¹ * (toUnit G ≫ a) * f₂
    have : LocallyOfFiniteType M.left := by
      have : LocallyOfFiniteType (M.left ≫ H.hom) := by
        rw [Over.w]; infer_instance
      exact locallyOfFiniteType_of_comp _ H.hom
    obtain ⟨q, hq⟩ := (M.left.exists_comp_eq_iff_mem_range z.left).2 hz
    let x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G := Over.homMk q (by
      rw [← Over.w M, reassoc_of% hq, Over.w z])
    have hx : x ≫ M = z := Over.OverMorphism.ext hq
    rw [← hx]
    exact range_inv_mul_mul_comp f₁ f₂ a x
  have heq (a b : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H) (hab : (T a ∩ T b).Nonempty) :
      T a = T b := by
    obtain ⟨z, hz, hza, hzb⟩ := ((hf a).inter (hf b)).isLocallyClosed.exists_rationalPoint_mem
      H.hom hab
    exact (hT_eq a (Over.homMk z hz) hza).symm.trans (hT_eq b (Over.homMk z hz) hzb)
  -- The orbits disjoint from `T 1` cover its complement, since every nonempty closed subset of
  -- `H` contains a `K`-point. So `T 1` is clopen.
  let W : Set H.left := ⋃ (a) (_ : Disjoint (T a) (T 1)), T a
  have hW_open : IsOpen W := isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ hf a
  have hdisj : Disjoint (T 1) W := Set.disjoint_iUnion₂_right.2 fun _ h ↦ h.symm
  have hcover : T 1 ∪ W = Set.univ := by
    by_contra hne
    obtain ⟨z, hz, hzC⟩ := ((hf 1).union hW_open).isClosed_compl
      |>.isLocallyClosed.exists_rationalPoint_mem H.hom (Set.nonempty_compl.2 hne)
    let a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H := Over.homMk z hz
    refine hzC (?_ : a.left (IsLocalRing.closedPoint K) ∈ T 1 ∪ W)
    by_cases ha : Disjoint (T a) (T 1)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨a, ha, hT_mem a⟩)
    · have h : T a = T 1 := heq a 1 (Set.not_disjoint_iff_nonempty_inter.1 ha)
      exact Or.inl (h ▸ hT_mem a)
  have hcompl : (T 1)ᶜ = W := by
    ext z
    exact ⟨fun h ↦ ((Set.eq_univ_iff_forall.1 hcover) z).resolve_left h,
      fun h h1 ↦ Set.disjoint_left.1 hdisj h1 h⟩
  have hclopen : IsClopen (T 1) := ⟨isOpen_compl_iff.1 (hcompl ▸ hW_open), hf 1⟩
  refine ⟨?_⟩
  rw [← Set.range_eq_univ, ← hT_one]
  exact hclopen.eq_univ ⟨_, hT_mem 1⟩

/-- **A homomorphism with open image onto a connected group scheme is surjective.** Let
`f : G ⟶ H` be a homomorphism of group schemes locally of finite type over an algebraically closed
field `K`, with `H` connected. If the image of `f` is open, for instance if `f` is flat and locally
of finite presentation, then `f` is surjective. -/
theorem surjective_of_isOpen_range [ConnectedSpace H.left] (hf : IsOpen (Set.range f.left)) :
    Surjective f.left := by
  have : IsMonHom (1 : G ⟶ H) := by
    rw [Hom.one_def]
    infer_instance
  have h := surjective_inv_mul_of_isOpen_range (1 : G ⟶ H) f fun a ↦ by
    rw [inv_one, _root_.one_mul]
    exact isOpen_range_mul f hf a
  rwa [inv_one, _root_.one_mul] at h

end Translate

end TauCeti.GroupScheme
