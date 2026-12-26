/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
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
/-- On a `K`-point `x` of `G`, the translate `x ↦ c * f x` of `f` by a `K`-point `c` of `H` is
`c * f x`. -/
private theorem comp_mul_eq (c : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H)
    (x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) :
    x ≫ ((toUnit G ≫ c) * f) = c * (x ≫ f) := by
  simp only [MonObj.comp_mul, ← Category.assoc, toUnit_unique (x ≫ toUnit G) (𝟙 _),
    Category.id_comp]

/-- Two translates of the open image of `f` by `K`-points of `H` which meet are equal. -/
private theorem range_mul_eq_of_nonempty_inter (hf : IsOpen (Set.range f.left))
    {a b : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H}
    (hab : (Set.range ((toUnit G ≫ a) * f).left ∩
      Set.range ((toUnit G ≫ b) * f).left).Nonempty) :
    Set.range ((toUnit G ≫ a) * f).left = Set.range ((toUnit G ≫ b) * f).left := by
  -- A `K`-point of `H` in the image of a translate is the image of a `K`-point of `G`.
  have hlift (c) (z : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H)
      (hz : z.left (IsLocalRing.closedPoint K) ∈ Set.range ((toUnit G ≫ c) * f).left) :
      ∃ x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G, x ≫ ((toUnit G ≫ c) * f) = z := by
    have : LocallyOfFiniteType ((toUnit G ≫ c) * f).left := by
      have : LocallyOfFiniteType (((toUnit G ≫ c) * f).left ≫ H.hom) := by
        rw [Over.w]; infer_instance
      exact locallyOfFiniteType_of_comp _ H.hom
    obtain ⟨q, hq⟩ := (((toUnit G ≫ c) * f).left.exists_comp_eq_iff_mem_range z.left).2 hz
    refine ⟨Over.homMk q ?_, Over.OverMorphism.ext hq⟩
    rw [← Over.w ((toUnit G ≫ c) * f), reassoc_of% hq, Over.w z]
  -- The meeting translates share a `K`-point `z`, which is `a * f x = b * f y`.
  obtain ⟨z, hz, hza, hzb⟩ := ((isOpen_range_mul f hf a).inter
    (isOpen_range_mul f hf b)).isLocallyClosed.exists_rationalPoint_mem H.hom hab
  obtain ⟨x, hx⟩ := hlift a (Over.homMk z hz) hza
  obtain ⟨y, hy⟩ := hlift b (Over.homMk z hz) hzb
  have hxy : a * (x ≫ f) = b * (y ≫ f) := by rw [← comp_mul_eq, ← comp_mul_eq, hx, hy]
  -- So `a = b * f c` for `c = y * x⁻¹`, and `x ↦ a * f x` is `x ↦ b * f (c * x)`.
  have hc : (toUnit G ≫ a) * f = (leftTranslation (y * x⁻¹)).hom ≫ ((toUnit G ≫ b) * f) := by
    have ha : a = b * ((y * x⁻¹) ≫ f) := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, ← _root_.mul_assoc, ← hxy, mul_inv_cancel_right]
    simp only [ha, MonObj.comp_mul, ← Category.assoc,
      toUnit_unique ((leftTranslation (y * x⁻¹)).hom ≫ toUnit G) (toUnit G),
      leftTranslation_hom_comp, comp_leftTranslation_hom, _root_.mul_assoc]
  have hsurj : Function.Surjective (leftTranslation (y * x⁻¹)).hom.left :=
    ((Over.forget _).mapIso (leftTranslation (y * x⁻¹))).hom.surjective
  simp only [hc, Over.comp_left, Scheme.Hom.comp_base, TopCat.hom_comp,
    ContinuousMap.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]

/-- **A homomorphism with open image onto a connected group scheme is surjective.** Let
`f : G ⟶ H` be a homomorphism of group schemes locally of finite type over an algebraically closed
field `K`, with `H` connected. If the image of `f` is open, for instance if `f` is flat and locally
of finite presentation, then `f` is surjective. -/
theorem surjective_of_isOpen_range [ConnectedSpace H.left] (hf : IsOpen (Set.range f.left)) :
    Surjective f.left := by
  -- The translates of the image of `f` by the `K`-points `a` of `H`.
  let T (a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H) : Set H.left :=
    Set.range ((toUnit G ≫ a) * f).left
  have hT_one : T 1 = Set.range f.left := by
    simp only [T, MonObj.comp_one, _root_.one_mul]
  -- Every `K`-point `a` of `H` lies in the translate by `a`, as the image of the identity.
  have hT_mem (a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H) :
      a.left (IsLocalRing.closedPoint K) ∈ T a := by
    have h : (1 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) ≫ ((toUnit G ≫ a) * f) = a := by
      rw [comp_mul_eq, MonObj.one_comp, _root_.mul_one]
    exact ⟨_, congrArg (fun g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H ↦
      g.left (IsLocalRing.closedPoint K)) h⟩
  -- The translates disjoint from the image `T 1` of `f` cover its complement, since every
  -- nonempty closed subset of `H` contains a `K`-point. So `T 1` is clopen.
  let W : Set H.left := ⋃ (a) (_ : Disjoint (T a) (T 1)), T a
  have hW_open : IsOpen W :=
    isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ isOpen_range_mul f hf a
  have hdisj : Disjoint (T 1) W := Set.disjoint_iUnion₂_right.2 fun _ h ↦ h.symm
  have hcover : T 1 ∪ W = Set.univ := by
    by_contra hne
    obtain ⟨z, hz, hzC⟩ := ((isOpen_range_mul f hf 1).union hW_open).isClosed_compl
      |>.isLocallyClosed.exists_rationalPoint_mem H.hom (Set.nonempty_compl.2 hne)
    let a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H := Over.homMk z hz
    refine hzC (?_ : a.left (IsLocalRing.closedPoint K) ∈ T 1 ∪ W)
    by_cases ha : Disjoint (T a) (T 1)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨a, ha, hT_mem a⟩)
    · have h : T a = T 1 :=
        range_mul_eq_of_nonempty_inter f hf (Set.not_disjoint_iff_nonempty_inter.1 ha)
      exact Or.inl (h ▸ hT_mem a)
  have hcompl : (T 1)ᶜ = W := by
    ext z
    exact ⟨fun h ↦ ((Set.eq_univ_iff_forall.1 hcover) z).resolve_left h,
      fun h h1 ↦ Set.disjoint_left.1 hdisj h1 h⟩
  have hclopen : IsClopen (T 1) :=
    ⟨isOpen_compl_iff.1 (hcompl ▸ hW_open), isOpen_range_mul f hf 1⟩
  refine ⟨?_⟩
  rw [← Set.range_eq_univ, ← hT_one]
  exact hclopen.eq_univ ⟨_, hT_mem 1⟩

end Translate

end TauCeti.GroupScheme
