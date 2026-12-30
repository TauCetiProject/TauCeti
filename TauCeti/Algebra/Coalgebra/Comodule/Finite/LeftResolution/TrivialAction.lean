/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
public import TauCeti.CategoryTheory.Action.TrivialOn.Extension
public import TauCeti.CategoryTheory.ObjectProperty.Map
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Syzygy
import TauCeti.CategoryTheory.Action.TrivialOn.Resolution

/-!
# Trivial actions on the values of an exact functor on comodules

Let `F` be a functor from the finite projective comodules over a coalgebra to the objects of a
triangulated category `C` with an action of a monoid `G`. It is equivariantly exact if it takes each
exact sequence `0 → X → Y → Z → 0` to a distinguished triangle whose connecting morphism is also
equivariant. This is what remains of a `G`-equivariant exact functor of stable `∞`-categories on
the homotopy category of `C`. The value on an exact sequence is only required to have some
equivariant connecting morphism: no choice of these morphisms and no naturality is part of the
definition.

Let `S` be a subset of `G` whose elements act on the values of `F` with finite orders which are
invertible in the endomorphisms. This file studies the comodules `V` such that `S` acts trivially on
`F V`. They form a thick class: the class is closed under extensions, kernels and cokernels, and not
only under direct summands. It also contains `V` as soon as it contains the terms of a left
resolution of `V`, provided that `F V` has no nonzero morphisms to sufficiently high shifts of the
values of `F` on the kernels in the resolution. The resolution can be infinite, and it is not
assumed that `F` commutes with a colimit of its truncations.

## Main definitions

* `TauCeti.FGComoduleCat.IsEquivariantlyExact`: equivariantly exact functors.

## Main results

* `TauCeti.FGComoduleCat.isEquivariantlyExact_comp_singleFunctor`: an exact functor to the objects
  with an action in an abelian category is equivariantly exact as a functor to the derived category.
* `TauCeti.FGComoduleCat.IsEquivariantlyExact.isLinearlySplitThick_trivialOnSet`: the thick class.
* `TauCeti.FGComoduleCat.IsEquivariantlyExact.trivialOnSet_of_isLeftResolution`: the criterion for
  left resolutions.
* `TauCeti.FGComoduleCat.IsEquivariantlyExact.trivialOnSet_of_isLeftResolution_of_isLE`: the same,
  where the condition on morphisms is replaced by a uniform bound for a t-structure.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated

namespace TauCeti.FGComoduleCat

universe u v w v'

variable {R : Type u} [CommRing R] {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [Monoid G]

/-- A functor `F` from finite projective comodules to objects of a triangulated category with an
action of `G` is **equivariantly exact** if for each exact sequence `0 → X → Y → Z → 0` of comodules
there is an equivariant morphism `F Z ⟶ (F X)⟦1⟧` which completes `F X ⟶ F Y ⟶ F Z` to a
distinguished triangle. All these exact sequences split as sequences of modules. -/
def IsEquivariantlyExact (F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G) : Prop :=
  ∀ ⦃X Y Z : (isProjective.{u, v, w} R D).FullSubcategory⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
    IsLinearlySplitExact f.hom g.hom →
      ∃ δ : F.obj Z ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (F.obj X),
        Triangle.mk (F.map f).hom (F.map g).hom δ.hom ∈ distTriang C

/-- The definition of `IsEquivariantlyExact`. -/
theorem isEquivariantlyExact_iff
    {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G} :
    IsEquivariantlyExact F ↔
      ∀ ⦃X Y Z : (isProjective.{u, v, w} R D).FullSubcategory⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
        IsLinearlySplitExact f.hom g.hom →
          ∃ δ : F.obj Z ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (F.obj X),
            Triangle.mk (F.map f).hom (F.map g).hom δ.hom ∈ distTriang C :=
  Iff.rfl

/-- **Exact functors to abelian categories.** Let `F` be a functor to the objects of an abelian
category with an action of `G`, which takes exact sequences of finite projective comodules to short
exact sequences. Then its composite with the inclusion into the derived category is equivariantly
exact. -/
theorem isEquivariantlyExact_comp_singleFunctor {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory E] (F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action E G)
    (hF : ∀ ⦃X Y Z : (isProjective.{u, v, w} R D).FullSubcategory⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
      IsLinearlySplitExact f.hom g.hom → ∃ h : (F.map f).hom ≫ (F.map g).hom = 0,
        (ShortComplex.mk _ _ h).ShortExact) :
    IsEquivariantlyExact (F ⋙ (DerivedCategory.singleFunctor E 0).mapAction G) := by
  intro X Y Z f g hfg
  obtain ⟨h, hS⟩ := hF f g hfg
  refine ⟨⟨hS.singleδ, fun a ↦ ?_⟩, hS.singleTriangle_distinguished⟩
  -- The connecting morphism is natural in the exact sequence, and `a` acts on the sequence.
  let ρ : ShortComplex.mk _ _ h ⟶ ShortComplex.mk _ _ h :=
    { τ₁ := ((F.obj X).ρ a).asHom
      τ₂ := ((F.obj Y).ρ a).asHom
      τ₃ := ((F.obj Z).ρ a).asHom
      comm₁₂ := (F.map f).comm a
      comm₂₃ := (F.map g).comm a }
  have h₃ : (DerivedCategory.singleFunctor E 0).map ((F.obj Z).ρ a).asHom ≫ hS.singleδ =
      hS.singleδ ≫ ((DerivedCategory.singleFunctor E 0).map ((F.obj X).ρ a).asHom)⟦(1 : ℤ)⟧' :=
    (ShortComplex.ShortExact.singleTriangle.map hS hS ρ).comm₃.symm
  exact (congrArg (· ≫ hS.singleδ) (Functor.mapAction_obj_ρ_apply_asHom ..)).trans <|
    h₃.trans <| congrArg (hS.singleδ ≫ ·) <| Eq.symm <|
      (Functor.mapAction_obj_ρ_apply_asHom ..).trans <|
        congrArg (shiftFunctor _ (1 : ℤ)).map (Functor.mapAction_obj_ρ_apply_asHom ..)

/-- Corestriction along a morphism of coalgebras, followed by an equivariantly exact functor, is
equivariantly exact. -/
theorem IsEquivariantlyExact.corestrict {D' : Type v'} [AddCommMonoid D'] [Module R D']
    [Coalgebra R D'] {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G}
    (hF : IsEquivariantlyExact F) (φ : D' →ₗc[R] D) :
    IsEquivariantlyExact (φ.corestrictProjective ⋙ F) :=
  fun _ _ _ f g h ↦
    hF (φ.corestrictProjective.map f) (φ.corestrictProjective.map g) (h.corestrict φ)

variable {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G} {S : Set G}

/-- **The class of the comodules with trivial action is thick.** Let `F` be equivariantly exact, and
let each element of `S` act on each value of `F` with a finite order dividing an integer which is
invertible in the endomorphisms. The finite projective comodules `V` such that `S` acts trivially on
`F V` form a thick class. -/
theorem IsEquivariantlyExact.isLinearlySplitThick_trivialOnSet (hF : IsEquivariantlyExact F)
    (hfin : ∀ V, ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (F.obj V).V) ∧ (F.obj V).ρ g ^ n = 1) :
    (((Action.trivialOnSet C S).inverseImage F).map (isProjective R D).ι).IsLinearlySplitThick where
  prop_of_extension {X Y Z f g} h hX hZ := by
    rw [ObjectProperty.prop_map_ι_iff] at hX hZ ⊢
    obtain ⟨hX, hX'⟩ := hX
    obtain ⟨hZ, hZ'⟩ := hZ
    have hY := ObjectProperty.IsLinearlySplitThick.prop_of_extension h hX hZ
    obtain ⟨δ, hT⟩ := hF (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩)
      (ObjectProperty.homMk f) (ObjectProperty.homMk g) h
    exact ⟨hY, Action.trivialOnSet_of_distTriang _ _ hT (hfin _) hX' hZ'⟩
  prop_of_kernel {X Y Z f g} h hY hZ := by
    rw [ObjectProperty.prop_map_ι_iff] at hY hZ ⊢
    obtain ⟨hY, hY'⟩ := hY
    obtain ⟨hZ, hZ'⟩ := hZ
    have hX := ObjectProperty.IsLinearlySplitThick.prop_of_kernel h hY hZ
    obtain ⟨δ, hT⟩ := hF (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩)
      (ObjectProperty.homMk f) (ObjectProperty.homMk g) h
    exact ⟨hX, Action.trivialOnSet_of_distTriang_left _ _ δ hT (hfin _) hY' hZ'⟩
  prop_of_cokernel {X Y Z f g} h hX hY := by
    rw [ObjectProperty.prop_map_ι_iff] at hX hY ⊢
    obtain ⟨hX, hX'⟩ := hX
    obtain ⟨hY, hY'⟩ := hY
    have hZ := ObjectProperty.IsLinearlySplitThick.prop_of_cokernel h hX hY
    obtain ⟨δ, hT⟩ := hF (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩)
      (ObjectProperty.homMk f) (ObjectProperty.homMk g) h
    exact ⟨hZ, Action.trivialOnSet_of_distTriang_right _ _ δ hT (hfin _) hX' hY'⟩

/-- **Left resolutions.** Let `F` be equivariantly exact, and let `K` be a left resolution of a
finite projective comodule `V`, such that `S` acts trivially on the values of `F` on the terms of
`K`. Suppose that each element of `S` acts on `F V` with a finite order dividing an integer which is
invertible in the endomorphisms. Suppose also that for some `n` there are no nonzero morphisms from
`F V` to `(F Z)⟦n + 1⟧`, for all finite projective subcomodules `Z` of `K.X n`. Then `S` acts
trivially on `F V`. -/
theorem IsEquivariantlyExact.trivialOnSet_of_isLeftResolution (hF : IsEquivariantlyExact F)
    {V : (isProjective.{u, v, w} R D).FullSubcategory}
    {K : ChainComplex (FGComoduleCat.{u, v, w} R D) ℕ} {ε : K.X 0 ⟶ V.obj}
    (h : IsLeftResolution ε)
    (hK : ∀ n, ((Action.trivialOnSet C S).inverseImage F).map (isProjective R D).ι (K.X n))
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (F.obj V).V) ∧ (F.obj V).ρ g ^ n = 1)
    (hconv : ∃ n : ℕ, ∀ (Z : (isProjective.{u, v, w} R D).FullSubcategory) (i : Z.obj ⟶ K.X n),
      Function.Injective i → ∀ f : (F.obj V).V ⟶ (F.obj Z).V⟦((n + 1 : ℕ) : ℤ)⟧, f = 0) :
    Action.trivialOnSet C S (F.obj V) := by
  choose hKp hKt using fun n ↦ ObjectProperty.prop_map_ι_iff.mp (hK n)
  obtain ⟨Z, i, p, hZ, -, h₀, h₁⟩ := h.exists_syzygies hKp V.property
  obtain ⟨n, hn⟩ := hconv
  have hi : Function.Injective (i n) := match n with
    | 0 => h₀.injective
    | n + 1 => (h₁ n).injective
  -- The objects `V`, `Z 0`, `Z 1`, ..., with the triangles of the sequences `Z 0 → K₀ → V` and
  -- `Z (n + 1) → K (n + 1) → Z n`.
  let M : ℕ → Action C G := fun
    | 0 => F.obj V
    | n + 1 => F.obj ⟨Z n, hZ n⟩
  have hT (n : ℕ) : ∃ (j : (M (n + 1)).V ⟶ (F.obj ⟨K.X n, hKp n⟩).V)
      (q : F.obj ⟨K.X n, hKp n⟩ ⟶ M n)
      (δ : M n ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (M (n + 1))),
        Triangle.mk j q.hom δ.hom ∈ distTriang C := match n with
    | 0 => ⟨_, _, hF (X := ⟨Z 0, hZ 0⟩) (Y := ⟨K.X 0, hKp 0⟩) (ObjectProperty.homMk (i 0))
        (ObjectProperty.homMk ε) h₀⟩
    | n + 1 => ⟨_, _, hF (X := ⟨Z (n + 1), hZ (n + 1)⟩) (Y := ⟨K.X (n + 1), hKp (n + 1)⟩)
        (Z := ⟨Z n, hZ n⟩) (ObjectProperty.homMk (i (n + 1))) (ObjectProperty.homMk (p n)) (h₁ n)⟩
  choose j q δ hT using hT
  exact Action.trivialOnSet_of_resolution (M := M) q δ hT hKt hfin
    ⟨n + 1, hn ⟨Z n, hZ n⟩ (i n) hi⟩

/-- **Left resolutions with bounded values.** In `trivialOnSet_of_isLeftResolution`, the condition
on morphisms holds if, for a t-structure, the values of `F` on the finite projective subcomodules of
the terms of `K` are in degrees at most `a`, and there are no nonzero morphisms from `F V` to
objects in degrees at most `b`, for some integers `a` and `b`. -/
theorem IsEquivariantlyExact.trivialOnSet_of_isLeftResolution_of_isLE (hF : IsEquivariantlyExact F)
    {V : (isProjective.{u, v, w} R D).FullSubcategory}
    {K : ChainComplex (FGComoduleCat.{u, v, w} R D) ℕ} {ε : K.X 0 ⟶ V.obj}
    (h : IsLeftResolution ε)
    (hK : ∀ n, ((Action.trivialOnSet C S).inverseImage F).map (isProjective R D).ι (K.X n))
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (F.obj V).V) ∧ (F.obj V).ρ g ^ n = 1)
    (t : Triangulated.TStructure C) (a b : ℤ)
    (ha : ∀ (n : ℕ) (Z : (isProjective.{u, v, w} R D).FullSubcategory) (i : Z.obj ⟶ K.X n),
      Function.Injective i → t.IsLE (F.obj Z).V a)
    (hb : ∀ Y, t.IsLE Y b → ∀ f : (F.obj V).V ⟶ Y, f = 0) :
    Action.trivialOnSet C S (F.obj V) := by
  refine hF.trivialOnSet_of_isLeftResolution h hK hfin ⟨(a - b).toNat, fun Z i hi ↦ hb _ ?_⟩
  have := ha _ Z i hi
  have := t.isLE_shift (F.obj Z).V a ((a - b).toNat + 1 : ℕ) (a - ((a - b).toNat + 1 : ℕ))
  exact t.isLE_of_le _ (a - ((a - b).toNat + 1 : ℕ)) b

end TauCeti.FGComoduleCat
