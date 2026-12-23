/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Composition
public import TauCeti.CategoryTheory.Monoidal.Mono
import TauCeti.CategoryTheory.Monoidal.Epi
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Mapping spaces and relative functors with a fixed restriction

For maps `i : A ⟶ X` and `a : A ⟶ K`, `SSet.fixedRestriction i a` is the fibre at `a` of the
restriction map `Fun(X, K) ⟶ Fun(A, K)`. A map `P ⟶ fixedRestriction i a` is a map `X ⊗ P ⟶ K`
whose restriction to `A ⊗ P` is constant at `a` (`SSet.fixedRestriction.homEquiv`), and a vertex
is a map `X ⟶ K` restricting to `a` (`SSet.fixedRestriction.obj₀Equiv`). The construction is
contravariantly functorial for commutative squares (`SSet.fixedRestriction.precomp`), and a pushout
square induces an isomorphism (`SSet.fixedRestriction.isIso_precomp_of_isPushout`). It is a
quasicategory or a Kan complex whenever `K` is. The remainder of this file treats the analogous
construction over a base.

For maps `p : X ⟶ B`, `q : Y ⟶ B`, a map `i : A ⟶ X`, and a map
`a : A ⟶ Y` over `B`, `SSet.ihomOver.fixedRestriction i a` is the fibre of relative
restriction at `a`. A family parametrized by `Z` is a map `X ⊗ Z ⟶ Y` over `B` whose
restriction to `A ⊗ Z` is the constant family at `a`.

When `i` is a monomorphism and `q` is an inner fibration this fibre is a quasicategory.
Its simplex, vertex and family APIs express the prescribed restriction without unfolding
the fibre. Restriction along the identity leaves a terminal simplicial set, and fibre
evaluation of its unique family is constant at the induced map of fibres.

Relative functors with prescribed restrictions compose: if the restriction of a family of
relative functors `X ⟶ Y` along `i` is `a`, and the restriction of a family `Y ⟶ Z` along `a`
is `b`, then the restriction of their composite along `i` is `b`
(`SSet.ihomOver.fixedRestriction.comp`). With the identities
`SSet.ihomOver.fixedRestriction.id`, whose restriction along `i` is `i`, this composition is unital
and associative, restricting the composition of `SSet.ihomOver`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.7.

The restriction fibration uses Mathlib's `SSet.innerFibration_pullbackObjObjπ`, by Jack McKoen
and Joël Riou, through `SSet.ihomOver.innerFibration_pre`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial

namespace SSet

variable {A A' X X' K : SSet.{u}}

/-- The mapping space of maps from `X` into `K` whose restriction along `i` is `a`.
A parameterized family has constant restriction along `i`. The analogue for maps over a base is
`SSet.ihomOver.fixedRestriction`. -/
noncomputable def fixedRestriction (i : A ⟶ X) (a : A ⟶ K) : ((ihom X).obj K).Subcomplex :=
  fiber ((pre i).app K) ((ihomObj₀Equiv A K).symm a)

/-- The mapping space with prescribed restriction is the fibre of the restriction map at `a`. -/
lemma fixedRestriction_eq_fiber (i : A ⟶ X) (a : A ⟶ K) :
    fixedRestriction i a = fiber ((pre i).app K) ((ihomObj₀Equiv A K).symm a) :=
  (rfl)

/-- A family of maps has the prescribed restriction exactly when its uncurried map is
constant along the boundary in the parameter direction. -/
lemma range_le_fixedRestriction_iff (i : A ⟶ X) (a : A ⟶ K) {P : SSet.{u}}
    (v : P ⟶ (ihom X).obj K) :
    Subcomplex.range v ≤ fixedRestriction i a ↔ i ▷ P ≫ uncurry v = fst A P ≫ a := by
  rw [fixedRestriction_eq_fiber, range_le_fiber_iff, const_ihomObj₀Equiv_symm, eq_curry_iff,
    uncurry_pre_app]

/-- A simplex of the mapping space has the prescribed restriction exactly when its corresponding
family on `X ⊗ Δ[n]` restricts to the constant family at `a` on `A ⊗ Δ[n]`. -/
@[simp low]
lemma mem_fixedRestriction_obj_iff (i : A ⟶ X) (a : A ⟶ K) {n : ℕ}
    (σ : ((ihom X).obj K) _⦋n⦌) :
    σ ∈ (fixedRestriction i a).obj (op ⦋n⦌) ↔
      i ▷ Δ[n] ≫ ihomObjEquiv X K σ = fst A Δ[n] ≫ a := by
  rw [ihomObjEquiv_apply, ← range_le_fixedRestriction_iff, Subcomplex.range_eq_ofSimplex,
    Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff]

/-- A vertex of the mapping space has the prescribed restriction exactly when its corresponding
map `X ⟶ K` extends `a`. -/
@[simp]
lemma mem_fixedRestriction_obj_zero_iff (i : A ⟶ X) (a : A ⟶ K) (v : ((ihom X).obj K) _⦋0⦌) :
    v ∈ (fixedRestriction i a).obj (op ⦋0⦌) ↔ i ≫ ihomObj₀Equiv X K v = a := by
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv X K).symm.surjective v
  rw [fixedRestriction_eq_fiber, mem_fiber_iff, pre_app_app_ihomObj₀Equiv_symm,
    Equiv.apply_symm_apply, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply,
    EmbeddingLike.apply_eq_iff_eq]

/-- Precomposing the prescribed restriction with an epimorphism does not change the mapping
space. -/
lemma fixedRestriction_epi_comp (p : A' ⟶ A) [Epi p] (i : A ⟶ X) (a : A ⟶ K) :
    fixedRestriction (p ≫ i) (p ≫ a) = fixedRestriction i a := by
  ext ⟨⟨n⟩⟩ σ
  exact (mem_fixedRestriction_obj_iff _ _ σ).trans (Iff.trans (by
    rw [comp_whiskerRight, Category.assoc, ← whiskerRight_fst_assoc, cancel_epi])
    (mem_fixedRestriction_obj_iff _ _ σ).symm)

namespace fixedRestriction

/-- The restriction along `i` of the universal family with prescribed restriction is constant
at `a`. -/
@[reassoc (attr := simp)]
lemma ι_comp_pre (i : A ⟶ X) (a : A ⟶ K) :
    (fixedRestriction i a).ι ≫ (pre i).app K = const ((ihomObj₀Equiv A K).symm a) := by
  rw [fixedRestriction_eq_fiber]
  exact fiber.ι_comp _ _

/-- Maps into the mapping space with prescribed restriction are the families of maps whose
restriction along `i` is constant at `a`. -/
noncomputable def homEquiv (i : A ⟶ X) (a : A ⟶ K) {P : SSet.{u}} :
    (P ⟶ fixedRestriction i a) ≃ {φ : X ⊗ P ⟶ K // i ▷ P ≫ φ = fst A P ≫ a} where
  toFun v := ⟨uncurry (v ≫ (fixedRestriction i a).ι),
    (range_le_fixedRestriction_iff i a _).1 (by
      rintro n _ ⟨z, rfl⟩
      exact (v.app n z).property)⟩
  invFun φ := Subcomplex.lift (curry φ.val)
    ((range_le_fixedRestriction_iff i a _).2 (by rw [uncurry_curry, φ.property]))
  left_inv v := by
    rw [← cancel_mono (fixedRestriction i a).ι, Subcomplex.lift_ι, curry_uncurry]
  right_inv φ := Subtype.ext (by simp only [Subcomplex.lift_ι, uncurry_curry])

/-- The family classified by a map is its underlying uncurried map. -/
lemma homEquiv_apply_coe (i : A ⟶ X) (a : A ⟶ K) {P : SSet.{u}} (v : P ⟶ fixedRestriction i a) :
    (homEquiv i a v).val = uncurry (v ≫ (fixedRestriction i a).ι) :=
  (rfl)

/-- Forgetting the prescribed restriction of the map classifying a family gives the curried
family. -/
@[reassoc (attr := simp)]
lemma homEquiv_symm_apply_ι (i : A ⟶ X) (a : A ⟶ K) {P : SSet.{u}}
    (φ : {φ : X ⊗ P ⟶ K // i ▷ P ≫ φ = fst A P ≫ a}) :
    (homEquiv i a).symm φ ≫ (fixedRestriction i a).ι = curry φ.val := by
  simp only [homEquiv, Equiv.coe_fn_symm_mk, Subcomplex.lift_ι]

/-- The family description is natural in the parameter. -/
@[simp]
lemma homEquiv_comp_coe (i : A ⟶ X) (a : A ⟶ K) {P P' : SSet.{u}} (h : P' ⟶ P)
    (v : P ⟶ fixedRestriction i a) :
    (homEquiv i a (h ≫ v)).val = X ◁ h ≫ (homEquiv i a v).val := by
  simp only [homEquiv_apply_coe, Category.assoc, uncurry_natural_left]

/-- Vertices are the maps `X ⟶ K` whose restriction along `i` is `a`. -/
noncomputable def obj₀Equiv (i : A ⟶ X) (a : A ⟶ K) :
    (fixedRestriction i a : SSet) _⦋0⦌ ≃ {f : X ⟶ K // i ≫ f = a} :=
  (ihomObj₀Equiv X K).subtypeEquiv (mem_fixedRestriction_obj_zero_iff i a)

/-- The map corresponding to a vertex is the one corresponding to the underlying vertex of the
full mapping space. -/
@[simp]
lemma obj₀Equiv_apply_val (i : A ⟶ X) (a : A ⟶ K) (v : (fixedRestriction i a : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv i a v).val = ihomObj₀Equiv X K v.val :=
  (rfl)

/-- The vertex representing an extension of `a` has the corresponding underlying vertex. -/
@[simp]
lemma obj₀Equiv_symm_apply_val (i : A ⟶ X) (a : A ⟶ K) (f : {f : X ⟶ K // i ≫ f = a}) :
    dsimp% ((obj₀Equiv i a).symm f).val = (ihomObj₀Equiv X K).symm f.val :=
  (rfl)

/-- A restriction which extends to `X` can be prescribed on the range of `i`. -/
private lemma eq_range (i : A ⟶ X) (f : X ⟶ K) :
    fixedRestriction i (i ≫ f) =
      fixedRestriction (Subcomplex.range i).ι ((Subcomplex.range i).ι ≫ f) := by
  simpa only [Subcomplex.toRange_ι, Subcomplex.toRange_ι_assoc] using
    fixedRestriction_epi_comp (Subcomplex.toRange i) (Subcomplex.range i).ι
      ((Subcomplex.range i).ι ≫ f)

/-- If the mapping space receives a map from a horn, the prescribed restriction extends to `X`, so
the mapping space is the fibre of restriction along the monomorphism `(Subcomplex.range i).ι`. -/
private lemma exists_eq_fiber_of_horn {i : A ⟶ X} {a : A ⟶ K} {n : ℕ} {k : Fin (n + 2)}
    (σ : (Λ[n + 1, k] : SSet.{u}) ⟶ fixedRestriction i a) :
    ∃ v : ((ihom (Subcomplex.range i : SSet)).obj K) _⦋0⦌,
      fixedRestriction i a = fiber ((pre (Subcomplex.range i).ι).app K) v := by
  obtain ⟨j, hj⟩ := exists_ne k
  obtain ⟨v⟩ := Nonempty.mk (σ.app _ (horn.face k j hj))
  obtain ⟨f, rfl⟩ := obj₀Equiv i a v
  exact ⟨_, (eq_range i f).trans (fixedRestriction_eq_fiber _ _)⟩

/-- Maps into a quasicategory with prescribed restriction form a quasicategory. -/
instance quasicategory (i : A ⟶ X) (a : A ⟶ K) [Quasicategory K] :
    Quasicategory (fixedRestriction i a : SSet) where
  hornFilling' n k σ₀ h₀ hn := by
    obtain ⟨v, hv⟩ := exists_eq_fiber_of_horn σ₀
    have : Quasicategory (fixedRestriction i a : SSet) := by
      rw [hv]
      infer_instance
    exact Quasicategory.hornFilling h₀ hn σ₀

/-- Maps into a Kan complex with prescribed restriction form a Kan complex. -/
instance kanComplex (i : A ⟶ X) (a : A ⟶ K) [KanComplex K] :
    KanComplex (fixedRestriction i a : SSet) :=
  kanComplex_of_hornFilling _ fun n k σ₀ ↦ by
    obtain ⟨v, hv⟩ := exists_eq_fiber_of_horn σ₀
    have : KanComplex (fixedRestriction i a : SSet) := by
      rw [hv]
      infer_instance
    exact KanComplex.hornFilling σ₀

variable {i : A ⟶ X} {j : A' ⟶ X'} {a : A ⟶ K} {b : A' ⟶ K}

/-- Precomposition of families with fixed restriction along a commutative square. -/
noncomputable def precomp (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a) :
    (fixedRestriction j b : SSet) ⟶ fixedRestriction i a :=
  Subcomplex.lift ((fixedRestriction j b).ι ≫ (pre f).app K) (by
    have hw : (pre f).app K ≫ (pre i).app K = (pre j).app K ≫ (pre g).app K := by
      simp only [← NatTrans.comp_app, ← pre_map, w]
    rw [fixedRestriction_eq_fiber i a, range_le_fiber_iff]
    simp [hw, h])

@[reassoc (attr := simp)]
lemma precomp_ι (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a) :
    precomp f g w h ≫ (fixedRestriction i a).ι =
      (fixedRestriction j b).ι ≫ (pre f).app K :=
  Subcomplex.lift_ι _ _

/-- Precomposition acts on the underlying simplices of the mapping space by internal
precomposition. -/
@[simp]
lemma coe_precomp_app (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a)
    {n : SimplexCategoryᵒᵖ} (x : (fixedRestriction j b : SSet).obj n) :
    dsimp% ((precomp f g w h).app n x).val = ((pre f).app K).app n x.val := by
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, Subfunctor.ι_app,
    TypeCat.ofHom_apply] using congr($(precomp_ι f g w h).app n x)

/-- Precomposition restricts a family along `f` in the source variable. -/
lemma homEquiv_comp_precomp_coe (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a)
    {P : SSet.{u}} (v : P ⟶ fixedRestriction j b) :
    (homEquiv i a (v ≫ precomp f g w h)).val = f ▷ P ≫ (homEquiv j b v).val := by
  rw [homEquiv_apply_coe, homEquiv_apply_coe, Category.assoc, precomp_ι, ← Category.assoc,
    uncurry_pre_app]

/-- On vertices, precomposition is composition with `f`. -/
lemma obj₀Equiv_precomp_app_val (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a)
    (v : (fixedRestriction j b : SSet) _⦋0⦌) :
    (obj₀Equiv i a ((precomp f g w h).app _ v)).val = f ≫ (obj₀Equiv j b v).val := by
  obtain ⟨k, rfl⟩ := (obj₀Equiv j b).symm.surjective v
  rw [obj₀Equiv_apply_val, coe_precomp_app, obj₀Equiv_symm_apply_val,
    pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp]
lemma precomp_id (i : A ⟶ X) (a : A ⟶ K) :
    precomp (𝟙 X) (𝟙 A) (i := i) (j := i) (by simp) (Category.id_comp a) = 𝟙 _ := by
  rw [← cancel_mono (fixedRestriction i a).ι]
  simp

/-- Precomposition of families along a composite of commutative squares. -/
lemma precomp_comp {A'' X'' : SSet.{u}} {k : A'' ⟶ X''} {c : A'' ⟶ K}
    (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a)
    (f' : X' ⟶ X'') (g' : A' ⟶ A'') (w' : j ≫ f' = g' ≫ k) (h' : g' ≫ c = b) :
    precomp f' g' w' h' ≫ precomp f g w h =
      precomp (f ≫ f') (g ≫ g')
        (by simp only [Category.assoc, reassoc_of% w, w']) (by simp [h', h]) := by
  rw [← cancel_mono (fixedRestriction i a).ι]
  simp [pre_map]

/-- For `j = i ≫ f`, precomposition with `f` on the mapping spaces with restriction `a` is a base
change of precomposition with `f` on the full mapping spaces. -/
lemma isPullback_precomp_id (f : X ⟶ X') {j : A ⟶ X'} (w : i ≫ f = j) (a : A ⟶ K) :
    IsPullback (fixedRestriction j a).ι
      (precomp (i := i) (j := j) f (𝟙 A) (by simpa using w) (Category.id_comp a))
      ((pre f).app K) (fixedRestriction i a).ι := by
  have hw : (pre f).app K ≫ (pre i).app K = (pre j).app K := by
    rw [← NatTrans.comp_app, ← pre_map, w]
  exact (fiber.isPullback_map ((pre f).app K) hw ((ihomObj₀Equiv A K).symm a)).of_iso
    (Subcomplex.eqToIso (fixedRestriction_eq_fiber j a).symm) (Iso.refl _)
    (Subcomplex.eqToIso (fixedRestriction_eq_fiber i a).symm) (Iso.refl _)
    (by simp) (by simp [← cancel_mono (fixedRestriction i a).ι]) (by simp) (by simp)

/-- The restriction of a fixed-boundary mapping space along a pushout square is an
isomorphism. -/
lemma isIso_precomp_of_isPushout (f : X ⟶ X') (g : A ⟶ A') (sq : IsPushout i g f j)
    (h : g ≫ b = a) : IsIso (precomp f g sq.w h) := by
  have pb : IsPullback ((pre f).app K) ((pre j).app K) ((pre i).app K) ((pre g).app K) :=
    sq.flip.op.map (internalHom.flip.obj K)
  let e := Subcomplex.eqToIso (fixedRestriction_eq_fiber j b) ≪≫
    fiber.isoOfIsPullbackOfEq pb (pre_app_app_ihomObj₀Equiv_symm g b |>.trans
      (congrArg (ihomObj₀Equiv A K).symm h)) ≪≫
    Subcomplex.eqToIso (fixedRestriction_eq_fiber i a).symm
  have he : e.hom = precomp f g sq.w h := by
    rw [← cancel_mono (fixedRestriction i a).ι]
    simp [e]
  rw [← he]
  infer_instance

end fixedRestriction

end SSet

namespace SSet.ihomOver

variable {A X Y B Z : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
  (i : A ⟶ X) (a : {a : A ⟶ Y // a ≫ q = i ≫ p})

/-- Relative functors whose restriction along `i` is the prescribed relative functor `a`.
Higher simplices restrict to constant families at `a`. -/
noncomputable def fixedRestriction : (ihomOver q p : SSet).Subcomplex :=
  fiber (pre i) (obj₀Equiv.symm a)

/-- Fixed-restriction functors are the fibre of relative restriction at `a`. -/
lemma fixedRestriction_eq_fiber :
    fixedRestriction i a = fiber (pre i) (obj₀Equiv.symm a) :=
  (rfl)

/-- A relative family has fixed restriction exactly when its uncurried map agrees with the
constant family at `a` on `A ⊗ Z`. -/
lemma range_le_fixedRestriction_iff (φ : Z ⟶ ihomOver q p) :
    Subcomplex.range φ ≤ fixedRestriction i a ↔
      i ▷ Z ≫ (homEquiv φ).val = fst A Z ≫ a.val := by
  rw [fixedRestriction_eq_fiber, range_le_fiber_iff,
    ← (homEquiv (p := q) (f := i ≫ p)).injective.eq_iff, Subtype.ext_iff, homEquiv_comp_pre_coe]
  simp

/-- A relative simplex has fixed restriction exactly when its corresponding family on
`X ⊗ Δ[n]` restricts to the constant family at `a` on `A ⊗ Δ[n]`. -/
@[simp low]
lemma mem_fixedRestriction_obj_iff {n : ℕ} (σ : (ihomOver q p : SSet) _⦋n⦌) :
    σ ∈ (fixedRestriction i a).obj (op ⦋n⦌) ↔
      i ▷ Δ[n] ≫ (objEquiv σ).val = fst A Δ[n] ≫ a.val := by
  have h := range_le_fixedRestriction_iff i a (yonedaEquiv.symm σ)
  simp only [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff,
    homEquiv_apply_coe, yonedaEquiv_symm_comp, Subfunctor.ι_app] at h
  simpa [objEquiv_apply_coe, ihomObjEquiv_apply] using h

/-- Vertices with fixed restriction are precisely relative maps extending `a`. -/
@[simp]
lemma mem_fixedRestriction_obj_zero_iff (v : (ihomOver q p : SSet) _⦋0⦌) :
    v ∈ (fixedRestriction i a).obj (op ⦋0⦌) ↔
      i ≫ (obj₀Equiv v).val = a.val := by
  rw [fixedRestriction_eq_fiber, mem_fiber_iff,
    ← (obj₀Equiv (p := q) (f := i ≫ p)).injective.eq_iff, Subtype.ext_iff, obj₀Equiv_pre_app_coe]
  simp

namespace fixedRestriction

/-- Restriction of the universal fixed-restriction family is constant at `a`. -/
@[reassoc (attr := simp)]
lemma ι_comp_pre :
    (fixedRestriction i a).ι ≫ pre i = const (ihomOver.obj₀Equiv.symm a) := by
  rw [fixedRestriction_eq_fiber]
  exact fiber.ι_comp _ _

/-- Fixed-restriction relative functors form a quasicategory when `i` is a monomorphism and
`q` is an inner fibration. No fibrancy of the base or source is required. -/
instance quasicategory [Mono i] [InnerFibration q] :
    Quasicategory (fixedRestriction i a : SSet) :=
  fiber.quasicategory _ _

/-- Maps into the fixed-restriction fibre are relative families extending the constant
family at `a`. -/
noncomputable def homEquiv :
    (Z ⟶ fixedRestriction i a) ≃
      {g : X ⊗ Z ⟶ Y // g ≫ q = fst X Z ≫ p ∧ i ▷ Z ≫ g = fst A Z ≫ a.val} where
  toFun φ := ⟨(ihomOver.homEquiv (φ ≫ (fixedRestriction i a).ι)).val,
    (ihomOver.homEquiv (φ ≫ (fixedRestriction i a).ι)).property,
    (range_le_fixedRestriction_iff i a _).1 (by
      rintro n _ ⟨z, rfl⟩
      exact (φ.app n z).property)⟩
  invFun g := Subcomplex.lift (ihomOver.homEquiv.symm ⟨g.val, g.property.1⟩)
    ((range_le_fixedRestriction_iff i a _).2 (by
      rw [Equiv.apply_symm_apply]
      exact g.property.2))
  left_inv φ := by
    rw [← cancel_mono (fixedRestriction i a).ι]
    simp only [Subcomplex.lift_ι]
    exact ihomOver.homEquiv.symm_apply_apply _
  right_inv g := Subtype.ext (by simp only [Subcomplex.lift_ι, Equiv.apply_symm_apply])

/-- The family classified by a map is its underlying relative family. -/
lemma homEquiv_apply_coe (φ : Z ⟶ fixedRestriction i a) :
    (homEquiv i a φ).val =
      (ihomOver.homEquiv (φ ≫ (fixedRestriction i a).ι)).val :=
  (rfl)

/-- Forgetting fixed restriction in a classified family recovers the relative family. -/
@[reassoc (attr := simp)]
lemma homEquiv_symm_apply_ι
    (g : {g : X ⊗ Z ⟶ Y // g ≫ q = fst X Z ≫ p ∧ i ▷ Z ≫ g = fst A Z ≫ a.val}) :
    (homEquiv i a).symm g ≫ (fixedRestriction i a).ι =
      ihomOver.homEquiv.symm ⟨g.val, g.property.1⟩ :=
  (rfl)

/-- The family description is natural in the parameter. -/
@[simp]
lemma homEquiv_comp_coe {Z' : SSet.{u}} (h : Z' ⟶ Z) (φ : Z ⟶ fixedRestriction i a) :
    (homEquiv i a (h ≫ φ)).val = X ◁ h ≫ (homEquiv i a φ).val := by
  simp only [homEquiv_apply_coe, Category.assoc, ihomOver.homEquiv_comp_coe]

/-- Vertices are maps over the base whose restriction is exactly `a`. -/
noncomputable def obj₀Equiv :
    (fixedRestriction i a : SSet) _⦋0⦌ ≃
      {f : {f : X ⟶ Y // f ≫ q = p} // i ≫ f.val = a.val} :=
  (ihomOver.obj₀Equiv (p := q) (f := p)).subtypeEquiv
    (mem_fixedRestriction_obj_zero_iff i a)

/-- Forgetting the restriction equation in the vertex description gives the relative map. -/
@[simp]
lemma obj₀Equiv_apply_val (v : (fixedRestriction i a : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv i a v).val = ihomOver.obj₀Equiv v.val :=
  (rfl)

/-- The vertex representing an extension has the corresponding underlying relative vertex. -/
@[simp]
lemma obj₀Equiv_symm_apply_val
    (f : {f : {f : X ⟶ Y // f ≫ q = p} // i ≫ f.val = a.val}) :
    dsimp% ((obj₀Equiv i a).symm f).val = ihomOver.obj₀Equiv.symm f.val :=
  (rfl)

/-- Restricting along the identity leaves a terminal simplicial set, with unique functor `a`.
This does not require fibrancy. -/
noncomputable def isTerminalId (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p}) :
    IsTerminal (fixedRestriction (𝟙 X) a : SSet) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦ (homEquiv (𝟙 X) a).symm ⟨fst X Z ≫ a.val, by
      constructor
      · simp [a.property]
      · simp⟩)
    (fun _ φ ↦ (homEquiv (𝟙 X) a).injective (Subtype.ext (by
      simpa using (homEquiv (𝟙 X) a φ).property.2)))

/-- The unique extension along the identity is the constant family at `a`. -/
@[reassoc (attr := simp)]
lemma isTerminalId_from_ι (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p}) (Z : SSet.{u}) :
    (isTerminalId a).from Z ≫ (fixedRestriction (𝟙 X) a).ι =
      const (ihomOver.obj₀Equiv.symm ⟨a.val, by simpa using a.property⟩) := by
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  rw [ihomOver.homEquiv_const_coe, ← homEquiv_apply_coe]
  simpa using (homEquiv (𝟙 X) a ((isTerminalId a).from Z)).property.2

/-- Fibre evaluation of the unique identity-restriction extension is the constant family at
the induced map of fibres. Use this as an explicit rewrite after forgetting the restriction. -/
@[reassoc]
lemma isTerminalId_from_evalFiber (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p})
    (Z : SSet.{u}) (b : B _⦋0⦌) :
    (isTerminalId a).from Z ≫ (fixedRestriction (𝟙 X) a).ι ≫ ihomOver.evalFiber p q b =
      const ((ihomObj₀Equiv _ _).symm
        (fiber.map a.val (by simpa using a.property) b)) := by
  rw [isTerminalId_from_ι_assoc, const_comp]
  congr 1
  apply (ihomObj₀Equiv _ _).injective
  exact (ihomOver.ihomObj₀Equiv_evalFiber_app b
    (ihomOver.obj₀Equiv.symm ⟨a.val, by simpa using a.property⟩)).trans
      (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-! ### Composition and identities -/

section Composition

variable {W P : SSet.{u}} {r : Z ⟶ B} {s : W ⟶ B}
  (b : {b : A ⟶ Z // b ≫ r = a.val ≫ q}) (c : {c : A ⟶ W // c ≫ s = b.val ≫ r})

/-- Compose families with prescribed restrictions, holding their common parameter fixed. If the
first family restricts along `i` to `a` and the second restricts along `a` to `b`, the
composite restricts along `i` to `b`. -/
noncomputable def compHom (f : P ⟶ fixedRestriction i a) (g : P ⟶ fixedRestriction a.val b) :
    P ⟶ fixedRestriction i ⟨b.val, b.property.trans a.property⟩ :=
  Subcomplex.lift
    (ihomOver.compHom (f ≫ (fixedRestriction i a).ι) (g ≫ (fixedRestriction a.val b).ι))
    ((range_le_fixedRestriction_iff i _ _).2 (by
      have hf := (homEquiv i a f).property.2
      have hg := (homEquiv a.val b g).property.2
      rw [homEquiv_apply_coe] at hf hg
      have ha : lift (fst A P ≫ a.val) (snd A P) = a.val ▷ P := by ext <;> simp
      simp only [ihomOver.homEquiv_compHom_coe, comp_lift_assoc, hf, whiskerRight_snd, ha, hg]))

/-- Forgetting the prescribed restrictions, the composite is the composite of relative
families. -/
@[reassoc (attr := simp)]
lemma compHom_ι (f : P ⟶ fixedRestriction i a) (g : P ⟶ fixedRestriction a.val b) :
    compHom i a b f g ≫ (fixedRestriction i ⟨b.val, b.property.trans a.property⟩).ι =
      ihomOver.compHom (f ≫ (fixedRestriction i a).ι) (g ≫ (fixedRestriction a.val b).ι) :=
  Subcomplex.lift_ι _ _

/-- Composition of families with prescribed restrictions is natural in the parameter. -/
@[simp]
lemma comp_compHom {P' : SSet.{u}} (h : P' ⟶ P) (f : P ⟶ fixedRestriction i a)
    (g : P ⟶ fixedRestriction a.val b) :
    h ≫ compHom i a b f g = compHom i a b (h ≫ f) (h ≫ g) := by
  rw [← cancel_mono (fixedRestriction i _).ι]
  simp [ihomOver.comp_compHom]

/-- The simplicial composition map for relative functors with prescribed restrictions. -/
noncomputable def comp :
    (fixedRestriction i a : SSet) ⊗ (fixedRestriction a.val b : SSet) ⟶
      fixedRestriction i ⟨b.val, b.property.trans a.property⟩ :=
  compHom i a b (fst _ _) (snd _ _)

/-- After forgetting the prescribed restrictions, composition is relative composition. -/
@[reassoc (attr := simp)]
lemma comp_ι :
    comp i a b ≫ (fixedRestriction i ⟨b.val, b.property.trans a.property⟩).ι =
      ((fixedRestriction i a).ι ⊗ₘ (fixedRestriction a.val b).ι) ≫ ihomOver.comp p q r := by
  rw [comp, compHom_ι, ← ihomOver.lift_comp, ← lift_fst_comp_snd_comp]

/-- Pairing two families with prescribed restrictions and composing gives their composite. -/
@[simp]
lemma lift_comp (f : P ⟶ fixedRestriction i a) (g : P ⟶ fixedRestriction a.val b) :
    lift f g ≫ comp i a b = compHom i a b f g := by
  rw [comp, comp_compHom, lift_fst, lift_snd]

/-- The identity relative functor, whose restriction along `i` is `i` itself. -/
noncomputable def id (i : A ⟶ X) : 𝟙_ SSet.{u} ⟶ fixedRestriction (p := p) i ⟨i, rfl⟩ :=
  Subcomplex.lift (ihomOver.id p) ((range_le_fixedRestriction_iff i _ _).2 (by
    rw [ihomOver.homEquiv_apply_coe, ihomOver.id_ι, MonoidalClosed.id_eq, uncurry_curry,
      rightUnitor_hom, whiskerRight_fst]))

/-- Forgetting the prescribed restriction sends the identity to the relative identity. -/
@[reassoc (attr := simp)]
lemma id_ι (i : A ⟶ X) : id (p := p) i ≫ (fixedRestriction i ⟨i, rfl⟩).ι = ihomOver.id p :=
  Subcomplex.lift_ι _ _

/-- Left unit law for relative functors with prescribed restrictions. -/
@[reassoc (attr := simp)]
lemma id_comp :
    (λ_ (fixedRestriction i a : SSet)).inv ≫ id i ▷ _ ≫ comp i ⟨i, rfl⟩ a = 𝟙 _ :=
  TauCeti.leftUnitor_inv_whiskerRight_comp_eq_id_of_mono _ _ (id_ι i) (comp_ι i ⟨i, rfl⟩ a)
    (ihomOver.id_comp p q)

/-- Right unit law for relative functors with prescribed restrictions. -/
@[reassoc (attr := simp)]
lemma comp_id :
    (ρ_ (fixedRestriction i a : SSet)).inv ≫ _ ◁ id a.val ≫
      comp i a ⟨a.val, rfl⟩ = 𝟙 _ :=
  TauCeti.rightUnitor_inv_whiskerLeft_comp_eq_id_of_mono _ _ (id_ι a.val) (comp_ι i a ⟨a.val, rfl⟩)
    (ihomOver.comp_id p q)

/-- Associativity of composition of relative functors with prescribed restrictions. -/
@[reassoc]
lemma assoc :
    (α_ (fixedRestriction i a : SSet) (fixedRestriction a.val b : SSet)
      (fixedRestriction b.val c : SSet)).inv ≫ comp i a b ▷ _ ≫
        comp i ⟨b.val, b.property.trans a.property⟩ c =
      _ ◁ comp a.val b c ≫ comp i a ⟨c.val, c.property.trans b.property⟩ :=
  TauCeti.associator_inv_whiskerRight_comp_eq_whiskerLeft_comp_of_mono _ _ _ _ _ _
    (comp_ι i a b) (comp_ι a.val b c) (comp_ι i ⟨b.val, b.property.trans a.property⟩ c)
    (comp_ι i a ⟨c.val, c.property.trans b.property⟩) (ihomOver.assoc p q r s)

end Composition

end fixedRestriction

end SSet.ihomOver
