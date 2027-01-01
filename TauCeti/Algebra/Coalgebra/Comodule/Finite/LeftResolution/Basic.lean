/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LeftResolution
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Kernel

/-!
# Left resolutions of finite projective comodules

Let `C` be a coalgebra over a commutative ring `R`. An augmented chain complex
`⋯ → K₂ → K₁ → K₀ → V` of finitely generated `C`-comodules is a left resolution of `V` if the
sequence `⋯ → K₂ → K₁ → K₀ → V → 0` of underlying modules is exact. The complex may be unbounded.
The ring `R` is not assumed to be Noetherian, so the finitely generated comodules need not form an
abelian category, and exactness is stated on the underlying modules.

A surjection between comodules with finite projective underlying modules has a kernel of the same
kind (`TauCeti.FGComoduleCat.exists_isProjective_exact_of_surjective`). So a class of finite
projective comodules which contains enough covers contains the terms of a left resolution of each
comodule that it covers.

## Main definitions

* `TauCeti.FGComoduleCat.IsLeftResolution`: an augmentation `K₀ → V` makes `K` a left resolution.
  This is `TauCeti.ComoduleCat.IsLeftResolution` for complexes of finitely generated comodules.

## Main results

* `TauCeti.FGComoduleCat.IsLeftResolution.comp_iso`: left resolutions of isomorphic comodules.
* `TauCeti.FGComoduleCat.IsLeftResolution.map`: functors which preserve zero morphisms and
  exact sequences preserve left resolutions.
* `TauCeti.FGComoduleCat.exists_isLeftResolution`: left resolutions from covers.
* `CoalgHom.exists_isLeftResolution_corestrict`: left resolutions of a corestricted comodule by
  corestrictions.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w x

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- An augmented chain complex `⋯ → K₂ → K₁ → K₀ → V` of finitely generated comodules is a **left
resolution** of `V` when it is one as a complex of comodules, that is, when the sequence of
underlying modules `⋯ → K₂ → K₁ → K₀ → V → 0` is exact (`isLeftResolution_iff`). It is an
abbreviation, so the fields and lemmas of `ComoduleCat.IsLeftResolution` apply to it. -/
abbrev IsLeftResolution {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} (ε : K.X 0 ⟶ V) : Prop :=
  ComoduleCat.IsLeftResolution (K := (incl.mapHomologicalComplex _).obj K) (incl.map ε)

/-- A left resolution of finitely generated comodules is an augmented complex whose augmentation is
surjective, and which is exact at `K₀` and in positive degrees. -/
theorem isLeftResolution_iff {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} :
    IsLeftResolution ε ↔ Function.Surjective ε ∧ Function.Exact (K.d 1 0) ε ∧
      ∀ n, Function.Exact (K.d (n + 2) (n + 1)) (K.d (n + 1) n) :=
  -- By definition, `incl` changes neither the underlying modules nor the underlying functions of
  -- morphisms.
  ⟨fun h ↦ ⟨h.surjective, h.exact_zero, h.exact_succ⟩, fun ⟨h, h₀, h₁⟩ ↦ ⟨h, h₀, h₁⟩⟩

/-- The complex built from a sequence of morphisms `d n : X (n + 1) ⟶ X n` is a left resolution as
soon as the sequence is exact. -/
theorem IsLeftResolution.of {X : ℕ → FGComoduleCat.{u, v, w} R C} {d : ∀ n, X (n + 1) ⟶ X n}
    (hd : ∀ n, d (n + 1) ≫ d n = 0) {V : FGComoduleCat.{u, v, w} R C} {ε : X 0 ⟶ V}
    (surjective : Function.Surjective ε) (exact_zero : Function.Exact (d 0) ε)
    (exact_succ : ∀ n, Function.Exact (d (n + 1)) (d n)) :
    IsLeftResolution (K := ChainComplex.of X d hd) ε := by
  have h (n : ℕ) : (ChainComplex.of X d hd).d (n + 1) n = d n := ChainComplex.of_d X d n
  exact isLeftResolution_iff.mpr
    ⟨surjective, (h 0).symm ▸ exact_zero, fun n ↦ (h (n + 1)).symm ▸ (h n).symm ▸ exact_succ n⟩

/-- Composing the augmentation of a left resolution with an isomorphism gives a left resolution. -/
theorem IsLeftResolution.comp_iso {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V W : FGComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε) (e : V ≅ W) :
    IsLeftResolution (ε ≫ e.hom) := by
  rw [IsLeftResolution, Functor.map_comp]
  exact ComoduleCat.IsLeftResolution.comp_iso h (incl.mapIso e)

/-- A functor which preserves zero morphisms and exact sequences carries left resolutions to left
resolutions. -/
theorem IsLeftResolution.map {A : Type*} [CommRing A] {D : Type*} [AddCommMonoid D] [Module A D]
    [Coalgebra A D] (F : FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{_, _, x} A D)
    [F.PreservesZeroMorphisms]
    (exact : ∀ {X Y Z : FGComoduleCat.{u, v, w} R C} {f : X ⟶ Y} {g : Y ⟶ Z},
      Function.Exact f g → Function.Exact (F.map f) (F.map g))
    {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ} {V : FGComoduleCat.{u, v, w} R C}
    {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε) :
    IsLeftResolution (K := (F.mapHomologicalComplex _).obj K) (F.map ε) := by
  obtain ⟨h, h₀, h₁⟩ := isLeftResolution_iff.mp h
  -- By definition, the differentials of the image of `K` are the morphisms `F.map (K.d i j)`.
  refine isLeftResolution_iff.mpr ⟨?_, exact h₀, fun n ↦ exact (h₁ n)⟩
  rw [← exact_zero_iff_surjective (Z := F.obj V), ← F.map_zero V V]
  exact exact (exact_zero_iff_surjective.mpr h)

/-- Restriction along a morphism of coalgebras carries left resolutions to left resolutions. -/
theorem IsLeftResolution.corestrict {D : Type x} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : C →ₗc[R] D) {K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ}
    {V : FGComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε) :
    IsLeftResolution (K := ((FGComoduleCat.corestrict f).mapHomologicalComplex _).obj K)
      ((FGComoduleCat.corestrict f).map ε) :=
  -- `FGComoduleCat.corestrict f` is a lift of `incl ⋙ ComoduleCat.corestrict f` to the full
  -- subcategory, so its composite with `incl` is this functor by definition.
  ComoduleCat.IsLeftResolution.corestrict f h

/-- **Left resolutions from covers.** Let `T` be a property of finitely generated comodules which
passes to subobjects, and let `𝒲` be a class of finite projective comodules with property `T`, such
that every finite projective comodule with property `T` is a quotient of one in `𝒲`. Then every
finite projective comodule with property `T` has a left resolution with terms in `𝒲`. -/
theorem exists_isLeftResolution (T 𝒲 : ObjectProperty (FGComoduleCat.{u, v, w} R C))
    (hT : ∀ ⦃X Y : FGComoduleCat.{u, v, w} R C⦄ (i : X ⟶ Y), Function.Injective i → T Y → T X)
    (h𝒲 : 𝒲 ≤ isProjective R C ⊓ T)
    (hcover : ∀ V, isProjective R C V → T V →
      ∃ W, 𝒲 W ∧ ∃ p : W ⟶ V, Function.Surjective p)
    (V : FGComoduleCat.{u, v, w} R C) (hV : isProjective R C V) (hTV : T V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, 𝒲 (K.X n) := by
  -- Choose a cover `p V : W V ⟶ V` and its kernel `i V : N V ⟶ W V` for each `V`.
  have step (V : (isProjective R C ⊓ T).FullSubcategory) :
      ∃ (W : FGComoduleCat.{u, v, w} R C) (N : (isProjective R C ⊓ T).FullSubcategory)
        (p : W ⟶ V.obj) (i : N.obj ⟶ W),
        𝒲 W ∧ Function.Surjective p ∧ Function.Injective i ∧ Function.Exact i p := by
    obtain ⟨W, hW, p, hp⟩ := hcover V.obj V.property.1 V.property.2
    have : Module.Projective R W := (isProjective_iff _).mp (h𝒲 W hW).1
    have : Module.Projective R V.obj := (isProjective_iff _).mp V.property.1
    obtain ⟨N, i, hN, hi, hip⟩ := exists_isProjective_exact_of_surjective p hp
    exact ⟨W, ⟨N, hN, hT i hi (h𝒲 W hW).2⟩, p, i, hW, hp, hi, hip⟩
  choose W N p i hW hp hi hip using step
  -- The iterated kernels, and the complex obtained by splicing.
  let Z : ℕ → (isProjective R C ⊓ T).FullSubcategory := Nat.rec ⟨V, hV, hTV⟩ fun _ ↦ N
  let d (n : ℕ) : W (Z (n + 1)) ⟶ W (Z n) := p (Z (n + 1)) ≫ i (Z n)
  have hd (n : ℕ) (x) : d n x = i (Z n) (p (Z (n + 1)) x) :=
    ConcreteCategory.comp_apply (p (Z (n + 1))) (i (Z n)) x
  have hdp (n : ℕ) : Function.Exact (d n) (p (Z n)) := fun y ↦ by
    refine (hip (Z n) y).trans ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨_, (hd n x).symm.trans hx⟩⟩
    obtain ⟨x', rfl⟩ := hp (Z (n + 1)) x
    exact ⟨x', (hd n x').trans hx⟩
  have hdd (n : ℕ) : Function.Exact (d (n + 1)) (d n) := fun y ↦ by
    rw [hd, (map_eq_zero_iff _ (hi (Z n)))]
    exact hdp (n + 1) y
  have hzero (n : ℕ) : d (n + 1) ≫ d n = 0 := ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [ConcreteCategory.comp_apply, zero_apply]
    exact (hdd n).apply_apply_eq_zero x
  exact ⟨ChainComplex.of (fun n ↦ W (Z n)) d hzero, p (Z 0),
    IsLeftResolution.of (X := fun n ↦ W (Z n)) (d := d) (V := V) (ε := p (Z 0)) hzero (hp (Z 0))
      (hdp 0) hdd, fun n ↦ hW (Z n)⟩

/-- **Left resolutions by corestrictions.** Let `f : C → D` be a coalgebra map, and let `𝒲` be a
class of finitely generated `C`-comodules such that every finite projective `C`-comodule is a
quotient of a finite projective one in `𝒲`. If a finite projective `D`-comodule `V` is the
corestriction along `f` of a `C`-comodule, then it has a left resolution by corestrictions of finite
projective comodules in `𝒲`. -/
theorem _root_.CoalgHom.exists_isLeftResolution_corestrict {D : Type x} [AddCommMonoid D]
    [Module R D] [Coalgebra R D] (f : C →ₗc[R] D) {𝒲 : ObjectProperty (FGComoduleCat.{u, v, w} R C)}
    (hcover : ∀ X, isProjective R C X →
      ∃ W, (isProjective R C W ∧ 𝒲 W) ∧ ∃ p : W ⟶ X, Function.Surjective p)
    {W : FGComoduleCat.{u, v, w} R C} {V : FGComoduleCat.{u, x, w} R D}
    (e : (FGComoduleCat.corestrict f).obj W ≅ V) (hV : isProjective R D V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, v, w} R C) ℕ)
      (ε : (((FGComoduleCat.corestrict f).mapHomologicalComplex _).obj K).X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, isProjective R C (K.X n) ∧ 𝒲 (K.X n) := by
  have hW : isProjective R C W :=
    (f.isProjective_corestrict_obj_iff W).mp ((isProjective R D).prop_of_iso e.symm hV)
  obtain ⟨K, ε, hε, hK⟩ := exists_isLeftResolution ⊤ (isProjective R C ⊓ 𝒲)
    (fun _ _ _ _ _ ↦ trivial) (fun X hX ↦ ⟨hX.1, trivial⟩) (fun X hX _ ↦ hcover X hX) W hW trivial
  refine ⟨K, (FGComoduleCat.corestrict f).map ε ≫ e.hom, (hε.corestrict f).comp_iso e, hK⟩

end TauCeti.FGComoduleCat
