/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
public import TauCeti.CategoryTheory.ObjectProperty.Cosemisimple
public import TauCeti.CategoryTheory.ObjectProperty.Rejective
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.RingTheory.Idempotents.Projective
public import TauCeti.RingTheory.Morita.FiniteProjective.Dual
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Strong
import TauCeti.Algebra.Module.Trace.Idempotent
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Rejective.Transport
import TauCeti.CategoryTheory.Preadditive.ModCat.Morita
import TauCeti.CategoryTheory.Preadditive.Radical.Nilpotent
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Idempotents.Hom
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Rejective and cosemisimple subcategories of finitely generated projectives

For a ring `A` and an idempotent `e : A`, let `Ae` be the principal projective left ideal
(`IsIdempotentElem.finiteProjectiveSpan`) and `add(Ae)` its additive closure inside the category
`proj A` of finitely generated projective left `A`-modules. This file translates Tsukamoto's
criteria for rejective and cosemisimple subcategories of `proj A` into ring-theoretic conditions
on the two-sided ideal `AeA`:

* **Order dictionary**: `add(Ae') ≤ add(Ae)` if and only if `Ae'A ≤ AeA`, with `add(Ae) = ⊤`
  corresponding to `AeA = ⊤` and `add(Ae) = IsZero` to `AeA = ⊥`.
* **Right rejectivity** (`IsIdempotentElem.isRightRejective_additiveClosure_iff`): `add(Ae)` is
  right rejective in `proj A` if and only if `AeA` is finitely generated and projective as a left
  `A`-module. Over a left Noetherian ring the finiteness condition is automatic.
* **Regular duality and left rejectivity**: the regular dual `Hom_A(-, A)` gives an additive
  equivalence `(proj A)ᵒᵖ ≌ proj Aᵐᵒᵖ` (`TauCeti.finiteProjectiveModulesDualEquiv`) carrying
  `Ae` to `eA`. Consequently `add(Ae)` is left rejective in `proj A` if and only if `AeA` is
  finitely generated and projective as a right `A`-module
  (`IsIdempotentElem.isLeftRejective_additiveClosure_iff`).
* **Cosemisimplicity** (`IsIdempotentElem.isCosemisimple_additiveClosure_iff` and
  `IsIdempotentElem.isCosemisimple_additiveClosure_iff_mul_jacobson_mul_eq_bot`): for
  `Ae'A ≤ AeA`, `add(Ae')` is cosemisimple in `add(Ae)` if and only if the quotient corner ring
  `eAe / e(Ae'A)e` has zero Jacobson radical, equivalently
  `((AeA) / (Ae'A)) · J(A / Ae'A) · ((AeA) / (Ae'A)) = 0`.

All of these criteria hold over an arbitrary ring `A`.

## References

* M. Tsukamoto, *Strongly quasi-hereditary algebras and rejective subcategories*,
  Nagoya Mathematical Journal 237 (2020), 10–38, Proposition 3.16 and Lemma 3.18.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite

universe u

namespace TauCeti

variable {A : Type u} [Ring A]

/-! ### Finite products and monomorphisms in `proj A` -/

/-- Finitely generated projective modules are closed under finite products. -/
instance instIsClosedUnderFiniteProductsFiniteProjectiveModules (A : Type u) [Ring A] :
    (finiteProjectiveModules.{u} A).IsClosedUnderFiniteProducts :=
  .mk'

/-- A morphism of finitely generated projective modules is a monomorphism in `proj A` if and only
if its underlying linear map is injective. -/
theorem FiniteProjectiveModules.mono_iff_injective
    {X Y : (finiteProjectiveModules.{u} A).FullSubcategory} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom.hom := by
  refine ⟨fun _ ↦ FiniteProjectiveModules.injective_hom_of_mono f, fun hf ↦ ?_⟩
  have : Mono f.hom := (ModuleCat.mono_iff_injective f.hom).mpr hf
  exact (finiteProjectiveModules A).ι.mono_of_mono_map this

/-- The full subcategory of finitely generated projective `A`-modules is additively equivalent to
the full subcategory of projective objects of `FGModuleCat A`. -/
noncomputable def finiteProjectiveModulesEquivIsProjectiveFGModuleCat (A : Type u) [Ring A] :
    (finiteProjectiveModules.{u} A).FullSubcategory ≌
      (CategoryTheory.isProjective (FGModuleCat.{u} A)).FullSubcategory where
  functor := (CategoryTheory.isProjective (FGModuleCat.{u} A)).lift
    (ObjectProperty.ιOfLE (finiteProjectiveModules_le_finiteModules A)) fun X ↦
      FGModuleCat.projective_of_moduleProjective A ⟨X.obj,
        (ModuleCat.isFG_iff X.obj).mpr (finiteProjectiveModules_iff.mp X.property).1⟩
  inverse := (finiteProjectiveModules.{u} A).lift
    ((CategoryTheory.isProjective (FGModuleCat.{u} A)).ι ⋙ (ModuleCat.isFG.{u} A).ι) fun X ↦
      finiteProjectiveModules_iff.mpr
        ⟨(ModuleCat.isFG_iff X.obj.obj).mp X.obj.property,
          FGModuleCat.moduleProjective_isProjective_obj X⟩
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance (A : Type u) [Ring A] :
    (finiteProjectiveModulesEquivIsProjectiveFGModuleCat A).functor.Additive where

private theorem sum_hom_hom {ι : Type*} [Fintype ι]
    {X Y : (finiteProjectiveModules.{u} A).FullSubcategory} (f : ι → (X ⟶ Y)) :
    (∑ j, f j).hom.hom = ∑ j, (f j).hom.hom := by
  have h : (∑ j, f j).hom = ∑ j, (f j).hom := by
    rw [← ObjectProperty.ι_map, (finiteProjectiveModules A).ι.map_sum]
    rfl
  rw [h, ModuleCat.hom_sum]

private theorem sum_homMk_comp_apply {ι : Type*} [Fintype ι]
    {X Y : (finiteProjectiveModules.{u} A).FullSubcategory}
    (a : ι → (X.obj ⟶ Y.obj)) (b : ι → (Y.obj ⟶ X.obj)) (x : X.obj) :
    (∑ j, ObjectProperty.homMk (X := X) (Y := Y) (a j) ≫
      ObjectProperty.homMk (X := Y) (Y := X) (b j)).hom.hom x =
      ∑ j, (b j).hom ((a j).hom x) := by
  rw [sum_hom_hom, LinearMap.sum_apply]
  rfl

private theorem add_hom_hom {X Y : (finiteProjectiveModules.{u} A).FullSubcategory}
    (f g : X ⟶ Y) : (f + g).hom.hom = f.hom.hom + g.hom.hom := by
  have h : (f + g).hom = f.hom + g.hom := by
    rw [← ObjectProperty.ι_map, (finiteProjectiveModules A).ι.map_add]
    rfl
  rw [h, ModuleCat.hom_add]

/-! ### Principal projectives and the order dictionary -/

/-- The principal projective left ideal `Ae`, viewed as an object of `proj A`. -/
abbrev _root_.IsIdempotentElem.finiteProjectiveSpan {e : A} (he : IsIdempotentElem e) :
    (finiteProjectiveModules.{u} A).FullSubcategory :=
  ⟨ModuleCat.of A (Ideal.span {e} : Ideal A),
    finiteProjectiveModules_iff.mpr
      ⟨inferInstanceAs (Module.Finite A (Ideal.span {e} : Ideal A)),
        he.projective_span_singleton⟩⟩

theorem _root_.IsIdempotentElem.finiteProjectiveSpan_obj {e : A} (he : IsIdempotentElem e) :
    he.finiteProjectiveSpan.obj = ModuleCat.of A (Ideal.span {e} : Ideal A) :=
  rfl

private theorem mem_trace_of_additiveClosure {e : A} (he : IsIdempotentElem e)
    {X Y : (finiteProjectiveModules.{u} A).FullSubcategory}
    (hX : additiveClosure he.finiteProjectiveSpan X) (f : X ⟶ Y) (x : X.obj) :
    f.hom.hom x ∈ TauCeti.Module.trace A (Ideal.span {e} : Ideal A) Y.obj := by
  obtain ⟨n, a, b, hab⟩ := additiveClosure_iff_exists_sum_comp_eq_id.mp hX
  have hcomp : f = ∑ j, a j ≫ (b j ≫ f) :=
    calc f = 𝟙 X ≫ f := (Category.id_comp f).symm
      _ = (∑ j, a j ≫ b j) ≫ f := by rw [hab]
      _ = ∑ j, a j ≫ (b j ≫ f) := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ ↦ Category.assoc _ _ _
  have hfx : f.hom.hom x = ∑ j, (b j ≫ f).hom.hom ((a j).hom.hom x) := by
    have happ := congrArg (fun g : X ⟶ Y ↦ g.hom.hom x) hcomp
    rw [sum_hom_hom, LinearMap.sum_apply] at happ
    simpa only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp,
      LinearMap.comp_apply] using happ
  rw [hfx]
  exact Submodule.sum_mem _ fun j _ ↦
    TauCeti.Module.range_le_trace (b j ≫ f).hom.hom ⟨(a j).hom.hom x, rfl⟩

/-- **Order dictionary between `add(Ae)` and `AeA`**: for idempotents `e, e'`,
`add(Ae') ≤ add(Ae)` in `proj A` if and only if `Ae'A ≤ AeA`. -/
theorem _root_.IsIdempotentElem.additiveClosure_finiteProjectiveSpan_le_iff {e e' : A}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e') :
    additiveClosure he'.finiteProjectiveSpan ≤ additiveClosure he.finiteProjectiveSpan ↔
      TwoSidedIdeal.span {e'} ≤ TwoSidedIdeal.span {e} := by
  rw [additiveClosure_le_iff]
  constructor
  · intro h
    let incl : he'.finiteProjectiveSpan ⟶ FiniteProjectiveModules.of A A :=
      ObjectProperty.homMk (ModuleCat.ofHom (Ideal.span {e'} : Ideal A).subtype)
    have hmem := mem_trace_of_additiveClosure he h incl (spanSingletonGenerator e')
    have hval : (incl.hom.hom (spanSingletonGenerator e') : A) = e' := by simp [incl]
    rw [hval, he.moduleTrace_span_singleton] at hmem
    exact TwoSidedIdeal.span_le.mpr
      (Set.singleton_subset_iff.mpr (TwoSidedIdeal.mem_asIdeal.mp hmem))
  · intro h
    obtain ⟨n, a, b, hab⟩ := TwoSidedIdeal.mem_span_singleton_iff_exists_sum.mp
      (h (TwoSidedIdeal.subset_span rfl))
    rw [additiveClosure_iff_exists_sum_comp_eq_id]
    let fA (j : Fin n) : he'.finiteProjectiveSpan.obj ⟶ he.finiteProjectiveSpan.obj :=
      ModuleCat.ofHom (cornerToSpanSingletonHom (k := ℕ) ⟨e' * a j * e, by
        rw [cornerSubmodule_def, LinearMap.mem_range]
        exact ⟨a j, by simp [LinearMap.mulLeftRight_apply, mul_assoc]⟩⟩)
    let fB (j : Fin n) : he.finiteProjectiveSpan.obj ⟶ he'.finiteProjectiveSpan.obj :=
      ModuleCat.ofHom (cornerToSpanSingletonHom (k := ℕ) ⟨e * b j * e', by
        rw [cornerSubmodule_def, LinearMap.mem_range]
        exact ⟨b j, by simp [LinearMap.mulLeftRight_apply, mul_assoc]⟩⟩)
    refine ⟨n, fun j ↦ ObjectProperty.homMk (fA j), fun j ↦ ObjectProperty.homMk (fB j), ?_⟩
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_))
    dsimp only
    rw [sum_homMk_comp_apply fA fB x, Submodule.coe_sum]
    have hx : (x : A) * e' = x := (mem_span_singleton_iff_mul_eq_self he').mp x.property
    calc ∑ j, (((fB j).hom ((fA j).hom x) : (Ideal.span {e'} : Ideal A)) : A)
        = ∑ j, (x : A) * (e' * a j * e) * (e * b j * e') := by simp [fA, fB]
      _ = (x : A) * (∑ j, a j * e * b j) * e' := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc (x : A) * (e' * a j * e) * (e * b j * e')
              = ((x : A) * e') * (a j * (e * e) * b j) * e' := by simp only [mul_assoc]
            _ = (x : A) * (a j * e * b j) * e' := by rw [hx, he.eq]
      _ = (x : A) * e' * e' := by rw [hab]
      _ = x := by rw [hx, hx]

/-- `add(Ae) = ⊤` in `proj A` if and only if `AeA = ⊤`. -/
theorem _root_.IsIdempotentElem.additiveClosure_finiteProjectiveSpan_eq_top_iff {e : A}
    (he : IsIdempotentElem e) :
    additiveClosure he.finiteProjectiveSpan = ⊤ ↔ TwoSidedIdeal.span {e} = ⊤ := by
  have h1 : additiveClosure (IsIdempotentElem.one : IsIdempotentElem (1 : A)).finiteProjectiveSpan =
      ⊤ := by
    refine eq_top_iff.mpr fun X _ ↦ ?_
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A X.obj
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    let e1 : (Ideal.span {(1 : A)} : Ideal A) ≃ₗ[A] A :=
      (LinearEquiv.ofEq _ _ Ideal.span_singleton_one).trans Submodule.topEquiv
    rw [additiveClosure_iff_exists_sum_comp_eq_id]
    let a (j : Fin n) :
        X.obj ⟶ (IsIdempotentElem.one : IsIdempotentElem (1 : A)).finiteProjectiveSpan.obj :=
      ModuleCat.ofHom (e1.symm.toLinearMap ∘ₗ LinearMap.proj j ∘ₗ s)
    let b (j : Fin n) :
        (IsIdempotentElem.one : IsIdempotentElem (1 : A)).finiteProjectiveSpan.obj ⟶ X.obj :=
      ModuleCat.ofHom (f ∘ₗ LinearMap.single A (fun _ ↦ A) j ∘ₗ e1.toLinearMap)
    refine ⟨n, fun j ↦ ObjectProperty.homMk (a j), fun j ↦ ObjectProperty.homMk (b j),
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))⟩
    have hsum : ∑ j : Fin n, LinearMap.single A (fun _ ↦ A) j (s x j) = s x := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    dsimp only
    rw [sum_homMk_comp_apply a b x]
    simp only [a, b, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.proj_apply, LinearEquiv.apply_symm_apply, ← map_sum, hsum]
    exact LinearMap.congr_fun hs x
  have hspan1 : TwoSidedIdeal.span {(1 : A)} = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    simpa using TwoSidedIdeal.mul_mem_left _ x _ (TwoSidedIdeal.subset_span (Set.mem_singleton 1))
  rw [← h1, le_antisymm_iff]
  have hle1 := he.additiveClosure_finiteProjectiveSpan_le_iff
    (IsIdempotentElem.one : IsIdempotentElem (1 : A))
  have hle2 :=
    (IsIdempotentElem.one : IsIdempotentElem (1 : A)).additiveClosure_finiteProjectiveSpan_le_iff he
  rw [hspan1] at hle1 hle2
  rw [hle1, hle2, top_le_iff]
  simp

/-- `add(Ae) = IsZero` in `proj A` if and only if `AeA = ⊥`. -/
theorem _root_.IsIdempotentElem.additiveClosure_finiteProjectiveSpan_eq_isZero_iff {e : A}
    (he : IsIdempotentElem e) :
    additiveClosure he.finiteProjectiveSpan = IsZero ↔ TwoSidedIdeal.span {e} = ⊥ := by
  have h0 :
      additiveClosure (IsIdempotentElem.zero : IsIdempotentElem (0 : A)).finiteProjectiveSpan =
      IsZero := by
    ext X
    rw [additiveClosure_iff_exists_sum_comp_eq_id]
    constructor
    · rintro ⟨n, a, b, hab⟩
      refine (IsZero.iff_id_eq_zero X).mpr ?_
      rw [← hab]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
      have hz : (a j).hom.hom x = 0 := Subtype.ext <|
        Ideal.mem_bot.mp (Ideal.span_singleton_zero (α := A) ▸ ((a j).hom.hom x).property)
      simp only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
        hz, map_zero]
      rfl
    · intro hX
      refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
      simpa using ((IsZero.iff_id_eq_zero X).mp hX).symm
  have hspan0 : TwoSidedIdeal.span {(0 : A)} = ⊥ := TwoSidedIdeal.span_singleton_eq_bot_iff.mpr rfl
  rw [← h0, le_antisymm_iff]
  have hle1 := he.additiveClosure_finiteProjectiveSpan_le_iff
    (IsIdempotentElem.zero : IsIdempotentElem (0 : A))
  have hle2 :=
    (IsIdempotentElem.zero : IsIdempotentElem (0 : A)).additiveClosure_finiteProjectiveSpan_le_iff
      he
  rw [hspan0] at hle1 hle2
  rw [hle1, hle2, le_bot_iff]
  simp

/-! ### Right rejectivity criterion (Tsukamoto Proposition 3.16) -/

/-- The trace of `Ae` in a finite power `Fin m → A` is the product of copies of `AeA`. -/
private theorem trace_span_singleton_pi {e : A} (he : IsIdempotentElem e) (m : ℕ) :
    TauCeti.Module.trace A (Ideal.span {e} : Ideal A) (Fin m → A) =
      Submodule.pi Set.univ fun _ : Fin m ↦ (TwoSidedIdeal.span {e}).asIdeal := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.Module.trace_le_iff]
    rintro f _ ⟨x, rfl⟩ j _
    rw [← he.moduleTrace_span_singleton]
    exact TauCeti.Module.range_le_trace ((LinearMap.proj j).comp f) ⟨x, rfl⟩
  · intro v hv
    have hvsum : v = ∑ j : Fin m, LinearMap.single A (fun _ ↦ A) j (v j) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hvsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hvj : v j ∈ TauCeti.Module.trace A (Ideal.span {e} : Ideal A) A :=
      he.moduleTrace_span_singleton.symm ▸ hv j trivial
    exact TauCeti.Module.map_trace_le (LinearMap.single A (fun _ ↦ A) j) ⟨v j, hvj, rfl⟩

/-- When `AeA` is finitely generated and projective as a left `A`-module, it lies in `add(Ae)`. -/
private theorem additiveClosure_twoSidedSpan {e : A} (he : IsIdempotentElem e)
    [Module.Finite A (TwoSidedIdeal.span {e})]
    [Module.Finite A (TwoSidedIdeal.span {e}).asIdeal]
    [Module.Projective A (TwoSidedIdeal.span {e}).asIdeal] :
    additiveClosure he.finiteProjectiveSpan
      (FiniteProjectiveModules.of A (TwoSidedIdeal.span {e}).asIdeal) := by
  obtain ⟨n, q, hq⟩ := TwoSidedIdeal.exists_surjective_pi_span_singleton_to_twoSidedSpan e
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  rw [additiveClosure_iff_exists_sum_comp_eq_id]
  let a (j : Fin n) :
      (FiniteProjectiveModules.of A (TwoSidedIdeal.span {e}).asIdeal).obj ⟶
        he.finiteProjectiveSpan.obj :=
    ModuleCat.ofHom (LinearMap.proj j ∘ₗ s)
  let b (j : Fin n) :
      he.finiteProjectiveSpan.obj ⟶
        (FiniteProjectiveModules.of A (TwoSidedIdeal.span {e}).asIdeal).obj :=
    ModuleCat.ofHom (q ∘ₗ LinearMap.single A (fun _ ↦ (Ideal.span {e} : Ideal A)) j)
  refine ⟨n, fun j ↦ ObjectProperty.homMk (a j), fun j ↦ ObjectProperty.homMk (b j),
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))⟩
  have hsum : ∑ j : Fin n, LinearMap.single A (fun _ ↦ (Ideal.span {e} : Ideal A)) j (s x j) =
      s x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  dsimp only
  rw [sum_homMk_comp_apply a b x]
  simp only [a, b, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.proj_apply, ← map_sum, hsum]
  exact LinearMap.congr_fun hs x

/-- When `AeA` is finitely generated and projective as a left `A`-module, for every `M` in `proj A`
the trace `trace_A(Ae, M)` is finitely generated, projective, and lies in `add(Ae)`. -/
private theorem exists_trace_in_additiveClosure {e : A} (he : IsIdempotentElem e)
    [Module.Finite A (TwoSidedIdeal.span {e})] [Module.Projective A (TwoSidedIdeal.span {e})]
    (M : (finiteProjectiveModules.{u} A).FullSubcategory) :
    let T := TauCeti.Module.trace A (Ideal.span {e} : Ideal A) M.obj
    ∃ (hfin : Module.Finite A T) (hproj : Module.Projective A T),
      additiveClosure he.finiteProjectiveSpan
        (⟨ModuleCat.of A T, finiteProjectiveModules_iff.mpr ⟨hfin, hproj⟩⟩) := by
  intro T
  have : Module.Finite A (TwoSidedIdeal.span {e}).asIdeal :=
    Module.Finite.equiv (TwoSidedIdeal.asIdealLinearEquiv _)
  have : Module.Projective A (TwoSidedIdeal.span {e}).asIdeal :=
    Module.Projective.of_equiv' (TwoSidedIdeal.asIdealLinearEquiv _)
  obtain ⟨m, r, hr⟩ := Module.Finite.exists_fin' A M.obj
  obtain ⟨i, hi⟩ := Module.projective_lifting_property r LinearMap.id hr
  let P : Submodule A (Fin m → A) := TauCeti.Module.trace A (Ideal.span {e} : Ideal A) (Fin m → A)
  let eP : P ≃ₗ[A] (Fin m → (TwoSidedIdeal.span {e}).asIdeal) :=
    (LinearEquiv.ofEq P _ (trace_span_singleton_pi he m)).trans
      { toFun x j := ⟨x.val j, x.property j trivial⟩
        invFun v := ⟨fun j ↦ (v j).val, fun j _ ↦ (v j).property⟩
        map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
  let iT : T →ₗ[A] (Fin m → (TwoSidedIdeal.span {e}).asIdeal) :=
    eP.toLinearMap.comp (i.restrict fun _ hx ↦ TauCeti.Module.map_trace_le i ⟨_, hx, rfl⟩)
  let rT : (Fin m → (TwoSidedIdeal.span {e}).asIdeal) →ₗ[A] T :=
    (r.restrict fun _ hx ↦ TauCeti.Module.map_trace_le r ⟨_, hx, rfl⟩).comp eP.symm.toLinearMap
  have hri : rT.comp iT = LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hi x.val)
  have hT_fin : Module.Finite A T := Module.Finite.of_surjective rT
    (Function.RightInverse.surjective (LinearMap.congr_fun hri))
  have hT_proj : Module.Projective A T := Module.Projective.of_split iT rT hri
  let X : (finiteProjectiveModules.{u} A).FullSubcategory := FiniteProjectiveModules.of A T
  refine ⟨hT_fin, hT_proj, (additiveClosure_le_iff.mpr (additiveClosure_twoSidedSpan he)) _ ?_⟩
  rw [additiveClosure_iff_exists_sum_comp_eq_id]
  let a (j : Fin m) : X.obj ⟶ (FiniteProjectiveModules.of A (TwoSidedIdeal.span {e}).asIdeal).obj :=
    ModuleCat.ofHom (LinearMap.proj j ∘ₗ iT)
  let b (j : Fin m) : (FiniteProjectiveModules.of A (TwoSidedIdeal.span {e}).asIdeal).obj ⟶ X.obj :=
    ModuleCat.ofHom (rT ∘ₗ LinearMap.single A (fun _ ↦ (TwoSidedIdeal.span {e}).asIdeal) j)
  refine ⟨m, fun j ↦ ObjectProperty.homMk (a j), fun j ↦ ObjectProperty.homMk (b j),
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))⟩
  have hsum : ∑ j : Fin m, LinearMap.single A (fun _ ↦ (TwoSidedIdeal.span {e}).asIdeal) j
      (iT x j) = iT x := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  dsimp only
  rw [sum_homMk_comp_apply a b x]
  simp only [a, b, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.proj_apply, ← map_sum, hsum]
  exact LinearMap.congr_fun hri x

/-- When `AeA` is finitely generated and projective as a left `A`-module, for every `M` in `proj A`
the trace `trace_A(Ae, M)` gives a monic right `add(Ae)`-approximation of `M`. -/
private theorem exists_rightApproximation_trace {e : A} (he : IsIdempotentElem e)
    [Module.Finite A (TwoSidedIdeal.span {e})] [Module.Projective A (TwoSidedIdeal.span {e})]
    (M : (finiteProjectiveModules.{u} A).FullSubcategory) :
    ∃ (X : (finiteProjectiveModules.{u} A).FullSubcategory) (f : X ⟶ M),
      (additiveClosure he.finiteProjectiveSpan).IsRightApproximation f ∧ Mono f := by
  let T : Submodule A M.obj := TauCeti.Module.trace A (Ideal.span {e} : Ideal A) M.obj
  obtain ⟨hfin, hproj, hX_mem⟩ := exists_trace_in_additiveClosure he M
  let X : (finiteProjectiveModules.{u} A).FullSubcategory := FiniteProjectiveModules.of A T
  let f : X ⟶ M := ObjectProperty.homMk (ModuleCat.ofHom T.subtype)
  refine ⟨X, f, IsRightApproximation.mk hX_mem fun {Y} hY g ↦ ?_,
    (FiniteProjectiveModules.mono_iff_injective f).mpr T.injective_subtype⟩
  exact ⟨ObjectProperty.homMk (ModuleCat.ofHom
    (g.hom.hom.codRestrict T (mem_trace_of_additiveClosure he hY g))),
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))⟩

/-- **Tsukamoto's Proposition 3.16 (right-rejective half)**: for an idempotent `e` of any ring `A`,
`add(Ae)` is right rejective in `proj A` if and only if `AeA` is finitely generated and projective
as a left `A`-module. -/
theorem _root_.IsIdempotentElem.isRightRejective_additiveClosure_iff {e : A}
    (he : IsIdempotentElem e) :
    (additiveClosure he.finiteProjectiveSpan).IsRightRejective ↔
      Module.Finite A (TwoSidedIdeal.span {e}) ∧ Module.Projective A (TwoSidedIdeal.span {e}) := by
  rw [isRightRejective_iff_forall_exists_isRightApproximation_and_mono]
  constructor
  · intro h
    obtain ⟨X, f, hf, hmono⟩ := h (FiniteProjectiveModules.of A A)
    have hinj : Function.Injective f.hom.hom :=
      (FiniteProjectiveModules.mono_iff_injective f).mp hmono
    have hrange : LinearMap.range f.hom.hom = (TwoSidedIdeal.span {e}).asIdeal := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        rw [← he.moduleTrace_span_singleton]
        exact mem_trace_of_additiveClosure he hf.prop f x
      · rw [← he.moduleTrace_span_singleton, TauCeti.Module.trace_le_iff]
        intro g
        obtain ⟨k, hk⟩ := hf.factors (additiveClosure_self he.finiteProjectiveSpan)
          (ObjectProperty.homMk (ModuleCat.ofHom g) :
            he.finiteProjectiveSpan ⟶ FiniteProjectiveModules.of A A)
        rintro _ ⟨x, rfl⟩
        exact ⟨k.hom.hom x, congrArg
          (fun φ : he.finiteProjectiveSpan ⟶ FiniteProjectiveModules.of A A ↦ φ.hom.hom x) hk⟩
    let equiv : X.obj ≃ₗ[A] TwoSidedIdeal.span {e} :=
      (LinearEquiv.ofInjective f.hom.hom hinj).trans
        ((LinearEquiv.ofEq _ _ hrange).trans (TwoSidedIdeal.asIdealLinearEquiv _).symm)
    exact ⟨Module.Finite.equiv equiv, Module.Projective.of_equiv' equiv⟩
  · rintro ⟨_, _⟩ M
    exact exists_rightApproximation_trace he M

/-- Over a left Noetherian ring `A`, `add(Ae)` is right rejective in `proj A` if and only if
`AeA` is projective as a left `A`-module. -/
theorem _root_.IsIdempotentElem.isRightRejective_additiveClosure_iff_projective [IsNoetherianRing A]
    {e : A} (he : IsIdempotentElem e) :
    (additiveClosure he.finiteProjectiveSpan).IsRightRejective ↔
      Module.Projective A (TwoSidedIdeal.span {e}) := by
  have : Module.Finite A (TwoSidedIdeal.span {e}) :=
    Module.Finite.equiv (TwoSidedIdeal.asIdealLinearEquiv _).symm
  rw [he.isRightRejective_additiveClosure_iff, and_iff_right this]

/-! ### Regular duality and left rejectivity (Tsukamoto Proposition 3.16, dual) -/

/-- The regular dual `Hom_A(Ae, A)` of a principal projective left ideal is the principal
projective right ideal `eA` (i.e., `Aᵐᵒᵖ · op e`). -/
def _root_.IsIdempotentElem.dualSpanSingletonEquiv {e : A} (he : IsIdempotentElem e) :
    Module.Dual A (Ideal.span {e} : Ideal A) ≃ₗ[Aᵐᵒᵖ] (Ideal.span {MulOpposite.op e} : Ideal Aᵐᵒᵖ)
    where
  toFun φ := ⟨MulOpposite.op (φ (spanSingletonGenerator e)),
    (mem_span_singleton_iff_mul_eq_self he.op).mpr <| by
      rw [← MulOpposite.op_mul]
      congr 1
      have h : e • spanSingletonGenerator e = spanSingletonGenerator e :=
        Subtype.ext (by simp [he.eq])
      simpa only [map_smul, smul_eq_mul] using congrArg φ h⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' r φ := Subtype.ext (by
    change MulOpposite.op ((r • φ) (spanSingletonGenerator e)) =
      r * MulOpposite.op (φ (spanSingletonGenerator e))
    rw [← MulOpposite.op_unop r, ← MulOpposite.op_mul]
    rfl)
  invFun x := (LinearMap.toSpanSingleton A A x.val.unop).comp (Ideal.span {e} : Ideal A).subtype
  left_inv φ := LinearMap.ext fun y ↦ by
    have hy : y = (y : A) • spanSingletonGenerator e := (smul_spanSingletonGenerator he y).symm
    conv_rhs => rw [hy, map_smul, smul_eq_mul]
    rfl
  right_inv x := Subtype.ext <| by
    have hx := (mem_span_singleton_iff_mul_eq_self he.op).mp x.property
    have hxu : e * x.val.unop = x.val.unop := by
      apply MulOpposite.op_injective
      simpa [MulOpposite.op_mul] using hx
    simpa [coe_spanSingletonGenerator] using congrArg MulOpposite.op hxu

/-- Comparison of `proj Aᵐᵒᵖ` with `ModCat.proj (SingleObj Aᵐᵒᵖ)ᵒᵖ`. -/
private noncomputable def finiteProjectiveModulesOpEquivProjOp (A : Type u) [Ring A] :
    (finiteProjectiveModules.{u} Aᵐᵒᵖ).FullSubcategory ≌
      (ModCat.proj (SingleObj Aᵐᵒᵖ)ᵒᵖ).FullSubcategory :=
  (moduleCatMulOppositeEquivModCatOp A).congrFullSubcategory <| by
    let e := SingleObj.mulOppositeEquiv Aᵐᵒᵖ
    have : e.op.functor.Additive := inferInstanceAs e.functor.op.Additive
    ext M
    rw [ObjectProperty.prop_inverseImage_iff, moduleCatMulOppositeEquivModCatOp,
      Equivalence.trans_functor, Functor.comp_obj,
      ModCat.proj_iff_projective_and_isFinitelyPresentable]
    simp only [Equivalence.map_projective_iff, isCardinalPresentable_iff_of_isEquivalence]
    rw [← (moduleCatEquivModCat Aᵐᵒᵖ).map_projective_iff,
      ← isCardinalPresentable_iff_of_isEquivalence (F := (moduleCatEquivModCat Aᵐᵒᵖ).functor)
        (κ := Cardinal.aleph0),
      ← ModCat.proj_iff_projective_and_isFinitelyPresentable,
      ModCat.proj_iff, ModuleCat.projective_moduleCatEquivModCat_functor_obj_iff,
      ModuleCat.isFinitelyGeneratedFunctor_moduleCatEquivModCat_iff, finiteProjectiveModules_iff]
    exact (and_congr (IsProjective.iff_projective (R := Aᵐᵒᵖ) M).symm Iff.rfl).trans and_comm

private theorem finiteProjectiveModulesOpEquivProjOp_functor_map_hom
    {Q₁ Q₂ : (finiteProjectiveModules.{u} Aᵐᵒᵖ).FullSubcategory} (f : Q₁ ⟶ Q₂) :
    ((finiteProjectiveModulesOpEquivProjOp A).functor.map f).hom =
      (moduleCatMulOppositeEquivModCatOp A).functor.map f.hom :=
  rfl

/-- The regular dual `Hom_A(P, A)` of a finitely generated projective left `A`-module is finitely
generated and projective over `Aᵐᵒᵖ`. -/
theorem finiteProjectiveModules_dual (P : (finiteProjectiveModules.{u} A).FullSubcategory) :
    finiteProjectiveModules.{u} Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj)) := by
  let M : ModCat.{u} (SingleObj Aᵐᵒᵖ)ᵒᵖ :=
    (moduleCatMulOppositeEquivModCatOp A).functor.obj (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj))
  have hMod : ModCat.proj (SingleObj Aᵐᵒᵖ)ᵒᵖ M :=
    (ModCat.proj _).prop_of_iso (finiteProjectiveModulesEquivProjDualIso A P).symm
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
        (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).property
  let Q := (finiteProjectiveModulesOpEquivProjOp A).inverse.obj ⟨M, hMod⟩
  have hFiso : (moduleCatMulOppositeEquivModCatOp A).functor.obj Q.obj ≅
      (moduleCatMulOppositeEquivModCatOp A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj)) :=
    (ModCat.proj _).ι.mapIso ((finiteProjectiveModulesOpEquivProjOp A).counitIso.app ⟨M, hMod⟩)
  have hiso : Q.obj ≅ ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj) :=
    (Functor.FullyFaithful.ofFullyFaithful
      (moduleCatMulOppositeEquivModCatOp A).functor).preimageIso hFiso
  exact (finiteProjectiveModules Aᵐᵒᵖ).prop_of_iso hiso Q.property

/-- The regular dual functor `Hom_A(-, A) : (proj A)ᵒᵖ ⥤ proj Aᵐᵒᵖ`. -/
@[expose] noncomputable def finiteProjectiveModulesDualFunctor (A : Type u) [Ring A] :
    (finiteProjectiveModules.{u} A).FullSubcategoryᵒᵖ ⥤
      (finiteProjectiveModules.{u} Aᵐᵒᵖ).FullSubcategory where
  obj P := ⟨ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.unop.obj), finiteProjectiveModules_dual P.unop⟩
  map u := ObjectProperty.homMk (ModuleCat.ofHom (u.unop.hom.hom.lcomp Aᵐᵒᵖ A))
  map_id _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

instance (A : Type u) [Ring A] : (finiteProjectiveModulesDualFunctor A).Additive where
  map_add {X Y} f g := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext ?_)
    rw [add_hom_hom]
    dsimp only [finiteProjectiveModulesDualFunctor]
    simp only [ObjectProperty.homMk_hom, ModuleCat.hom_ofHom, unop_add, add_hom_hom]
    exact LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
      simp [LinearMap.lcomp_apply, LinearMap.add_apply]; rfl

private noncomputable def finiteProjectiveModulesDualFunctorCompOpIso (A : Type u) [Ring A] :
    finiteProjectiveModulesDualFunctor A ⋙ (finiteProjectiveModulesOpEquivProjOp A).functor ≅
      (finiteProjectiveModulesEquivProj A).functor.op ⋙ ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ) :=
  NatIso.ofComponents
    (fun P ↦ (ModCat.proj _).isoMk (finiteProjectiveModulesEquivProjDualIso A P.unop))
    (fun {P Q} u ↦ by
      refine ObjectProperty.hom_ext _ ?_
      dsimp only [Functor.comp_map, Functor.op_map, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.isoMk_hom, finiteProjectiveModulesDualFunctor, ObjectProperty.homMk_hom]
      rw [finiteProjectiveModulesOpEquivProjOp_functor_map_hom]
      exact finiteProjectiveModulesEquivProjDualIso_hom_naturality A u.unop)

instance (A : Type u) [Ring A] : (finiteProjectiveModulesDualFunctor A).IsEquivalence := by
  have : (finiteProjectiveModulesDualFunctor A ⋙
      (finiteProjectiveModulesOpEquivProjOp A).functor).IsEquivalence :=
    Functor.isEquivalence_of_iso (finiteProjectiveModulesDualFunctorCompOpIso A).symm
  exact Functor.isEquivalence_of_comp_right (finiteProjectiveModulesDualFunctor A)
    (finiteProjectiveModulesOpEquivProjOp A).functor

/-- **Regular duality on finitely generated projectives**: `Hom_A(-, A)` defines an additive
equivalence `(proj A)ᵒᵖ ≌ proj Aᵐᵒᵖ`. -/
noncomputable def finiteProjectiveModulesDualEquiv (A : Type u) [Ring A] :
    (finiteProjectiveModules.{u} A).FullSubcategoryᵒᵖ ≌
      (finiteProjectiveModules.{u} Aᵐᵒᵖ).FullSubcategory :=
  (finiteProjectiveModulesDualFunctor A).asEquivalence

@[simp]
theorem finiteProjectiveModulesDualEquiv_functor (A : Type u) [Ring A] :
    (finiteProjectiveModulesDualEquiv A).functor = finiteProjectiveModulesDualFunctor A := by
  unfold finiteProjectiveModulesDualEquiv
  rfl

/-- A morphism of finitely generated projective modules is an epimorphism in `proj A` if and only
if its regular dual `Hom_A(-, A)` is injective. -/
theorem FiniteProjectiveModules.epi_iff_injective_lcomp
    {X Y : (finiteProjectiveModules.{u} A).FullSubcategory} (f : X ⟶ Y) :
    Epi f ↔ Function.Injective (f.hom.hom.lcomp Aᵐᵒᵖ A) := by
  rw [← op_mono_iff, ← (finiteProjectiveModulesDualEquiv A).functor.mono_map_iff_mono,
    FiniteProjectiveModules.mono_iff_injective]
  rfl

/-- Regular duality pulls back `add(Aᵐᵒᵖ · op e)` to `(add(Ae))ᵒᵖ`. -/
private theorem inverseImage_dualEquiv_additiveClosure {e : A} (he : IsIdempotentElem e) :
    (additiveClosure he.op.finiteProjectiveSpan).inverseImage
        (finiteProjectiveModulesDualEquiv A).functor =
      (additiveClosure he.finiteProjectiveSpan).op := by
  let E := finiteProjectiveModulesDualEquiv A
  have hiso : E.functor.obj (op he.finiteProjectiveSpan) ≅ he.op.finiteProjectiveSpan :=
    (finiteProjectiveModules Aᵐᵒᵖ).isoMk he.dualSpanSingletonEquiv.toModuleIso
  ext P
  rw [ObjectProperty.prop_inverseImage_iff, ObjectProperty.op_iff,
    additiveClosure_iff_exists_sum_comp_eq_id, additiveClosure_iff_exists_sum_comp_eq_id]
  constructor
  · rintro ⟨n, a, b, hab⟩
    refine ⟨n,
      fun j ↦ (E.functor.preimage (hiso.hom ≫ b j)).unop,
      fun j ↦ (E.functor.preimage (a j ≫ hiso.inv)).unop, ?_⟩
    apply Quiver.Hom.op_inj
    apply E.functor.map_injective
    simp only [op_sum, E.functor.map_sum, op_comp, E.functor.map_comp,
      Quiver.Hom.op_unop, Functor.map_preimage, op_id, E.functor.map_id]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hab
  · rintro ⟨n, a, b, hab⟩
    refine ⟨n,
      fun j ↦ E.functor.map (b j).op ≫ hiso.hom,
      fun j ↦ hiso.inv ≫ E.functor.map (a j).op, ?_⟩
    have hcomp : ∑ j, (E.functor.map (b j).op ≫ hiso.hom) ≫ hiso.inv ≫ E.functor.map (a j).op =
        E.functor.map (∑ j, a j ≫ b j).op := by
      rw [op_sum, E.functor.map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Category.assoc]
    rw [hcomp, hab, op_id, E.functor.map_id]

/-- **Tsukamoto's Proposition 3.16 (left-rejective half)**: for an idempotent `e` of any ring `A`,
`add(Ae)` is left rejective in `proj A` if and only if `AeA` is finitely generated and projective
as a right `A`-module (i.e., as a left `Aᵐᵒᵖ`-module). -/
theorem _root_.IsIdempotentElem.isLeftRejective_additiveClosure_iff {e : A}
    (he : IsIdempotentElem e) :
    (additiveClosure he.finiteProjectiveSpan).IsLeftRejective ↔
      Module.Finite Aᵐᵒᵖ (TwoSidedIdeal.span {MulOpposite.op e}) ∧
        Module.Projective Aᵐᵒᵖ (TwoSidedIdeal.span {MulOpposite.op e}) := by
  rw [← isRightRejective_op_iff, ← inverseImage_dualEquiv_additiveClosure he,
    isRightRejective_inverseImage_iff, he.op.isRightRejective_additiveClosure_iff]

/-- Over a right Noetherian ring `A`, `add(Ae)` is left rejective in `proj A` if and only if
`AeA` is projective as a right `A`-module. -/
theorem _root_.IsIdempotentElem.isLeftRejective_additiveClosure_iff_projective
    [IsNoetherianRing Aᵐᵒᵖ] {e : A} (he : IsIdempotentElem e) :
    (additiveClosure he.finiteProjectiveSpan).IsLeftRejective ↔
      Module.Projective Aᵐᵒᵖ (TwoSidedIdeal.span {MulOpposite.op e}) := by
  have : Module.Finite Aᵐᵒᵖ (TwoSidedIdeal.span {MulOpposite.op e}) :=
    Module.Finite.equiv (TwoSidedIdeal.asIdealLinearEquiv _).symm
  rw [he.isLeftRejective_additiveClosure_iff, and_iff_right this]

/-! ### Cosemisimplicity criterion (Tsukamoto Lemma 3.18) -/

private theorem ringEquiv_jacobson_eq_bot_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.jacobson R = ⊥ ↔ Ring.jacobson S = ⊥ := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have hmap : (Ring.jacobson R).map e.toRingHom = Ring.jacobson S := by
    rw [Ideal.map_eq_submodule_map]
    exact Module.map_jacobson_of_bijective (f := e.toRingHom.toSemilinearMap) e.bijective
  rw [← hmap, Ideal.map_eq_bot_iff_of_injective (f := e.toRingHom) e.injective]

/-- Every object in the ideal quotient of `add(M)` by `add(N)` has its identity written as a
finite sum of morphisms factoring through `M`. -/
theorem exists_sum_comp_eq_id_quotient
    (M N : (finiteProjectiveModules.{u} A).FullSubcategory)
    (Y : ((additiveClosure N).inverseImage (additiveClosure M).ι).factorIdeal.Quotient) :
    ∃ (n : ℕ)
      (a : Fin n → (Y ⟶ ((additiveClosure N).inverseImage
        (additiveClosure M).ι).factorIdeal.quotientFunctor.obj ⟨M, additiveClosure_self M⟩))
      (b : Fin n → (((additiveClosure N).inverseImage
        (additiveClosure M).ι).factorIdeal.quotientFunctor.obj ⟨M, additiveClosure_self M⟩ ⟶ Y)),
      ∑ j, a j ≫ b j = 𝟙 Y := by
  let X := additiveClosure M
  let F := ((additiveClosure N).inverseImage X.ι).factorIdeal.quotientFunctor
  let G : X.FullSubcategory := ⟨M, additiveClosure_self M⟩
  obtain ⟨n, a, b, hab⟩ := additiveClosure_iff_exists_sum_comp_eq_id.mp Y.as.property
  refine ⟨n, fun j ↦ F.map (ObjectProperty.homMk (a j) : Y.as ⟶ G),
    fun j ↦ F.map (ObjectProperty.homMk (b j) : G ⟶ Y.as), ?_⟩
  have hsum : ∑ j, (ObjectProperty.homMk (a j) : Y.as ⟶ G) ≫ ObjectProperty.homMk (b j) =
      𝟙 Y.as := ObjectProperty.hom_ext _ <| by
    simpa only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.id_hom, ObjectProperty.homMk_hom, hab] using
      X.ι.map_sum (fun j ↦ (ObjectProperty.homMk (a j) : Y.as ⟶ G) ≫ ObjectProperty.homMk (b j))
        Finset.univ
  calc ∑ j, F.map (ObjectProperty.homMk (a j) : Y.as ⟶ G) ≫ F.map (ObjectProperty.homMk (b j))
      = F.map (∑ j, (ObjectProperty.homMk (a j) : Y.as ⟶ G) ≫ ObjectProperty.homMk (b j)) := by
        rw [F.map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (F.map_comp _ _).symm
    _ = 𝟙 Y := by rw [hsum, F.map_id]; rfl

/-- Evaluate an endomorphism of `Ae` in `proj A` at the generator `e`. -/
private def evalSpan {e : A} (he : IsIdempotentElem e)
    (g : he.finiteProjectiveSpan ⟶ he.finiteProjectiveSpan) : A :=
  (g.hom.hom (spanSingletonGenerator e) : (Ideal.span {e} : Ideal A)).val

private theorem evalSpan_mem_twoSidedSpan_of_mem_factorIdeal {e e' : A} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e')
    (f : (⟨he.finiteProjectiveSpan, additiveClosure_self _⟩ :
      (additiveClosure he.finiteProjectiveSpan).FullSubcategory) ⟶
      ⟨he.finiteProjectiveSpan, additiveClosure_self _⟩)
    (hf : f ∈ ((additiveClosure he'.finiteProjectiveSpan).inverseImage
        (additiveClosure he.finiteProjectiveSpan).ι).factorIdeal.hom _ _) :
    evalSpan he f.hom ∈ (TwoSidedIdeal.span {e'}).asIdeal := by
  let X := additiveClosure he.finiteProjectiveSpan
  let G : X.FullSubcategory := ⟨he.finiteProjectiveSpan, additiveClosure_self _⟩
  let ev : (G ⟶ G) →+ A :=
    { toFun g := evalSpan he g.hom
      map_zero' := by simp [evalSpan]
      map_add' a b := by
        have h1 : (a + b).hom = a.hom + b.hom := by rw [← ObjectProperty.ι_map, X.ι.map_add]; rfl
        rw [evalSpan, h1, add_hom_hom, LinearMap.add_apply, Submodule.coe_add]; rfl }
  have hle : ((additiveClosure he'.finiteProjectiveSpan).inverseImage X.ι).factorIdeal.hom G G ≤
      (TwoSidedIdeal.span {e'}).asIdeal.toAddSubgroup.comap ev := by
    rw [factorIdeal_hom_le_iff]
    intro Z hZ i p
    have hmem := mem_trace_of_additiveClosure he' hZ
      (p.hom ≫ ObjectProperty.homMk (ModuleCat.ofHom (Ideal.span {e} : Ideal A).subtype) :
        Z.obj ⟶ FiniteProjectiveModules.of A A) (i.hom.hom.hom (spanSingletonGenerator e))
    rwa [he'.moduleTrace_span_singleton] at hmem
  exact hle hf

private theorem mem_factorIdeal_of_evalSpan_mem_twoSidedSpan {e e' : A} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (hle : TwoSidedIdeal.span {e'} ≤ TwoSidedIdeal.span {e})
    (f : (⟨he.finiteProjectiveSpan, additiveClosure_self _⟩ :
      (additiveClosure he.finiteProjectiveSpan).FullSubcategory) ⟶
      ⟨he.finiteProjectiveSpan, additiveClosure_self _⟩)
    (hf : evalSpan he f.hom ∈ (TwoSidedIdeal.span {e'}).asIdeal) :
    f ∈ ((additiveClosure he'.finiteProjectiveSpan).inverseImage
        (additiveClosure he.finiteProjectiveSpan).ι).factorIdeal.hom _ _ := by
  let X := additiveClosure he.finiteProjectiveSpan
  let Q := (additiveClosure he'.finiteProjectiveSpan).inverseImage X.ι
  let G : X.FullSubcategory := ⟨he.finiteProjectiveSpan, additiveClosure_self _⟩
  obtain ⟨m, r, s, hrs⟩ := TwoSidedIdeal.mem_span_singleton_iff_exists_sum.mp
    (TwoSidedIdeal.mem_asIdeal.mp hf)
  have hZ' : X he'.finiteProjectiveSpan :=
    (he.additiveClosure_finiteProjectiveSpan_le_iff he').mpr hle _ (additiveClosure_self _)
  let Z' : X.FullSubcategory := ⟨he'.finiteProjectiveSpan, hZ'⟩
  let fA (j : Fin m) : he.finiteProjectiveSpan.obj ⟶ he'.finiteProjectiveSpan.obj :=
    ModuleCat.ofHom (cornerToSpanSingletonHom (k := ℕ) ⟨e * r j * e', by
      rw [cornerSubmodule_def, LinearMap.mem_range]; exact ⟨r j, by simp [mul_assoc]⟩⟩)
  let fB (j : Fin m) : he'.finiteProjectiveSpan.obj ⟶ he.finiteProjectiveSpan.obj :=
    ModuleCat.ofHom (cornerToSpanSingletonHom (k := ℕ) ⟨e' * s j * e, by
      rw [cornerSubmodule_def, LinearMap.mem_range]; exact ⟨s j, by simp [mul_assoc]⟩⟩)
  let a (j : Fin m) : G ⟶ Z' := ObjectProperty.homMk (ObjectProperty.homMk (fA j))
  let b (j : Fin m) : Z' ⟶ G := ObjectProperty.homMk (ObjectProperty.homMk (fB j))
  have hsum : ∑ j, a j ≫ b j = f := by
    refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext fun y ↦ Subtype.ext ?_)))
    have h1 : (∑ j, a j ≫ b j).hom =
        ∑ j, ObjectProperty.homMk (fA j) ≫ ObjectProperty.homMk (fB j) := by
      rw [← ObjectProperty.ι_map, X.ι.map_sum]; rfl
    rw [h1, sum_homMk_comp_apply fA fB y, Submodule.coe_sum]
    have hfy := coe_apply_eq_mul_apply_generator he f.hom.hom.hom y
    have hfe : evalSpan he f.hom * e = evalSpan he f.hom :=
      (mem_span_singleton_iff_mul_eq_self he).mp
        (f.hom.hom.hom (spanSingletonGenerator e) : (Ideal.span {e} : Ideal A)).property
    have hy : (y : A) * e = y := (mem_span_singleton_iff_mul_eq_self he).mp y.property
    calc ∑ j, (((fB j).hom ((fA j).hom y) : (Ideal.span {e} : Ideal A)) : A)
        = ∑ j, (y : A) * (e * r j * e') * (e' * s j * e) := by simp [fA, fB]
      _ = (y : A) * (∑ j, r j * e' * s j) * e := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mul_assoc, ← mul_assoc (y : A) e, hy, ← mul_assoc e' e', he'.eq]
      _ = (y : A) * (evalSpan he f.hom * e) := by rw [hrs, mul_assoc]
      _ = f.hom.hom.hom y := by rw [hfe]; exact hfy.symm
  rw [← hsum]
  exact sum_mem fun j _ ↦
    comp_mem_factorIdeal (P := Q) (Z := Z') (additiveClosure_self _) (a j) (b j)

/-- An endomorphism of `Ae` in `add(Ae)` lies in the factorization ideal of `add(Ae')` if and
only if its value at `e` lies in `Ae'A`. -/
private theorem mem_factorIdeal_self_iff_mem_twoSidedSpan {e e' : A} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (hle : TwoSidedIdeal.span {e'} ≤ TwoSidedIdeal.span {e})
    (f : (⟨he.finiteProjectiveSpan, additiveClosure_self _⟩ :
      (additiveClosure he.finiteProjectiveSpan).FullSubcategory) ⟶
      ⟨he.finiteProjectiveSpan, additiveClosure_self _⟩) :
    f ∈ ((additiveClosure he'.finiteProjectiveSpan).inverseImage
        (additiveClosure he.finiteProjectiveSpan).ι).factorIdeal.hom _ _ ↔
      evalSpan he f.hom ∈ (TwoSidedIdeal.span {e'}).asIdeal :=
  ⟨evalSpan_mem_twoSidedSpan_of_mem_factorIdeal he he' f,
    mem_factorIdeal_of_evalSpan_mem_twoSidedSpan he he' hle f⟩

/-- The opposite of the endomorphism ring of `Ae` in the quotient of `add(Ae)` by `add(Ae')` is
isomorphic to `eAe / e(Ae'A)e`. -/
private noncomputable def endQuotientOpEquivCornerQuotient {e e' : A} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (hle : TwoSidedIdeal.span {e'} ≤ TwoSidedIdeal.span {e}) :
    let X := additiveClosure he.finiteProjectiveSpan
    let Q := (additiveClosure he'.finiteProjectiveSpan).inverseImage X.ι
    let G : X.FullSubcategory := ⟨he.finiteProjectiveSpan, additiveClosure_self _⟩
    (End (Q.factorIdeal.quotientFunctor.obj G))ᵐᵒᵖ ≃+*
      (he.Corner ⧸ he.cornerIdeal (TwoSidedIdeal.span {e'}).asIdeal) := by
  intro X Q G
  let q := Q.factorIdeal.quotientFunctor
  let φ : End G →+* End (q.obj G) :=
    { toFun f := End.of (q.map f.asHom)
      map_one' := End.ext (q.map_id G)
      map_mul' f g := End.ext (q.map_comp g.asHom f.asHom)
      map_zero' := End.ext (q.map_zero G G)
      map_add' _ _ := End.ext q.map_add }
  have hφ_surj : Function.Surjective φ := fun g ↦
    let ⟨f, hf⟩ := q.map_surjective g.asHom; ⟨End.of f, End.ext hf⟩
  let eEnd : (End G)ᵐᵒᵖ ≃+* he.Corner :=
    ((RingEquiv.op (X.fullyFaithfulι.ringEquivEnd G)).trans
      (RingEquiv.op ((finiteProjectiveModules A).fullyFaithfulι.ringEquivEnd
        he.finiteProjectiveSpan))).trans
      ((RingEquiv.op (ModuleCat.endRingEquiv _)).trans he.endSpanSingletonRingEquiv)
  have heEnd_val (f : End G) : (eEnd (MulOpposite.op f)).val = evalSpan he f.asHom.hom := by
    simp only [eEnd, RingEquiv.trans_apply, RingEquiv.op_apply_apply, MulOpposite.unop_op,
      ModuleCat.endRingEquiv_apply, Functor.FullyFaithful.ringEquivEnd_apply_asHom,
      ObjectProperty.ι_map]
    rw [IsIdempotentElem.val_endSpanSingletonRingEquiv_apply]; rfl
  let ψ : he.Corner →+* (End (q.obj G))ᵐᵒᵖ := (RingHom.op φ).comp eEnd.symm.toRingHom
  have hψ_surj : Function.Surjective ψ :=
    (MulOpposite.op_surjective.comp (hφ_surj.comp MulOpposite.unop_surjective)).comp
      eEnd.symm.surjective
  have hker : RingHom.ker ψ = he.cornerIdeal (TwoSidedIdeal.span {e'}).asIdeal := by
    ext c
    obtain ⟨f, rfl⟩ := eEnd.surjective c
    induction f using MulOpposite.rec' with
    | _ f =>
      simp only [RingHom.mem_ker, ψ, RingHom.comp_apply, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply]
      have h0 : φ f = 0 ↔ f.asHom ∈ Q.factorIdeal.hom G G := by
        rw [← Q.factorIdeal.quotientFunctor_map_eq_zero_iff]
        exact ⟨fun h ↦ congrArg End.asHom h, fun h ↦ End.ext h⟩
      rw [show (RingHom.op φ) (MulOpposite.op f) = MulOpposite.op (φ f) from rfl,
        MulOpposite.op_eq_zero_iff, h0,
        mem_factorIdeal_self_iff_mem_twoSidedSpan he he' hle f.asHom,
        IsIdempotentElem.mem_cornerIdeal, heEnd_val]
  exact ((Ideal.quotEquivOfEq hker.symm).trans (ψ.quotientKerEquivOfSurjective hψ_surj)).symm

/-- **Tsukamoto's Lemma 3.18 (corner form)**: for idempotents `e, e'` with `Ae'A ≤ AeA`,
`add(Ae')` is cosemisimple in `add(Ae)` if and only if the quotient corner ring
`eAe / e(Ae'A)e` has zero Jacobson radical. -/
theorem _root_.IsIdempotentElem.isCosemisimple_additiveClosure_iff {e e' : A}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (hle : TwoSidedIdeal.span {e'} ≤ TwoSidedIdeal.span {e}) :
    ((additiveClosure he'.finiteProjectiveSpan).inverseImage
        (additiveClosure he.finiteProjectiveSpan).ι).IsCosemisimple ↔
      Ring.jacobson (he.Corner ⧸ he.cornerIdeal (TwoSidedIdeal.span {e'}).asIdeal) = ⊥ := by
  let X := additiveClosure he.finiteProjectiveSpan
  let Q := (additiveClosure he'.finiteProjectiveSpan).inverseImage X.ι
  let G : X.FullSubcategory := ⟨he.finiteProjectiveSpan, additiveClosure_self _⟩
  let Gbar : Q.factorIdeal.Quotient := Q.factorIdeal.quotientFunctor.obj G
  have hrad_iff : Q.IsCosemisimple ↔ Ring.jacobson (End Gbar) = ⊥ := by
    rw [ObjectProperty.isCosemisimple_iff]
    constructor
    · intro h
      refine le_bot_iff.mp fun f hf ↦ Ideal.mem_bot.mpr (End.ext ?_)
      have hmem : f.asHom ∈ (jacobsonRadicalIdeal Q.factorIdeal.Quotient).hom Gbar Gbar := by
        rw [jacobsonRadicalIdeal_hom]
        exact mem_jacobsonRadical_self_iff_mem_jacobson.mpr hf
      rw [h, MorphismIdeal.mem_bot] at hmem
      exact hmem
    · intro h
      have h1 := jacobsonRadicalIdeal_pow_eq_bot_of_jacobson_pow_eq_bot Gbar
        (exists_sum_comp_eq_id_quotient he.finiteProjectiveSpan he'.finiteProjectiveSpan)
        (N := 1) (by rw [Submodule.pow_one]; exact h)
      simpa only [pow_one] using h1
  rw [hrad_iff]
  have hop : Ring.jacobson (End Gbar) = ⊥ ↔ Ring.jacobson (End Gbar)ᵐᵒᵖ = ⊥ := by
    simp only [eq_bot_iff, IsMemLE.le_iff_mem_imp_mem, Ideal.mem_bot]
    refine ⟨fun h x hx ↦ MulOpposite.unop_injective (h (Ring.mem_jacobson_mulOpposite_iff.mp hx)),
      fun h x hx ↦ MulOpposite.op_injective
        (h (Ring.op_mem_jacobson_mulOpposite_iff.mpr hx))⟩
  rw [hop]
  exact ringEquiv_jacobson_eq_bot_iff (endQuotientOpEquivCornerQuotient he he' hle)

/-- **Tsukamoto's Lemma 3.18 (ideal radical form)**: for idempotents `e, e'` with `Ae'A ≤ AeA`,
`add(Ae')` is cosemisimple in `add(Ae)` if and only if
`((AeA) / (Ae'A)) · J(A / Ae'A) · ((AeA) / (Ae'A)) = 0`. -/
theorem _root_.IsIdempotentElem.isCosemisimple_additiveClosure_iff_mul_jacobson_mul_eq_bot
    {e e' : A} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (hle : TwoSidedIdeal.span {e'} ≤ TwoSidedIdeal.span {e}) :
    ((additiveClosure he'.finiteProjectiveSpan).inverseImage
        (additiveClosure he.finiteProjectiveSpan).ι).IsCosemisimple ↔
      ((TwoSidedIdeal.span {e}).map (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {e'}))).asIdeal *
        Ring.jacobson (A ⧸ TwoSidedIdeal.span {e'}) *
        ((TwoSidedIdeal.span {e}).map (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {e'}))).asIdeal
        = ⊥ := by
  rw [he.isCosemisimple_additiveClosure_iff he' hle]
  let I := TwoSidedIdeal.span {e'}
  let qI : A →+* A ⧸ I.asIdeal := Ideal.Quotient.mk I.asIdeal
  rw [ringEquiv_jacobson_eq_bot_iff (he.cornerQuotientEquiv I.asIdeal),
    (he.map qI).jacobson_corner_eq_bot_iff, TwoSidedIdeal.map_span, Set.image_singleton]
  have hqe : (qI e : A ⧸ I) = TwoSidedIdeal.Quotient.mk I e :=
    TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk I e
  rw [hqe]
  rfl

end TauCeti
