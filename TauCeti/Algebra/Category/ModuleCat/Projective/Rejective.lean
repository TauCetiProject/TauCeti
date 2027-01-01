/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.ObjectProperty.Cosemisimple
public import TauCeti.CategoryTheory.ObjectProperty.Rejective
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveGenerator
public import TauCeti.LinearAlgebra.Dual.FiniteProjective
public import TauCeti.RingTheory.Idempotents.Projective
public import TauCeti.RingTheory.Morita.FiniteProjective.Dual
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Strong
import TauCeti.Algebra.Module.Trace.Idempotent
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Rejective.Transport
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Duality
import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.CategoryTheory.Preadditive.ModCat.Morita
import TauCeti.CategoryTheory.Preadditive.Radical.Nilpotent
import TauCeti.LinearAlgebra.Pi.Retract
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Idempotents.Hom
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Quotient
import TauCeti.RingTheory.TwoSidedIdeal.Idempotent

/-!
# Rejective and cosemisimple subcategories of finitely generated projectives

For a ring `A` and an idempotent `e : A`, let `Ae` be the principal projective left ideal
(`IsIdempotentElem.finiteProjectiveSpan`) and `add(Ae)` its additive closure inside the category
`proj A` of finitely generated projective left `A`-modules. This file translates Tsukamoto's
criteria for rejective and cosemisimple subcategories of `proj A` into ring-theoretic conditions
on the two-sided ideal `AeA`:

* **Finite powers**
  (`TauCeti.FiniteProjectiveModules.additiveClosure_iff_exists_comp_eq_id_pi`): `Y` lies in
  `add(X)` if and only if it is a linear retract of a finite power of `X`; in particular `A` is an
  additive generator of `proj A` (`TauCeti.FiniteProjectiveModules.isAdditiveGenerator_self`).
* **Order dictionary**: `add(Ae') ≤ add(Ae)` if and only if `Ae'A ≤ AeA`, with `add(Ae) = ⊤`
  corresponding to `AeA = ⊤` and `add(Ae) = IsZero` to `AeA = ⊥`.
* **Right rejectivity** (`IsIdempotentElem.isRightRejective_additiveClosure_iff`): `add(Ae)` is
  right rejective in `proj A` if and only if `AeA` is finitely generated and projective as a left
  `A`-module. Over a left Noetherian ring the finiteness condition is automatic. More generally,
  `add(I)` is right rejective for every finitely generated projective idempotent two-sided ideal
  `I` (`TauCeti.isRightRejective_additiveClosure_twoSidedIdeal`).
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

/-! ### Monomorphisms and additive closures in `proj A` -/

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

/-- **Additive closures in `proj A` through finite powers.** `Y` lies in the additive closure of
`X` in `proj A` if and only if it is a linear retract of a finite power `Fin n → X`. -/
theorem FiniteProjectiveModules.additiveClosure_iff_exists_comp_eq_id_pi
    {X Y : (finiteProjectiveModules.{u} A).FullSubcategory} :
    additiveClosure X Y ↔
      ∃ (n : ℕ) (s : Y.obj →ₗ[A] (Fin n → X.obj)) (r : (Fin n → X.obj) →ₗ[A] Y.obj),
        r ∘ₗ s = .id := by
  rw [additiveClosure_iff_exists_sum_comp_eq_id]
  constructor
  · rintro ⟨n, a, b, h⟩
    refine ⟨n, LinearMap.pi fun j ↦ (a j).hom.hom, ∑ j, (b j).hom.hom ∘ₗ LinearMap.proj j,
      LinearMap.comp_eq_id_of_sum_comp_eq_id ?_⟩
    exact (sum_hom_hom fun j ↦ a j ≫ b j).symm.trans (congrArg (fun f : Y ⟶ Y ↦ f.hom.hom) h)
  · rintro ⟨n, s, r, h⟩
    refine ⟨n, fun j ↦ ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.proj j ∘ₗ s)),
      fun j ↦ ObjectProperty.homMk (ModuleCat.ofHom (r ∘ₗ LinearMap.single A (fun _ ↦ X.obj) j)),
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext ?_)⟩
    exact (sum_hom_hom _).trans (LinearMap.sum_comp_eq_id_of_comp_eq_id h)

/-- The regular module `A` is an additive generator of `proj A`. -/
theorem FiniteProjectiveModules.isAdditiveGenerator_self (A : Type u) [Ring A] :
    IsAdditiveGenerator (FiniteProjectiveModules.of A A) :=
  isAdditiveGenerator_def.mpr fun X ↦
    have ⟨n, r, s, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A X.obj
    FiniteProjectiveModules.additiveClosure_iff_exists_comp_eq_id_pi.mpr ⟨n, s, r, h⟩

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
  obtain ⟨n, s, r, h⟩ := FiniteProjectiveModules.additiveClosure_iff_exists_comp_eq_id_pi.mp hX
  have hx : r (s x) = x := LinearMap.congr_fun h x
  rw [← hx, ← LinearMap.sum_single_apply _ (s x), map_sum, map_sum]
  exact Submodule.sum_mem _ fun j _ ↦ TauCeti.Module.range_le_trace
    (f.hom.hom ∘ₗ r ∘ₗ LinearMap.single A (fun _ ↦ (Ideal.span {e} : Ideal A)) j) ⟨s x j, rfl⟩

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
      ⊤ :=
    ((FiniteProjectiveModules.isAdditiveGenerator_self A).of_iso
      ((finiteProjectiveModules A).isoMk ((LinearEquiv.ofEq _ _ Ideal.span_singleton_one).trans
        Submodule.topEquiv).symm.toModuleIso)).additiveClosure_eq_top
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

/-- When `AeA` is finitely generated and projective as a left `A`-module, `add(AeA) = add(Ae)`. -/
private theorem additiveClosure_twoSidedSpan {e : A} (he : IsIdempotentElem e)
    [Module.Finite A (TwoSidedIdeal.span {e})] [Module.Projective A (TwoSidedIdeal.span {e})] :
    additiveClosure (FiniteProjectiveModules.of A (TwoSidedIdeal.span {e})) =
      additiveClosure he.finiteProjectiveSpan := by
  let E := TwoSidedIdeal.asIdealLinearEquiv (TwoSidedIdeal.span {e})
  refine le_antisymm (additiveClosure_le_iff.mpr ?_) (Retract.additiveClosure_le ?_)
  · obtain ⟨n, q, hq⟩ := TwoSidedIdeal.exists_surjective_pi_span_singleton_to_twoSidedSpan e
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (E.symm.toLinearMap ∘ₗ q) .id
      (E.symm.surjective.comp hq)
    exact FiniteProjectiveModules.additiveClosure_iff_exists_comp_eq_id_pi.mpr ⟨n, s, _, hs⟩
  · have hle : (Ideal.span {e} : Ideal A) ≤ (TwoSidedIdeal.span {e}).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr (TwoSidedIdeal.subset_span rfl)
    exact
      { i := ObjectProperty.homMk (ModuleCat.ofHom (E.symm.toLinearMap ∘ₗ Submodule.inclusion hle))
        r := ObjectProperty.homMk (ModuleCat.ofHom
          ((LinearMap.mulRight A e ∘ₗ (TwoSidedIdeal.span {e}).subtype).codRestrict _
            fun x ↦ Ideal.mul_mem_left _ x.val (Ideal.mem_span_singleton_self e)))
        retract := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦
          Subtype.ext <|
            (congrArg (· * e) (TwoSidedIdeal.coe_asIdealLinearEquiv_symm_apply _ _)).trans
              ((mem_span_singleton_iff_mul_eq_self he).mp x.property))) }

/-- For a finitely generated projective idempotent two-sided ideal `I`, every object `Y` of
`add(I)` satisfies `I • Y = Y`. -/
theorem smul_top_eq_top_of_additiveClosure_twoSidedIdeal {I : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) [Module.Finite A I] [Module.Projective A I]
    {Y : (finiteProjectiveModules.{u} A).FullSubcategory}
    (hY : additiveClosure (FiniteProjectiveModules.of A I) Y) :
    I.asIdeal • (⊤ : Submodule A Y.obj) = ⊤ := by
  have hself (x : I) : x ∈ I.asIdeal • (⊤ : Submodule A I) := by
    let E := TwoSidedIdeal.asIdealLinearEquiv I
    have hx : E x ∈ I.asIdeal • (⊤ : Submodule A I.asIdeal) := by
      rw [Submodule.mem_smul_top_iff, smul_eq_mul, hI]
      exact (E x).property
    simpa using Submodule.smul_top_le_comap_smul_top _ E.symm.toLinearMap hx
  obtain ⟨n, s, r, h⟩ := FiniteProjectiveModules.additiveClosure_iff_exists_comp_eq_id_pi.mp hY
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hy : r (s y) = y := LinearMap.congr_fun h y
  rw [← hy]
  exact Submodule.smul_top_le_comap_smul_top _ r
    ((Ideal.mem_smul_top_pi_iff _).mpr fun j ↦ hself (s y j))

/-- For a finitely generated projective idempotent two-sided ideal `I`, every linear map from an
object of `add(I)` to `A` takes values in `I`. -/
theorem apply_mem_of_additiveClosure_twoSidedIdeal {I : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) [Module.Finite A I] [Module.Projective A I]
    {Y : (finiteProjectiveModules.{u} A).FullSubcategory}
    (hY : additiveClosure (FiniteProjectiveModules.of A I) Y) (φ : Y.obj →ₗ[A] A) (y : Y.obj) :
    φ y ∈ I.asIdeal :=
  φ.apply_mem_of_mem_smul_top
    ((smul_top_eq_top_of_additiveClosure_twoSidedIdeal hI hY).ge Submodule.mem_top)

/-- Every finitely generated projective idempotent two-sided ideal `I` generates a right rejective
subcategory `add(I)` of `proj A`: the submodule `I • X` is a monic right `add(I)`-approximation of
`X`. -/
theorem isRightRejective_additiveClosure_twoSidedIdeal {I : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) [Module.Finite A I] [Module.Projective A I] :
    (additiveClosure (FiniteProjectiveModules.of A I)).IsRightRejective := by
  rw [isRightRejective_iff_forall_exists_isRightApproximation_and_mono]
  intro X
  obtain ⟨n, r, s, -, -, hrs⟩ := Module.Finite.exists_comp_eq_id_of_projective A X.obj
  let K : Submodule A X.obj := I.asIdeal • ⊤
  let rK : (Fin n → I) →ₗ[A] K :=
    (r ∘ₗ LinearMap.pi fun j ↦ I.subtype ∘ₗ LinearMap.proj j).codRestrict K fun w ↦
      Submodule.smul_top_le_comap_smul_top _ r ((Ideal.mem_smul_top_pi_self_iff _).mpr fun j ↦
        TwoSidedIdeal.mem_asIdeal.mpr (w j).property)
  let sK : K →ₗ[A] (Fin n → I) := LinearMap.pi fun j ↦
    (TwoSidedIdeal.asIdealLinearEquiv I).symm.toLinearMap ∘ₗ
      ((LinearMap.proj j ∘ₗ s) ∘ₗ K.subtype).codRestrict I.asIdeal fun x ↦
        (LinearMap.proj j ∘ₗ s).apply_mem_of_mem_smul_top x.property
  have hK : rK ∘ₗ sK = .id := LinearMap.ext fun x ↦ Subtype.ext <| by
    have hs : (LinearMap.pi fun j ↦ I.subtype ∘ₗ LinearMap.proj j) (sK x) = s x.val := by
      ext j
      simp [sK]
    exact (congrArg r hs).trans (LinearMap.congr_fun hrs x.val)
  have : Module.Finite A K := .of_surjective rK (LinearMap.surjective_of_comp_eq_id _ _ hK)
  have : Module.Projective A K := .of_split sK rK hK
  let ιK : FiniteProjectiveModules.of A K ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom K.subtype)
  refine ⟨FiniteProjectiveModules.of A K, ιK, IsRightApproximation.mk
    (FiniteProjectiveModules.additiveClosure_iff_exists_comp_eq_id_pi.mpr ⟨n, sK, rK, hK⟩)
    fun {Y} hY g ↦ ?_, (FiniteProjectiveModules.mono_iff_injective ιK).mpr K.injective_subtype⟩
  have hg (y : Y.obj) : g.hom.hom y ∈ K := Submodule.smul_top_le_comap_smul_top _ g.hom.hom
    ((smul_top_eq_top_of_additiveClosure_twoSidedIdeal hI hY).ge Submodule.mem_top)
  exact ⟨ObjectProperty.homMk (ModuleCat.ofHom (g.hom.hom.codRestrict K hg)),
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))⟩

/-- **Tsukamoto's Proposition 3.16 (right-rejective half)**: for an idempotent `e` of any ring `A`,
`add(Ae)` is right rejective in `proj A` if and only if `AeA` is finitely generated and projective
as a left `A`-module. -/
theorem _root_.IsIdempotentElem.isRightRejective_additiveClosure_iff {e : A}
    (he : IsIdempotentElem e) :
    (additiveClosure he.finiteProjectiveSpan).IsRightRejective ↔
      Module.Finite A (TwoSidedIdeal.span {e}) ∧ Module.Projective A (TwoSidedIdeal.span {e}) := by
  constructor
  · intro h
    obtain ⟨X, f, hf, hmono⟩ :=
      (isRightRejective_iff_forall_exists_isRightApproximation_and_mono _).mp h
        (FiniteProjectiveModules.of A A)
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
  · rintro ⟨_, _⟩
    rw [← additiveClosure_twoSidedSpan he]
    exact isRightRejective_additiveClosure_twoSidedIdeal he.asIdeal_span_mul_self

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
  let e := SingleObj.mulOppositeEquiv Aᵐᵒᵖ
  letI : e.op.functor.Additive := inferInstanceAs e.functor.op.Additive
  (finiteProjectiveModulesEquivProj Aᵐᵒᵖ).trans e.op.additiveCongrLeft.congrProj

private theorem finiteProjectiveModulesOpEquivProjOp_functor_obj_obj
    (Q : (finiteProjectiveModules.{u} Aᵐᵒᵖ).FullSubcategory) :
    ((finiteProjectiveModulesOpEquivProjOp A).functor.obj Q).obj =
      (moduleCatMulOppositeEquivModCatOp A).functor.obj Q.obj := by
  rw [finiteProjectiveModulesOpEquivProjOp, Equivalence.trans_functor, Functor.comp_obj,
    Equivalence.congrProj_functor_obj_obj, finiteProjectiveModulesEquivProj_functor_obj_obj]
  rfl

private theorem finiteProjectiveModulesOpEquivProjOp_functor_map_hom
    {Q₁ Q₂ : (finiteProjectiveModules.{u} Aᵐᵒᵖ).FullSubcategory} (f : Q₁ ⟶ Q₂) :
    ((finiteProjectiveModulesOpEquivProjOp A).functor.map f).hom =
      eqToHom (finiteProjectiveModulesOpEquivProjOp_functor_obj_obj Q₁) ≫
        (moduleCatMulOppositeEquivModCatOp A).functor.map f.hom ≫
          eqToHom (finiteProjectiveModulesOpEquivProjOp_functor_obj_obj Q₂).symm := by
  let e := SingleObj.mulOppositeEquiv Aᵐᵒᵖ
  have : e.op.functor.Additive := inferInstanceAs e.functor.op.Additive
  change e.op.additiveCongrLeft.functor.map
    ((finiteProjectiveModulesEquivProj Aᵐᵒᵖ).functor.map f).hom = _
  rw [finiteProjectiveModulesEquivProj_functor_map_hom, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map]
  rfl

/-- The regular dual functor `Hom_A(-, A) : (proj A)ᵒᵖ ⥤ proj Aᵐᵒᵖ`. -/
@[expose] noncomputable def finiteProjectiveModulesDualFunctor (A : Type u) [Ring A] :
    (finiteProjectiveModules.{u} A).FullSubcategoryᵒᵖ ⥤
      (finiteProjectiveModules.{u} Aᵐᵒᵖ).FullSubcategory where
  obj P := FiniteProjectiveModules.of Aᵐᵒᵖ (Module.Dual A P.unop.obj)
  map u := ObjectProperty.homMk (ModuleCat.ofHom (u.unop.hom.hom.lcomp Aᵐᵒᵖ A))
  map_id _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- The components of `finiteProjectiveModulesDualFunctorCompOpIso`. -/
private noncomputable def finiteProjectiveModulesDualIso
    (P : (finiteProjectiveModules.{u} A).FullSubcategory) :
    ((finiteProjectiveModulesOpEquivProjOp A).functor.obj
        (FiniteProjectiveModules.of Aᵐᵒᵖ (Module.Dual A P.obj))).obj ≅
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
        (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj :=
  eqToIso (finiteProjectiveModulesOpEquivProjOp_functor_obj_obj _) ≪≫
    finiteProjectiveModulesEquivProjDualIso A P

private theorem finiteProjectiveModulesDualIso_hom_naturality
    {P Q : (finiteProjectiveModules.{u} A).FullSubcategory} (u : P ⟶ Q) :
    ((finiteProjectiveModulesOpEquivProjOp A).functor.map
        (ObjectProperty.homMk (ModuleCat.ofHom (u.hom.hom.lcomp Aᵐᵒᵖ A)) :
          FiniteProjectiveModules.of Aᵐᵒᵖ (Module.Dual A Q.obj) ⟶
            FiniteProjectiveModules.of Aᵐᵒᵖ (Module.Dual A P.obj))).hom ≫
        (finiteProjectiveModulesDualIso P).hom =
      (finiteProjectiveModulesDualIso Q).hom ≫
        ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).map
          ((finiteProjectiveModulesEquivProj A).functor.map u).op).hom := by
  simp [finiteProjectiveModulesDualIso, finiteProjectiveModulesOpEquivProjOp_functor_map_hom,
    finiteProjectiveModulesEquivProjDualIso_hom_naturality]

private noncomputable def finiteProjectiveModulesDualFunctorCompOpIso (A : Type u) [Ring A] :
    finiteProjectiveModulesDualFunctor A ⋙ (finiteProjectiveModulesOpEquivProjOp A).functor ≅
      (finiteProjectiveModulesEquivProj A).functor.op ⋙ ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ) :=
  NatIso.ofComponents (fun P ↦ (ModCat.proj _).isoMk (finiteProjectiveModulesDualIso P.unop))
    fun u ↦ ObjectProperty.hom_ext _ (finiteProjectiveModulesDualIso_hom_naturality u.unop)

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
  rw [ObjectProperty.prop_inverseImage_iff, ObjectProperty.op_iff, ← hiso.additiveClosure_eq]
  exact E.additiveClosure_functor_obj_op_iff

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
  rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff, e.surjective.forall]
  simp only [e.apply_mem_jacobson_iff, map_eq_zero_iff e e.injective]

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
  let φ : End G →+* End (q.obj G) := q.mapEndRingHom G
  have hφ_surj : Function.Surjective φ := q.mapEndRingHom_surjective G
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
        rw [← Q.factorIdeal.quotientFunctor_map_eq_zero_iff, End.ext_iff,
          Functor.mapEndRingHom_apply_asHom, End.zero_asHom]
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
