/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Exact.LongSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# Transport and exactness lemmas for `Ext` groups

This file collects general `Ext` API that Mathlib does not state in this form:

* the transport of `Extⁿ(X, Y)` along isomorphisms `X ≅ X'` and `Y ≅ Y'`, additively as
  `TauCeti.extAddEquivOfIso` and `R`-linearly as `TauCeti.extLinearEquivOfIso`;
* `CategoryTheory.Abelian.Ext.mk₀_sub`, `CategoryTheory.Abelian.Ext.mk₀_nsmul`,
  `CategoryTheory.Abelian.Ext.sub_comp`, `CategoryTheory.Abelian.Ext.nsmul_comp`,
  `CategoryTheory.Abelian.Ext.zsmul_comp`, and `CategoryTheory.Abelian.Ext.comp_zsmul`:
  `Ext.mk₀` and composition of `Ext` classes respect differences, `ℕ`-multiples, and `ℤ`-scalar
  multiplication, complementing Mathlib's `mk₀_add`, `mk₀_neg`, `add_comp` and `neg_comp`;
* `CategoryTheory.Abelian.Ext.comp_assoc_of_first_deg_zero`: associativity of composition when the
  first class has degree zero, complementing Mathlib's `comp_assoc_of_second_deg_zero` and
  `comp_assoc_of_third_deg_zero`, and `CategoryTheory.Abelian.Ext.precomp_mk₀_comp`: precomposition
  with the class of a composite is the composite of the precompositions;
* the functor `Extⁿ(X, -)` of `CategoryTheory.Abelian.linearExtFunctorObj` is `R`-linear
  (`CategoryTheory.Abelian.linearExtFunctorObj_linear`), so that results about linear functors,
  such as their preservation of almost-pro-zero diagrams, apply to it;
* in degree zero, `CategoryTheory.Abelian.Ext.addEquiv₀` is left inverse to
  `CategoryTheory.Abelian.Ext.mk₀` (`CategoryTheory.Abelian.Ext.addEquiv₀_mk₀`), and composition
  with `CategoryTheory.Abelian.Ext.mk₀ f` corresponds under `CategoryTheory.Abelian.Ext.addEquiv₀`
  to composition with `f` (`TauCeti.ext_addEquiv₀_mk₀_comp` and `TauCeti.ext_addEquiv₀_comp_mk₀`),
  and precomposition with `f` is surjective if and only if every morphism factors through `f`
  (`TauCeti.surjective_precomp_mk₀_zero_iff`);
* the vanishing of `Extⁿ(X, Y)` when either of the two objects is a zero object, and its transport
  along an isomorphism of the first argument (`TauCeti.ext_eq_zero_of_iso`) or of the second
  argument (`TauCeti.ext_eq_zero_of_iso_right`);
* precomposition with a morphism that factors through a projective object kills `Extⁿ⁺¹`
  (`TauCeti.ext_mk₀_comp_eq_zero_of_projective`), so `r` annihilates `Extⁿ⁺¹(X, Z)` when
  `r • 𝟙 X` factors through a projective object (`TauCeti.ext_smul_eq_zero_of_projective`);
* short exact cokernel sequences, the cokernel sequence of the chosen embedding into an injective
  object, a dimension-shift criterion for vanishing of the next `Ext` group, and
  dimension-shifting induction on `Ext` (`CategoryTheory.Abelian.Ext.induction_of_enoughInjectives`
  and `CategoryTheory.Abelian.Ext.induction_of_enoughProjectives`);
* Mathlib's long exact `Ext` sequences of a short exact sequence `S`, repackaged as
  `CategoryTheory.ShortComplex.ShortExact.extContravariantLongExactSeq` (a `TauCeti.LongExactSeq`)
  and as `Function.Exact` statements about the composition maps: `TauCeti.exact_postcomp` and
  `TauCeti.exact_precomp` for `CategoryTheory.Abelian.Ext.postcomp` and
  `CategoryTheory.Abelian.Ext.precomp`, and `TauCeti.exact_postcompOfLinear` and
  `TauCeti.exact_precompOfLinear` for their `R`-linear forms; `TauCeti.exact_precomp₁` and
  `TauCeti.exact_precompOfLinear₁` (respectively `TauCeti.exact_precomp₃` and
  `TauCeti.exact_precompOfLinear₃`) are the same repackaging one step further along the
  contravariant sequence, where the outgoing (respectively incoming) map is precomposition with
  the extension class; the covariant connecting positions are
  `TauCeti.exact_postcomp₁` and `TauCeti.exact_postcomp₃`, with `R`-linear forms
  `TauCeti.exact_postcompOfLinear₁` and `TauCeti.exact_postcompOfLinear₃`;
* dimension shifting: the connecting map `Extⁿ⁺¹(P, S.X₃) ⟶ Extⁿ⁺²(P, S.X₁)` of a short exact
  sequence `S` is bijective when `Extⁿ⁺¹(P, S.X₂)` and `Extⁿ⁺²(P, S.X₂)` vanish
  (`CategoryTheory.ShortComplex.ShortExact.extClass_postcomp_bijective`), in particular when
  `S.X₂` is injective
  (`CategoryTheory.ShortComplex.ShortExact.extClass_postcomp_bijective_of_injective`);
* in degree one, the connecting map kills the class of `a : X ⟶ S.X₃` exactly when `a` lifts
  along `S.g` (`CategoryTheory.ShortComplex.ShortExact.mk₀_comp_extClass_eq_zero_iff`), dually
  pushing `hS.extClass` forward along `a : S.X₁ ⟶ Y` vanishes exactly when `a` extends along `S.f`
  (`CategoryTheory.ShortComplex.ShortExact.extClass_comp_mk₀_eq_zero_iff`), and `hS.extClass = 0`
  iff `S.f` is a split monomorphism
  (`CategoryTheory.ShortComplex.ShortExact.extClass_eq_zero_iff_isSplitMono`); moreover every
  class of `Ext¹(X, S.X₁)` comes from such a morphism when `Ext¹(X, S.X₂) = 0`, for instance when
  `S.X₂` is injective (`CategoryTheory.ShortComplex.ShortExact.exists_mk₀_comp_extClass_eq`);
* restriction along `S.f` is a bijection `Extⁿ⁺¹(S.X₂, Y) ⟶ Extⁿ⁺¹(S.X₁, Y)` when the cokernel
  `S.X₃` is projective
  (`CategoryTheory.ShortComplex.ShortExact.precomp_mk₀_f_bijective_of_projective`);
* the right-exact case of the five lemma for covariant `Ext` along a morphism of short exact
  sequences: when `Ext^{j + 1}(P, S₁.X₂)` and `Ext^{j + 1}(P, S₂.X₂)` vanish, surjectivity on the
  second and bijectivity on the third terms in degree `j` give bijectivity on the first terms in
  degree `j + 1` (`CategoryTheory.ShortComplex.ShortExact.postcomp_mk₀_τ₁_bijective`);
* the contravariant connecting maps are natural in the short exact sequence
  (`CategoryTheory.ShortComplex.ShortExact.mk₀_τ₃_comp_extClass_comp`), and the extension classes
  of an objectwise short exact sequence of functors are natural in the object
  (`CategoryTheory.Abelian.Ext.mk₀_map_comp_extClass`);
* precomposition with `S.g` is injective on `Extⁿ(-, Y)` when precomposition with `S.f` is onto
  `Extⁿ⁻¹(S.X₁, Y)` (`CategoryTheory.ShortComplex.ShortExact.precomp_mk₀_g_injective`);
* postcomposition with `S.f` is injective on `Extⁿ⁺¹(P, -)` when postcomposition with `S.g` is onto
  `Extⁿ(P, S.X₃)` (`CategoryTheory.ShortComplex.ShortExact.postcomp_mk₀_f_injective`);
* `Extⁿ(S.X₁, Y) = 0` when `Extⁿ(S.X₂, Y)` and `Extⁿ⁺¹(S.X₃, Y)` vanish
  (`CategoryTheory.ShortComplex.ShortExact.ext_X₁_eq_zero`);
* extension of morphisms along a short exact sequence `S` whose cokernel `S.X₃` has
  `Ext¹(S.X₃, Y) = 0` (`CategoryTheory.ShortComplex.ShortExact.exists_f_comp_eq_of_ext_eq_zero`),
  and conversely when `S.X₂` is projective
  (`CategoryTheory.ShortComplex.ShortExact.ext_eq_zero_of_exists_f_comp_eq`);
* lifting against the quotient map of a short exact sequence `S`: a monomorphism whose cokernel
  `Q` has `Ext¹(Q, S.X₁) = 0` has the left lifting property against `S.g`
  (`CategoryTheory.ShortComplex.ShortExact.hasLiftingProperty_of_subsingleton_ext_one`), and a
  morphism with this lifting property whose cokernel `Q` has `Ext¹(Q, S.X₂) = 0` satisfies
  `Ext¹(Q, S.X₁) = 0`
  (`CategoryTheory.ShortComplex.ShortExact.subsingleton_ext_one_of_hasLiftingProperty`);
* the vanishing of morphisms from `X` placed in degree `n` to `Y` placed in degree zero in the
  derived category when `Extⁿ(X, Y) = 0` (`DerivedCategory.singleFunctor_hom_eq_zero_of_ext`), and
  of morphisms from `S` placed in degree `n` to an object of `D^{≤ p}` when `S` has projective
  dimension `< d` and `p + d ≤ n`
  (`DerivedCategory.singleFunctor_hom_eq_zero_of_hasProjectiveDimensionLT`).

The exactness statements are `CategoryTheory.Abelian.Ext.covariant_sequence_exact₂` and
`CategoryTheory.Abelian.Ext.contravariant_sequence_exact₂` with the vanishing of the composite
supplied, which is what makes them usable with the `Function.Exact` API.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Sections 2.4--2.7, for `Ext` and its long
  exact sequences.
* `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/Cohomology/Etale/Basic.lean` (`H.dimension_shift_induction`), from which
  `CategoryTheory.Abelian.Ext.induction_of_enoughInjectives` and its projective dual are adapted.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w v u t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-! ### Transport along isomorphisms -/

variable {X X' Y Y' : C}

/-- Isomorphisms `e : X ≅ X'` and `f : Y ≅ Y'` induce an isomorphism
`Extⁿ(X, Y) ≃ Extⁿ(X', Y')`, by composing with `e.inv` on the left and with `f.hom` on the right.
This is the action of an isomorphism through `CategoryTheory.Abelian.extFunctor`, spelled out so
that `TauCeti.extLinearEquivOfIso` can refine it to an `R`-linear equivalence. -/
noncomputable def extAddEquivOfIso (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) :
    Ext.{w} X Y n ≃+ Ext.{w} X' Y' n where
  toFun x := (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ f.hom) (add_zero n)) (zero_add n)
  invFun y := (Ext.mk₀ e.hom).comp (y.comp (Ext.mk₀ f.inv) (add_zero n)) (zero_add n)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp

/-- `TauCeti.extAddEquivOfIso` composes with `e.inv` and `f.hom`. -/
@[simp]
theorem extAddEquivOfIso_apply (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) (x : Ext.{w} X Y n) :
    extAddEquivOfIso e f n x =
      (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ f.hom) (add_zero n)) (zero_add n) :=
  (rfl)

/-- **`Ext` vanishing transports along an isomorphism** of the first argument: if
`Extⁿ(X', Y) = 0` and `X ≅ X'`, then `Extⁿ(X, Y) = 0`. -/
theorem ext_eq_zero_of_iso (e : X ≅ X') {n : ℕ} (h : ∀ x : Ext.{w} X' Y n, x = 0)
    (x : Ext.{w} X Y n) : x = 0 :=
  (extAddEquivOfIso e (Iso.refl Y) n).map_eq_zero_iff.1 (h _)

/-- **`Ext` vanishing transports along an isomorphism** of the second argument: if
`Extⁿ(X, Y') = 0` and `Y ≅ Y'`, then `Extⁿ(X, Y) = 0`. -/
theorem ext_eq_zero_of_iso_right (f : Y ≅ Y') {n : ℕ} (h : ∀ x : Ext.{w} X Y' n, x = 0)
    (x : Ext.{w} X Y n) : x = 0 :=
  (extAddEquivOfIso (Iso.refl X) f n).map_eq_zero_iff.1 (h _)

/-- The `R`-linear refinement of `TauCeti.extAddEquivOfIso`: in an `R`-linear abelian category,
isomorphisms `X ≅ X'` and `Y ≅ Y'` identify `Extⁿ(X, Y)` and `Extⁿ(X', Y')` as `R`-modules. -/
noncomputable def extLinearEquivOfIso (R : Type t) [Ring R] [Linear R C] (e : X ≅ X')
    (f : Y ≅ Y') (n : ℕ) : Ext.{w} X Y n ≃ₗ[R] Ext.{w} X' Y' n where
  __ := extAddEquivOfIso e f n
  map_smul' r x := by simp [extAddEquivOfIso_apply]

/-- `TauCeti.extLinearEquivOfIso` composes with `e.inv` and `f.hom`. -/
@[simp]
theorem extLinearEquivOfIso_apply (R : Type t) [Ring R] [Linear R C] (e : X ≅ X')
    (f : Y ≅ Y') (n : ℕ) (x : Ext.{w} X Y n) :
    extLinearEquivOfIso R e f n x =
      (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ f.hom) (add_zero n)) (zero_add n) :=
  (rfl)

/-! ### Composition in degree zero -/

/-- In degree zero, precomposing with `Ext.mk₀ f` is precomposing with `f` in the category. -/
theorem ext_addEquiv₀_mk₀_comp {Z : C} (f : X ⟶ Y) (x : Ext.{w} Y Z 0) :
    Ext.addEquiv₀ ((Ext.mk₀ f).comp x (zero_add 0)) = f ≫ Ext.addEquiv₀ x := by
  apply (Ext.mk₀_bijective _ _).injective
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

/-- In degree zero, the map `Ext⁰(Y, Z) ⟶ Ext⁰(X, Z)` given by precomposition with `f : X ⟶ Y` is
surjective if and only if every morphism `X ⟶ Z` factors through `f`. -/
theorem surjective_precomp_mk₀_zero_iff {Z : C} (f : X ⟶ Y) :
    Function.Surjective ((Ext.mk₀.{w} f).precomp Z (zero_add 0)) ↔
      ∀ g : X ⟶ Z, ∃ h : Y ⟶ Z, f ≫ h = g := by
  refine ⟨fun H g ↦ ?_, fun H y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := H (Ext.mk₀ g)
    refine ⟨Ext.addEquiv₀ x, ?_⟩
    replace hx : (Ext.mk₀ f).comp x (zero_add 0) = Ext.mk₀ g := by simpa using hx
    rw [← ext_addEquiv₀_mk₀_comp, hx, ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]
  · obtain ⟨h, hh⟩ := H (Ext.addEquiv₀ y)
    exact ⟨Ext.mk₀ h, by simp [hh]⟩

/-- In degree zero, postcomposing with `Ext.mk₀ f` is postcomposing with `f` in the category. -/
theorem ext_addEquiv₀_comp_mk₀ {Z : C} (x : Ext.{w} X Y 0) (f : Y ⟶ Z) :
    Ext.addEquiv₀ (x.comp (Ext.mk₀ f) (add_zero 0)) = Ext.addEquiv₀ x ≫ f := by
  apply (Ext.mk₀_bijective _ _).injective
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

/-! ### Vanishing against a zero object -/

/-- There is no `Ext` out of a zero object, in any degree. -/
theorem subsingleton_ext_of_isZero_left (hX : IsZero X) (Y : C) (n : ℕ) :
    Subsingleton (Ext.{w} X Y n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  rw [← Ext.mk₀_id_comp x, hX.eq_of_src (𝟙 X) 0, Ext.mk₀_zero, Ext.zero_comp]

/-- There is no `Ext` into a zero object, in any degree. -/
theorem subsingleton_ext_of_isZero_right (X : C) (hY : IsZero Y) (n : ℕ) :
    Subsingleton (Ext.{w} X Y n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  rw [← Ext.comp_mk₀_id x, hY.eq_of_src (𝟙 Y) 0, Ext.mk₀_zero, Ext.comp_zero]

/-! ### Morphisms factoring through a projective object -/

/-- Precomposition with a morphism `f ≫ g` that factors through a projective object `P` kills
`Ext` in positive degree, since `Extⁿ⁺¹(P, Z) = 0`. -/
theorem ext_mk₀_comp_eq_zero_of_projective {P Z : C} [Projective P] (f : X ⟶ P) (g : P ⟶ Y)
    {n : ℕ} (x : Ext.{w} Y Z (n + 1)) :
    (Ext.mk₀ (f ≫ g)).comp x (zero_add _) = 0 := by
  rw [← Ext.mk₀_comp_mk₀_assoc, Ext.eq_zero_of_projective ((Ext.mk₀ g).comp x _), Ext.comp_zero]

/-- If `r • 𝟙 X` factors through a projective object, then `r` annihilates `Extⁿ⁺¹(X, Z)`. For
modules over a ring this applies when a submodule annihilated by `r` has projective quotient,
for instance to an abelian group whose torsion has exponent `r` and whose torsion-free quotient
is free. -/
theorem ext_smul_eq_zero_of_projective (R : Type t) [Ring R] [Linear R C] {P Z : C}
    [Projective P] {r : R} (f : X ⟶ P) (g : P ⟶ X) (hfg : f ≫ g = r • 𝟙 X) {n : ℕ}
    (x : Ext.{w} X Z (n + 1)) :
    r • x = 0 := by
  rw [← ext_mk₀_comp_eq_zero_of_projective f g x, hfg, Ext.mk₀_smul, Ext.smul_comp,
    Ext.mk₀_id_comp]

/-! ### Dimension shifting along an injective embedding -/

section DimensionShift

/-- The middle object in a cokernel sequence is injective when the target of its first map is. -/
instance injective_cokernelSequence_X₂ {X Y : C} (f : X ⟶ Y) [Injective Y] :
    Injective (ShortComplex.cokernelSequence f).X₂ :=
  (inferInstance : Injective Y)

/-- A dimension-shift criterion along a short exact sequence with injective middle term: if
composition with its extension class vanishes, then the next `Ext` group is subsingleton. -/
lemma subsingleton_ext_succ_of_comp_extClass_eq_zero {S : ShortComplex C}
    (hS : S.ShortExact) [Injective S.X₂] (X : C) (n : ℕ)
    (hzero : ∀ x₃ : Ext X S.X₃ n, x₃.comp hS.extClass rfl = 0) :
    Subsingleton (Ext X S.X₁ (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ X hS y
    (Ext.eq_zero_of_injective _) rfl
  exact hzero x₃

variable [EnoughInjectives C]

/-- The cokernel sequence `Y ⟶ Injective.under Y ⟶ cokernel (Injective.ι Y)` of the chosen
embedding of an object into an injective object. It is written with `ShortComplex.mk`, so that
its three objects are reducibly `Y`, `Injective.under Y` and `cokernel (Injective.ι Y)`. -/
noncomputable abbrev injectiveCokernelSequence (Y : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)

omit [HasExt C] in
/-- The cokernel sequence of the chosen embedding into an injective object is short exact. -/
lemma injectiveCokernelSequence_shortExact (Y : C) :
    (injectiveCokernelSequence Y).ShortExact :=
  cokernelSequence_shortExact _

/-- The dimension-shift criterion specialised to the chosen embedding into an injective object. -/
lemma subsingleton_ext_succ_of_injectiveCokernelSequence (X Y : C) (n : ℕ)
    (hzero : ∀ x₃ : Ext X (injectiveCokernelSequence Y).X₃ n,
      x₃.comp (injectiveCokernelSequence_shortExact Y).extClass rfl = 0) :
    Subsingleton (Ext X Y (n + 1)) :=
  subsingleton_ext_succ_of_comp_extClass_eq_zero
    (injectiveCokernelSequence_shortExact Y) X n hzero

/-- Dimension-shifting induction on `Ext X Y n` using enough injectives. -/
theorem _root_.CategoryTheory.Abelian.Ext.induction_of_enoughInjectives
    {X : C} {P : ∀ {Y : C} {n : ℕ}, Ext.{w} X Y n → Prop}
    (h₀ : ∀ (Y : C) (f : X ⟶ Y), P (Ext.mk₀ f))
    (h : ∀ (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ) (y : Ext.{w} X S.X₃ n),
      P y → P (y.comp hS.extClass rfl))
    {Y : C} {n : ℕ} (x : Ext.{w} X Y n) : P x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective x
    exact h₀ Y f
  | succ n ih =>
    obtain ⟨y, rfl⟩ := x.covariant_sequence_exact₁ X (injectiveCokernelSequence_shortExact Y)
      (Ext.eq_zero_of_injective _) rfl
    exact h _ (injectiveCokernelSequence_shortExact Y) n y (ih y)

end DimensionShift

/-- Dual dimension-shifting induction on `Ext X Y n` using enough projectives. -/
theorem _root_.CategoryTheory.Abelian.Ext.induction_of_enoughProjectives [EnoughProjectives C]
    {Y : C} {P : ∀ {X : C} {n : ℕ}, Ext.{w} X Y n → Prop}
    (h₀ : ∀ (X : C) (f : X ⟶ Y), P (Ext.mk₀ f))
    (h : ∀ (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ) (y : Ext.{w} S.X₁ Y n),
      P y → P (hS.extClass.comp y (add_comm 1 n)))
    {X : C} {n : ℕ} (x : Ext.{w} X Y n) : P x := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective x
    exact h₀ X f
  | succ n ih =>
    obtain ⟨y, rfl⟩ :=
      Ext.contravariant_sequence_exact₃ (Projective.kernelShortComplex_shortExact X) Y x
        (Ext.eq_zero_of_projective _) (add_comm 1 n)
    exact h _ (Projective.kernelShortComplex_shortExact X) n y (ih y)

/-! ### The long exact sequences as `Function.Exact` statements -/

variable {S : ShortComplex C}

/-- Exactness of `Extⁿ(X, S.X₁) → Extⁿ(X, S.X₂) → Extⁿ(X, S.X₃)` at the middle term, for a short
exact sequence `S`. This is `CategoryTheory.Abelian.Ext.covariant_sequence_exact₂` packaged as a
`Function.Exact` statement about the postcomposition maps. -/
theorem exact_postcomp (hS : S.ShortExact) (X : C) (n : ℕ) :
    Function.Exact (Ext.postcomp (Ext.mk₀ S.f) X (add_zero n))
      (Ext.postcomp (Ext.mk₀ S.g) X (add_zero n)) := fun x₂ ↦
  ⟨fun hx ↦ Ext.covariant_sequence_exact₂ X hS x₂ hx, by
    rintro ⟨x₁, rfl⟩
    simp [S.zero]⟩

/-- Exactness of `Extⁿ(S.X₃, Y) → Extⁿ(S.X₂, Y) → Extⁿ(S.X₁, Y)` at the middle term, for a short
exact sequence `S`. This is `CategoryTheory.Abelian.Ext.contravariant_sequence_exact₂` packaged as
a `Function.Exact` statement about the precomposition maps. -/
theorem exact_precomp (hS : S.ShortExact) (Y : C) (n : ℕ) :
    Function.Exact (Ext.precomp (Ext.mk₀ S.g) Y (zero_add n))
      (Ext.precomp (Ext.mk₀ S.f) Y (zero_add n)) := fun x₂ ↦
  ⟨fun hx ↦ Ext.contravariant_sequence_exact₂ hS Y x₂ hx, by
    rintro ⟨x₃, rfl⟩
    simp [S.zero]⟩

/-- The linear postcomposition map has `CategoryTheory.Abelian.Ext.postcomp` as its underlying
function. -/
@[simp]
theorem coe_postcompOfLinear (R : Type t) [CommRing R] [Linear R C] {Y Z : C} {n a b : ℕ}
    (beta : Ext.{w} Y Z n) (X : C) (h : a + n = b) :
    ⇑(Ext.postcompOfLinear beta R X h) = Ext.postcomp beta X h :=
  rfl

/-- The linear precomposition map has `CategoryTheory.Abelian.Ext.precomp` as its underlying
function. -/
@[simp]
theorem coe_precompOfLinear (R : Type t) [CommRing R] [Linear R C] {X Y : C} {n a b : ℕ}
    (alpha : Ext.{w} X Y n) (Z : C) (h : n + a = b) :
    ⇑(Ext.precompOfLinear alpha R Z h) = Ext.precomp alpha Z h :=
  rfl

/-- The `R`-linear form of `TauCeti.exact_postcomp`. -/
theorem exact_postcompOfLinear (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact) (X : C)
    (n : ℕ) :
    Function.Exact (Ext.postcompOfLinear (Ext.mk₀ S.f) R X (add_zero n))
      (Ext.postcompOfLinear (Ext.mk₀ S.g) R X (add_zero n)) := by
  simp only [coe_postcompOfLinear]
  exact exact_postcomp hS X n

/-- The `R`-linear form of `TauCeti.exact_precomp`. -/
theorem exact_precompOfLinear (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact) (Y : C)
    (n : ℕ) :
    Function.Exact (Ext.precompOfLinear (Ext.mk₀ S.g) R Y (zero_add n))
      (Ext.precompOfLinear (Ext.mk₀ S.f) R Y (zero_add n)) := by
  simp only [coe_precompOfLinear]
  exact exact_precomp hS Y n

/-- Exactness of `Extⁿ⁰(X, S.X₃) → Extⁿ¹(X, S.X₁) → Extⁿ¹(X, S.X₂)` for
`n₁ = n₀ + 1`. The first map is postcomposition with the extension class of `S`. -/
theorem exact_postcomp₁ (hS : S.ShortExact) (X : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Ext.postcomp hS.extClass X h)
      (Ext.postcomp (Ext.mk₀ S.f) X (add_zero n₁)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.covariant_sequence_exact₁' X hS n₀ n₁ h)

/-- The `R`-linear form of `TauCeti.exact_postcomp₁`. -/
theorem exact_postcompOfLinear₁ (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact)
    (X : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Ext.postcompOfLinear hS.extClass R X h)
      (Ext.postcompOfLinear (Ext.mk₀ S.f) R X (add_zero n₁)) := by
  simp only [coe_postcompOfLinear]
  exact exact_postcomp₁ hS X n₀ n₁ h

/-- Exactness of `Extⁿ⁰(X, S.X₂) → Extⁿ⁰(X, S.X₃) → Extⁿ¹(X, S.X₁)` for
`n₁ = n₀ + 1`. The second map is postcomposition with the extension class of `S`. -/
theorem exact_postcomp₃ (hS : S.ShortExact) (X : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Ext.postcomp (Ext.mk₀ S.g) X (add_zero n₀))
      (Ext.postcomp hS.extClass X h) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.covariant_sequence_exact₃' X hS n₀ n₁ h)

/-- The `R`-linear form of `TauCeti.exact_postcomp₃`. -/
theorem exact_postcompOfLinear₃ (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact)
    (X : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Ext.postcompOfLinear (Ext.mk₀ S.g) R X (add_zero n₀))
      (Ext.postcompOfLinear hS.extClass R X h) := by
  simp only [coe_postcompOfLinear]
  exact exact_postcomp₃ hS X n₀ n₁ h

/-- Exactness of `Extⁿ⁰(S.X₁, Y) → Extⁿ¹(S.X₃, Y) → Extⁿ¹(S.X₂, Y)` at the middle term, for a
short exact sequence `S` and `n₁ = 1 + n₀`. The first map is precomposition with the extension
class of `S`. This is `CategoryTheory.Abelian.Ext.contravariant_sequence_exact₃'` with its
`AddCommGrpCat` wrapper removed. -/
theorem exact_precomp₃ (hS : S.ShortExact) (Y : C) (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    Function.Exact (Ext.precomp hS.extClass Y h)
      (Ext.precomp (Ext.mk₀ S.g) Y (zero_add n₁)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.contravariant_sequence_exact₃' hS Y n₀ n₁ h)

/-- The `R`-linear form of `TauCeti.exact_precomp₃`. -/
theorem exact_precompOfLinear₃ (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact) (Y : C)
    (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    Function.Exact (Ext.precompOfLinear hS.extClass R Y h)
      (Ext.precompOfLinear (Ext.mk₀ S.g) R Y (zero_add n₁)) := by
  simp only [coe_precompOfLinear]
  exact exact_precomp₃ hS Y n₀ n₁ h

/-- Exactness of `Extⁿ⁰(S.X₂, Y) → Extⁿ⁰(S.X₁, Y) → Extⁿ¹(S.X₃, Y)` at the middle term, for a
short exact sequence `S` and `n₁ = 1 + n₀`. The second map is precomposition with the extension
class of `S`. This is `CategoryTheory.Abelian.Ext.contravariant_sequence_exact₁'` with its
`AddCommGrpCat` wrapper removed. -/
theorem exact_precomp₁ (hS : S.ShortExact) (Y : C) (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    Function.Exact (Ext.precomp (Ext.mk₀ S.f) Y (zero_add n₀))
      (Ext.precomp hS.extClass Y h) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.contravariant_sequence_exact₁' hS Y n₀ n₁ h)

/-- The `R`-linear form of `TauCeti.exact_precomp₁`. -/
theorem exact_precompOfLinear₁ (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact) (Y : C)
    (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    Function.Exact (Ext.precompOfLinear (Ext.mk₀ S.f) R Y (zero_add n₀))
      (Ext.precompOfLinear hS.extClass R Y h) := by
  simp only [coe_precompOfLinear]
  exact exact_precomp₁ hS Y n₀ n₁ h

end TauCeti

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- `Ext.addEquiv₀` is left inverse to `Ext.mk₀`. -/
@[simp]
theorem addEquiv₀_mk₀ {X Y : C} (f : X ⟶ Y) : addEquiv₀ (mk₀ f) = f := by
  rw [← addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]

/-- `Ext.mk₀` takes differences of morphisms to differences. -/
@[simp]
theorem mk₀_sub {X Y : C} (f g : X ⟶ Y) : mk₀ (f - g) = mk₀ f - mk₀ g := by
  rw [sub_eq_add_neg, mk₀_add, mk₀_neg, ← sub_eq_add_neg]

/-- `Ext.mk₀` respects `ℕ`-scalar multiplication. -/
@[simp]
theorem mk₀_nsmul {X Y : C} (n : ℕ) (f : X ⟶ Y) : mk₀.{w} (n • f) = n • mk₀.{w} f :=
  map_nsmul (addEquiv₀ (X := X) (Y := Y)).symm n f

/-- Composition of `Ext` classes is additive in the first argument: differences. -/
@[simp]
theorem sub_comp {X Y Z : C} {n : ℕ} (α β : Ext.{w} X Y n) {m : ℕ} (γ : Ext.{w} Y Z m) {p : ℕ}
    (h : n + m = p) : (α - β).comp γ h = α.comp γ h - β.comp γ h := by
  rw [sub_eq_add_neg, add_comp, neg_comp, ← sub_eq_add_neg]

/-- Composition of `Ext` classes is `ℕ`-linear in the first argument. -/
@[simp]
theorem nsmul_comp {X Y Z : C} {n m p : ℕ} (k : ℕ) (α : Ext.{w} X Y n) (β : Ext.{w} Y Z m)
    (h : n + m = p) : (k • α).comp β h = k • α.comp β h := by
  rw [← bilinearComp_apply_apply, map_nsmul, smul_apply, bilinearComp_apply_apply]

/-- Composition of `Ext` classes is `ℤ`-linear in the first argument. -/
@[simp]
theorem zsmul_comp {X Y Z : C} {n m p : ℕ} (k : ℤ) (α : Ext.{w} X Y n) (β : Ext.{w} Y Z m)
    (h : n + m = p) : (k • α).comp β h = k • α.comp β h := by
  rw [← bilinearComp_apply_apply, map_zsmul, smul_apply, bilinearComp_apply_apply]

/-- Composition of `Ext` classes is `ℤ`-linear in the second argument. -/
@[simp]
theorem comp_zsmul {X Y Z : C} {n m p : ℕ} (α : Ext.{w} X Y n) (k : ℤ) (β : Ext.{w} Y Z m)
    (h : n + m = p) : α.comp (k • β) h = k • α.comp β h := by
  rw [← bilinearComp_apply_apply, map_zsmul, bilinearComp_apply_apply]

/-- Precomposing with `Ext.mk₀ (r • 𝟙 N)` is scalar multiplication by `r`. -/
@[simp]
theorem mk₀_smul_id_comp {R : Type*} [Ring R] [Linear R C] {N M : C} {n : ℕ} (r : R)
    (y : Ext.{w} N M n) : (Ext.mk₀ (r • 𝟙 N)).comp y (zero_add n) = r • y := by
  rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]

/-- If `r • 𝟙 M = 0`, then `r` annihilates `Extⁿ(N, M)` for every `N` and `n`. -/
theorem smul_eq_zero_of_smul_id_eq_zero {R : Type*} [Ring R] [Linear R C] {N M : C} {r : R}
    {n : ℕ} (hM : r • 𝟙 M = 0) (y : Ext.{w} N M n) : r • y = 0 := by
  rw [Ext.smul_eq_comp_mk₀, hM, Ext.mk₀_zero, Ext.comp_zero]

/-- If `r • 𝟙 N = 0`, then `r` annihilates `Extⁿ(N, M)` for every `M` and `n`. -/
theorem smul_eq_zero_of_smul_id_eq_zero_left {R : Type*} [Ring R] [Linear R C] {N M : C} {r : R}
    {n : ℕ} (hN : r • 𝟙 N = 0) (y : Ext.{w} N M n) : r • y = 0 := by
  rw [← mk₀_smul_id_comp, hN, Ext.mk₀_zero, Ext.zero_comp]

/-- If `ℓ • 𝟙 M = 0`, then `ℓ` annihilates `Extⁿ(N, M)` for every `N` and `n`. -/
theorem nsmul_eq_zero_of_nsmul_id_eq_zero {N M : C} {ℓ n : ℕ} (hM : ℓ • 𝟙 M = 0)
    (y : Ext.{w} N M n) : ℓ • y = 0 := by
  rw [← natCast_zsmul (𝟙 M) ℓ] at hM
  -- Pin `Ext.instModule` (from `Linear ℤ C`) so `Nat.cast_smul_eq_nsmul` matches `smul_eq_zero_*`.
  rw [← @Nat.cast_smul_eq_nsmul ℤ _ _ _ Ext.instModule ℓ y]
  exact smul_eq_zero_of_smul_id_eq_zero hM y

/-- Composition of `Ext` classes is associative when the first class has degree zero. -/
theorem comp_assoc_of_first_deg_zero {X Y Z T : C} {a₂ a₃ a₂₃ : ℕ} (α : Ext.{w} X Y 0)
    (β : Ext.{w} Y Z a₂) (γ : Ext.{w} Z T a₃) (h₂₃ : a₂ + a₃ = a₂₃) :
    (α.comp β (zero_add a₂)).comp γ h₂₃ = α.comp (β.comp γ h₂₃) (zero_add a₂₃) :=
  comp_assoc _ _ _ (zero_add a₂) h₂₃ (by lia)

/-- Precomposition with the class of a composite `α' ≫ α` is precomposition with the class of `α`
followed by precomposition with the class of `α'`. -/
theorem precomp_mk₀_comp {X X' X'' : C} (Y : C) (α' : X'' ⟶ X') (α : X' ⟶ X) (n : ℕ) :
    ⇑((mk₀ (α' ≫ α)).precomp Y (zero_add n)) =
      (mk₀ α').precomp Y (zero_add n) ∘ (mk₀ α).precomp Y (zero_add n) := by
  ext x
  simp [mk₀_comp_mk₀_assoc]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.Iso

open Abelian TauCeti

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X X' Y Y' Z Z' : C}

/-- Conjugation of extensions cancels at the common endpoint of a Yoneda product. -/
theorem extAddEquivOfIso_comp (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    {n m t : ℕ} (x : Ext.{w} X Y n) (y : Ext.{w} Y Z m) (h : n + m = t) :
    extAddEquivOfIso a c t (x.comp y h) =
      (extAddEquivOfIso a b n x).comp (extAddEquivOfIso b c m y) h := by
  simp only [extAddEquivOfIso_apply, Ext.comp_assoc_of_first_deg_zero,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

/-- Postcomposition by the vertical arrows of a commutative square commutes with
successive changes of the endpoints of an extension. -/
theorem extAddEquivOfIso_comp_mk₀_of_comm {X'' Y'' : C}
    (a : X ≅ X') (b : Y ≅ Y') (s : X' ≅ X'') (t : Y' ≅ Y'')
    (v : Z ≅ Z') {n : ℕ} (x : Ext.{w} X Y n) (c : Y ⟶ Z) (d : Y'' ⟶ Z')
    (hc : c ≫ v.hom = b.hom ≫ t.hom ≫ d) :
    extAddEquivOfIso (a ≪≫ s) v n (x.comp (Ext.mk₀ c) (add_zero n)) =
      (extAddEquivOfIso s t n (extAddEquivOfIso a b n x)).comp (Ext.mk₀ d) (add_zero n) := by
  simp only [extAddEquivOfIso_apply, Iso.trans_inv, Ext.comp_assoc_of_first_deg_zero,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀, Category.assoc, hc]

end CategoryTheory.Iso

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The functor `Extⁿ(X, -)` is `R`-linear: postcomposition with the class of `r • f` is `r` times
postcomposition with the class of `f`. -/
instance linearExtFunctorObj_linear (R : Type t) [CommRing R] [Linear R C] (X : C) (n : ℕ) :
    (linearExtFunctorObj R X n).Linear R where
  map_smul f r := by
    ext1
    simp only [linearExtFunctorObj_map, Ext.mk₀_smul, Ext.postcompOfLinear, LinearMap.map_smul,
      ModuleCat.hom_ofHom, ModuleCat.hom_smul]
    -- The two sides differ only in how the `R`-module structure of `Extⁿ(X, Y)` is reached:
    -- directly on the left, through `ModuleCat.of` on the right.
    rfl

end CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {S : ShortComplex C}
  (hS : S.ShortExact)
include hS

/-- **Dimension shifting.** If `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is short exact and
`Extⁿ⁺¹(P, S.X₂)` and `Extⁿ⁺²(P, S.X₂)` vanish, then the connecting map
`Extⁿ⁺¹(P, S.X₃) ⟶ Extⁿ⁺²(P, S.X₁)` is bijective. -/
theorem extClass_postcomp_bijective (P : C) {n m : ℕ} (h : n + 1 + 1 = m)
    (h₁ : Subsingleton (Ext.{w} P S.X₂ (n + 1))) (h₂ : Subsingleton (Ext.{w} P S.X₂ m)) :
    Function.Bijective (hS.extClass.postcomp P h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ P hS x h hx
    rw [Subsingleton.elim z 0, Ext.zero_comp]
  · exact Ext.covariant_sequence_exact₁ P hS x (Subsingleton.elim _ _) h

/-- **Dimension shifting along an injective middle term.** If `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is
short exact and `S.X₂` is injective, the connecting map `Extⁿ⁺¹(P, S.X₃) ⟶ Extⁿ⁺²(P, S.X₁)` is
bijective. -/
theorem extClass_postcomp_bijective_of_injective [Injective S.X₂] (P : C) {n m : ℕ}
    (h : n + 1 + 1 = m) : Function.Bijective (hS.extClass.postcomp P h) := by
  subst h
  exact hS.extClass_postcomp_bijective P rfl (Ext.subsingleton_of_injective P S.X₂ n)
    (Ext.subsingleton_of_injective P S.X₂ (n + 1))

/-- **Degree-one classes into the kernel of a short exact sequence.** If
`0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is short exact and `Ext¹(X, S.X₂) = 0`, for instance when `S.X₂` is
injective, every class of `Ext¹(X, S.X₁)` is the image of a morphism `X ⟶ S.X₃` under the
connecting map. -/
theorem exists_mk₀_comp_extClass_eq {X : C} [Subsingleton (Ext.{w} X S.X₂ 1)]
    (e : Ext.{w} X S.X₁ 1) : ∃ a : X ⟶ S.X₃, (Ext.mk₀ a).comp hS.extClass (zero_add 1) = e := by
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ X hS e (Subsingleton.elim _ _) rfl
  exact ⟨Ext.addEquiv₀ a, by simpa using ha⟩

/-- **Lifting along the quotient map.** If `S` is short exact, the connecting map kills the class
of a morphism `a : X ⟶ S.X₃` exactly when `a` lifts along `S.g`. -/
theorem mk₀_comp_extClass_eq_zero_iff {X : C} (a : X ⟶ S.X₃) :
    (Ext.mk₀ a).comp hS.extClass (zero_add 1) = 0 ↔ ∃ b : X ⟶ S.X₂, b ≫ S.g = a := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ a) rfl h
    refine ⟨Ext.addEquiv₀ b, (Ext.mk₀_bijective _ _).1 ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply] using hb
  · rw [← hb, ← Ext.mk₀_comp_mk₀_assoc, hS.comp_extClass, Ext.comp_zero]

/-- **Extending along the kernel inclusion.** If `S` is short exact, pushing the extension class
forward along `a : S.X₁ ⟶ Y` vanishes exactly when `a` extends along `S.f`. -/
theorem extClass_comp_mk₀_eq_zero_iff {Y : C} (a : S.X₁ ⟶ Y) :
    hS.extClass.comp (Ext.mk₀ a) (add_zero 1) = 0 ↔ ∃ b : S.X₂ ⟶ Y, S.f ≫ b = a := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ a) rfl h
    refine ⟨Ext.addEquiv₀ b, (Ext.mk₀_bijective _ _).1 ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply] using hb
  · rw [← hb, ← Ext.mk₀_comp_mk₀, hS.extClass_comp_assoc]

/-- The extension class of a short exact sequence vanishes if and only if its monomorphism
splits. -/
theorem extClass_eq_zero_iff_isSplitMono : hS.extClass = 0 ↔ IsSplitMono S.f := by
  rw [← Ext.comp_mk₀_id hS.extClass, hS.extClass_comp_mk₀_eq_zero_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w, hw⟩⟩, fun ⟨⟨h⟩⟩ ↦ ⟨h.retraction, h.id⟩⟩

/-- **Restriction to a subobject with projective quotient**: if `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is
short exact and `S.X₃` is projective, precomposition with `S.f` is a bijection
`Extⁿ⁺¹(S.X₂, Y) ⟶ Extⁿ⁺¹(S.X₁, Y)`, since `Extⁿ⁺¹(S.X₃, Y)` and `Extⁿ⁺²(S.X₃, Y)` vanish. -/
theorem precomp_mk₀_f_bijective_of_projective [Projective S.X₃] (Y : C) (n : ℕ) :
    Function.Bijective (Ext.precomp (Ext.mk₀ S.f) Y (zero_add (n + 1))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS Y x hx
    rw [Ext.eq_zero_of_projective z, Ext.comp_zero]
  · exact Ext.contravariant_sequence_exact₁ hS Y x (n₁ := n + 2) (by lia)
      (Ext.eq_zero_of_projective _)

/-- **Injectivity of restriction along the quotient map**: if `S` is short exact, precomposition
with `S.g` is injective on `Extⁿ(-, Y)` as soon as precomposition with `S.f` is onto
`Extⁿ⁻¹(S.X₁, Y)`: in degree zero because `S.g` is an epimorphism, and in positive degree because
the connecting map then vanishes. -/
theorem precomp_mk₀_g_injective (Y : C) {n : ℕ}
    (h : ∀ m, m + 1 = n → Function.Surjective ((Ext.mk₀ S.f).precomp Y (zero_add m))) :
    Function.Injective ((Ext.mk₀ S.g).precomp Y (zero_add n)) := by
  cases n with
  | zero =>
    have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y S.g
  | succ n =>
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y x hx (add_comm 1 n)
    obtain ⟨z, rfl⟩ := h n rfl y
    simp

/-- Let `S` be short exact and `n₀ + 1 = n₁`. If postcomposition with `S.g` maps `Extⁿ⁰(P, S.X₂)`
onto `Extⁿ⁰(P, S.X₃)`, then postcomposition with `S.f` is injective on `Extⁿ¹(P, S.X₁)`. -/
theorem postcomp_mk₀_f_injective (P : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (hg : Function.Surjective ((Ext.mk₀.{w} S.g).postcomp P (add_zero n₀))) :
    Function.Injective ((Ext.mk₀.{w} S.f).postcomp P (add_zero n₁)) :=
  ((TauCeti.exact_postcomp₃ hS P n₀ n₁ h).surjective_iff_injective
    (TauCeti.exact_postcomp₁ hS P n₀ n₁ h)).mp hg

/-- **`Ext` vanishing on the kernel**: if `S` is short exact, then `Extⁿ(S.X₁, Y) = 0` as soon as
`Extⁿ(S.X₂, Y) = 0` and `Extⁿ⁺¹(S.X₃, Y) = 0`. -/
theorem ext_X₁_eq_zero {Y : C} {n : ℕ}
    (h₂ : ∀ x : Ext.{w} S.X₂ Y n, x = 0) (h₃ : ∀ x : Ext.{w} S.X₃ Y (n + 1), x = 0)
    (x : Ext.{w} S.X₁ Y n) : x = 0 := by
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y x (add_comm 1 n) (h₃ _)
  rw [h₂ y, Ext.comp_zero]

/-- **Extension along a monomorphism with orthogonal cokernel**: if `S` is short exact and
`Ext¹(S.X₃, Y) = 0`, every morphism `S.X₁ ⟶ Y` extends along `S.f`. -/
lemma exists_f_comp_eq_of_ext_eq_zero {Y : C} (h : ∀ x : Ext.{w} S.X₃ Y 1, x = 0)
    (ψ : S.X₁ ⟶ Y) : ∃ g : S.X₂ ⟶ Y, S.f ≫ g = ψ :=
  (hS.extClass_comp_mk₀_eq_zero_iff ψ).1 (h _)

/-- **Extension along a monomorphism kills `Ext¹` of the cokernel**: if `S` is short exact with
projective middle term and every morphism `S.X₁ ⟶ Y` extends along `S.f`, then
`Ext¹(S.X₃, Y) = 0`. This is the converse of `exists_f_comp_eq_of_ext_eq_zero`. -/
lemma ext_eq_zero_of_exists_f_comp_eq [Projective S.X₂] {Y : C}
    (h : ∀ φ : S.X₁ ⟶ Y, ∃ ψ : S.X₂ ⟶ Y, S.f ≫ ψ = φ) (x : Ext.{w} S.X₃ Y 1) : x = 0 := by
  have := (Ext.one_subsingleton_iff_of_projective Y S hS inferInstance).2 fun x₁ ↦ by
    obtain ⟨ψ, hψ⟩ := h (Ext.addEquiv₀ x₁)
    refine ⟨Ext.mk₀ ψ, ?_⟩
    -- `Ext.precomp` is an abbreviation for composition, with no simp lemma for its application.
    change (Ext.mk₀ S.f).comp (Ext.mk₀ ψ) (add_zero 0) = x₁
    rw [Ext.mk₀_comp_mk₀, hψ, Ext.mk₀_addEquiv₀_apply]
  exact Subsingleton.elim _ _

/-- **Lifting against the quotient map.** Let `0 ⟶ K ⟶ M ⟶ L ⟶ 0` be short exact. A monomorphism
whose cokernel `Q` satisfies `Ext¹(Q, K) = 0` has the left lifting property against `M ⟶ L`. -/
theorem hasLiftingProperty_of_subsingleton_ext_one {A B : C} (i : A ⟶ B) [Mono i]
    [Subsingleton (Ext.{w} (cokernel i) S.X₁ 1)] : HasLiftingProperty i S.g where
  sq_hasLift {a b} sq := by
    have hT : (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
      TauCeti.cokernelSequence_shortExact i
    have := hS.mono_f
    -- The class of `b` in `Ext¹(B, K)` restricts to zero on `A`, so it vanishes and `b` lifts.
    obtain ⟨b', hb'⟩ := (hS.mk₀_comp_extClass_eq_zero_iff b).1 <| by
      obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₂ hT S.X₁
        ((Ext.mk₀ b).comp hS.extClass (zero_add 1)) <| by
          rw [Ext.mk₀_comp_mk₀_assoc, ← sq.w]
          exact (hS.mk₀_comp_extClass_eq_zero_iff _).2 ⟨a, rfl⟩
      rw [← hz, Subsingleton.elim z 0, Ext.comp_zero]
    -- The discrepancy `i ≫ b' - a` factors through `K` and extends along `i`.
    have hd : (i ≫ b' - a) ≫ S.g = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hb', sq.w, sub_self]
    obtain ⟨e, he⟩ := hT.exists_f_comp_eq_of_ext_eq_zero
      (fun _ ↦ Subsingleton.elim _ _) (hS.exact.lift _ hd)
    refine ⟨⟨⟨b' - e ≫ S.f, ?_, ?_⟩⟩⟩
    · rw [Preadditive.comp_sub, ← Category.assoc, he, ShortComplex.Exact.lift_f, sub_sub_cancel]
    · rw [Preadditive.sub_comp, hb', Category.assoc, S.zero, comp_zero, sub_zero]

/-- **Lifting properties kill `Ext¹`.** Let `0 ⟶ K ⟶ M ⟶ L ⟶ 0` be short exact. If a morphism
`i` has the left lifting property against `M ⟶ L` and its cokernel `Q` satisfies
`Ext¹(Q, M) = 0`, then `Ext¹(Q, K) = 0`. -/
theorem subsingleton_ext_one_of_hasLiftingProperty {A B : C} (i : A ⟶ B)
    [HasLiftingProperty i S.g] [Subsingleton (Ext.{w} (cokernel i) S.X₂ 1)] :
    Subsingleton (Ext.{w} (cokernel i) S.X₁ 1) := by
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  obtain ⟨g, rfl⟩ := hS.exists_mk₀_comp_extClass_eq e
  have sq : CommSq 0 i S.g (cokernel.π i ≫ g) := ⟨by simp⟩
  refine (hS.mk₀_comp_extClass_eq_zero_iff g).2 ⟨cokernel.desc i sq.lift (by rw [sq.fac_left]), ?_⟩
  rw [← cancel_epi (cokernel.π i), cokernel.π_desc_assoc, sq.fac_right]

/-- The contravariant long exact sequence in `Ext(-, F)` induced by a short exact sequence `hS` in
an abelian category with `HasExt`. -/
@[expose] noncomputable def extContravariantLongExactSeq (F : C) : TauCeti.LongExactSeq where
  A n := Ext.{w} S.X₃ F n
  B n := Ext.{w} S.X₂ F n
  C n := Ext.{w} S.X₁ F n
  f n := (Ext.mk₀ S.g).precomp F (zero_add n)
  g n := (Ext.mk₀ S.f).precomp F (zero_add n)
  δ n := hS.extClass.precomp F (add_comm 1 n)
  exact_f_g n := TauCeti.exact_precomp hS F n
  exact_g_delta n := TauCeti.exact_precomp₁ hS F n (n + 1) (add_comm 1 n)
  exact_delta_f n := TauCeti.exact_precomp₃ hS F n (n + 1) (add_comm 1 n)
  injective_f := have := hS.epi_g; Ext.precomp_mk₀_injective_of_epi F S.g

/-- The `f` map of `extContravariantLongExactSeq` is precomposition with `Ext.mk₀ S.g`. -/
@[simp]
lemma extContravariantLongExactSeq_f (F : C) (n : ℕ) (x : Ext.{w} S.X₃ F n) :
    (hS.extContravariantLongExactSeq F).f n x = (Ext.mk₀ S.g).comp x (zero_add n) :=
  rfl

/-- The `g` map of `extContravariantLongExactSeq` is precomposition with `Ext.mk₀ S.f`. -/
@[simp]
lemma extContravariantLongExactSeq_g (F : C) (n : ℕ) (x : Ext.{w} S.X₂ F n) :
    (hS.extContravariantLongExactSeq F).g n x = (Ext.mk₀ S.f).comp x (zero_add n) :=
  rfl

/-- The connecting map `δ` of `extContravariantLongExactSeq` is precomposition by `hS.extClass`. -/
@[simp]
lemma extContravariantLongExactSeq_δ (F : C) (n : ℕ) (x : Ext.{w} S.X₁ F n) :
    (hS.extContravariantLongExactSeq F).δ n x = hS.extClass.comp x (add_comm 1 n) :=
  rfl

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **Naturality of the contravariant connecting map.** For a morphism `φ : S₁ ⟶ S₂` of short exact
sequences, the connecting maps `Extⁿ(Sᵢ.X₁, Y) ⟶ Extⁿ⁺¹(Sᵢ.X₃, Y)`, which are precomposition with
the extension classes, commute with precomposition by `φ.τ₁` and `φ.τ₃`. -/
lemma mk₀_τ₃_comp_extClass_comp {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact)
    (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) {Y : C} {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : Ext.{w} S₂.X₁ Y n₀) :
    (Ext.mk₀ φ.τ₃).comp (hS₂.extClass.comp x h) (zero_add n₁) =
      hS₁.extClass.comp ((Ext.mk₀ φ.τ₁).comp x (zero_add n₀)) h := by
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) h (by lia), ← hS₁.extClass_naturality hS₂ φ,
    Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n₀) (by lia)]

/-- A morphism `φ : S₁ ⟶ S₂` of short exact sequences, with `Ext^{j+1}(P, S₁.X₂)` and
`Ext^{j+1}(P, S₂.X₂)` trivial, induces a bijection `Ext^{j+1}(P, S₁.X₁) → Ext^{j+1}(P, S₂.X₁)`
as soon as `Ext^j(P, φ.τ₂)` is surjective and `Ext^j(P, φ.τ₃)` is bijective (right-exact case of
the five lemma for the long exact `Ext` sequences). -/
theorem postcomp_mk₀_τ₁_bijective {S₁ S₂ : ShortComplex C}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (P : C) (j : ℕ)
    [Subsingleton (Ext.{w} P S₁.X₂ (j + 1))] [Subsingleton (Ext.{w} P S₂.X₂ (j + 1))]
    (hτ₂ : Function.Surjective ((Ext.mk₀ φ.τ₂).postcomp P (add_zero j) :
      Ext.{w} P S₁.X₂ j →+ Ext.{w} P S₂.X₂ j))
    (hτ₃ : Function.Bijective ((Ext.mk₀ φ.τ₃).postcomp P (add_zero j) :
      Ext.{w} P S₁.X₃ j →+ Ext.{w} P S₂.X₃ j)) :
    Function.Bijective ((Ext.mk₀ φ.τ₁).postcomp P (add_zero (j + 1)) :
      Ext.{w} P S₁.X₁ (j + 1) →+ Ext.{w} P S₂.X₁ (j + 1)) := by
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _
    (AddMonoidHom.ext fun y ↦ ?_) (AddMonoidHom.ext fun y ↦ ?_)
    (TauCeti.exact_postcomp₃ hS₁ P j (j + 1) rfl) (TauCeti.exact_postcomp₃ hS₂ P j (j + 1) rfl)
    hτ₂ hτ₃ (fun x ↦ Ext.covariant_sequence_exact₁ _ hS₁ x (Subsingleton.elim _ _) rfl)
    (fun x ↦ Ext.covariant_sequence_exact₁ _ hS₂ x (Subsingleton.elim _ _) rfl)
  · simp [φ.comm₂₃]
  · simp [ShortComplex.ShortExact.extClass_naturality hS₁ hS₂ φ]

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Abelian

/-- The connecting classes `(hS X).extClass` of an objectwise short exact sequence of functors `S`
are natural in `X`. -/
theorem Ext.mk₀_map_comp_extClass {D : Type*} [Category* D] {C : Type u} [Category.{v} C]
    [Abelian C] [HasExt.{w} C] (S : ShortComplex (D ⥤ C))
    (hS : ∀ X : D, (S.map ((evaluation D C).obj X)).ShortExact) {X Y : D} (f : X ⟶ Y) :
    (Ext.mk₀ (S.X₃.map f)).comp (hS Y).extClass (zero_add 1) =
      (hS X).extClass.comp (Ext.mk₀ (S.X₁.map f)) (add_zero 1) :=
  -- The components of `S.mapNatTrans ((evaluation D C).map f)` are by definition the `S.Xᵢ.map f`.
  ((hS X).extClass_naturality (hS Y) (S.mapNatTrans ((evaluation D C).map f))).symm

end CategoryTheory.Abelian

namespace DerivedCategory

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]

/-- If `Extⁿ(X, Y) = 0`, there are no nonzero morphisms from `X` placed in degree `n` to `Y` placed
in degree zero. -/
lemma singleFunctor_hom_eq_zero_of_ext {X Y : C} {n : ℕ} (h : ∀ e : Ext.{w} X Y n, e = 0)
    (f : (singleFunctor C n).obj X ⟶ (singleFunctor C 0).obj Y) : f = 0 := by
  -- Shifting by `n` turns `f` into a morphism `X ⟶ Y⟦n⟧`, which is the image of an `Ext` class.
  apply (shiftFunctor (DerivedCategory C) (n : ℤ)).map_injective
  obtain ⟨e, he⟩ := Ext.homEquiv.surjective
    (((singleFunctors C).shiftIso (n : ℤ) 0 n (add_zero _)).inv.app X ≫
      (shiftFunctor (DerivedCategory C) (n : ℤ)).map f)
  rw [h e, ← Ext.hom, Ext.zero_hom] at he
  rw [Functor.map_zero, ← cancel_epi (((singleFunctors C).shiftIso (n : ℤ) 0 n
    (add_zero _)).inv.app X), ← he, comp_zero]

omit [HasExt.{w} C] in
/-- If `S` has projective dimension `< d` and `X` lies in `D^{≤ p}` with `p + d ≤ n`, then every
morphism from `S` placed in degree `n` to `X` is zero. The object `X` may be unbounded below. -/
theorem singleFunctor_hom_eq_zero_of_hasProjectiveDimensionLT (S : C) (d : ℕ)
    [HasProjectiveDimensionLT S d] {X : DerivedCategory C} {n p : ℤ} [X.IsLE p]
    (hn : p + d ≤ n) (f : (singleFunctor C n).obj S ⟶ X) : f = 0 := by
  let := HasExt.standard C
  have : ((singleFunctor C n).obj S).IsGE p := TStructure.t.isGE_of_ge _ p n (by lia)
  obtain ⟨Y, u, v, rfl⟩ := exists_comp_singleFunctor_eq p f
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = p + i := ⟨(n - p).toNat, by lia⟩
  -- After the shift by `p`, the morphism `u` goes from `S` in degree `i` to `Y` in degree zero.
  suffices hu : u = 0 by rw [hu, zero_comp]
  let e₁ := ((singleFunctors C).shiftIso p i (p + i) rfl).app S
  let e₂ := ((singleFunctors C).shiftIso p 0 p (add_zero p)).app Y
  refine (shiftFunctor _ p).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono e₂.hom, ← cancel_epi e₁.inv, zero_comp, comp_zero]
  exact singleFunctor_hom_eq_zero_of_ext
    (fun x ↦ x.eq_zero_of_hasProjectiveDimensionLT d (by lia)) _

end DerivedCategory
