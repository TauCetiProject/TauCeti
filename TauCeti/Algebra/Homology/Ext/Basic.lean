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
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.FiveLemma
import TauCeti.CategoryTheory.Abelian.Projective.Dimension

/-!
# Transport and exactness lemmas for `Ext` groups

This file collects general `Ext` API that Mathlib does not state in this form:

* the transport of `Extⁿ(X, Y)` along isomorphisms `X ≅ X'` and `Y ≅ Y'`, additively as
  `TauCeti.extAddEquivOfIso` and `R`-linearly as `TauCeti.extLinearEquivOfIso`;
* `CategoryTheory.Abelian.Ext.mk₀_sub`, `CategoryTheory.Abelian.Ext.sub_comp`,
  `CategoryTheory.Abelian.Ext.zsmul_comp`, and `CategoryTheory.Abelian.Ext.comp_zsmul`: `Ext.mk₀`
  and composition of `Ext` classes respect differences and `ℤ`-scalar multiplication, complementing
  Mathlib's `mk₀_add`, `mk₀_neg`, `add_comp` and `neg_comp`;
* `CategoryTheory.Abelian.Ext.comp_assoc_of_first_deg_zero`: associativity of composition when the
  first class has degree zero, complementing Mathlib's `comp_assoc_of_second_deg_zero` and
  `comp_assoc_of_third_deg_zero`, `CategoryTheory.Abelian.Ext.precomp_mk₀_comp` (precomposition
  with the class of a composite is the composite of the precompositions),
  `CategoryTheory.Abelian.Ext.mk₀_zsmul`, `CategoryTheory.Abelian.Ext.mk₀_sum_zsmul`,
  `CategoryTheory.Abelian.Ext.precomp_mk₀_sum_zsmul` (distributivity of `Ext.mk₀` and
  precomposition over finite `ℤ`-linear combinations), and
  `CategoryTheory.Abelian.Ext.precomp_mk₀_eq_zero_of_comp_eq_zero` (pullback vanishing from
  `g ≫ α = 0` when precomposition with `g` is injective);
* in degree zero, `CategoryTheory.Abelian.Ext.addEquiv₀` is left inverse to
  `CategoryTheory.Abelian.Ext.mk₀` (`CategoryTheory.Abelian.Ext.addEquiv₀_mk₀`), and composition
  with `CategoryTheory.Abelian.Ext.mk₀ f` corresponds under `CategoryTheory.Abelian.Ext.addEquiv₀`
  to composition with `f` (`TauCeti.ext_addEquiv₀_mk₀_comp` and `TauCeti.ext_addEquiv₀_comp_mk₀`);
* the vanishing of `Extⁿ(X, Y)` when either of the two objects is a zero object, and its transport
  along an isomorphism of the first argument (`TauCeti.ext_eq_zero_of_iso`);
* precomposition with a morphism that factors through a projective object kills `Extⁿ⁺¹`
  (`TauCeti.ext_mk₀_comp_eq_zero_of_projective`), so `r` annihilates `Extⁿ⁺¹(X, Z)` when
  `r • 𝟙 X` factors through a projective object (`TauCeti.ext_smul_eq_zero_of_projective`);
* short exact cokernel sequences, the cokernel sequence of the chosen embedding into an injective
  object with the morphisms of such sequences extending a given morphism
  (`TauCeti.injectiveCokernelSequenceMap`), a dimension-shift criterion for vanishing of the next
  `Ext` group, and dimension-shifting induction on `Ext`
  (`CategoryTheory.Abelian.Ext.induction_of_enoughInjectives` and
  `CategoryTheory.Abelian.Ext.induction_of_enoughProjectives`);
* Mathlib's long exact `Ext` sequences of a short exact sequence `S`, repackaged as
  `Function.Exact` statements about the composition maps: `TauCeti.exact_postcomp` and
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
  (`CategoryTheory.ShortComplex.ShortExact.extClass_postcomp_bijective`);
* restriction along `S.f` is a bijection `Extⁿ⁺¹(S.X₂, Y) ⟶ Extⁿ⁺¹(S.X₁, Y)` when the cokernel
  `S.X₃` is projective
  (`CategoryTheory.ShortComplex.ShortExact.precomp_mk₀_f_bijective_of_projective`);
* the right-exact case of the five lemma for covariant `Ext` along a morphism of short exact
  sequences: when `Ext^{j + 1}(P, S₁.X₂)` and `Ext^{j + 1}(P, S₂.X₂)` vanish, surjectivity on the
  second and bijectivity on the third terms in degree `j` give bijectivity on the first terms in
  degree `j + 1` (`CategoryTheory.ShortComplex.ShortExact.postcomp_mk₀_τ₁_bijective`);
* precomposition with `S.g` is injective on `Extⁿ(-, Y)` when precomposition with `S.f` is onto
  `Extⁿ⁻¹(S.X₁, Y)` (`CategoryTheory.ShortComplex.ShortExact.precomp_mk₀_g_injective`);
* extension of morphisms along a short exact sequence `S` whose cokernel `S.X₃` has
  `Ext¹(S.X₃, Y) = 0` (`CategoryTheory.ShortComplex.ShortExact.exists_f_comp_eq_of_ext_eq_zero`),
  and conversely when `S.X₂` is projective
  (`CategoryTheory.ShortComplex.ShortExact.ext_eq_zero_of_exists_f_comp_eq`);
* the vanishing of morphisms from `X` placed in degree `n` to `Y` placed in degree zero in the
  derived category when `Extⁿ(X, Y) = 0` (`DerivedCategory.singleFunctor_hom_eq_zero_of_ext`).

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

omit [HasExt C] in
/-- A morphism `f : Y ⟶ Y'` extends to a morphism between the cokernel sequences of the chosen
embeddings of `Y` and `Y'` into injective objects. Its middle component is a factorization of
`f` followed by the embedding of `Y'` through the embedding of `Y`, which exists because the
target is injective; its last component is the induced map of cokernels. The extension is a
choice, not unique. -/
noncomputable def injectiveCokernelSequenceMap {Y Y' : C} (f : Y ⟶ Y') :
    injectiveCokernelSequence Y ⟶ injectiveCokernelSequence Y' where
  τ₁ := f
  τ₂ := Injective.factorThru (f ≫ Injective.ι Y') (Injective.ι Y)
  τ₃ := cokernel.map (Injective.ι Y) (Injective.ι Y') f
    (Injective.factorThru (f ≫ Injective.ι Y') (Injective.ι Y))
    (Injective.comp_factorThru _ _).symm
  comm₁₂ := (Injective.comp_factorThru _ _).symm
  comm₂₃ := (cokernel.π_desc _ _ _).symm

omit [HasExt C] in
@[simp]
lemma injectiveCokernelSequenceMap_τ₁ {Y Y' : C} (f : Y ⟶ Y') :
    (injectiveCokernelSequenceMap f).τ₁ = f :=
  (rfl)

omit [HasExt C] in
@[simp]
lemma injectiveCokernelSequenceMap_τ₂ {Y Y' : C} (f : Y ⟶ Y') :
    (injectiveCokernelSequenceMap f).τ₂ =
      Injective.factorThru (f ≫ Injective.ι Y') (Injective.ι Y) :=
  (rfl)

omit [HasExt C] in
@[simp]
lemma injectiveCokernelSequenceMap_τ₃ {Y Y' : C} (f : Y ⟶ Y') :
    (injectiveCokernelSequenceMap f).τ₃ =
      cokernel.map (Injective.ι Y) (Injective.ι Y') f
        (Injective.factorThru (f ≫ Injective.ι Y') (Injective.ι Y))
        (Injective.comp_factorThru _ _).symm :=
  (rfl)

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

/-- Composition of `Ext` classes is additive in the first argument: differences. -/
@[simp]
theorem sub_comp {X Y Z : C} {n : ℕ} (α β : Ext.{w} X Y n) {m : ℕ} (γ : Ext.{w} Y Z m) {p : ℕ}
    (h : n + m = p) : (α - β).comp γ h = α.comp γ h - β.comp γ h := by
  rw [sub_eq_add_neg, add_comp, neg_comp, ← sub_eq_add_neg]

/-- Composition of `Ext` classes is `ℤ`-linear in the first argument. -/
@[simp]
theorem zsmul_comp {X Y Z : C} {n m p : ℕ} (k : ℤ) (α : Ext.{w} X Y n) (β : Ext.{w} Y Z m)
    (h : n + m = p) : (k • α).comp β h = k • α.comp β h := by
  rw [← bilinearComp_apply_apply, map_zsmul, AddMonoidHom.zsmul_apply, bilinearComp_apply_apply]

/-- Composition of `Ext` classes is `ℤ`-linear in the second argument. -/
@[simp]
theorem comp_zsmul {X Y Z : C} {n m p : ℕ} (α : Ext.{w} X Y n) (k : ℤ) (β : Ext.{w} Y Z m)
    (h : n + m = p) : α.comp (k • β) h = k • α.comp β h := by
  rw [← bilinearComp_apply_apply, map_zsmul, bilinearComp_apply_apply]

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

/-- `Ext.mk₀` respects `ℤ`-scalar multiplication. -/
@[simp]
lemma mk₀_zsmul {X Y : C} (k : ℤ) (f : X ⟶ Y) : mk₀ (k • f) = k • mk₀ f :=
  -- `Ext.addEquiv₀.symm` is definitionally `Ext.mk₀`.
  map_zsmul (addEquiv₀ (C := C)).symm k f

/-- `Ext.mk₀` distributes over finite integer linear combinations indexed by a `Finset`. -/
lemma mk₀_sum_zsmul {X Y : C} {ι : Type*} (s : Finset ι) (c : ι → ℤ) (f : ι → (X ⟶ Y)) :
    mk₀ (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • mk₀ (f i) := by
  -- `Ext.addEquiv₀.symm` is definitionally `Ext.mk₀` (cf. Mathlib's `Ext.mk₀_sum`).
  have h : mk₀ (∑ i ∈ s, c i • f i) = ∑ i ∈ s, mk₀ (c i • f i) :=
    map_sum (addEquiv₀ (C := C)).symm (fun i ↦ c i • f i) s
  simpa only [mk₀_zsmul] using h

/-- Precomposition of a fixed class `x : Extⁿ(Z, F)` with `Ext.mk₀` distributes over finite
integer linear combinations of morphisms `X ⟶ Z`. -/
lemma precomp_mk₀_sum_zsmul {X Z F : C} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (X ⟶ Z)) {n : ℕ} (x : Ext.{w} Z F n) :
    (mk₀ (∑ i ∈ s, c i • f i)).precomp F (zero_add n) x =
      ∑ i ∈ s, c i • (mk₀ (f i)).precomp F (zero_add n) x := by
  rw [mk₀_sum_zsmul]
  have h := map_sum (x.postcomp X (zero_add n)) (fun i ↦ c i • mk₀ (f i)) s
  simp only [map_zsmul, postcomp, AddMonoidHom.flip_apply, bilinearComp_apply_apply] at h
  simpa only [precomp, bilinearComp_apply_apply] using h

/-- If `g ≫ α = 0` and precomposition with `Ext.mk₀ g` is injective on `Extⁿ(-, F)`, then
precomposition with `Ext.mk₀ α` vanishes on `Extⁿ(-, F)`. -/
lemma precomp_mk₀_eq_zero_of_comp_eq_zero {X' X Z F : C} {g : X' ⟶ X} {α : X ⟶ Z}
    (hg : g ≫ α = 0) {n : ℕ}
    (hinj : Function.Injective ((mk₀ g).precomp F (zero_add n))) (x : Ext.{w} Z F n) :
    (mk₀ α).precomp F (zero_add n) x = 0 := by
  apply hinj
  rw [map_zero, ← Function.comp_apply (f := (mk₀ g).precomp F (zero_add n)),
    ← precomp_mk₀_comp, hg, mk₀_zero]
  simpa only [precomp, bilinearComp_apply_apply] using zero_comp X' 0 x n (zero_add n)

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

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

/-- **Extension along a monomorphism with orthogonal cokernel**: if `S` is short exact and
`Ext¹(S.X₃, Y) = 0`, every morphism `S.X₁ ⟶ Y` extends along `S.f`. -/
lemma exists_f_comp_eq_of_ext_eq_zero {Y : C} (h : ∀ x : Ext.{w} S.X₃ Y 1, x = 0)
    (ψ : S.X₁ ⟶ Y) : ∃ g : S.X₂ ⟶ Y, S.f ≫ g = ψ := by
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ ψ) (n₁ := 1) rfl (h _)
  refine ⟨Ext.addEquiv₀ x, Ext.homEquiv₀.symm.injective ?_⟩
  rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
  exact hx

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

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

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

end DerivedCategory
