/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp

/-!
# `Ext` out of the cokernel of a morphism in the image of a functor

Let `Φ : C ⥤ A` be a functor to an abelian category and `i : U ⟶ V` a morphism of `C`. This file
studies the *relative* `Ext` groups `Extⁿ(coker (Φ i), F)`
(`TauCeti.RelativeExt`). When `Φ i` is a monomorphism they sit in the long exact sequence of the
pair

`⋯ ⟶ Extⁿ(coker (Φ i), F) ⟶ Extⁿ(Φ V, F) ⟶ Extⁿ(Φ U, F) ⟶ Extⁿ⁺¹(coker (Φ i), F) ⟶ ⋯`,

and for `i : U ⟶ U'` and `j : U' ⟶ V` with `Φ j` a monomorphism in the long exact sequence of the
triple

`⋯ ⟶ Extⁿ(coker (Φ j), F) ⟶ Extⁿ(coker (Φ (i ≫ j)), F) ⟶ Extⁿ(coker (Φ i), F) ⟶ ⋯`.

The sequence of the pair is natural in commutative squares and that of the triple in commutative
ladders, and both are compatible with composition with `Ext` classes of `F`.

The main example is the relative cohomology of a morphism of a site, where `Φ` sends an object to
the free abelian sheaf it generates. Since `Φ` is arbitrary, this covers both the free sheaves on
representable presheaves (`CategoryTheory.Sheaf.relativeH'`) and those on universe-lifted
representable presheaves (`CategoryTheory.Sheaf.uliftRelativeH'`).

## Main declarations

* `TauCeti.relativeCokernel Φ i`: the cokernel of `Φ.map i`, with the map
  `TauCeti.relativeCokernelMap` induced by a commutative square and the isomorphism
  `TauCeti.relativeCokernelIso` induced by an isomorphism of functors;
* `TauCeti.relativeCokernelSequence` and `TauCeti.relativeCokernelTripleSequence`: the sequences of
  a pair and of a triple, short exact by `TauCeti.cokernelSequence_shortExact` and
  `TauCeti.relativeCokernelTripleSequence_shortExact`;
* `TauCeti.RelativeExt Φ i F n`: the group `Extⁿ(coker (Φ i), F)`;
* `TauCeti.RelativeExt.toExt` and `TauCeti.RelativeExt.δ`: the maps of the long exact sequence of
  the pair, whose exactness is `RelativeExt.exact_toExt_precomp`, `RelativeExt.exact_precomp_δ` and
  `RelativeExt.exact_δ_toExt`;
* `TauCeti.RelativeExt.map` and `TauCeti.RelativeExt.mapAddEquiv`: the map induced by a commutative
  square, compatible with the sequences of the pairs by `RelativeExt.toExt_map` and
  `RelativeExt.map_δ`;
* `TauCeti.RelativeExt.tripleδ`: the connecting map of the triple, whose exactness is
  `RelativeExt.exact_map_map`, `RelativeExt.exact_map_tripleδ` and `RelativeExt.exact_tripleδ_map`;
  it is `δ` after `toExt` (`RelativeExt.tripleδ_eq_δ_toExt`) and natural in the triple
  (`RelativeExt.map_tripleδ`);
* `TauCeti.RelativeExt.congr`: isomorphic functors have the same relative `Ext` groups, compatibly
  with the maps `toExt`, `δ`, `map` and `tripleδ`.
-/

public section

open CategoryTheory Limits Abelian

universe w v v' u u'

namespace TauCeti

noncomputable section

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Abelian A]

section Cokernel

variable (Φ Ψ : C ⥤ A)

/-- The cokernel of the map `Φ U ⟶ Φ V` induced by `i : U ⟶ V`. -/
abbrev relativeCokernel {U V : C} (i : U ⟶ V) : A :=
  cokernel (Φ.map i)

/-- The sequence `Φ U ⟶ Φ V ⟶ coker (Φ i)` attached to `i : U ⟶ V`. If `Φ i` is a monomorphism, it
is short exact by `TauCeti.cokernelSequence_shortExact`. -/
abbrev relativeCokernelSequence {U V : C} (i : U ⟶ V) : ShortComplex A :=
  ShortComplex.cokernelSequence (Φ.map i)

/-- If `Φ i` is an epimorphism, for instance when `i` is an isomorphism, the cokernel of `Φ i` is
zero. -/
lemma isZero_relativeCokernel {U V : C} (i : U ⟶ V) [Epi (Φ.map i)] :
    IsZero (relativeCokernel Φ i) :=
  isZero_cokernel_of_epi _

section Map

variable {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V)
  (w : i' ≫ b = a ≫ i)

/-- The map `coker (Φ i') ⟶ coker (Φ i)` induced by a commutative square `i' ≫ b = a ≫ i` from
`i' : U' ⟶ V'` to `i : U ⟶ V`. -/
def relativeCokernelMap : relativeCokernel Φ i' ⟶ relativeCokernel Φ i :=
  cokernel.map _ _ (Φ.map a) (Φ.map b) (by rw [← Functor.map_comp, ← Functor.map_comp, w])

@[reassoc (attr := simp)]
lemma cokernel_π_relativeCokernelMap :
    cokernel.π _ ≫ relativeCokernelMap Φ i' i a b w = Φ.map b ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

@[simp]
lemma relativeCokernelMap_id : relativeCokernelMap Φ i i (𝟙 U) (𝟙 V) (by simp) = 𝟙 _ :=
  (cancel_epi (cokernel.π _)).1 (by simp)

/-- The maps of cokernels induced by commutative squares compose. -/
@[reassoc (attr := simp)]
lemma relativeCokernelMap_comp {U'' V'' : C} (i'' : U'' ⟶ V'') (a' : U'' ⟶ U') (b' : V'' ⟶ V')
    (w' : i'' ≫ b' = a' ≫ i') :
    relativeCokernelMap Φ i'' i' a' b' w' ≫ relativeCokernelMap Φ i' i a b w =
      relativeCokernelMap Φ i'' i (a' ≫ a) (b' ≫ b)
        (by rw [reassoc_of% w', w, Category.assoc]) :=
  (cancel_epi (cokernel.π _)).1 (by simp)

/-- A commutative square `i' ≫ b = a ≫ i` in which `a` and `b` are isomorphisms induces an
isomorphism of cokernels. -/
instance isIso_relativeCokernelMap [IsIso a] [IsIso b] :
    IsIso (relativeCokernelMap Φ i' i a b w) :=
  -- `relativeCokernelMap` is a `cokernel.map`, which Mathlib inverts
  inferInstanceAs (IsIso (cokernel.map _ _ (Φ.map a) _
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])))

end Map

section Triple

variable {U U' V : C} (i : U ⟶ U') (j : U' ⟶ V)

/-- The sequence `coker (Φ i) ⟶ coker (Φ (i ≫ j)) ⟶ coker (Φ j)` attached to a triple
`U ⟶ U' ⟶ V`, whose maps are induced by the morphisms of pairs `(U', U) ⟶ (V, U)` and
`(V, U) ⟶ (V, U')`. -/
abbrev relativeCokernelTripleSequence : ShortComplex A where
  X₁ := relativeCokernel Φ i
  X₂ := relativeCokernel Φ (i ≫ j)
  X₃ := relativeCokernel Φ j
  f := relativeCokernelMap Φ i (i ≫ j) (𝟙 U) j (by simp)
  g := relativeCokernelMap Φ (i ≫ j) j i (𝟙 V) (by simp)
  zero := (cancel_epi (cokernel.π _)).1 (by simp)

/-- For morphisms `i : U ⟶ U'` and `j : U' ⟶ V` with `Φ j` a monomorphism, the sequence
`0 ⟶ coker (Φ i) ⟶ coker (Φ (i ≫ j)) ⟶ coker (Φ j) ⟶ 0` is short exact. -/
lemma relativeCokernelTripleSequence_shortExact [Mono (Φ.map j)] :
    (relativeCokernelTripleSequence Φ i j).ShortExact :=
  shortExact_of_isColimit_cokernelCofork (Functor.map_comp _ _ _).symm inferInstance
    (cokernelIsCokernel _) (cokernelIsCokernel _) (cokernelIsCokernel _)
    (by simp [relativeCokernelMap]) (by simp [relativeCokernelMap])

end Triple

variable {Φ Ψ}

/-- An isomorphism of functors `Φ ≅ Ψ` induces an isomorphism `coker (Φ i) ≅ coker (Ψ i)`. -/
def relativeCokernelIso (α : Φ ≅ Ψ) {U V : C} (i : U ⟶ V) :
    relativeCokernel Φ i ≅ relativeCokernel Ψ i :=
  cokernel.mapIso _ _ (α.app U) (α.app V) (α.hom.naturality i)

@[reassoc (attr := simp)]
lemma cokernel_π_relativeCokernelIso_hom (α : Φ ≅ Ψ) {U V : C} (i : U ⟶ V) :
    cokernel.π _ ≫ (relativeCokernelIso α i).hom = α.hom.app V ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

@[reassoc (attr := simp)]
lemma cokernel_π_relativeCokernelIso_inv (α : Φ ≅ Ψ) {U V : C} (i : U ⟶ V) :
    cokernel.π _ ≫ (relativeCokernelIso α i).inv = α.inv.app V ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

/-- The isomorphism `relativeCokernelIso` commutes with the maps induced by a commutative square. -/
@[reassoc]
lemma relativeCokernelMap_comp_relativeCokernelIso_hom (α : Φ ≅ Ψ) {U' V' U V : C} (i' : U' ⟶ V')
    (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) :
    relativeCokernelMap Φ i' i a b w ≫ (relativeCokernelIso α i).hom =
      (relativeCokernelIso α i').hom ≫ relativeCokernelMap Ψ i' i a b w :=
  (cancel_epi (cokernel.π _)).1 (by simp)

/-- The inverse of `relativeCokernelIso` commutes with the maps induced by a commutative square. -/
@[reassoc]
lemma relativeCokernelMap_comp_relativeCokernelIso_inv (α : Φ ≅ Ψ) {U' V' U V : C} (i' : U' ⟶ V')
    (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) :
    relativeCokernelMap Ψ i' i a b w ≫ (relativeCokernelIso α i).inv =
      (relativeCokernelIso α i').inv ≫ relativeCokernelMap Φ i' i a b w :=
  (cancel_epi (cokernel.π _)).1 (by simp)

end Cokernel

variable [HasExt.{w} A]

/-- The group `Extⁿ(coker (Φ i), F)` attached to a functor `Φ : C ⥤ A`, a morphism `i : U ⟶ V` of
`C` and an object `F` of `A`. -/
abbrev RelativeExt (Φ : C ⥤ A) {U V : C} (i : U ⟶ V) (F : A) (n : ℕ) : Type w :=
  Ext (relativeCokernel Φ i) F n

namespace RelativeExt

variable (Φ : C ⥤ A) (F : A) {G : A} {U V : C} (i : U ⟶ V)

/-- The map `Extⁿ(coker (Φ i), F) ⟶ Extⁿ(Φ V, F)` of the long exact sequence of the pair:
precomposition with `Φ V ⟶ coker (Φ i)`. -/
def toExt (n : ℕ) : RelativeExt Φ i F n →+ Ext (Φ.obj V) F n :=
  (Ext.mk₀ (cokernel.π (Φ.map i))).precomp F (zero_add n)

lemma toExt_apply {n : ℕ} (x : RelativeExt Φ i F n) :
    toExt Φ F i n x = (Ext.mk₀ (cokernel.π (Φ.map i))).comp x (zero_add n) :=
  (rfl)

/-- The map `toExt` commutes with composition with `Ext` classes in the second argument. -/
lemma toExt_comp {n p m : ℕ} (x : RelativeExt Φ i F n) (β : Ext F G p) (h : n + p = m) :
    toExt Φ G i m (x.comp β h) = (toExt Φ F i n x).comp β h := by
  rw [toExt_apply, toExt_apply, Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

section Exact

variable [Mono (Φ.map i)]

/-- The connecting map `Extⁿ(Φ U, F) ⟶ Extⁿ⁺¹(coker (Φ i), F)` of the long exact sequence of the
pair. -/
def δ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) : Ext (Φ.obj U) F n₀ →+ RelativeExt Φ i F n₁ :=
  (cokernelSequence_shortExact (Φ.map i)).extClass.precomp F h

lemma δ_apply {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : Ext (Φ.obj U) F n₀) :
    δ Φ F i h x = (cokernelSequence_shortExact (Φ.map i)).extClass.comp x h :=
  (rfl)

/-- The connecting map `δ` commutes with composition with `Ext` classes in the second argument. -/
lemma δ_comp {n₀ n₁ p m₀ m₁ : ℕ} (h : 1 + n₀ = n₁) (x : Ext (Φ.obj U) F n₀) (β : Ext F G p)
    (h₀ : n₀ + p = m₀) (h₁ : n₁ + p = m₁) :
    δ Φ G i (show 1 + m₀ = m₁ by lia) (x.comp β h₀) = (δ Φ F i h x).comp β h₁ := by
  rw [δ_apply, δ_apply]
  -- `Φ U` is the first term of the short exact sequence of `i` only up to unfolding
  exact (Ext.comp_assoc (cokernelSequence_shortExact (Φ.map i)).extClass x β h h₀ (by lia)).symm

/-- The long exact sequence of the pair is exact at `Extⁿ(Φ V, F)`. -/
theorem exact_toExt_precomp (n : ℕ) :
    Function.Exact (toExt Φ F i n) ((Ext.mk₀ (Φ.map i)).precomp F (zero_add n)) :=
  exact_precomp (cokernelSequence_shortExact (Φ.map i)) F n

/-- The long exact sequence of the pair is exact at `Extⁿ(Φ U, F)`. -/
theorem exact_precomp_δ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact ((Ext.mk₀ (Φ.map i)).precomp F (zero_add n₀)) (δ Φ F i h) :=
  exact_precomp₁ (cokernelSequence_shortExact (Φ.map i)) F n₀ n₁ h

/-- The long exact sequence of the pair is exact at `Extⁿ⁺¹(coker (Φ i), F)`. -/
theorem exact_δ_toExt {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (δ Φ F i h) (toExt Φ F i n₁) :=
  exact_precomp₃ (cokernelSequence_shortExact (Φ.map i)) F n₀ n₁ h

/-- If `Extⁿ(Φ V, F) ⟶ Extⁿ(Φ U, F)` is surjective and `Extⁿ⁺¹(Φ V, F)` vanishes, then so does
`Extⁿ⁺¹(coker (Φ i), F)`. -/
theorem subsingleton_of_surjective {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (hF : Function.Surjective ((Ext.mk₀ (Φ.map i)).precomp F (zero_add n₀)))
    (hV : Subsingleton (Ext (Φ.obj V) F n₁)) : Subsingleton (RelativeExt Φ i F n₁) := by
  -- `Φ V` is the second term of the short exact sequence of `i` only up to unfolding
  have : Subsingleton (Ext (relativeCokernelSequence Φ i).X₂ F n₁) := hV
  refine Function.Injective.subsingleton
    ((cokernelSequence_shortExact (Φ.map i)).precomp_mk₀_g_injective F fun m hm ↦ ?_)
  obtain rfl : m = n₀ := by lia
  exact hF

/-- If `Extⁿ(Φ U, F)` and `Extⁿ⁺¹(Φ V, F)` vanish, then so does `Extⁿ⁺¹(coker (Φ i), F)`. -/
theorem subsingleton_of_subsingleton {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (hU : Subsingleton (Ext (Φ.obj U) F n₀)) (hV : Subsingleton (Ext (Φ.obj V) F n₁)) :
    Subsingleton (RelativeExt Φ i F n₁) :=
  subsingleton_of_surjective Φ F i h (fun y ↦ ⟨0, hU.elim _ y⟩) hV

end Exact

-- Not an instance: the search for `Epi (Φ.map i)` would run for every `Subsingleton` goal about
-- these groups, and it times out for the free sheaves on the site of opens of a scheme.
/-- The groups `Extⁿ(coker (Φ i), F)` vanish when `Φ i` is an epimorphism, for instance when `i` is
an isomorphism. -/
theorem subsingleton_of_epi [Epi (Φ.map i)] (n : ℕ) : Subsingleton (RelativeExt Φ i F n) :=
  subsingleton_ext_of_isZero_left (isZero_relativeCokernel Φ i) F n

/-- If `Φ U` is zero, the map `Extⁿ(coker (Φ i), F) ⟶ Extⁿ(Φ V, F)` is bijective. -/
theorem bijective_toExt_of_isZero (hU : IsZero (Φ.obj U)) (n : ℕ) :
    Function.Bijective (toExt Φ F i n) := by
  have := cokernel.π_of_zero (hU.eq_of_src (Φ.map i) 0)
  convert (extAddEquivOfIso (asIso (cokernel.π (Φ.map i))).symm (Iso.refl F) n).bijective using 1
  ext x
  simp [toExt_apply]

/-- If `Φ U` is zero, `Extⁿ(coker (Φ i), F)` is `Extⁿ(Φ V, F)`, through `toExt`. -/
def toExtAddEquiv (hU : IsZero (Φ.obj U)) (n : ℕ) : RelativeExt Φ i F n ≃+ Ext (Φ.obj V) F n :=
  AddEquiv.ofBijective (toExt Φ F i n) (bijective_toExt_of_isZero Φ F i hU n)

@[simp]
lemma toExtAddEquiv_apply (hU : IsZero (Φ.obj U)) {n : ℕ} (x : RelativeExt Φ i F n) :
    toExtAddEquiv Φ F i hU n x = toExt Φ F i n x :=
  (rfl)

section Map

variable {U' V' : C} (i' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V) (w : i' ≫ b = a ≫ i)

/-- The map `Extⁿ(coker (Φ i), F) ⟶ Extⁿ(coker (Φ i'), F)` induced by a commutative square
`i' ≫ b = a ≫ i`: precomposition with `relativeCokernelMap`. -/
def map (n : ℕ) : RelativeExt Φ i F n →+ RelativeExt Φ i' F n :=
  (Ext.mk₀ (relativeCokernelMap Φ i' i a b w)).precomp F (zero_add n)

lemma map_apply {n : ℕ} (x : RelativeExt Φ i F n) :
    map Φ F i i' a b w n x =
      (Ext.mk₀ (relativeCokernelMap Φ i' i a b w)).comp x (zero_add n) :=
  (rfl)

@[simp]
lemma map_id {n : ℕ} (x : RelativeExt Φ i F n) : map Φ F i i (𝟙 U) (𝟙 V) (by simp) n x = x := by
  simp [map_apply]

/-- The maps of relative `Ext` groups induced by commutative squares compose. -/
@[simp]
lemma map_map {U'' V'' : C} (i'' : U'' ⟶ V'') (a' : U'' ⟶ U') (b' : V'' ⟶ V')
    (w' : i'' ≫ b' = a' ≫ i') {n : ℕ} (x : RelativeExt Φ i F n) :
    map Φ F i' i'' a' b' w' n (map Φ F i i' a b w n x) =
      map Φ F i i'' (a' ≫ a) (b' ≫ b) (by rw [reassoc_of% w', w, Category.assoc]) n x := by
  simp [map_apply]

/-- The map induced by a commutative square commutes with composition with `Ext` classes in the
second argument. -/
lemma map_comp {n p m : ℕ} (x : RelativeExt Φ i F n) (β : Ext F G p) (h : n + p = m) :
    map Φ G i i' a b w m (x.comp β h) = (map Φ F i i' a b w n x).comp β h := by
  rw [map_apply, map_apply, Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- The maps `toExt` commute with the maps induced by a commutative square. -/
lemma toExt_map {n : ℕ} (x : RelativeExt Φ i F n) :
    toExt Φ F i' n (map Φ F i i' a b w n x) =
      (Ext.mk₀ (Φ.map b)).comp (toExt Φ F i n x) (zero_add n) := by
  rw [toExt_apply, map_apply, toExt_apply, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc,
    cokernel_π_relativeCokernelMap]

/-- The connecting maps `δ` commute with the maps induced by a commutative square. -/
lemma map_δ [Mono (Φ.map i)] [Mono (Φ.map i')] {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : Ext (Φ.obj U) F n₀) :
    map Φ F i i' a b w n₁ (δ Φ F i h x) =
      δ Φ F i' h ((Ext.mk₀ (Φ.map a)).comp x (zero_add n₀)) := by
  let φ : relativeCokernelSequence Φ i' ⟶ relativeCokernelSequence Φ i :=
    { τ₁ := Φ.map a
      τ₂ := Φ.map b
      τ₃ := relativeCokernelMap Φ i' i a b w
      comm₁₂ := (Functor.map_comp _ a i).symm.trans
        ((congrArg _ w.symm).trans (Functor.map_comp _ i' b))
      comm₂₃ := (cokernel_π_relativeCokernelMap Φ i' i a b w).symm }
  rw [map_apply, δ_apply, δ_apply]
  exact (cokernelSequence_shortExact (Φ.map i')).mk₀_τ₃_comp_extClass_comp
    (cokernelSequence_shortExact (Φ.map i)) φ h x

/-- When the square induces an isomorphism of cokernels, the induced map on `Ext` groups is an
equivalence. -/
def mapAddEquiv [IsIso (relativeCokernelMap Φ i' i a b w)] (n : ℕ) :
    RelativeExt Φ i F n ≃+ RelativeExt Φ i' F n :=
  extAddEquivOfIso (asIso (relativeCokernelMap Φ i' i a b w)).symm (Iso.refl F) n

@[simp]
lemma mapAddEquiv_apply [IsIso (relativeCokernelMap Φ i' i a b w)] {n : ℕ}
    (x : RelativeExt Φ i F n) :
    mapAddEquiv Φ F i i' a b w n x = map Φ F i i' a b w n x := by
  simp [mapAddEquiv, map_apply]

end Map

section Triple

variable {U' : C} (i : U ⟶ U') (j : U' ⟶ V) [Mono (Φ.map j)]

/-- The connecting map `Extⁿ(coker (Φ i), F) ⟶ Extⁿ⁺¹(coker (Φ j), F)` of the long exact sequence
of a triple `U ⟶ U' ⟶ V`. -/
def tripleδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) : RelativeExt Φ i F n₀ →+ RelativeExt Φ j F n₁ :=
  (relativeCokernelTripleSequence_shortExact Φ i j).extClass.precomp F h

lemma tripleδ_apply {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : RelativeExt Φ i F n₀) :
    tripleδ Φ F i j h x =
      (relativeCokernelTripleSequence_shortExact Φ i j).extClass.comp x h :=
  (rfl)

/-- The connecting map of a triple commutes with composition with `Ext` classes in the second
argument. -/
lemma tripleδ_comp {n₀ n₁ p m₀ m₁ : ℕ} (h : 1 + n₀ = n₁) (x : RelativeExt Φ i F n₀)
    (β : Ext F G p) (h₀ : n₀ + p = m₀) (h₁ : n₁ + p = m₁) :
    tripleδ Φ G i j (show 1 + m₀ = m₁ by lia) (x.comp β h₀) =
      (tripleδ Φ F i j h x).comp β h₁ := by
  rw [tripleδ_apply, tripleδ_apply, Ext.comp_assoc _ _ _ h h₀ (by lia)]

/-- The connecting map of a triple `U ⟶ U' ⟶ V` is the connecting map `δ` of the pair `j : U' ⟶ V`
on the image in `Extⁿ(Φ U', F)`. -/
lemma tripleδ_eq_δ_toExt {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : RelativeExt Φ i F n₀) :
    tripleδ Φ F i j h x = δ Φ F j h (toExt Φ F i n₀ x) := by
  let φ : relativeCokernelSequence Φ j ⟶ relativeCokernelTripleSequence Φ i j :=
    { τ₁ := cokernel.π (Φ.map i)
      τ₂ := cokernel.π (Φ.map (i ≫ j))
      τ₃ := 𝟙 _
      comm₁₂ := cokernel_π_relativeCokernelMap Φ i (i ≫ j) (𝟙 U) j (by simp)
      comm₂₃ := (cokernel_π_relativeCokernelMap Φ (i ≫ j) j i (𝟙 V) (by simp)).trans
        (((congrArg (· ≫ cokernel.π _) (Φ.map_id V)).trans (Category.id_comp _)).trans
          (Category.comp_id _).symm) }
  rw [tripleδ_apply, δ_apply, toExt_apply]
  exact (Ext.mk₀_id_comp _).symm.trans
    ((cokernelSequence_shortExact (Φ.map j)).mk₀_τ₃_comp_extClass_comp
      (relativeCokernelTripleSequence_shortExact Φ i j) φ h x)

/-- The connecting maps `tripleδ` commute with the maps induced by a morphism of triples, that is
a commutative ladder from `U₁ ⟶ U₁' ⟶ V₁` to `U ⟶ U' ⟶ V`. -/
lemma map_tripleδ {U₁ U₁' V₁ : C} (i₁ : U₁ ⟶ U₁') (j₁ : U₁' ⟶ V₁) [Mono (Φ.map j₁)]
    (a : U₁ ⟶ U) (b : U₁' ⟶ U') (c : V₁ ⟶ V) (w : i₁ ≫ b = a ≫ i) (w' : j₁ ≫ c = b ≫ j)
    {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : RelativeExt Φ i F n₀) :
    map Φ F j j₁ b c w' n₁ (tripleδ Φ F i j h x) =
      tripleδ Φ F i₁ j₁ h (map Φ F i i₁ a b w n₀ x) := by
  rw [tripleδ_eq_δ_toExt, map_δ, ← toExt_map Φ F i i₁ a b w, ← tripleδ_eq_δ_toExt]

/-- The long exact sequence of a triple `U ⟶ U' ⟶ V` is exact at `Extⁿ(coker (Φ (i ≫ j)), F)`. -/
theorem exact_map_map (n : ℕ) :
    Function.Exact (map Φ F j (i ≫ j) i (𝟙 V) (by simp) n)
      (map Φ F (i ≫ j) i (𝟙 U) j (by simp) n) :=
  exact_precomp (relativeCokernelTripleSequence_shortExact Φ i j) F n

/-- The long exact sequence of a triple `U ⟶ U' ⟶ V` is exact at `Extⁿ(coker (Φ i), F)`. -/
theorem exact_map_tripleδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (map Φ F (i ≫ j) i (𝟙 U) j (by simp) n₀) (tripleδ Φ F i j h) :=
  exact_precomp₁ (relativeCokernelTripleSequence_shortExact Φ i j) F n₀ n₁ h

/-- The long exact sequence of a triple `U ⟶ U' ⟶ V` is exact at `Extⁿ⁺¹(coker (Φ j), F)`. -/
theorem exact_tripleδ_map {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (tripleδ Φ F i j h) (map Φ F j (i ≫ j) i (𝟙 V) (by simp) n₁) :=
  exact_precomp₃ (relativeCokernelTripleSequence_shortExact Φ i j) F n₀ n₁ h

end Triple

section Congr

variable {Φ} {Ψ : C ⥤ A}

/-- An isomorphism of functors `α : Φ ≅ Ψ` identifies the groups `Extⁿ(coker (Φ i), F)` and
`Extⁿ(coker (Ψ i), F)`. -/
def congr (α : Φ ≅ Ψ) (n : ℕ) : RelativeExt Φ i F n ≃+ RelativeExt Ψ i F n :=
  extAddEquivOfIso (relativeCokernelIso α i) (Iso.refl F) n

/-- The equivalence `congr` is precomposition with the isomorphism of cokernels. -/
lemma congr_apply (α : Φ ≅ Ψ) {n : ℕ} (x : RelativeExt Φ i F n) :
    congr F i α n x = (Ext.mk₀ (relativeCokernelIso α i).inv).comp x (zero_add n) := by
  simp [congr]

/-- The inverse of `congr` is precomposition with the isomorphism of cokernels. -/
lemma congr_symm_apply (α : Φ ≅ Ψ) {n : ℕ} (x : RelativeExt Ψ i F n) :
    (congr F i α n).symm x = (Ext.mk₀ (relativeCokernelIso α i).hom).comp x (zero_add n) := by
  rw [AddEquiv.symm_apply_eq, congr_apply]
  simp

/-- The equivalence `congr` commutes with composition with `Ext` classes in the second argument. -/
lemma congr_comp (α : Φ ≅ Ψ) {n p m : ℕ} (x : RelativeExt Φ i F n) (β : Ext F G p)
    (h : n + p = m) : congr G i α m (x.comp β h) = (congr F i α n x).comp β h := by
  rw [congr_apply, congr_apply, Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- The equivalence `congr` commutes with the maps `toExt`. -/
lemma toExt_congr (α : Φ ≅ Ψ) {n : ℕ} (x : RelativeExt Φ i F n) :
    toExt Ψ F i n (congr F i α n x) =
      (Ext.mk₀ (α.inv.app V)).comp (toExt Φ F i n x) (zero_add n) := by
  rw [toExt_apply, congr_apply, toExt_apply, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc,
    cokernel_π_relativeCokernelIso_inv]

/-- The equivalence `congr` commutes with the maps induced by a commutative square. -/
lemma map_congr (α : Φ ≅ Ψ) {U' V' : C} (i' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V)
    (w : i' ≫ b = a ≫ i) {n : ℕ} (x : RelativeExt Φ i F n) :
    map Ψ F i i' a b w n (congr F i α n x) = congr F i' α n (map Φ F i i' a b w n x) := by
  rw [map_apply, congr_apply, congr_apply, map_apply, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀_assoc, relativeCokernelMap_comp_relativeCokernelIso_inv]

/-- The equivalence `congr` commutes with the connecting maps `δ` of the pair. -/
lemma congr_δ (α : Φ ≅ Ψ) [Mono (Φ.map i)] [Mono (Ψ.map i)] {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : Ext (Φ.obj U) F n₀) :
    congr F i α n₁ (δ Φ F i h x) =
      δ Ψ F i h ((Ext.mk₀ (α.inv.app U)).comp x (zero_add n₀)) := by
  let φ : relativeCokernelSequence Ψ i ⟶ relativeCokernelSequence Φ i :=
    { τ₁ := α.inv.app U
      τ₂ := α.inv.app V
      τ₃ := (relativeCokernelIso α i).inv
      comm₁₂ := (α.inv.naturality i).symm
      comm₂₃ := (cokernel_π_relativeCokernelIso_inv α i).symm }
  rw [congr_apply, δ_apply, δ_apply]
  exact (cokernelSequence_shortExact (Ψ.map i)).mk₀_τ₃_comp_extClass_comp
    (cokernelSequence_shortExact (Φ.map i)) φ h x

/-- The equivalence `congr` commutes with the connecting maps `tripleδ` of a triple. -/
lemma congr_tripleδ (α : Φ ≅ Ψ) {U' : C} (i : U ⟶ U') (j : U' ⟶ V) [Mono (Φ.map j)]
    [Mono (Ψ.map j)] {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : RelativeExt Φ i F n₀) :
    congr F j α n₁ (tripleδ Φ F i j h x) = tripleδ Ψ F i j h (congr F i α n₀ x) := by
  rw [tripleδ_eq_δ_toExt, congr_δ, ← toExt_congr, ← tripleδ_eq_δ_toExt]

end Congr

end RelativeExt

end

end TauCeti
