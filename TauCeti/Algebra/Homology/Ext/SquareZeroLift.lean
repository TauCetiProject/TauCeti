/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Extensions and lifts along a square-zero thickening

Let `A' → A` be a surjection of commutative rings whose kernel `J` satisfies `J² = 0`. For an
`A'`-module `M` let `μ : J ⊗ M ⟶ M` be the multiplication. An `A`-module is an `A'`-module on which
`μ` vanishes. We call an `A'`-module `M` with a map `M ⟶ Z` to an `A`-module `Z` an exact lift of
`Z` if `0 ⟶ J ⊗ M ⟶ M ⟶ Z ⟶ 0` is exact. This says that `Z ≅ A ⊗ M` and `Tor₁(A, M) = 0`, which is
weaker than flatness of `M`: by the local criterion, `M` is flat over `A'` exactly when `Z` is
moreover flat over `A`.

This file carries out the comparison of exact lifts with extensions for an abelian category `C`, a
right exact endofunctor `T` and a natural transformation `μ : T ⟶ 𝟭 C`, which play the roles of
`J ⊗ -` and of the multiplication. The same statements then hold for sheaves of modules on a
square-zero thickening of schemes.

An extension of `Z` by `X`, both killed by `μ`, need not be killed by `μ`. Its middle term
determines a morphism `T Z ⟶ X`, and this gives an additive map `Ext¹(Z, X) ⟶ Hom(T Z, X)` whose
kernel consists of the extensions killed by `μ`. If `μ` is square-zero, the exact lifts of `Z` are
the extensions of `Z` by `T Z` whose morphism `T Z ⟶ T Z` is the identity. So two exact lifts differ
by an extension killed by `μ`, and any such extension moves an exact lift to another one.

## Main definitions

* `CategoryTheory.NatTrans.extMul`: the additive map `Ext¹(Z, X) ⟶ Hom(T Z, X)`.
* `CategoryTheory.NatTrans.IsSquareZero`: `μ` is square-zero.
* `CategoryTheory.NatTrans.IsExactLift`: `u : M ⟶ Z` exhibits `M` as an exact lift of `Z`.
* `CategoryTheory.NatTrans.IsExactLift.extClass`: the class of an exact lift in `Ext¹(Z, T Z)`.
* `CategoryTheory.NatTrans.IsExactLift.autEquiv`: the automorphisms of an exact lift over `Z` are
  the morphisms `Z ⟶ T Z`.

## Main results

* `CategoryTheory.NatTrans.extMul_extClass_eq_zero_iff`: the kernel of `extMul` consists of the
  extensions killed by `μ`.
* `CategoryTheory.NatTrans.IsExactLift.extClass_eq_iff`: exact lifts are isomorphic over `Z` exactly
  when their classes agree, for square-zero `μ`.
* `CategoryTheory.NatTrans.IsExactLift.isIso_of_comp_eq`: morphisms of exact lifts over `Z`
  along a square-zero `μ` are isomorphisms.
* `CategoryTheory.NatTrans.exists_isExactLift_extClass_eq_iff`: the classes of exact lifts are those
  sent to the identity by `extMul`.

## References

* [Stacks Project, Section 08KY](https://stacks.math.columbia.edu/tag/08KY), deformations of
  modules along first-order thickenings.
* R. Hartshorne, *Deformation Theory*, Graduate Texts in Mathematics 257, Section 7.
-/

public section

open CategoryTheory Limits Abelian

universe w v u

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C] {T : C ⥤ C} (μ : T ⟶ 𝟭 C)

section RightExact

variable [PreservesFiniteColimits T]

variable (T) in
/-- A right exact endofunctor of an abelian category is additive. -/
private theorem additive_of_preservesFiniteColimits : T.Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  T.additive_of_preservesBinaryBiproducts

/-- If a right exact functor `T` kills the first morphism of a short exact sequence, it sends the
second one to an isomorphism. -/
private theorem isIso_map_g_of_map_f_eq_zero {S : ShortComplex C} (hS : S.ShortExact)
    (hf : T.map S.f = 0) : IsIso (T.map S.g) := by
  have := hS.epi_g
  have := additive_of_preservesFiniteColimits T
  have : Mono (T.map S.g) := (ShortComplex.exact_iff_mono _ hf).1
    (hS.exact.map_of_epi_of_preservesCokernel T ‹_› inferInstance)
  exact isIso_of_mono_of_epi _

end RightExact

section ExtMul

variable [PreservesFiniteColimits T]

/-- Let `0 ⟶ X ⟶ M ⟶ Z ⟶ 0` be exact with `X` and `Z` killed by `μ`. Then `μ : T M ⟶ M` factors
uniquely as `T M ⟶ T Z ⟶ X ⟶ M`. -/
theorem existsUnique_map_comp_eq_app {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : μ.app S.X₁ = 0) (h₃ : μ.app S.X₃ = 0) :
    ∃! φ : T.obj S.X₃ ⟶ S.X₁, T.map S.g ≫ φ ≫ S.f = μ.app S.X₂ := by
  have := hS.epi_g
  have := hS.mono_f
  have := additive_of_preservesFiniteColimits T
  have hT : (S.map T).Exact := hS.exact.map_of_epi_of_preservesCokernel T ‹_› inferInstance
  have : Epi (S.map T).g := inferInstanceAs (Epi (T.map S.g))
  have hf : T.map S.f ≫ μ.app S.X₂ = 0 := by simp [h₁]
  have hψ : T.map S.g ≫ hT.desc (μ.app S.X₂) hf = μ.app S.X₂ := hT.g_desc _ _
  have h0 : hT.desc (μ.app S.X₂) hf ≫ S.g = 0 := by
    rw [← cancel_epi (T.map S.g), reassoc_of% hψ]
    simpa [h₃] using (μ.naturality S.g).symm
  refine ⟨hS.exact.lift _ h0, by simp [hψ], fun φ hφ ↦ ?_⟩
  rw [← cancel_mono S.f, ← cancel_epi (T.map S.g), hφ, hS.exact.lift_f, hψ]

/-- Factorizations of `μ` through two extensions are compatible with morphisms of extensions. -/
private theorem map_comp_eq_comp_of_hom {S S' : ShortComplex C} (hS : S.ShortExact)
    (hS' : S'.ShortExact) (a : S ⟶ S') {φ : T.obj S.X₃ ⟶ S.X₁} {φ' : T.obj S'.X₃ ⟶ S'.X₁}
    (h : T.map S.g ≫ φ ≫ S.f = μ.app S.X₂) (h' : T.map S'.g ≫ φ' ≫ S'.f = μ.app S'.X₂) :
    T.map a.τ₃ ≫ φ' = φ ≫ a.τ₁ := by
  have := hS.epi_g
  have := hS'.mono_f
  rw [← cancel_mono S'.f, ← cancel_epi (T.map S.g)]
  simp only [Category.assoc, a.comm₁₂, reassoc_of% h]
  rw [← Functor.map_comp_assoc, ← a.comm₂₃, Functor.map_comp_assoc, h']
  exact μ.naturality a.τ₂

variable [HasExt.{w} C] {X Z : C}

private theorem exists_extMul (hX : μ.app X = 0) (hZ : μ.app Z = 0) (x : Ext.{w} Z X 1) :
    ∃ φ : T.obj Z ⟶ X, ∃ (M : C) (f : X ⟶ M) (g : M ⟶ Z) (w : f ≫ g = 0)
      (hS : (ShortComplex.mk f g w).ShortExact),
      hS.extClass = x ∧ T.map g ≫ φ ≫ f = μ.app M := by
  obtain ⟨M, f, g, w, hS, h⟩ := x.exists_extClass_eq
  obtain ⟨φ, hφ, -⟩ := μ.existsUnique_map_comp_eq_app hS hX hZ
  exact ⟨φ, M, f, g, w, hS, h, hφ⟩

/-- `extMul` as a function, read off from a chosen extension. -/
private noncomputable def extMulFun (hX : μ.app X = 0) (hZ : μ.app Z = 0) (x : Ext.{w} Z X 1) :
    T.obj Z ⟶ X :=
  (μ.exists_extMul hX hZ x).choose

private theorem extMulFun_naturality {X' Z' : C} (hX : μ.app X = 0) (hZ : μ.app Z = 0)
    (hX' : μ.app X' = 0) (hZ' : μ.app Z' = 0) (x : Ext.{w} Z X 1) (x' : Ext.{w} Z' X' 1)
    (a : X ⟶ X') (c : Z ⟶ Z')
    (h : x.comp (Ext.mk₀ a) (add_zero 1) = (Ext.mk₀ c).comp x' (zero_add 1)) :
    T.map c ≫ μ.extMulFun hX' hZ' x' = μ.extMulFun hX hZ x ≫ a := by
  obtain ⟨M, f, g, w, hS, hx, hφ⟩ := (μ.exists_extMul hX hZ x).choose_spec
  obtain ⟨M', f', g', w', hS', hx', hφ'⟩ := (μ.exists_extMul hX' hZ' x').choose_spec
  rw [← hx, ← hx'] at h
  obtain ⟨b, h₁, h₃⟩ := (hS.exists_hom_iff_extClass_comp_eq hS' a c).2 h
  have := μ.map_comp_eq_comp_of_hom hS hS' b hφ hφ'
  rwa [h₁, h₃] at this

private theorem extMulFun_add (hX : μ.app X = 0) (hZ : μ.app Z = 0) (x y : Ext.{w} Z X 1) :
    μ.extMulFun hX hZ (x + y) = μ.extMulFun hX hZ x + μ.extMulFun hX hZ y := by
  have hXX : μ.app (X ⊞ X) = 0 := by
    refine biprod.hom_ext _ _ ?_ ?_
    · simpa [hX] using (μ.naturality (biprod.fst : X ⊞ X ⟶ X)).symm
    · simpa [hX] using (μ.naturality (biprod.snd : X ⊞ X ⟶ X)).symm
  -- the class `(x, y)` in `Ext¹(Z, X ⊞ X)` has components `x` and `y` and its sum is `x + y`
  let z := x.comp (Ext.mk₀ (biprod.inl : X ⟶ X ⊞ X)) (add_zero 1) +
    y.comp (Ext.mk₀ biprod.inr) (add_zero 1)
  have h₁ := μ.extMulFun_naturality hXX hZ hX hZ z x biprod.fst (𝟙 Z) (by simp [z])
  have h₂ := μ.extMulFun_naturality hXX hZ hX hZ z y biprod.snd (𝟙 Z) (by simp [z])
  have h := μ.extMulFun_naturality hXX hZ hX hZ z (x + y) (biprod.desc (𝟙 X) (𝟙 X)) (𝟙 Z)
    (by simp [z])
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h₁ h₂ h
  rw [h, h₁, h₂, ← Preadditive.comp_add]
  congr 1
  ext <;> simp

/-- **The multiplication of an extension.** Let `X` and `Z` be killed by `μ : T ⟶ 𝟭 C`. A class in
`Ext¹(Z, X)`, represented by `0 ⟶ X ⟶ M ⟶ Z ⟶ 0`, determines the morphism `T Z ⟶ X` through which
`μ : T M ⟶ M` factors; see `extMul_extClass_eq_iff`. -/
noncomputable def extMul (hX : μ.app X = 0) (hZ : μ.app Z = 0) :
    Ext.{w} Z X 1 →+ (T.obj Z ⟶ X) :=
  .mk' (μ.extMulFun hX hZ) (μ.extMulFun_add hX hZ)

private theorem extMul_apply (hX : μ.app X = 0) (hZ : μ.app Z = 0) (x : Ext.{w} Z X 1) :
    μ.extMul hX hZ x = μ.extMulFun hX hZ x :=
  rfl

/-- `extMul` is natural in both variables: it respects morphisms of extensions. -/
theorem extMul_naturality {X' Z' : C} (hX : μ.app X = 0) (hZ : μ.app Z = 0)
    (hX' : μ.app X' = 0) (hZ' : μ.app Z' = 0) {x : Ext.{w} Z X 1} {x' : Ext.{w} Z' X' 1}
    {a : X ⟶ X'} {c : Z ⟶ Z'}
    (h : x.comp (Ext.mk₀ a) (add_zero 1) = (Ext.mk₀ c).comp x' (zero_add 1)) :
    T.map c ≫ μ.extMul hX' hZ' x' = μ.extMul hX hZ x ≫ a := by
  rw [extMul_apply, extMul_apply]
  exact μ.extMulFun_naturality hX hZ hX' hZ' x x' a c h

/-- `extMul` of an extension `0 ⟶ X ⟶ M ⟶ Z ⟶ 0` is the unique morphism `φ : T Z ⟶ X` for which
`T M ⟶ T Z ⟶ X ⟶ M` is `μ`. -/
theorem extMul_extClass_eq_iff (hX : μ.app X = 0) (hZ : μ.app Z = 0) {M : C} {f : X ⟶ M}
    {g : M ⟶ Z} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) {φ : T.obj Z ⟶ X} :
    μ.extMul hX hZ hS.extClass = φ ↔ T.map g ≫ φ ≫ f = μ.app M := by
  obtain ⟨M', f', g', w', hS', h, h'⟩ := (μ.exists_extMul hX hZ hS.extClass).choose_spec
  obtain ⟨a, h₁, h₃⟩ := (hS'.exists_hom_iff_extClass_eq hS).2 h
  obtain ⟨ψ, hψ, huniq⟩ := μ.existsUnique_map_comp_eq_app hS hX hZ
  have := μ.map_comp_eq_comp_of_hom hS' hS a h' hψ
  rw [h₁, h₃, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at this
  rw [extMul_apply, extMulFun, ← this]
  exact ⟨fun h ↦ h ▸ hψ, fun h ↦ (huniq φ h).symm⟩

/-- `extMul` vanishes on an extension exactly when `μ` kills its middle term. -/
theorem extMul_extClass_eq_zero_iff (hX : μ.app X = 0) (hZ : μ.app Z = 0) {M : C} {f : X ⟶ M}
    {g : M ⟶ Z} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    μ.extMul hX hZ hS.extClass = 0 ↔ μ.app M = 0 := by
  rw [extMul_extClass_eq_iff, zero_comp, comp_zero, eq_comm]

end ExtMul

section ExactLift

/-- A natural transformation `μ : T ⟶ 𝟭 C` is *square-zero* if `T μ : T T M ⟶ T M` and
`μ T : T T M ⟶ T M` vanish. For the multiplication `J ⊗ M ⟶ M` by an ideal `J`, this holds when
`J² = 0`. -/
structure IsSquareZero : Prop where
  /-- `T μ` vanishes. -/
  map_app (M : C) : T.map (μ.app M) = 0
  /-- `μ T` vanishes. -/
  app_obj (M : C) : μ.app (T.obj M) = 0

/-- A morphism `u : M ⟶ Z` exhibits `M` as an *exact lift* of `Z` along `μ : T ⟶ 𝟭 C` if
`0 ⟶ T M ⟶ M ⟶ Z ⟶ 0` is exact. For the multiplication `J ⊗ M ⟶ M` by an ideal `J` of a ring `A'`,
this says that `Z ≅ M / J M` and that `J ⊗ M ⟶ M` is injective. -/
structure IsExactLift {M Z : C} (u : M ⟶ Z) : Prop where
  /-- `μ` vanishes after composition with `u`. -/
  app_comp : μ.app M ≫ u = 0
  /-- The sequence `0 ⟶ T M ⟶ M ⟶ Z ⟶ 0` is short exact. -/
  shortExact : (ShortComplex.mk (X₂ := M) (μ.app M) u app_comp).ShortExact

variable {μ}

namespace IsExactLift

variable {M M' Z : C} {u : M ⟶ Z} {u' : M' ⟶ Z}

/-- An exact lift `u : M ⟶ Z` is an epimorphism. -/
theorem epi (h : μ.IsExactLift u) : Epi u := h.shortExact.epi_g

/-- For an exact lift `M ⟶ Z`, the morphism `μ : T M ⟶ M` is a monomorphism. -/
theorem mono_app (h : μ.IsExactLift u) : Mono (μ.app M) := h.shortExact.mono_f

variable [PreservesFiniteColimits T]

/-- `μ` kills an object that has an exact lift. -/
theorem app_eq_zero (h : μ.IsExactLift u) : μ.app Z = 0 := by
  have := h.epi
  rw [← cancel_epi (T.map u), comp_zero]
  exact (μ.naturality u).trans h.app_comp

/-- For an exact lift `u : M ⟶ Z` along a square-zero `μ`, the morphism `T u` is an isomorphism. -/
theorem isIso_map (h : μ.IsExactLift u) (hμ : μ.IsSquareZero) : IsIso (T.map u) :=
  isIso_map_g_of_map_f_eq_zero h.shortExact (hμ.map_app M)

omit [PreservesFiniteColimits T] in
/-- An exact lift `u : M ⟶ Z` along a square-zero `μ` is an extension
`0 ⟶ T Z ⟶ M ⟶ Z ⟶ 0`, in which `T Z ≅ T M ⟶ M` is `μ`. -/
theorem shortExact_inv_map_comp (h : μ.IsExactLift u) [IsIso (T.map u)] :
    (ShortComplex.mk (X₂ := M) (inv (T.map u) ≫ μ.app M) u (by simp [h.app_comp])).ShortExact :=
  let e : ShortComplex.mk (X₂ := M) (μ.app M) u h.app_comp ≅
      ShortComplex.mk (X₂ := M) (inv (T.map u) ≫ μ.app M) u (by simp [h.app_comp]) :=
    ShortComplex.isoMk (asIso (T.map u)) (Iso.refl M) (Iso.refl Z) (by simp) (by simp)
  ShortComplex.shortExact_of_iso e h.shortExact

omit [PreservesFiniteColimits T] in
/-- Being an exact lift is invariant under isomorphisms of the lifted object. -/
theorem comp_iso (h : μ.IsExactLift u) {Z' : C} (e : Z ≅ Z') : μ.IsExactLift (u ≫ e.hom) :=
  have hw : μ.app M ≫ u ≫ e.hom = 0 := by rw [reassoc_of% h.app_comp, zero_comp]
  ⟨hw, ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := .mk (X₂ := M) (μ.app M) u h.app_comp)
      (S₂ := .mk (X₂ := M) (μ.app M) (u ≫ e.hom) hw)
      (Iso.refl _) (Iso.refl M) e (by simp) (by simp)) h.shortExact⟩

/-- **Morphisms of exact lifts are isomorphisms.** If `μ` is square-zero, a morphism `M ⟶ M'` of
exact lifts of `Z` that is compatible with the maps to `Z` is an isomorphism. -/
theorem isIso_of_comp_eq (h : μ.IsExactLift u) (h' : μ.IsExactLift u') (hμ : μ.IsSquareZero)
    {φ : M ⟶ M'} (hφ : φ ≫ u' = u) : IsIso φ := by
  have := h.isIso_map hμ
  have := h'.isIso_map hμ
  have hT : T.map φ ≫ T.map u' = T.map u := by rw [← T.map_comp, hφ]
  let ψ : ShortComplex.mk (X₂ := M) (μ.app M) u h.app_comp ⟶
      ShortComplex.mk (X₂ := M') (μ.app M') u' h'.app_comp :=
    ShortComplex.homMk (T.map φ) φ (𝟙 Z) (μ.naturality φ) (by simp [hφ])
  have : IsIso ψ.τ₁ := IsIso.of_isIso_fac_right hT
  have : IsIso ψ.τ₃ := inferInstanceAs (IsIso (𝟙 Z))
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ ψ h.shortExact h'.shortExact

variable [HasExt.{w} C]

/-- The class in `Ext¹(Z, T Z)` of an exact lift of `Z` along a square-zero `μ`: the class of the
extension `0 ⟶ T Z ⟶ M ⟶ Z ⟶ 0`. -/
noncomputable def extClass (h : μ.IsExactLift u) (hμ : μ.IsSquareZero) : Ext.{w} Z (T.obj Z) 1 :=
  have := h.isIso_map hμ
  h.shortExact_inv_map_comp.extClass

/-- `extClass` as the class of an explicit extension. -/
theorem extClass_eq (h : μ.IsExactLift u) (hμ : μ.IsSquareZero) [IsIso (T.map u)] :
    h.extClass.{w} hμ = h.shortExact_inv_map_comp.extClass :=
  (rfl)

/-- The multiplication of the extension given by an exact lift is the identity. -/
@[simp]
theorem extMul_extClass (h : μ.IsExactLift u) (hμ : μ.IsSquareZero) :
    μ.extMul (hμ.app_obj Z) h.app_eq_zero (h.extClass.{w} hμ) = 𝟙 (T.obj Z) := by
  have := h.isIso_map hμ
  rw [h.extClass_eq hμ, extMul_extClass_eq_iff]
  simp

/-- **Isomorphisms of exact lifts.** Two exact lifts of `Z` along a square-zero `μ` are isomorphic
over `Z` exactly when their extension classes agree. -/
theorem extClass_eq_iff (h : μ.IsExactLift u) (h' : μ.IsExactLift u') (hμ : μ.IsSquareZero) :
    h.extClass.{w} hμ = h'.extClass hμ ↔ ∃ e : M ≅ M', e.hom ≫ u' = u := by
  have := h.isIso_map hμ
  have := h'.isIso_map hμ
  have key := h.shortExact_inv_map_comp.exists_iso_iff_extClass_comp_eq (C := C)
    h'.shortExact_inv_map_comp (Iso.refl (T.obj Z)) (Iso.refl Z)
  simp only [Iso.refl_hom, Ext.comp_mk₀_id, Ext.mk₀_id_comp] at key
  rw [h.extClass_eq, h'.extClass_eq, ← key]
  constructor
  · rintro ⟨e, -, h₃⟩
    exact ⟨ShortComplex.π₂.mapIso e, by simpa [h₃] using e.hom.comm₂₃⟩
  · rintro ⟨e, he⟩
    refine ⟨ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) ?_ (by simp [he]), rfl, rfl⟩
    simp [← he]

end IsExactLift

/-- **Classification of exact lifts.** Let `μ` be square-zero and let `Z` be killed by `μ`. The
classes in `Ext¹(Z, T Z)` of exact lifts of `Z` are those whose multiplication `T Z ⟶ T Z` is the
identity. -/
theorem exists_isExactLift_extClass_eq_iff [PreservesFiniteColimits T] [HasExt.{w} C]
    (hμ : μ.IsSquareZero) {Z : C} (hZ : μ.app Z = 0) (x : Ext.{w} Z (T.obj Z) 1) :
    (∃ (M : C) (u : M ⟶ Z) (h : μ.IsExactLift u), h.extClass hμ = x) ↔
      μ.extMul (hμ.app_obj Z) hZ x = 𝟙 (T.obj Z) := by
  refine ⟨by rintro ⟨M, u, h, rfl⟩; exact h.extMul_extClass hμ, fun hx ↦ ?_⟩
  obtain ⟨M, f, u, w, hS, rfl⟩ := x.exists_extClass_eq
  rw [extMul_extClass_eq_iff, Category.id_comp] at hx
  have := hS.epi_g
  -- `T f = 0`, since `T T u ≫ T f = T μ = 0`, so `T u` is an isomorphism
  have hf : T.map f = 0 := by
    rw [← cancel_epi (T.map (T.map u)), ← T.map_comp, hx, hμ.map_app, comp_zero]
  have : IsIso (T.map u) := isIso_map_g_of_map_f_eq_zero hS hf
  have hw : μ.app M ≫ u = 0 := by rw [← hx, Category.assoc, w, comp_zero]
  let e : ShortComplex.mk (X₂ := M) (μ.app M) u hw ≅ ShortComplex.mk f u w :=
    ShortComplex.isoMk (asIso (T.map u)) (Iso.refl M) (Iso.refl Z) (by simp [hx]) (by simp)
  have hu : μ.IsExactLift u := ⟨hw, ShortComplex.shortExact_of_iso e.symm hS⟩
  refine ⟨M, u, hu, ?_⟩
  have hf' : inv (T.map u) ≫ μ.app M = f := by rw [IsIso.inv_comp_eq, hx]
  subst hf'
  exact hu.extClass_eq hμ

namespace IsExactLift

variable {M Z : C} {u : M ⟶ Z}

omit [Abelian C] in
/-- An endomorphism of an exact lift over `Z` fixes the image of `μ`. -/
private theorem app_comp_eq_of_comp_eq [IsIso (T.map u)] {φ : M ⟶ M} (hφ : φ ≫ u = u) :
    μ.app M ≫ φ = μ.app M := by
  have hT : T.map φ = 𝟙 _ := by rw [← cancel_mono (T.map u), ← T.map_comp, hφ, Category.id_comp]
  simpa [hT] using (μ.naturality φ).symm

/-- The endomorphisms `𝟙 + u ≫ a ≫ k` of `autEquiv` compose additively in `a`. -/
private theorem id_add_comp_id_add {Y : C} {k : Y ⟶ M} (hk : k ≫ u = 0) (a b : Z ⟶ Y) :
    (𝟙 M + u ≫ a ≫ k) ≫ (𝟙 M + u ≫ b ≫ k) = 𝟙 M + u ≫ (a + b) ≫ k := by
  simp [reassoc_of% hk, add_assoc]

/-- The homomorphism underlying `autEquiv`. -/
private noncomputable def autHom {Y : C} {k : Y ⟶ M} (hk : k ≫ u = 0) :
    Multiplicative (Z ⟶ Y) →* Aut (Over.mk u) where
  toFun a := .of <| Over.isoMk (f := Over.mk u) (g := Over.mk u)
    { hom := 𝟙 M + u ≫ a.toAdd ≫ k
      inv := 𝟙 M + u ≫ (-a.toAdd) ≫ k
      hom_inv_id := (id_add_comp_id_add hk _ _).trans (by simp)
      inv_hom_id := (id_add_comp_id_add hk _ _).trans (by simp) } (by simp [hk])
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    exact ((congrArg (𝟙 M + u ≫ · ≫ k) (add_comm _ _)).trans (id_add_comp_id_add hk _ _).symm)

private theorem autHom_apply {Y : C} {k : Y ⟶ M} (hk : k ≫ u = 0) (a : Multiplicative (Z ⟶ Y)) :
    (autHom hk a).asIso.hom.left = 𝟙 M + u ≫ a.toAdd ≫ k :=
  rfl

private theorem autHom_injective {Y : C} {k : Y ⟶ M} (hk : k ≫ u = 0) [Epi u] [Mono k] :
    Function.Injective (autHom hk) := fun a b hab ↦ by
  have := congr(($hab).asIso.hom.left)
  simpa [autHom_apply, cancel_epi, cancel_mono] using this

private theorem autHom_surjective (h : μ.IsExactLift u) [IsIso (T.map u)] :
    Function.Surjective (autHom (u := u) (k := inv (T.map u) ≫ μ.app M)
      (by simp [h.app_comp])) := fun e ↦ by
  have := h.epi
  let φ : M ⟶ M := e.asIso.hom.left
  have he : φ ≫ u = u := Over.w e.asIso.hom
  -- `φ - 𝟙` vanishes on `T M` and after composition with `u`
  have h₁ : μ.app M ≫ (φ - 𝟙 M) = 0 := by
    rw [Preadditive.comp_sub, sub_eq_zero, app_comp_eq_of_comp_eq he]
    exact (Category.comp_id _).symm
  let b : Z ⟶ M := h.shortExact.exact.desc _ h₁
  have hb : u ≫ b = φ - 𝟙 M := h.shortExact.exact.g_desc _ _
  have hbu : b ≫ u = 0 := by
    rw [← cancel_epi u, reassoc_of% hb, Preadditive.sub_comp, he, Category.id_comp, sub_self,
      comp_zero]
  have := h.shortExact_inv_map_comp.mono_f
  let a : Z ⟶ T.obj Z := h.shortExact_inv_map_comp.exact.lift b hbu
  have ha : a ≫ inv (T.map u) ≫ μ.app M = b := h.shortExact_inv_map_comp.exact.lift_f _ _
  refine ⟨.ofAdd a, ?_⟩
  ext
  rw [autHom_apply, toAdd_ofAdd, ha, hb]
  exact add_sub_cancel _ _

variable [PreservesFiniteColimits T]

/-- **Automorphisms of exact lifts.** The automorphisms over `Z` of an exact lift `u : M ⟶ Z` along
a square-zero `μ` form a group isomorphic to `Hom(Z, T Z)`: a morphism `a : Z ⟶ T Z` corresponds to
`𝟙 + (M ⟶ Z ⟶ T Z ⟶ M)`. -/
noncomputable def autEquiv (h : μ.IsExactLift u) (hμ : μ.IsSquareZero) :
    Multiplicative (Z ⟶ T.obj Z) ≃* Aut (Over.mk u) :=
  have := h.isIso_map hμ
  .ofBijective _ ⟨have := h.epi; have := h.shortExact_inv_map_comp.mono_f; autHom_injective _,
    h.autHom_surjective⟩

@[simp]
theorem autEquiv_apply_asIso_hom_left (h : μ.IsExactLift u) (hμ : μ.IsSquareZero)
    [IsIso (T.map u)] (a : Multiplicative (Z ⟶ T.obj Z)) :
    (h.autEquiv hμ a).asIso.hom.left =
      𝟙 M + (u ≫ a.toAdd ≫ inv (T.map u) ≫ μ.app M : M ⟶ M) :=
  (rfl)

end IsExactLift

end ExactLift

end CategoryTheory.NatTrans
