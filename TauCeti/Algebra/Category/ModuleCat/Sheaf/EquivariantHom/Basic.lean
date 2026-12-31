/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Basic

/-!
# The sheaf of equivariant semilinear maps into a sheaf of rings

Let `B` be a sheaf of commutative rings on a site with an endomorphism `φ`, and let `ι : A ⟶ B` be a
morphism of sheaves of commutative rings with `ι ≫ φ = ι`, for instance the inclusion of the sheaf
of `φ`-invariant sections. Let `c : L →+* B(T)` be a ring homomorphism to the global sections of
`B`, the sections over a terminal object `T`. Then `L` acts on every `B(U)` through `c`. For an
`L`-module `M` with a semilinear endomorphism `F`, the `L`-linear maps `g : M → B(U)` with

```text
φ (g m) = g (F m)
```

form a sheaf of `A`-modules, which is contravariant in `(M, F)`.

The construction needs no relation between `φ` and `c`, and no finiteness of `M`. Its main use is
the following case. Let `L` be commutative and `σ` an automorphism of `L` with `φ ∘ c = c ∘ σ`, let
`D` be a finite free `L`-module with a bijective `σ`-semilinear Frobenius `Φ`, and let `M` be the
dual of `D` with the dual Frobenius `F ℓ = σ ∘ ℓ ∘ Φ⁻¹`. Then `φ ⊗ Φ` is a well-defined
endomorphism of `B(U) ⊗[L] D`, an `L`-linear map `M → B(U)` is an element of `B(U) ⊗[L] D`, and it
is equivariant exactly when this element is fixed by `φ ⊗ Φ`. Maps out of `M` are used instead of the tensor
product because they need no choice of a basis to be glued.

## Main definitions

* `TauCeti.SheafOfModules.coefficientHom`: the ring homomorphism `L →+* B(U)` given by `c`.
* `TauCeti.SheafOfModules.equivariantHomSheaf`: the sheaf of `A`-modules of equivariant maps. Its
  sections are built by `equivariantHomSheaf.mk` and read by `equivariantHomSheaf.coe`.
* `TauCeti.SheafOfModules.equivariantHomSheafMap`: a linear map `M' → M` intertwining the
  semilinear endomorphisms induces a morphism between the sheaves of equivariant maps.
* `TauCeti.SheafOfModules.equivariantHomSheafIsoEigensheaf`: if `φ ∘ c = c ∘ σ` and `M` is free of
  rank one, with `F` given by a global section of `A`, then the sheaf of equivariant maps is an
  eigensheaf of `φ`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

universe u w

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules (unit)

/-! ### Coefficients -/

section Coefficients

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {B : Sheaf J CommRingCat.{u}}
  {L : Type w} [Semiring L] {T : C} (hT : IsTerminal T) (c : L →+* B.obj.obj (op T))

/-- The ring homomorphism from `L` to the sections of `B` over `U` given by a ring homomorphism `c`
from `L` to the global sections of `B`. -/
def coefficientHom (U : Cᵒᵖ) : L →+* B.obj.obj U :=
  (B.obj.map (hT.from U.unop).op).hom.comp c

theorem coefficientHom_apply (U : Cᵒᵖ) (a : L) :
    coefficientHom hT c U a = B.obj.map (hT.from U.unop).op (c a) :=
  (rfl)

/-- The coefficients are compatible with restriction. -/
@[simp]
theorem map_coefficientHom {U V : Cᵒᵖ} (f : U ⟶ V) (a : L) :
    B.obj.map f (coefficientHom hT c U a) = coefficientHom hT c V a := by
  rw [coefficientHom_apply, coefficientHom_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
    show (hT.from U.unop).op ≫ f = (hT.from V.unop).op from Quiver.Hom.unop_inj (hT.hom_ext _ _)]

variable {c} in
/-- If an endomorphism `φ` of `B` acts on the coefficients through `σ` on global sections, then it
does so on the sections over every object. -/
theorem app_coefficientHom {φ : B ⟶ B} {σ : L → L}
    (hc : ∀ a, φ.hom.app (op T) (c a) = c (σ a)) (U : Cᵒᵖ) (a : L) :
    φ.hom.app U (coefficientHom hT c U a) = coefficientHom hT c U (σ a) := by
  rw [coefficientHom_apply, coefficientHom_apply, NatTrans.naturality_apply, hc]

end Coefficients

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {A B : Sheaf J CommRingCat.{u}}
  {L : Type w} [Semiring L] {T : C} (hT : IsTerminal T) (c : L →+* B.obj.obj (op T))

/-! ### The sheaf of semilinear maps -/

section SemilinearMap

variable (M : Type u) [AddCommMonoid M] [Module L M]

/-- The presheaf of `B`-modules `U ↦ Hom_L(M, B(U))`. -/
private def semilinearMapPresheaf : PresheafOfModules.{u} (ringCatSheaf B).obj where
  obj U := ModuleCat.of (B.obj.obj U) (M →ₛₗ[coefficientHom hT c U] B.obj.obj U)
  map {U V} f := ModuleCat.ofHom
    (X := ModuleCat.of (B.obj.obj U) (M →ₛₗ[coefficientHom hT c U] B.obj.obj U))
    (Y := (ModuleCat.restrictScalars ((ringCatSheaf B).obj.map f).hom).obj
      (ModuleCat.of (B.obj.obj V) (M →ₛₗ[coefficientHom hT c V] B.obj.obj V)))
    { toFun g :=
        { toFun m := B.obj.map f (g m)
          map_add' := by simp
          map_smul' a m := by simp }
      map_add' g g' := LinearMap.ext fun m ↦ map_add (B.obj.map f).hom (g m) (g' m)
      map_smul' r g := LinearMap.ext fun m ↦ map_mul (B.obj.map f).hom r (g m) }
  -- the comparison maps of restrictions of scalars are the identity on elements, so both sides
  -- below are evaluated by the restriction maps of `B`, by definition
  map_id U := by
    ext g
    exact LinearMap.ext fun m ↦ congr($(B.obj.map_id U) (g m))
  map_comp f f' := by
    ext g
    exact LinearMap.ext fun m ↦ congr($(B.obj.map_comp f f') (g m))

private theorem isSheaf_semilinearMapPresheaf :
    Presheaf.IsSheaf J (semilinearMapPresheaf hT c M).presheaf := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (CategoryTheory.forget AddCommGrpCat.{u}),
    isSheaf_iff_isSheaf_of_type]
  have hB := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget J _ (CategoryTheory.forget CommRingCat.{u})).mp
      B.property)
  intro U S hS x hx
  -- the sections and restriction maps of the presheaf are, by definition, semilinear maps to the
  -- sections of `B` and composition with the restriction maps of `B`
  let x' (V : C) (f : V ⟶ U) (hf : S f) : M →ₛₗ[coefficientHom hT c (op V)] B.obj.obj (op V) :=
    x f hf
  have hcomp (m : M) : Presieve.FamilyOfElements.Compatible
      (P := B.obj ⋙ CategoryTheory.forget CommRingCat.{u})
      (fun V f hf ↦ x' V f hf m : Presieve.FamilyOfElements _ S.arrows) :=
    fun _ _ _ g₁ g₂ _ _ h₁ h₂ h ↦ LinearMap.congr_fun (hx g₁ g₂ h₁ h₂ h) m
  have hsep {a b : B.obj.obj (op U)}
      (hab : ∀ ⦃V⦄ (f : V ⟶ U), S f → B.obj.map f.op a = B.obj.map f.op b) : a = b :=
    (hB S hS).isSeparatedFor.ext hab
  -- glue the values at each `m`; the result is semilinear since `B` is separated
  choose g hg _ using fun m ↦ hB S hS _ (hcomp m)
  have hg' (m : M) ⦃V⦄ (f : V ⟶ U) (hf : S f) : B.obj.map f.op (g m) = x' V f hf m := hg m f hf
  refine ⟨({ toFun := g
             map_add' m m' := hsep fun V f hf ↦ by
               rw [map_add, hg' _ f hf, hg' _ f hf, hg' _ f hf, map_add]
             map_smul' a m := hsep fun V f hf ↦ by
               rw [smul_eq_mul, map_mul, hg' _ f hf, hg' _ f hf, map_coefficientHom,
                 LinearMap.map_smulₛₗ, smul_eq_mul] } :
      M →ₛₗ[coefficientHom hT c (op U)] B.obj.obj (op U)),
    fun V f hf ↦ LinearMap.ext fun m ↦ hg' m f hf, fun y hy ↦ ?_⟩
  refine LinearMap.ext fun m ↦ hsep fun V f hf ↦ ?_
  exact (LinearMap.congr_fun (hy f hf) m).trans (hg' m f hf).symm

/-- The sheaf of `B`-modules whose sections over `U` are the `L`-linear maps from `M` to `B(U)`,
where `L` acts on `B(U)` through `coefficientHom`. -/
private def semilinearMapSheaf : _root_.SheafOfModules.{u} (ringCatSheaf B) :=
  ⟨semilinearMapPresheaf hT c M, isSheaf_semilinearMapPresheaf hT c M⟩

end SemilinearMap

/-! ### The sheaf of equivariant maps -/

variable {M : Type u} [AddCommMonoid M] [Module L M]
  (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {σ : L →+* L} (F : M →ₛₗ[σ] M)

/-- The equivariant maps, as a submodule of the sheaf of `A`-modules `U ↦ Hom_L(M, B(U))`. -/
-- By definition the sections of `semilinearMapSheaf hT c M` are the semilinear maps to the sections
-- of `B`, and `A` acts on them through `ι`.
private def equivariantHomSubmodule : ((_root_.SheafOfModules.restrictScalars
    ((sheafCompose J (forget₂ CommRingCat RingCat.{u})).map ι)).obj
      (semilinearMapSheaf hT c M)).Submodule where
  obj U :=
    { carrier := {g : M →ₛₗ[coefficientHom hT c U] B.obj.obj U |
        ∀ m, φ.hom.app U (g m) = g (F m)}
      add_mem' {g g' : M →ₛₗ[coefficientHom hT c U] B.obj.obj U} hg hg' m :=
        (map_add (φ.hom.app U).hom (g m) (g' m)).trans congr($(hg m) + $(hg' m))
      zero_mem' _ := map_zero (φ.hom.app U).hom
      smul_mem' r (g : M →ₛₗ[coefficientHom hT c U] B.obj.obj U) hg m :=
        (map_mul (φ.hom.app U).hom (ι.hom.app U r) (g m)).trans
          congr($(congr(($hφ).hom.app U r)) * $(hg m)) }
  map {U V} f (g : M →ₛₗ[coefficientHom hT c U] B.obj.obj U) hg m :=
    (NatTrans.naturality_apply φ.hom f (g m)).trans congr(B.obj.map f $(hg m))
  isSheaf U (g : M →ₛₗ[coefficientHom hT c U] B.obj.obj U) hg m := by
    refine (unit (ringCatSheaf B)).isSheaf.isSeparated _ _ hg _ _ fun V f hf ↦ ?_
    exact (NatTrans.naturality_apply φ.hom f.op _).symm.trans (hf m)

/-- **The sheaf of equivariant maps**: the sheaf of `A`-modules whose sections over `U` are the
`L`-linear maps `g : M → B(U)` with `φ (g m) = g (F m)`. -/
def equivariantHomSheaf : _root_.SheafOfModules.{u} (ringCatSheaf A) :=
  (equivariantHomSubmodule hT c ι φ hφ F).toSheafOfModules

variable {hT c ι φ hφ F} {U : Cᵒᵖ}

namespace equivariantHomSheaf

/-- The section of the sheaf of equivariant maps given by an equivariant map. -/
def mk (g : M →ₛₗ[coefficientHom hT c U] B.obj.obj U) (hg : ∀ m, φ.hom.app U (g m) = g (F m)) :
    (equivariantHomSheaf hT c ι φ hφ F).val.obj U :=
  ⟨g, hg⟩

/-- The equivariant map underlying a section of the sheaf of equivariant maps. -/
def coe (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    M →ₛₗ[coefficientHom hT c U] B.obj.obj U :=
  g.val

/-- The map underlying a section is equivariant. -/
@[simp]
theorem app_coe_apply (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) (m : M) :
    φ.hom.app U (coe g m) = coe g (F m) :=
  g.property m

@[ext]
theorem ext {g g' : (equivariantHomSheaf hT c ι φ hφ F).val.obj U} (h : coe g = coe g') : g = g' :=
  Subtype.ext h

@[simp]
theorem coe_mk (g : M →ₛₗ[coefficientHom hT c U] B.obj.obj U)
    (hg : ∀ m, φ.hom.app U (g m) = g (F m)) : coe (mk (hφ := hφ) g hg) = g :=
  (rfl)

@[simp]
theorem mk_coe (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    mk (coe g) (app_coe_apply g) = g :=
  (rfl)

@[simp]
theorem coe_zero : coe (0 : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) = 0 :=
  (rfl)

@[simp]
theorem coe_add (g g' : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    coe (g + g') = coe g + coe g' :=
  (rfl)

@[simp]
theorem coe_neg (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) : coe (-g) = -coe g :=
  (rfl)

@[simp]
theorem coe_sub (g g' : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    coe (g - g') = coe g - coe g' :=
  (rfl)

/-- `A` acts on equivariant maps by multiplication through `ι`. -/
@[simp]
theorem coe_smul (r : A.obj.obj U) (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    coe (r • g) = ι.hom.app U r • coe g :=
  (rfl)

/-- The restriction maps of the sheaf of equivariant maps are those of `B`. -/
-- Not `@[simp]`, as for `eigensheaf.coe_map`: `simp` rewrites the ring `(ringCatSheaf A).obj.obj U`
-- of the module of sections, so the `simpNF` linter rejects the left-hand side. The same holds for
-- the lemmas below that evaluate a morphism on sections.
theorem coe_map_apply {V : Cᵒᵖ} (f : U ⟶ V) (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U)
    (m : M) :
    coe (hT := hT) (c := c) (hφ := hφ) (F := F) (U := V)
        ((equivariantHomSheaf hT c ι φ hφ F).val.map f g) m = B.obj.map f (coe g m) :=
  (rfl)

end equivariantHomSheaf

/-! ### Functoriality -/

variable {M' M'' : Type u} [AddCommMonoid M'] [Module L M'] [AddCommMonoid M''] [Module L M'']
  {F' : M' →ₛₗ[σ] M'} {F'' : M'' →ₛₗ[σ] M''}

variable (hT c ι φ hφ) in
/-- A linear map `f : M' → M` intertwining the semilinear endomorphisms induces a morphism from the
sheaf of equivariant maps out of `M` to that of equivariant maps out of `M'`, by composition. -/
def equivariantHomSheafMap (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m)) :
    equivariantHomSheaf hT c ι φ hφ F ⟶ equivariantHomSheaf hT c ι φ hφ F' :=
  ⟨{  app U := ModuleCat.ofHom
        (X := (equivariantHomSheaf hT c ι φ hφ F).val.obj U)
        (Y := (equivariantHomSheaf hT c ι φ hφ F').val.obj U)
        { toFun g := .mk ((equivariantHomSheaf.coe g).comp f) fun m ↦ by
            simp [hf]
          map_add' _ _ := (rfl)
          map_smul' _ _ := (rfl) }
      naturality _ := (rfl) }⟩

theorem coe_equivariantHomSheafMap_app (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    equivariantHomSheaf.coe ((equivariantHomSheafMap hT c ι φ hφ f hf).val.app U g) =
      (equivariantHomSheaf.coe g).comp f :=
  (rfl)

/-- Morphisms into a sheaf of equivariant maps agree if they do on underlying maps. -/
theorem equivariantHomSheaf_hom_ext {N : _root_.SheafOfModules.{u} (ringCatSheaf A)}
    {f f' : N ⟶ equivariantHomSheaf hT c ι φ hφ F}
    (h : ∀ (U : Cᵒᵖ) (s : N.val.obj U),
      equivariantHomSheaf.coe (f.val.app U s) = equivariantHomSheaf.coe (f'.val.app U s)) :
    f = f' := by
  ext U s m
  exact LinearMap.congr_fun (h U s) m

@[simp]
theorem equivariantHomSheafMap_id :
    equivariantHomSheafMap hT c ι φ hφ (LinearMap.id : M →ₗ[L] M) (F := F) (fun _ ↦ rfl) = 𝟙 _ :=
  (rfl)

/-- Composition of linear maps is composition of the induced morphisms, in the opposite order. -/
theorem equivariantHomSheafMap_comp (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (f' : M'' →ₗ[L] M') (hf' : ∀ m, f' (F'' m) = F' (f' m)) :
    equivariantHomSheafMap hT c ι φ hφ (f.comp f') (fun m ↦ by simp [hf, hf']) =
      equivariantHomSheafMap hT c ι φ hφ f hf ≫ equivariantHomSheafMap hT c ι φ hφ f' hf' :=
  (rfl)

/-- Addition of linear maps is addition of the induced morphisms. -/
theorem equivariantHomSheafMap_add (f f' : M' →ₗ[L] M)
    (hf : ∀ m, f (F' m) = F (f m)) (hf' : ∀ m, f' (F' m) = F (f' m)) :
    equivariantHomSheafMap hT c ι φ hφ (f + f') (fun m ↦ by simp [hf, hf']) =
      equivariantHomSheafMap hT c ι φ hφ f hf + equivariantHomSheafMap hT c ι φ hφ f' hf' :=
  equivariantHomSheaf_hom_ext fun _ g ↦ LinearMap.ext fun m ↦
    -- the sum of two morphisms is evaluated on sections one morphism at a time, by definition
    map_add (equivariantHomSheaf.coe g) (f m) (f' m)

/-- A surjection of modules induces a monomorphism of sheaves of equivariant maps. -/
theorem mono_equivariantHomSheafMap (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (hsurj : Function.Surjective f) : Mono (equivariantHomSheafMap hT c ι φ hφ f hf) where
  right_cancellation _ _ h := equivariantHomSheaf_hom_ext fun U s ↦
    -- a composite is evaluated on sections one morphism at a time, by definition
    LinearMap.cancel_right hsurj |>.mp congr(equivariantHomSheaf.coe (($h).val.app U s))

/-! ### Rank one -/

section RankOne

variable {I : Type*} [Unique I] (b : Module.Basis I L M)

/-- The image of the basis vector under an equivariant map is an eigensection. -/
theorem equivariantHomSheaf.isEigensection_coe_default {a : A.obj.obj (op T)} {a' : L}
    (ha : ι.hom.app (op T) a = c a') (hF : F (b default) = a' • b default)
    (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    IsEigensection ι φ hT a (equivariantHomSheaf.coe g (b default)) := by
  rw [isEigensection_iff, equivariantHomSheaf.app_coe_apply, hF, map_smulₛₗ,
    NatTrans.naturality_apply, ha, coefficientHom_apply, smul_eq_mul]

variable (hT hφ) in
/-- **Rank one.** Suppose that `φ` acts on the coefficients through `σ`. If `M` is free with one
basis vector `e` and `F e = a' • e`, then evaluation at `e` is an isomorphism from the sheaf of
equivariant maps out of `M` to the eigensheaf of `φ` for the eigenvalue `a'`, here given as a global
section `a` of `A`. -/
def equivariantHomSheafIsoEigensheaf (hc : ∀ x, φ.hom.app (op T) (c x) = c (σ x))
    {a : A.obj.obj (op T)} {a' : L} (ha : ι.hom.app (op T) a = c a')
    (hF : F (b default) = a' • b default) :
    equivariantHomSheaf hT c ι φ hφ F ≅ eigensheaf ι φ hφ hT a :=
  let e (U : Cᵒᵖ) : (equivariantHomSheaf hT c ι φ hφ F).val.obj U ≃ₗ[A.obj.obj U]
      (eigensheaf ι φ hφ hT a).val.obj U :=
    { toFun g := eigensheaf.mk _ (equivariantHomSheaf.isEigensection_coe_default b ha hF g)
      map_add' _ _ := eigensheaf.ext (by simp)
      map_smul' _ _ := eigensheaf.ext (by simp)
      invFun s := equivariantHomSheaf.mk
        (eigensheaf.coe s • (coefficientHom hT c U).toSemilinearMap.comp (b.coord default))
        fun m ↦ by
        have hs := isEigensection_iff.mp (eigensheaf.isEigensection_coe s)
        rw [NatTrans.naturality_apply, ha, ← coefficientHom_apply] at hs
        have hm : F m = (σ (b.repr m default) * a') • b default := by
          conv_lhs => rw [← b.sum_repr m]
          simp [hF, mul_smul]
        simp only [hm, LinearMap.smul_apply, LinearMap.comp_apply, RingHom.coe_toSemilinearMap,
          b.coord_apply, smul_eq_mul, map_mul, hs, app_coefficientHom hT hc, map_smul,
          _root_.smul_apply, b.repr_self, Finsupp.single_eq_same, mul_one]
        ring
      left_inv g := equivariantHomSheaf.ext <| b.ext fun i ↦ by simp [Subsingleton.elim i default]
      right_inv s := eigensheaf.ext (by simp) }
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun U ↦ (e U).toModuleIso) fun U V f ↦ by
      ext g
      -- both sides are evaluated on sections one morphism at a time, by definition
      have h (V) (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj V) :=
        eigensheaf.coe_mk (hφ := hφ) _ (equivariantHomSheaf.isEigensection_coe_default b ha hF g)
      exact eigensheaf.ext <| (h V _).trans <| (equivariantHomSheaf.coe_map_apply f g _).trans
        ((eigensheaf.coe_map f _).trans congr(B.obj.map f $(h U g))).symm

/-- `equivariantHomSheafIsoEigensheaf` is evaluation at the basis vector. -/
theorem coe_equivariantHomSheafIsoEigensheaf_hom_app
    (hc : ∀ x, φ.hom.app (op T) (c x) = c (σ x)) {a : A.obj.obj (op T)} {a' : L}
    (ha : ι.hom.app (op T) a = c a') (hF : F (b default) = a' • b default)
    (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    eigensheaf.coe ((equivariantHomSheafIsoEigensheaf hT hφ b hc ha hF).hom.val.app U g) =
      equivariantHomSheaf.coe g (b default) :=
  -- the components of the isomorphism are, by definition, the linear equivalences it is built from
  eigensheaf.coe_mk _ (equivariantHomSheaf.isEigensection_coe_default b ha hF g)

/-- The inverse of `equivariantHomSheafIsoEigensheaf` sends an eigensection `s` to the equivariant
map with value `s` at the basis vector. -/
theorem coe_equivariantHomSheafIsoEigensheaf_inv_app_apply
    (hc : ∀ x, φ.hom.app (op T) (c x) = c (σ x)) {a : A.obj.obj (op T)} {a' : L}
    (ha : ι.hom.app (op T) a = c a') (hF : F (b default) = a' • b default)
    (s : (eigensheaf ι φ hφ hT a).val.obj U) (m : M) :
    equivariantHomSheaf.coe
        ((equivariantHomSheafIsoEigensheaf hT hφ b hc ha hF).inv.val.app U s) m =
      coefficientHom hT c U (b.repr m default) * eigensheaf.coe s :=
  -- the components of the isomorphism are, by definition, the linear equivalences it is built from,
  -- whose inverses are given by `s • c ∘ b.coord default`
  (LinearMap.congr_fun (equivariantHomSheaf.coe_mk (hφ := hφ) _ _) m).trans (mul_comm _ _)

end RankOne

end SheafOfModules

end

end TauCeti
