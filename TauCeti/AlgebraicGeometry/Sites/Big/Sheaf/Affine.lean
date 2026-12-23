/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.SpecIndexedTensorProduct
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.Sites.Big.FaithfullyFlat

import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Sections of the big sheaf of a quasi-coherent module over affine spectra

Let `R` be a ring and `F` a quasi-coherent module on `Spec R`, and write `M` for the sections of
the big sheaf `F^a : (T, h) ↦ Γ(T, h^* F)` over the terminal `Spec R`-scheme, an `R`-module
through `R ≅ Γ(Spec R, 𝒪)` (`AlgebraicGeometry.Scheme.Modules.bigTopModule F`). For an
`R`-algebra `A`, the sections of `F^a` over `Spec A` are `A ⊗[R] M`
(`AlgebraicGeometry.Scheme.Modules.bigSectionsAlgSpecEquiv`): the equivalence sends `a ⊗ m` to
`a` times the restriction of `m`. It is the base change of sections of a quasi-coherent module
along `Spec A ⟶ Spec R` (`AlgebraicGeometry.Scheme.Modules.bigSectionsBaseChange`), read over
`R` and `A` instead of their rings of global sections. Restriction along the spectrum of an
`R`-algebra map `φ` is `φ ⊗ M` (`AlgebraicGeometry.Scheme.Modules.bigSectionsAlgSpecEquiv_map`).

Over the affine base `Spec R`, the product of the spectra of a finite family of `R`-algebras is
the spectrum of their indexed tensor product (`AlgebraicGeometry.algSpecTensorIsoProduct`). Hence
the sections of `F^a` on such a product are `(⨂[R] i, A i) ⊗[R] M`
(`AlgebraicGeometry.Scheme.Modules.bigTensorSectionIso`), and restriction along a map selecting
product projections is the fibrewise multiplication `PiTensorProduct.fiberwiseMul` of tensor
factors, tensored with `M`
(`AlgebraicGeometry.Scheme.Modules.map_lift_op_comp_bigTensorSectionIso_hom`). The analogous
statement for the additive group `𝔾_a : T ↦ Γ(T, 𝒪_T)`, which is `F^a` for `F = 𝒪` only up to
`h^* 𝒪 ≅ 𝒪_T`, is `AlgebraicGeometry.gaTensorSectionIso`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.bigTopModule`: the sections of `F^a` over the terminal
  `Spec R`-scheme, as an `R`-module, identified with `Γ(Spec R, 𝟙^* F)` by
  `AlgebraicGeometry.Scheme.Modules.bigTopModuleEquiv`.
* `AlgebraicGeometry.Scheme.Modules.bigSectionsAlgSpecEquiv`: `F^a(Spec A) = A ⊗[R] M`, compatibly
  with the action of `A` (`AlgebraicGeometry.Scheme.Modules.bigSectionsAlgSpecEquiv_smul`).
* `AlgebraicGeometry.Scheme.Modules.bigSectionsAlgSpecEquiv_map`: naturality in `A`.
* `AlgebraicGeometry.Scheme.Modules.bigTensorSectionIso`: the sections of `F^a` on a finite
  product of affine spectra over `Spec R` are the indexed tensor product tensored with `M`.
* `AlgebraicGeometry.Scheme.Modules.map_lift_op_comp_bigTensorSectionIso_hom`: restriction along a
  selection of projections is fibrewise multiplication.

## References

* The Stacks Project, Section 35.8, *Quasi-coherent sheaves and topologies*, Lemma 35.8.1.
-/

public noncomputable section

open CategoryTheory Limits Opposite TensorProduct
open scoped ChangeOfRings

universe u v

namespace AlgebraicGeometry

namespace Scheme.Modules

section AlgSpec

variable {R : CommRingCat.{u}} (F : (Spec R).Modules)

/-- The sections `Γ(Spec R, 𝟙^* F)` of the big presheaf of an `𝒪_{Spec R}`-module `F` over the
terminal `Spec R`-scheme, as an `R`-module through `R ≅ Γ(Spec R, 𝒪)`: Mathlib's
`AlgebraicGeometry.moduleSpecΓFunctor` applied to `𝟙^* F`. Its additive group is read as
`Γ(Spec R, 𝟙^* F)` through `AlgebraicGeometry.Scheme.Modules.moduleSpecΓAddEquiv`. -/
-- Not an `abbrev`: unfolding `moduleSpecΓFunctor` while elaborating tensor products with this
-- module times out. Its identification with `Γ(Spec R, 𝟙^* F)` is `bigTopModuleEquiv`.
def bigTopModule : ModuleCat.{u} R :=
  moduleSpecΓFunctor.obj ((pullback (𝟙 (Spec R))).obj F)

/-- The sections `bigTopModule F` of `F^a` over the terminal `Spec R`-scheme are
`Γ(Spec R, 𝟙^* F)`: Mathlib's `AlgebraicGeometry.Scheme.Modules.moduleSpecΓAddEquiv` for `𝟙^* F`. -/
def bigTopModuleEquiv : bigTopModule F ≃+ Γ((pullback (𝟙 (Spec R))).obj F, ⊤) :=
  moduleSpecΓAddEquiv ((pullback (𝟙 (Spec R))).obj F)

/-- Under `bigTopModuleEquiv`, the scalar `r : R` acts as `(Scheme.ΓSpecIso R).inv r`. -/
lemma bigTopModuleEquiv_smul (r : R) (m : bigTopModule F) :
    bigTopModuleEquiv F (r • m) = (Scheme.ΓSpecIso R).inv r • bigTopModuleEquiv F m :=
  moduleSpecΓAddEquiv_smul ((pullback (𝟙 (Spec R))).obj F) r m

/-- The structure morphism of a `Spec R`-scheme, as a morphism to the terminal `Spec R`-scheme;
it is `Over.mkIdTerminal.from T` with left component `T.hom` by definition. -/
private abbrev toBigTop (T : Over (Spec R)) : T ⟶ Over.mk (𝟙 (Spec R)) :=
  Over.homMk T.hom (Category.comp_id _)

variable (A : CommAlgCat.{u} R)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- `A ≅ Γ(Spec A, 𝒪)`, semilinear along `R ≃+* Γ(Spec R, 𝒪)` (`ΓSpecRingEquiv`) for the
scalars of `Γ(Spec R, 𝒪)` acting on `Γ(Spec A, 𝒪)` through the structure morphism. -/
private def algSpecΓSemilinearEquiv :
    A ≃ₛₗ[((ΓSpecRingEquiv R).symm : R →+* Γ(Spec R, ⊤))]
      (ModuleCat.restrictScalars (toBigTop ((algSpec R).obj (op A))).left.appTop.hom).obj
        (.of Γ(((algSpec R).obj (op A)).left, ⊤) Γ(((algSpec R).obj (op A)).left, ⊤)) where
  toFun := (algSpecΓIso A).inv
  invFun := (algSpecΓIso A).hom
  left_inv := (algSpecΓIso A).inv_hom_id_apply
  right_inv := (algSpecΓIso A).hom_inv_id_apply
  map_add' := map_add _
  map_smul' r a := by
    -- The structure morphism of `Spec A` over `Spec R` is `Spec.map (algebraMap R A)`.
    have h : (toBigTop ((algSpec R).obj (op A))).left.appTop ((Scheme.ΓSpecIso R).inv r) =
        (algSpecΓIso A).inv (algebraMap R A r) :=
      Spec.map_appTop_ΓSpecIso_inv (CommRingCat.ofHom (algebraMap R A)) r
    rw [RingHom.coe_coe, ΓSpecRingEquiv_symm_apply, Algebra.smul_def, map_mul, ← h]
    -- `ModuleCat.restrictScalars.smul_def`, where `Γ(Spec A, 𝒪)` acts on itself by multiplication;
    -- its sides are typed in the restricted module, so it is applied rather than rewritten.
    exact (ModuleCat.restrictScalars.smul_def (toBigTop ((algSpec R).obj (op A))).left.appTop.hom
      (M := .of Γ(((algSpec R).obj (op A)).left, ⊤) Γ(((algSpec R).obj (op A)).left, ⊤)) _ _).symm

/-- `bigTopModuleEquiv`, semilinear along `R ≃+* Γ(Spec R, 𝒪)`. -/
private def bigTopSemilinearEquiv :
    bigTopModule F ≃ₛₗ[((ΓSpecRingEquiv R).symm : R →+* Γ(Spec R, ⊤))]
      Γ((pullback (𝟙 (Spec R))).obj F, ⊤) where
  __ := bigTopModuleEquiv F
  map_smul' r m := by
    rw [RingHom.coe_coe, ΓSpecRingEquiv_symm_apply]
    exact bigTopModuleEquiv_smul F r m

variable [F.IsQuasicoherent]

-- The underlying scheme of `(algSpec R).obj (op A)` is `Spec A` only after unfolding `algSpec`.
private instance : IsAffine ((algSpec R).obj (op A)).left := isAffine_Spec _

private instance : IsAffine (Over.mk (𝟙 (Spec R))).left := isAffine_Spec _

/-- **Sections of `F^a` over an affine spectrum.** For a quasi-coherent module `F` on `Spec R`
and an `R`-algebra `A`, the sections of the big sheaf `F^a` over `Spec A` are `A ⊗[R] M`, where
`M = bigTopModule F` is the module of sections over the terminal `Spec R`-scheme. The
equivalence sends `a ⊗ m` to `a` times the restriction of `m`
(`AlgebraicGeometry.Scheme.Modules.bigSectionsAlgSpecEquiv_tmul`). -/
def bigSectionsAlgSpecEquiv :
    A ⊗[R] bigTopModule F ≃+ Γ((pullback ((algSpec R).obj (op A)).hom).obj F, ⊤) :=
  (TensorProduct.congr (algSpecΓSemilinearEquiv A) (bigTopSemilinearEquiv F)).toAddEquiv.trans
    (bigSectionsBaseChange F (toBigTop ((algSpec R).obj (op A)))).toAddEquiv

/-- `bigSectionsAlgSpecEquiv` sends `a ⊗ m` to the base change of `a ⊗ m` along the structure
morphism, read in `Γ(Spec A, 𝒪) ⊗[Γ(Spec R, 𝒪)] Γ(Spec R, 𝟙^* F)`. -/
private lemma bigSectionsAlgSpecEquiv_tmul_eq_bigSectionsBaseChange (a : A) (m : bigTopModule F) :
    bigSectionsAlgSpecEquiv F A (a ⊗ₜ[R] m) =
      bigSectionsBaseChange F (toBigTop ((algSpec R).obj (op A)))
        ((algSpecΓIso A).inv a ⊗ₜ[Γ((Over.mk (𝟙 (Spec R))).left, ⊤),
          (toBigTop ((algSpec R).obj (op A))).left.appTop.hom] bigTopModuleEquiv F m) :=
  -- `bigSectionsAlgSpecEquiv` is `TensorProduct.congr` followed by `bigSectionsBaseChange`. The
  -- target of `TensorProduct.congr` is the source of `bigSectionsBaseChange` only after unfolding
  -- `ModuleCat.extendScalars`, so `rw [TensorProduct.congr_tmul]` cannot fire; transport it.
  congrArg (bigSectionsBaseChange F (toBigTop ((algSpec R).obj (op A))))
    (TensorProduct.congr_tmul (algSpecΓSemilinearEquiv A) (bigTopSemilinearEquiv F) a m)

/-- `bigSectionsAlgSpecEquiv` sends `a ⊗ m` to `a` times the restriction of `m` to `Spec A`.
It is not a simp lemma: simp rewrites the structure morphism in the type of the left-hand side
by `AlgebraicGeometry.algSpec_obj_hom`. -/
lemma bigSectionsAlgSpecEquiv_tmul (a : A) (m : bigTopModule F) :
    bigSectionsAlgSpecEquiv F A (a ⊗ₜ[R] m) = (algSpecΓIso A).inv a •
      bigSectionsRestrict F (Over.homMk (V := Over.mk (𝟙 (Spec R)))
        ((algSpec R).obj (op A)).hom (Category.comp_id _)) (bigTopModuleEquiv F m) :=
  (bigSectionsAlgSpecEquiv_tmul_eq_bigSectionsBaseChange F A a m).trans
    (bigSectionsBaseChange_tmul F _ _ _)

/-- `bigSectionsAlgSpecEquiv` is semilinear along `A ≅ Γ(Spec A, 𝒪)`: the scalar `a : A` acts on
sections of `F^a` over `Spec A` as `(algSpecΓIso A).inv a`. -/
lemma bigSectionsAlgSpecEquiv_smul (a : A) (t : A ⊗[R] bigTopModule F) :
    bigSectionsAlgSpecEquiv F A (a • t) =
      (algSpecΓIso A).inv a • bigSectionsAlgSpecEquiv F A t := by
  induction t using TensorProduct.inductionOn with
  | tmul b m =>
    rw [TensorProduct.smul_tmul', bigSectionsAlgSpecEquiv_tmul, bigSectionsAlgSpecEquiv_tmul,
      smul_eq_mul, map_mul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

omit [F.IsQuasicoherent] in
private lemma algSpec_map_comp_toBigTop {A A' : CommAlgCat.{u} R} (φ : A ⟶ A') :
    (algSpec R).map φ.op ≫ toBigTop ((algSpec R).obj (op A)) =
      toBigTop ((algSpec R).obj (op A')) :=
  Over.OverMorphism.ext (Over.w ((algSpec R).map φ.op))

/-- **Naturality of `bigSectionsAlgSpecEquiv`.** Restricting sections of `F^a` along the
spectrum of an `R`-algebra map `φ : A ⟶ A'` is `φ ⊗ M`. -/
lemma bigSectionsAlgSpecEquiv_map {A A' : CommAlgCat.{u} R} (φ : A ⟶ A')
    (t : A ⊗[R] bigTopModule F) :
    bigSectionsRestrict F ((algSpec R).map φ.op) (bigSectionsAlgSpecEquiv F A t) =
      bigSectionsAlgSpecEquiv F A' (φ.hom.toLinearMap.rTensor (bigTopModule F) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    have hscalar : ((algSpec R).map φ.op).left.appTop ((algSpecΓIso A).inv a) =
        (algSpecΓIso A').inv (φ a) := by
      rw [algSpec_map_left]
      -- `algSpec_map_left` leaves the ring map as `Under.Hom.right` through
      -- `commAlgCatEquivUnder`; unfold the equivalence to expose the underlying ring map of `φ`.
      simp only [commAlgCatEquivUnder, Quiver.Hom.unop_op, AlgHom.toUnder, Under.homMk_right]
      exact Spec.map_appTop_ΓSpecIso_inv (CommRingCat.ofHom φ.hom.toRingHom) a
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      bigSectionsAlgSpecEquiv_tmul_eq_bigSectionsBaseChange,
      bigSectionsRestrict_bigSectionsBaseChange_tmul, algSpec_map_comp_toBigTop, hscalar,
      bigSectionsAlgSpecEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end AlgSpec

section Product

variable {R : CommRingCat.{max u v}} (F : (Spec R).Modules) [F.IsQuasicoherent]
  {ι : Type v} [Finite ι] [DecidableEq ι] (A : ι → CommAlgCat.{max u v} R)

/-- Sections of `F^a` on a finite product of affine spectra over `Spec R` are the indexed tensor
product of their algebras tensored with the sections `M` over the terminal `Spec R`-scheme. -/
def bigTensorSectionIso :
    F.bigPresheaf.presheaf.obj (op (∏ᶜ fun i ↦ (algSpec R).obj (op (A i)))) ≅
      AddCommGrpCat.of ((⨂[R] i, A i) ⊗[R] bigTopModule F) :=
  F.bigPresheaf.presheaf.mapIso (algSpecTensorIsoProduct R A).op ≪≫
    (bigSectionsAlgSpecEquiv F (CommAlgCat.of R (⨂[R] i, A i))).symm.toAddCommGrpIso

/-- The comparison restricts a section to the spectrum of the tensor product and then reads it
in `(⨂[R] i, A i) ⊗[R] M`. -/
theorem bigTensorSectionIso_hom_apply
    (s : F.bigPresheaf.presheaf.obj (op (∏ᶜ fun i ↦ (algSpec R).obj (op (A i))))) :
    (bigTensorSectionIso F A).hom s =
      (bigSectionsAlgSpecEquiv F (CommAlgCat.of R (⨂[R] i, A i))).symm
        (bigSectionsRestrict F (algSpecTensorIsoProduct R A).hom s) := by
  rw [bigTensorSectionIso, Iso.trans_hom, CategoryTheory.comp_apply, Functor.mapIso_hom,
    Iso.op_hom]
  -- The domain of the equivalence is `AddCommGrpCat.of _` rather than the presheaf value, so
  -- `rw [AddEquiv.toAddCommGrpIso_hom]` finds no syntactic match; apply it instead.
  exact (ConcreteCategory.congr_hom (AddEquiv.toAddCommGrpIso_hom _) _).trans
    (AddCommGrpCat.ofHom_apply _ _)

omit [Finite ι] in
/-- Restricting along the spectrum of the fibrewise multiplication is `φ ⊗ M`, by
`bigSectionsAlgSpecEquiv_map`. -/
private lemma bigPresheaf_map_algSpec_fiberwiseMul {κ : Type v} [Fintype κ] (f : κ → ι) :
    F.bigPresheaf.presheaf.map ((algSpec R).map (CommAlgCat.ofHom
        (PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i) f)).op).op ≫
        (bigSectionsAlgSpecEquiv F (CommAlgCat.of R (⨂[R] i, A i))).symm.toAddCommGrpIso.hom =
      (bigSectionsAlgSpecEquiv F (CommAlgCat.of R (⨂[R] i, (A ∘ f) i))).symm.toAddCommGrpIso.hom ≫
        AddCommGrpCat.ofHom ((PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i)
          f).toLinearMap.rTensor (bigTopModule F)).toAddMonoidHom := by
  ext x
  obtain ⟨t, rfl⟩ := (bigSectionsAlgSpecEquiv F (CommAlgCat.of R (⨂[R] i, (A ∘ f) i))).surjective x
  have key : (bigSectionsAlgSpecEquiv F (CommAlgCat.of R (⨂[R] i, A i))).symm
      (bigSectionsRestrict F ((algSpec R).map (CommAlgCat.ofHom
        (PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i) f)).op)
        (bigSectionsAlgSpecEquiv F (CommAlgCat.of R (⨂[R] i, (A ∘ f) i)) t)) =
      (PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i) f).toLinearMap.rTensor
        (bigTopModule F) t := by
    -- `erw`: the target of `bigSectionsAlgSpecEquiv_map` is indexed by `A ∘ f`, which this
    -- goal writes as `fun k ↦ A (f k)`.
    erw [bigSectionsAlgSpecEquiv_map, AddEquiv.symm_apply_apply]
    rw [CommAlgCat.hom_ofHom]
  exact key.trans (congrArg ((PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i)
    f).toLinearMap.rTensor (bigTopModule F)) (AddEquiv.symm_apply_apply _ t).symm)

/-- Restricting along the map of products selecting the projections `f k` is fibrewise
multiplication of tensor factors along `f`, tensored with `M`. -/
@[reassoc]
theorem map_lift_op_comp_bigTensorSectionIso_hom {κ : Type v} [Fintype κ] [DecidableEq κ]
    (f : κ → ι) :
    F.bigPresheaf.presheaf.map
        (Pi.lift fun k ↦ Pi.π (fun i ↦ (algSpec R).obj (op (A i))) (f k)).op ≫
        (bigTensorSectionIso F A).hom =
      (bigTensorSectionIso F (A ∘ f)).hom ≫ AddCommGrpCat.ofHom
        ((PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i) f).toLinearMap.rTensor
          (bigTopModule F)).toAddMonoidHom := by
  have h := congrArg (fun g ↦ F.bigPresheaf.presheaf.map g.op)
    (algSpecTensorIsoProduct_hom_comp_lift R A f)
  simp only [op_comp, Functor.map_comp] at h
  rw [bigTensorSectionIso, bigTensorSectionIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, Iso.op_hom, Iso.op_hom, reassoc_of% h, Category.assoc,
    bigPresheaf_map_algSpec_fiberwiseMul]
  -- Both sides now agree up to the spelling `A ∘ f` versus `fun k ↦ A (f k)` of the family.
  rfl

end Product

end Scheme.Modules

end AlgebraicGeometry
