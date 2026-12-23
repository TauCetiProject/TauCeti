/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.SpecIndexedTensorProduct
public import TauCeti.AlgebraicGeometry.Sites.Big.FaithfullyFlat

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

* `AlgebraicGeometry.algSpecΓIso`: the global sections of `Spec A` over `Spec R` are `A`.
* `AlgebraicGeometry.Scheme.Modules.bigTopModule`: the sections of `F^a` over the terminal
  `Spec R`-scheme, as an `R`-module.
* `AlgebraicGeometry.Scheme.Modules.bigSectionsAlgSpecEquiv`: `F^a(Spec A) = A ⊗[R] M`.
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

/-- The global sections of the `Spec R`-scheme `Spec A` of an `R`-algebra `A` are `A`. This is
Mathlib's `AlgebraicGeometry.Scheme.ΓSpecIso`, stated for the underlying scheme of
`(algSpec R).obj (op A)`, whose ring of global sections acts on the sections of modules over it. -/
abbrev algSpecΓIso {R : CommRingCat.{u}} (A : CommAlgCat.{u} R) :
    Γ(((algSpec R).obj (op A)).left, ⊤) ≅ CommRingCat.of A :=
  Scheme.ΓSpecIso (.of A)

namespace Scheme.Modules

section AlgSpec

variable {R : CommRingCat.{u}} (F : (Spec R).Modules)

/-- The sections `Γ(Spec R, 𝟙^* F)` of the big presheaf of an `𝒪_{Spec R}`-module `F` over the
terminal `Spec R`-scheme, as an `R`-module through `R ≅ Γ(Spec R, 𝒪)`. -/
abbrev bigTopModule : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
    (.of Γ(Spec R, ⊤) Γ((pullback (𝟙 (Spec R))).obj F, ⊤))

/-- The structure morphism of a `Spec R`-scheme, as a morphism to the terminal `Spec R`-scheme;
it is `Over.mkIdTerminal.from T` with left component `T.hom` by definition. -/
private abbrev toBigTop (T : Over (Spec R)) : T ⟶ Over.mk (𝟙 (Spec R)) :=
  Over.homMk T.hom (Category.comp_id _)

/-- The restriction maps of the underlying presheaf of abelian groups of `F^a` are
`bigSectionsRestrict`. -/
private lemma bigPresheaf_presheaf_map_apply {T T' : Over (Spec R)} (g : T ⟶ T')
    (s : F.bigPresheaf.presheaf.obj (op T')) :
    F.bigPresheaf.presheaf.map g.op s = bigSectionsRestrict F g s :=
  rfl

variable (A : CommAlgCat.{u} R)

/-- The image in `Γ(Spec A, 𝒪)` of a scalar of `Γ(Spec R, 𝒪)` along the structure morphism. -/
private lemma appTop_ΓSpecIso_inv (r : R) :
    (toBigTop ((algSpec R).obj (op A))).left.appTop ((Scheme.ΓSpecIso R).inv r) =
      (algSpecΓIso A).inv (algebraMap R A r) :=
  -- This is the naturality of `Γ(Spec -, ⊤) ≅ -`.
  (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) r).symm

/-- The image in `A` of a scalar of `Γ(Spec R, 𝒪)` restricted along the structure morphism. -/
private lemma ΓSpecIso_hom_appTop (r : Γ(Spec R, ⊤)) :
    (algSpecΓIso A).hom ((toBigTop ((algSpec R).obj (op A))).left.appTop r) =
      algebraMap R A ((Scheme.ΓSpecIso R).hom r) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R A))) r

/-- The bilinear map `(a, m) ↦ a • m|_{Spec A}` on `A × M`. -/
private def bigSectionsAlgSpecBilin :
    A →+ Γ((pullback (𝟙 (Spec R))).obj F, ⊤) →+
      Γ((pullback ((algSpec R).obj (op A)).hom).obj F, ⊤) :=
  AddMonoidHom.mk' (fun a ↦ (DistribSMul.toAddMonoidHom _ ((algSpecΓIso A).inv a)).comp
      (bigSectionsRestrict F (toBigTop ((algSpec R).obj (op A)))).toAddMonoidHom)
    fun a b ↦ by
      ext m
      simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
        add_apply, map_add, add_smul]

private lemma bigSectionsAlgSpecBilin_apply (a : A) (m : Γ((pullback (𝟙 (Spec R))).obj F, ⊤)) :
    bigSectionsAlgSpecBilin F A a m =
      (algSpecΓIso A).inv a • bigSectionsRestrict F (toBigTop ((algSpec R).obj (op A))) m :=
  rfl

/-- The `R`-module `bigTopModule F` has the additive group of the sections over the terminal
`Spec R`-scheme. -/
private def bigTopModuleEquiv : bigTopModule F ≃+ Γ((pullback (𝟙 (Spec R))).obj F, ⊤) :=
  AddEquiv.refl _

private lemma bigTopModuleEquiv_smul (r : R) (m : bigTopModule F) :
    bigTopModuleEquiv F (r • m) = (Scheme.ΓSpecIso R).inv r • bigTopModuleEquiv F m :=
  ModuleCat.restrictScalars.smul_def _ _ _

/-- The additive map `A ⊗[R] M → F^a(Spec A)`, `a ⊗ m ↦ a • m|_{Spec A}`. -/
private def bigSectionsAlgSpecHom :
    A ⊗[R] bigTopModule F →+ Γ((pullback ((algSpec R).obj (op A)).hom).obj F, ⊤) :=
  TensorProduct.liftAddHom ((bigSectionsAlgSpecBilin F A).compl₂
    (bigTopModuleEquiv F).toAddMonoidHom) fun r a m ↦ by
    simp only [AddMonoidHom.compl₂_apply, AddEquiv.coe_toAddMonoidHom, bigTopModuleEquiv_smul,
      bigSectionsAlgSpecBilin_apply, map_smulₛₗ, appTop_ΓSpecIso_inv, smul_smul,
      Algebra.smul_def, map_mul, mul_comm]

private lemma bigTopModuleEquiv_symm_smul (r : Γ(Spec R, ⊤))
    (m : Γ((pullback (𝟙 (Spec R))).obj F, ⊤)) :
    (bigTopModuleEquiv F).symm (r • m) = (Scheme.ΓSpecIso R).hom r • (bigTopModuleEquiv F).symm m :=
  (bigTopModuleEquiv F).injective (by
    rw [AddEquiv.apply_symm_apply, bigTopModuleEquiv_smul, AddEquiv.apply_symm_apply,
      ← ConcreteCategory.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply])

/-- The extension of scalars `Γ(Spec A, 𝒪) ⊗[Γ(Spec R, 𝒪)] M` of the sections over the terminal
`Spec R`-scheme to `Spec A`, the source of `bigSectionsBaseChange`. -/
private abbrev BigExtendScalars :=
  (ModuleCat.extendScalars (toBigTop ((algSpec R).obj (op A))).left.appTop.hom).obj
    (.of Γ(Spec R, ⊤) Γ((pullback (𝟙 (Spec R))).obj F, ⊤))

/-- The bilinear map `(x, m) ↦ x ⊗ m` on `Γ(Spec A, 𝒪) × M`, reading `x` in `A`. -/
private def extendScalarsBilin :
    Γ(((algSpec R).obj (op A)).left, ⊤) →+ Γ((pullback (𝟙 (Spec R))).obj F, ⊤) →+
      A ⊗[R] bigTopModule F :=
  AddMonoidHom.mk' (fun x ↦
      (TensorProduct.mk R A (bigTopModule F) ((algSpecΓIso A).hom x)).toAddMonoidHom.comp
        (bigTopModuleEquiv F).symm.toAddMonoidHom)
    fun x y ↦ by
      ext m
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply,
        map_add, LinearMap.add_apply, add_apply]

private lemma extendScalarsBilin_apply (x : Γ(((algSpec R).obj (op A)).left, ⊤))
    (m : Γ((pullback (𝟙 (Spec R))).obj F, ⊤)) :
    extendScalarsBilin F A x m = (algSpecΓIso A).hom x ⊗ₜ[R] (bigTopModuleEquiv F).symm m :=
  rfl

private lemma extendScalarsBilin_balanced (r : Γ(Spec R, ⊤))
    (x : Γ(((algSpec R).obj (op A)).left, ⊤)) (m : Γ((pullback (𝟙 (Spec R))).obj F, ⊤)) :
    extendScalarsBilin F A ((toBigTop ((algSpec R).obj (op A))).left.appTop r * x) m =
      extendScalarsBilin F A x (r • m) := by
  rw [extendScalarsBilin_apply, extendScalarsBilin_apply, bigTopModuleEquiv_symm_smul, map_mul,
    ΓSpecIso_hom_appTop, ← Algebra.smul_def, TensorProduct.smul_tmul]

/-- The additive map `Γ(Spec A, 𝒪) ⊗[Γ(Spec R, 𝒪)] M → A ⊗[R] M`, reading the ring of global
sections of `Spec A` as `A`. -/
private def extendScalarsToTensor : BigExtendScalars F A →+ A ⊗[R] bigTopModule F :=
  TensorProduct.liftAddHom (extendScalarsBilin F A) (extendScalarsBilin_balanced F A)

private lemma bigSectionsAlgSpecHom_tmul (a : A) (m : bigTopModule F) :
    bigSectionsAlgSpecHom F A (a ⊗ₜ[R] m) =
      (algSpecΓIso A).inv a •
        bigSectionsRestrict F (toBigTop ((algSpec R).obj (op A))) (bigTopModuleEquiv F m) :=
  rfl

private lemma extendScalarsToTensor_tmul (x : Γ(((algSpec R).obj (op A)).left, ⊤))
    (m : Γ((pullback (𝟙 (Spec R))).obj F, ⊤)) :
    extendScalarsToTensor F A
        (x ⊗ₜ[Γ(Spec R, ⊤), (toBigTop ((algSpec R).obj (op A))).left.appTop.hom] m) =
      (algSpecΓIso A).hom x ⊗ₜ[R] (bigTopModuleEquiv F).symm m :=
  rfl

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
    A ⊗[R] bigTopModule F ≃+ Γ((pullback ((algSpec R).obj (op A)).hom).obj F, ⊤) where
  toFun := bigSectionsAlgSpecHom F A
  invFun s := extendScalarsToTensor F A
    ((bigSectionsBaseChange F (toBigTop ((algSpec R).obj (op A)))).symm s)
  left_inv t := by
    induction t using TensorProduct.inductionOn with
    | tmul a m =>
      let f := toBigTop ((algSpec R).obj (op A))
      exact (congrArg (fun s ↦ extendScalarsToTensor F A ((bigSectionsBaseChange F f).symm s))
        ((bigSectionsAlgSpecHom_tmul F A a m).trans
          (bigSectionsBaseChange_tmul F f _ (bigTopModuleEquiv F m)).symm)).trans <|
        (congrArg (extendScalarsToTensor F A)
          ((bigSectionsBaseChange F f).symm_apply_apply _)).trans <|
        (extendScalarsToTensor_tmul F A _ _).trans <| by
          rw [AddEquiv.symm_apply_apply, ← ConcreteCategory.comp_apply, Iso.inv_hom_id,
            CommRingCat.id_apply]
    | add x y hx hy =>
      let f := toBigTop ((algSpec R).obj (op A))
      exact (congrArg (fun s ↦ extendScalarsToTensor F A ((bigSectionsBaseChange F f).symm s))
        (map_add (bigSectionsAlgSpecHom F A) x y)).trans <|
        (congrArg (extendScalarsToTensor F A) (map_add _ _ _)).trans <|
        (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  right_inv s := by
    let f := toBigTop ((algSpec R).obj (op A))
    obtain ⟨y, rfl⟩ := (bigSectionsBaseChange F f).surjective s
    refine (congrArg (fun z ↦ bigSectionsAlgSpecHom F A (extendScalarsToTensor F A z))
      ((bigSectionsBaseChange F f).symm_apply_apply y)).trans ?_
    induction y using TensorProduct.inductionOn with
    | tmul x m =>
      refine (congrArg (bigSectionsAlgSpecHom F A) (extendScalarsToTensor_tmul F A x m)).trans <|
        (bigSectionsAlgSpecHom_tmul F A _ _).trans <| Eq.trans ?_
          (bigSectionsBaseChange_tmul F f x m).symm
      rw [AddEquiv.apply_symm_apply]
      exact congrArg (· • bigSectionsRestrict F f m) (Iso.hom_inv_id_apply (algSpecΓIso A) x)
    | add x y hx hy =>
      exact (congrArg (bigSectionsAlgSpecHom F A) (map_add _ x y)).trans <|
        (map_add _ _ _).trans <| (congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm
  map_add' := map_add _

/-- `bigSectionsAlgSpecEquiv` sends `a ⊗ m` to `a` times the restriction of `m` to `Spec A`.
It is not a simp lemma: simp rewrites the structure morphism in the type of the left-hand side
by `AlgebraicGeometry.algSpec_obj_hom`. -/
lemma bigSectionsAlgSpecEquiv_tmul (a : A) (m : bigTopModule F) :
    bigSectionsAlgSpecEquiv F A (a ⊗ₜ[R] m) = (algSpecΓIso A).inv a •
      bigSectionsRestrict F (Over.homMk (V := Over.mk (𝟙 (Spec R)))
        ((algSpec R).obj (op A)).hom (Category.comp_id _)) m :=
  bigSectionsAlgSpecHom_tmul F A a m

omit [F.IsQuasicoherent] in
/-- Restricting along the spectrum of an `R`-algebra map `φ : A ⟶ A'` sends the image of
`a ∈ Γ(Spec A, 𝒪)` to the image of `φ a`. -/
private lemma appTop_algSpec_map {A A' : CommAlgCat.{u} R} (φ : A ⟶ A') (a : A) :
    ((algSpec R).map φ.op).left.appTop ((algSpecΓIso A).inv a) = (algSpecΓIso A').inv (φ a) := by
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality ((commAlgCatEquivUnder R).functor.map φ).right) a
  rw [algSpec_map_left]
  exact h.symm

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
    rw [LinearMap.rTensor_tmul, bigSectionsAlgSpecEquiv_tmul, bigSectionsAlgSpecEquiv_tmul,
      map_smulₛₗ]
    have h1 := appTop_algSpec_map φ a
    have h2 : bigSectionsRestrict F ((algSpec R).map φ.op)
        (bigSectionsRestrict F (toBigTop ((algSpec R).obj (op A))) (bigTopModuleEquiv F m)) =
        bigSectionsRestrict F (toBigTop ((algSpec R).obj (op A'))) (bigTopModuleEquiv F m) := by
      rw [← bigSectionsRestrict_comp, algSpec_map_comp_toBigTop]
    rw [h1]
    exact congrArg ((algSpecΓIso A').inv (φ a) • ·) h2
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
