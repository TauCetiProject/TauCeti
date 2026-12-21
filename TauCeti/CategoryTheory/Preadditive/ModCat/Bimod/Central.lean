/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.OfInt
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.EilenbergWatts
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear

/-!
# `R`-central bimodules among all bimodules

Let `C` and `D` be linear categories over a commutative semiring `R`. An `R`-central
`(D, C)`-bimodule (`TauCeti.ModCat.LinearBimod R D C`) is a module over the tensor product of `D`
and `Cᵒᵖ` over `R`, while a `(D, C)`-bimodule (`TauCeti.ModCat.Bimod D C`) is one over their tensor
product over `ℤ`. Restricting along the comparison functor `TauCeti.LinearTensor.ofInt` forgets
that a bimodule is `R`-central (`TauCeti.ModCat.LinearBimod.toBimod`). This functor is fully
faithful, and its essential image consists of the bimodules `M` that are *`R`-central*
(`TauCeti.ModCat.Bimod.IsCentral`): each scalar `r` acts on every value `M(d, c)` in the same way
through `r • 𝟙 d` and through `r • 𝟙 c`. A central bimodule descends to an `R`-central bimodule
(`TauCeti.ModCat.Bimod.IsCentral.lift`), and the tensor product of central bimodules is central
(`TauCeti.ModCat.Bimod.IsCentral.tensor`), since a scalar may be moved across the tensor sign. The
regular bimodule `C(-, -)` underlies the regular `R`-central bimodule
(`TauCeti.ModCat.LinearBimod.toBimodLinearRegularBimodIso`).

When `R` is a ring, tensoring with a central bimodule is an `R`-linear functor
`ModCat C ⥤ ModCat D`, and the Eilenberg–Watts bimodule `(d, c) ↦ E(Hom(-, c))(d)` of an `R`-linear
functor `E` is central. These are the two ingredients of the `R`-linear Morita theorem in terms of
invertible `R`-central bimodules.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §11, pp. 50–52: for
  `K`-categories, the functors of interest are the `K`-functors, on which the two `K`-structures
  of a functor category coincide; the tensor product over a `K`-category moves a scalar from one
  factor to the other and is a `K`-functor in each variable, and the natural equivalences of §6
  remain valid with the tensor product over `ℤ` replaced by the tensor product over `K`.
-/

public section

noncomputable section

open CategoryTheory Opposite
open CategoryTheory.AdditiveFunctor (smulEnd)

namespace TauCeti.ModCat

universe w u₁ u₂ u₃ v₁ v₂ v₃

section Semiring

variable {R : Type*} [CommSemiring R]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear R D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear R C]

namespace LinearBimod

/-- An `R`-central bimodule as a bimodule over the underlying preadditive categories: its
restriction along the comparison functor from the tensor product over `ℤ`. -/
-- Expose the construction so that the values of the bimodule are those of the `R`-central one.
@[expose]
def toBimod : LinearBimod.{w} R D C ⥤ Bimod.{w} D C :=
  restrict (LinearTensor.ofInt R D Cᵒᵖ)

@[simp]
theorem toBimod_eval (M : LinearBimod.{w} R D C) (d : D) (c : C) :
    (toBimod.obj M).eval d c = M.eval d c :=
  rfl

/-- A pure tensor acts on the underlying bimodule as on the `R`-central one. -/
@[simp]
theorem toBimod_obj_map_tmul (M : LinearBimod.{w} R D C) {d d' : D} {c c' : Cᵒᵖ} (f : d ⟶ d')
    (g : c ⟶ c') :
    (toBimod.obj M).obj.map (LinearTensor.tmul f g).op = M.obj.map (LinearTensor.tmul f g).op :=
  congrArg (fun t ↦ M.obj.map (Quiver.Hom.op t)) (LinearTensor.ofInt_map_tmul f g)

/-- A morphism of the tensor product over `ℤ` acts on the underlying bimodule through its image
in the tensor product over `R`. -/
theorem toBimod_obj_map (M : LinearBimod.{w} R D C) {P Q : (LinearTensor ℤ D Cᵒᵖ)ᵒᵖ}
    (t : P ⟶ Q) :
    (toBimod.obj M).obj.map t = M.obj.map ((LinearTensor.ofInt R D Cᵒᵖ).map t.unop).op :=
  rfl

@[simp]
theorem toBimod_map_hom_app {M N : LinearBimod.{w} R D C} (f : M ⟶ N)
    (P : (LinearTensor ℤ D Cᵒᵖ)ᵒᵖ) :
    (toBimod.map f).hom.app P = f.hom.app (op ⟨P.unop.fst, P.unop.snd⟩) :=
  rfl

instance : (toBimod : LinearBimod.{w} R D C ⥤ Bimod.{w} D C).Additive := by
  unfold toBimod
  infer_instance

instance : (toBimod : LinearBimod.{w} R D C ⥤ Bimod.{w} D C).Faithful where
  map_injective {M N} f g h := by
    ext P : 3
    exact NatTrans.congr_app (congrArg (fun f ↦ f.hom) h) (op ⟨P.unop.fst, P.unop.snd⟩)

/-- A morphism of underlying bimodules is natural for every morphism of the tensor product over
`R`, since each of these comes from the tensor product over `ℤ`. -/
instance : (toBimod : LinearBimod.{w} R D C ⥤ Bimod.{w} D C).Full where
  map_surjective {M N} φ := by
    refine ⟨ObjectProperty.homMk
      { app P := φ.hom.app (op ⟨P.unop.fst, P.unop.snd⟩)
        naturality P Q t := ?_ }, rfl⟩
    obtain ⟨⟨d, c⟩⟩ := P
    obtain ⟨⟨d', c'⟩⟩ := Q
    obtain ⟨u, hu⟩ := LinearTensor.exists_ofInt_map_eq t.unop
    have h := φ.hom.naturality u.op
    -- The underlying bimodules act through the image of `u` under `ofInt`, which is `t`.
    rw [toBimod_obj_map, toBimod_obj_map, Quiver.Hom.unop_op, hu] at h
    exact h

variable (R C) in
/-- The regular bimodule `C(-, -)` underlies the regular `R`-central bimodule, with identity
components. -/
def toBimodLinearRegularBimodIso :
    toBimod.{v₂}.obj (linearRegularBimod R C) ≅ regularBimod C :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {P Q} t ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    obtain ⟨⟨X, Y⟩⟩ := P
    obtain ⟨⟨X', Y'⟩⟩ := Q
    obtain ⟨u, rfl⟩ : ∃ u, u.op = t := ⟨t.unop, rfl⟩
    rw [toBimod_obj_map, Quiver.Hom.unop_op]
    ext h
    induction u using LinearTensor.hom_induction_on with
    | tmul f g =>
      obtain ⟨g⟩ := g
      rw [LinearTensor.ofInt_map_tmul]
      -- Over `R` and over `ℤ`, a pure tensor acts on `h` by `h ↦ f ≫ h ≫ g`.
      exact (linearRegularBimod_obj_map_tmul_apply R C f g h).trans
        (linearRegularBimod_obj_map_tmul_apply ℤ C f g h).symm
    | add u u' hu hu' =>
      simp only [Functor.map_add, op_add, AddCommGrpCat.hom_add_apply, hu, hu']
      -- The remaining sum is taken in the Hom group of the stated value of `toBimod`.
      exact (AddCommGrpCat.hom_add_apply _ _ h).symm)

@[simp]
theorem toBimodLinearRegularBimodIso_hom_hom_app (P : (LinearTensor ℤ C Cᵒᵖ)ᵒᵖ) :
    (toBimodLinearRegularBimodIso R C).hom.hom.app P = 𝟙 _ :=
  (rfl)

@[simp]
theorem toBimodLinearRegularBimodIso_inv_hom_app (P : (LinearTensor ℤ C Cᵒᵖ)ᵒᵖ) :
    (toBimodLinearRegularBimodIso R C).inv.hom.app P = 𝟙 _ :=
  (rfl)

end LinearBimod

namespace Bimod

variable (R) in
/-- A `(D, C)`-bimodule over `R`-linear categories is **`R`-central** when each scalar `r` acts on
every value `M(d, c)` in the same way through `r • 𝟙 d` and through `r • 𝟙 c`. -/
def IsCentral (M : Bimod.{w} D C) : Prop :=
  ∀ (d : D) (c : C) (r : R),
    (M.sliceLeft c).obj.map (r • 𝟙 (op d)) = (M.sliceRight d).obj.map (r • 𝟙 (op (op c)))

/-- A bimodule is `R`-central exactly when, for every scalar `r`, the tensors `(r • 𝟙 d) ⊗ 𝟙 c` and
`𝟙 d ⊗ (r • 𝟙 c)` act on it in the same way. -/
theorem isCentral_iff_obj_map_tmul {M : Bimod.{w} D C} :
    M.IsCentral R ↔ ∀ (d : D) (c : Cᵒᵖ) (r : R),
      M.obj.map (LinearTensor.tmul (r • 𝟙 d) (𝟙 c)).op =
        M.obj.map (LinearTensor.tmul (𝟙 d) (r • 𝟙 c)).op := by
  simp only [IsCentral, LinearBimod.sliceLeft_obj_map, LinearBimod.sliceRight_obj_map,
    Linear.unop_smul, unop_id]
  exact ⟨fun h d ⟨c⟩ r ↦ h d c r, fun h d c r ↦ h d (op c) r⟩

/-- The underlying bimodule of an `R`-central bimodule is `R`-central. -/
theorem isCentral_toBimod (M : LinearBimod.{w} R D C) : (LinearBimod.toBimod.obj M).IsCentral R :=
  isCentral_iff_obj_map_tmul.2 fun d c r ↦ by
    have h := LinearBimod.sliceLeft_obj_map_smul_id_eq_sliceRight_obj_map_smul_id M d c.unop r
    simp only [LinearBimod.sliceLeft_obj_map, LinearBimod.sliceRight_obj_map, Linear.unop_smul,
      unop_id, op_unop] at h
    rw [LinearBimod.toBimod_obj_map_tmul, LinearBimod.toBimod_obj_map_tmul]
    -- Both sides are now the same maps; only the stated value objects differ, by
    -- `LinearBimod.sliceLeft_obj_obj` and `LinearBimod.toBimod_eval`.
    exact h

/-- Being `R`-central is invariant under isomorphism of bimodules. -/
theorem IsCentral.of_iso {M M' : Bimod.{w} D C} (e : M ≅ M') (hM : M.IsCentral R) :
    M'.IsCentral R := isCentral_iff_obj_map_tmul.2 fun d c r ↦ by
  -- Conjugate the two actions on `M` by the isomorphism of underlying functors.
  let α := (ObjectProperty.ι _).mapIso e
  calc _ = α.inv.app _ ≫ M.obj.map (LinearTensor.tmul (r • 𝟙 d) (𝟙 c)).op ≫ α.hom.app _ :=
        (NatIso.naturality_1 α _).symm
    _ = α.inv.app _ ≫ M.obj.map (LinearTensor.tmul (𝟙 d) (r • 𝟙 c)).op ≫ α.hom.app _ := by
        rw [isCentral_iff_obj_map_tmul.1 hM d c r]
    _ = _ := NatIso.naturality_1 α _

/-- The `R`-central bimodule descended from a central bimodule `M`: its underlying bimodule is `M`
(`TauCeti.ModCat.Bimod.IsCentral.toBimodLiftIso`). -/
-- Expose the construction: the statements of `toBimodLiftIso_hom_hom_app` and
-- `toBimodLiftIso_inv_hom_app` need its values to be those of `M` by definition.
@[expose]
def IsCentral.lift {M : Bimod.{w} D C} (hM : M.IsCentral R) : LinearBimod.{w} R D C :=
  AdditiveFunctor.of (LinearTensor.descend M.obj.rightOp fun d c r ↦
    congrArg Quiver.Hom.op (isCentral_iff_obj_map_tmul.1 hM d c r)).leftOp

@[simp]
theorem IsCentral.lift_eval {M : Bimod.{w} D C} (hM : M.IsCentral R) (d : D) (c : C) :
    hM.lift.eval d c = M.eval d c :=
  (rfl)

/-- A morphism of the tensor product over `ℤ` acts on the descent of `M` through its image in the
tensor product over `R` as it acts on `M`. -/
@[simp]
theorem IsCentral.lift_obj_map_ofInt_map {M : Bimod.{w} D C} (hM : M.IsCentral R)
    {P Q : LinearTensor ℤ D Cᵒᵖ} (u : P ⟶ Q) :
    hM.lift.obj.map ((LinearTensor.ofInt R D Cᵒᵖ).map u).op = M.obj.map u.op := by
  have h := LinearTensor.descend_map_ofInt_map M.obj.rightOp
    (fun d c r ↦ congrArg Quiver.Hom.op (isCentral_iff_obj_map_tmul.1 hM d c r)) u
  -- `hM.lift` is the `leftOp` of the descent of `M.obj.rightOp`.
  exact congrArg Quiver.Hom.unop h

/-- A pure tensor acts on the descent of `M` as on `M`. -/
@[simp]
theorem IsCentral.lift_obj_map_tmul {M : Bimod.{w} D C} (hM : M.IsCentral R) {d d' : D}
    {c c' : Cᵒᵖ} (f : d ⟶ d') (g : c ⟶ c') :
    hM.lift.obj.map (LinearTensor.tmul f g).op = M.obj.map (LinearTensor.tmul f g).op := by
  have h := LinearTensor.descend_map_tmul (R := R) M.obj.rightOp
    (fun d c r ↦ congrArg Quiver.Hom.op (isCentral_iff_obj_map_tmul.1 hM d c r)) f g
  -- `hM.lift` is the `leftOp` of the descent of `M.obj.rightOp`.
  exact congrArg Quiver.Hom.unop h

/-- The underlying bimodule of the descent of a central bimodule `M` is `M`, with identity
components. -/
def IsCentral.toBimodLiftIso {M : Bimod.{w} D C} (hM : M.IsCentral R) :
    LinearBimod.toBimod.obj hM.lift ≅ M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦ by
    rw [LinearBimod.toBimod_obj_map, lift_obj_map_ofInt_map, Quiver.Hom.op_unop]
    -- Both components are identities.
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
theorem IsCentral.toBimodLiftIso_hom_hom_app {M : Bimod.{w} D C} (hM : M.IsCentral R)
    (P : (LinearTensor ℤ D Cᵒᵖ)ᵒᵖ) : hM.toBimodLiftIso.hom.hom.app P = 𝟙 _ :=
  (rfl)

@[simp]
theorem IsCentral.toBimodLiftIso_inv_hom_app {M : Bimod.{w} D C} (hM : M.IsCentral R)
    (P : (LinearTensor ℤ D Cᵒᵖ)ᵒᵖ) : hM.toBimodLiftIso.inv.hom.app P = 𝟙 _ :=
  (rfl)

/-- A bimodule is `R`-central exactly when it underlies an `R`-central bimodule. -/
theorem isCentral_iff_exists_toBimod_iso (M : Bimod.{w} D C) :
    M.IsCentral R ↔ ∃ N : LinearBimod.{w} R D C, Nonempty (LinearBimod.toBimod.obj N ≅ M) :=
  ⟨fun hM ↦ ⟨hM.lift, ⟨hM.toBimodLiftIso⟩⟩,
    fun ⟨N, ⟨e⟩⟩ ↦ (isCentral_toBimod N).of_iso e⟩

variable (R C) in
/-- The regular bimodule `C(-, -)` of an `R`-linear category is `R`-central. -/
theorem isCentral_regularBimod : (regularBimod C).IsCentral R :=
  (isCentral_toBimod _).of_iso (LinearBimod.toBimodLinearRegularBimodIso R C)

section Tensor

variable [EssentiallySmall.{w} C]

/-- **The tensor product of central bimodules is central**: if `M : Bimod D C` and
`N : Bimod C E` are `R`-central, so is `M ⊗_C N`. -/
theorem IsCentral.tensor {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear R E]
    {M : Bimod.{w} D C} {N : Bimod.{w} C E} (hM : M.IsCentral R) (hN : N.IsCentral R) :
    ((tensor.obj M).obj N).IsCentral R := fun d e r ↦ by
  refine tensorEval_hom_ext fun c x y ↦ ?_
  have hb := tmul_balance M N d (r • 𝟙 c) e x y
  simp only [Linear.op_smul, op_id] at hb
  refine (tensor_sliceLeft_map_tmul M N (r • 𝟙 (op d)) c e x y).trans
    (Eq.trans ?_ (tensor_sliceRight_map_tmul M N d c (r • 𝟙 e) x y).symm)
  simp only [LinearBimod.sliceLeft_obj_map, LinearBimod.sliceRight_obj_map, Linear.unop_smul,
    unop_id, Linear.op_smul, op_id, unop_op]
  rw [isCentral_iff_obj_map_tmul.1 hM d (op c) r]
  exact hb.trans (congrArg (tmul M N d c e x)
    (ConcreteCategory.congr_hom (isCentral_iff_obj_map_tmul.1 hN c (op e) r) y))

/-- Tensoring with a central bimodule commutes with the scalar endomorphisms of modules. -/
theorem IsCentral.tensorLeft_map_smulEnd {M : Bimod.{w} D C} (hM : M.IsCentral R)
    (F : ModCat.{w} C) (r : R) :
    (tensorLeft M).map (smulEnd R r F) = smulEnd R r ((tensorLeft M).obj F) := by
  ext d : 3
  refine tensorObj_hom_ext (G := M.sliceRight d.unop) (F := F) fun c m y ↦ ?_
  have h := hM d.unop c r
  simp only [op_unop] at h
  rw [AdditiveFunctor.smulEnd_hom_app]
  refine (tensorLeft_map_hom_app_tmul M (smulEnd R r F) d c m y).trans ?_
  refine Eq.trans ?_ (tensorLeft_obj_obj_map_tmul M F (r • 𝟙 d) c m y).symm
  rw [AdditiveFunctor.smulEnd_hom_app, h]
  have hb := ModCat.tmul_balance (G := M.sliceRight d.unop) (F := F) (r • 𝟙 c) m y
  simp only [Linear.op_smul, op_id] at hb
  exact hb.symm

end Tensor

end Bimod

end Semiring

section Ring

open scoped TauCeti.ModCat

variable {R : Type*} [CommRing R]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear R D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear R C]

namespace Bimod

section Tensor

variable [EssentiallySmall.{w} C]

/-- **Tensoring with a central bimodule is `R`-linear**, for the `R`-linear structures of module
categories induced by the sources. -/
theorem IsCentral.linear_tensorLeft {M : Bimod.{w} D C} (hM : M.IsCentral R) :
    (tensorLeft M).Linear R where
  map_smul {F F'} f r := by
    rw [AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd,
      AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd, Functor.map_comp,
      hM.tensorLeft_map_smulEnd]

/-- Tensoring with the underlying bimodule of an `R`-central bimodule is `R`-linear. -/
instance (M : LinearBimod.{w} R D C) : (tensorLeft (LinearBimod.toBimod.obj M)).Linear R :=
  (isCentral_toBimod M).linear_tensorLeft

end Tensor

/-- **The Eilenberg–Watts bimodule of an `R`-linear functor is `R`-central**: for an `R`-linear
functor `E : ModCat C ⥤ ModCat D`, the bimodule `(d, c) ↦ E(Hom(-, c))(d)` is `R`-central. -/
theorem isCentral_eilenbergWatts (E : ModCat.{v₂} C ⥤ ModCat.{v₂} D) [E.Additive]
    [E.Linear R] : (eilenbergWatts E).IsCentral R := fun d c r ↦ by
  rw [ofLeftSlices_sliceLeft_obj_map, ofLeftSlices_sliceRight_obj_map]
  simp only [Linear.unop_smul, unop_id, Functor.comp_map, Functor.map_smul,
    AdditiveFunctor.sourceLinear_smul_hom_app]
  rw [(ModCat.yoneda C).map_id, E.map_id]
  exact (Category.id_comp _).symm

end Bimod

end Ring

end TauCeti.ModCat
