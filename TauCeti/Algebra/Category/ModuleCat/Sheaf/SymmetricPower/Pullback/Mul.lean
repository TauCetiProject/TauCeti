/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections

/-!
# The symmetric-power pullback comparison is multiplicative

Let `F : C ⥤ D` be a continuous functor between small sites, `S` and `R` sheaves of commutative
rings, and `φ : S ⟶ F_* R`. The comparisons `Symⁿ (φ_* M) ⟶ φ_* (Symⁿ M)` of
`SheafOfModules.pushforwardSymmetricPowerComparison` carry the multiplication of the symmetric
powers of `φ_* M` to the pushforward of the multiplication of those of `M`, through the tensor
map of the lax monoidal pushforward (`SheafOfModules.pushforwardSymmetricPowerComparison_mul`).
So they assemble into a morphism of graded algebras `Sym (φ_* M) ⟶ φ_* (Sym M)`.

Taking mates, the same holds for the comparisons `G (Symⁿ M) ⟶ Symⁿ (G M)` of a left adjoint `G`
of pushforward, such as the pullback of sheaves of modules along a morphism of ringed spaces:
`G` sends `m₁ ⋯ mᵢ · m'₁ ⋯ m'ⱼ` to the product of the images of `m₁ ⋯ mᵢ` and `m'₁ ⋯ m'ⱼ`.
For an oplax monoidal `G` compatible with the adjunction this is
`SheafOfModules.map_symmetricPowerMul_comp_pullbackSymmetricPowerComparison_app`, through the
oplax tensor comparison `G (A ⊗ B) ⟶ G A ⊗ G B`. When `G` is strong monoidal, as pullback along a
morphism of ringed spaces is (`SheafOfModules.pullbackBraided`), it reads through the tensor map
`G A ⊗ G B ⟶ G (A ⊗ B)` of the monoidal structure
(`SheafOfModules.μ_comp_map_symmetricPowerMul_comp_pullbackSymmetricPowerComparison_app`).

The pushforward statement is checked on sectionwise symmetric tensors: the sheaf comparison is the
sheafification of the sectionwise one (`TauCeti.SheafOfModules.symmetricPowerLift`), which is
computed by a ring homomorphism of symmetric algebras
(`TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison_mul`), and sheafifying sectionwise
maps preserves compatibility with the multiplications
(`TauCeti.SheafOfModules.symmetricPowerLift_mul`).

## Main declarations

* `SheafOfModules.pushforwardSymmetricPowerComparison_mul`: the pushforward comparisons are
  compatible with the multiplications;
* `SheafOfModules.map_symmetricPowerMul_comp_pullbackSymmetricPowerComparison_app`: so are the
  pullback comparisons, through the oplax tensor comparison of the left adjoint;
* `SheafOfModules.μ_comp_map_symmetricPowerMul_comp_pullbackSymmetricPowerComparison_app`: the
  same, through the tensor map of a strong monoidal left adjoint.

## References

* [The Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (commRingCatHom presheafPushforward ringCatSheaf)

namespace SheafOfModules

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {F : C ⥤ D} [F.IsContinuous J K] {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
  (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))

/-- The sectionwise map whose sheafification is the pushforward comparison: the sectionwise
comparison followed by the pushforward of the sheafification map of `Symⁿ M`. -/
private def pushforwardSymmetricPowerPresheafMap (n : ℕ)
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (PresheafOfModulesOfCommRing.symmetricPower n).obj ((pushforward φ).obj M).val ⟶
      ((pushforward φ).obj ((symmetricPower R n).obj M)).val :=
  (TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison (commRingCatHom φ) n).app M.val ≫
    (presheafPushforward φ).map (symmetricPowerUnit n M)

/-- The pushforward comparison is the sheafification of its sectionwise map. -/
private theorem pushforwardSymmetricPowerComparison_app_eq_symmetricPowerLift (n : ℕ)
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (pushforwardSymmetricPowerComparison φ n).app M =
      TauCeti.SheafOfModules.symmetricPowerLift (pushforwardSymmetricPowerPresheafMap φ n M) := by
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction S
  have key : adj.unit.app _ ≫ (forget (ringCatSheaf S)).map
      ((symmetricPowerIso n ((pushforward φ).obj M)).inv ≫
        (pushforwardSymmetricPowerComparison φ n).app M) =
      pushforwardSymmetricPowerPresheafMap φ n M := by
    rw [pushforwardSymmetricPowerPresheafMap, symmetricPowerUnit_def,
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app,
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
    exact unit_comp_forget_map_pushforwardSymmetricPowerComparison_app φ n M
  -- Write the comparison as the transpose of its own transpose along sheafification.
  have h := adj.homEquiv_counit _ _ (adj.homEquiv _ _
    ((symmetricPowerIso n ((pushforward φ).obj M)).inv ≫
      (pushforwardSymmetricPowerComparison φ n).app M))
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_unit, key] at h
  rw [TauCeti.SheafOfModules.symmetricPowerLift_def, ← Iso.inv_comp_eq,
    ← TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
  exact h

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The sectionwise pushforward comparisons are compatible with the multiplications, through the
tensor map of the pushforward of underlying presheaves of modules. This is
`TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison_mul`, whose tensor map is that of
the pushforward along `commRingCatHom φ`; the two tensor maps agree on pure tensors. -/
private theorem presheafPushforwardSymmetricPowerComparison_mul
    (M : SheafOfModules.{u} (ringCatSheaf R)) (i j : ℕ) :
    ((TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison (commRingCatHom φ) i).app
        M.val ⊗ₘ
      (TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison (commRingCatHom φ) j).app
        M.val) ≫
      Functor.LaxMonoidal.μ (presheafPushforward φ)
          ((PresheafOfModulesOfCommRing.symmetricPower i).obj M.val)
          ((PresheafOfModulesOfCommRing.symmetricPower j).obj M.val) ≫
        (presheafPushforward φ).map (PresheafOfModulesOfCommRing.symmetricPowerMul M.val i j) =
    PresheafOfModulesOfCommRing.symmetricPowerMul ((pushforward φ).obj M).val i j ≫
      (TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison (commRingCatHom φ)
        (i + j)).app M.val := by
  ext1 U
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
  have h := congrArg (fun f ↦ (PresheafOfModules.Hom.app f U).hom (x ⊗ₜ y))
    (TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison_mul (commRingCatHom φ)
      M.val i j)
  refine Eq.trans ?_ h
  -- Composites evaluate sectionwise by definition; on both sides it remains to apply a tensor
  -- map of a pushforward to the same pure tensor.
  change (PresheafOfModulesOfCommRing.symmetricPowerMul M.val i j).app
      (F.op.obj U) ((Functor.LaxMonoidal.μ (presheafPushforward φ) _ _).app' U
        (((TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison (commRingCatHom φ)
          i).app M.val).app' U x ⊗ₜ
        ((TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison (commRingCatHom φ)
          j).app M.val).app' U y)) =
    (PresheafOfModulesOfCommRing.symmetricPowerMul M.val i j).app
      (F.op.obj U) ((Functor.LaxMonoidal.μ
        (PresheafOfModulesOfCommRing.pushforward (commRingCatHom φ)) _ _).app' U
        (((TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison (commRingCatHom φ)
          i).app M.val).app' U x ⊗ₜ
        ((TauCeti.PresheafOfModules.pushforwardSymmetricPowerComparison (commRingCatHom φ)
          j).app M.val).app' U y))
  -- The two pushforwards are written over different presentations of the coefficient rings, so
  -- their section formulas only match the goal up to unfolding.
  erw [presheafPushforward_μ_app_tmul, TauCeti.PresheafOfModules.pushforward_μ_app_tmul]
  rfl

/-- The sectionwise maps of the pushforward comparisons are compatible with the multiplications. -/
private theorem pushforwardSymmetricPowerPresheafMap_mul
    (M : SheafOfModules.{u} (ringCatSheaf R)) (i j : ℕ) :
    (pushforwardSymmetricPowerPresheafMap φ i M ⊗ₘ pushforwardSymmetricPowerPresheafMap φ j M) ≫
      Functor.LaxMonoidal.μ (forget (ringCatSheaf S))
          ((pushforward φ).obj ((symmetricPower R i).obj M))
          ((pushforward φ).obj ((symmetricPower R j).obj M)) ≫
        (Functor.LaxMonoidal.μ (pushforward φ) ((symmetricPower R i).obj M)
            ((symmetricPower R j).obj M) ≫
          (pushforward φ).map (symmetricPowerMul M i j)).val =
    PresheafOfModulesOfCommRing.symmetricPowerMul ((pushforward φ).obj M).val i j ≫
      pushforwardSymmetricPowerPresheafMap φ (i + j) M := by
  rw [SheafOfModules.comp_val]
  have h₁ := forget_μ_comp_map_pushforward_μ_assoc φ ((symmetricPower R i).obj M)
    ((symmetricPower R j).obj M) ((pushforward φ).map (symmetricPowerMul M i j)).val
  have h₂ := Functor.LaxMonoidal.μ_natural (presheafPushforward φ) (symmetricPowerUnit i M)
    (symmetricPowerUnit j M)
  have h₃ : (presheafPushforward φ).map (symmetricPowerUnit i M ⊗ₘ symmetricPowerUnit j M) ≫
      (presheafPushforward φ).map (Functor.LaxMonoidal.μ (forget (ringCatSheaf R))
        ((symmetricPower R i).obj M) ((symmetricPower R j).obj M)) ≫
        ((pushforward φ).map (symmetricPowerMul M i j)).val =
      (presheafPushforward φ).map (PresheafOfModulesOfCommRing.symmetricPowerMul M.val i j) ≫
        (presheafPushforward φ).map (symmetricPowerUnit (i + j) M) := by
    rw [← Functor.map_comp, ← symmetricPowerUnit_mul, Functor.map_comp]
    exact congrArg (_ ≫ ·) ((presheafPushforward φ).map_comp _ _).symm
  -- The presheaves of modules over `S.obj` and over `(ringCatSheaf S).obj`, and the underlying
  -- presheaf `A.val` and `(forget _).obj A` of a sheaf, agree only up to unfolding, so these
  -- rewrites need `erw`.
  erw [h₁]
  simp only [pushforwardSymmetricPowerPresheafMap]
  erw [Category.assoc, ← tensorHom_comp_tensorHom_assoc, reassoc_of% h₂, h₃]
  exact (reassoc_of% presheafPushforwardSymmetricPowerComparison_mul φ M i j)
    ((presheafPushforward φ).map (symmetricPowerUnit (i + j) M))

/-- **The pushforward comparison is multiplicative.** The comparisons
`Symⁿ (φ_* M) ⟶ φ_* (Symⁿ M)` carry the multiplication of symmetric powers of `φ_* M` to the
pushforward of the multiplication of symmetric powers of `M`, through the tensor map of the lax
monoidal pushforward. -/
@[reassoc]
theorem pushforwardSymmetricPowerComparison_mul (M : SheafOfModules.{u} (ringCatSheaf R))
    (i j : ℕ) :
    ((pushforwardSymmetricPowerComparison φ i).app M ⊗ₘ
        (pushforwardSymmetricPowerComparison φ j).app M) ≫
      Functor.LaxMonoidal.μ (pushforward φ) ((symmetricPower R i).obj M)
          ((symmetricPower R j).obj M) ≫
        (pushforward φ).map (symmetricPowerMul M i j) =
    symmetricPowerMul ((pushforward φ).obj M) i j ≫
      (pushforwardSymmetricPowerComparison φ (i + j)).app M := by
  simp only [pushforwardSymmetricPowerComparison_app_eq_symmetricPowerLift]
  exact TauCeti.SheafOfModules.symmetricPowerLift_mul
    (B := fun n ↦ (pushforward φ).obj ((symmetricPower R n).obj M))
    (fun n ↦ pushforwardSymmetricPowerPresheafMap φ n M)
    (fun i j ↦ Functor.LaxMonoidal.μ (pushforward φ) ((symmetricPower R i).obj M)
      ((symmetricPower R j).obj M) ≫ (pushforward φ).map (symmetricPowerMul M i j))
    (pushforwardSymmetricPowerPresheafMap_mul φ M) i j

variable {φ} {G : SheafOfModules.{u} (ringCatSheaf S) ⥤ SheafOfModules.{u} (ringCatSheaf R)}
  (adj : G ⊣ pushforward φ)

/-- **The pullback comparison is multiplicative.** For a left adjoint `G` of pushforward that is
oplax monoidal compatibly with the adjunction, such as the pullback of sheaves of modules, the
comparisons `G (Symⁿ M) ⟶ Symⁿ (G M)` carry `G` of the multiplication of symmetric powers of `M`
to the multiplication of symmetric powers of `G M`, through the oplax tensor comparison
`G (Symⁱ M ⊗ Symʲ M) ⟶ G (Symⁱ M) ⊗ G (Symʲ M)`. -/
@[reassoc]
theorem map_symmetricPowerMul_comp_pullbackSymmetricPowerComparison_app [G.OplaxMonoidal]
    [adj.IsMonoidal] (M : SheafOfModules.{u} (ringCatSheaf S)) (i j : ℕ) :
    G.map (symmetricPowerMul M i j) ≫ (pullbackSymmetricPowerComparison adj (i + j)).app M =
      Functor.OplaxMonoidal.δ G ((symmetricPower S i).obj M) ((symmetricPower S j).obj M) ≫
        ((pullbackSymmetricPowerComparison adj i).app M ⊗ₘ
          (pullbackSymmetricPowerComparison adj j).app M) ≫
          symmetricPowerMul (G.obj M) i j := by
  -- Compare the transposes along the adjunction; the unit turns both sides into the pushforward
  -- comparisons, where `pushforwardSymmetricPowerComparison_mul` applies.
  apply (adj.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Adjunction.unit_naturality_assoc,
    unit_comp_pushforward_pullbackSymmetricPowerComparison]
  rw [Adjunction.unit_app_tensor_comp_map_δ_assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, unit_comp_pushforward_pullbackSymmetricPowerComparison,
    unit_comp_pushforward_pullbackSymmetricPowerComparison, ← tensorHom_comp_tensorHom_assoc]
  simp only [Functor.comp_obj]
  rw [pushforwardSymmetricPowerComparison_mul, symmetricPowerMul_naturality_assoc]
  -- The remaining sides differ only in writing `M` as `(𝟭 _).obj M`.
  rfl

/-- For a strong monoidal left adjoint `G` of pushforward compatible with the adjunction, such as
the pullback of sheaves of modules along a morphism of ringed spaces
(`SheafOfModules.pullbackBraided`), the comparisons `G (Symⁿ M) ⟶ Symⁿ (G M)` carry the
multiplication of symmetric powers of `M`, read through the tensor map
`G (Symⁱ M) ⊗ G (Symʲ M) ⟶ G (Symⁱ M ⊗ Symʲ M)`, to the multiplication of symmetric powers of
`G M`. -/
@[reassoc]
theorem μ_comp_map_symmetricPowerMul_comp_pullbackSymmetricPowerComparison_app [G.Monoidal]
    [adj.IsMonoidal] (M : SheafOfModules.{u} (ringCatSheaf S)) (i j : ℕ) :
    Functor.LaxMonoidal.μ G ((symmetricPower S i).obj M) ((symmetricPower S j).obj M) ≫
        G.map (symmetricPowerMul M i j) ≫ (pullbackSymmetricPowerComparison adj (i + j)).app M =
      ((pullbackSymmetricPowerComparison adj i).app M ⊗ₘ
          (pullbackSymmetricPowerComparison adj j).app M) ≫
        symmetricPowerMul (G.obj M) i j := by
  rw [map_symmetricPowerMul_comp_pullbackSymmetricPowerComparison_app,
    Functor.Monoidal.μ_δ_assoc]

end

end SheafOfModules
