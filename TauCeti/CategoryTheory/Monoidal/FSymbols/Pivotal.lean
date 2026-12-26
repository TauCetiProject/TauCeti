/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.DoubleDual
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.MonoidalAut
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Rigid
public import TauCeti.CategoryTheory.Linear.NatIsoSplitSimple
public import TauCeti.CategoryTheory.Monoidal.NatIsoSplitSimple
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Torsor
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleMate
import TauCeti.CategoryTheory.Linear.Automorphism
import TauCeti.CategoryTheory.Monoidal.Rigid.Linear
import TauCeti.CategoryTheory.Preadditive.IdentityDecomposition

/-!
# Pivotal structures in terms of F-symbols

Let `C` be a rigid monoidal `R`-linear category with a split simple family `S` and a fusion basis
`φ`, let `P` be its F-symbols, and let `a ↦ ā` be an involution of the labels that gives duals
(`TauCeti.FSymbols.IsDuality`). The standard pairings give an isomorphism `S a ≅ (S a)ᘁᘁ`
(`TauCeti.FSymbols.IsDuality.doubleDualIso`), so a natural isomorphism `𝟭 C ≅ (-)ᘁᘁ` is the same as
a family of units `t : ι → Rˣ`. It is monoidal if and only if

`t_a t_b • D^{ab}_c = t_c • 1` whenever `N_{ab}^c ≠ 0`,

where `D^{ab}_c` is the matrix `TauCeti.FSymbols.IsDuality.doubleDual` of the double dual on
`S a ⊗ S b ⟶ S c`. So the pivotal structures of `C` correspond to the solutions `t` of these
equations. For the model of F-symbols, a monoidal automorphism of the identity functor with scalars
`η` acts on them by `t ↦ η t`.

## Main definitions

* `TauCeti.FSymbols.IsDuality.doubleDualIso`: the isomorphism `S a ≅ (S a)ᘁᘁ`, the double right
  mate of the identity for the standard pairings.
* `TauCeti.FSymbols.IsDuality.IsPivotalScalar`: the equations above.
* `TauCeti.FSymbols.IsDuality.pivotalEquiv`: the bijection between pivotal structures and
  solutions `t`.
* `TauCeti.FSymbols.IsDuality.modelPivotalEquiv`: the same for the model of F-symbols.

## Main results

* `TauCeti.FSymbols.IsDuality.isMonoidal_iff`: the criterion for monoidality.
* `TauCeti.FSymbols.IsDuality.IsPivotalScalar.apply_unit` and
  `TauCeti.FSymbols.IsDuality.IsPivotalScalar.mul_apply_bar`: `t_u = 1` and `t_a t_ā = 1`.
* `TauCeti.FSymbols.IsDuality.doubleDualIso_standardFusionBasis_hom`: for the model, the isomorphism
  `S a ≅ (S a)ᘁᘁ` is the identification of `S a` with its double dual object.
* `TauCeti.FSymbols.IsDuality.modelPivotalEquiv_smul`: the action of the monoidal automorphisms of
  the identity functor.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 4.7.7,
  p. 74, for pivotal structures.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ExactPairing _root_.Module

universe w v u u'

namespace TauCeti

namespace FSymbols.IsDuality

section CommSemiring

variable {R : Type w} [CommSemiring R] {ι : Type u'} [Fintype ι] [DecidableEq ι]
  {N : FusionRules ι} {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)

/-- The equations on a family `t` of units for the natural isomorphism `𝟭 ≅ (-)ᘁᘁ` with scalars `t`
to be monoidal: `t_a t_b • D^{ab}_c = t_c • 1` whenever `N_{ab}^c ≠ 0`. -/
def IsPivotalScalar (t : ι → Rˣ) : Prop :=
  ∀ a b c, N.N a b c ≠ 0 → (↑(t a * t b) : R) • h.doubleDual a b c = (t c : R) • 1

theorem isPivotalScalar_iff {t : ι → Rˣ} : h.IsPivotalScalar t ↔
    ∀ a b c, N.N a b c ≠ 0 → (↑(t a * t b) : R) • h.doubleDual a b c = (t c : R) • 1 :=
  Iff.rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {S : ι → C} (φ : FusionBasis R S N) [HasFiniteBiproducts C]
variable (hS : IsSplitSimpleFamily R S) [MonoidalPreadditive C] [MonoidalLinear R C]
variable (hP : φ.fSymbols hS = P)

section RightRigidCategory

variable [RightRigidCategory C]

/-- The isomorphism of `S a` with its double right dual given by the standard pairings of `S a` with
`S ā` and of `S ā` with `S a`. -/
def doubleDualIso (a : ι) : S a ≅ ((S a)ᘁ : C)ᘁ where
  hom := doubleRightMate (h.pairing φ hS hP rfl) (h.pairing φ hS hP (h.involutive a))
    HasRightDual.exact HasRightDual.exact (𝟙 (S a))
  inv := doubleRightMate HasRightDual.exact HasRightDual.exact
    (h.pairing φ hS hP rfl) (h.pairing φ hS hP (h.involutive a)) (𝟙 (S a))
  hom_inv_id := by rw [← doubleRightMate_comp, Category.comp_id, doubleRightMate_id]
  inv_hom_id := by rw [← doubleRightMate_comp, Category.comp_id, doubleRightMate_id]

/-- The isomorphism of `S a` with its double right dual is the double right mate of the identity. -/
theorem doubleDualIso_hom (a : ι) :
    (h.doubleDualIso φ hS hP a).hom =
      doubleRightMate (h.pairing φ hS hP rfl) (h.pairing φ hS hP (h.involutive a))
        HasRightDual.exact HasRightDual.exact (𝟙 (S a)) :=
  (rfl)

/-- The inverse of the isomorphism of `S a` with its double right dual is also the double right mate
of the identity. -/
theorem doubleDualIso_inv (a : ι) :
    (h.doubleDualIso φ hS hP a).inv =
      doubleRightMate HasRightDual.exact HasRightDual.exact
        (h.pairing φ hS hP rfl) (h.pairing φ hS hP (h.involutive a)) (𝟙 (S a)) :=
  (rfl)

/-- The double dual of `φ^{ab→c}_i`, under the isomorphisms of the simple objects with their double
right duals, is given by row `i` of `D^{ab}_c`. -/
theorem doubleDualIso_tensorHom_comp_μ_comp_map (a b c : ι) (i : Fin (N.N a b c)) :
    ((h.doubleDualIso φ hS hP a).hom ⊗ₘ (h.doubleDualIso φ hS hP b).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor C) (S a) (S b) ≫
          (doubleRightDualFunctor C).map (φ.basis a b c i) =
      (∑ k, h.doubleDual a b c i k • φ.basis a b c k) ≫ (h.doubleDualIso φ hS hP c).hom := by
  -- The functor sends `X` to `Xᘁᘁ` by definition; the types of `m` and `f` spell this out.
  refine (congrArg₂ (fun (m : ((S a)ᘁ : C)ᘁ ⊗ ((S b)ᘁ : C)ᘁ ⟶ ((S a ⊗ S b)ᘁ : C)ᘁ)
      (f : ((S a ⊗ S b)ᘁ : C)ᘁ ⟶ ((S c)ᘁ : C)ᘁ) ↦
    ((h.doubleDualIso φ hS hP a).hom ⊗ₘ (h.doubleDualIso φ hS hP b).hom) ≫ m ≫ f)
      (doubleRightDualFunctor_μ_eq_doubleRightMate _ _)
        (doubleRightDualFunctor_map_eq_doubleRightMate _)).trans ?_
  rw [← doubleRightMate_comp, Category.id_comp, ← h.rightMate_rightMate_basis φ hS hP rfl
    (h.involutive a) rfl (h.involutive b) rfl (h.involutive c), ← doubleRightMate_eq]
  refine (congrArg (· ≫ _) (doubleRightMate_tensorHom ..).symm).trans ?_
  refine (doubleRightMate_comp ..).symm.trans ?_
  refine Eq.trans ?_ (doubleRightMate_comp ..)
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The tensor condition at `S a` and `S b`, for morphisms `u a : S a ⟶ (S a)ᘁᘁ` with scalars
`t`. -/
private theorem eq_tensorHom_comp_μ_iff {t : ι → Rˣ} {u : ∀ a, S a ⟶ ((S a)ᘁ : C)ᘁ}
    (hu : ∀ a, u a = (t a : R) • (h.doubleDualIso φ hS hP a).hom) (a b : ι)
    {w : S a ⊗ S b ⟶ ((S a ⊗ S b)ᘁ : C)ᘁ}
    (hw : ∀ c (f : S a ⊗ S b ⟶ S c), f ≫ u c = w ≫ fᘁᘁ) :
    w = (u a ⊗ₘ u b) ≫ Functor.LaxMonoidal.μ (doubleRightDualFunctor C) (S a) (S b) ↔
      ∀ c, N.N a b c ≠ 0 → (↑(t a * t b) : R) • h.doubleDual a b c = (t c : R) • 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ((S a)ᘁ : C)ᘁ ⊗ ((S b)ᘁ : C)ᘁ ⟶ ((S a ⊗ S b)ᘁ : C)ᘁ,
      m = Functor.LaxMonoidal.μ (doubleRightDualFunctor C) (S a) (S b) := ⟨_, rfl⟩
  have hl (c : ι) (i : Fin (N.N a b c)) : ((u a ⊗ₘ u b) ≫ m) ≫ (φ.basis a b c i)ᘁᘁ =
      (∑ k, ((↑(t a * t b) : R) • h.doubleDual a b c) i k • φ.basis a b c k) ≫
        (h.doubleDualIso φ hS hP c).hom := by
    have hab : (u a ⊗ₘ u b) = (↑(t a * t b) : R) •
        ((h.doubleDualIso φ hS hP a).hom ⊗ₘ (h.doubleDualIso φ hS hP b).hom) := by
      rw [hu, hu, tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
        Units.val_mul]
    have hD : ((h.doubleDualIso φ hS hP a).hom ⊗ₘ (h.doubleDualIso φ hS hP b).hom) ≫ m ≫
        (φ.basis a b c i)ᘁᘁ = (∑ k, h.doubleDual a b c i k • φ.basis a b c k) ≫
          (h.doubleDualIso φ hS hP c).hom := by
      rw [hm]
      exact h.doubleDualIso_tensorHom_comp_μ_comp_map φ hS hP a b c i
    rw [Category.assoc, hab, Linear.smul_comp, hD, ← Linear.smul_comp, Finset.smul_sum]
    simp only [Matrix.smul_apply, smul_eq_mul, smul_smul]
  have hr (c : ι) (i : Fin (N.N a b c)) : w ≫ (φ.basis a b c i)ᘁᘁ =
      (∑ k, ((t c : R) • (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)) i k •
        φ.basis a b c k) ≫ (h.doubleDualIso φ hS hP c).hom := by
    rw [← hw, hu]
    simp [Matrix.one_apply, Linear.smul_comp, Linear.comp_smul]
  rw [← hm]
  constructor
  · intro hwm c _
    refine Matrix.ext fun i k ↦ ?_
    have e := (cancel_mono _).1 ((hl c i).symm.trans ((congrArg (· ≫ _) hwm.symm).trans (hr c i)))
    simpa only [Basis.repr_sum_self] using congrArg (fun f ↦ (φ.basis a b c).repr f k) e
  · intro hD
    obtain ⟨K, _, k, p, q, hpq⟩ := hS.exists_sum_comp_eq_id (S a ⊗ S b)
    refine (doubleRightDualFunctor C).hom_ext_of_sum_comp_eq_id' hpq fun n ↦ ?_
    generalize p n = f
    generalize k n = c at f
    have hf : w ≫ fᘁᘁ = ((u a ⊗ₘ u b) ≫ m) ≫ fᘁᘁ := by
      rw [← (φ.basis a b c).sum_repr f]
      simp only [rightAdjointMate_sum, rightAdjointMate_smul, Preadditive.comp_sum,
        Linear.comp_smul]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·) ?_
      rw [hr, hl, hD c (Fin.pos i).ne']
    -- The double right dual functor sends `f` to `fᘁᘁ` by definition.
    exact hf

/-- **The criterion for a pivotal structure.** Let `j` be a natural isomorphism from the identity to
the double right dual functor whose component at `S a` is `t_a` times
`TauCeti.FSymbols.IsDuality.doubleDualIso`. Then `j` is monoidal if and only if
`t_a t_b • D^{ab}_c = t_c • 1` whenever `N_{ab}^c ≠ 0`. -/
theorem isMonoidal_iff (j : 𝟭 C ≅ doubleRightDualFunctor C) (t : ι → Rˣ)
    (ht : ∀ a, j.hom.app (S a) = (t a : R) • (h.doubleDualIso φ hS hP a).hom) :
    NatTrans.IsMonoidal j.hom ↔ h.IsPivotalScalar t := by
  have key (a b : ι) := h.eq_tensorHom_comp_μ_iff φ hS hP ht a b (w := j.hom.app (S a ⊗ S b))
    fun _ f ↦ j.hom.naturality f
  -- The tensorator of the identity functor is the identity, by definition.
  refine ⟨fun hj a b ↦ (key a b).1 ?_, fun hD ↦ hS.isMonoidal_of_tensor j.hom fun a b ↦ ?_⟩
  · exact (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.tensor (τ := j.hom) (S a) (S b))
  · exact (Category.id_comp _).trans ((key a b).2 (hD a b))

end RightRigidCategory

variable [RigidCategory C]

/-- The components of a pivotal structure at the simple objects are multiples of
`TauCeti.FSymbols.IsDuality.doubleDualIso` by unique units. -/
private theorem existsUnique_pivotalIso_app_eq (Q : PivotalCategory C) (a : ι) :
    ∃! t : Rˣ, Q.pivotalIso.hom.app (S a) = (t : R) • (h.doubleDualIso φ hS hP a).hom :=
  (Q.pivotalIso.app (S a)).existsUnique_hom_eq_units_smul (hS.bijective_algebraMap a)
    (h.doubleDualIso φ hS hP a)

/-- The natural isomorphism with the components `t_a • doubleDualIso a` at the simple objects. -/
private theorem natIsoOfIso_unitsEquivAut_hom_app (t : ι → Rˣ) (a : ι) :
    (hS.natIsoOfIso (F := 𝟭 C) (G := doubleRightDualFunctor C) fun a ↦
        (Aut.unitsEquivAut (hS.bijective_algebraMap a) (t a)).asIso ≪≫
          h.doubleDualIso φ hS hP a).hom.app (S a) =
      (t a : R) • (h.doubleDualIso φ hS hP a).hom := by
  refine (hS.natIsoOfIso_hom_app _ a).trans ?_
  -- The double right dual functor sends `S a` to `(S a)ᘁᘁ` by definition.
  refine (congrArg (· ≫ (h.doubleDualIso φ hS hP a).hom)
    (Aut.unitsEquivAut_apply_asIso_hom (hS.bijective_algebraMap a) (t a))).trans ?_
  rw [Linear.smul_comp, Category.id_comp]

/-- **Pivotal structures in terms of F-symbols.** The pivotal structures of a rigid category with a
fusion basis correspond to the families of units `t` with `t_a t_b • D^{ab}_c = t_c • 1` whenever
`N_{ab}^c ≠ 0`. The component at `S a` of the pivotal structure of `t` is `t_a` times
`TauCeti.FSymbols.IsDuality.doubleDualIso`
(`TauCeti.FSymbols.IsDuality.pivotalIsoApp_hom_eq_smul`). -/
def pivotalEquiv : PivotalCategory C ≃ {t : ι → Rˣ // h.IsPivotalScalar t} where
  toFun Q := ⟨fun a ↦ (h.existsUnique_pivotalIso_app_eq φ hS hP Q a).exists.choose,
    (h.isMonoidal_iff φ hS hP Q.pivotalIso _ fun a ↦
      (h.existsUnique_pivotalIso_app_eq φ hS hP Q a).exists.choose_spec).1 Q.pivotalIso_isMonoidal⟩
  invFun t :=
    { pivotalIso := hS.natIsoOfIso fun a ↦
        (Aut.unitsEquivAut (hS.bijective_algebraMap a) (t.val a)).asIso ≪≫ h.doubleDualIso φ hS hP a
      pivotalIso_isMonoidal := (h.isMonoidal_iff φ hS hP _ t.val fun a ↦
        h.natIsoOfIso_unitsEquivAut_hom_app φ hS hP t.val a).2 t.property }
  left_inv Q := PivotalCategory.ext <| Iso.ext <| hS.natTrans_ext fun a ↦
    (h.natIsoOfIso_unitsEquivAut_hom_app φ hS hP _ a).trans
      (h.existsUnique_pivotalIso_app_eq φ hS hP Q a).exists.choose_spec.symm
  right_inv t := Subtype.ext <| funext fun a ↦
    (h.existsUnique_pivotalIso_app_eq φ hS hP _ a).unique
      (h.existsUnique_pivotalIso_app_eq φ hS hP _ a).exists.choose_spec
      (h.natIsoOfIso_unitsEquivAut_hom_app φ hS hP t.val a)

/-- The component at `S a` of a pivotal structure is `t_a` times
`TauCeti.FSymbols.IsDuality.doubleDualIso`. -/
theorem pivotalIsoApp_hom_eq_smul (Q : PivotalCategory C) (a : ι) :
    (@pivotalIsoApp C _ _ _ Q (S a)).hom =
      ((h.pivotalEquiv φ hS hP Q).val a : R) • (h.doubleDualIso φ hS hP a).hom :=
  (@pivotalIso_hom_app C _ _ _ Q (S a)).symm.trans
    (h.existsUnique_pivotalIso_app_eq φ hS hP Q a).exists.choose_spec

/-- The component at `S a` of the pivotal structure with the scalars `t` is `t_a` times
`TauCeti.FSymbols.IsDuality.doubleDualIso`. -/
theorem pivotalIsoApp_pivotalEquiv_symm_hom (t : {t : ι → Rˣ // h.IsPivotalScalar t}) (a : ι) :
    (@pivotalIsoApp C _ _ _ ((h.pivotalEquiv φ hS hP).symm t) (S a)).hom =
      (t.val a : R) • (h.doubleDualIso φ hS hP a).hom := by
  rw [h.pivotalIsoApp_hom_eq_smul φ hS hP, Equiv.apply_symm_apply]

/-- The scalars of a pivotal structure are determined by its components at the simple objects. -/
theorem pivotalEquiv_apply_eq (Q : PivotalCategory C) (a : ι) {t : Rˣ}
    (ht : (@pivotalIsoApp C _ _ _ Q (S a)).hom = (t : R) • (h.doubleDualIso φ hS hP a).hom) :
    (h.pivotalEquiv φ hS hP Q).val a = t :=
  (h.existsUnique_pivotalIso_app_eq φ hS hP Q a).unique
    (h.existsUnique_pivotalIso_app_eq φ hS hP Q a).exists.choose_spec
    ((@pivotalIso_hom_app C _ _ _ Q (S a)).trans ht)

omit [RigidCategory C] in
include φ hS hP in
/-- The double dual of `φ^{aā→u}` is itself, for a category with F-symbols `P`. -/
private theorem doubleDual_bar_unit_of_fusionBasis (hu : bar N.unit = N.unit) (a : ι) :
    h.doubleDual a (bar a) N.unit = 1 := by
  refine Matrix.ext fun i k ↦ ?_
  let p := h.pairing φ hS hP (rfl : bar a = bar a)
  let p' := h.pairing φ hS hP (h.involutive a)
  let q := h.pairing φ hS hP hu
  have hi : φ.basis a (bar a) N.unit i = ε_ (S (bar a)) (S a) ≫ φ.unitIso.hom := by
    rw [h.pairing_evaluation φ hS hP (h.involutive a) i, φ.evaluation_def, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hq : ε_ (S N.unit) (S N.unit) = φ.unitIso.inv ▷ S N.unit ≫ (λ_ _).hom ≫ φ.unitIso.inv := by
    refine (h.pairing_evaluation φ hS hP hu (N.unitLeft N.unit)).trans ?_
    rw [φ.evaluation_def, φ.basis_unitLeft, Category.assoc]
  -- The unit isomorphism is compatible with the pairings, and evaluations are dual to
  -- coevaluations.
  have hunit : rightMate exactPairingUnit q φ.unitIso.hom = φ.unitIso.inv := by
    refine @rightHom_ext C _ _ _ _ _ exactPairingUnit _ _ ?_
    rw [rightMate_comp_evaluation, hq, TauCeti.ExactPairing.unit_evaluation,
      whisker_exchange_assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id,
      unitors_equal]
  have hunit' : rightMate q exactPairingUnit φ.unitIso.inv = φ.unitIso.hom := by
    refine @rightHom_ext C _ _ _ _ _ q _ _ ?_
    rw [rightMate_comp_evaluation, hq, TauCeti.ExactPairing.unit_evaluation,
      ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      ← unitors_equal, leftUnitor_naturality]
  have hε : rightMate (@tensor C _ _ _ _ _ _ p p') exactPairingUnit (ε_ (S (bar a)) (S a)) =
      η_ (S a) (S (bar a)) := rightMate_evaluation p' p
  have hη : rightMate exactPairingUnit (@tensor C _ _ _ _ _ _ p p') (η_ (S a) (S (bar a))) =
      ε_ (S (bar a)) (S a) := rightMate_coevaluation p p'
  have key := h.rightMate_rightMate_basis φ hS hP rfl (h.involutive a) (h.involutive a) rfl hu hu i
  rw [hi, comp_rightMate _ exactPairingUnit, comp_rightMate _ exactPairingUnit,
    hε, hη, hunit, hunit'] at key
  have key' := congrArg (fun f ↦ (φ.basis a (bar a) N.unit).repr f k) (hi.trans key)
  simpa only [Basis.repr_sum_self, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply,
    @eq_comm _ i k] using key'.symm

end CommSemiring

section Model

open Model

variable {R : Type w} [CommRing R] {ι : Type u'} [Fintype ι] [DecidableEq ι]
  {N : FusionRules ι} {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)

include h

/-- `D^{aā}_u = 1`. -/
theorem doubleDual_bar_unit (a : ι) : h.doubleDual a (bar a) N.unit = 1 :=
  h.doubleDual_bar_unit_of_fusionBasis P.standardFusionBasis isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols h.bar_unit a

variable {h} in
private theorem IsPivotalScalar.mul_apply_bar_eq {t : ι → Rˣ} (ht : h.IsPivotalScalar t) (a : ι) :
    t a * t (bar a) = t N.unit := by
  have hN := h.N_self_bar_unit a
  have hD := ht a (bar a) N.unit (by rw [hN]; exact one_ne_zero)
  rw [h.doubleDual_bar_unit] at hD
  have i : Fin (N.N a (bar a) N.unit) := ⟨0, hN.symm ▸ one_pos⟩
  exact Units.ext (by simpa using congrFun (congrFun hD i) i)

variable {h} in
/-- The scalar of a pivotal structure at the unit is `1`. -/
theorem IsPivotalScalar.apply_unit {t : ι → Rˣ} (ht : h.IsPivotalScalar t) : t N.unit = 1 := by
  have hu := ht.mul_apply_bar_eq N.unit
  rwa [h.bar_unit, mul_eq_left] at hu

variable {h} in
/-- The scalars of a pivotal structure at dual labels are inverse to each other. -/
theorem IsPivotalScalar.mul_apply_bar {t : ι → Rˣ} (ht : h.IsPivotalScalar t) (a : ι) :
    t a * t (bar a) = 1 :=
  (ht.mul_apply_bar_eq a).trans ht.apply_unit

omit h in
private theorem incl_simple_of_eq {a c : ι} (hc : c = a) (x : (simple P.toPreFSymbols a).basis c) :
    incl (simple P.toPreFSymbols a) ⟨c, x⟩ = eqToHom (congrArg (simple P.toPreFSymbols) hc) := by
  subst hc
  rw [Subsingleton.elim x default, incl_simple, eqToHom_refl]

omit h in
private theorem eqToHom_whiskerRight_evaluation {a b c : ι} (hc : c = a)
    (i : Fin (N.N c b N.unit)) (j : Fin (N.N a b N.unit)) (hij : i.val = j.val) :
    eqToHom (congrArg (simple P.toPreFSymbols) hc) ▷ simple P.toPreFSymbols b ≫
        P.standardFusionBasis.evaluation b a j = P.standardFusionBasis.evaluation b c i := by
  subst hc
  obtain rfl : i = j := Fin.ext hij
  rw [eqToHom_refl, id_whiskerRight, Category.id_comp]

/-- The double right mate of the identity of `simple a`, for the standard pairings and the pairings
of the model, is the identification of `simple a` with the dual object of its dual object. -/
private theorem rightMate_rightMate_simple (a : ι) :
    rightMate (h.exactPairing ((simple P.toPreFSymbols a).dualObj bar))
        (h.pairing P.standardFusionBasis isSplitSimpleFamily_simple P.standardFusionBasis_fSymbols
          (h.involutive a))
        (rightMate (h.pairing P.standardFusionBasis isSplitSimpleFamily_simple
          P.standardFusionBasis_fSymbols rfl) (h.exactPairing (simple P.toPreFSymbols a))
          (𝟙 (simple P.toPreFSymbols a))) =
      ((simple P.toPreFSymbols a).dualObjDualObjIso h.involutive).inv := by
  let A := simple P.toPreFSymbols a
  let p := h.pairing P.standardFusionBasis isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols (rfl : bar a = bar a)
  let p' := h.pairing P.standardFusionBasis isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols (h.involutive a)
  let pA := h.exactPairing A
  let pD := h.exactPairing (A.dualObj bar)
  -- The inner mate is the identification of the dual object of `simple a` with `simple (bar a)`.
  have hin : rightMate p pA (𝟙 A) = (simpleIsoDualObj h.involutive a).inv := by
    refine rightHom_ext (X := A) ?_
    rw [rightMate_comp_evaluation, whiskerLeft_id, Category.id_comp,
      ← cancel_epi ((simpleIsoDualObj h.involutive a).hom ▷ A), ← comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    exact (h.simpleIsoDualObj_hom_whiskerRight_evaluation a).trans
      ((h.simplePairing_evaluation a ⟨0, h.N_bar_self_unit_pos rfl⟩).trans
        (h.pairing_evaluation _ _ _ rfl _).symm)
  let q : Σ b, (A.dualObj bar).basis b :=
    ⟨bar a, cast (congrArg A.basis (h.involutive a).symm) default⟩
  have hq : dualIncl h.involutive (A.dualObj bar) q =
      eqToHom (congrArg (simple P.toPreFSymbols) (h.involutive a)) ≫
        (A.dualObjDualObjIso h.involutive).inv := by
    rw [Iso.eq_comp_inv, dualIncl_eq_incl, incl_comp_dualObjDualObjIso_hom]
    exact incl_simple_of_eq (h.involutive a) _
  have hD : (simpleIsoDualObj h.involutive a).hom = incl (A.dualObj bar) q := by
    rw [simpleIsoDualObj_hom, dualIncl_eq_incl]
  refine rightHom_ext (X := A.dualObj bar) ?_
  refine (rightMate_comp_evaluation pD p' _).trans ?_
  rw [hin, ← cancel_epi (A ◁ (simpleIsoDualObj h.involutive a).hom), ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    ← cancel_epi (eqToHom (congrArg (simple P.toPreFSymbols) (h.involutive a)) ▷ _)]
  refine ((congrArg (_ ≫ ·) (h.pairing_evaluation _ _ _ (h.involutive a)
    ⟨0, h.N_self_bar_unit_pos rfl⟩)).trans (eqToHom_whiskerRight_evaluation (h.involutive a)
      ⟨0, h.N_bar_self_unit_pos rfl⟩ _ rfl)).trans ?_
  refine (h.simplePairing_evaluation (bar a) _).symm.trans
    ((h.dualIncl_tensorHom_incl_evaluation (A.dualObj bar) q).symm.trans ?_)
  rw [hq, ← hD, tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc,
    whisker_exchange_assoc]

/-- For the model of F-symbols, the isomorphism of `simple a` with its double right dual is the
identification of `simple a` with the dual object of its dual object. -/
theorem doubleDualIso_standardFusionBasis_hom (a : ι) :
    letI := h.rigidCategory
    (h.doubleDualIso P.standardFusionBasis isSplitSimpleFamily_simple
        P.standardFusionBasis_fSymbols a).hom =
      ((simple P.toPreFSymbols a).dualObjDualObjIso h.involutive).inv :=
  letI := h.rigidCategory
  (h.doubleDualIso_hom P.standardFusionBasis isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols a).trans
      ((doubleRightMate_eq ..).trans (h.rightMate_rightMate_simple a))

/-- **Pivotal structures of the model of F-symbols.** With the duals of
`TauCeti.FSymbols.IsDuality.rigidCategory`, they correspond to the families of units `t` with
`t_a t_b • D^{ab}_c = t_c • 1` whenever `N_{ab}^c ≠ 0`. -/
def modelPivotalEquiv :
    (letI := h.rigidCategory
     PivotalCategory (Model P.toPreFSymbols)) ≃ {t : ι → Rˣ // h.IsPivotalScalar t} :=
  letI := h.rigidCategory
  h.pivotalEquiv P.standardFusionBasis isSplitSimpleFamily_simple P.standardFusionBasis_fSymbols

/-- The bijection for the model is the one for its standard fusion basis. -/
theorem modelPivotalEquiv_eq :
    letI := h.rigidCategory
    h.modelPivotalEquiv = h.pivotalEquiv P.standardFusionBasis isSplitSimpleFamily_simple
      P.standardFusionBasis_fSymbols :=
  (rfl)

/-- A monoidal automorphism of the identity functor with scalars `η` changes the scalars `t` of a
pivotal structure to `η t`. -/
theorem modelPivotalEquiv_smul :
    letI := h.rigidCategory
    ∀ (α : Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols))))
      (Q : PivotalCategory (Model P.toPreFSymbols)) (a : ι),
      (h.modelPivotalEquiv (α • Q)).val a =
        (monoidalAutEquiv α).val a * (h.modelPivotalEquiv Q).val a := by
  let := h.rigidCategory
  intro α Q a
  refine h.pivotalEquiv_apply_eq P.standardFusionBasis isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols _ a ?_
  have hα : (LaxMonoidalFunctor.forgetAut _ α).asIso.hom.app (simple P.toPreFSymbols a) =
      ((monoidalAutEquiv α).val a : R) • 𝟙 (simple P.toPreFSymbols a) := by
    refine hom_ext (X := simple P.toPreFSymbols a) (Y := simple P.toPreFSymbols a) fun c ↦ ?_
    refine (app_apply_eq_diagonal _ _ c).trans (Matrix.ext fun i k ↦ ?_)
    obtain rfl := eq_of_simple_basis i
    rw [Model.smul_apply, Model.id_apply, monoidalAutEquiv_apply_val, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]
  rw [PivotalCategory.smul_pivotalIsoApp, Units.val_mul, mul_smul]
  -- `modelPivotalEquiv` is `pivotalEquiv` for the standard fusion basis, by definition.
  refine (congrArg₂ (· ≫ ·) hα (h.pivotalIsoApp_hom_eq_smul P.standardFusionBasis
    isSplitSimpleFamily_simple P.standardFusionBasis_fSymbols Q a)).trans ?_
  exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) (Category.id_comp _))

end Model

end FSymbols.IsDuality

end TauCeti
