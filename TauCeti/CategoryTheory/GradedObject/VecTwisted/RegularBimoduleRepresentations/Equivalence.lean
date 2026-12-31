/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.Basic

/-!
# Neutral components of regular graded bimodules

Regular graded group-algebra bimodules are equivalent to finite-dimensional representations via
their neutral homogeneous component. The inverse reconstruction copies the representation into
every degree, with the regular basis implementing the translations.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj
open CategoryTheory.GradedObject

universe u

namespace TauCeti.VecTwisted.RegularBimoduleRepresentations

variable (k G : Type u) [Field k] [Group G] [Finite G] [DecidableEq G]

section NeutralComponent

variable {k G}

variable (P : Bimod (regularAlgebra k G) (regularAlgebra k G))

/-- Left translation by the regular basis vector `e_g`, from degree `h` to degree `n`, where
`g + h = n`. -/
@[expose] def leftTranslation {g h n : Additive G} (hgh : g + h = n) :
    P.X.obj h →ₗ[k] P.X.obj n :=
  (P.actLeft.hom n).hom.comp <| tmul (regularAlgebra k G).X P.X hgh (regularBasis k G g)

/-- Right translation by the regular basis vector `e_g`, from degree `h` to degree `n`, where
`h + g = n`. -/
@[expose] def rightTranslation {h g n : Additive G} (hhg : h + g = n) :
    P.X.obj h →ₗ[k] P.X.obj n :=
  (P.actRight.hom n).hom.comp <| (tmul P.X (regularAlgebra k G).X hhg).flip
    (regularBasis k G g)

@[simp]
lemma leftTranslation_apply {g h n : Additive G} (hgh : g + h = n) (x : P.X.obj h) :
    leftTranslation P hgh x =
      (P.actLeft.hom n).hom (tmul (regularAlgebra k G).X P.X hgh (regularBasis k G g) x) :=
  rfl

@[simp]
lemma rightTranslation_apply {h g n : Additive G} (hhg : h + g = n) (x : P.X.obj h) :
    rightTranslation P hhg x =
      (P.actRight.hom n).hom (tmul P.X (regularAlgebra k G).X hhg x (regularBasis k G g)) := by
  rfl

/-- Morphisms of regular bimodules commute with left homogeneous translation. -/
lemma leftTranslation_natural {Q : Bimod (regularAlgebra k G) (regularAlgebra k G)}
    (f : P ⟶ Q) {g h n : Additive G} (hgh : g + h = n) (x : P.X.obj h) :
    (f.hom.hom n).hom (leftTranslation P hgh x) =
      leftTranslation Q hgh ((f.hom.hom h).hom x) := by
  have hf := congrArg
    (fun a ↦ (a.hom n).hom
      (tmul (regularAlgebra k G).X P.X hgh (regularBasis k G g) x))
    f.left_act_hom
  simp only [comp_hom_hom_apply] at hf
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X f.hom hgh
    (regularBasis k G g) x
  rewrite (config := { transparency := .default }) [hw] at hf
  exact hf

/-- Morphisms of regular bimodules commute with right homogeneous translation. -/
lemma rightTranslation_natural {Q : Bimod (regularAlgebra k G) (regularAlgebra k G)}
    (f : P ⟶ Q) {h g n : Additive G} (hhg : h + g = n) (x : P.X.obj h) :
    (f.hom.hom n).hom (rightTranslation P hhg x) =
      rightTranslation Q hhg ((f.hom.hom h).hom x) := by
  have hf := congrArg
    (fun a ↦ (a.hom n).hom
      (tmul P.X (regularAlgebra k G).X hhg x (regularBasis k G g)))
    f.right_act_hom
  simp only [comp_hom_hom_apply] at hf
  have hw := whiskerRight_hom_tmul f.hom (regularAlgebra k G).X hhg x
    (regularBasis k G g)
  rewrite (config := { transparency := .default }) [hw] at hf
  exact hf

/-- Successive left translations multiply their regular basis labels. -/
lemma leftTranslation_trans {g h i p q n : Additive G}
    (hgh : g + h = p) (hpi : p + i = n) (hhi : h + i = q) (hgq : g + q = n)
    (x : P.X.obj i) :
    leftTranslation P hgq (leftTranslation P hhi x) = leftTranslation P hpi x := by
  subst p
  subst q
  have hp := congrArg
    (fun f ↦ (f.hom n).hom
      (tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) P.X hpi
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
          (regularBasis k G g) (regularBasis k G h)) x))
    P.left_assoc
  simp only [comp_hom_hom_apply] at hp
  have hwμ := whiskerRight_hom_tmul μ[(regularAlgebra k G).X] P.X hpi
    (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
      (regularBasis k G g) (regularBasis k G h)) x
  rewrite (config := { transparency := .default }) [hwμ] at hp
  rw [regularAlgebraMul_hom_tmul_regularBasis] at hp
  have ha := associator_hom_hom_tmul (regularAlgebra k G).X
    (regularAlgebra k G).X P.X rfl hpi rfl hgq
      (regularBasis k G g) (regularBasis k G h) x
  simp only [ObjectProperty.tensorObj_obj, regularAlgebra_obj, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha, map_smul, one_smul] at hp
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X P.actLeft hgq
    (regularBasis k G g)
      (tmul (regularAlgebra k G).X P.X rfl (regularBasis k G h) x)
  rewrite (config := { transparency := .default }) [hw] at hp
  simpa only [leftTranslation_apply] using hp.symm

/-- Left translation by the degree-zero regular basis vector is the identity. -/
lemma leftTranslation_zero (i : Additive G) (x : P.X.obj i) :
    leftTranslation P (zero_add i) x = x := by
  have hp := congrArg
    (fun f ↦ (f.hom i).hom
      (tmul (𝟙_ (VecTwisted k G 1)) P.X (zero_add i) (unitCoeff.symm 1) x))
    P.one_actLeft
  simp only [comp_hom_hom_apply] at hp
  have hw := whiskerRight_hom_tmul η[(regularAlgebra k G).X] P.X (zero_add i)
    (unitCoeff.symm 1) x
  rewrite (config := { transparency := .default }) [hw] at hp
  rw [one_regularAlgebra_apply, LinearEquiv.apply_symm_apply, one_smul] at hp
  have hu := leftUnitor_hom_hom_tmul P.X (unitCoeff.symm 1) x
  rewrite (config := { transparency := .default }) [hu] at hp
  rw [LinearEquiv.apply_symm_apply, one_smul] at hp
  simpa only [leftTranslation_apply] using hp

/-- Left and right homogeneous translations commute, as a direct consequence of the bimodule
middle-associativity law. -/
lemma leftTranslation_rightTranslation {g i h p q n : Additive G}
    (hgi : g + i = p) (hph : p + h = n) (hih : i + h = q) (hgq : g + q = n)
    (x : P.X.obj i) :
    rightTranslation P hph (leftTranslation P hgi x) =
      leftTranslation P hgq (rightTranslation P hih x) := by
  subst p
  subst q
  have hp := congrArg
    (fun f ↦ (f.hom n).hom
      (tmul ((regularAlgebra k G).X ⊗ P.X) (regularAlgebra k G).X hph
        (tmul (regularAlgebra k G).X P.X rfl (regularBasis k G g) x)
        (regularBasis k G h)))
    P.middle_assoc
  simp only [comp_hom_hom_apply] at hp
  have hwr := whiskerRight_hom_tmul P.actLeft (regularAlgebra k G).X hph
    (tmul (regularAlgebra k G).X P.X rfl (regularBasis k G g) x)
      (regularBasis k G h)
  rewrite (config := { transparency := .default }) [hwr] at hp
  have ha := associator_hom_hom_tmul (regularAlgebra k G).X P.X
    (regularAlgebra k G).X rfl hph rfl hgq
      (regularBasis k G g) x (regularBasis k G h)
  simp only [ObjectProperty.tensorObj_obj, regularAlgebra_obj, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha, map_smul, one_smul] at hp
  have hwl := whiskerLeft_hom_tmul (regularAlgebra k G).X P.actRight hgq
    (regularBasis k G g)
      (tmul P.X (regularAlgebra k G).X rfl x (regularBasis k G h))
  rewrite (config := { transparency := .default }) [hwl] at hp
  simpa only [leftTranslation_apply, rightTranslation_apply] using hp

/-- Successive right translations multiply their regular basis labels. -/
lemma rightTranslation_trans {i g h p q n : Additive G}
    (hig : i + g = p) (hph : p + h = n) (hgh : g + h = q) (hiq : i + q = n)
    (x : P.X.obj i) :
    rightTranslation P hph (rightTranslation P hig x) = rightTranslation P hiq x := by
  subst p
  subst q
  have hp := congrArg
    (fun f ↦ (f.hom n).hom
      (tmul P.X ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) hiq x
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
          (regularBasis k G g) (regularBasis k G h))))
    P.right_assoc
  simp only [comp_hom_hom_apply] at hp
  have hwμ := whiskerLeft_hom_tmul P.X μ[(regularAlgebra k G).X] hiq x
    (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
      (regularBasis k G g) (regularBasis k G h))
  rewrite (config := { transparency := .default }) [hwμ] at hp
  rw [regularAlgebraMul_hom_tmul_regularBasis] at hp
  have ha := associator_inv_hom_tmul P.X (regularAlgebra k G).X
    (regularAlgebra k G).X rfl hph rfl hiq x
      (regularBasis k G g) (regularBasis k G h)
  simp only [ObjectProperty.tensorObj_obj, regularAlgebra_obj, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha, map_smul, one_smul] at hp
  have hw := whiskerRight_hom_tmul P.actRight (regularAlgebra k G).X hph
    (tmul P.X (regularAlgebra k G).X rfl x (regularBasis k G g))
      (regularBasis k G h)
  rewrite (config := { transparency := .default }) [hw] at hp
  simpa only [rightTranslation_apply] using hp.symm

/-- Right translation by the degree-zero regular basis vector is the identity. -/
lemma rightTranslation_zero (i : Additive G) (x : P.X.obj i) :
    rightTranslation P (add_zero i) x = x := by
  have hp := congrArg
    (fun f ↦ (f.hom i).hom
      (tmul P.X (𝟙_ (VecTwisted k G 1)) (add_zero i) x (unitCoeff.symm 1)))
    P.actRight_one
  simp only [comp_hom_hom_apply] at hp
  have hw := whiskerLeft_hom_tmul P.X η[(regularAlgebra k G).X] (add_zero i) x
    (unitCoeff.symm 1)
  rewrite (config := { transparency := .default }) [hw] at hp
  rw [one_regularAlgebra_apply, LinearEquiv.apply_symm_apply, one_smul] at hp
  have hu := rightUnitor_hom_hom_tmul P.X x (unitCoeff.symm 1)
  rewrite (config := { transparency := .default }) [hu] at hp
  rw [LinearEquiv.apply_symm_apply, one_smul] at hp
  simpa only [rightTranslation_apply] using hp

lemma leftTranslation_zero_zero (h : (0 : Additive G) + 0 = 0) (x : P.X.obj 0) :
    leftTranslation P h x = x := by
  have hh : h = zero_add 0 := Subsingleton.elim _ _
  cases hh
  exact leftTranslation_zero P 0 x

lemma rightTranslation_zero_zero (h : (0 : Additive G) + 0 = 0) (x : P.X.obj 0) :
    rightTranslation P h x = x := by
  have hh : h = add_zero 0 := Subsingleton.elim _ _
  cases hh
  exact rightTranslation_zero P 0 x

/-- Right translation identifies the neutral component with every homogeneous component. Its
inverse is right translation by the inverse group element. -/
@[expose] def neutralComponentEquiv (g : Additive G) :
    P.X.obj 0 ≃ₗ[k] P.X.obj g where
  toFun := rightTranslation P (zero_add g)
  invFun := rightTranslation P (add_neg_cancel g)
  left_inv x := by
    rw [rightTranslation_trans P (zero_add g) (add_neg_cancel g)
      (add_neg_cancel g) (zero_add 0)]
    exact rightTranslation_zero P 0 x
  right_inv x := by
    rw [rightTranslation_trans P (add_neg_cancel g) (zero_add g)
      (neg_add_cancel g) (add_zero g)]
    exact rightTranslation_zero P g x
  map_add' x y := map_add (rightTranslation P (zero_add g)) x y
  map_smul' r x := map_smul (rightTranslation P (zero_add g)) r x

@[simp]
lemma neutralComponentEquiv_apply (g : Additive G) (x : P.X.obj 0) :
    neutralComponentEquiv P g x = rightTranslation P (zero_add g) x :=
  rfl

@[simp]
lemma neutralComponentEquiv_symm_apply (g : Additive G) (x : P.X.obj g) :
    (neutralComponentEquiv P g).symm x = rightTranslation P (add_neg_cancel g) x :=
  rfl

/-- The candidate `G`-action on the neutral component of an internal regular bimodule: first
translate on the right by `g⁻¹`, then on the left by `g`. -/
private def neutralLeftEquiv (a : Additive G) : P.X.obj (-a) ≃ₗ[k] P.X.obj 0 where
  toFun := leftTranslation P (add_neg_cancel a)
  invFun := leftTranslation P (add_zero (-a))
  left_inv x := by
    rw [leftTranslation_trans P (neg_add_cancel a) (zero_add (-a))
      (add_neg_cancel a) (add_zero (-a))]
    exact leftTranslation_zero P (-a) x
  right_inv x := by
    rw [leftTranslation_trans P (add_neg_cancel a) (zero_add 0)
      (add_zero (-a)) (add_neg_cancel a)]
    exact leftTranslation_zero P 0 x
  map_add' x y := map_add (leftTranslation P (add_neg_cancel a)) x y
  map_smul' r x := map_smul (leftTranslation P (add_neg_cancel a)) r x

/-- The action of `g` on the neutral component of a regular bimodule, `x ↦ e_g x e_(g⁻¹)`:
right translation by `e_(g⁻¹)` followed by left translation by `e_g`. -/
@[expose] def neutralAction (g : G) : P.X.obj 0 →ₗ[k] P.X.obj 0 :=
  let a : Additive G := .ofMul g
  leftTranslation P (add_neg_cancel a) ∘ₗ
    rightTranslation P (zero_add (-a))

@[simp]
lemma neutralAction_apply (g : G) (x : P.X.obj 0) :
    neutralAction P g x =
      leftTranslation P (add_neg_cancel (Additive.ofMul g))
        (rightTranslation P (zero_add (-(Additive.ofMul g))) x) :=
  rfl

lemma neutralAction_injective (g : G) : Function.Injective (neutralAction P g) := by
  let a : Additive G := .ofMul g
  intro x y hxy
  change leftTranslation P (add_neg_cancel a)
      (rightTranslation P (zero_add (-a)) x) =
    leftTranslation P (add_neg_cancel a)
      (rightTranslation P (zero_add (-a)) y) at hxy
  have hl := (neutralLeftEquiv P a).injective hxy
  exact (neutralComponentEquiv P (-a)).injective hl

/-- The neutral action respects multiplication in `G`; the only non-formal step is commuting the
right translation for `g⁻¹` past the left translation for `h`. -/
lemma neutralAction_mul (g h : G) :
    neutralAction P (g * h) = neutralAction P g * neutralAction P h := by
  ext x
  let a : Additive G := .ofMul g
  let b : Additive G := .ofMul h
  have hneg : -b + -a = -(a + b) := (neg_add_rev a b).symm
  have hba : b + -(a + b) = -a := by simp [neg_add_rev]
  have hcomm := leftTranslation_rightTranslation P
    (add_neg_cancel b) (zero_add (-a)) hneg hba
    (rightTranslation P (zero_add (-b)) x)
  have hr := rightTranslation_trans P (zero_add (-b)) hneg hneg
    (zero_add (-(a + b))) x
  have hl := leftTranslation_trans P rfl (add_neg_cancel (a + b)) hba
    (add_neg_cancel a)
      (rightTranslation P hneg (rightTranslation P (zero_add (-b)) x))
  simp only [neutralAction_apply, ofMul_mul]
  change leftTranslation P (add_neg_cancel (a + b))
      (rightTranslation P (zero_add (-(a + b))) x) =
    leftTranslation P (add_neg_cancel a)
      (rightTranslation P (zero_add (-a))
        (leftTranslation P (add_neg_cancel b)
          (rightTranslation P (zero_add (-b)) x)))
  symm
  calc
    leftTranslation P (add_neg_cancel a)
        (rightTranslation P (zero_add (-a))
          (leftTranslation P (add_neg_cancel b)
            (rightTranslation P (zero_add (-b)) x))) =
      leftTranslation P (add_neg_cancel a)
        (leftTranslation P hba
          (rightTranslation P hneg (rightTranslation P (zero_add (-b)) x))) :=
        congrArg (leftTranslation P (add_neg_cancel a)) hcomm
    _ = leftTranslation P (add_neg_cancel (a + b))
        (rightTranslation P hneg (rightTranslation P (zero_add (-b)) x)) := hl
    _ = leftTranslation P (add_neg_cancel (a + b))
        (rightTranslation P (zero_add (-(a + b))) x) :=
      congrArg (leftTranslation P (add_neg_cancel (a + b))) hr

@[simp]
lemma neutralAction_one : neutralAction P 1 = LinearMap.id := by
  ext x
  change neutralAction P 1 x = x
  have hm := LinearMap.congr_fun (neutralAction_mul P 1 1) x
  have hone : (1 : G) * 1 = 1 := mul_one 1
  rw [hone] at hm
  simp only [mul_apply_eq_comp] at hm
  exact (neutralAction_injective P 1 hm).symm

/-- A morphism of regular bimodules intertwines the neutral actions. -/
lemma neutralAction_natural {Q : Bimod (regularAlgebra k G) (regularAlgebra k G)}
    (f : P ⟶ Q) (g : G) (x : P.X.obj 0) :
    (f.hom.hom 0).hom (neutralAction P g x) =
      neutralAction Q g ((f.hom.hom 0).hom x) := by
  rw [neutralAction_apply, neutralAction_apply, leftTranslation_natural P f,
    rightTranslation_natural P f]

/-- The representation of `G` carried by the neutral component of a regular graded bimodule. -/
@[expose] def neutralRepresentation : Representation k G (P.X.obj 0) where
  toFun := neutralAction P
  map_one' := neutralAction_one P
  map_mul' := neutralAction_mul P

/-- The neutral-component representation as an object of `FDRep`. -/
@[expose] def neutralFDRep : FDRep k G :=
  letI : Module.Finite k (P.X.obj 0) :=
    (((VecTwisted.objects_iff (1 : GradedObject.TwistingCocycle (Additive G) k) _).mp
      P.X.property).2 0).1
  FDRep.of (neutralRepresentation P)

@[simp]
lemma neutralFDRep_rho : (neutralFDRep P).ρ = neutralRepresentation P :=
  rfl

/-- A morphism of regular bimodules restricted to the neutral component, as an intertwiner. -/
@[expose] def neutralFDRepMap
    {Q : Bimod (regularAlgebra k G) (regularAlgebra k G)} (f : P ⟶ Q) :
    neutralFDRep P ⟶ neutralFDRep Q :=
  FDRep.forget₂HomLinearEquiv _ _ <| Rep.ofHom
    ⟨(f.hom.hom 0).hom, fun g ↦ LinearMap.ext fun x ↦ neutralAction_natural P f g x⟩

@[simp]
lemma neutralFDRepMap_apply
    {Q : Bimod (regularAlgebra k G) (regularAlgebra k G)} (f : P ⟶ Q) (x : P.X.obj 0) :
    (neutralFDRepMap P f).hom.hom.hom x = (f.hom.hom 0).hom x :=
  rfl

/-- Taking the neutral-component representation, functorially on regular graded bimodules. -/
@[expose] def bimoduleToRepresentation :
    Bimod (regularAlgebra k G) (regularAlgebra k G) ⥤ FDRep k G where
  obj := neutralFDRep
  map {P Q} f := neutralFDRepMap P f
  map_id P := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

end NeutralComponent

section NeutralOfReconstruction

variable {k G}

/-- Taking the neutral action of a reconstructed bimodule recovers the original group action. -/
lemma neutralAction_representationBimodule (U : FDRep k G) (g : G) (u : U) :
    neutralAction (representationBimodule U) g u = U.ρ g u := by
  let a : Additive G := .ofMul g
  change leftTranslation (representationBimodule U) (add_neg_cancel a)
      (rightTranslation (representationBimodule U) (zero_add (-a)) u) = U.ρ g u
  have hr : rightTranslation (representationBimodule U) (zero_add (-a)) u = u := by
    change ((representationActRight U).hom (-a)).hom
      (tmul (representationObject U) (regularAlgebra k G).X (zero_add (-a)) u
        (regularBasis k G (-a))) = u
    exact representationActRight_hom_tmul_regularBasis U 0 (-a) (-a)
      (zero_add (-a)) u
  have hl : leftTranslation (representationBimodule U) (add_neg_cancel a) u =
      U.ρ g u := by
    change ((representationActLeft U).hom 0).hom
      (tmul (regularAlgebra k G).X (representationObject U) (add_neg_cancel a)
        (regularBasis k G a) u) = U.ρ g u
    exact representationActLeft_hom_tmul_regularBasis U a (-a) 0
      (add_neg_cancel a) u
  exact (congrArg (leftTranslation (representationBimodule U) (add_neg_cancel a)) hr).trans hl

/-- The neutral representation of a reconstructed bimodule is the original representation. -/
@[expose] def neutralReconstructionIso (U : FDRep k G) :
    neutralFDRep (representationBimodule U) ≅ U :=
  LinearEquiv.toFDRepIso (LinearEquiv.refl k U) fun g u ↦
    neutralAction_representationBimodule U g u

@[simp]
lemma neutralReconstructionIso_hom_apply (U : FDRep k G) (u : U) :
    (neutralReconstructionIso U).hom.hom.hom u = u :=
  by
    rw [neutralReconstructionIso]
    exact LinearEquiv.toFDRepIso_hom_hom_hom
      (X := neutralFDRep (representationBimodule U)) (Y := U)
        (LinearEquiv.refl k U) _ u

@[simp]
lemma neutralReconstructionIso_hom_apply_source (U : FDRep k G)
    (u : neutralFDRep (representationBimodule U)) :
    (neutralReconstructionIso U).hom.hom.hom u = u := by
  rw [neutralReconstructionIso]
  exact LinearEquiv.toFDRepIso_hom_hom_hom
    (X := neutralFDRep (representationBimodule U)) (Y := U)
      (LinearEquiv.refl k U) _ u

@[simp]
lemma neutralReconstructionIso_neutral_hom_apply
    (P : Bimod (regularAlgebra k G) (regularAlgebra k G)) (x : P.X.obj 0) :
    (neutralReconstructionIso (neutralFDRep P)).hom.hom.hom x = x := by
  rw [neutralReconstructionIso]
  exact LinearEquiv.toFDRepIso_hom_hom_hom
    (X := neutralFDRep (representationBimodule (neutralFDRep P)))
      (Y := neutralFDRep P) (LinearEquiv.refl k (neutralFDRep P)) _ x

@[simp]
lemma neutralFDRepMap_representationBimoduleMap_apply {U V : FDRep k G}
    (f : U ⟶ V) (u : U) :
    (neutralFDRepMap (representationBimodule U)
      (representationBimoduleMap f)).hom.hom.hom u = f.hom.hom.hom u :=
  rfl

/-- Natural identification of neutral-component-after-reconstruction with the identity functor. -/
def neutralReconstructionNatIso :
    representationToBimodule (k := k) (G := G) ⋙ bimoduleToRepresentation (k := k) (G := G) ≅
      𝟭 (FDRep k G) :=
  NatIso.ofComponents neutralReconstructionIso fun {X Y} f ↦ by
    change neutralFDRepMap (representationBimodule X) (representationBimoduleMap f) ≫
        (neutralReconstructionIso Y).hom =
      (neutralReconstructionIso X).hom ≫ f
    ext u
    rw [FDRep.comp_hom_hom_hom_apply, FDRep.comp_hom_hom_hom_apply]
    rw [neutralFDRepMap_representationBimoduleMap_apply f u]
    rw [neutralReconstructionIso_hom_apply,
      neutralReconstructionIso_hom_apply_source]

end NeutralOfReconstruction

section ReconstructionOfNeutral

variable {k G}

variable (P : Bimod (regularAlgebra k G) (regularAlgebra k G))

/-- Degreewise right translation from the reconstructed neutral representation back to the
original graded carrier. -/
@[expose] def reconstructionCarrierIso : (representationBimodule (neutralFDRep P)).X ≅ P.X :=
  ObjectProperty.isoMk _ <| CategoryTheory.GradedObject.isoMk _ _ fun g ↦
    (neutralComponentEquiv P g).toModuleIso

@[simp]
lemma reconstructionCarrierIso_hom_hom (g : Additive G) :
    (reconstructionCarrierIso P).hom.hom g =
      ModuleCat.ofHom (neutralComponentEquiv P g).toLinearMap :=
  rfl

@[simp]
lemma reconstructionCarrierIso_inv_hom (g : Additive G) :
    (reconstructionCarrierIso P).inv.hom g =
      ModuleCat.ofHom (neutralComponentEquiv P g).symm.toLinearMap :=
  rfl

private lemma rightTranslation_neutralAction (g h n : Additive G) (hgh : g + h = n)
    (u : P.X.obj 0) :
    rightTranslation P (zero_add n) (neutralAction P g.toMul u) =
      leftTranslation P hgh (rightTranslation P (zero_add h) u) := by
  have hc : -g + n = h := by
    rw [← hgh]
    simp
  have hcomm := leftTranslation_rightTranslation P
    (add_neg_cancel g) (zero_add n) hc hgh
    (rightTranslation P (zero_add (-g)) u)
  have hr := rightTranslation_trans P (zero_add (-g)) hc hc (zero_add h) u
  exact hcomm.trans (congrArg (leftTranslation P hgh) hr)

/-- Degreewise right translation intertwines the reconstructed and original right actions. -/
lemma reconstructionCarrierIso_right_act :
    (representationBimodule (neutralFDRep P)).actRight ≫ (reconstructionCarrierIso P).hom =
      (reconstructionCarrierIso P).hom ▷ (regularAlgebra k G).X ≫ P.actRight := by
  refine tensor_hom_ext fun i h n hih u x ↦ ?_
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  rw [eq_regularCoefficient_smul_regularBasis k G h x]
  have ha := representationActRight_hom_tmul (neutralFDRep P) i h n hih u
    (regularCoefficient k G h x • regularBasis k G h)
  rewrite (config := { transparency := .default }) [ha]
  rw [map_smul, regularCoefficient_regularBasis, smul_eq_mul]
  have hc : regularCoefficient k G h x * 1 = regularCoefficient k G h x :=
    mul_one _
  rw [hc]
  have hmap :
      ((reconstructionCarrierIso P).hom.hom n).hom
          (regularCoefficient k G h x • u) =
        regularCoefficient k G h x •
          ((reconstructionCarrierIso P).hom.hom n).hom u :=
    map_smul _ _ _
  have hcarrier : ((reconstructionCarrierIso P).hom.hom n).hom u =
      rightTranslation P (zero_add n) u := by
    change neutralComponentEquiv P n u = rightTranslation P (zero_add n) u
    rfl
  have hw := whiskerRight_hom_tmul (reconstructionCarrierIso P).hom
    (regularAlgebra k G).X hih u
      (regularCoefficient k G h x • regularBasis k G h)
  apply hmap.trans
  rw [hcarrier]
  rewrite (config := { transparency := .default }) [hw]
  have hcarrier_i : ((reconstructionCarrierIso P).hom.hom i).hom u =
      rightTranslation P (zero_add i) u := by
    change neutralComponentEquiv P i u = rightTranslation P (zero_add i) u
    rfl
  rw [hcarrier_i]
  have ht :
      tmul P.X (regularAlgebra k G).X hih (rightTranslation P (zero_add i) u)
          (regularCoefficient k G h x • regularBasis k G h) =
        regularCoefficient k G h x •
          tmul P.X (regularAlgebra k G).X hih (rightTranslation P (zero_add i) u)
            (regularBasis k G h) :=
    map_smul _ _ _
  rw [ht, map_smul]
  exact congrArg (fun z ↦ regularCoefficient k G h x • z)
    (rightTranslation_trans P (zero_add i) hih hih (zero_add n) u).symm

/-- Degreewise right translation intertwines the reconstructed and original left actions. -/
lemma reconstructionCarrierIso_left_act :
    (representationBimodule (neutralFDRep P)).actLeft ≫ (reconstructionCarrierIso P).hom =
      (regularAlgebra k G).X ◁ (reconstructionCarrierIso P).hom ≫ P.actLeft := by
  refine tensor_hom_ext fun g h n hgh x u ↦ ?_
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  rw [eq_regularCoefficient_smul_regularBasis k G g x]
  have ha := representationActLeft_hom_tmul (neutralFDRep P) g h n hgh
    (regularCoefficient k G g x • regularBasis k G g) u
  rewrite (config := { transparency := .default }) [ha]
  rw [map_smul, regularCoefficient_regularBasis, smul_eq_mul]
  have hcoef : regularCoefficient k G g x * 1 = regularCoefficient k G g x :=
    mul_one _
  rw [hcoef]
  have hmap :
      ((reconstructionCarrierIso P).hom.hom n).hom
          (regularCoefficient k G g x • (neutralFDRep P).ρ g.toMul u) =
        regularCoefficient k G g x •
          ((reconstructionCarrierIso P).hom.hom n).hom
            ((neutralFDRep P).ρ g.toMul u) :=
    map_smul _ _ _
  apply hmap.trans
  have hcarrier :
      ((reconstructionCarrierIso P).hom.hom n).hom ((neutralFDRep P).ρ g.toMul u) =
        rightTranslation P (zero_add n) (neutralAction P g.toMul u) := by
    change neutralComponentEquiv P n (neutralAction P g.toMul u) =
      rightTranslation P (zero_add n) (neutralAction P g.toMul u)
    rfl
  rw [hcarrier]
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X
    (reconstructionCarrierIso P).hom hgh
      (regularCoefficient k G g x • regularBasis k G g) u
  rewrite (config := { transparency := .default }) [hw]
  have hcarrier_h : ((reconstructionCarrierIso P).hom.hom h).hom u =
      rightTranslation P (zero_add h) u := by
    change neutralComponentEquiv P h u = rightTranslation P (zero_add h) u
    rfl
  rw [hcarrier_h]
  have ht :
      tmul (regularAlgebra k G).X P.X hgh
          (regularCoefficient k G g x • regularBasis k G g)
          (rightTranslation P (zero_add h) u) =
        regularCoefficient k G g x •
          tmul (regularAlgebra k G).X P.X hgh (regularBasis k G g)
            (rightTranslation P (zero_add h) u) :=
    congrArg (fun f ↦ f (rightTranslation P (zero_add h) u))
      (map_smul (tmul (regularAlgebra k G).X P.X hgh)
        (regularCoefficient k G g x) (regularBasis k G g))
  rw [ht, map_smul]
  exact congrArg (fun z ↦ regularCoefficient k G g x • z)
    (rightTranslation_neutralAction P g h n hgh u)

/-- Reconstructing from the neutral component recovers the original regular bimodule. -/
@[expose] def reconstructionNeutralIso : representationBimodule (neutralFDRep P) ≅ P :=
  Bimod.isoOfIso (reconstructionCarrierIso P)
    (reconstructionCarrierIso_left_act P) (reconstructionCarrierIso_right_act P)

@[simp]
lemma reconstructionNeutralIso_hom_hom :
    (reconstructionNeutralIso P).hom.hom = (reconstructionCarrierIso P).hom :=
  rfl

@[simp]
lemma reconstructionNeutralIso_inv_hom_hom :
    (reconstructionNeutralIso P).inv.hom = (reconstructionCarrierIso P).inv :=
  rfl

/-- Degreewise right translation is natural in the original regular bimodule. -/
lemma reconstructionCarrierIso_natural
    {Q : Bimod (regularAlgebra k G) (regularAlgebra k G)} (f : P ⟶ Q) :
    (representationBimoduleMap (neutralFDRepMap P f)).hom ≫ (reconstructionCarrierIso Q).hom =
      (reconstructionCarrierIso P).hom ≫ f.hom := by
  refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun g ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  have hmap :
      ((representationBimoduleMap (neutralFDRepMap P f)).hom.hom g).hom x =
        (f.hom.hom 0).hom x := by
    change (neutralFDRepMap P f).hom.hom.hom x = (f.hom.hom 0).hom x
    exact neutralFDRepMap_apply P f x
  rw [hmap]
  have hcarrierQ : ((reconstructionCarrierIso Q).hom.hom g).hom
      ((f.hom.hom 0).hom x) =
        rightTranslation Q (zero_add g) ((f.hom.hom 0).hom x) := by
    change neutralComponentEquiv Q g ((f.hom.hom 0).hom x) = _
    rfl
  have hcarrierP : ((reconstructionCarrierIso P).hom.hom g).hom x =
      rightTranslation P (zero_add g) x := by
    change neutralComponentEquiv P g x = _
    rfl
  rw [hcarrierQ, hcarrierP]
  exact (rightTranslation_natural P f (zero_add g) x).symm

/-- Natural identification of reconstruction-after-neutral-component with the identity functor. -/
def reconstructionNeutralNatIso :
    bimoduleToRepresentation (k := k) (G := G) ⋙ representationToBimodule (k := k) (G := G) ≅
      𝟭 (Bimod (regularAlgebra k G) (regularAlgebra k G)) :=
  NatIso.ofComponents reconstructionNeutralIso fun f ↦
    Bimod.hom_ext _ _ (reconstructionCarrierIso_natural _ f)

end ReconstructionOfNeutral

/-- Regular graded `k[G]`-bimodules are equivalent to finite-dimensional representations of
`G`, by taking the neutral component and reconstructing all other degrees by right translation. -/
@[expose]
def regularBimoduleEquivalence (k G : Type u) [Field k] [Group G] [Finite G] [DecidableEq G] :
    Bimod (regularAlgebra k G) (regularAlgebra k G) ≌ FDRep k G where
  functor := bimoduleToRepresentation
  inverse := representationToBimodule
  unitIso := reconstructionNeutralNatIso.symm
  counitIso := neutralReconstructionNatIso
  functor_unitIso_comp P := by
    change neutralFDRepMap P (reconstructionNeutralIso P).inv ≫
        (neutralReconstructionIso (neutralFDRep P)).hom =
      𝟙 (neutralFDRep P)
    ext x
    rw [FDRep.comp_hom_hom_hom_apply]
    have hmap := neutralFDRepMap_apply P (reconstructionNeutralIso P).inv x
    rw [hmap]
    let z : P.X.obj 0 := ((reconstructionNeutralIso P).inv.hom.hom 0).hom x
    have hc : (neutralReconstructionIso (neutralFDRep P)).hom.hom.hom z = z :=
      neutralReconstructionIso_neutral_hom_apply P z
    apply hc.trans
    change ((reconstructionNeutralIso P).inv.hom.hom 0).hom x = x
    change (neutralComponentEquiv P 0).symm x = x
    have h := (neutralComponentEquiv P 0).apply_symm_apply x
    rw [neutralComponentEquiv_apply, rightTranslation_zero] at h
    exact h

end TauCeti.VecTwisted.RegularBimoduleRepresentations

