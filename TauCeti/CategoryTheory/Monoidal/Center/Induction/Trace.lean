/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.CategoryTheory.Monoidal.Center.Encircle
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
import TauCeti.CategoryTheory.Monoidal.Center.Encircle.Mate
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.PointEvaluation
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Traces of central endomorphisms of induced objects

Let `C` be a pivotal fusion category over an algebraically closed field `k`, and let `V : C`. The
object `⨁ S, S ⊗ V ⊗ Sᘁ` of the Drinfeld centre induced from `V` represents the functor
`Z ↦ (Z.1 ⟶ V)`, so an endomorphism `a` of it in the centre is determined by its composite with the
counit `⨁ S, S ⊗ V ⊗ Sᘁ ⟶ V`. If this composite is the counit with a strand `B` led around the
induced object, the trace of `a` is the global dimension of `C` times the trace of a linear operator
on the finite-dimensional space `𝟙_ C ⟶ B`.

The proof computes the trace on each summand `S ⊗ V ⊗ Sᘁ` by dual bases of `S ⟶ S ⊗ B` and
`S ⊗ B ⟶ S`. The result is the trace of an operator on `S ⟶ S ⊗ B` which factors through
`𝟙_ C ⟶ B`, and by cyclicity of the trace the summand contributes `d(S) d(Sᘁ)` times the trace on
`𝟙_ C ⟶ B`. No sphericality and no condition on the characteristic or on the global dimension is
needed.

## Main results

* `CategoryTheory.Center.leftTrace_ι_comp_f_comp_π_eq_trace_smul`: the trace formula on each
  summand;
* `CategoryTheory.Center.leftTrace_f_eq_trace_smul_globalDim`: the trace formula;
* `CategoryTheory.Center.trace_smul_id_eq_leftTrace_ι_comp_f_comp_π`: on the summand of the tensor
  unit, the trace is that of the operator, without a dimension;
* `CategoryTheory.Center.trace_smul_id_eq_leftDim_of_counit_eq_coencircle`: for the identity, the
  trace of the operator is the left dimension of `V`.

## References

* S.-H. Ng, P. Schauenburg, *Frobenius–Schur indicators and exponents of spherical categories*,
  Adv. Math. **211** (2007), 34–71, [arXiv:math/0601012](https://arxiv.org/abs/math/0601012), §4,
  where the case of powers of the twist is proved by other means
* M. Müger, *From subfactors to categories and topology II: The quantum double of tensor
  categories and subfactors*, J. Pure Appl. Algebra **180** (2003), 159–219
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ExactPairing TauCeti

universe w v u

namespace CategoryTheory.Center

attribute [local instance] Abelian.hasFiniteBiproducts

section Summand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The left trace of an endomorphism of `S ⊗ V ⊗ Sᘁ` which creates a strand `B` from `S` by `u`,
moves it past `V` by `g`, and absorbs it into `Sᘁ` by the mate of `w`. Closing `S` turns `u` into
a point of `B`, closing `V` leads `V` around this point, and closing `Sᘁ` is a right trace over
`S`. -/
private theorem leftTrace_whiskerRight_comp_whiskerLeft_mate {S B V : C}
    (u : S ⟶ S ⊗ B) (w : S ⊗ B ⟶ S) (g : B ⊗ V ⟶ V ⊗ B) :
    leftTrace (u ▷ (V ⊗ Sᘁ) ≫ (S ⊗ B) ◁ V ◁ (wᘁ ≫ (rightDualTensorIso S B).hom) ⊗≫
      S ◁ g ▷ (Bᘁ ⊗ Sᘁ) ⊗≫
        S ◁ V ◁ (@ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ▷ Sᘁ ≫ (λ_ _).hom)) =
      rightTrace ((ρ_ S).inv ≫ S ◁ leftPartialTrace ((ρ_ V).hom ≫ (λ_ V).inv ≫
        leftPartialTrace ((ρ_ S).hom ≫ u) ▷ V ≫ g) ≫ w) := by
  set t := leftPartialTrace ((ρ_ S).hom ≫ u) with ht
  let q := wᘁ ≫ (rightDualTensorIso S B).hom
  let e := @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) ▷ (Sᘁ : C) ≫ (λ_ _).hom
  set r := leftPartialTrace ((ρ_ V).hom ≫ (λ_ V).inv ≫ t ▷ V ≫ g) with hr
  let K : B ⊗ V ⊗ Sᘁ ⟶ V ⊗ Sᘁ := B ◁ V ◁ q ⊗≫ g ▷ (Bᘁ ⊗ Sᘁ) ⊗≫ V ◁ e
  have h₁ : u ▷ (V ⊗ Sᘁ) ≫ (S ⊗ B) ◁ V ◁ q ⊗≫ S ◁ g ▷ (Bᘁ ⊗ Sᘁ) ⊗≫ S ◁ V ◁ e =
      S ◁ (λ_ (V ⊗ (Sᘁ : C))).inv ≫ ((α_ S (𝟙_ C) (V ⊗ Sᘁ)).inv ≫ ((ρ_ S).hom ≫ u) ▷ (V ⊗ Sᘁ) ≫
        (α_ S B (V ⊗ Sᘁ)).hom) ≫ S ◁ K := by
    simp only [K]; monoidal
  have h₂ : (λ_ (V ⊗ (Sᘁ : C))).inv ≫ t ▷ (V ⊗ Sᘁ) ≫ K =
      V ◁ (λ_ (Sᘁ : C)).inv ≫ ((α_ V (𝟙_ C) (Sᘁ : C)).inv ≫
        ((ρ_ V).hom ≫ (λ_ V).inv ≫ t ▷ V ≫ g) ▷ (Sᘁ : C) ≫ (α_ V B (Sᘁ : C)).hom) ≫
          V ◁ (B ◁ q ≫ (α_ _ _ _).inv ≫ e) := by
    calc _ = (λ_ _).inv ≫ t ▷ (V ⊗ Sᘁ) ⊗≫ ((B ⊗ V) ◁ q ≫ g ▷ (Bᘁ ⊗ Sᘁ)) ⊗≫ V ◁ e := by
          simp only [K]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have h₃ : ((ρ_ S).inv ≫ S ◁ r ≫ w)ᘁ =
      (λ_ (Sᘁ : C)).inv ≫ r ▷ Sᘁ ≫ B ◁ q ≫ (α_ _ _ _).inv ≫ e := by
    rw [← Category.assoc, comp_rightAdjointMate, rightAdjointMate_rightUnitor_inv_comp_whiskerLeft]
    simp only [q, e]
    rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
    simp
  rw [h₁, leftTrace_tensorObj, leftPartialTrace_whiskerLeft_comp, leftPartialTrace_comp_whiskerLeft,
    leftPartialTrace_whiskerRight, ← ht, h₂, leftTrace_tensorObj, leftPartialTrace_whiskerLeft_comp,
    leftPartialTrace_comp_whiskerLeft, leftPartialTrace_whiskerRight, ← hr, ← h₃,
    leftTrace_rightAdjointMate]

end Summand

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)]

variable [PivotalCategory C]

/-- If the composite of `a` with the counit is the counit with a strand `B` led around the induced
object, then the component of `a` at `Y` is obtained from the end projection at `Y ⊗ B`. -/
private theorem f_comp_inductionEndπ_of_eq_coencircle {V B : C}
    (a : (induction k C).obj V ⟶ (induction k C).obj V) (g : B ⊗ V ⟶ V ⊗ B)
    (h : a.f ≫ (forgetInductionAdjunction k C).counit.app V =
      coencircle _ (B ◁ (forgetInductionAdjunction k C).counit.app V ≫ g)) (Y : C) :
    a.f ≫ inductionEndπ V Y = inductionEndπ V (Y ⊗ B) ≫
      ((Y ⊗ B) ◁ V ◁ (rightDualTensorIso Y B).hom ⊗≫ Y ◁ g ▷ (Bᘁ ⊗ Yᘁ) ⊗≫
        Y ◁ V ◁ (@ExactPairing.evaluation C _ _ (Bᘁ : C) B (pivotalExactPairing B) ▷ Yᘁ ≫
          (λ_ _).hom)) := by
  have h₁ := (Category.id_comp _).symm.trans
    (f_comp_inductionEndπ k (𝟙 ((induction k C).obj V)) (Category.id_comp _) (Y ⊗ B))
  exact ((f_comp_inductionEndπ k a h Y).trans
    (coevaluation_comp_β_hom_comp_whiskerLeft_coencircle _ _ g Y)).trans (congrArg (· ≫ _) h₁).symm

variable [Simple (𝟙_ C)]

omit [Fintype (SimpleClasses C)] in
/-- The contribution of a simple object `S`: for a basis `b` of `S ⟶ S ⊗ B` and an operator `R` on
`𝟙_ C ⟶ B`, closing `b i` to a point of `B`, applying `R`, and pairing with the dual basis gives
`d(S) d(Sᘁ)` times the trace of `R`. -/
private theorem sum_rightTrace_eq_trace_smul {S B : C} [Simple S] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι k (S ⟶ S ⊗ B)) (R : Module.End k (𝟙_ C ⟶ B)) :
    ∑ i, rightTrace ((ρ_ S).inv ≫ S ◁ R (leftPartialTrace ((ρ_ S).hom ≫ b i)) ≫ b.homDual i) =
      LinearMap.trace k _ R • (leftDim S ≫ rightDim S) := by
  let t : (S ⟶ S ⊗ B) →ₗ[k] (𝟙_ C ⟶ B) :=
    { toFun u := leftPartialTrace ((ρ_ S).hom ≫ u)
      map_add' u u' := by simp
      map_smul' c u := by simp }
  let j : (𝟙_ C ⟶ B) →ₗ[k] (S ⟶ S ⊗ B) :=
    { toFun x := (ρ_ S).inv ≫ S ◁ x
      map_add' u u' := by simp
      map_smul' c u := by simp }
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (leftDim S)
  -- Closing `S` after inserting a point multiplies the point by the scalar of `leftDim S`.
  have htj : t ∘ₗ j = c • LinearMap.id := by
    ext x
    simp only [t, j, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Iso.hom_inv_id_assoc,
      leftPartialTrace_whiskerLeft, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← hc]; simp
  have hT : LinearMap.trace k _ (j ∘ₗ R ∘ₗ t) = c * LinearMap.trace k _ R := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, htj,
      LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul]
  have hi (i) : rightTrace ((ρ_ S).inv ≫ S ◁ R (leftPartialTrace ((ρ_ S).hom ≫ b i)) ≫
      b.homDual i) = b.repr ((j ∘ₗ R ∘ₗ t) (b i)) i • rightDim S := by
    have : (j ∘ₗ R ∘ₗ t) (b i) ≫ b.homDual i = b.repr ((j ∘ₗ R ∘ₗ t) (b i)) i • 𝟙 _ :=
      b.comp_homDual _ i
    rw [← rightTrace_id, ← rightTrace_smul, ← this]
    simp [j, t]
  simp only [hi]
  rw [← Finset.sum_smul, ← hc, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm, ← hT,
    LinearMap.trace_eq_matrix_trace k b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- **The trace of a central endomorphism of an induced object, on one summand.** Let `a` be an
endomorphism in the centre of the object induced from `V`, whose composite with the counit is the
counit with a strand `B` led around the induced object and moved past `V` by `g : B ⊗ V ⟶ V ⊗ B`.
Then the left trace of the diagonal component of `a` at the summand `S ⊗ V ⊗ Sᘁ` is `d(S) d(Sᘁ)`
times the trace of the operator `R` on `𝟙_ C ⟶ B` which leads the strand `V` around a morphism
`x : 𝟙_ C ⟶ B` by `g`. -/
theorem leftTrace_ι_comp_f_comp_π_eq_trace_smul {V B : C}
    (a : (induction k C).obj V ⟶ (induction k C).obj V) (g : B ⊗ V ⟶ V ⊗ B)
    (h : a.f ≫ (forgetInductionAdjunction k C).counit.app V =
      coencircle _ (B ◁ (forgetInductionAdjunction k C).counit.app V ≫ g))
    (R : Module.End k (𝟙_ C ⟶ B)) (hR : ∀ x : 𝟙_ C ⟶ B,
      R x = leftPartialTrace ((ρ_ V).hom ≫ (λ_ V).inv ≫ x ▷ V ≫ g)) (S : SimpleClasses C) :
    leftTrace (biproduct.ι (inductionSummand V) S ≫ a.f ≫ biproduct.π (inductionSummand V) S) =
      LinearMap.trace k _ R • (leftDim S.repr ≫ rightDim S.repr) := by
  classical
  let b := Module.finBasis k (S.repr ⟶ S.repr ⊗ B)
  have hπ : a.f ≫ biproduct.π (inductionSummand V) S = _ :=
    (congrArg (a.f ≫ ·) (inductionEndπ_repr k V S).symm).trans
      (f_comp_inductionEndπ_of_eq_coencircle k a g h S.repr)
  have hexp : biproduct.ι (inductionSummand V) S ≫ a.f ≫ biproduct.π (inductionSummand V) S =
      ∑ i, (b i ▷ (V ⊗ (S.reprᘁ : C)) ≫
        (S.repr ⊗ B) ◁ V ◁ ((b.homDual i)ᘁ ≫ (rightDualTensorIso S.repr B).hom) ⊗≫
          S.repr ◁ g ▷ ((Bᘁ : C) ⊗ (S.reprᘁ : C)) ⊗≫ S.repr ◁ V ◁
            (@ExactPairing.evaluation C _ _ (Bᘁ : C) B (pivotalExactPairing B) ▷ (S.reprᘁ : C) ≫
              (λ_ _).hom)) := by
    refine (congrArg (biproduct.ι (inductionSummand V) S ≫ ·) hπ).trans ?_
    rw [ι_comp_inductionEndπ_assoc k V _ S b, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    monoidal
  rw [hexp, leftTrace_sum]
  simp only [leftTrace_whiskerRight_comp_whiskerLeft_mate, ← hR]
  exact sum_rightTrace_eq_trace_smul k b R

/-- **The trace of a central endomorphism of an induced object.** Let `a`, `g` and `R` be as in
`CategoryTheory.Center.leftTrace_ι_comp_f_comp_π_eq_trace_smul`: the composite of `a` with the
counit is the counit with a strand `B` led around the induced object and moved past `V` by `g`, and
`R` is the operator on `𝟙_ C ⟶ B` which leads the strand `V` around a morphism `x : 𝟙_ C ⟶ B` by
`g`. Then the left trace of `a` is the global dimension of `C` times the trace of `R`. -/
theorem leftTrace_f_eq_trace_smul_globalDim {V B : C}
    (a : (induction k C).obj V ⟶ (induction k C).obj V) (g : B ⊗ V ⟶ V ⊗ B)
    (h : a.f ≫ (forgetInductionAdjunction k C).counit.app V =
      coencircle _ (B ◁ (forgetInductionAdjunction k C).counit.app V ≫ g))
    (R : Module.End k (𝟙_ C ⟶ B)) (hR : ∀ x : 𝟙_ C ⟶ B,
      R x = leftPartialTrace ((ρ_ V).hom ≫ (λ_ V).inv ≫ x ▷ V ≫ g)) :
    leftTrace a.f = LinearMap.trace k _ R • globalDim C := by
  classical
  exact (leftTrace_biproduct _).trans <|
    (Finset.sum_congr rfl fun S _ ↦
      leftTrace_ι_comp_f_comp_π_eq_trace_smul k a g h R hR S).trans (by
        rw [globalDim_eq_sum_leftDim_comp_rightDim, Finset.smul_sum])

/-- Let `a`, `g` and `R` be as in
`CategoryTheory.Center.leftTrace_ι_comp_f_comp_π_eq_trace_smul`. Then the trace of `R` is the left
trace of the diagonal component of `a` at the summand of the tensor unit. So `a` determines the
trace of `R`, also if the global dimension of `C` is zero. -/
theorem trace_smul_id_eq_leftTrace_ι_comp_f_comp_π {V B : C}
    (a : (induction k C).obj V ⟶ (induction k C).obj V) (g : B ⊗ V ⟶ V ⊗ B)
    (h : a.f ≫ (forgetInductionAdjunction k C).counit.app V =
      coencircle _ (B ◁ (forgetInductionAdjunction k C).counit.app V ≫ g))
    (R : Module.End k (𝟙_ C ⟶ B)) (hR : ∀ x : 𝟙_ C ⟶ B,
      R x = leftPartialTrace ((ρ_ V).hom ≫ (λ_ V).inv ≫ x ▷ V ≫ g)) :
    LinearMap.trace k _ R • 𝟙 (𝟙_ C) =
      leftTrace (biproduct.ι (inductionSummand V) (SimpleClasses.classOf (𝟙_ C)) ≫ a.f ≫
        biproduct.π (inductionSummand V) (SimpleClasses.classOf (𝟙_ C))) := by
  let i := SimpleClasses.classOfReprIso (𝟙_ C)
  rw [leftTrace_ι_comp_f_comp_π_eq_trace_smul k a g h R hR, leftDim_congr i, rightDim_congr i,
    leftDim_unit, rightDim_unit, Category.id_comp]

/-- Let `g` and `R` be as in `CategoryTheory.Center.leftTrace_ι_comp_f_comp_π_eq_trace_smul`, for
the identity of the object induced from `V`: leading the strand `B` around the induced object does
not change the counit. Then the trace of `R` is the left dimension of `V`. This is the trace formula
on the summand of the tensor unit, so the global dimension of `C` may be zero. -/
theorem trace_smul_id_eq_leftDim_of_counit_eq_coencircle {V B : C} (g : B ⊗ V ⟶ V ⊗ B)
    (h : (forgetInductionAdjunction k C).counit.app V =
      coencircle _ (B ◁ (forgetInductionAdjunction k C).counit.app V ≫ g))
    (R : Module.End k (𝟙_ C ⟶ B)) (hR : ∀ x : 𝟙_ C ⟶ B,
      R x = leftPartialTrace ((ρ_ V).hom ≫ (λ_ V).inv ≫ x ▷ V ≫ g)) :
    LinearMap.trace k _ R • 𝟙 (𝟙_ C) = leftDim V := by
  let S := SimpleClasses.classOf (𝟙_ C)
  let i : S.repr ≅ 𝟙_ C := SimpleClasses.classOfReprIso (𝟙_ C)
  -- The morphism underlying `𝟙` in the centre is `𝟙` in `C`, and the object underlying the induced
  -- object is the biproduct of the summands, both by definition. `rw` does not see the second.
  have hid : biproduct.ι (inductionSummand V) S ≫ (𝟙 ((induction k C).obj V) : _ ⟶ _).f ≫
      biproduct.π (inductionSummand V) S = 𝟙 (S.repr ⊗ V ⊗ S.reprᘁ) :=
    (congrArg (biproduct.ι (inductionSummand V) S ≫ ·) (Category.id_comp _)).trans
      (biproduct.ι_π_self _ _)
  rw [trace_smul_id_eq_leftTrace_ι_comp_f_comp_π k (𝟙 ((induction k C).obj V)) g
    ((Category.id_comp _).trans h) R hR, hid, leftTrace_id, leftDim_tensor_eq_comp_of_simple k,
    leftDim_tensor_eq_comp_of_simple k, leftDim_rightDual, leftDim_congr i, rightDim_congr i,
    leftDim_unit, rightDim_unit, Category.comp_id, Category.id_comp]

end CategoryTheory.Center
