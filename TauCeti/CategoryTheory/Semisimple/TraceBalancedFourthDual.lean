/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.NormalizedDualComparison

/-!
# Trace-balanced fourth-dual comparisons

Normalized comparisons on a simple object and its right dual determine an isomorphism
to its fourth right dual. Its inverse balances the two double-dual traces.
This construction does not yet identify a monoidal Radford comparison.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u w

/-- A natural double-dual comparison induces a natural fourth-dual comparison by taking
inverse right-adjoint mates at right duals. No monoidality hypothesis is used. -/
@[expose] noncomputable def fourthDualNatIsoOfDoubleDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) :
    𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C :=
  NatIso.ofComponents
    (fun X ↦ (a.app X : X ≅ (Xᘁ : C)ᘁ) ≪≫
      Iso.rightAdjointMate (X := (((Xᘁ : C)ᘁ : C)ᘁ)) (Y := (Xᘁ : C))
        (a.app (Xᘁ : C)).symm)
    (fun {X Y} (f : X ⟶ Y) ↦ by
      erw [Iso.trans_hom, Iso.trans_hom, Iso.rightAdjointMate_hom,
        Iso.rightAdjointMate_hom, Iso.symm_hom, Iso.symm_hom]
      let ax : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
      let ay : Y ⟶ (Yᘁ : C)ᘁ := a.hom.app Y
      let ux : (((Xᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) := a.inv.app (Xᘁ : C)
      let uy : (((Yᘁ : C)ᘁ : C)ᘁ) ⟶ (Yᘁ : C) := a.inv.app (Yᘁ : C)
      have h0 : fᘁᘁᘁ ≫ ux = uy ≫ fᘁ := a.inv.naturality (rightAdjointMate f)
      have h := congrArg
        (fun g : (((Yᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) ↦ rightAdjointMate g) h0
      simp only [comp_rightAdjointMate] at h
      have ha : f ≫ ay = ax ≫ fᘁᘁ := a.hom.naturality f
      change f ≫ ay ≫ uyᘁ = (ax ≫ uxᘁ) ≫ fᘁᘁᘁᘁ
      rw [← Category.assoc, ha, Category.assoc, ← h, ← Category.assoc])

/-- The fourth-dual construction has the prescribed component isomorphisms. -/
@[simp] theorem fourthDualNatIsoOfDoubleDual_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).app X =
      (a.app X : X ≅ (Xᘁ : C)ᘁ) ≪≫
        Iso.rightAdjointMate (X := (((Xᘁ : C)ᘁ : C)ᘁ)) (Y := (Xᘁ : C))
        (a.app (Xᘁ : C)).symm := rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- The inverse normalized comparison on the right dual has the reciprocal trace scalar. -/
theorem normalizedDoubleDualIso_rightDual_inv_of_trace (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : k) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    (normalizedDoubleDualIso k (Xᘁ : C)).inv = γ⁻¹ • a.homᘁ := by
  have hγ0 := doubleDualTrace_scalar_ne_zero k X a γ hγ
  apply (cancel_mono (normalizedDoubleDualIso k (Xᘁ : C)).hom).1
  rw [Iso.inv_hom_id, normalizedDoubleDualIso_rightDual_hom_of_trace k X a γ hγ]
  simp [← comp_rightAdjointMate, smul_smul, hγ0]

/-- The normalized comparison followed by the inverse mate of the dual comparison. -/
@[expose] noncomputable def traceBalancedFourthDualIso (X : C) [Simple X] :
    X ≅ (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ :=
  normalizedDoubleDualIso k X ≪≫
    (normalizedDoubleDualIso k (Xᘁ : C)).symm.rightAdjointMate

/-- The forward fourth-dual comparison is a composite of two normalized comparisons. -/
@[simp] theorem traceBalancedFourthDualIso_hom (X : C) [Simple X] :
    (traceBalancedFourthDualIso k X).hom =
      (normalizedDoubleDualIso k X).hom ≫ (normalizedDoubleDualIso k (Xᘁ : C)).invᘁ := by
  simp [traceBalancedFourthDualIso, Iso.rightAdjointMate_hom]

/-- The inverse fourth-dual comparison is the opposite composite of their inverses. -/
@[simp] theorem traceBalancedFourthDualIso_inv (X : C) [Simple X] :
    (traceBalancedFourthDualIso k X).inv =
      (normalizedDoubleDualIso k (Xᘁ : C)).homᘁ ≫ (normalizedDoubleDualIso k X).inv := by
  simp [traceBalancedFourthDualIso, Iso.rightAdjointMate_inv]

/-- The fourth-dual comparison divides the square of the normalized comparison by its trace. -/
theorem traceBalancedFourthDualIso_hom_of_trace (X : C) [Simple X] (γ : k)
    (hγ : doubleDualTrace (normalizedDoubleDualIso k X).hom = γ • 𝟙 (𝟙_ C)) :
    (traceBalancedFourthDualIso k X).hom =
      γ⁻¹ • ((normalizedDoubleDualIso k X).hom ≫ (normalizedDoubleDualIso k X).homᘁᘁ) := by
  rw [traceBalancedFourthDualIso_hom,
    normalizedDoubleDualIso_rightDual_inv_of_trace k X _ γ hγ,
    rightAdjointMate_smul, Linear.comp_smul]

/-- The inverse fourth-dual comparison multiplies the inverse square by the trace. -/
theorem traceBalancedFourthDualIso_inv_of_trace (X : C) [Simple X] (γ : k)
    (hγ : doubleDualTrace (normalizedDoubleDualIso k X).hom = γ • 𝟙 (𝟙_ C)) :
    (traceBalancedFourthDualIso k X).inv =
      γ • ((normalizedDoubleDualIso k X).invᘁᘁ ≫ (normalizedDoubleDualIso k X).inv) := by
  rw [traceBalancedFourthDualIso_inv,
    normalizedDoubleDualIso_rightDual_hom_of_trace k X _ γ hγ,
    rightAdjointMate_smul, Linear.smul_comp]

/-- Transporting the double dual of any comparison back along the fourth-dual inverse
balances its trace with the trace of its right adjoint mate. -/
theorem traceBalancedFourthDualIso_trace (X : C) [Simple X] (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace ((fᘁᘁ ≫ (traceBalancedFourthDualIso k X).inv)ᘁ) =
      doubleDualTrace f := by
  let a := normalizedDoubleDualIso k X
  obtain ⟨γ, hγ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace a.hom)
  obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k (f ≫ a.inv)
  have hf : f = r • a.hom := by
    rw [← Category.comp_id f, ← a.inv_hom_id, ← Category.assoc, ← hr,
      Linear.smul_comp, Category.id_comp]
  rw [hf, traceBalancedFourthDualIso_inv_of_trace k X γ hγ.symm]
  simp [rightAdjointMate_smul, ← Category.assoc, ← comp_rightAdjointMate,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv, hγ.symm, a,
    smul_smul, mul_comm]

/-- The trace equation for all comparisons determines the fourth-dual isomorphism uniquely. -/
theorem eq_traceBalancedFourthDualIso (X : C) [Simple X]
    (e : X ≅ (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ)
    (he : ∀ f : X ⟶ (Xᘁ : C)ᘁ,
      doubleDualTrace ((fᘁᘁ ≫ e.inv)ᘁ) = doubleDualTrace f) :
    e = traceBalancedFourthDualIso k X := by
  let b := traceBalancedFourthDualIso k X
  obtain ⟨s, hs⟩ := endomorphism_simple_eq_smul_id k (b.hom ≫ e.inv)
  have hinv : e.inv = s • b.inv := by
    rw [← Category.id_comp e.inv, ← b.inv_hom_id, Category.assoc, ← hs,
      Linear.comp_smul, Category.comp_id]
  have h := he (normalizedDoubleDualIso k X).hom
  have hb : doubleDualTrace (((normalizedDoubleDualIso k X).homᘁᘁ ≫ b.inv)ᘁ) =
      doubleDualTrace (normalizedDoubleDualIso k X).hom :=
    traceBalancedFourthDualIso_trace k X _
  rw [hinv, Linear.comp_smul, rightAdjointMate_smul, doubleDualTrace_smul, hb] at h
  have htrace : doubleDualTrace (normalizedDoubleDualIso k X).hom ≠ 0 :=
    (isIso_iff_ne_zero _).mp (isIso_doubleDualTrace k _)
  rw [smul_left_injective k htrace (h.trans (one_smul k _).symm), one_smul] at hinv
  exact Iso.ext ((Iso.inv_eq_inv _ _).mp hinv)

/-- The trace-balanced comparisons arise from a natural isomorphism on the whole category. -/
@[expose] noncomputable def traceBalancedFourthDualNatIso :
    𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C :=
  fourthDualNatIsoOfDoubleDual (normalizedDoubleDualNatIso k)

/-- On every simple object the natural comparison is the trace-balanced comparison. -/
@[simp] theorem traceBalancedFourthDualNatIso_app_simple (X : C) [Simple X] :
    (traceBalancedFourthDualNatIso k (C := C)).app X = traceBalancedFourthDualIso k X := by
  erw [traceBalancedFourthDualNatIso, fourthDualNatIsoOfDoubleDual_app,
    normalizedDoubleDualNatIso_app_simple k X,
    normalizedDoubleDualNatIso_app_simple k (Xᘁ : C)]
  erw [traceBalancedFourthDualIso]
  rfl

/-- The natural fourth-dual comparison satisfies the trace equation on every simple object. -/
theorem traceBalancedFourthDualNatIso_trace (X : C) [Simple X] (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace ((fᘁᘁ ≫ (traceBalancedFourthDualNatIso k (C := C)).inv.app X)ᘁ) =
      doubleDualTrace f := by
  change doubleDualTrace ((fᘁᘁ ≫ ((traceBalancedFourthDualNatIso k).app X).inv)ᘁ) = _
  rw [traceBalancedFourthDualNatIso_app_simple]
  exact traceBalancedFourthDualIso_trace k X f

/-- The trace equations on simple classes characterize the whole natural comparison. -/
theorem eq_traceBalancedFourthDualNatIso
    (a : 𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C)
    (ha : ∀ S : SimpleClasses C, ∀ f : S.repr ⟶ (S.reprᘁ : C)ᘁ,
      doubleDualTrace ((fᘁᘁ ≫ a.inv.app S.repr)ᘁ) = doubleDualTrace f) :
    a = traceBalancedFourthDualNatIso k := by
  apply Iso.ext
  apply natTrans_ext_of_representatives (SimpleClasses.repr (C := C))
    SimpleClasses.classOf (fun S _ ↦ (SimpleClasses.classOfReprIso S).symm)
  intro S
  change (a.app S.repr).hom = ((traceBalancedFourthDualNatIso k).app S.repr).hom
  rw [traceBalancedFourthDualNatIso_app_simple]
  exact congrArg Iso.hom (eq_traceBalancedFourthDualIso k S.repr (a.app S.repr) (ha S))

end TauCeti
