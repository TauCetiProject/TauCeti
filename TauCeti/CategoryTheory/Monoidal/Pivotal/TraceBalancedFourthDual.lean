/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.NormalizedDualComparison
public import TauCeti.CategoryTheory.Monoidal.Rigid.IteratedDual

/-!
# Trace-balanced fourth-dual comparisons

The natural fourth-dual construction from `TauCeti.fourthDualNatIsoOfDoubleDual` specializes
to the normalized double-dual comparison. On simple objects its inverse balances the two
double-dual traces. These equations on simple representatives determine the whole natural
isomorphism uniquely. Forward components satisfy scalar and unitor forms of the trace equation
for any simple-object double-dual comparison. Monoidality is not asserted.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Theorems 7.19.1 and 7.21.7
* P. Etingof, D. Nikshych, V. Ostrik, *An analogue of Radford's S⁴ formula for finite tensor
  categories*, Int. Math. Res. Not. 2004, no. 54,
  [arXiv:math/0404504](https://arxiv.org/abs/math/0404504), Theorem 7.3
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u w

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
noncomputable def traceBalancedFourthDualIso (X : C) [Simple X] :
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
theorem doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualIso_inv
    (X : C) [Simple X] (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace ((fᘁᘁ ≫ (traceBalancedFourthDualIso k X).inv)ᘁ) =
      doubleDualTrace f := by
  let a := normalizedDoubleDualIso k X
  obtain ⟨γ, hγ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace a.hom)
  obtain ⟨r, hf⟩ := exists_eq_smul_hom_of_simple k a f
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
  obtain ⟨s, hinv⟩ := exists_eq_smul_inv_of_simple k b e.inv
  have h := he (normalizedDoubleDualIso k X).hom
  have hb : doubleDualTrace (((normalizedDoubleDualIso k X).homᘁᘁ ≫ b.inv)ᘁ) =
      doubleDualTrace (normalizedDoubleDualIso k X).hom :=
    doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualIso_inv k X _
  rw [hinv, Linear.comp_smul, rightAdjointMate_smul, doubleDualTrace_smul, hb] at h
  have htrace : doubleDualTrace (normalizedDoubleDualIso k X).hom ≠ 0 :=
    (isIso_iff_ne_zero _).mp (isIso_doubleDualTrace k _)
  rw [smul_left_injective k htrace (h.trans (one_smul k _).symm), one_smul] at hinv
  exact Iso.ext ((Iso.inv_eq_inv _ _).mp hinv)

/-- The trace-balanced comparisons arise from a natural isomorphism on the whole category. -/
noncomputable def traceBalancedFourthDualNatIso :
    𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C :=
  fourthDualNatIsoOfDoubleDual (normalizedDoubleDualNatIso k)

/-- On every simple object the natural comparison is the trace-balanced comparison. -/
theorem traceBalancedFourthDualNatIso_app_simple (X : C) [Simple X] :
    (traceBalancedFourthDualNatIso k (C := C)).app X = traceBalancedFourthDualIso k X := by
  apply Iso.ext
  simp only [Iso.app_hom, traceBalancedFourthDualNatIso,
    fourthDualNatIsoOfDoubleDual_hom_app,
    normalizedDoubleDualNatIso_hom_app_simple, normalizedDoubleDualNatIso_inv_app_simple,
    traceBalancedFourthDualIso_hom]
  -- The remaining equality identifies functor-composite objects with the fourth right dual.
  rfl

/-- The forward natural component on a simple object is the trace-balanced comparison. -/
@[simp] theorem traceBalancedFourthDualNatIso_hom_app_simple (X : C) [Simple X] :
    (traceBalancedFourthDualNatIso k (C := C)).hom.app X =
      (traceBalancedFourthDualIso k X).hom :=
  congrArg Iso.hom (traceBalancedFourthDualNatIso_app_simple k X)

/-- The inverse natural component on a simple object is the trace-balanced inverse. -/
@[simp] theorem traceBalancedFourthDualNatIso_inv_app_simple (X : C) [Simple X] :
    (traceBalancedFourthDualNatIso k (C := C)).inv.app X =
      (traceBalancedFourthDualIso k X).inv :=
  congrArg Iso.inv (traceBalancedFourthDualNatIso_app_simple k X)

/-- The natural fourth-dual comparison satisfies the trace equation on every simple object. -/
theorem doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualNatIso_inv_app
    (X : C) [Simple X] (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace ((fᘁᘁ ≫ (traceBalancedFourthDualNatIso k (C := C)).inv.app X)ᘁ) =
      doubleDualTrace f := by
  rw [traceBalancedFourthDualNatIso_inv_app_simple]
  exact doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualIso_inv k X f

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
  rw [traceBalancedFourthDualNatIso_hom_app_simple]
  rw [← Iso.app_hom]
  exact congrArg Iso.hom (eq_traceBalancedFourthDualIso k S.repr (a.app S.repr) (ha S))

/-- For any simple-object comparison, its two trace scalars characterize the fourth-dual map. -/
theorem traceBalancedFourthDualIso_hom_of_comparison_trace (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ δ : k)
    (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C))
    (hδ : doubleDualTrace (rightAdjointMate a.inv) = δ • 𝟙 (𝟙_ C)) :
    γ • (traceBalancedFourthDualIso k X).hom =
      δ • (a.hom ≫ rightAdjointMate (rightAdjointMate a.hom)) := by
  let b := normalizedDoubleDualIso k X
  obtain ⟨r, hhom⟩ := exists_eq_smul_hom_of_simple k b a.hom
  obtain ⟨s, hinv⟩ := exists_eq_smul_inv_of_simple k b a.inv
  have hrs : r * s = 1 := by
    apply smul_left_injective k (id_ne_zero X)
    calc
      (r * s) • 𝟙 X = (r • b.hom) ≫ (s • b.inv) := by
        simp [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
      _ = 𝟙 X := by rw [← hhom, ← hinv, Iso.hom_inv_id]
      _ = 1 • 𝟙 X := (one_smul k _).symm
  obtain ⟨β, hβ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace b.hom)
  have hβ0 : β ≠ 0 := doubleDualTrace_scalar_ne_zero k X b β hβ.symm
  have hγ' : γ = r * β := by
    apply smul_id_unit_injective k (C := C)
    rw [← hγ, hhom, doubleDualTrace_smul, hβ.symm, smul_smul]
  have hδ' : δ = s := by
    apply smul_id_unit_injective k (C := C)
    rw [← hδ, hinv, rightAdjointMate_smul, doubleDualTrace_smul]
    simp [b]
  rw [hγ', hδ', traceBalancedFourthDualIso_hom_of_trace k X β hβ.symm, hhom]
  simp only [rightAdjointMate_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  congr 1
  calc
    (r * β) * β⁻¹ = r := by rw [mul_assoc, mul_inv_cancel₀ hβ0, mul_one]
    _ = s * (r * r) := by rw [← mul_assoc, mul_comm s r, hrs, one_mul]

/-- The canonical trace characterization uses unit endomorphisms acting through unitors,
so it does not require choosing their scalar coordinates. -/
theorem traceBalancedFourthDualNatIso_hom_app_eq_of_trace (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) :
    (λ_ X).inv ≫ (doubleDualTrace a.hom ▷ X) ≫ (λ_ X).hom ≫
        (traceBalancedFourthDualNatIso k (C := C)).hom.app X =
      (λ_ X).inv ≫ (doubleDualTrace (rightAdjointMate a.inv) ▷ X) ≫ (λ_ X).hom ≫
        (a.hom ≫ rightAdjointMate (rightAdjointMate a.hom)) := by
  obtain ⟨γ, hγ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace a.hom)
  obtain ⟨δ, hδ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace (rightAdjointMate a.inv))
  have h := traceBalancedFourthDualIso_hom_of_comparison_trace k X a γ δ hγ.symm hδ.symm
  rw [traceBalancedFourthDualNatIso_hom_app_simple]
  -- The natural component has a functor-composite codomain, whereas the trace formula
  -- uses an iterated right dual. Give the scaled equation that concrete codomain first.
  have hscaled :
      (λ_ X).inv ≫ (doubleDualTrace a.hom ▷ X) ≫ (λ_ X).hom ≫
          (traceBalancedFourthDualIso k X).hom =
        (λ_ X).inv ≫ (doubleDualTrace (rightAdjointMate a.inv) ▷ X) ≫ (λ_ X).hom ≫
          (a.hom ≫ rightAdjointMate (rightAdjointMate a.hom)) := by
    simpa [hγ.symm, hδ.symm, Linear.comp_smul, Linear.smul_comp] using h
  exact hscaled

end TauCeti
