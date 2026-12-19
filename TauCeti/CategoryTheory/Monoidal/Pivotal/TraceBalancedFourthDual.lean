/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.DoubleDualTensorTrace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.NormalizedDualComparison
public import TauCeti.CategoryTheory.Monoidal.Rigid.IteratedDual

/-!
# Trace-balanced fourth-dual comparisons

The natural fourth-dual construction from `TauCeti.fourthDualNatIsoOfDoubleDual` specializes
to the normalized double-dual comparison. On simple objects its inverse balances the two
double-dual traces. These equations on simple representatives determine the whole natural
isomorphism uniquely. Forward components satisfy scalar and unitor forms of the trace equation
for any simple-object double-dual comparison. The inverse trace equation extends to every
object by finite semisimple decomposition. Both forward and inverse equations extend to every
object. Its unit component is
the fourth-dual unit comparison. The tensor candidate satisfies the universal trace
equation exactly when the comparison is monoidal; monoidality is not assumed.
The trace equations on all objects characterize each inverse component among arbitrary
comparison morphisms, and the whole inverse among natural transformations, without assuming
that the candidate maps are invertible.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Theorems 7.19.1 and 7.21.7
* P. Etingof, D. Nikshych, V. Ostrik, *An analogue of Radford's S⁴ formula for finite tensor
  categories*, Int. Math. Res. Not. 2004, no. 54,
  [arXiv:math/0404504](https://arxiv.org/abs/math/0404504), Theorem 7.3
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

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

/-- The natural comparison is the generic fourth-dual comparison of the normalized double dual. -/
theorem traceBalancedFourthDualNatIso_eq :
    traceBalancedFourthDualNatIso k (C := C) =
      fourthDualNatIsoOfDoubleDual (normalizedDoubleDualNatIso k) := by
  rw [traceBalancedFourthDualNatIso]

/-- On every simple object the natural comparison is the trace-balanced comparison. -/
theorem traceBalancedFourthDualNatIso_app_simple (X : C) [Simple X] :
    (traceBalancedFourthDualNatIso k (C := C)).app X = traceBalancedFourthDualIso k X := by
  apply Iso.ext
  simp only [Iso.app_hom, traceBalancedFourthDualNatIso_eq,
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
private theorem simple_fourthDual_trace
    (X : C) [Simple X] (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace ((fᘁᘁ ≫ (traceBalancedFourthDualNatIso k (C := C)).inv.app X)ᘁ) =
      doubleDualTrace f := by
  rw [traceBalancedFourthDualNatIso_inv_app_simple]
  exact doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualIso_inv k X f

private theorem fourthDual_trace_of_projection {X S : C} [Simple S]
    (p : X ⟶ S) (s : S ⟶ X) (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace (((p ≫ s ≫ f)ᘁᘁ ≫
      (traceBalancedFourthDualNatIso k (C := C)).inv.app X)ᘁ) =
        doubleDualTrace (p ≫ s ≫ f) := by
  -- Typed components hide the composite-functor object aliases from rewriting.
  let c : (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ X :=
    (traceBalancedFourthDualNatIso k (C := C)).inv.app X
  let d : (((Sᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ S :=
    (traceBalancedFourthDualNatIso k (C := C)).inv.app S
  let b : (Xᘁ : C)ᘁ ⟶ X := fᘁᘁ ≫ c
  -- Fold the typed inverse component c into the trace before using naturality.
  change doubleDualTrace (((p ≫ s ≫ f)ᘁᘁ ≫ c)ᘁ) = doubleDualTrace (p ≫ s ≫ f)
  have hn : pᘁᘁᘁᘁ ≫ d = c ≫ p :=
    (traceBalancedFourthDualNatIso k (C := C)).inv.naturality p
  have hl : (p ≫ s ≫ f)ᘁᘁ ≫ c = pᘁᘁ ≫ sᘁᘁ ≫ b := by
    simp only [comp_rightAdjointMate, Category.assoc]
    -- The remaining equation expands the typed abbreviation b for the inverse component.
    rfl
  have hr : (s ≫ f ≫ pᘁᘁ)ᘁᘁ ≫ d = sᘁᘁ ≫ b ≫ p := by
    simp only [comp_rightAdjointMate, Category.assoc]
    rw [hn]
    simp only [b, Category.assoc]
  calc
    _ = doubleDualTrace (((s ≫ f ≫ pᘁᘁ)ᘁᘁ ≫ d)ᘁ) := by
      rw [hl, hr]
      simpa only [comp_rightAdjointMate, Category.assoc] using
        (doubleDualTrace_comm (rightAdjointMate p)
          (rightAdjointMate (sᘁᘁ ≫ b))).symm
    _ = doubleDualTrace (s ≫ f ≫ pᘁᘁ) := simple_fourthDual_trace k S _
    _ = doubleDualTrace (p ≫ s ≫ f) :=
      by simpa only [Category.assoc] using (doubleDualTrace_comm p (s ≫ f)).symm

/-- The natural fourth-dual comparison satisfies the trace equation on every object,
including arbitrary finite direct sums of simple objects. -/
theorem doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualNatIso_inv_app
    (X : C) (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace ((fᘁᘁ ≫ (traceBalancedFourthDualNatIso k (C := C)).inv.app X)ᘁ) =
      doubleDualTrace f := by
  classical
  obtain ⟨ι, _, A, hA, _, ⟨e⟩⟩ :=
    IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let (i : ι) : Simple (A i) := hA i
  let p (i : ι) : X ⟶ A i := e.hom ≫ Limits.biproduct.π A i
  let s (i : ι) : A i ⟶ X := Limits.biproduct.ι A i ≫ e.inv
  have hid : (∑ i, p i ≫ s i) = 𝟙 X := by
    calc
      _ = e.hom ≫ (∑ i, Limits.biproduct.π A i ≫ Limits.biproduct.ι A i) ≫ e.inv := by
        simp only [p, s, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 X := by simp
  have hsum : f = ∑ i, p i ≫ s i ≫ f := by
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, hid, Category.id_comp]
  rw [hsum]
  simp only [rightAdjointMate_sum, doubleDualTrace_sum]
  -- The inverse component uses composite functor objects; distributing the sum needs
  -- explicit unfolding of their iterated-dual aliases.
  erw [Preadditive.sum_comp, rightAdjointMate_sum, doubleDualTrace_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact fourthDual_trace_of_projection k (p i) (s i) f

/-- The trace equations on simple classes characterize the whole natural comparison. -/
theorem eq_traceBalancedFourthDualNatIso
    (a : 𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C)
    (ha : ∀ S : SimpleClasses C, ∀ f : S.repr ⟶ (S.reprᘁ : C)ᘁ,
      doubleDualTrace ((fᘁᘁ ≫ a.inv.app S.repr)ᘁ) = doubleDualTrace f) :
    a = traceBalancedFourthDualNatIso k := by
  apply Iso.ext
  let : Limits.HasFiniteBiproducts C := CategoryTheory.Abelian.hasFiniteBiproducts
  let : (Pi.eval (fun _ : Unit ↦ C) ()).Multilinear k :=
    { map_update_add := by intros; simp [Pi.eval]
      map_update_smul := by intros; simp [Pi.eval] }
  have h : Functor.whiskerLeft (Pi.eval (fun _ : Unit ↦ C) ()) a.hom =
      Functor.whiskerLeft (Pi.eval (fun _ : Unit ↦ C) ())
        (traceBalancedFourthDualNatIso k).hom := by
    apply (IsSplitSimpleFamily.natTransEquiv _ _
      (fun _ : Unit ↦ isSplitSimpleFamily_simpleClasses k)).injective
    funext s
    rw [IsSplitSimpleFamily.natTransEquiv_apply, IsSplitSimpleFamily.natTransEquiv_apply]
    change a.hom.app (s ()).repr = (traceBalancedFourthDualNatIso k).hom.app (s ()).repr
    rw [traceBalancedFourthDualNatIso_hom_app_simple, ← Iso.app_hom]
    exact congrArg Iso.hom
      (eq_traceBalancedFourthDualIso k (s ()).repr (a.app (s ()).repr) (ha (s ())))
  apply NatTrans.ext
  funext X
  exact congrArg (fun t ↦ t.app (fun _ : Unit ↦ X)) h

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
    apply smul_left_injective k (id_ne_zero (𝟙_ C))
    change γ • 𝟙 (𝟙_ C) = (r * β) • 𝟙 (𝟙_ C)
    rw [← hγ, hhom, doubleDualTrace_smul, hβ.symm, smul_smul]
  have hδ' : δ = s := by
    apply smul_left_injective k (id_ne_zero (𝟙_ C))
    change δ • 𝟙 (𝟙_ C) = s • 𝟙 (𝟙_ C)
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

/-- At the unit, the trace-balanced comparison is the fourth-dual unit isomorphism. -/
@[simp] theorem traceBalancedFourthDualIso_unit :
    traceBalancedFourthDualIso k (𝟙_ C) =
      Functor.Monoidal.εIso (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) := by
  symm
  apply eq_traceBalancedFourthDualIso k (𝟙_ C)
  intro f
  let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  let e : 𝟙_ C ⟶ ((𝟙_ C)ᘁ : C)ᘁ := ε (doubleRightDualFunctor C)
  let i : ((𝟙_ C)ᘁ : C)ᘁ ⟶ 𝟙_ C := η (doubleRightDualFunctor C)
  have hei : e ≫ i = 𝟙 (𝟙_ C) := Functor.Monoidal.ε_η (doubleRightDualFunctor C)
  have he : doubleDualTrace e = 𝟙 (𝟙_ C) :=
    doubleDualTrace_doubleRightDualFunctor_ε (C := C)
  have hi : doubleDualTrace (rightAdjointMate i) = 𝟙 (𝟙_ C) := by
    -- Identify the local unit inverse and the chosen RightRigidCategory dual instances
    -- with those in the public unit-trace lemma.
    change doubleDualTrace (@rightAdjointMate C _ _ _ _
      (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _)
      (η (doubleRightDualFunctor C))) = 𝟙 (𝟙_ C)
    exact doubleDualTrace_rightAdjointMate_doubleRightDualFunctor_η (C := C)
  obtain ⟨r, hr⟩ := exists_eq_smul_hom_of_simple k
    (Functor.Monoidal.εIso (doubleRightDualFunctor C)) f
  have hf : f = r • e := hr
  -- The composite functor objects differ definitionally from the iterated duals.
  -- Expand its unit inverse and the double-dual map at that concrete carrier.
  erw [hf, Functor.Monoidal.εIso_inv, Functor.OplaxMonoidal.comp_η,
    doubleRightDualFunctor_map]
  -- Fold the typed local unit maps e and i after the composite map expansion.
  change doubleDualTrace (((r • e)ᘁᘁ ≫ iᘁᘁ ≫ i)ᘁ) = doubleDualTrace (r • e)
  simp only [rightAdjointMate_smul, Linear.smul_comp, ← Category.assoc,
    ← comp_rightAdjointMate, hei, rightAdjointMate_id, Category.id_comp,
    doubleDualTrace_smul, hi, he]

/-- The canonical natural fourth-dual comparison satisfies unit compatibility. -/
theorem traceBalancedFourthDualNatIso_hom_app_unit :
    (traceBalancedFourthDualNatIso k (C := C)).hom.app (𝟙_ C) =
      ε (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) := by
  rw [traceBalancedFourthDualNatIso_hom_app_simple, traceBalancedFourthDualIso_unit,
    Functor.Monoidal.εIso_hom]

/-- The inverse trace equation determines the fourth-dual inverse component on every
object, even among comparison morphisms that are not assumed to be isomorphisms. -/
theorem eq_traceBalancedFourthDualNatIso_inv_app_of_forall_trace
    (X : C) (a : (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ X)
    (ha : ∀ f : X ⟶ (Xᘁ : C)ᘁ, doubleDualTrace ((fᘁᘁ ≫ a)ᘁ) = doubleDualTrace f) :
    a = (traceBalancedFourthDualNatIso k (C := C)).inv.app X := by
  -- The natural inverse uses composite functor objects; the pairing uses iterated duals.
  let c : (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ X :=
    (traceBalancedFourthDualNatIso k (C := C)).inv.app X
  -- The typed map c is the inverse natural component at the concrete fourth dual.
  change a = c
  apply rightAdjointMate_injective
  apply eq_of_forall_doubleDualTrace_comp_eq_left k
  intro b
  let u : (Xᘁ : C)ᘁ ⟶ (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ :=
    (rightDualFunctor C).preimage (X := (Xᘁ : C)ᘁ)
      (Y := (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ) b.op.mop
  have hu : uᘁ = b := by
    have hh := (rightDualFunctor C).map_preimage (X := (Xᘁ : C)ᘁ)
      (Y := (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ) b.op.mop
    -- The right-dual functor expresses mates in the opposite monoidal-opposite category.
    change uᘁ.op.mop = b.op.mop at hh
    exact congrArg (fun z ↦ z.unmop.unop) hh
  let f : X ⟶ (Xᘁ : C)ᘁ :=
    (doubleRightDualFunctor C).preimage (X := X) (Y := (Xᘁ : C)ᘁ) u
  have hf : fᘁᘁ = u := doubleRightDualFunctor_map_preimage u
  rw [← hu, ← hf, ← comp_rightAdjointMate, ← comp_rightAdjointMate]
  have hc :=
    doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualNatIso_inv_app
      k X f
  -- Fold the inverse component into c; the preceding trace theorem uses functor aliases.
  change doubleDualTrace ((fᘁᘁ ≫ c)ᘁ) = doubleDualTrace f at hc
  exact (ha f).trans hc.symm

/-- A natural transformation from the fourth right dual to the identity is determined
by the inverse trace equation on all objects; invertibility need not be assumed. -/
theorem eq_traceBalancedFourthDualNatIso_inv_of_forall_trace
    (b : doubleRightDualFunctor C ⋙ doubleRightDualFunctor C ⟶ 𝟭 C)
    (hb : ∀ (X : C) (f : X ⟶ (Xᘁ : C)ᘁ),
      doubleDualTrace ((fᘁᘁ ≫ b.app X)ᘁ) = doubleDualTrace f) :
    b = (traceBalancedFourthDualNatIso k (C := C)).inv := by
  ext X
  exact eq_traceBalancedFourthDualNatIso_inv_app_of_forall_trace k X (b.app X) (hb X)

/-- The trace-balanced fourth-dual comparison at the right dual is the mate of the
inverse comparison on the original object. -/
theorem traceBalancedFourthDualNatIso_app_rightDual (X : C) :
    (traceBalancedFourthDualNatIso k (C := C)).app (Xᘁ : C) =
      ((traceBalancedFourthDualNatIso k (C := C)).app X).symm.rightAdjointMate := by
  apply Iso.ext
  -- The mate isomorphism exposes its component through the dual-functor aliases.
  erw [Iso.rightAdjointMate_hom, Iso.symm_hom]
  change (traceBalancedFourthDualNatIso k (C := C)).hom.app (Xᘁ : C) =
    ((traceBalancedFourthDualNatIso k (C := C)).inv.app X)ᘁ
  exact fourthDualNatIsoOfDoubleDual_hom_app_rightDual (normalizedDoubleDualNatIso k) X

/-- The forward fourth-dual comparison balances the inverse trace on every object,
including arbitrary finite sums of simple objects. -/
theorem doubleDualTrace_traceBalancedFourthDualNatIso_hom_app_comp_rightAdjointMate_rightAdjointMate
    (X : C) (g : (Xᘁ : C)ᘁ ⟶ X) :
    doubleDualTrace ((traceBalancedFourthDualNatIso k (C := C)).hom.app X ≫ gᘁᘁ) =
      doubleDualTrace (gᘁ) := by
  -- Concrete iterated duals let us rewrite the natural-comparison functor aliases.
  let r : X ⟶ (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ :=
    (traceBalancedFourthDualNatIso k (C := C)).hom.app X
  let s : (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ X :=
    (traceBalancedFourthDualNatIso k (C := C)).inv.app X
  let t : (Xᘁ : C)ᘁ ⟶ (((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)ᘁ :=
    (traceBalancedFourthDualNatIso k (C := C)).hom.app ((Xᘁ : C)ᘁ)
  have ht : t = rᘁᘁ :=
    fourthDualNatIsoOfDoubleDual_hom_app_doubleRightDual (normalizedDoubleDualNatIso k) X
  have hn := (traceBalancedFourthDualNatIso k (C := C)).hom.naturality g
  -- Naturality has these concrete fourth-dual endpoints after unfolding r and t.
  change g ≫ r = t ≫ gᘁᘁᘁᘁ at hn
  have hrs : r ≫ s = 𝟙 X :=
    (traceBalancedFourthDualNatIso k (C := C)).hom_inv_id_app X
  have h : (r ≫ gᘁᘁ)ᘁᘁ ≫ s = g := by
    simp only [comp_rightAdjointMate, Category.assoc]
    rw [← ht, ← reassoc_of% hn, hrs, Category.comp_id]
  have he :=
    doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualNatIso_inv_app
      k X (r ≫ gᘁᘁ)
  -- The typed inverse s is the natural component in the all-object trace equation.
  change doubleDualTrace (((r ≫ gᘁᘁ)ᘁᘁ ≫ s)ᘁ) = doubleDualTrace (r ≫ gᘁᘁ) at he
  rw [h] at he
  exact he.symm

/-- Tensor compatibility at a pair of objects is equivalent to the inverse trace equation
for every tensor morphism. The tensor factors and their tensor product need not be simple. -/
theorem traceBalancedFourthDualNatIso_inv_app_tensorObj_iff_trace (X Y : C) :
    (traceBalancedFourthDualNatIso k (C := C)).inv.app (X ⊗ Y) =
        δ (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) X Y ≫
          ((traceBalancedFourthDualNatIso k (C := C)).inv.app X ⊗ₘ
            (traceBalancedFourthDualNatIso k (C := C)).inv.app Y) ↔
      ∀ h : X ⊗ Y ⟶ (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ,
        doubleDualTrace (((h ≫ μ (doubleRightDualFunctor C) X Y)ᘁᘁ ≫
          δ (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) X Y ≫
            ((traceBalancedFourthDualNatIso k (C := C)).inv.app X ⊗ₘ
              (traceBalancedFourthDualNatIso k (C := C)).inv.app Y))ᘁ) =
          doubleDualTrace (h ≫ μ (doubleRightDualFunctor C) X Y) := by
  constructor
  · intro hc h
    have he :=
      doubleDualTrace_rightAdjointMate_rightAdjointMate_comp_traceBalancedFourthDualNatIso_inv_app
        k (X ⊗ Y) (h ≫ μ (doubleRightDualFunctor C) X Y)
    rw [hc] at he
    exact he
  · intro hh
    symm
    apply eq_traceBalancedFourthDualNatIso_inv_app_of_forall_trace k (X ⊗ Y)
    intro f
    let h : X ⊗ Y ⟶ (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ :=
      f ≫ δ (doubleRightDualFunctor C) X Y
    have hf : h ≫ μ (doubleRightDualFunctor C) X Y = f := by
      let u : X ⊗ Y ⟶ (doubleRightDualFunctor C).obj (X ⊗ Y) := f
      have hu : (u ≫ δ (doubleRightDualFunctor C) X Y) ≫
          μ (doubleRightDualFunctor C) X Y = u := by
        rw [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
      -- Rewrite with the functor-object codomain, then identify its iterated dual alias.
      change h ≫ μ (doubleRightDualFunctor C) X Y = f at hu
      exact hu
    have he := hh h
    -- The concrete iterated duals and functor-object aliases agree after unfolding.
    erw [hf] at he
    exact he

/-- The canonical fourth-dual comparison is monoidal exactly when its tensor candidate
satisfies the universal trace equation. Its unit compatibility is already established. -/
theorem traceBalancedFourthDualNatIso_isMonoidal_iff_trace :
    NatTrans.IsMonoidal (traceBalancedFourthDualNatIso k (C := C)).hom ↔
      ∀ (X Y : C) (h : X ⊗ Y ⟶ (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ),
        doubleDualTrace (((h ≫ μ (doubleRightDualFunctor C) X Y)ᘁᘁ ≫
          δ (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) X Y ≫
            ((traceBalancedFourthDualNatIso k (C := C)).inv.app X ⊗ₘ
              (traceBalancedFourthDualNatIso k (C := C)).inv.app Y))ᘁ) =
          doubleDualTrace (h ≫ μ (doubleRightDualFunctor C) X Y) := by
  let R := traceBalancedFourthDualNatIso k (C := C)
  let T := doubleRightDualFunctor C ⋙ doubleRightDualFunctor C
  constructor
  · intro hm X Y
    have hi : NatTrans.IsMonoidal R.inv := inferInstanceAs (NatTrans.IsMonoidal R.inv)
    apply (traceBalancedFourthDualNatIso_inv_app_tensorObj_iff_trace k X Y).mp
    let c : T.obj (X ⊗ Y) ⟶ X ⊗ Y := R.inv.app (X ⊗ Y)
    let r : T.obj X ⊗ T.obj Y ⟶ X ⊗ Y := R.inv.app X ⊗ₘ R.inv.app Y
    have ht := hi.tensor X Y
    -- Expand the inverse monoidal tensor field and the identity functor tensorator;
    -- c and r retain the composite functor carriers.
    change μ T X Y ≫ c = r ≫ 𝟙 (X ⊗ Y) at ht
    rw [Category.comp_id] at ht
    have hc := congrArg (fun z ↦ δ T X Y ≫ z) ht
    rw [← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp] at hc
    exact hc
  · intro hh
    have ht (X Y : C) :=
      (traceBalancedFourthDualNatIso_inv_app_tensorObj_iff_trace k X Y).mpr (hh X Y)
    have hi : NatTrans.IsMonoidal R.inv :=
      { unit := by
          -- The inverse monoidal unit field has the composite functor unit map.
          change ε T ≫ R.inv.app (𝟙_ C) = 𝟙 (𝟙_ C)
          rw [← traceBalancedFourthDualNatIso_hom_app_unit k, Iso.hom_inv_id_app]
          -- The identity functor unit map is the identity of the monoidal unit.
          exact (Functor.LaxMonoidal.id_ε (C := C)).symm
        tensor := fun X Y ↦ by
          let c : T.obj (X ⊗ Y) ⟶ X ⊗ Y := R.inv.app (X ⊗ Y)
          let r : T.obj X ⊗ T.obj Y ⟶ X ⊗ Y := R.inv.app X ⊗ₘ R.inv.app Y
          have hc : c = δ T X Y ≫ r := ht X Y
          -- Expand the tensor field using the composite tensorator and identity
          -- tensorator, while keeping c and r at their typed functor carriers.
          change μ T X Y ≫ c = r ≫ 𝟙 (X ⊗ Y)
          rw [Category.comp_id, hc, ← Category.assoc, Functor.Monoidal.μ_δ,
            Category.id_comp] }
    -- Apply Mathlib's monoidality-of-inverse instance to the symmetric isomorphism:
    -- its hom is R.inv and its inverse is R.hom.
    let _ : NatTrans.IsMonoidal R.symm.hom := hi
    exact inferInstanceAs (NatTrans.IsMonoidal R.symm.inv)

end TauCeti
