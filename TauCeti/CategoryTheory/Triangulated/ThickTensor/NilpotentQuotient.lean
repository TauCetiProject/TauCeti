/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.ModuleCat.Quotient
public import TauCeti.Algebra.Module.Torsion.Ideal.Power
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal

/-!
# Thick tensor ideals and nilpotent quotients

For a nilpotent ideal `I`, the image of `R ⧸ I` generates a thick tensor ideal containing
the unit. We assume a lax monoidal functor with split monic unit comparison that takes
short exact sequences to distinguished triangles. This gives the affine generation argument
for descendability of nilpotent quotients (Mathew, *The Galois group of a stable homotopy
theory*, Proposition 3.35).
-/

public section

open CategoryTheory Limits MonoidalCategory Pretriangulated Functor.LaxMonoidal
open ModuleCat.MonoidalCategory CategoryTheory.ObjectProperty

namespace CategoryTheory.Functor

variable {R : Type u} [CommRing R] {C : Type*} [Category* C] [MonoidalCategory C]
  (F : ModuleCat.{u} R ⥤ C) [F.LaxMonoidal] (P : ObjectProperty C)
  [P.IsStableUnderRetracts] [TensorLE (⊤ : ObjectProperty C) P P]

/-- If `I` annihilates `M`, then any retract-closed property stable under left tensoring
that contains `F(R ⧸ I)` also contains `F(M)`. -/
lemma prop_of_ideal_smul_eq_zero (I : Ideal R) (hQ : P (F.obj (ModuleCat.of R (R ⧸ I))))
    (M : ModuleCat.{u} R) (hM : ∀ r ∈ I, ∀ x : M, r • x = 0) : P (F.obj M) := by
  let Q := ModuleCat.of R (R ⧸ I)
  let q : 𝟙_ (ModuleCat R) ⟶ Q := ModuleCat.ofHom I.mkQ
  let a : M ⊗ Q ⟶ M := ModuleCat.ofHom (TensorProduct.lift
    (I.liftQ (LinearMap.lsmul R M) (fun r hr ↦ LinearMap.ext (hM r hr))).flip)
  have ha : (𝟙 M ⊗ₘ q) ≫ a = (ρ_ M).hom := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x r ↦ ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, tensorHom_tmul, rightUnitor_hom_apply]
    simp only [a, q, ModuleCat.hom_ofHom, ModuleCat.id_apply]
    erw [TensorProduct.lift.tmul, LinearMap.flip_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply, LinearMap.lsmul_apply]
  refine P.prop_of_retract (Y := F.obj M ⊗ F.obj Q)
    ⟨(ρ_ (F.obj M)).inv ≫ F.obj M ◁ ε F ≫ (F.map (𝟙 M) ⊗ₘ F.map q),
      μ F M Q ≫ F.map a, ?_⟩ (prop_tensor (P₁ := ⊤) trivial hQ)
  rw [Category.assoc, Category.assoc, μ_natural_assoc]
  rw [right_unitality_inv_assoc, ← F.map_comp, ha]
  rw [← F.map_comp, Iso.inv_hom_id, F.map_id]

variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [P.IsTriangulatedClosed₂]

/-- Suppose `F` takes short exact sequences to distinguished triangles. If a power of `I`
annihilates `M`, then any property closed under retracts, left tensoring and extensions
that contains `F(R ⧸ I)` also contains `F(M)`. -/
lemma prop_of_ideal_pow_smul_eq_zero
    (hF : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
      ∃ δ, Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang C)
    (I : Ideal R) (hQ : P (F.obj (ModuleCat.of R (R ⧸ I))))
    (n : ℕ) (M : ModuleCat.{u} R) (hM : ∀ r ∈ I ^ n, ∀ x : M, r • x = 0) :
    P (F.obj M) := by
  refine Module.IsTorsionBySet.induction_pow (I := I) (k := n) (N := M)
    (motive := fun N _ _ ↦ P (F.obj (ModuleCat.of R N))) ?_ ?_ ?_
  · intro N _ _ hN
    exact F.prop_of_ideal_smul_eq_zero P I hQ (ModuleCat.of R N)
      (fun r hr x ↦ @hN x ⟨r, hr⟩)
  · intro N _ _ K hK hQ'
    obtain ⟨δ, hδ⟩ := hF K.quotientShortComplex K.shortExact_quotientShortComplex
    exact P.ext_of_isTriangulatedClosed₂ _ hδ hK hQ'
  · intro x r
    exact hM r r.property x

/-- For a nilpotent ideal, the image of the quotient generates a thick tensor ideal
containing the unit if the unit comparison splits as a monomorphism and the functor sends
short exact sequences to distinguished triangles. -/
theorem unit_mem_thickTensorIdealClosure_of_nilpotent_quotient
    (hF : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
      ∃ δ, Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang C)
    (hε : IsSplitMono (ε F)) (I : Ideal R) (hI : IsNilpotent I) :
    (ObjectProperty.singleton (F.obj (ModuleCat.of R (R ⧸ I)))).thickTensorIdealClosure
      (𝟙_ C) := by
  let Q := ObjectProperty.singleton (F.obj (ModuleCat.of R (R ⧸ I)))
  obtain ⟨n, hn⟩ := hI
  obtain ⟨s⟩ := hε.exists_splitMono
  apply Q.thickTensorIdealClosure.prop_of_retract ⟨ε F, s.retraction, s.id⟩
  have hQ : Q (F.obj (ModuleCat.of R (R ⧸ I))) := by simp [Q, ObjectProperty.singleton]
  apply prop_of_ideal_pow_smul_eq_zero F _ hF I (Q.le_thickTensorIdealClosure _ hQ) n
  intro r hr x
  rw [hn] at hr
  rw [Ideal.mem_bot.mp hr, zero_smul]

end CategoryTheory.Functor
