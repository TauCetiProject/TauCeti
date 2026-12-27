/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal

/-!
# Thick tensor ideals and nilpotent quotients

The filtration by powers of an ideal gives the affine thick tensor ideal step of
EnhancedDerivedSheaves E2.8, `descendableCover_nilpotent` (Mathew, Proposition 3.35).
We work with a lax monoidal functor out of modules that sends short exact sequences
to distinguished triangles. This does not construct the enhanced derived category.
-/

public section

open CategoryTheory Limits MonoidalCategory Pretriangulated Functor.LaxMonoidal
open ModuleCat.MonoidalCategory

namespace CategoryTheory.ObjectProperty

variable {R : Type u} [CommRing R] {C : Type*} [Category* C] [HasZeroObject C]
  [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [MonoidalCategory C]
  (F : ModuleCat.{u} R ⥤ C) [F.LaxMonoidal] (P : ObjectProperty C) [P.IsThickTensorIdeal]

/-- A module killed by the ideal is a retract after tensoring with the image of the
quotient. The retraction uses the scalar action through the quotient. -/
lemma prop_of_ideal_smul_eq_zero (I : Ideal R) (hQ : P (F.obj (ModuleCat.of R (R ⧸ I))))
    (M : ModuleCat.{u} R) (hM : ∀ r ∈ I, ∀ x : M, r • x = 0) : P (F.obj M) := by
  let Q := ModuleCat.of R (R ⧸ I)
  let q : 𝟙_ (ModuleCat R) ⟶ Q := ModuleCat.ofHom I.mkQ
  let a : M ⊗ Q ⟶ M := ModuleCat.ofHom (TensorProduct.lift
    (I.liftQ (LinearMap.lsmul R M) (fun r hr ↦ LinearMap.ext (hM r hr))).flip)
  have ha : (𝟙 M ⊗ₘ q) ≫ a = (ρ_ M).hom := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro r
    suffices ((𝟙 M ⊗ₘ q) ≫ a).hom (x ⊗ₜ r) = (ρ_ M).hom (x ⊗ₜ r) from this
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, tensorHom_tmul, rightUnitor_hom_apply]
    exact TensorProduct.lift.tmul _ _
  refine P.prop_of_retract (Y := F.obj M ⊗ F.obj Q)
    ⟨(ρ_ (F.obj M)).inv ≫ F.obj M ◁ ε F ≫ (F.map (𝟙 M) ⊗ₘ F.map q),
      μ F M Q ≫ F.map a, ?_⟩ (prop_tensor (P₁ := ⊤) trivial hQ)
  rw [Category.assoc, Category.assoc, μ_natural_assoc]
  rw [right_unitality_inv_assoc, ← F.map_comp, ha]
  rw [← F.map_comp, Iso.inv_hom_id, F.map_id]

/-- The filtration by powers of the ideal puts every module annihilated by a power
in the thick tensor ideal containing the image of the quotient. -/
lemma prop_of_ideal_pow_smul_eq_zero
    (hF : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
      ∃ δ, Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang C)
    (I : Ideal R) (hQ : P (F.obj (ModuleCat.of R (R ⧸ I))))
    (n : ℕ) (M : ModuleCat.{u} R) (hM : ∀ r ∈ I ^ n, ∀ x : M, r • x = 0) :
    P (F.obj M) := by
  induction n generalizing M with
  | zero =>
    apply prop_of_ideal_smul_eq_zero F P I hQ M
    intro r _ x
    exact hM r (by simp) x
  | succ n ih =>
    let N := I • (⊤ : Submodule R M)
    let f := N.mkQ
    obtain ⟨δ, hδ⟩ := hF f.shortComplexKer (LinearMap.shortExact_shortComplexKer N.mkQ_surjective)
    apply P.ext_of_isTriangulatedClosed₂ _ hδ
    · apply ih
      intro r hr x
      apply Subtype.ext
      have hx : x.val ∈ N := by simpa [f, N] using x.property
      refine Submodule.smul_induction_on (p := fun y ↦ r • y = 0) hx
        (fun s hs y _ ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [← mul_smul]
        exact hM _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hr hs) y
      · rw [smul_add, hx, hy, add_zero]
    · apply prop_of_ideal_smul_eq_zero F P I hQ
      intro r hr x
      obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- For a nilpotent ideal, the image of the quotient generates a thick tensor ideal
containing the unit if the functor preserves the unit and sends short exact sequences
to distinguished triangles. -/
theorem unit_mem_thickTensorIdealClosure_of_nilpotent_quotient
    (hF : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
      ∃ δ, Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang C)
    (hε : IsIso (ε F)) (I : Ideal R) (hI : IsNilpotent I) :
    (ObjectProperty.singleton (F.obj (ModuleCat.of R (R ⧸ I)))).thickTensorIdealClosure
      (𝟙_ C) := by
  let Q := ObjectProperty.singleton (F.obj (ModuleCat.of R (R ⧸ I)))
  obtain ⟨n, hn⟩ := hI
  apply Q.thickTensorIdealClosure.prop_of_iso (asIso (ε F)).symm
  have hQ : Q (F.obj (ModuleCat.of R (R ⧸ I))) := by simp [Q, ObjectProperty.singleton]
  apply prop_of_ideal_pow_smul_eq_zero F _ hF I (Q.le_thickTensorIdealClosure _ hQ) n
  intro r hr x
  rw [hn] at hr
  rw [Ideal.mem_bot.mp hr, zero_smul]

end CategoryTheory.ObjectProperty
