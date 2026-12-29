/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude. -/

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.ProjectiveRadical
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Projective-action radicals of finite-dimensional algebras

The field algebra has zero radical. For dual numbers, generator coefficients lie in the
augmentation ideal, giving the nonzero radical matrix ideal with exact nilpotence exponent two.
All operations use the native free right module category over finite-dimensional vector spaces.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalOpposite MonObj
open scoped MonoidalLeftAction
open MonoidalCategory.MonoidalLeftAction
universe u
/-- The canonical native monoid object of a finite algebra over the base ring. -/
@[instance_reducible]
public instance FGModuleCat.algebraMonObj (k R : Type u) [CommRing k]
    [Ring R] [Algebra k R] [Module.Finite k R] :
    MonObj (FGModuleCat.of k R) := by
  let J := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k R)
  exact {
    one := ObjectProperty.homMk J.one
    mul := ObjectProperty.homMk J.mul
    one_mul := by apply ObjectProperty.hom_ext; exact J.one_mul
    mul_one := by apply ObjectProperty.hom_ext; exact J.mul_one
    mul_assoc := by apply ObjectProperty.hom_ext; exact J.mul_assoc }


/-- Dual numbers have finite underlying vector space, using the native product module. -/
public instance FGModuleCat.finiteDualNumbers (k : Type u) [CommRing k] :
    Module.Finite k (TrivSqZeroExt k k) :=
  inferInstanceAs (Module.Finite k (k × k))

variable (k : Type u) [Field k]


section Regular
variable (R : Type u) [Ring R] [Algebra k R] [Module.Finite k R]
local instance : MonoidalLeftAction (FGModuleCat k)
    (Mod (FGModuleCat k)ᴹᵒᵖ (mop (FGModuleCat.of k R))) := Mod.rightModLeftAction
abbrev Reg := Mod.regular (mop (FGModuleCat.of k R))

private def regularLinear (f : Reg k R ⟶ Reg k R) : R →ₗ[k] R :=
  f.hom.unmop.hom.hom

private theorem regular_map_mul (f : Reg k R ⟶ Reg k R) (x y : R) :
    regularLinear k R f (x * y) = regularLinear k R f x * y := by
  have h := f.isModHom.smul_hom
  have he := congrArg (fun g : mop (FGModuleCat.of k R ⊗ FGModuleCat.of k R) ⟶
      mop (FGModuleCat.of k R) ↦ g.unmop.hom.hom (x ⊗ₜ[k] y)) h
  exact he

private def leftMultiplication (r : R) : Reg k R ⟶ Reg k R :=
  Mod.Hom.mk' (FGModuleCat.ofHom (LinearMap.mulLeft k r)).mop (by
    apply Quiver.Hom.unmop_inj
    apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun (x : R) (y : R) ↦ ?_
    change r * (x * y) = (r * x) * y
    exact (_root_.mul_assoc r x y).symm)

private theorem regular_end_ext (f g : Reg k R ⟶ Reg k R)
    (h : regularLinear k R f 1 = regularLinear k R g 1) : f = g := by
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply FGModuleCat.hom_ext
  change regularLinear k R f = regularLinear k R g
  ext (x : R)
  simpa only [_root_.one_mul] using (regular_map_mul k R f 1 x).trans
    ((congrArg (· * x) h).trans (regular_map_mul k R g 1 x).symm)

private def regularEndEquiv : End (Reg k R) ≃+* R where
  toFun f := regularLinear k R f.asHom 1
  invFun r := End.of (leftMultiplication k R r)
  left_inv f := by
    apply End.ext
    apply regular_end_ext k R
    change regularLinear k R f.asHom 1 * 1 = regularLinear k R f.asHom 1
    exact _root_.mul_one _
  right_inv r := by
    change r * 1 = r
    exact _root_.mul_one r
  map_add' f g := by
    change regularLinear k R (f.asHom + g.asHom) 1 = _
    rfl
  map_mul' f g := by
    change regularLinear k R f.asHom (regularLinear k R g.asHom 1) = _
    simpa only [_root_.one_mul] using
      regular_map_mul k R f.asHom 1 (regularLinear k R g.asHom 1)

/-- The native free projective generator of modules over a finite algebra. -/
public def FGModuleCat.projectiveGenerator : TauCeti.ProjectiveKleisli (FGModuleCat.of k R) :=
  ⟨𝟙_ (FGModuleCat k), FGModuleCat.projective k _⟩

private def freeUnitIso : (FGModuleCat.projectiveGenerator k R).val ⊙ₗ Reg k R ≅ Reg k R :=
  λₗ (Reg k R)

/-- Endomorphisms of the free unit generator identify with the finite algebra. -/
public def FGModuleCat.projectiveGeneratorEndEquiv :
    End (FGModuleCat.projectiveGenerator k R) ≃+* R :=
  let E : End (FGModuleCat.projectiveGenerator k R) ≃+*
      End ((FGModuleCat.projectiveGenerator k R).val ⊙ₗ Reg k R) :=
    { InducedCategory.endEquiv with map_add' := by intro f g; ext; rfl }
  E.trans (((freeUnitIso k R).endRingEquiv).trans (regularEndEquiv k R))

end Regular

namespace MatrixConsumer
open TauCeti
universe v
variable {D : Type u} [Category.{v} D] [Preadditive D]
  (G : D) {R : Type*} [CommRing R] (E : End G ≃+* R) (J : Ideal R)

private def matrixIdeal : MorphismIdeal D where
  hom X Y := {
    carrier := {f | ∀ (a : G ⟶ X) (b : Y ⟶ G), E (End.of (a ≫ f ≫ b)) ∈ J}
    zero_mem' := by
      intro a b
      have h : End.of (a ≫ 0 ≫ b) = (0 : End G) := by ext; simp
      rw [h, map_zero]; exact J.zero_mem
    add_mem' := by
      intro f g hf hg a b
      have h : End.of (a ≫ (f + g) ≫ b) =
          End.of (a ≫ f ≫ b) + End.of (a ≫ g ≫ b) := by ext; simp
      rw [h, map_add]; exact J.add_mem (hf a b) (hg a b)
    neg_mem' := by
      intro f hf a b
      have h : End.of (a ≫ (-f) ≫ b) = -End.of (a ≫ f ≫ b) := by ext; simp
      rw [h, map_neg]; exact J.neg_mem (hf a b) }
  comp_mem_left {X Y Z} f {g} hg := by intro a b; simpa only [Category.assoc] using hg (a ≫ f) b
  comp_mem_right {X Y Z} {f} g hf := by intro a b; simpa only [Category.assoc] using hf a (g ≫ b)

private theorem matrixIdeal_self (f : G ⟶ G) :
    f ∈ (matrixIdeal G E J).hom G G ↔ E (End.of f) ∈ J := by
  constructor
  · intro hf; simpa using hf (𝟙 G) (𝟙 G)
  · intro hf a b
    have h : End.of (a ≫ f ≫ b) = End.of b * End.of f * End.of a := by
      ext; simp [End.mul_asHom]
    rw [h, map_mul, map_mul]
    exact J.mul_mem_right _ (J.mul_mem_left _ hf)

private theorem matrixIdeal_square_zero
    (hG : ∀ X : D, ∃ (n : ℕ) (a : Fin n → (X ⟶ G)) (b : Fin n → (G ⟶ X)),
      ∑ j, a j ≫ b j = 𝟙 X) (hJ : J ^ 2 = ⊥) : (matrixIdeal G E J) ^ 2 = ⊥ := by
  rw [pow_two]
  apply le_antisymm ?_ bot_le
  apply MorphismIdeal.mul_le_iff.mpr
  intro X Y Z f g hf hg
  rw [MorphismIdeal.mem_bot]
  apply eq_zero_of_forall_comp_comp_eq_zero G hG
  intro a b
  apply (End.addEquiv (X := G)).symm.injective
  apply E.injective
  change E (End.of (a ≫ (f ≫ g) ≫ b)) = E (0 : End G)
  obtain ⟨n, i, r, hir⟩ := hG Y
  have hsum : End.of (a ≫ (f ≫ g) ≫ b) =
      ∑ j, End.of (r j ≫ g ≫ b) * End.of (a ≫ f ≫ i j) := by
    ext
    have h : a ≫ f ≫ g ≫ b = a ≫ f ≫ (∑ j, i j ≫ r j) ≫ g ≫ b := by
      rw [hir, Category.id_comp]
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h
  rw [hsum, map_sum, map_zero]
  apply Finset.sum_eq_zero
  intro j hj
  have h := Ideal.mul_mem_mul (hg (r j) b) (hf a (i j))
  rw [← pow_two, hJ, Ideal.mem_bot] at h
  exact (map_mul E _ _).trans h

private theorem radical_le_matrixIdeal (hJ : Ring.jacobson R ≤ J) :
    jacobsonRadicalIdeal D ≤ matrixIdeal G E J := by
  apply MorphismIdeal.le_def.mpr
  intro X Y f hf a b
  apply hJ
  have : RingHomSurjective E.toRingHom := ⟨E.surjective⟩
  apply (Ring.le_comap_jacobson E.toRingHom)
  apply mem_jacobsonRadical_self_iff_mem_jacobson.mp
  have h := (jacobsonRadicalIdeal D).comp_mem_left a
    ((jacobsonRadicalIdeal D).comp_mem_right b hf)
  rwa [jacobsonRadicalIdeal_hom] at h

private theorem matrixIdeal_nonzero (hJ : J ≠ ⊥) : matrixIdeal G E J ≠ ⊥ := by
  intro hI
  apply hJ
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [Ideal.mem_bot]
  have hf : (E.symm x).asHom ∈ (matrixIdeal G E J).hom G G :=
    (matrixIdeal_self G E J _).mpr (by change E (E.symm x) ∈ J; simpa using hx)
  rw [hI, MorphismIdeal.mem_bot] at hf
  have hz : E.symm x = 0 := End.ext hf
  simpa using congrArg E hz

private theorem matrixIdeal_exact_two (hJ : J ≠ ⊥)
    (hG : ∀ X : D, ∃ (n : ℕ) (a : Fin n → (X ⟶ G)) (b : Fin n → (G ⟶ X)),
      ∑ j, a j ≫ b j = 𝟙 X) (hpow : J ^ 2 = ⊥) :
    (matrixIdeal G E J) ^ 2 = ⊥ ∧
      ∀ n : ℕ, n < 2 → (matrixIdeal G E J) ^ n ≠ ⊥ := by
  refine ⟨matrixIdeal_square_zero G E J hG hpow, ?_⟩
  intro n hn
  cases n with
  | zero =>
    rw [pow_zero, MorphismIdeal.one_eq_top]
    intro h
    exact matrixIdeal_nonzero G E J hJ
      (le_bot_iff.mp ((le_top : matrixIdeal G E J ≤ ⊤).trans_eq h))
  | succ n =>
    cases n with
    | zero => simpa using matrixIdeal_nonzero G E J hJ
    | succ n => exact False.elim ((Nat.not_lt_of_ge
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) hn)

end MatrixConsumer

private def augmentationIdeal : Ideal (TrivSqZeroExt k k) :=
  RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom

private theorem augmentation_square_zero : augmentationIdeal k ^ 2 = ⊥ := by
  rw [pow_two]
  apply le_antisymm ?_ bot_le
  apply Ideal.mul_le.mpr
  intro x hx y hy
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_mul, (show x.fst = 0 from hx), (show y.fst = 0 from hy)]
  · simp [TrivSqZeroExt.snd_mul, (show x.fst = 0 from hx), (show y.fst = 0 from hy)]

private theorem augmentation_nonzero : augmentationIdeal k ≠ ⊥ := by
  intro h
  have hx : (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) ∈ augmentationIdeal k := by
    change (TrivSqZeroExt.inr (1 : k)).fst = 0
    rfl
  rw [h, Ideal.mem_bot] at hx
  have : (1 : k) = 0 := congrArg TrivSqZeroExt.snd hx
  exact one_ne_zero this

private theorem augmentation_eq_jacobson :
    augmentationIdeal k = Ring.jacobson (TrivSqZeroExt k k) := by
  apply le_antisymm
  · intro x hx
    apply TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, (show x.fst = 0 from hx)]
  · intro x hx
    change x.fst = 0
    by_contra h
    have hu : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)
    exact (Ring.jacobson_lt_top (TrivSqZeroExt k k)).ne (Ideal.eq_top_of_isUnit_mem _ hx hu)

section VectorConsumers
local instance (X : FGModuleCat.{u} k) : Projective X := FGModuleCat.projective k X
attribute [local instance] Mod.rightModLeftAction

variable (R : Type u) [Ring R] [Algebra k R] [Module.Finite k R]

private theorem vector_free_generator :
    ∀ X : TauCeti.ProjectiveKleisli (FGModuleCat.of k R),
      ∃ (n : ℕ) (a : Fin n → (X ⟶ FGModuleCat.projectiveGenerator k R))
        (b : Fin n → (FGModuleCat.projectiveGenerator k R ⟶ X)), ∑ j, a j ≫ b j = 𝟙 X := by
  exact TauCeti.ProjectiveKleisli.finite_generator_decomposition k (FGModuleCat.of k R)
    (𝟙_ (FGModuleCat k)) (FGModuleCat.isSeparator k)

private theorem vector_ideal_stable
    (I : TauCeti.MorphismIdeal (TauCeti.ProjectiveKleisli (FGModuleCat.of k R))) :
    TauCeti.ProjectiveKleisli.IsProjectiveStable (FGModuleCat.of k R) I := by
  intro Q
  have := Q.property
  obtain ⟨n, a, b, hab⟩ := TauCeti.finite_projective_separator_decomposition k
    (𝟙_ (FGModuleCat k)) (FGModuleCat.isSeparator k) Q.val
  exact TauCeti.ProjectiveKleisli.action_stable_of_unit_decomposition
    (FGModuleCat.of k R) I Q n a b hab

end VectorConsumers


attribute [local instance] Mod.rightModLeftAction

/-- The field algebra has zero projective-action radical on its native free projective modules. -/
public theorem FGModuleCat.projectiveActionRadical_field :
    TauCeti.ProjectiveKleisli.projectiveActionRadical (FGModuleCat.of k k) = ⊥ := by
  let G := FGModuleCat.projectiveGenerator k k
  let E := FGModuleCat.projectiveGeneratorEndEquiv k k
  have hEnd : Ring.jacobson (End G) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro f hf
    have : RingHomSurjective E.toRingHom := ⟨E.surjective⟩
    have h := (Ring.le_comap_jacobson E.toRingHom) hf
    change E f ∈ Ring.jacobson k at h
    rw [← Ideal.jacobson_bot, Ideal.jacobson_eq_self_of_isMaximal, Ideal.mem_bot] at h
    rw [Ideal.mem_bot]
    exact E.injective (h.trans (map_zero E).symm)
  have hcat := TauCeti.jacobsonRadicalIdeal_pow_eq_bot_of_jacobson_pow_eq_bot G
    (vector_free_generator k k) (N := 1) (by simpa only [Submodule.pow_one] using hEnd)
  simp only [pow_one] at hcat
  apply le_antisymm ?_ bot_le
  exact (TauCeti.ProjectiveKleisli.projectiveActionRadical_le (FGModuleCat.of k k)).trans
    (hcat ▸ le_rfl)

/-- The native ideal whose generator matrix coefficients have zero augmentation. -/
public def FGModuleCat.dualNumberMatrixIdeal :
    TauCeti.MorphismIdeal (TauCeti.ProjectiveKleisli (FGModuleCat.of k (TrivSqZeroExt k k))) :=
  MatrixConsumer.matrixIdeal (FGModuleCat.projectiveGenerator k (TrivSqZeroExt k k))
    (FGModuleCat.projectiveGeneratorEndEquiv k (TrivSqZeroExt k k)) (augmentationIdeal k)

/-- Membership is precisely augmentation membership of all actual generator matrix coefficients. -/
public theorem FGModuleCat.mem_dualNumberMatrixIdeal
    {X Y : TauCeti.ProjectiveKleisli (FGModuleCat.of k (TrivSqZeroExt k k))} (f : X ⟶ Y) :
    f ∈ (FGModuleCat.dualNumberMatrixIdeal k).hom X Y ↔
      ∀ (a : FGModuleCat.projectiveGenerator k (TrivSqZeroExt k k) ⟶ X)
        (b : Y ⟶ FGModuleCat.projectiveGenerator k (TrivSqZeroExt k k)),
        (FGModuleCat.projectiveGeneratorEndEquiv k (TrivSqZeroExt k k)
          (End.of (a ≫ f ≫ b))).fst = 0 := Iff.rfl

public theorem FGModuleCat.projectiveActionRadical_dualNumbers :
    TauCeti.ProjectiveKleisli.projectiveActionRadical (FGModuleCat.of k (TrivSqZeroExt k k)) =
      FGModuleCat.dualNumberMatrixIdeal k := by
  apply le_antisymm
  · apply (TauCeti.ProjectiveKleisli.projectiveActionRadical_le
      (FGModuleCat.of k (TrivSqZeroExt k k))).trans
    exact MatrixConsumer.radical_le_matrixIdeal _ _ _
      ((augmentation_eq_jacobson k).symm.le)
  · apply TauCeti.ProjectiveKleisli.nilpotent_stable_le_projectiveActionRadical
      (FGModuleCat.of k (TrivSqZeroExt k k)) (FGModuleCat.dualNumberMatrixIdeal k)
    · exact vector_ideal_stable k _ (FGModuleCat.dualNumberMatrixIdeal k)
    · exact ⟨2, MatrixConsumer.matrixIdeal_square_zero _ _ _
        (vector_free_generator k _) (augmentation_square_zero k)⟩

/-- Every projective actor preserves the dual-number augmentation matrix ideal. -/
public theorem FGModuleCat.dualNumberMatrixIdeal_stable :
    TauCeti.ProjectiveKleisli.IsProjectiveStable (FGModuleCat.of k (TrivSqZeroExt k k))
      (FGModuleCat.dualNumberMatrixIdeal k) := vector_ideal_stable k _ _

/-- Two is the exact nilpotence exponent, tested using native morphism-ideal powers. -/
public theorem FGModuleCat.projectiveActionRadical_dualNumbers_exact_exponent :
    TauCeti.ProjectiveKleisli.projectiveActionRadical
      (FGModuleCat.of k (TrivSqZeroExt k k)) ^ 2 = ⊥ ∧
    ∀ n : ℕ, n < 2 → TauCeti.ProjectiveKleisli.projectiveActionRadical
      (FGModuleCat.of k (TrivSqZeroExt k k)) ^ n ≠ ⊥ := by
  rw [FGModuleCat.projectiveActionRadical_dualNumbers]
  exact MatrixConsumer.matrixIdeal_exact_two _ _ _ (augmentation_nonzero k)
    (vector_free_generator k _) (augmentation_square_zero k)
