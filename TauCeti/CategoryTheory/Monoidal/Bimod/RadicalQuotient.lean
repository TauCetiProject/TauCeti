/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.ImageSubobject
public import TauCeti.CategoryTheory.Subobject.Limits
public import TauCeti.CategoryTheory.Subobject.Image
public import TauCeti.CategoryTheory.Subobject.FactorThru
public import TauCeti.CategoryTheory.Subobject.Pullback
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Nilpotent ideals across epimorphic algebra maps

The comparison uses ambient subobjects, images of multiplication and actual pullbacks.
Its source is Coulembier–Stroiński–Zorman, *Simple Algebras and Exact Module Categories*,
Definition 8.10, Lemma 8.11, Corollary 8.12 and Proposition 8.13 (manuscript p.22).
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj

universe v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A B : Mon C}

section Images

variable [HasImages C]

/-- The `(n + 1)`st ideal power, formed by iterating actual image multiplication.
The index starts at zero so every power here is positive. -/
@[expose]
noncomputable def imagePositivePower (A : Mon C) (I : Subobject A.X) (n : ℕ) : Subobject A.X :=
  (fun J : Subobject A.X => imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X]))^[n] I

@[simp]
lemma imagePositivePower_zero (I : Subobject A.X) : imagePositivePower A I 0 = I := by
  simp [imagePositivePower]

lemma imagePositivePower_succ (I : Subobject A.X) (n : ℕ) :
    imagePositivePower A I (n + 1) =
      imageSubobject ((I.arrow ⊗ₘ (imagePositivePower A I n).arrow) ≫ μ[A.X]) := by
  simp only [imagePositivePower, Function.iterate_succ_apply']

/-- Multiplication images are monotone in both actual subobjects. -/
lemma image_multiplication_mono {I I' J J' : Subobject A.X} (hI : I ≤ I') (hJ : J ≤ J') :
    imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X]) ≤
      imageSubobject ((I'.arrow ⊗ₘ J'.arrow) ≫ μ[A.X]) := by
  apply imageSubobject_le _
    ((Subobject.ofLE I I' hI ⊗ₘ Subobject.ofLE J J' hJ) ≫
      factorThruImageSubobject ((I'.arrow ⊗ₘ J'.arrow) ≫ μ[A.X]))
  simp only [Category.assoc, imageSubobject_arrow_comp,
    tensorHom_comp_tensorHom_assoc, Subobject.ofLE_arrow]

/-- Monotonicity of every positive image power. -/
lemma imagePositivePower_mono {I J : Subobject A.X} (h : I ≤ J) (n : ℕ) :
    imagePositivePower A I n ≤ imagePositivePower A J n := by
  induction n with
  | zero => simpa only [imagePositivePower_zero] using h
  | succ n ih =>
    simpa only [imagePositivePower_succ] using image_multiplication_mono h ih

end Images

variable [Abelian C]

omit [Abelian C] in
/-- Multiplication of two lifted subobjects maps to the product of their projections. -/
lemma pullback_multiplication_map [HasPullbacks C] (p : A ⟶ B) (I J : Subobject B.X) :
    ((((Subobject.pullback p.hom).obj I).arrow ⊗ₘ
      ((Subobject.pullback p.hom).obj J).arrow) ≫ μ[A.X]) ≫ p.hom =
    (Subobject.pullbackπ p.hom I ⊗ₘ Subobject.pullbackπ p.hom J) ≫
      (I.arrow ⊗ₘ J.arrow) ≫ μ[B.X] := by
  rw [Category.assoc, IsMonHom.mul_hom]
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    ← (Subobject.isPullback p.hom I).w, ← (Subobject.isPullback p.hom J).w]

omit [Abelian C] in
/-- The product of inverse images lies in the inverse image of the product. -/
lemma image_multiplication_pullback_le [HasPullbacks C] [HasImages C]
    (p : A ⟶ B) (I J : Subobject B.X) :
    imageSubobject ((((Subobject.pullback p.hom).obj I).arrow ⊗ₘ
      ((Subobject.pullback p.hom).obj J).arrow) ≫ μ[A.X]) ≤
    (Subobject.pullback p.hom).obj
      (imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[B.X])) := by
  apply (imageSubobject_le_iff_factors _ _).mpr
  apply (pullback_factors_iff _ _ _).mpr
  rw [pullback_multiplication_map]
  exact imageSubobject_factors_comp_self _ _

/-- Image multiplication commutes with a monoid map when the tensor image leg is epic. -/
lemma image_multiplication_map (p : A ⟶ B) (I J : Subobject A.X)
    [Epi (factorThruImageSubobject (I.arrow ≫ p.hom) ⊗ₘ
      factorThruImageSubobject (J.arrow ≫ p.hom))] :
    (Subobject.exists p.hom).obj (imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X])) =
      imageSubobject (((imageSubobject (I.arrow ≫ p.hom)).arrow ⊗ₘ
        (imageSubobject (J.arrow ≫ p.hom)).arrow) ≫ μ[B.X]) := by
  rw [Subobject.exists_obj_imageSubobject]
  have hw : ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X]) ≫ p.hom =
      (factorThruImageSubobject (I.arrow ≫ p.hom) ⊗ₘ
        factorThruImageSubobject (J.arrow ≫ p.hom)) ≫
      (((imageSubobject (I.arrow ≫ p.hom)).arrow ⊗ₘ
        (imageSubobject (J.arrow ≫ p.hom)).arrow) ≫ μ[B.X]) := by
    rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, imageSubobject_arrow_comp,
      imageSubobject_arrow_comp]
  rw [hw]
  exact imageSubobject_comp_eq_of_epi _ _

omit [Abelian C] in
/-- Left ideal stability is preserved by inverse image along a native monoid map. -/
lemma pullback_left_ideal [HasPullbacks C] (p : A ⟶ B) (I : Subobject B.X)
    (hI : I.Factors ((𝟙 B.X ⊗ₘ I.arrow) ≫ μ[B.X])) :
    ((Subobject.pullback p.hom).obj I).Factors
      ((𝟙 A.X ⊗ₘ ((Subobject.pullback p.hom).obj I).arrow) ≫ μ[A.X]) := by
  apply (pullback_factors_iff _ _ _).mpr
  have hw : ((𝟙 A.X ⊗ₘ ((Subobject.pullback p.hom).obj I).arrow) ≫ μ[A.X]) ≫
      p.hom = (p.hom ⊗ₘ Subobject.pullbackπ p.hom I) ≫
        (𝟙 B.X ⊗ₘ I.arrow) ≫ μ[B.X] := by
    rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.id_comp, Category.comp_id, (Subobject.isPullback p.hom I).w]
  rw [hw]
  exact Subobject.factors_of_factors_right _ hI

omit [Abelian C] in
/-- Right ideal stability is preserved by inverse image along a native monoid map. -/
lemma pullback_right_ideal [HasPullbacks C] (p : A ⟶ B) (I : Subobject B.X)
    (hI : I.Factors ((I.arrow ⊗ₘ 𝟙 B.X) ≫ μ[B.X])) :
    ((Subobject.pullback p.hom).obj I).Factors
      ((((Subobject.pullback p.hom).obj I).arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]) := by
  apply (pullback_factors_iff _ _ _).mpr
  have hw : ((((Subobject.pullback p.hom).obj I).arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]) ≫
      p.hom = (Subobject.pullbackπ p.hom I ⊗ₘ p.hom) ≫
        (I.arrow ⊗ₘ 𝟙 B.X) ≫ μ[B.X] := by
    rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.id_comp, Category.comp_id, (Subobject.isPullback p.hom I).w]
  rw [hw]
  exact Subobject.factors_of_factors_right _ hI

omit [Abelian C] in
/-- Multiplying subobjects that lie in two inverse images lands in the inverse image
of the target product. This is the comparison needed to iterate Lemma 8.11. -/
lemma image_multiplication_le_pullback [HasPullbacks C] [HasImages C]
    (p : A ⟶ B) (I J : Subobject B.X)
    (L M : Subobject A.X) (hL : L ≤ (Subobject.pullback p.hom).obj I)
    (hM : M ≤ (Subobject.pullback p.hom).obj J) :
    imageSubobject ((L.arrow ⊗ₘ M.arrow) ≫ μ[A.X]) ≤
      (Subobject.pullback p.hom).obj (imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[B.X])) := by
  have hLI : I.Factors (L.arrow ≫ p.hom) :=
    (pullback_factors_iff _ _ _).mp (Subobject.factors_of_le _ hL
      (by simpa using Subobject.factors_comp_arrow (P := L) (𝟙 (L : C))))
  have hMJ : J.Factors (M.arrow ≫ p.hom) :=
    (pullback_factors_iff _ _ _).mp (Subobject.factors_of_le _ hM
      (by simpa using Subobject.factors_comp_arrow (P := M) (𝟙 (M : C))))
  apply (imageSubobject_le_iff_factors _ _).mpr
  apply (pullback_factors_iff _ _ _).mpr
  have hw : ((L.arrow ⊗ₘ M.arrow) ≫ μ[A.X]) ≫ p.hom =
      (I.factorThru _ hLI ⊗ₘ J.factorThru _ hMJ) ≫
        (I.arrow ⊗ₘ J.arrow) ≫ μ[B.X] := by
    rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Subobject.factorThru_arrow, Subobject.factorThru_arrow]
  rw [hw]
  exact imageSubobject_factors_comp_self _ _

omit [Abelian C] in
/-- Positive image powers satisfy the inverse-image comparison of CSZ Lemma 8.11. -/
lemma iterate_image_multiplication_pullback_le [HasPullbacks C] [HasImages C]
    (p : A ⟶ B) (I : Subobject B.X) (n : ℕ) :
    (fun J : Subobject A.X => imageSubobject
      ((((Subobject.pullback p.hom).obj I).arrow ⊗ₘ J.arrow) ≫ μ[A.X]))^[n]
        ((Subobject.pullback p.hom).obj I) ≤
      (Subobject.pullback p.hom).obj
        ((fun J : Subobject B.X => imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[B.X]))^[n] I) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact image_multiplication_le_pullback p I _ _ _ le_rfl ih

/-- A target ideal is zero if its inverse image is contained in an ideal annihilated by
an epimorphic quotient map. The inverse image itself need not be zero. -/
lemma subobject_eq_bot_of_pullback_le (p : A ⟶ B) [Epi p.hom]
    (R : Subobject A.X) (I : Subobject B.X) (hR : R.arrow ≫ p.hom = 0)
    (hIR : (Subobject.pullback p.hom).obj I ≤ R) : I = ⊥ := by
  have hi : I ≤ imageSubobject p.hom := by
    rw [(imageSubobject_eq_top_iff_epi _).mpr inferInstance]
    exact le_top
  have : Epi (Subobject.pullbackπ p.hom I) :=
    Subobject.epi_pullbackπ_of_le_imageSubobject _ hi
  rw [← Subobject.mk_arrow I, Subobject.mk_eq_bot_iff_zero]
  apply (cancel_epi (Subobject.pullbackπ p.hom I)).mp
  rw [comp_zero, (Subobject.isPullback p.hom I).w,
    ← Subobject.ofLE_arrow hIR, Category.assoc, hR, comp_zero]

/-- The kernel of an ambient cokernel quotient is its defining subobject. -/
lemma kernelSubobject_le_of_cokernel {Q : Mon C} (R : Subobject A.X)
    (q : A ⟶ Q) (hqzero : R.arrow ≫ q.hom = 0)
    (hq : IsColimit (CokernelCofork.ofπ q.hom hqzero)) : kernelSubobject q.hom ≤ R := by
  obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' hq (cokernel.π R.arrow)
    (cokernel.condition R.arrow)
  change q.hom ≫ f = cokernel.π R.arrow at hf
  have h : kernelSubobject q.hom ≤ kernelSubobject (cokernel.π R.arrow) :=
    le_kernelSubobject _ _ (by rw [← hf, kernelSubobject_arrow_comp_assoc, zero_comp])
  simpa only [kernelSubobject_cokernel_π_of_isNormalMonoCategory, Subobject.mk_arrow] using h

/-- Every positive power of the whole algebra is the whole algebra. -/
lemma imagePositivePower_top (n : ℕ) :
    imagePositivePower A (⊤ : Subobject A.X) n = ⊤ := by
  have : IsSplitEpi μ[A.X] := IsSplitEpi.mk' ⟨
    (λ_ A.X).inv ≫ (η[A.X] ⊗ₘ 𝟙 A.X), by
      rw [Category.assoc, tensorHom_id, MonObj.one_mul, Iso.inv_hom_id]⟩
  have : IsIso (⊤ : Subobject A.X).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
  induction n with
  | zero => exact imagePositivePower_zero _
  | succ n ih =>
    rw [imagePositivePower_succ, ih]
    exact (imageSubobject_eq_top_iff_epi _).mpr inferInstance

/-- The direct image of an actual inverse image is the original subobject for an epi map. -/
lemma image_pullback_eq (p : A ⟶ B) [Epi p.hom] (I : Subobject B.X) :
    (Subobject.exists p.hom).obj ((Subobject.pullback p.hom).obj I) = I := by
  have hi : I ≤ imageSubobject p.hom := by
    rw [(imageSubobject_eq_top_iff_epi _).mpr inferInstance]
    exact le_top
  have : Epi (Subobject.pullbackπ p.hom I) :=
    Subobject.epi_pullbackπ_of_le_imageSubobject _ hi
  rw [Subobject.exists_eq_imageSubobject]
  exact (imageSubobject_congr (Subobject.isPullback p.hom I).w.symm).trans
    ((imageSubobject_comp_eq_of_epi _ _).trans (by simp only
      [imageSubobject_mono, Subobject.mk_arrow]))

/-- A quotient by a maximal proper two-sided ideal is simple, with its original target
and original quotient map. No new algebra quotient is constructed. -/
lemma quotient_simple_of_maximal_kernel (p : A ⟶ B) [Epi p.hom]
    (hproper : kernelSubobject p.hom ≠ ⊤)
    (hmax : ∀ L : Subobject A.X,
      L.Factors ((𝟙 A.X ⊗ₘ L.arrow) ≫ μ[A.X]) →
      L.Factors ((L.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]) →
      kernelSubobject p.hom ≤ L → L ≠ ⊤ → L ≤ kernelSubobject p.hom)
    (I : Subobject B.X) (hIl : I.Factors ((𝟙 B.X ⊗ₘ I.arrow) ≫ μ[B.X]))
    (hIr : I.Factors ((I.arrow ⊗ₘ 𝟙 B.X) ≫ μ[B.X])) :
    (⊥ : Subobject B.X) ≠ ⊤ ∧ (I = ⊥ ∨ I = ⊤) := by
  refine ⟨?_, ?_⟩
  · intro h
    apply hproper
    simpa only [Subobject.pullback_bot, Subobject.pullback_top] using
      congrArg ((Subobject.pullback p.hom).obj) h
  · by_cases hI : I = ⊤
    · exact Or.inr hI
    · apply Or.inl
      have hK := Subobject.kernelSubobject_le_pullback p.hom I
      have hL : (Subobject.pullback p.hom).obj I ≠ ⊤ := by
        intro h
        apply hI
        rw [← image_pullback_eq p I, h, Subobject.exists_eq_imageSubobject]
        have : IsIso (⊤ : Subobject A.X).arrow :=
          (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
        exact (imageSubobject_eq_top_iff_epi _).mpr inferInstance
      exact subobject_eq_bot_of_pullback_le p (kernelSubobject p.hom) I
        (kernelSubobject_arrow_comp p.hom)
        (hmax _ (pullback_left_ideal p I hIl) (pullback_right_ideal p I hIr) hK hL)

/-- A nonzero simple algebra has no nonzero nilpotent two-sided ideal. -/
lemma simple_nilpotent_ideal_eq_bot (hNZ : (⊥ : Subobject A.X) ≠ ⊤)
    (hSimple : ∀ I : Subobject A.X,
      I.Factors ((𝟙 A.X ⊗ₘ I.arrow) ≫ μ[A.X]) →
      I.Factors ((I.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]) → I = ⊥ ∨ I = ⊤)
    (I : Subobject A.X) (hIl : I.Factors ((𝟙 A.X ⊗ₘ I.arrow) ≫ μ[A.X]))
    (hIr : I.Factors ((I.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]))
    (hInil : ∃ n, imagePositivePower A I n = ⊥) : I = ⊥ := by
  rcases hSimple I hIl hIr with h | h
  · exact h
  · obtain ⟨n, hn⟩ := hInil
    rw [h, imagePositivePower_top] at hn
    exact (hNZ hn.symm).elim

variable [∀ X : C, Functor.PreservesEpimorphisms (tensorLeft X)]
  [∀ X : C, Functor.PreservesEpimorphisms (tensorRight X)]

/-- Tensoring the two epic image projections supplies the multiplication comparison. -/
lemma image_multiplication_map_of_tensor_preserves_epi (p : A ⟶ B) (I J : Subobject A.X) :
    (Subobject.exists p.hom).obj (imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X])) =
      imageSubobject (((imageSubobject (I.arrow ≫ p.hom)).arrow ⊗ₘ
        (imageSubobject (J.arrow ≫ p.hom)).arrow) ≫ μ[B.X]) := by
  let eI := factorThruImageSubobject (I.arrow ≫ p.hom)
  let eJ := factorThruImageSubobject (J.arrow ≫ p.hom)
  have : Epi (eI ▷ (J : C)) := (tensorRight (J : C)).map_epi eI
  have : Epi ((imageSubobject (I.arrow ≫ p.hom) : C) ◁ eJ) :=
    (tensorLeft (imageSubobject (I.arrow ≫ p.hom) : C)).map_epi eJ
  have : Epi (eI ⊗ₘ eJ) := by rw [tensorHom_def]; infer_instance
  exact image_multiplication_map p I J

/-- Associativity of actual image multiplication, used only to group the lifting bound. -/
lemma image_multiplication_assoc (I J K : Subobject A.X) :
    imageSubobject (((imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X])).arrow ⊗ₘ
      K.arrow) ≫ μ[A.X]) =
    imageSubobject ((I.arrow ⊗ₘ
      (imageSubobject ((J.arrow ⊗ₘ K.arrow) ≫ μ[A.X])).arrow) ≫ μ[A.X]) := by
  let eIJ := factorThruImageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X])
  let eJK := factorThruImageSubobject ((J.arrow ⊗ₘ K.arrow) ≫ μ[A.X])
  have : Epi (eIJ ▷ (K : C)) := (tensorRight (K : C)).map_epi eIJ
  have : Epi (eIJ ⊗ₘ 𝟙 (K : C)) := by simpa using inferInstanceAs (Epi (eIJ ▷ (K : C)))
  have : Epi ((I : C) ◁ eJK) := (tensorLeft (I : C)).map_epi eJK
  have : Epi (𝟙 (I : C) ⊗ₘ eJK) := by simpa using inferInstanceAs (Epi ((I : C) ◁ eJK))
  have hL := imageSubobject_comp_eq_of_epi (eIJ ⊗ₘ 𝟙 (K : C))
    (((imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X])).arrow ⊗ₘ K.arrow) ≫ μ[A.X])
  have hR := imageSubobject_comp_eq_of_epi (𝟙 (I : C) ⊗ₘ eJK)
    ((I.arrow ⊗ₘ (imageSubobject ((J.arrow ⊗ₘ K.arrow) ≫ μ[A.X])).arrow) ≫ μ[A.X])
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, eIJ, eJK,
    imageSubobject_arrow_comp] at hL hR
  rw [← hL, ← hR]
  have hw : ((((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X]) ⊗ₘ K.arrow) ≫ μ[A.X]) =
      (α_ (I : C) (J : C) (K : C)).hom ≫
        ((I.arrow ⊗ₘ ((J.arrow ⊗ₘ K.arrow) ≫ μ[A.X])) ≫ μ[A.X]) := by
    have h := congrArg (fun f => ((I.arrow ⊗ₘ J.arrow) ⊗ₘ K.arrow) ≫ f)
      (MonObj.mul_assoc A.X)
    simpa only [Category.assoc, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, associator_naturality_assoc] using h
  exact (imageSubobject_congr hw).trans (imageSubobject_comp_eq_of_epi _ _)

/-- Multiplying the positive powers with exponents `n + 1` and `m + 1` adds exponents. -/
lemma imagePositivePower_multiplication (I : Subobject A.X) (n m : ℕ) :
    imageSubobject (((imagePositivePower A I n).arrow ⊗ₘ
      (imagePositivePower A I m).arrow) ≫ μ[A.X]) =
        imagePositivePower A I (n + m + 1) := by
  induction n with
  | zero =>
    rw [imagePositivePower_zero (A := A), Nat.zero_add]
    exact (imagePositivePower_succ (A := A) I m).symm
  | succ n ih =>
    rw [imagePositivePower_succ, image_multiplication_assoc, ih]
    have hn : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
    rw [hn]
    exact (imagePositivePower_succ I (n + m + 1)).symm

/-- Grouping positive image powers multiplies their exponents. -/
lemma imagePositivePower_group (I : Subobject A.X) (n m : ℕ) :
    imagePositivePower A (imagePositivePower A I n) m =
      imagePositivePower A I (n + (n + 1) * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [imagePositivePower_succ, ih, imagePositivePower_multiplication]
    have hn : n + (n + (n + 1) * m) + 1 = n + (n + 1) * (m + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [hn]

/-- The lift has exponent `(n + 1) * (m + 1)` when the quotient ideal and kernel have
exponents `n + 1` and `m + 1`. No finite-length hypothesis is used. -/
lemma imagePositivePower_pullback_eq_bot (p : A ⟶ B) (I : Subobject B.X) (n m : ℕ)
    (hI : imagePositivePower B I n = ⊥)
    (hK : imagePositivePower A (kernelSubobject p.hom) m = ⊥) :
    imagePositivePower A ((Subobject.pullback p.hom).obj I) (n + (n + 1) * m) = ⊥ := by
  have hL : imagePositivePower A ((Subobject.pullback p.hom).obj I) n ≤
      kernelSubobject p.hom := by
    have h := iterate_image_multiplication_pullback_le p I n
    change imagePositivePower A ((Subobject.pullback p.hom).obj I) n ≤
      (Subobject.pullback p.hom).obj (imagePositivePower B I n) at h
    rw [hI] at h
    refine h.trans (le_kernelSubobject _ _ ?_)
    rw [← (Subobject.isPullback p.hom (⊥ : Subobject B.X)).w]
    simp only [Subobject.bot_arrow, comp_zero]
  have h := imagePositivePower_mono hL m
  rw [imagePositivePower_group, hK] at h
  exact bot_unique h

/-- Positive image powers commute with direct image along the algebra map. -/
lemma iterate_image_multiplication_map (p : A ⟶ B) (I : Subobject A.X) (n : ℕ) :
    (Subobject.exists p.hom).obj
      ((fun J : Subobject A.X => imageSubobject ((I.arrow ⊗ₘ J.arrow) ≫ μ[A.X]))^[n] I) =
      (fun J : Subobject B.X => imageSubobject
        (((imageSubobject (I.arrow ≫ p.hom)).arrow ⊗ₘ J.arrow) ≫ μ[B.X]))^[n]
          (imageSubobject (I.arrow ≫ p.hom)) := by
  induction n with
  | zero => exact Subobject.exists_eq_imageSubobject _ _
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    simp only [Subobject.exists_eq_imageSubobject] at ih
    rw [image_multiplication_map_of_tensor_preserves_epi, ih]

/-- Left ideal stability descends along an ambient epimorphic monoid map. -/
lemma image_left_ideal (p : A ⟶ B) [Epi p.hom] (I : Subobject A.X)
    (hI : I.Factors ((𝟙 A.X ⊗ₘ I.arrow) ≫ μ[A.X])) :
    (imageSubobject (I.arrow ≫ p.hom)).Factors
      ((𝟙 B.X ⊗ₘ (imageSubobject (I.arrow ≫ p.hom)).arrow) ≫ μ[B.X]) := by
  let eI := factorThruImageSubobject (I.arrow ≫ p.hom)
  have : Epi (p.hom ▷ (I : C)) := (tensorRight (I : C)).map_epi p.hom
  have : Epi (B.X ◁ eI) := (tensorLeft B.X).map_epi eI
  have : Epi (p.hom ⊗ₘ eI) := by rw [tensorHom_def]; infer_instance
  apply (Subobject.factors_comp_iff_of_epi _ (p.hom ⊗ₘ eI) _).mp
  have hw : (p.hom ⊗ₘ eI) ≫
      (𝟙 B.X ⊗ₘ (imageSubobject (I.arrow ≫ p.hom)).arrow) ≫ μ[B.X] =
      ((𝟙 A.X ⊗ₘ I.arrow) ≫ μ[A.X]) ≫ p.hom := by
    rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.comp_id, Category.id_comp, eI, imageSubobject_arrow_comp]
  rw [hw, ← I.factorThru_arrow _ hI, Category.assoc]
  exact imageSubobject_factors_comp_self _ _

/-- Right ideal stability descends along an ambient epimorphic monoid map. -/
lemma image_right_ideal (p : A ⟶ B) [Epi p.hom] (I : Subobject A.X)
    (hI : I.Factors ((I.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X])) :
    (imageSubobject (I.arrow ≫ p.hom)).Factors
      (((imageSubobject (I.arrow ≫ p.hom)).arrow ⊗ₘ 𝟙 B.X) ≫ μ[B.X]) := by
  let eI := factorThruImageSubobject (I.arrow ≫ p.hom)
  have : Epi (eI ▷ A.X) := (tensorRight A.X).map_epi eI
  have : Epi ((imageSubobject (I.arrow ≫ p.hom) : C) ◁ p.hom) :=
    (tensorLeft (imageSubobject (I.arrow ≫ p.hom) : C)).map_epi p.hom
  have : Epi (eI ⊗ₘ p.hom) := by rw [tensorHom_def]; infer_instance
  apply (Subobject.factors_comp_iff_of_epi _ (eI ⊗ₘ p.hom) _).mp
  have hw : (eI ⊗ₘ p.hom) ≫
      ((imageSubobject (I.arrow ≫ p.hom)).arrow ⊗ₘ 𝟙 B.X) ≫ μ[B.X] =
      ((I.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]) ≫ p.hom := by
    rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.comp_id, Category.id_comp, eI, imageSubobject_arrow_comp]
  rw [hw, ← I.factorThru_arrow _ hI, Category.assoc]
  exact imageSubobject_factors_comp_self _ _

/-- CSZ Proposition 8.13: the quotient by a greatest nilpotent ideal has no nonzero
nilpotent two-sided ideal. The cokernel projection and all products are ambient ones. -/
lemma radical_quotient_nilpotent_ideal_eq_bot {Q : Mon C} (R : Subobject A.X)
    (q : A ⟶ Q) [Epi q.hom] (hqzero : R.arrow ≫ q.hom = 0)
    (hq : IsColimit (CokernelCofork.ofπ q.hom hqzero))
    (hRnil : ∃ m, imagePositivePower A R m = ⊥)
    (hRgreat : ∀ L : Subobject A.X,
      L.Factors ((𝟙 A.X ⊗ₘ L.arrow) ≫ μ[A.X]) →
      L.Factors ((L.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]) →
      (∃ n, imagePositivePower A L n = ⊥) → L ≤ R)
    (I : Subobject Q.X) (hIl : I.Factors ((𝟙 Q.X ⊗ₘ I.arrow) ≫ μ[Q.X]))
    (hIr : I.Factors ((I.arrow ⊗ₘ 𝟙 Q.X) ≫ μ[Q.X]))
    (hInil : ∃ n, imagePositivePower Q I n = ⊥) : I = ⊥ := by
  obtain ⟨m, hm⟩ := hRnil
  obtain ⟨n, hn⟩ := hInil
  have hK : imagePositivePower A (kernelSubobject q.hom) m = ⊥ := by
    apply bot_unique
    simpa only [hm] using
      imagePositivePower_mono (A := A) (kernelSubobject_le_of_cokernel R q hqzero hq) m
  have hL := imagePositivePower_pullback_eq_bot q I n m hn hK
  exact subobject_eq_bot_of_pullback_le q R I hqzero
    (hRgreat _ (pullback_left_ideal q I hIl) (pullback_right_ideal q I hIr) ⟨_, hL⟩)

/-- An epimorphic algebra map to a nilpotent-free algebra annihilates every nilpotent
ideal in its source. -/
lemma monoid_map_kills_nilpotent_ideal (p : A ⟶ B) [Epi p.hom] (R : Subobject A.X)
    (hRl : R.Factors ((𝟙 A.X ⊗ₘ R.arrow) ≫ μ[A.X]))
    (hRr : R.Factors ((R.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]))
    (hRnil : ∃ n, imagePositivePower A R n = ⊥)
    (hB : ∀ I : Subobject B.X,
      I.Factors ((𝟙 B.X ⊗ₘ I.arrow) ≫ μ[B.X]) →
      I.Factors ((I.arrow ⊗ₘ 𝟙 B.X) ≫ μ[B.X]) →
      (∃ n, imagePositivePower B I n = ⊥) → I = ⊥) : R.arrow ≫ p.hom = 0 := by
  obtain ⟨n, hn⟩ := hRnil
  have hp := iterate_image_multiplication_map p R n
  change (Subobject.exists p.hom).obj (imagePositivePower A R n) =
    imagePositivePower B (imageSubobject (R.arrow ≫ p.hom)) n at hp
  have hI : imagePositivePower B (imageSubobject (R.arrow ≫ p.hom)) n = ⊥ := by
    rw [← hp, hn, Subobject.exists_eq_imageSubobject, Subobject.bot_arrow, zero_comp,
      imageSubobject_zero]
  exact (imageSubobject_eq_bot_iff _).mp
    (hB _ (image_left_ideal p R hRl) (image_right_ideal p R hRr) ⟨_, hI⟩)

/-- An ambient cokernel quotient gives the unique native monoid factorization of any map
that annihilates its defining ideal. -/
lemma existsUnique_monoid_factor_of_cokernel {Q : Mon C} (R : Subobject A.X)
    (q : A ⟶ Q) [Epi q.hom] (hqzero : R.arrow ≫ q.hom = 0)
    (hq : IsColimit (CokernelCofork.ofπ q.hom hqzero)) (p : A ⟶ B)
    (hpzero : R.arrow ≫ p.hom = 0) : ∃! f : Q ⟶ B, q ≫ f = p := by
  obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' hq p.hom hpzero
  change Q.X ⟶ B.X at f
  change q.hom ≫ f = p.hom at hf
  have : Epi (q.hom ▷ A.X) := (tensorRight A.X).map_epi q.hom
  have : Epi (Q.X ◁ q.hom) := (tensorLeft Q.X).map_epi q.hom
  have : Epi (q.hom ⊗ₘ q.hom) := by rw [tensorHom_def]; infer_instance
  have : IsMonHom f := {
    one_hom := by
      rw [← IsMonHom.one_hom q.hom, Category.assoc, hf, IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_epi (q.hom ⊗ₘ q.hom)).mp
      rw [← IsMonHom.mul_hom_assoc q.hom, hf, IsMonHom.mul_hom]
      rw [tensorHom_comp_tensorHom_assoc, hf] }
  refine ⟨⟨f⟩, ?_, ?_⟩
  · ext
    exact hf
  · intro g hg
    ext
    apply (cancel_epi q.hom).mp
    change q.hom ≫ g.hom = q.hom ≫ f
    rw [hf]
    exact congrArg Mon.Hom.hom hg

/-- The radical quotient is universal among ambient-epimorphic quotients whose target
has no nonzero nilpotent two-sided ideals. -/
lemma radical_quotient_existsUnique_factor {Q : Mon C} (R : Subobject A.X)
    (q : A ⟶ Q) [Epi q.hom] (hqzero : R.arrow ≫ q.hom = 0)
    (hq : IsColimit (CokernelCofork.ofπ q.hom hqzero))
    (hRl : R.Factors ((𝟙 A.X ⊗ₘ R.arrow) ≫ μ[A.X]))
    (hRr : R.Factors ((R.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]))
    (hRnil : ∃ n, imagePositivePower A R n = ⊥)
    (p : A ⟶ B) [Epi p.hom]
    (hB : ∀ I : Subobject B.X,
      I.Factors ((𝟙 B.X ⊗ₘ I.arrow) ≫ μ[B.X]) →
      I.Factors ((I.arrow ⊗ₘ 𝟙 B.X) ≫ μ[B.X]) →
      (∃ n, imagePositivePower B I n = ⊥) → I = ⊥) : ∃! f : Q ⟶ B, q ≫ f = p :=
  existsUnique_monoid_factor_of_cokernel R q hqzero hq p
    (monoid_map_kills_nilpotent_ideal p R hRl hRr hRnil hB)

/-- Under the nilpotent-ideal exactness criterion, the radical quotient is exact and
universal among ambient-epimorphic exact quotients. CSZ Theorem 7.1 supplies this criterion
for finite tensor categories; it is not asserted for general abelian monoidal categories. -/
lemma radical_quotient_maximal_exact_of_criterion {Q : Mon C} (Exact : Mon C → Prop)
    (hCriterion : ∀ M : Mon C, Exact M ↔ ∀ I : Subobject M.X,
      I.Factors ((𝟙 M.X ⊗ₘ I.arrow) ≫ μ[M.X]) →
      I.Factors ((I.arrow ⊗ₘ 𝟙 M.X) ≫ μ[M.X]) →
      (∃ n, imagePositivePower M I n = ⊥) → I = ⊥)
    (R : Subobject A.X) (q : A ⟶ Q) [Epi q.hom] (hqzero : R.arrow ≫ q.hom = 0)
    (hq : IsColimit (CokernelCofork.ofπ q.hom hqzero))
    (hRl : R.Factors ((𝟙 A.X ⊗ₘ R.arrow) ≫ μ[A.X]))
    (hRr : R.Factors ((R.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]))
    (hRnil : ∃ n, imagePositivePower A R n = ⊥)
    (hRgreat : ∀ L : Subobject A.X,
      L.Factors ((𝟙 A.X ⊗ₘ L.arrow) ≫ μ[A.X]) →
      L.Factors ((L.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]) →
      (∃ n, imagePositivePower A L n = ⊥) → L ≤ R) :
    Exact Q ∧ ∀ (M : Mon C) (p : A ⟶ M) [Epi p.hom],
      Exact M → ∃! f : Q ⟶ M, q ≫ f = p := by
  refine ⟨(hCriterion Q).mpr ?_, ?_⟩
  · exact radical_quotient_nilpotent_ideal_eq_bot R q hqzero hq hRnil hRgreat
  · intro M p hp hM
    exact radical_quotient_existsUnique_factor R q hqzero hq hRl hRr hRnil p
      ((hCriterion M).mp hM)

/-- Every nonzero simple quotient used in the maximal-proper-ideal step factors through
the radical quotient with exactly the same target. In particular its kernel contains `R`.
Finite length is needed to produce maximal proper ideals, not for this comparison. -/
lemma radical_quotient_simple_factor {Q : Mon C} (R : Subobject A.X)
    (q : A ⟶ Q) [Epi q.hom] (hqzero : R.arrow ≫ q.hom = 0)
    (hq : IsColimit (CokernelCofork.ofπ q.hom hqzero))
    (hRl : R.Factors ((𝟙 A.X ⊗ₘ R.arrow) ≫ μ[A.X]))
    (hRr : R.Factors ((R.arrow ⊗ₘ 𝟙 A.X) ≫ μ[A.X]))
    (hRnil : ∃ n, imagePositivePower A R n = ⊥)
    (p : A ⟶ B) [Epi p.hom] (hNZ : (⊥ : Subobject B.X) ≠ ⊤)
    (hSimple : ∀ I : Subobject B.X,
      I.Factors ((𝟙 B.X ⊗ₘ I.arrow) ≫ μ[B.X]) →
      I.Factors ((I.arrow ⊗ₘ 𝟙 B.X) ≫ μ[B.X]) → I = ⊥ ∨ I = ⊤) :
    R ≤ kernelSubobject p.hom ∧ ∃! f : Q ⟶ B, q ≫ f = p := by
  have hB := simple_nilpotent_ideal_eq_bot hNZ hSimple
  have hR := monoid_map_kills_nilpotent_ideal p R hRl hRr hRnil hB
  exact ⟨le_kernelSubobject _ _ hR,
    existsUnique_monoid_factor_of_cokernel R q hqzero hq p hR⟩

end CategoryTheory.MonoidalCategory
