/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.HomLaurentSupport
public import TauCeti.LinearAlgebra.TensorProduct.Hom
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Scalar extension of whole graded Hom objects

For a finitely generated graded source `P`, every ungraded linear map `P →ₗ[A] Q` is a
finite sum of homogeneous maps. This file bundles these maps as a graded module. Its degree-`d`
piece is the space of maps of homogeneous degree `d`, equivalently the native degree-zero maps
`P ⟶ Q{-d}`.

The grading retains all degrees before scalar extension. This is essential for nonflat
specializations: degree zero after base change need not be the base change of the old degree-zero
piece.

## Main definitions

* `TauCeti.GradedModuleCat.gradedHom`: the whole graded module of linear maps.
* `TauCeti.GradedModuleCat.gradedHomOf`: a native graded map into a shift as a homogeneous map.
* `TauCeti.GradedModuleCat.gradedHomTo`: a homogeneous map as a native graded map into a shift.
* `TauCeti.GradedModuleCat.gradedHomId`: the homogeneous identity.
* `TauCeti.GradedModuleCat.gradedHomComp`: composition of homogeneous maps.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

namespace TauCeti.GradedModuleCat

universe uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

variable (P Q : GradedModuleCat.{uA} 𝒜)

/-! ### The whole graded Hom module -/

/-- Negation as a self-inverse equivalence of integer degrees. -/
@[expose]
def intDegreeNegEquiv : ℤ ≃ ℤ where
  toFun d := -d
  invFun d := -d
  left_inv d := neg_neg d
  right_inv d := neg_neg d

@[simp]
theorem intDegreeNegEquiv_symm_apply (d : ℤ) : intDegreeNegEquiv.symm d = -d :=
  rfl

/-- Reindex the direct sum of native maps `P ⟶ Q{j}` by `j = -d`, then forget the grading.
This is the carrier equivalence used to transport the standard direct-sum grading. -/
@[expose]
noncomputable def gradedHomLinearEquiv [Module.Finite A P] :
    DirectSum ℤ (fun d ↦ P ⟶ Q.shiftObj (intDegreeNegEquiv.symm d)) ≃ₗ[k]
      (P →ₗ[A] Q) :=
  (DirectSum.lequivCongrLeft k (M := fun j ↦ P ⟶ Q.shiftObj j) intDegreeNegEquiv).symm ≪≫ₗ
    homShiftDirectSumEquiv P Q

/-- A single degree-`d` summand is sent to its underlying linear map. -/
@[simp]
theorem gradedHomLinearEquiv_of [Module.Finite A P] (d : ℤ)
    (f : P ⟶ Q.shiftObj (intDegreeNegEquiv.symm d)) :
    gradedHomLinearEquiv P Q
        (DirectSum.of
          (fun e : ℤ ↦ P ⟶ Q.shiftObj (intDegreeNegEquiv.symm e)) d f) = f.hom := by
  classical
  rw [gradedHomLinearEquiv, LinearEquiv.trans_apply,
    ← DirectSum.lof_eq_of k ℤ
      (fun e : ℤ ↦ P ⟶ Q.shiftObj (intDegreeNegEquiv.symm e)) d f,
    DirectSum.lequivCongrLeft_symm_lof,
    DirectSum.lof_eq_of k ℤ (fun j : ℤ ↦ P ⟶ Q.shiftObj j)
      (intDegreeNegEquiv.symm d) f]
  exact homShiftDirectSumEquiv_of P Q (intDegreeNegEquiv.symm d) f

/-- The internal grading on all `A`-linear maps `P →ₗ[A] Q`, transported from the direct
sum of native maps `P ⟶ Q{-d}`. -/
@[expose]
noncomputable def gradedHomGrading [Module.Finite A P] :
    InternalGrading k (P →ₗ[A] Q) ℤ :=
  (InternalGrading.ofDecomposition
      (DirectSum.summand k
        (fun d : ℤ ↦ P ⟶ Q.shiftObj (intDegreeNegEquiv.symm d)))).map
    (gradedHomLinearEquiv P Q)

/-- The degree-`d` piece of the whole Hom grading consists exactly of the maps homogeneous of
degree `d`. -/
theorem mem_gradedHomGrading_piece_iff [Module.Finite A P] (d : ℤ) (f : P →ₗ[A] Q) :
    f ∈ (gradedHomGrading P Q).piece d ↔
      LinearMap.IsHomogeneous f P.grading.piece Q.grading.piece d := by
  classical
  rw [gradedHomGrading, InternalGrading.map_piece]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [InternalGrading.ofDecomposition_piece] at hx
    obtain ⟨g, rfl⟩ := DirectSum.mem_summand.mp hx
    change LinearMap.IsHomogeneous
      (gradedHomLinearEquiv P Q
        (DirectSum.of
          (fun e : ℤ ↦ P ⟶ Q.shiftObj (intDegreeNegEquiv.symm e)) d g))
      P.grading.piece Q.grading.piece d
    rw [gradedHomLinearEquiv_of]
    simpa only [intDegreeNegEquiv_symm_apply, sub_neg_eq_add, zero_sub, zero_add] using
      (_root_.LinearMap.isHomogeneous_shiftObj_iff
        (M := P) (N := Q) g.hom (intDegreeNegEquiv.symm d) 0).1 g.isHomogeneous
  · intro hf
    let g : P ⟶ Q.shiftObj (intDegreeNegEquiv.symm d) := ofHom f <|
      (_root_.LinearMap.isHomogeneous_shiftObj_iff
        (M := P) (N := Q) f (intDegreeNegEquiv.symm d) 0).2 (by
          simpa only [intDegreeNegEquiv_symm_apply, sub_neg_eq_add, zero_add] using hf)
    refine ⟨DirectSum.of
        (fun e : ℤ ↦ P ⟶ Q.shiftObj (intDegreeNegEquiv.symm e)) d g,
      ?_, ?_⟩
    · rw [InternalGrading.ofDecomposition_piece]
      exact DirectSum.of_mem_summand (R := k)
        (M := fun e : ℤ ↦ P ⟶ Q.shiftObj (intDegreeNegEquiv.symm e)) d g
    exact gradedHomLinearEquiv_of P Q d g

/-- Homogeneous scalar multiplication on the whole Hom grading. -/
theorem gradedHom_smul_mem [Module.Finite A P] {i d : ℤ} {a : A}
    (ha : a ∈ 𝒜 i) {f : P →ₗ[A] Q} (hf : f ∈ (gradedHomGrading P Q).piece d) :
    a • f ∈ (gradedHomGrading P Q).piece (i + d) := by
  rw [mem_gradedHomGrading_piece_iff] at hf ⊢
  rw [LinearMap.isHomogeneous_def] at hf ⊢
  intro p x hx
  rw [LinearMap.smul_apply]
  simpa only [vadd_eq_add, add_assoc, add_left_comm, add_comm] using
    SetLike.GradedSMul.smul_mem ha (hf p x hx)

/-- The **whole graded Hom module** from a finitely generated graded module `P` to an arbitrary
graded module `Q`. Its carrier is the full module of `A`-linear maps, not only degree-zero maps. -/
@[expose, implicit_reducible]
noncomputable def gradedHom [Module.Finite A P] : GradedModuleCat.{uA} 𝒜 where
  carrier := P →ₗ[A] Q
  grading := gradedHomGrading P Q
  gradedSMul := ⟨fun {_ _} _ _ ha hf ↦ gradedHom_smul_mem P Q ha hf⟩

/-- Membership in degree `d` of `gradedHom P Q` is homogeneity of degree `d`. -/
@[simp]
theorem mem_gradedHom_piece_iff [Module.Finite A P] (d : ℤ) (f : P →ₗ[A] Q) :
    f ∈ (gradedHom P Q).grading.piece d ↔
      LinearMap.IsHomogeneous f P.grading.piece Q.grading.piece d :=
  mem_gradedHomGrading_piece_iff P Q d f

/-- Regard a native degree-zero map `P ⟶ Q{-d}` as a degree-`d` element of the whole Hom. -/
@[expose]
noncomputable def gradedHomOf [Module.Finite A P] (d : ℤ) (f : P ⟶ Q.shiftObj (-d)) :
    (gradedHom P Q).grading.piece d :=
  ⟨f.hom, (mem_gradedHom_piece_iff P Q d f.hom).2 <| by
    simpa only [sub_neg_eq_add, zero_sub, zero_add] using
      (_root_.LinearMap.isHomogeneous_shiftObj_iff
        (M := P) (N := Q) f.hom (-d) 0).1 f.isHomogeneous⟩

/-- The underlying map of `gradedHomOf` is the original underlying map. -/
@[simp]
theorem coe_gradedHomOf [Module.Finite A P] (d : ℤ) (f : P ⟶ Q.shiftObj (-d)) :
    (gradedHomOf P Q d f).val = f.hom :=
  rfl

/-- Regard a degree-`d` element of the whole Hom as a native degree-zero map `P ⟶ Q{-d}`. -/
@[expose]
noncomputable def gradedHomTo [Module.Finite A P] (d : ℤ)
    (f : (gradedHom P Q).grading.piece d) : P ⟶ Q.shiftObj (-d) :=
  ofHom f.val <| (_root_.LinearMap.isHomogeneous_shiftObj_iff
    (M := P) (N := Q) f.val (-d) 0).2 <| by
      simpa only [sub_neg_eq_add, zero_add] using
        (mem_gradedHom_piece_iff P Q d f.val).1 f.property

/-- The underlying map of `gradedHomTo` is the given homogeneous map. -/
@[simp]
theorem hom_gradedHomTo [Module.Finite A P] (d : ℤ)
    (f : (gradedHom P Q).grading.piece d) : (gradedHomTo P Q d f).hom = f.val :=
  rfl

/-! ### Unit and composition -/

/-- The identity is a degree-zero element of the whole endomorphism module. -/
@[expose]
noncomputable def gradedHomId [Module.Finite A P] :
    (gradedHom P P).grading.piece 0 :=
  ⟨LinearMap.id, (mem_gradedHom_piece_iff P P 0 LinearMap.id).2
    (LinearMap.isHomogeneous_id P.grading.piece)⟩

/-- The underlying linear map of the homogeneous identity is the identity. -/
@[simp]
theorem coe_gradedHomId [Module.Finite A P] :
    (gradedHomId P).val = (LinearMap.id : P →ₗ[A] P) :=
  rfl

/-- Composition sends degrees `d` and `e` to degree `d + e`. -/
@[expose]
noncomputable def gradedHomComp (R : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A P] [Module.Finite A Q] (d e : ℤ)
    (f : (gradedHom P Q).grading.piece d)
    (g : (gradedHom Q R).grading.piece e) :
    (gradedHom P R).grading.piece (d + e) :=
  ⟨g.val ∘ₗ f.val, (mem_gradedHom_piece_iff P R (d + e) _).2 <|
    ((mem_gradedHom_piece_iff Q R e g.val).1 g.property).comp
      ((mem_gradedHom_piece_iff P Q d f.val).1 f.property)⟩

/-- Composition in the whole graded Hom is ordinary composition of linear maps. -/
@[simp]
theorem coe_gradedHomComp (R : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A P] [Module.Finite A Q] (d e : ℤ)
    (f : (gradedHom P Q).grading.piece d)
    (g : (gradedHom Q R).grading.piece e) :
    (gradedHomComp P Q R d e f g).val = g.val ∘ₗ f.val :=
  rfl

/-! ### Unsigned tensor product -/

/-- The tensor product object of two finite graded modules is finite. -/
instance moduleFinite_tensorObj (P' : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A P] [Module.Finite A P'] :
    Module.Finite A (P ⊗ P' : GradedModuleCat.{uA} 𝒜) := by
  change Module.Finite A (P ⊗[A] P')
  infer_instance

/-- The tensor product object of two projective graded modules is projective. -/
instance moduleProjective_tensorObj (P' : GradedModuleCat.{uA} 𝒜)
    [Module.Projective A P] [Module.Projective A P'] :
    Module.Projective A (P ⊗ P' : GradedModuleCat.{uA} 𝒜) := by
  change Module.Projective A (P ⊗[A] P')
  infer_instance

/-- Tensoring homogeneous maps is homogeneous of the sum of their degrees. This is the
unsigned tensor operation: no Koszul sign is inserted. -/
@[expose]
noncomputable def gradedHomTensor (P' Q' : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A P] [Module.Finite A P'] (d e : ℤ)
    (f : (gradedHom P Q).grading.piece d)
    (g : (gradedHom P' Q').grading.piece e) :
    (gradedHom (P ⊗ P') (Q ⊗ Q')).grading.piece (d + e) :=
  ⟨TensorProduct.map f.val g.val, (mem_gradedHom_piece_iff (P ⊗ P') (Q ⊗ Q') _ _).2 <|
    ((mem_gradedHom_piece_iff P Q d f.val).1 f.property).tensorProductOver 𝒜
      ((mem_gradedHom_piece_iff P' Q' e g.val).1 g.property)⟩

/-! The unsigned tensor operation is the ordinary factorwise tensor product of linear maps. -/
@[simp]
theorem coe_gradedHomTensor (P' Q' : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A P] [Module.Finite A P'] (d e : ℤ)
    (f : (gradedHom P Q).grading.piece d)
    (g : (gradedHom P' Q').grading.piece e) :
    (gradedHomTensor P Q P' Q' d e f g).val = TensorProduct.map f.val g.val :=
  rfl

/-! ### Shifts -/

omit [GradedAlgebra 𝒜] in
/-- Shifting the source by `a` and the target by `b` changes the degree of an underlying
linear map from `d` to `d + a - b`. -/
theorem isHomogeneous_shiftObj_iff (a b d : ℤ) (f : P →ₗ[A] Q) :
    LinearMap.IsHomogeneous f (P.shiftObj a).grading.piece
        (Q.shiftObj b).grading.piece d ↔
      LinearMap.IsHomogeneous f P.grading.piece Q.grading.piece (d + a - b) := by
  rw [LinearMap.isHomogeneous_def, LinearMap.isHomogeneous_def]
  constructor
  · intro hf p x hx
    have hx' : x ∈ (P.shiftObj a).grading.piece (p + a) :=
      (mem_shiftObj_piece_iff P a (p + a) x).2 (by
        simpa using hx)
    have hy := hf (p + a) x hx'
    have hy' := (mem_shiftObj_piece_iff Q b (p + a + d) (f x)).1 hy
    have heq : p + a + d - b = p + (d + a - b) := by abel
    rwa [heq] at hy'
  · intro hf p x hx
    have hx' := (mem_shiftObj_piece_iff P a p x).1 hx
    have hy := hf (p - a) x hx'
    exact (mem_shiftObj_piece_iff Q b (p + d) (f x)).2 (by
      have heq : p - a + (d + a - b) = p + d - b := by abel
      rwa [heq] at hy)

/-- The whole Hom from `P{a}` to `Q{b}` is the shift by `b - a` of the whole Hom from
`P` to `Q`. The underlying equivalence is the identity. -/
@[expose]
noncomputable def gradedHomShiftIso [Module.Finite A P] (a b : ℤ) :
    gradedHom (P.shiftObj a) (Q.shiftObj b) ≅ (gradedHom P Q).shiftObj (b - a) :=
  isoMk (LinearEquiv.refl A (P →ₗ[A] Q)) fun d f ↦ by
    rw [mem_gradedHom_piece_iff, mem_shiftObj_piece_iff, mem_gradedHom_piece_iff]
    change LinearMap.IsHomogeneous f (P.shiftObj a).grading.piece
      (Q.shiftObj b).grading.piece d ↔
        LinearMap.IsHomogeneous f P.grading.piece Q.grading.piece (d - (b - a))
    constructor
    · intro h
      have h' := (isHomogeneous_shiftObj_iff P Q a b d f).1 h
      have heq : d + a - b = d - (b - a) := by omega
      rwa [heq] at h'
    · intro h
      apply (isHomogeneous_shiftObj_iff P Q a b d f).2
      have heq : d + a - b = d - (b - a) := by omega
      rwa [heq]

/-- The whole-Hom shift equivalence is the identity on underlying linear maps. -/
@[simp]
theorem gradedHomShiftIso_hom_hom [Module.Finite A P] (a b : ℤ) :
    (gradedHomShiftIso P Q a b).hom.hom = LinearMap.id :=
  rfl

/-! ### Finite-projective scalar extension -/

section BaseChange

variable {B : Type uA} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

variable (M N : GradedModuleCat.{uA} 𝒜)

/-- The ordinary finite-projective Hom base-change equivalence, on the carriers of the whole
graded Hom objects. -/
@[expose]
noncomputable def gradedHomBaseChangeLinearEquiv [Module.Finite A M] [Module.Projective A M] :
    B ⊗[A] (M →ₗ[A] N) ≃ₗ[B] ((extendScalarsObj hφ M) →ₗ[B]
      (extendScalarsObj hφ N)) :=
  (LinearMap.isBaseChange_baseChangeHom A B M N).equiv

/-- On a pure tensor, the Hom comparison is scalar multiplication of the base-changed map. -/
@[simp]
theorem gradedHomBaseChangeLinearEquiv_tmul [Module.Finite A M] [Module.Projective A M]
    (b : B) (f : M →ₗ[A] N) :
    gradedHomBaseChangeLinearEquiv hφ M N (b ⊗ₜ[A] f) = b • f.baseChange B :=
  IsBaseChange.equiv_tmul (LinearMap.isBaseChange_baseChangeHom A B M N) b f

/-- Source and target shifts do not change the underlying finite-projective Hom comparison.
Together with `extendScalarsShiftIso`, whose components are identities, this is the source and
target shift compatibility square. -/
@[simp]
theorem gradedHomBaseChangeLinearEquiv_shiftObj [Module.Finite A M] [Module.Projective A M]
    (a b : ℤ) :
    gradedHomBaseChangeLinearEquiv hφ (M.shiftObj a) (N.shiftObj b) =
      gradedHomBaseChangeLinearEquiv hφ M N :=
  rfl

/-- The Hom comparison carries the pure tensor of the identity to the identity. -/
@[simp]
theorem gradedHomBaseChangeLinearEquiv_id [Module.Finite A M] [Module.Projective A M] :
    gradedHomBaseChangeLinearEquiv hφ M M
        ((1 : B) ⊗ₜ[A] (LinearMap.id : M →ₗ[A] M)) =
      (LinearMap.id : extendScalarsObj hφ M →ₗ[B] extendScalarsObj hφ M) := by
  rw [gradedHomBaseChangeLinearEquiv_tmul, one_smul, LinearMap.baseChange_id]

/-- On endomorphisms, the whole-Hom comparison is the underlying equivalence of the
finite-projective endomorphism-algebra comparison. Thus multiplication is composition and the
comparison remains valid simultaneously in every homogeneous degree. -/
theorem gradedHomBaseChangeLinearEquiv_end [Module.Finite A M] [Module.Projective A M] :
    gradedHomBaseChangeLinearEquiv hφ M M =
      (Module.End.baseChangeAlgEquiv A B M).toLinearEquiv := by
  apply LinearEquiv.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b f =>
    rw [gradedHomBaseChangeLinearEquiv_tmul]
    exact (Module.End.baseChangeAlgEquiv_tmul A B M b f).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The Hom comparison intertwines composition on pure tensors. Coefficients multiply in
the same unsigned order as evaluation. -/
theorem gradedHomBaseChangeLinearEquiv_comp
    (L : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Finite A M] [Module.Projective A M]
    (b c : B) (f : L →ₗ[A] M) (g : M →ₗ[A] N) :
    gradedHomBaseChangeLinearEquiv hφ L N
        ((c * b) ⊗ₜ[A] (g ∘ₗ f)) =
      gradedHomBaseChangeLinearEquiv hφ M N (c ⊗ₜ[A] g) ∘ₗ
        gradedHomBaseChangeLinearEquiv hφ L M (b ⊗ₜ[A] f) := by
  rw [gradedHomBaseChangeLinearEquiv_tmul, gradedHomBaseChangeLinearEquiv_tmul,
    gradedHomBaseChangeLinearEquiv_tmul, LinearMap.baseChange_comp]
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

/-- Naturality in the target: postcomposition commutes with the whole-Hom comparison. -/
theorem gradedHomBaseChangeLinearEquiv_postcomp
    [Module.Finite A M] [Module.Projective A M]
    (O : GradedModuleCat.{uA} 𝒜) (b : B) (f : M →ₗ[A] N) (g : N →ₗ[A] O) :
    g.baseChange B ∘ₗ gradedHomBaseChangeLinearEquiv hφ M N (b ⊗ₜ[A] f) =
      gradedHomBaseChangeLinearEquiv hφ M O (b ⊗ₜ[A] (g ∘ₗ f)) := by
  rw [gradedHomBaseChangeLinearEquiv_tmul, gradedHomBaseChangeLinearEquiv_tmul,
    LinearMap.baseChange_comp, LinearMap.comp_smul]

/-- Naturality in the source: precomposition commutes with the whole-Hom comparison. -/
theorem gradedHomBaseChangeLinearEquiv_precomp
    (L : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Finite A M] [Module.Projective A M]
    (b : B) (f : L →ₗ[A] M) (g : M →ₗ[A] N) :
    gradedHomBaseChangeLinearEquiv hφ M N (b ⊗ₜ[A] g) ∘ₗ f.baseChange B =
      gradedHomBaseChangeLinearEquiv hφ L N (b ⊗ₜ[A] (g ∘ₗ f)) := by
  rw [gradedHomBaseChangeLinearEquiv_tmul, gradedHomBaseChangeLinearEquiv_tmul,
    LinearMap.baseChange_comp, LinearMap.smul_comp]

/-- The source-and-target shift square commutes with the native scalar-extension shift
isomorphisms. All three comparison maps are identities on the relevant underlying carriers. -/
theorem gradedHomBaseChangeLinearEquiv_shift_square
    [Module.Finite A M] [Module.Projective A M]
    (a b : ℤ) (x : B ⊗[A] (M →ₗ[A] N)) :
    ((extendScalarsShiftIso hφ b).hom.app N).hom ∘ₗ
        gradedHomBaseChangeLinearEquiv hφ (M.shiftObj a) (N.shiftObj b) x =
      gradedHomBaseChangeLinearEquiv hφ M N x ∘ₗ
        ((extendScalarsShiftIso hφ a).hom.app M).hom := by
  rw [extendScalarsShiftIso_hom_app_hom, extendScalarsShiftIso_hom_app_hom,
    LinearMap.id_comp, LinearMap.comp_id, gradedHomBaseChangeLinearEquiv_shiftObj]

/-- The whole-Hom comparison intertwines the unsigned tensor operation with the monoidal
comparison for scalar extension. -/
theorem gradedHomBaseChangeLinearEquiv_tensor
    (M' N' : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A M] [Module.Projective A M]
    [Module.Finite A M'] [Module.Projective A M']
    (f : M →ₗ[A] N) (g : M' →ₗ[A] N') :
    (extendScalarsTensorIso hφ N N').hom.hom ∘ₗ
        gradedHomBaseChangeLinearEquiv hφ (M ⊗ M') (N ⊗ N')
          ((1 : B) ⊗ₜ[A] TensorProduct.map f g) =
      TensorProduct.map
          (gradedHomBaseChangeLinearEquiv hφ M N ((1 : B) ⊗ₜ[A] f))
          (gradedHomBaseChangeLinearEquiv hφ M' N' ((1 : B) ⊗ₜ[A] g)) ∘ₗ
        (extendScalarsTensorIso hφ M M').hom.hom := by
  rw [gradedHomBaseChangeLinearEquiv_tmul, gradedHomBaseChangeLinearEquiv_tmul,
    gradedHomBaseChangeLinearEquiv_tmul, one_smul, one_smul, one_smul]
  rw [extendScalarsTensorIso_hom_hom, extendScalarsTensorIso_hom_hom]
  exact LinearMap.distribBaseChange_comp_baseChange_map (R := A) (A := B) f g

/-- Scalar extension preserves the degree of a homogeneous linear map between graded modules. -/
theorem isHomogeneous_baseChange {d : ℤ} {f : M →ₗ[A] N}
    (hf : LinearMap.IsHomogeneous f M.grading.piece N.grading.piece d) :
    LinearMap.IsHomogeneous (f.baseChange B)
      (extendScalarsObj hφ M).grading.piece (extendScalarsObj hφ N).grading.piece d := by
  let _ : SetLike.GradedSMul 𝒜 (InternalGrading.ofDecomposition ℬ).piece :=
    InternalGrading.gradedSMul_ofDecomposition_of_algebraMap_mem hφ
  refine (InternalGrading.ofDecomposition ℬ).isHomogeneous_of_tmul_mem_tensorProductOver
    𝒜 M.grading (extendScalarsObj hφ N).grading.piece (f.baseChange B) d
      fun {p q b m} hb hm ↦ ?_
  rw [LinearMap.baseChange_tmul]
  simpa only [add_assoc] using
    (InternalGrading.ofDecomposition ℬ).tmul_mem_tensorProductOver 𝒜 N.grading hb
      (hf.map_mem hm)

/-- Multiplying a homogeneous base-changed map by a homogeneous coefficient adds the two
degrees. -/
theorem isHomogeneous_smul_baseChange {i d : ℤ} {b : B} (hb : b ∈ ℬ i)
    {f : M →ₗ[A] N} (hf : LinearMap.IsHomogeneous f M.grading.piece N.grading.piece d) :
    LinearMap.IsHomogeneous (b • f.baseChange B)
      (extendScalarsObj hφ M).grading.piece (extendScalarsObj hφ N).grading.piece (i + d) := by
  let _ : SetLike.GradedSMul 𝒜 (InternalGrading.ofDecomposition ℬ).piece :=
    InternalGrading.gradedSMul_ofDecomposition_of_algebraMap_mem hφ
  let _ : SetLike.GradedSMul ℬ (extendScalarsObj hφ N).grading.piece :=
    (extendScalarsObj hφ N).gradedSMul
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [LinearMap.smul_apply]
  have hm := (isHomogeneous_baseChange hφ M N hf).map_mem hx
  simpa only [vadd_eq_add, add_assoc, add_left_comm, add_comm] using
    SetLike.GradedSMul.smul_mem hb hm

/-- The finite-projective Hom comparison preserves every homogeneous degree. -/
theorem gradedHomBaseChange_isHomogeneous [Module.Finite A M] [Module.Projective A M] :
    LinearMap.IsHomogeneous (gradedHomBaseChangeLinearEquiv hφ M N).toLinearMap
      (extendScalarsObj hφ (gradedHom M N)).grading.piece
      (gradedHom (extendScalarsObj hφ M) (extendScalarsObj hφ N)).grading.piece 0 := by
  let _ : SetLike.GradedSMul 𝒜 (InternalGrading.ofDecomposition ℬ).piece :=
    InternalGrading.gradedSMul_ofDecomposition_of_algebraMap_mem hφ
  rw [LinearMap.isHomogeneous_def]
  intro d z hz
  rw [add_zero]
  change z ∈ ((gradedHom (extendScalarsObj hφ M)
    (extendScalarsObj hφ N)).grading.piece d).comap
      ((gradedHomBaseChangeLinearEquiv hφ M N).toLinearMap.restrictScalars k)
  refine extendScalarsObj_piece_le_of_add_eq hφ (gradedHom M N) (d := d) ?_ hz
  intro i j hij b hb f hf
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
  change gradedHomBaseChangeLinearEquiv hφ M N (b ⊗ₜ[A] f) ∈
    (gradedHom (extendScalarsObj hφ M) (extendScalarsObj hφ N)).grading.piece d
  rw [gradedHomBaseChangeLinearEquiv_tmul, mem_gradedHom_piece_iff]
  have hf' := (mem_gradedHom_piece_iff M N j f).1 hf
  simpa only [hij] using isHomogeneous_smul_baseChange hφ M N hb hf'

/-- The finite-projective Hom comparison restricts to an equivalence in every degree. -/
@[expose]
noncomputable def gradedHomBaseChangePieceEquiv [Module.Finite A M] [Module.Projective A M]
    (d : ℤ) :
    (extendScalarsObj hφ (gradedHom M N)).grading.piece d ≃ₗ[k]
      (gradedHom (extendScalarsObj hφ M) (extendScalarsObj hφ N)).grading.piece d :=
  LinearMap.IsHomogeneous.pieceEquiv
    (e := (gradedHomBaseChangeLinearEquiv hφ M N).restrictScalars k)
    ((gradedHomBaseChange_isHomogeneous hφ M N).restrictScalars k) d

/-- In particular, finite-projective Hom comparison identifies the degree-zero pieces. -/
@[expose]
noncomputable def gradedHomBaseChangeDegreeZeroEquiv
    [Module.Finite A M] [Module.Projective A M] :
    (extendScalarsObj hφ (gradedHom M N)).grading.piece 0 ≃ₗ[k]
      (gradedHom (extendScalarsObj hφ M) (extendScalarsObj hφ N)).grading.piece 0 :=
  gradedHomBaseChangePieceEquiv hφ M N 0

/-- **Whole graded Hom commutes with arbitrary scalar extension for a finite projective
source.** No flatness hypothesis is used. -/
@[expose]
noncomputable def gradedHomBaseChangeIso [Module.Finite A M] [Module.Projective A M] :
    extendScalarsObj hφ (gradedHom M N) ≅
      gradedHom (extendScalarsObj hφ M) (extendScalarsObj hφ N) :=
  isoMk (gradedHomBaseChangeLinearEquiv hφ M N) fun d z ↦
    (LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff
      (gradedHomBaseChange_isHomogeneous hφ M N) d z).symm

/-- The underlying equivalence of the graded Hom comparison is the ordinary
finite-projective base-change equivalence. -/
@[simp]
theorem gradedHomBaseChangeIso_hom_hom [Module.Finite A M] [Module.Projective A M] :
    (gradedHomBaseChangeIso hφ M N).hom.hom =
      (gradedHomBaseChangeLinearEquiv hφ M N).toLinearMap :=
  rfl

/-- The graded Hom comparison has the required pure-tensor formula
`(b ⊗ f)(b' ⊗ p) = bb' ⊗ f(p)`. -/
@[simp]
theorem gradedHomBaseChangeIso_hom_tmul_apply_tmul
    [Module.Finite A M] [Module.Projective A M]
    (b b' : B) (f : M →ₗ[A] N) (m : M) :
    gradedHomBaseChangeLinearEquiv hφ M N (b ⊗ₜ[A] f) (b' ⊗ₜ[A] m) =
      (b * b') ⊗ₜ[A] f m := by
  rw [gradedHomBaseChangeLinearEquiv_tmul, LinearMap.smul_apply,
    LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]

end BaseChange

end TauCeti.GradedModuleCat
