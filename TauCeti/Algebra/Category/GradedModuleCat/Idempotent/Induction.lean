/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ideal
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Corner
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.GradedModule.ChangeScalars
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Grading.Basic
public import TauCeti.RingTheory.Morita.Corner.Induction.Decomposition
import TauCeti.Algebra.DirectSum.DecompositionPi
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded induction along a homomorphism into a corner

Let `A` and `B` be graded `k`-algebras, `e` an idempotent of `B` of degree zero, and
`φ : A →ₐ[k] eBe` a homomorphism into the graded corner (`IsIdempotentElem.grading`) preserving
degrees. Induction `N ↦ Be ⊗_A N` along `φ` (`IsIdempotentElem.Induction`) sends graded
`A`-modules to graded `B`-modules: the tensor `be ⊗ n` of homogeneous `b` and `n` has degree
`|b| + |n|`. The balancing relations are homogeneous for this total degree, so the grading of the
balanced tensor product (`TauCeti.BalancedTensorProduct.grading`) applies; its pieces are stable
under `k`, which acts through `B` in degree zero.

Graded induction is left adjoint to graded restriction, the graded corner functor
`M ↦ eM` followed by restriction of scalars along `φ`: a degree-zero `B`-linear map
`f : Be ⊗_A N → M` corresponds to the degree-zero `A`-linear map `n ↦ f(e ⊗ n)`. This is
graded Frobenius reciprocity for non-unital homomorphisms `A → B` sending `1` to `e`, such as the
concatenation maps of quiver Hecke algebras and of their cyclotomic quotients. Forgetting the
gradings gives ungraded induction `IsIdempotentElem.Induction.functor`.

Right multiplication by a homogeneous intertwiner `z` of degree `d`, `be ⊗ n ↦ bez ⊗ n`, raises
degrees by `d`. Consequently a matrix-unit splitting `Be ⊗_A N ≃ (Bf ⊗_A N)^ι`
(`IsIdempotentElem.Induction.piEquiv`) along homogeneous matrix units `gₐ` detects degrees
componentwise, up to the degrees of the `gₐ`. This makes such splittings, for instance
the divided-power splittings of quiver Hecke algebras, graded direct-sum decompositions.

No flatness, finiteness or field hypothesis is used on the algebras or modules; the matrix-unit
splittings are indexed by a finite type.

The shift comparison and its component lemmas are adapted from
`TauCeti.GradedModuleCat.extendScalarsShiftIso` and its surrounding shift API in
`TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars`.

## Main definitions

* `IsIdempotentElem.inductionGrading`: the total-degree grading of `Be ⊗_A N`.
* `IsIdempotentElem.gradedInductionObj`: the graded induced module `Be ⊗_A N`.
* `IsIdempotentElem.gradedInductionFunctor`: graded induction as a functor.
* `IsIdempotentElem.gradedInductionAdjunction`: graded induction is left adjoint to
  `he.gradedCornerFunctor he₀ ⋙ GradedModuleCat.restrictScalars φ hφ`.
* `IsIdempotentElem.gradedInductionFunctorCompToModuleCatIso`: forgetting the grading gives
  ungraded induction.
* `IsIdempotentElem.gradedInductionShiftIso`: graded induction commutes with the grading shifts.
* `IsIdempotentElem.gradedInductionSpanSingletonIso`: `Be ⊗_A Af ≅ Bg` as graded modules, for
  `g = φ(f)`.

## Main results

* `IsIdempotentElem.tmul_mem_gradedInductionObj_piece`: `be ⊗ n` has degree `|b| + |n|`.
* `IsIdempotentElem.gradedInductionObj_isHomogeneous_of_tmul`: a linear map out of the induced
  module is homogeneous once it is so on the tensors of homogeneous elements.
* `IsIdempotentElem.isHomogeneous_mapCorner`: right multiplication by a homogeneous
  intertwiner of degree `d` is homogeneous of degree `d`.
* `IsIdempotentElem.gradedInductionProdIso`: a homogeneous split complex splits induction
  as a direct sum with shifted outer summands.
* `IsIdempotentElem.mem_gradedInductionObj_piece_iff_forall_piEquiv_mem`: a homogeneous
  matrix-unit splitting of the induced module detects degrees componentwise.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.5, for induction of graded modules and its adjunction.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, for induction along non-unital embeddings.
-/

public section

noncomputable section

open CategoryTheory MulOpposite TauCeti TauCeti.GradedModuleCat
open scoped Pointwise

universe v uk uA uB

namespace IsIdempotentElem

variable {k : Type uk} {A : Type uA} {B : Type uB} [CommRing k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {e : B} (he : IsIdempotentElem e) (he₀ : e ∈ ℬ 0)
  (φ : A →ₐ[k] he.Corner) (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ a ∈ he.grading ℬ i)

/-! ### The grading of the induced module -/

section Grading

/-- The value map `Be → B` as an additive map. -/
private def bimoduleVal : he.InductionBimodule (RingHomClass.toRingHom φ) →+ B where
  toFun := InductionBimodule.val
  map_zero' := InductionBimodule.val_zero
  map_add' := InductionBimodule.val_add

private theorem bimoduleVal_apply (x : he.InductionBimodule (RingHomClass.toRingHom φ)) :
    bimoduleVal he φ x = x.val :=
  rfl

include he₀ in
/-- The left ideal `Be` is graded by the pieces of `B`, since `e` has degree zero. -/
private def bimoduleGrading :
    InternalGrading ℤ (he.InductionBimodule (RingHomClass.toRingHom φ)) ℤ where
  piece p :=
    { carrier := {x | x.val ∈ ℬ p}
      add_mem' {x y} hx hy := by
        simpa only [Set.mem_ofPred_eq, InductionBimodule.val_add] using add_mem hx hy
      zero_mem' := by simp
      smul_mem' c x hx := by
        simpa only [Set.mem_ofPred_eq, InductionBimodule.val_zsmul] using
          Submodule.smul_of_tower_mem (ℬ p) c hx }
  isInternal := DirectSum.isInternal_comap ℬ _ (bimoduleVal he φ)
    (fun _ _ h ↦ InductionBimodule.ext h) (fun _ _ ↦ Iff.rfl) fun p x ↦
      ⟨InductionBimodule.mk (DirectSum.decompose ℬ x.val p), by
        rw [bimoduleVal_apply, bimoduleVal_apply, InductionBimodule.val_mk,
          ← DirectSum.coe_decompose_mul_of_right_mem_zero ℬ he₀, InductionBimodule.val_mul_self]⟩

private theorem mem_bimoduleGrading_piece {p : ℤ}
    {x : he.InductionBimodule (RingHomClass.toRingHom φ)} :
    x ∈ (bimoduleGrading he he₀ φ).piece p ↔ x.val ∈ ℬ p :=
  Iff.rfl

/-- The grading of `A` by additive subgroups. -/
private abbrev intGrading : InternalGrading ℤ A ℤ :=
  (InternalGrading.ofDecomposition 𝒜).restrictScalars ℤ

/-- The grading of `N` by additive subgroups. -/
private abbrev intModuleGrading (N : GradedModuleCat.{v} 𝒜) : InternalGrading ℤ N ℤ :=
  N.grading.restrictScalars ℤ

include hφ in
private theorem gradedSMul_bimoduleGrading_right :
    SetLike.GradedSMul (InternalGrading.ofDecomposition (intGrading (𝒜 := 𝒜)).piece).opposite.piece
      (bimoduleGrading he he₀ φ).piece := by
  refine ⟨fun {i j} {a x} ha hx ↦ ?_⟩
  induction a using MulOpposite.rec' with | h a => ?_
  rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece,
    InternalGrading.mem_restrictScalars_piece, InternalGrading.ofDecomposition_piece] at ha
  rw [mem_bimoduleGrading_piece, InductionBimodule.val_op_smul, vadd_eq_add, add_comm]
  exact SetLike.mul_mem_graded hx ((he.mem_grading_iff ℬ i (φ a)).1 (hφ ha))

private theorem gradedSMul_intModuleGrading (N : GradedModuleCat.{v} 𝒜) :
    SetLike.GradedSMul (intGrading (𝒜 := 𝒜)).piece (intModuleGrading N).piece :=
  ⟨fun {_ _} {_ _} ha hn ↦ by
    rw [InternalGrading.mem_restrictScalars_piece] at hn ⊢
    rw [InternalGrading.mem_restrictScalars_piece, InternalGrading.ofDecomposition_piece] at ha
    exact SetLike.GradedSMul.smul_mem (A := 𝒜) (B := N.grading.piece) ha hn⟩

private theorem gradedSMul_bimoduleGrading_left :
    SetLike.GradedSMul ((InternalGrading.ofDecomposition ℬ).restrictScalars ℤ).piece
      (bimoduleGrading he he₀ φ).piece :=
  ⟨fun {_ _} {b x} hb hx ↦ by
    rw [InternalGrading.mem_restrictScalars_piece, InternalGrading.ofDecomposition_piece] at hb
    rw [mem_bimoduleGrading_piece, InductionBimodule.val_smul]
    exact SetLike.mul_mem_graded hb hx⟩

attribute [local instance] gradedSMul_intModuleGrading gradedSMul_bimoduleGrading_left

/-- The grading of `Be ⊗_A N` by additive subgroups: total degree. -/
private def intInductionGrading (N : GradedModuleCat.{v} 𝒜) :
    InternalGrading ℤ (he.Induction (RingHomClass.toRingHom φ) N) ℤ :=
  haveI := gradedSMul_bimoduleGrading_right he he₀ φ hφ
  BalancedTensorProduct.grading (𝒜 := (intGrading (𝒜 := 𝒜)).piece) (bimoduleGrading he he₀ φ)
    (intModuleGrading N)

private theorem tmul_mem_intInductionGrading (N : GradedModuleCat.{v} 𝒜) {p q : ℤ} {b : B}
    {n : N} (hb : b ∈ ℬ p) (hn : n ∈ N.grading.piece q) :
    Induction.tmul he (RingHomClass.toRingHom φ) b n ∈
      (intInductionGrading he he₀ φ hφ N).piece (p + q) := by
  have := gradedSMul_bimoduleGrading_right he he₀ φ hφ
  have hmk : (InductionBimodule.mk b : he.InductionBimodule (RingHomClass.toRingHom φ)) ∈
      (bimoduleGrading he he₀ φ).piece p := by
    rw [mem_bimoduleGrading_piece, InductionBimodule.val_mk]
    simpa only [add_zero] using SetLike.mul_mem_graded hb he₀
  rw [Induction.tmul_def]
  exact BalancedTensorProduct.tmul_mem_grading (𝒜 := (intGrading (𝒜 := 𝒜)).piece)
    (bimoduleGrading he he₀ φ) (intModuleGrading N) hmk
    ((InternalGrading.mem_restrictScalars_piece _).2 hn)

private theorem smul_mem_intInductionGrading (N : GradedModuleCat.{v} 𝒜) {p q : ℤ} {b : B}
    {z : he.Induction (RingHomClass.toRingHom φ) N} (hb : b ∈ ℬ p)
    (hz : z ∈ (intInductionGrading he he₀ φ hφ N).piece q) :
    b • z ∈ (intInductionGrading he he₀ φ hφ N).piece (p + q) :=
  haveI := gradedSMul_bimoduleGrading_right he he₀ φ hφ
  (BalancedTensorProduct.gradedSMul_left (𝒜 := (intGrading (𝒜 := 𝒜)).piece)
    (bimoduleGrading he he₀ φ) (intModuleGrading N) B
    ((InternalGrading.ofDecomposition ℬ).restrictScalars ℤ).piece).smul_mem
      (by simpa using hb) hz

attribute [local instance] Induction.baseModule

attribute [local instance] Induction.baseModule_isScalarTower

/-- The grading of the induced module `Be ⊗_A N` of a graded module by total degree, by
`k`-submodules. Its elements of degree `p` are the sums of tensors `be ⊗ n` of homogeneous
elements with `|b| + |n| = p` (`IsIdempotentElem.tmul_mem_gradedInductionObj_piece` and
`IsIdempotentElem.gradedInductionObj_isHomogeneous_of_tmul`). -/
def inductionGrading (N : GradedModuleCat.{v} 𝒜) :
    InternalGrading k (he.Induction (RingHomClass.toRingHom φ) N) ℤ :=
  (intInductionGrading he he₀ φ hφ N).ofSMulMem fun p r z hz ↦ by
    have h := smul_mem_intInductionGrading he he₀ φ hφ N (SetLike.algebraMap_mem_graded ℬ r) hz
    rw [zero_add] at h
    exact h

private theorem mem_inductionGrading_piece (N : GradedModuleCat.{v} 𝒜) {p : ℤ}
    {z : he.Induction (RingHomClass.toRingHom φ) N} :
    z ∈ (inductionGrading he he₀ φ hφ N).piece p ↔
      z ∈ (intInductionGrading he he₀ φ hφ N).piece p := by
  rw [inductionGrading, InternalGrading.mem_ofSMulMem_piece]

/-- Left multiplication by homogeneous elements of `B` adds degrees on the induced module. -/
theorem smul_mem_inductionGrading_piece (N : GradedModuleCat.{v} 𝒜) {p q : ℤ} {b : B}
    {z : he.Induction (RingHomClass.toRingHom φ) N} (hb : b ∈ ℬ p)
    (hz : z ∈ (inductionGrading he he₀ φ hφ N).piece q) :
    b • z ∈ (inductionGrading he he₀ φ hφ N).piece (p + q) := by
  rw [mem_inductionGrading_piece] at hz ⊢
  exact smul_mem_intInductionGrading he he₀ φ hφ N hb hz

/-- **The graded induced module** `Be ⊗_A N` of a graded `A`-module `N`, along a
degree-preserving homomorphism `φ : A → eBe` into the corner of an idempotent `e` of degree zero.
The tensor `be ⊗ n` of homogeneous elements has degree `|b| + |n|`. -/
abbrev gradedInductionObj (N : GradedModuleCat.{v} 𝒜) : GradedModuleCat.{max uB v} ℬ where
  carrier := he.Induction (RingHomClass.toRingHom φ) N
  grading := inductionGrading he he₀ φ hφ N
  gradedSMul := ⟨fun {_ _} {_ _} hb hz ↦ smul_mem_inductionGrading_piece he he₀ φ hφ N hb hz⟩

/-- The tensor `be ⊗ n` of homogeneous elements has degree `|b| + |n|`. -/
theorem tmul_mem_gradedInductionObj_piece (N : GradedModuleCat.{v} 𝒜) {p q : ℤ} {b : B}
    {n : N} (hb : b ∈ ℬ p) (hn : n ∈ N.grading.piece q) :
    (Induction.tmul he (RingHomClass.toRingHom φ) b n : he.gradedInductionObj he₀ φ hφ N) ∈
      (he.gradedInductionObj he₀ φ hφ N).grading.piece (p + q) :=
  (mem_inductionGrading_piece he he₀ φ hφ N).2 (tmul_mem_intInductionGrading he he₀ φ hφ N hb hn)

/-- A `B`-linear map out of the graded induced module is homogeneous of degree `s` once it raises
degrees by `s` on the tensors `be ⊗ n` of homogeneous elements. -/
theorem gradedInductionObj_isHomogeneous_of_tmul (N : GradedModuleCat.{v} 𝒜)
    {Q : Type*} [AddCommGroup Q] [Module B Q] [Module k Q] (𝓠 : ℤ → Submodule k Q)
    (f : he.gradedInductionObj he₀ φ hφ N →ₗ[B] Q) (s : ℤ)
    (hf : ∀ {p q : ℤ} {b : B} {n : N}, b ∈ ℬ p → n ∈ N.grading.piece q →
      f (Induction.tmul he (RingHomClass.toRingHom φ) b n) ∈ 𝓠 (p + q + s)) :
    LinearMap.IsHomogeneous f (he.gradedInductionObj he₀ φ hφ N).grading.piece 𝓠 s :=
  haveI := gradedSMul_bimoduleGrading_right he he₀ φ hφ
  LinearMap.isHomogeneous_def.2 fun _ _ hz ↦
    BalancedTensorProduct.map_mem_of_tmul (𝒜 := (intGrading (𝒜 := 𝒜)).piece)
      (bimoduleGrading he he₀ φ) (intModuleGrading N) (fun p ↦ (𝓠 p).restrictScalars ℤ)
      f.toAddMonoidHom.toIntLinearMap s (fun {p q x n} hx hn ↦ by
        have h := hf (b := x.val) hx ((InternalGrading.mem_restrictScalars_piece _).1 hn)
        rwa [Induction.tmul_def, InductionBimodule.mk_val] at h)
      ((mem_inductionGrading_piece he he₀ φ hφ N).1 hz)

end Grading

/-! ### Graded induction as a functor -/

section Functor

attribute [local instance] Induction.baseModule Induction.baseModule_isScalarTower

/-- **Graded induction** `N ↦ Be ⊗_A N` along a degree-preserving homomorphism `φ : A → eBe` into
the corner of an idempotent `e` of degree zero, as a functor from graded `A`-modules to graded
`B`-modules. -/
-- Exposed, like Induction.functor, so elements of the object can be written as tensors.
-- Object carriers reduce during inference, including in shifted split-complex decompositions.
@[expose, implicit_reducible]
def gradedInductionFunctor : GradedModuleCat.{v} 𝒜 ⥤ GradedModuleCat.{max uB v} ℬ where
  obj := he.gradedInductionObj he₀ φ hφ
  map {N N'} g := ofHom (M := he.gradedInductionObj he₀ φ hφ N)
    (N := he.gradedInductionObj he₀ φ hφ N') (Induction.map he (RingHomClass.toRingHom φ) g.hom)
    (he.gradedInductionObj_isHomogeneous_of_tmul he₀ φ hφ N _ _ 0 fun hb hn ↦ by
      rw [Induction.map_tmul, add_zero]
      exact he.tmul_mem_gradedInductionObj_piece he₀ φ hφ N' hb (map_mem g hn))
  map_id _ := hom_ext Induction.map_id
  map_comp g g' := hom_ext (Induction.map_comp g.hom g'.hom)

@[simp]
theorem gradedInductionFunctor_obj (N : GradedModuleCat.{v} 𝒜) :
    (he.gradedInductionFunctor he₀ φ hφ).obj N = he.gradedInductionObj he₀ φ hφ N :=
  (rfl)

/-- Forgetting the grading of an induced map gives the ordinary induction map. -/
@[simp]
theorem gradedInductionFunctor_map_hom {N N' : GradedModuleCat.{v} 𝒜} (g : N ⟶ N') :
    ((he.gradedInductionFunctor he₀ φ hφ).map g).hom =
      Induction.map he (RingHomClass.toRingHom φ) g.hom :=
  (rfl)

/-- Graded induction sends a morphism `g` to `b ⊗ n ↦ b ⊗ g n`. -/
-- The simp rules are gradedInductionFunctor_map_hom followed by Induction.map_tmul.
theorem gradedInductionFunctor_map_hom_tmul {N N' : GradedModuleCat.{v} 𝒜} (g : N ⟶ N') (b : B)
    (n : N) :
    ((he.gradedInductionFunctor he₀ φ hφ).map g).hom
        (Induction.tmul he (RingHomClass.toRingHom φ) b n) =
      Induction.tmul he (RingHomClass.toRingHom φ) b (g.hom n) :=
  Induction.map_tmul g.hom b n

instance : (he.gradedInductionFunctor.{v} he₀ φ hφ).Additive where
  map_add {_ _ g g'} := hom_ext (Induction.map_add g.hom g'.hom)

/-- Forgetting the grading of the graded induced module gives the ungraded induced module. -/
def gradedInductionFunctorCompToModuleCatIso :
    he.gradedInductionFunctor.{v} he₀ φ hφ ⋙ toModuleCat ≅
      toModuleCat ⋙ Induction.functor he (RingHomClass.toRingHom φ) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

@[simp]
theorem gradedInductionFunctorCompToModuleCatIso_hom_app (N : GradedModuleCat.{v} 𝒜) :
    (he.gradedInductionFunctorCompToModuleCatIso he₀ φ hφ).hom.app N = 𝟙 _ :=
  (rfl)

@[simp]
theorem gradedInductionFunctorCompToModuleCatIso_inv_app (N : GradedModuleCat.{v} 𝒜) :
    (he.gradedInductionFunctorCompToModuleCatIso he₀ φ hφ).inv.app N = 𝟙 _ :=
  (rfl)

/-- Shifting `N` by `n` shifts the total degree of `Be ⊗_A N` by `n`. -/
theorem mem_gradedInductionObj_shiftObj_piece_iff (N : GradedModuleCat.{v} 𝒜) (n p : ℤ)
    (z : he.gradedInductionObj he₀ φ hφ (N.shiftObj n)) :
    z ∈ (he.gradedInductionObj he₀ φ hφ (N.shiftObj n)).grading.piece p ↔
      z ∈ (he.gradedInductionObj he₀ φ hφ N).grading.piece (p - n) := by
  have h := he.gradedInductionObj_isHomogeneous_of_tmul he₀ φ hφ (N.shiftObj n)
    (he.gradedInductionObj he₀ φ hφ N).grading.piece LinearMap.id (-n)
    fun {p q b m} hb hm ↦ by
      rw [mem_shiftObj_piece_iff] at hm
      have hbm := he.tmul_mem_gradedInductionObj_piece he₀ φ hφ N hb hm
      rw [LinearMap.id_apply, ← sub_eq_add_neg]
      rwa [← add_sub_assoc] at hbm
  exact ⟨fun hz ↦ by simpa [sub_eq_add_neg] using h.map_mem hz,
    fun hz ↦ h.mem_of_injective Function.injective_id
      (by simpa [sub_eq_add_neg] using hz)⟩

/-- Graded induction commutes with the grading shift `N ↦ N{n}`: both composites send `N` to
`Be ⊗_A N` with its grading shifted by `n`, so the components are identities. -/
def gradedInductionShiftIso (n : ℤ) :
    shiftFunctor n ⋙ he.gradedInductionFunctor.{v} he₀ φ hφ ≅
      he.gradedInductionFunctor.{v} he₀ φ hφ ⋙ shiftFunctor n :=
  NatIso.ofComponents
    (fun N ↦ isoMk (LinearEquiv.refl B (he.Induction (RingHomClass.toRingHom φ) N)) fun p z ↦
      (he.mem_gradedInductionObj_shiftObj_piece_iff he₀ φ hφ N n p z).trans
        (mem_shiftObj_piece_iff (he.gradedInductionObj he₀ φ hφ N) n p z).symm)
    fun _ ↦ rfl

/-- The components of `IsIdempotentElem.gradedInductionShiftIso` are identities. -/
@[simp]
theorem gradedInductionShiftIso_hom_app_hom (n : ℤ) (N : GradedModuleCat.{v} 𝒜) :
    ((he.gradedInductionShiftIso he₀ φ hφ n).hom.app N).hom = LinearMap.id :=
  (rfl)

/-- The inverse components of `IsIdempotentElem.gradedInductionShiftIso` are identities. -/
@[simp]
theorem gradedInductionShiftIso_inv_app_hom (n : ℤ) (N : GradedModuleCat.{v} 𝒜) :
    ((he.gradedInductionShiftIso he₀ φ hφ n).inv.app N).hom = LinearMap.id :=
  (rfl)

end Functor

/-! ### Graded Frobenius reciprocity -/

section Adjunction

attribute [local instance] Induction.baseModule Induction.baseModule_isScalarTower

variable {N : GradedModuleCat.{max uB v} 𝒜} {M : GradedModuleCat.{max uB v} ℬ}

/-- The degree-zero map `n ↦ f(e ⊗ n)` into the graded restriction, for a degree-zero map
`f` out of the graded induced module. -/
private def adjunctionHomEquivToFun (f : he.gradedInductionObj he₀ φ hφ N ⟶ M) :
    N ⟶ (he.gradedCornerFunctor he₀ ⋙ GradedModuleCat.restrictScalars φ hφ).obj M :=
  -- `a` acts on the restriction through the corner element `φ a`, so the `φ`-semilinear map
  -- `n ↦ f(e ⊗ n)` of ungraded Frobenius reciprocity is `A`-linear into it.
  let g := (he.gradedCornerObjLinearEquiv he₀ M).symm.toLinearMap ∘ₛₗ
    Induction.liftEquiv.symm f.hom
  ofHom { toFun := g, map_add' := g.map_add, map_smul' := g.map_smulₛₗ }
    (LinearMap.isHomogeneous_def.2 fun p n hn ↦ (he.mem_gradedCornerObj_piece_iff he₀ M).2 <| by
      have h := map_mem f (he.tmul_mem_gradedInductionObj_piece he₀ φ hφ N
        (SetLike.one_mem_graded ℬ) hn)
      rw [zero_add] at h
      rw [add_zero]
      convert h using 1
      exact (he.coe_gradedCornerObjLinearEquiv_symm_apply he₀ M _).trans
        (Induction.coe_liftEquiv_symm_apply f.hom n))

private theorem coe_adjunctionHomEquivToFun_apply (f : he.gradedInductionObj he₀ φ hφ N ⟶ M)
    (n : N) :
    Subtype.val ((adjunctionHomEquivToFun he he₀ φ hφ f).hom n) =
      f.hom (Induction.tmul he (RingHomClass.toRingHom φ) 1 n) :=
  (he.coe_gradedCornerObjLinearEquiv_symm_apply he₀ M _).trans
    (Induction.coe_liftEquiv_symm_apply f.hom n)

/-- The `φ`-semilinear map into the ungraded corner `e • M` underlying a map into the graded
restriction. -/
private def adjunctionSemilinear
    (g : N ⟶ (he.gradedCornerFunctor he₀ ⋙ GradedModuleCat.restrictScalars φ hφ).obj M) :
    N →ₛₗ[RingHomClass.toRingHom φ] ↥(e • (⊤ : Submodule ℤ M)) :=
  (he.gradedCornerObjLinearEquiv he₀ M).toLinearMap ∘ₛₗ
    -- `a` acts on the restriction through the corner element `φ a`.
    { toFun := g.hom, map_add' := g.hom.map_add, map_smul' := g.hom.map_smul }

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
private theorem coe_adjunctionSemilinear_apply
    (g : N ⟶ (he.gradedCornerFunctor he₀ ⋙ GradedModuleCat.restrictScalars φ hφ).obj M) (n : N) :
    (adjunctionSemilinear he he₀ φ hφ g n : M) = Subtype.val (g.hom n) :=
  he.coe_gradedCornerObjLinearEquiv_apply he₀ M _

/-- The degree-zero map `be ⊗ n ↦ be • g n` out of the graded induced module, for a degree-zero
map `g` into the graded restriction. -/
private def adjunctionHomEquivInvFun
    (g : N ⟶ (he.gradedCornerFunctor he₀ ⋙ GradedModuleCat.restrictScalars φ hφ).obj M) :
    he.gradedInductionObj he₀ φ hφ N ⟶ M :=
  ofHom (Induction.lift (adjunctionSemilinear he he₀ φ hφ g))
    (he.gradedInductionObj_isHomogeneous_of_tmul he₀ φ hφ N _ _ 0 fun {p q b n} hb hn ↦ by
      have hg : Subtype.val (g.hom n) ∈ M.grading.piece q :=
        (he.mem_gradedCornerObj_piece_iff he₀ M).1 (map_mem g hn)
      rw [Induction.lift_tmul, add_zero, coe_adjunctionSemilinear_apply]
      exact SetLike.GradedSMul.smul_mem hb hg)

private theorem adjunctionHomEquivInvFun_apply_tmul
    (g : N ⟶ (he.gradedCornerFunctor he₀ ⋙ GradedModuleCat.restrictScalars φ hφ).obj M) (b : B)
    (n : N) :
    (adjunctionHomEquivInvFun he he₀ φ hφ g).hom
        (Induction.tmul he (RingHomClass.toRingHom φ) b n) = b • Subtype.val (g.hom n) :=
  (Induction.lift_tmul (adjunctionSemilinear he he₀ φ hφ g) b n).trans
    (congrArg (b • ·) (coe_adjunctionSemilinear_apply he he₀ φ hφ g n))

/-- Graded Frobenius reciprocity on morphisms. -/
private def adjunctionHomEquiv (N : GradedModuleCat.{max uB v} 𝒜)
    (M : GradedModuleCat.{max uB v} ℬ) :
    (he.gradedInductionObj he₀ φ hφ N ⟶ M) ≃
      (N ⟶ (he.gradedCornerFunctor he₀ ⋙ GradedModuleCat.restrictScalars φ hφ).obj M) where
  toFun := adjunctionHomEquivToFun he he₀ φ hφ
  invFun := adjunctionHomEquivInvFun he he₀ φ hφ
  left_inv f := hom_ext (Induction.hom_ext fun n ↦ by
    rw [adjunctionHomEquivInvFun_apply_tmul, coe_adjunctionHomEquivToFun_apply, one_smul])
  right_inv g := hom_ext (LinearMap.ext fun n ↦ Subtype.ext (by
    rw [coe_adjunctionHomEquivToFun_apply, adjunctionHomEquivInvFun_apply_tmul, one_smul]))

/-- **Graded Frobenius reciprocity**: graded induction `N ↦ Be ⊗_A N` along `φ : A → eBe` is left
adjoint to graded restriction `M ↦ eM`, the piece `eM` being a graded `A`-module through `φ`. -/
def gradedInductionAdjunction :
    he.gradedInductionFunctor.{max uB v} (𝒜 := 𝒜) he₀ φ hφ ⊣
      he.gradedCornerFunctor.{max uB v} he₀ ⋙ GradedModuleCat.restrictScalars φ hφ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := adjunctionHomEquiv he he₀ φ hφ
      homEquiv_naturality_left_symm g h := hom_ext (Induction.hom_ext fun n ↦ by
        -- `mkOfHomEquiv` states the goal through the bundled inverse and the composite of
        -- underlying maps; restate it with the private inverse to use its evaluation lemma.
        change (adjunctionHomEquivInvFun he he₀ φ hφ (g ≫ h)).hom _ =
          (adjunctionHomEquivInvFun he he₀ φ hφ h).hom
            (((he.gradedInductionFunctor he₀ φ hφ).map g).hom _)
        rw [gradedInductionFunctor_map_hom_tmul, adjunctionHomEquivInvFun_apply_tmul,
          adjunctionHomEquivInvFun_apply_tmul, GradedModuleCat.hom_comp, LinearMap.comp_apply])
      homEquiv_naturality_right f h := hom_ext (LinearMap.ext fun n ↦ Subtype.ext <|
        (coe_adjunctionHomEquivToFun_apply he he₀ φ hφ (f ≫ h) n).trans <|
          (congrArg h.hom (coe_adjunctionHomEquivToFun_apply he he₀ φ hφ f n).symm).trans
            (he.coe_gradedCornerFunctor_map_hom_apply he₀ h _).symm) }

/-- Graded induction is a left adjoint, so it preserves all colimits; in particular it is right
exact. -/
instance : (he.gradedInductionFunctor.{max uB v} (𝒜 := 𝒜) he₀ φ hφ).IsLeftAdjoint :=
  (he.gradedInductionAdjunction he₀ φ hφ).isLeftAdjoint

/-- Graded Frobenius reciprocity sends `f : Be ⊗_A N → M` to `n ↦ f(e ⊗ n)`. Not `@[simp]`: the
type of its left-hand side mentions the composite restriction functor, which `simp` unfolds. -/
theorem coe_gradedInductionAdjunction_homEquiv_apply
    (f : (he.gradedInductionFunctor he₀ φ hφ).obj N ⟶ M) (n : N) :
    Subtype.val (((he.gradedInductionAdjunction he₀ φ hφ).homEquiv N M f).hom n) =
      f.hom (Induction.tmul he (RingHomClass.toRingHom φ) 1 n) := by
  rw [gradedInductionAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact coe_adjunctionHomEquivToFun_apply he he₀ φ hφ f n

/-- The inverse of graded Frobenius reciprocity sends `g : N → eM` to `be ⊗ n ↦ be • g n`. Not
`@[simp]`, for the same reason. -/
theorem gradedInductionAdjunction_homEquiv_symm_apply_tmul
    (g : N ⟶ (he.gradedCornerFunctor he₀ ⋙ GradedModuleCat.restrictScalars φ hφ).obj M) (b : B)
    (n : N) :
    (((he.gradedInductionAdjunction he₀ φ hφ).homEquiv N M).symm g).hom
        (Induction.tmul he (RingHomClass.toRingHom φ) b n) = b • Subtype.val (g.hom n) := by
  rw [gradedInductionAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact adjunctionHomEquivInvFun_apply_tmul he he₀ φ hφ g b n

end Adjunction

/-! ### Homogeneous intertwiners and decompositions -/

section Decomposition

attribute [local instance] Induction.baseModule Induction.baseModule_isScalarTower

variable {f : B} (hf : IsIdempotentElem f) (hf₀ : f ∈ ℬ 0) (ψ : A →ₐ[k] hf.Corner)
  (hψ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → ψ a ∈ hf.grading ℬ i) (N : GradedModuleCat.{v} 𝒜)

/-- Right multiplication `be ⊗ n ↦ bez ⊗ n` by an intertwiner `z` of degree `d` is homogeneous of
degree `d` between graded induced modules. -/
theorem isHomogeneous_mapCorner {z : B} {d : ℤ} (hzd : z ∈ ℬ d)
    (hz : ∀ a, (RingHomClass.toRingHom φ a).val * z = z * (RingHomClass.toRingHom ψ a).val) :
    LinearMap.IsHomogeneous
      (Induction.mapCorner he (RingHomClass.toRingHom φ) hf (RingHomClass.toRingHom ψ) z hz)
      (he.gradedInductionObj he₀ φ hφ N).grading.piece
      (hf.gradedInductionObj hf₀ ψ hψ N).grading.piece d :=
  he.gradedInductionObj_isHomogeneous_of_tmul he₀ φ hφ N
    (hf.gradedInductionObj hf₀ ψ hψ N).grading.piece
    (Induction.mapCorner he (RingHomClass.toRingHom φ) hf (RingHomClass.toRingHom ψ) z hz) d
    fun {p q b n} hb hn ↦ by
      rw [Induction.mapCorner_tmul, add_right_comm]
      exact hf.tmul_mem_gradedInductionObj_piece hf₀ ψ hψ N (SetLike.mul_mem_graded hb hzd) hn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g t : ι → B} {s : ι → ℤ}
  (hg : ∀ a, g a ∈ ℬ (s a))
  (htg : ∀ a b, t a * g b = if a = b then f else 0) (hgt : ∑ a, g a * t a = e)
  (hcomm : ∀ a x, t a * (RingHomClass.toRingHom φ x).val = (RingHomClass.toRingHom ψ x).val * t a)

include hg in
/-- **Degrees in a graded induced module are detected by a homogeneous matrix-unit splitting.**
Let `e = ∑ₐ gₐ tₐ` with `tₐ g_b = δ_(ab) f`, `gₐ` homogeneous of degree `sₐ`, the `tₐ`
intertwining the two maps into the corners. Then `x ∈ Be ⊗_A N` has degree `p` exactly when each
component `x gₐ ∈ Bf ⊗_A N` of its splitting (`IsIdempotentElem.Induction.piEquiv`) has degree
`p + sₐ`. No homogeneity of the `tₐ` is needed: the splitting is injective and homogeneous of
degree `sₐ` in each coordinate, so it reflects degrees. -/
theorem mem_gradedInductionObj_piece_iff_forall_piEquiv_mem {p : ℤ}
    (x : he.gradedInductionObj he₀ φ hφ N) :
    x ∈ (he.gradedInductionObj he₀ φ hφ N).grading.piece p ↔
      ∀ a, (Induction.piEquiv (φ := RingHomClass.toRingHom φ) (ψ := RingHomClass.toRingHom ψ)
        htg hgt hcomm x a : hf.gradedInductionObj hf₀ ψ hψ N) ∈
          (hf.gradedInductionObj hf₀ ψ hψ N).grading.piece (p + s a) := by
  -- Grade the product by the shifted pieces; the splitting is then homogeneous of degree zero.
  have hpi : LinearMap.IsHomogeneous
      (Induction.piEquiv (φ := RingHomClass.toRingHom φ) (ψ := RingHomClass.toRingHom ψ)
        htg hgt hcomm).toLinearMap (he.gradedInductionObj he₀ φ hφ N).grading.piece
      (fun q ↦ Submodule.pi Set.univ fun a ↦
        ((hf.gradedInductionObj hf₀ ψ hψ N).grading.shift (s a)).piece q) 0 :=
    LinearMap.isHomogeneous_def.2 fun q y hy ↦ Submodule.mem_pi.2 fun a _ ↦ by
      rw [add_zero, InternalGrading.shift_piece, LinearEquiv.coe_toLinearMap,
        Induction.piEquiv_apply]
      exact (isHomogeneous_mapCorner he he₀ φ hφ hf hf₀ ψ hψ N (hg a) _).map_mem hy
  simpa only [Submodule.mem_pi, Set.mem_univ, true_imp_iff, InternalGrading.shift_piece] using
    (hpi.linearEquiv_mem_piece_iff p x).symm

section Prod

variable {e₀ e₁ e₂ a₀ b₀ a₁ b₁ : B}
  (he₀ : IsIdempotentElem e₀) (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
  (he₀₀ : e₀ ∈ ℬ 0) (he₁₀ : e₁ ∈ ℬ 0) (he₂₀ : e₂ ∈ ℬ 0)
  (φ₀ : A →ₐ[k] he₀.Corner) (φ₁ : A →ₐ[k] he₁.Corner) (φ₂ : A →ₐ[k] he₂.Corner)
  (hφ₀ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ₀ a ∈ he₀.grading ℬ i)
  (hφ₁ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ₁ a ∈ he₁.grading ℬ i)
  (hφ₂ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ₂ a ∈ he₂.grading ℬ i)
  (h₀ : a₀ * b₀ = e₀) (h₂ : b₁ * a₁ = e₂) (h₁ : b₀ * a₀ + a₁ * b₁ = e₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)
  (ha₀ : ∀ a, (φ₀ a).val * a₀ = a₀ * (φ₁ a).val)
  (hb₁ : ∀ a, (φ₂ a).val * b₁ = b₁ * (φ₁ a).val)
  {s₀ s₂ : ℤ} (ha₀s : a₀ ∈ ℬ s₀) (hb₁s : b₁ ∈ ℬ s₂)
  (N : GradedModuleCat.{v} 𝒜)

/-- A homogeneous split complex gives a graded direct-sum decomposition of induction.
The outer summands are shifted by the degrees of the two forward intertwiners.
The inverse intertwiners need no separate homogeneity assumption. -/
def gradedInductionProdIso :
    directSumObj ![(he₀.gradedInductionObj he₀₀ φ₀ hφ₀ N).shiftObj s₀,
      (he₂.gradedInductionObj he₂₀ φ₂ hφ₂ N).shiftObj s₂] ≅
        he₁.gradedInductionObj he₁₀ φ₁ hφ₁ N := by
  let M₀ := he₀.gradedInductionObj he₀₀ φ₀ hφ₀ N
  let M₁ := he₁.gradedInductionObj he₁₀ φ₁ hφ₁ N
  let M₂ := he₂.gradedInductionObj he₂₀ φ₂ hφ₂ N
  let e : directSumObj ![M₀.shiftObj s₀, M₂.shiftObj s₂] ≃ₗ[B] M₁ :=
    ((DirectSum.linearEquivFunOnFintype B (Fin 2)
      (fun r ↦ (![M₀.shiftObj s₀, M₂.shiftObj s₂] r))).trans
        (LinearEquiv.piFinTwo B _)).trans
          (Induction.prodEquiv (φ₀ := RingHomClass.toRingHom φ₀)
          (φ₁ := RingHomClass.toRingHom φ₁) (φ₂ := RingHomClass.toRingHom φ₂)
          h₀ h₂ h₁ ha hb ha₀ hb₁)
  apply isoMk e
  have he : LinearMap.IsHomogeneous e.toLinearMap
      (directSumObj ![M₀.shiftObj s₀, M₂.shiftObj s₂]).grading.piece
      M₁.grading.piece 0 := by
    apply LinearMap.isHomogeneous_def.mpr
    intro p x hx
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hx
    have hx₀ := (mem_shiftObj_piece_iff M₀ s₀ p (x 0)).mp (hx 0)
    have hx₂ := (mem_shiftObj_piece_iff M₂ s₂ p (x 1)).mp (hx 1)
    have hl := (isHomogeneous_mapCorner he₀ he₀₀ φ₀ hφ₀ he₁ he₁₀ φ₁ hφ₁ N ha₀s ha₀).map_mem hx₀
    have hr := (isHomogeneous_mapCorner he₂ he₂₀ φ₂ hφ₂ he₁ he₁₀ φ₁ hφ₁ N hb₁s hb₁).map_mem hx₂
    rw [sub_add_cancel] at hl hr
    -- Unfold the local composite; its coordinate evaluations reduce definitionally.
    simp only [e, LinearEquiv.coe_toLinearMap]
    rw [add_zero]
    -- The intertwiner hypotheses use AlgHom.val, while prodEquiv_apply sees
    -- RingHomClass.toRingHom; erw unfolds that coercion to match the formula.
    erw [Induction.prodEquiv_apply]
    exact add_mem hl hr
  exact fun p x ↦ (he.linearEquiv_mem_piece_iff p x).symm

/-- The graded splitting applies the ungraded splitting to the two coordinates. -/
@[simp]
theorem gradedInductionProdIso_hom_apply
    (x : directSumObj ![(he₀.gradedInductionObj he₀₀ φ₀ hφ₀ N).shiftObj s₀,
      (he₂.gradedInductionObj he₂₀ φ₂ hφ₂ N).shiftObj s₂]) :
    (gradedInductionProdIso he₀ he₁ he₂ he₀₀ he₁₀ he₂₀ φ₀ φ₁ φ₂ hφ₀ hφ₁ hφ₂
      h₀ h₂ h₁ ha hb ha₀ hb₁ ha₀s hb₁s N).hom.hom x =
      (Induction.prodEquiv (φ₀ := RingHomClass.toRingHom φ₀)
      (φ₁ := RingHomClass.toRingHom φ₁) (φ₂ := RingHomClass.toRingHom φ₂)
      h₀ h₂ h₁ ha hb ha₀ hb₁) (x 0, x 1) := (rfl)

/-- Coordinate 0 of the graded inverse is the corresponding ungraded inverse coordinate. -/
@[simp]
theorem gradedInductionProdIso_inv_apply_zero
    (x : he₁.gradedInductionObj he₁₀ φ₁ hφ₁ N) :
    (gradedInductionProdIso he₀ he₁ he₂ he₀₀ he₁₀ he₂₀ φ₀ φ₁ φ₂ hφ₀ hφ₁ hφ₂
      h₀ h₂ h₁ ha hb ha₀ hb₁ ha₀s hb₁s N).inv.hom x 0 =
      ((Induction.prodEquiv (φ₀ := RingHomClass.toRingHom φ₀)
      (φ₁ := RingHomClass.toRingHom φ₁) (φ₂ := RingHomClass.toRingHom φ₂)
      h₀ h₂ h₁ ha hb ha₀ hb₁).symm x).1 := (rfl)

/-- Coordinate 1 of the graded inverse is the corresponding ungraded inverse coordinate. -/
@[simp]
theorem gradedInductionProdIso_inv_apply_one
    (x : he₁.gradedInductionObj he₁₀ φ₁ hφ₁ N) :
    (gradedInductionProdIso he₀ he₁ he₂ he₀₀ he₁₀ he₂₀ φ₀ φ₁ φ₂ hφ₀ hφ₁ hφ₂
      h₀ h₂ h₁ ha hb ha₀ hb₁ ha₀s hb₁s N).inv.hom x 1 =
      ((Induction.prodEquiv (φ₀ := RingHomClass.toRingHom φ₀)
      (φ₁ := RingHomClass.toRingHom φ₁) (φ₂ := RingHomClass.toRingHom φ₂)
      h₀ h₂ h₁ ha hb ha₀ hb₁).symm x).2 := (rfl)

/-- A homogeneous split-complex decomposition is natural in the graded input module. -/
def gradedInductionProdNatIso :
    directSumFunctor ![he₀.gradedInductionFunctor.{v} he₀₀ φ₀ hφ₀ ⋙ shiftFunctor s₀,
      he₂.gradedInductionFunctor.{v} he₂₀ φ₂ hφ₂ ⋙ shiftFunctor s₂] ≅
        he₁.gradedInductionFunctor.{v} he₁₀ φ₁ hφ₁ :=
  NatIso.ofComponents (fun N ↦ directSumFunctorFinTwoObjIso
    (he₀.gradedInductionFunctor.{v} he₀₀ φ₀ hφ₀ ⋙ shiftFunctor s₀)
    (he₂.gradedInductionFunctor.{v} he₂₀ φ₂ hφ₂ ⋙ shiftFunctor s₂) N ≪≫
      gradedInductionProdIso he₀ he₁ he₂ he₀₀ he₁₀ he₂₀ φ₀ φ₁ φ₂ hφ₀ hφ₁ hφ₂
      h₀ h₂ h₁ ha hb ha₀ hb₁ ha₀s hb₁s N) fun {N N'} u ↦ by
    apply GradedModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [Iso.trans_hom, GradedModuleCat.hom_comp, LinearMap.comp_apply]
    rw [gradedInductionProdIso_hom_apply, gradedInductionProdIso_hom_apply]
    -- These carrier-sensitive rules match with rw's transparency; simp does not match them.
    rw [directSumFunctorFinTwoObjIso_hom_apply_zero,
      directSumFunctorFinTwoObjIso_hom_apply_one, directSumFunctorFinTwoObjIso_hom_apply_zero,
      directSumFunctorFinTwoObjIso_hom_apply_one, directSumFunctor_map_hom_apply,
      directSumFunctor_map_hom_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Functor.comp_map,
      hom_shiftFunctor_map, gradedInductionFunctor_map_hom]
    exact (Induction.map_prodEquiv (φ₀ := RingHomClass.toRingHom φ₀)
      (φ₁ := RingHomClass.toRingHom φ₁) (φ₂ := RingHomClass.toRingHom φ₂)
      h₀ h₂ h₁ ha hb ha₀ hb₁ u.hom
      (DirectSum.component B (Fin 2) _ 0 x, DirectSum.component B (Fin 2) _ 1 x)).symm

/-- The forward natural splitting compares the sum families, then applies the object splitting. -/
@[simp]
theorem gradedInductionProdNatIso_hom_app :
    (gradedInductionProdNatIso he₀ he₁ he₂ he₀₀ he₁₀ he₂₀ φ₀ φ₁ φ₂ hφ₀ hφ₁ hφ₂
      h₀ h₂ h₁ ha hb ha₀ hb₁ ha₀s hb₁s).hom.app N =
      (directSumFunctorFinTwoObjIso
        (he₀.gradedInductionFunctor.{v} he₀₀ φ₀ hφ₀ ⋙ shiftFunctor s₀)
        (he₂.gradedInductionFunctor.{v} he₂₀ φ₂ hφ₂ ⋙ shiftFunctor s₂) N).hom ≫
          (gradedInductionProdIso he₀ he₁ he₂ he₀₀ he₁₀ he₂₀ φ₀ φ₁ φ₂ hφ₀ hφ₁ hφ₂
            h₀ h₂ h₁ ha hb ha₀ hb₁ ha₀s hb₁s N).hom :=
  (rfl)

/-- The inverse natural splitting applies the object inverse, then compares the sum families. -/
@[simp]
theorem gradedInductionProdNatIso_inv_app :
    (gradedInductionProdNatIso he₀ he₁ he₂ he₀₀ he₁₀ he₂₀ φ₀ φ₁ φ₂ hφ₀ hφ₁ hφ₂
      h₀ h₂ h₁ ha hb ha₀ hb₁ ha₀s hb₁s).inv.app N =
      (gradedInductionProdIso he₀ he₁ he₂ he₀₀ he₁₀ he₂₀ φ₀ φ₁ φ₂ hφ₀ hφ₁ hφ₂
        h₀ h₂ h₁ ha hb ha₀ hb₁ ha₀s hb₁s N).inv ≫
        (directSumFunctorFinTwoObjIso
          (he₀.gradedInductionFunctor.{v} he₀₀ φ₀ hφ₀ ⋙ shiftFunctor s₀)
          (he₂.gradedInductionFunctor.{v} he₂₀ φ₂ hφ₂ ⋙ shiftFunctor s₂) N).inv :=
  (rfl)

end Prod

end Decomposition

end IsIdempotentElem

namespace IsIdempotentElem

variable {k : Type uk} {A B : Type uA} [CommRing k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {e : B} (he : IsIdempotentElem e) (he₀ : e ∈ ℬ 0)
  (φ : A →ₐ[k] he.Corner) (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ a ∈ he.grading ℬ i)

attribute [local instance] Induction.baseModule Induction.baseModule_isScalarTower

/-! ### Induction of the graded projectives `Af` -/

section SpanSingleton

variable {f : A} (hf : IsIdempotentElem f) (hf₀ : f ∈ 𝒜 0) {g : B} (hg : (φ f).val = g)

/-- **Graded induction of a principal idempotent ideal.** For an idempotent `f` of degree zero,
the graded module `Be ⊗_A Af` induced from the left ideal `Af` is the graded left ideal `Bg` of
`g = φ(f)`, by `be ⊗ x ↦ be φ(x)`, with no shift. This is the graded form of
`IsIdempotentElem.Induction.spanSingletonEquiv`. The value `g` of `φ(f)` in `B` is a parameter,
so that the target can be written in its natural form. -/
def gradedInductionSpanSingletonIso :
    he.gradedInductionObj he₀ φ hφ
        (ofIdeal 𝒜 (Ideal.span {f}) (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, hf₀⟩)) ≅
      ofIdeal ℬ (Ideal.span {g})
        (Ideal.isHomogeneous_span_singleton ℬ ⟨0, hg ▸ (he.mem_grading_iff ℬ 0 _).1 (hφ hf₀)⟩) :=
  isoMk (Induction.spanSingletonEquivOfEq he (RingHomClass.toRingHom φ) hf hg) fun p z ↦ by
    have hfwd := he.gradedInductionObj_isHomogeneous_of_tmul he₀ φ hφ
      (ofIdeal 𝒜 (Ideal.span {f}) (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, hf₀⟩))
      (ofIdeal ℬ (Ideal.span {g}) (Ideal.isHomogeneous_span_singleton ℬ
        ⟨0, hg ▸ (he.mem_grading_iff ℬ 0 _).1 (hφ hf₀)⟩)).grading.piece
      (Induction.spanSingletonEquivOfEq he (RingHomClass.toRingHom φ) hf hg).toLinearMap 0
      fun {p q b x} hb hx ↦ by
        rw [mem_ofIdeal_piece_iff] at hx
        rw [mem_ofIdeal_piece_iff, LinearEquiv.coe_toLinearMap,
          Induction.coe_spanSingletonEquivOfEq_tmul he (RingHomClass.toRingHom φ) hf hg b x,
          add_zero]
        exact SetLike.mul_mem_graded hb ((he.mem_grading_iff ℬ q _).1 (hφ hx))
    exact (hfwd.linearEquiv_mem_piece_iff p z).symm

/-- The isomorphism `IsIdempotentElem.gradedInductionSpanSingletonIso` sends `be ⊗ x` to
`be φ(x)`. -/
@[simp]
theorem coe_gradedInductionSpanSingletonIso_hom_tmul (b : B) (x : (Ideal.span {f} : Ideal A)) :
    ((he.gradedInductionSpanSingletonIso he₀ φ hφ hf hf₀ hg).hom.hom
        (Induction.tmul he (RingHomClass.toRingHom φ) b x) : B) = b * (φ x.val).val :=
  Induction.coe_spanSingletonEquivOfEq_tmul he (RingHomClass.toRingHom φ) hf hg b x

/-- The inverse principal-ideal isomorphism sends `y ∈ Bg` to `y ⊗ f`. -/
@[simp]
theorem gradedInductionSpanSingletonIso_inv_apply (y : (Ideal.span {g} : Ideal B)) :
    (he.gradedInductionSpanSingletonIso he₀ φ hφ hf hf₀ hg).inv.hom y =
      Induction.tmul he (RingHomClass.toRingHom φ) y.val (TauCeti.spanSingletonGenerator f) :=
  Induction.spanSingletonEquivOfEq_symm_apply he (RingHomClass.toRingHom φ) hf hg y

end SpanSingleton

end IsIdempotentElem
