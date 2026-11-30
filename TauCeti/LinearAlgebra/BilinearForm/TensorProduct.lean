/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Tensor products of bilinear forms

Tensoring a symmetric bilinear form over a commutative `R`-algebra `A` with an alternating
form over `R` gives an alternating form over `A` (`LinearMap.BilinForm.IsSymm.tmul_isAlt`), and
tensoring two alternating forms gives a symmetric form (`LinearMap.BilinForm.IsAlt.tmul_isSymm`).
For an alternating form `ω`, the symmetric form `ω ⊗ ω` pairs `x ⊗ y - y ⊗ x` with itself to
`2 ω(x, y)²` (`LinearMap.BilinForm.tmul_apply_tmul_sub_tmul_self`), so it is not alternating as
soon as `2 ω(x, y)² ≠ 0`, for instance over a domain with `2 ≠ 0` and `ω(x, y) ≠ 0`.

The Gram matrix of a tensor product of two forms in a product basis is the Kronecker product of
their Gram matrices (`LinearMap.BilinForm.toMatrix_tmul`). Taking determinants, the tensor product
of two nondegenerate forms on free finite modules over a domain is nondegenerate
(`LinearMap.BilinForm.Nondegenerate.tmul`).

Over a field (without finite-dimensionality assumptions), `LinearMap.SeparatingLeft.tmul`,
`LinearMap.SeparatingRight.tmul`, and `LinearMap.BilinForm.Nondegenerate.tmul_of_field` show that
the tensor product of separating (respectively, nondegenerate) bilinear forms is separating
(respectively, nondegenerate).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N]

/-- The tensor product of a symmetric form and an alternating form is alternating. -/
theorem IsSymm.tmul_isAlt {B : BilinForm A M} {C : BilinForm R N}
    (hB : B.IsSymm) (hC : C.IsAlt) : (B.tmul C).IsAlt := by
  have hskew : B.tmul C + (B.tmul C).flip = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro x₁ x₂
    apply TensorProduct.AlgebraTensorModule.ext
    intro y₁ y₂
    have halt := congr($(hC.add_flip_eq_zero) x₂ y₂)
    simp only [LinearMap.add_apply, BilinForm.flip_apply, LinearMap.zero_apply] at halt
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply,
      BilinForm.tensorDistrib_tmul]
    rw [hB.eq y₁ x₁, ← add_smul, halt, zero_smul]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [hC n]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero]
    simpa using congr($hskew y x)

section Pure

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The tensor product form on pure tensors. -/
theorem tmul_apply_tmul (B : BilinForm R M) (C : BilinForm R N) (m m' : M) (n n' : N) :
    B.tmul C (m ⊗ₜ n) (m' ⊗ₜ n') = B m m' * C n n' := by
  rw [BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

open scoped Kronecker in
/-- The Gram matrix of a tensor product of bilinear forms in a product basis is the Kronecker
product of the Gram matrices. -/
theorem toMatrix_tmul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₁ : Module.Basis ι R M) (b₂ : Module.Basis κ R N) (B : BilinForm R M)
    (C : BilinForm R N) :
    BilinForm.toMatrix (b₁.tensorProduct b₂) (B.tmul C) =
      BilinForm.toMatrix b₁ B ⊗ₖ BilinForm.toMatrix b₂ C := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [BilinForm.toMatrix_apply, Module.Basis.tensorProduct_apply, mul_comm]

end Pure

section Ring

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The tensor product of two alternating forms is symmetric. -/
theorem IsAlt.tmul_isSymm {A : Type*} [CommRing A] [Algebra R A] [Module A M]
    [IsScalarTower R A M] {B : BilinForm A M} {C : BilinForm R N}
    (hB : B.IsAlt) (hC : C.IsAlt) : (B.tmul C).IsSymm := by
  rw [LinearMap.isSymm_iff_eq_flip]
  refine TensorProduct.AlgebraTensorModule.ext fun m n ↦
    TensorProduct.AlgebraTensorModule.ext fun m' n' ↦ ?_
  rw [LinearMap.flip_apply, BilinForm.tensorDistrib_tmul, BilinForm.tensorDistrib_tmul,
    ← LinearMap.IsAlt.neg hB, ← LinearMap.IsAlt.neg hC, neg_smul_neg]

/-- For an alternating form `ω`, the tensor square `ω ⊗ ω` pairs `x ⊗ y - y ⊗ x` with itself
to `2 ω(x, y)²`. -/
theorem tmul_apply_tmul_sub_tmul_self {ω : BilinForm R N} (hω : ω.IsAlt) (x y : N) :
    ω.tmul ω (x ⊗ₜ y - y ⊗ₜ x) (x ⊗ₜ y - y ⊗ₜ x) = 2 * ω x y ^ 2 := by
  have hyx : ω y x = -ω x y := (LinearMap.IsAlt.neg hω x y).symm
  simp only [map_sub, LinearMap.sub_apply, tmul_apply_tmul, hω.self_eq_zero, hyx]
  ring

/-- The tensor product of nondegenerate bilinear forms on free finite modules over a domain is
nondegenerate. -/
theorem Nondegenerate.tmul [IsDomain R] [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N]
    {B : BilinForm R M} {C : BilinForm R N} (hB : B.Nondegenerate) (hC : C.Nondegenerate) :
    (B.tmul C).Nondegenerate := by
  classical
  let b₁ := Module.Free.chooseBasis R M
  let b₂ := Module.Free.chooseBasis R N
  refine (nondegenerate_iff_det_ne_zero (b₁.tensorProduct b₂)).mpr ?_
  rw [toMatrix_tmul, Matrix.det_kronecker]
  replace hB := (nondegenerate_iff_det_ne_zero b₁).mp hB
  replace hC := (nondegenerate_iff_det_ne_zero b₂).mp hC
  exact mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hC)

end Ring

end LinearMap.BilinForm

section Field

open TensorProduct

namespace LinearMap

open LinearMap (BilinForm)

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

private theorem exists_finset_sum_tmul
    (b₂ : Module.Basis (Module.Basis.ofVectorSpaceIndex K V₂) K V₂) (u : V₁ ⊗[K] V₂) :
    ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex K V₂))
      (v : Module.Basis.ofVectorSpaceIndex K V₂ → V₁),
      u = ∑ j ∈ s, v j ⊗ₜ[K] b₂ j := by
  classical
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨(b₂.repr y).support, fun j => (b₂.repr y j) • x, ?_⟩
    conv_lhs => rw [← b₂.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [TensorProduct.tmul_sum, smul_tmul]
  | add u₁ u₂ h₁ h₂ =>
    obtain ⟨s₁, v₁, rfl⟩ := h₁
    obtain ⟨s₂, v₂, rfl⟩ := h₂
    refine ⟨s₁ ∪ s₂, fun j => (if j ∈ s₁ then v₁ j else 0) + (if j ∈ s₂ then v₂ j else 0), ?_⟩
    simp only [add_tmul, Finset.sum_add_distrib]
    congr 1
    · have h : ∀ x, (if x ∈ s₁ then v₁ x else 0) ⊗ₜ[K] b₂ x =
          if x ∈ s₁ then v₁ x ⊗ₜ[K] b₂ x else 0 := fun x => by split_ifs <;> simp
      simp [h, Finset.sum_ite_mem]
    · have h : ∀ x, (if x ∈ s₂ then v₂ x else 0) ⊗ₜ[K] b₂ x =
          if x ∈ s₂ then v₂ x ⊗ₜ[K] b₂ x else 0 := fun x => by split_ifs <;> simp
      simp [h, Finset.sum_ite_mem]

/-- Over a field, the tensor product of two left-separating bilinear forms is left-separating. -/
theorem SeparatingLeft.tmul {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    (hB₁ : B₁.SeparatingLeft) (hB₂ : B₂.SeparatingLeft) : (B₁.tmul B₂).SeparatingLeft := by
  classical
  intro u hu
  let b₂ := Module.Basis.ofVectorSpace K V₂
  obtain ⟨s, v, rfl⟩ := exists_finset_sum_tmul b₂ u
  have hv : ∀ j ∈ s, v j = 0 := by
    intro j₀ hj₀
    let ev : V₂ →ₗ[K] (↥s → K) := LinearMap.pi fun j => B₂ (b₂ j.val)
    have hrange : LinearMap.range ev = ⊤ := by
      by_contra hne
      obtain ⟨w, hw⟩ := SetLike.exists_notMem_of_ne_top _ hne
      have hnot := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
        (LinearMap.range ev) w).not.mpr hw
      push Not at hnot
      obtain ⟨φ, hφ_ann, hφw⟩ := hnot
      have hw_sum : w = ∑ j : ↥s, w j • Pi.single j (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hφ_ne : ∃ j : ↥s, φ (Pi.single j (1 : K)) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hφw
        conv_lhs => rw [hw_sum]
        simp [map_sum, map_smul, hall]
      obtain ⟨j₁, hj₁⟩ := hφ_ne
      have hB₂_zero : ∀ y : V₂, B₂ (∑ j : ↥s, φ (Pi.single j (1 : K)) • b₂ j.val) y = 0 := by
        intro y
        have hev : φ (ev y) = 0 :=
          (Submodule.mem_dualAnnihilator (φ := φ)).mp hφ_ann (ev y) ⟨y, rfl⟩
        have hev_sum : ev y = ∑ j : ↥s, B₂ (b₂ j.val) y • Pi.single j (1 : K) := by
          ext j; simp [ev, Finset.sum_apply, Pi.single_apply]
        rw [hev_sum, map_sum] at hev
        simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using hev
      have hsum_zero : (∑ j : ↥s, φ (Pi.single j (1 : K)) • b₂ j.val) = 0 := hB₂ _ hB₂_zero
      have hli : LinearIndependent K (fun j : ↥s => b₂ j.val) :=
        b₂.linearIndependent.comp Subtype.val Subtype.val_injective
      exact hj₁ (Fintype.linearIndependent_iff.mp hli (fun j => φ (Pi.single j 1)) hsum_zero j₁)
    obtain ⟨y₂, hy₂⟩ := LinearMap.mem_range.mp (hrange.symm ▸ Submodule.mem_top :
      Pi.single (⟨j₀, hj₀⟩ : ↥s) (1 : K) ∈ LinearMap.range ev)
    refine hB₁ (v j₀) fun x₁ => ?_
    have h0 := hu (x₁ ⊗ₜ[K] y₂)
    simp only [map_sum, LinearMap.sum_apply, BilinForm.tensorDistrib_tmul, smul_eq_mul] at h0
    have hy₂' : ∀ j ∈ s, B₂ (b₂ j) y₂ = if j = j₀ then 1 else 0 := by
      intro j hj
      have := congrFun hy₂ ⟨j, hj⟩
      simpa [ev, Pi.single_apply, Subtype.ext_iff] using this
    rw [← h0, Finset.sum_eq_single j₀]
    · simp [hy₂' j₀ hj₀]
    · intro j hj hne
      simp [hy₂' j hj, hne]
    · intro hmem
      exact absurd hj₀ hmem
  exact Finset.sum_eq_zero fun j hj => by simp [hv j hj]

private theorem bilinForm_tmul_flip (B₁ : BilinForm K V₁) (B₂ : BilinForm K V₂) :
    (B₁.tmul B₂).flip = B₁.flip.tmul B₂.flip := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro x₁ x₂
  apply TensorProduct.AlgebraTensorModule.ext
  intro y₁ y₂
  simp [BilinForm.tensorDistrib_tmul]

/-- Over a field, the tensor product of two right-separating bilinear forms is right-separating. -/
theorem SeparatingRight.tmul {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    (hB₁ : B₁.SeparatingRight) (hB₂ : B₂.SeparatingRight) : (B₁.tmul B₂).SeparatingRight := by
  have h : ((B₁.tmul B₂).flip).SeparatingLeft := by
    rw [bilinForm_tmul_flip]
    exact SeparatingLeft.tmul hB₁ hB₂
  exact fun y hy => h y fun x => hy x

/-- Over a field, the tensor product of two nondegenerate bilinear forms is nondegenerate. -/
theorem BilinForm.Nondegenerate.tmul_of_field {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) : (B₁.tmul B₂).Nondegenerate :=
  ⟨SeparatingLeft.tmul hB₁.1 hB₂.1, SeparatingRight.tmul hB₁.2 hB₂.2⟩

end LinearMap

end Field
