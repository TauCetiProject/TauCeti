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
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Tensor products of bilinear forms

Tensoring a symmetric bilinear form over a commutative `R`-algebra `A` with an alternating
form over `R` gives an alternating form over `A` (`LinearMap.BilinForm.IsSymm.tmul_isAlt`), a
case of the same statement for bilinear maps with values in modules
(`LinearMap.BilinMap.tmul_isAlt`), and tensoring two alternating forms gives a symmetric form
(`LinearMap.BilinForm.IsAlt.tmul_isSymm`).
For an alternating form `ω`, the symmetric form `ω ⊗ ω` pairs `x ⊗ y - y ⊗ x` with itself to
`2 ω(x, y)²` (`LinearMap.BilinForm.tmul_apply_tmul_sub_tmul_self`), so it is not alternating as
soon as `2 ω(x, y)² ≠ 0`, for instance over a domain with `2 ≠ 0` and `ω(x, y) ≠ 0`.

The tensor product is compatible with composing both forms, or only the second one, with linear maps
(`LinearMap.BilinForm.tmul_compl₁₂` and `LinearMap.BilinForm.tmul_compl₁₂_right`). The first
statement holds for bilinear maps with values in any modules (`LinearMap.BilinMap.tmul_compl₁₂`).

The Gram matrix of a tensor product of two forms in a product basis is the Kronecker product of
their Gram matrices (`LinearMap.BilinForm.toMatrix_tmul`). The tensor product of two
nondegenerate forms is nondegenerate when the second module is projective
(`LinearMap.BilinForm.Nondegenerate.tmul`). If only the first form `B` is separating, on a
projective module `M`, the left radical of `B ⊗ C` is `M ⊗ ker C`
(`LinearMap.BilinForm.ker_tmul_of_separatingLeft`).
-/

public section

namespace LinearMap

open LinearMap (BilinMap BilinForm)

namespace BilinMap

variable {R A M₁ M₂ N₁ N₂ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
  [AddCommMonoid N₁] [Module R N₁] [Module A N₁] [IsScalarTower R A N₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N₂] [Module R N₂]

/-- The tensor product of a symmetric bilinear map and an alternating bilinear map is
alternating, with values in any modules. -/
theorem tmul_isAlt {B : BilinMap A M₁ N₁} {C : BilinMap R M₂ N₂}
    (hB : ∀ x y, B x y = B y x) (hC : C.IsAlt) : (B.tmul C).IsAlt := by
  have hswap (x y : M₂) : C x y + C y x = 0 := by
    simpa [hC x, hC y] using hC (x + y)
  have hskew : B.tmul C + (B.tmul C).flip = 0 := by
    refine TensorProduct.AlgebraTensorModule.ext fun x₁ x₂ ↦ ?_
    refine TensorProduct.AlgebraTensorModule.ext fun y₁ y₂ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply,
      BilinMap.tensorDistrib_tmul]
    rw [hB y₁ x₁, ← TensorProduct.tmul_add, hswap, TensorProduct.tmul_zero]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [hC n]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero]
    simpa using congr($hskew y x)

/-- The tensor product of two bilinear maps, each composed with linear maps on both sides, is the
tensor product composed with the tensor products of the maps. -/
theorem tmul_compl₁₂ {M₁' M₂' : Type*} [AddCommMonoid M₁'] [Module R M₁'] [Module A M₁']
    [IsScalarTower R A M₁'] [AddCommMonoid M₂'] [Module R M₂'] (B : BilinMap A M₁ N₁)
    (C : BilinMap R M₂ N₂) (f f' : M₁' →ₗ[A] M₁) (g g' : M₂' →ₗ[R] M₂) :
    BilinMap.tmul (B.compl₁₂ f f') (C.compl₁₂ g g') =
      (BilinMap.tmul B C).compl₁₂ (TensorProduct.AlgebraTensorModule.map f g)
        (TensorProduct.AlgebraTensorModule.map f' g') := by
  ext
  simp

end BilinMap

namespace BilinForm

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N]

/-- The tensor product of a symmetric form and an alternating form is alternating. -/
theorem IsSymm.tmul_isAlt {B : BilinForm A M} {C : BilinForm R N}
    (hB : B.IsSymm) (hC : C.IsAlt) : (B.tmul C).IsAlt := fun x ↦ by
  -- By definition (`LinearMap.BilinForm.tensorDistrib`), `B.tmul C` is the bilinear map
  -- `LinearMap.BilinMap.tmul B C` followed by the unitor `A ⊗[R] R ≃ A`.
  have h := congr(TensorProduct.AlgebraTensorModule.rid R A A $(BilinMap.tmul_isAlt hB.eq hC x))
  rw [map_zero] at h
  exact h

/-- The tensor product of two forms, each composed with linear maps on both sides, is the tensor
product form composed with the tensor products of the maps. -/
theorem tmul_compl₁₂ {M' N' : Type*} [AddCommMonoid M'] [Module R M'] [Module A M']
    [IsScalarTower R A M'] [AddCommMonoid N'] [Module R N'] (B : BilinForm A M)
    (C : BilinForm R N) (f f' : M' →ₗ[A] M) (g g' : N' →ₗ[R] N) :
    BilinForm.tmul (B.compl₁₂ f f') (C.compl₁₂ g g') =
      (B.tmul C).compl₁₂ (TensorProduct.AlgebraTensorModule.map f g)
        (TensorProduct.AlgebraTensorModule.map f' g') := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  simpa [BilinForm.tmul, BilinForm.tensorDistrib] using
    congr(TensorProduct.AlgebraTensorModule.rid R A A
      ($(BilinMap.tmul_compl₁₂ B C f f' g g') x y))

/-- Composing the second factor of a tensor product of forms with linear maps on both sides is
composing the tensor product form with the maps they induce on the tensor products. -/
@[simp]
theorem tmul_compl₁₂_right {N' : Type*} [AddCommMonoid N'] [Module R N'] (B : BilinForm A M)
    (C : BilinForm R N) (g g' : N' →ₗ[R] N) :
    B.tmul (C.compl₁₂ g g') =
      (B.tmul C).compl₁₂ (TensorProduct.AlgebraTensorModule.lTensor A M g)
        (TensorProduct.AlgebraTensorModule.lTensor A M g') := by
  simpa only [LinearMap.compl₁₂_id_id, TensorProduct.AlgebraTensorModule.lTensor, LinearMap.coe_mk,
    AddHom.coe_mk] using tmul_compl₁₂ B C LinearMap.id LinearMap.id g g'

/-- Exchanging the arguments of a tensor product of forms exchanges them in both factors. -/
theorem flip_tmul (B : BilinForm A M) (C : BilinForm R N) :
    LinearMap.flip (B.tmul C) = BilinForm.tmul (LinearMap.flip B) (LinearMap.flip C) := by
  refine TensorProduct.AlgebraTensorModule.ext fun m n =>
    TensorProduct.AlgebraTensorModule.ext fun m' n' => ?_
  simp only [LinearMap.flip_apply, BilinForm.tensorDistrib_tmul]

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

/-- The tensor product of two right-separating bilinear forms is right-separating
when the second module is projective. -/
theorem _root_.LinearMap.SeparatingRight.tmul [Module.Projective R N]
    {B : BilinForm R M} {C : BilinForm R N} (hB : B.SeparatingRight) (hC : C.SeparatingRight) :
    (B.tmul C).SeparatingRight := by
  intro t ht
  apply TauCeti.tensor_eq_zero_of_forall_lid_map_eq_zero B C hB hC t
  intro m n
  have he : (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map (B m) (C n) =
      B.tmul C (m ⊗ₜ n) := by
    apply TensorProduct.ext'
    intro m' n'
    simp [smul_eq_mul, mul_comm]
  exact (DFunLike.congr_fun he t).trans (ht (m ⊗ₜ n))

/-- The tensor product of two nondegenerate bilinear forms is nondegenerate
when the second module is projective. -/
theorem Nondegenerate.tmul [Module.Projective R N]
    {B : BilinForm R M} {C : BilinForm R N} (hB : B.Nondegenerate) (hC : C.Nondegenerate) :
    (B.tmul C).Nondegenerate := by
  refine ⟨?_, hB.2.tmul hC.2⟩
  have h : (BilinForm.tmul (LinearMap.flip B) (LinearMap.flip C)).SeparatingRight :=
    hB.flip.2.tmul hC.flip.2
  rw [← flip_tmul] at h
  exact h

/-- The tensor product of perfect bilinear forms on finite projective modules is perfect. -/
instance isPerfPair_tmul [Module.Finite R M] [Module.Finite R N]
    [Module.Projective R M] [Module.Projective R N]
    (B : BilinForm R M) (C : BilinForm R N) [B.IsPerfPair] [C.IsPerfPair] :
    (B.tmul C).IsPerfPair := by
  let e := (TensorProduct.congr B.toPerfPair C.toPerfPair).trans
    (TensorProduct.dualDistribEquiv R M N)
  have he : B.tmul C = e.toLinearMap := by
    apply TensorProduct.ext'
    intro p q
    apply TensorProduct.ext'
    intro p' q'
    simp [e, mul_comm]
  rw [he]
  exact LinearMap.IsPerfPair.of_bijective _ e.bijective

/-- **The left radical of a tensor product of forms.** If `B` is left-separating on a projective
module `M`, the left radical of `B ⊗ C` on `M ⊗ N` is `M ⊗ ker C`. -/
theorem ker_tmul_of_separatingLeft [Module.Projective R M] {B : BilinForm R M}
    (hB : B.SeparatingLeft) (C : BilinForm R N) :
    LinearMap.ker (B.tmul C) =
      LinearMap.range ((LinearMap.ker C).subtype.lTensor M) := by
  have hker : (⨅ _ : Unit, LinearMap.ker C) = LinearMap.ker C := by simp
  rw [← hker, Submodule.ext_iff]
  intro t
  rw [LinearMap.mem_ker, ← TensorProduct.forall_lTensor_eq_zero_iff_mem_range
    (fun _ : Unit => C)]
  simp only [forall_const]
  have h (n : N) (m : M) : B.flip m ∘ₗ LinearMap.tensorComponent (LinearMap.applyₗ n) ∘ₗ
      C.lTensor M = (B.tmul C).flip (m ⊗ₜ n) :=
    TensorProduct.ext' fun m' n' => by simp [mul_comm]
  constructor
  · intro ht
    refine TauCeti.tensor_eq_zero_of_forall_tensorComponent_eq_zero
      (fun n : N => LinearMap.applyₗ n) (fun f hf => LinearMap.ext hf) _ fun n => hB _ fun m => ?_
    simpa [ht] using LinearMap.congr_fun (h n m) t
  · intro ht
    refine TensorProduct.ext' fun m n => ?_
    simpa [ht] using (LinearMap.congr_fun (h n m) t).symm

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

end Ring

end BilinForm

end LinearMap
