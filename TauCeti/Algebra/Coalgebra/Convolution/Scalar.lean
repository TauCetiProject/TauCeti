/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Coefficient algebra maps between convolution algebras

Precomposition by a coalgebra homomorphism is linear over the coefficient algebra,
not just over the base ring. In particular, transposing bialgebra multiplication
is a homomorphism of convolution algebras over the coefficients.
Tensoring with either counit gives two more such homomorphisms, the exterior products
with the convolution unit; by `WithConv.mulTensor_convMul` and `WithConv.mulTensor_one_one`
their products recover the exterior product of arbitrary linear maps, and their images commute
(`WithConv.commute_mulTensor_one_mulTensor_one`). Post-composition with an algebra map of the
coefficients commutes with transposed multiplication
(`TauCeti.Bialgebra.convolutionDelta_convPostcomp`), and so preserves the Leibniz rule
`δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` (`AlgHom.toConv_convPostcomp_comp_mul'`). The convolution powers of a
map `δ` with this rule satisfy the higher Leibniz rule
`δⁿ (a * b) = ∑ (n choose i) δⁱ(a) δⁿ⁻ⁱ(b)` (`WithConv.pow_apply_mul_of_comp_mul'`). So on a product
of `n` elements of the kernel of the counit, the lower powers of `δ` vanish, and `δⁿ` takes the
value `n! ∏ δ(aᵢ)` (`WithConv.pow_length_apply_prod_of_comp_mul'`).

## References

These constructions use Mathlib's `CoalgHom.convPrecomp` and Tau Ceti's
`WithConv.mulTensor` and `WithConv.mulTensor_convMul`.
-/

public noncomputable section

open TensorProduct WithConv

namespace CoalgHom

variable {R C M N : Type*} [CommSemiring R] [CommSemiring C] [Algebra R C]
  [AddCommMonoid M] [Module R M] [Coalgebra R M]
  [AddCommMonoid N] [Module R N] [Coalgebra R N]

/-- Precomposition as an algebra homomorphism over the coefficient algebra. -/
def convPrecompCoefficients (h : N →ₗc[R] M) :
    WithConv (M →ₗ[R] C) →ₐ[C] WithConv (N →ₗ[R] C) where
  __ := (h.convPrecomp (A := C)).toRingHom
  commutes' c := by ext n; simp

/-- Precomposition evaluates by composing the underlying linear maps. -/
@[simp]
theorem convPrecompCoefficients_apply (h : N →ₗc[R] M) (f : WithConv (M →ₗ[R] C)) :
    (h.convPrecompCoefficients f).ofConv = f.ofConv.comp h.toLinearMap := (rfl)

end CoalgHom

namespace WithConv

variable {R C M N : Type*} [CommSemiring R] [CommSemiring C] [Algebra R C]
  [AddCommMonoid M] [Module R M] [Coalgebra R M]
  [AddCommMonoid N] [Module R N] [Coalgebra R N]

/-- Tensoring a convolution-algebra element with the counit on the right. -/
def tensorCounitRight (R C M N : Type*) [CommSemiring R] [CommSemiring C] [Algebra R C]
    [AddCommMonoid M] [Module R M] [Coalgebra R M]
    [AddCommMonoid N] [Module R N] [Coalgebra R N] :
    WithConv (M →ₗ[R] C) →ₐ[C] WithConv (M ⊗[R] N →ₗ[R] C) :=
  CoalgHom.convPrecompCoefficients ((Coalgebra.TensorProduct.rid R R M).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id R M) (Coalgebra.counitCoalgHom R N)))

/-- Tensoring a convolution-algebra element with the counit on the left. -/
def tensorCounitLeft (R C M N : Type*) [CommSemiring R] [CommSemiring C] [Algebra R C]
    [AddCommMonoid M] [Module R M] [Coalgebra R M]
    [AddCommMonoid N] [Module R N] [Coalgebra R N] :
    WithConv (N →ₗ[R] C) →ₐ[C] WithConv (M ⊗[R] N →ₗ[R] C) :=
  CoalgHom.convPrecompCoefficients ((Coalgebra.TensorProduct.lid R N).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (Coalgebra.counitCoalgHom R M) (CoalgHom.id R N)))

/-- The right-counit map is the exterior product with the convolution unit. -/
@[simp]
theorem tensorCounitRight_apply (f : WithConv (M →ₗ[R] C)) :
    tensorCounitRight R C M N f = mulTensor f 1 := by
  apply ofConv_injective
  apply TensorProduct.ext
  ext m n
  simp [tensorCounitRight, Algebra.smul_def, mul_comm]

/-- The left-counit map is the exterior product with the convolution unit. -/
@[simp]
theorem tensorCounitLeft_apply (f : WithConv (N →ₗ[R] C)) :
    tensorCounitLeft R C M N f = mulTensor 1 f := by
  apply ofConv_injective
  apply TensorProduct.ext
  ext m n
  simp [tensorCounitLeft, Algebra.smul_def]

theorem mulTensorUnits_one_right (u : (WithConv (M →ₗ[R] C))ˣ) :
    mulTensorUnits u (1 : (WithConv (N →ₗ[R] C))ˣ) =
      Units.map (tensorCounitRight R C M N : _ →* _) u := by
  apply Units.ext
  simp

theorem mulTensorUnits_one_left (u : (WithConv (N →ₗ[R] C))ˣ) :
    mulTensorUnits (1 : (WithConv (M →ₗ[R] C))ˣ) u =
      Units.map (tensorCounitLeft R C M N : _ →* _) u := by
  apply Units.ext
  simp

variable {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Extending the exterior product of two functionals to the tensor product of algebras gives
the tensor product of their scalar extensions. -/
theorem convPostcomp_mulTensor (s : WithConv (M →ₗ[R] R)) (t : WithConv (N →ₗ[R] R)) :
    (Algebra.ofId R (A ⊗[R] B)).convPostcomp (mulTensor s t) =
      toConv (map ((Algebra.ofId R A).convPostcomp s).ofConv
        ((Algebra.ofId R B).convPostcomp t).ofConv) := by
  apply ofConv_injective
  ext c d
  simp [mulTensor_apply_tmul, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
    ← smul_tmul', smul_smul, mul_comm]

end WithConv

namespace TauCeti
namespace Bialgebra

variable (R C A : Type*) [CommSemiring R] [CommSemiring C] [Algebra R C]
  [Semiring A] [_root_.Bialgebra R A]

/-- Transposing multiplication is a homomorphism of convolution algebras over the coefficients. -/
def convolutionDelta : WithConv (A →ₗ[R] C) →ₐ[C] WithConv (A ⊗[R] A →ₗ[R] C) :=
  (_root_.Bialgebra.mulCoalgHom R A).convPrecompCoefficients

/-- Transposed multiplication is precomposition by the multiplication coalgebra map. -/
theorem convolutionDelta_def :
    convolutionDelta R C A = (_root_.Bialgebra.mulCoalgHom R A).convPrecompCoefficients := (rfl)

/-- Transposed multiplication is composition with the multiplication map. -/
theorem convolutionDelta_apply (f : WithConv (A →ₗ[R] C)) :
    convolutionDelta R C A f = toConv (f.ofConv ∘ₗ LinearMap.mul' R A) :=
  (rfl)

/-- Transposed multiplication commutes with post-composition by an algebra map of the
coefficients. -/
theorem convolutionDelta_convPostcomp {C' : Type*} [CommSemiring C'] [Algebra R C']
    (φ : C →ₐ[R] C') (f : WithConv (A →ₗ[R] C)) :
    convolutionDelta R C' A (φ.convPostcomp f) = φ.convPostcomp (convolutionDelta R C A f) :=
  DFunLike.congr_fun ((_root_.Bialgebra.mulCoalgHom R A).convPrecomp_comp_convPostcomp φ) f

/-- The transposed multiplication evaluates at the product on a pure tensor. -/
@[simp]
theorem convolutionDelta_apply_tmul (f : WithConv (A →ₗ[R] C)) (a b : A) :
    (convolutionDelta R C A f).ofConv (a ⊗ₜ[R] b) = f.ofConv (a * b) := by
  simp [convolutionDelta]

end Bialgebra
end TauCeti

/-- Post-composition with an algebra map of the coefficients preserves the Leibniz rule
`δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` in the convolution algebra. -/
theorem AlgHom.toConv_convPostcomp_comp_mul' {R C C' A : Type*} [CommSemiring R]
    [CommSemiring C] [Algebra R C] [CommSemiring C'] [Algebra R C'] [Semiring A] [Bialgebra R A]
    (φ : C →ₐ[R] C') {δ : WithConv (A →ₗ[R] C)}
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) :
    toConv ((φ.convPostcomp δ).ofConv ∘ₗ LinearMap.mul' R A) =
      mulTensor 1 (φ.convPostcomp δ) + mulTensor (φ.convPostcomp δ) 1 := by
  rw [← TauCeti.Bialgebra.convolutionDelta_apply, TauCeti.Bialgebra.convolutionDelta_convPostcomp,
    TauCeti.Bialgebra.convolutionDelta_apply, hδ, map_add, AlgHom.convPostcomp_mulTensor,
    AlgHom.convPostcomp_mulTensor, map_one]

namespace WithConv

open TauCeti.Bialgebra

variable {R C A : Type*} [CommSemiring R] [CommSemiring C] [Algebra R C]

/-- **The Leibniz rule for convolution powers.** If `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1`, then
`δⁿ ∘ mul = ∑ (n choose i) δⁱ ⊠ δⁿ⁻ⁱ`. -/
theorem toConv_pow_comp_mul'_of_comp_mul' [Semiring A] [Bialgebra R A]
    {δ : WithConv (A →ₗ[R] C)}
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) (n : ℕ) :
    toConv ((δ ^ n).ofConv ∘ₗ LinearMap.mul' R A) = ∑ i ∈ Finset.range (n + 1),
      n.choose i • mulTensor (δ ^ i) (δ ^ (n - i)) := by
  rw [← convolutionDelta_apply] at hδ
  rw [← convolutionDelta_apply, map_pow, hδ, add_comm,
    (commute_mulTensor_one_mulTensor_one δ δ).symm.add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← tensorCounitRight_apply, ← tensorCounitLeft_apply, ← map_pow, ← map_pow,
    tensorCounitRight_apply, tensorCounitLeft_apply, mulTensor_convMul, one_mul, mul_one,
    nsmul_eq_mul']

/-- **The Leibniz rule for convolution powers, on elements**: if `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1`, then
`δⁿ (a * b) = ∑ (n choose i) δⁱ(a) δⁿ⁻ⁱ(b)`. -/
theorem pow_apply_mul_of_comp_mul' [Semiring A] [Bialgebra R A] {δ : WithConv (A →ₗ[R] C)}
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) (n : ℕ)
    (a b : A) :
    (δ ^ n).ofConv (a * b) = ∑ i ∈ Finset.range (n + 1),
      n.choose i • ((δ ^ i).ofConv a * (δ ^ (n - i)).ofConv b) := by
  simpa only [LinearMap.comp_apply, LinearMap.mul'_apply, ofConv_sum, LinearMap.sum_apply,
    ofConv_smul, LinearMap.smul_apply, mulTensor_apply_tmul, ofConv_toConv] using
    LinearMap.congr_fun (congrArg ofConv (toConv_pow_comp_mul'_of_comp_mul' hδ n)) (a ⊗ₜ[R] b)

/-- If `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` and the counit vanishes on `a` and `δᵐ(b) = 0` for `m < n`, then
`δⁿ⁺¹ (a * b) = (n + 1) δ(a) δⁿ(b)`. -/
private theorem pow_succ_apply_mul_of_forall_lt [Semiring A] [Bialgebra R A]
    {δ : WithConv (A →ₗ[R] C)}
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) {a b : A}
    (ha : Coalgebra.counit (R := R) a = 0) {n : ℕ} (hb : ∀ m < n, (δ ^ m).ofConv b = 0) :
    (δ ^ (n + 1)).ofConv (a * b) = (n + 1) • (δ.ofConv a * (δ ^ n).ofConv b) := by
  rw [pow_apply_mul_of_comp_mul' hδ, Finset.sum_eq_single 1 (fun i hin hi ↦ ?_) (by simp)]
  · simp
  · rw [Finset.mem_range] at hin
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [ha]
    · rw [hb (n + 1 - i) (by omega), mul_zero, smul_zero]

/-- If `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1`, then the convolution powers `δⁿ` vanish on a product of more than
`n` elements of the kernel of the counit. -/
theorem pow_apply_prod_eq_zero_of_comp_mul' [Semiring A] [Bialgebra R A] {δ : WithConv (A →ₗ[R] C)}
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) {l : List A}
    (hl : ∀ a ∈ l, Coalgebra.counit (R := R) a = 0) {n : ℕ} (hn : n < l.length) :
    (δ ^ n).ofConv l.prod = 0 := by
  induction l generalizing n with
  | nil => simp at hn
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ih' {m : ℕ} := ih (n := m) fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons] at hn
    rw [List.prod_cons]
    rcases n with _ | n
    · rw [pow_apply_mul_of_comp_mul' hδ]
      simp [ha]
    · rw [pow_succ_apply_mul_of_forall_lt hδ ha fun m hm ↦ ih' (by omega), ih' (by omega),
        mul_zero, smul_zero]

/-- If `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1`, then on a product of `n` elements `aᵢ` of the kernel of the counit
the convolution power `δⁿ` takes the value `n! ∏ δ(aᵢ)`. -/
theorem pow_length_apply_prod_of_comp_mul' [Semiring A] [Bialgebra R A] {δ : WithConv (A →ₗ[R] C)}
    (hδ : toConv (δ.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor 1 δ + mulTensor δ 1) {l : List A}
    (hl : ∀ a ∈ l, Coalgebra.counit (R := R) a = 0) :
    (δ ^ l.length).ofConv l.prod = l.length.factorial • (l.map δ.ofConv).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl' : ∀ b ∈ l, Coalgebra.counit (R := R) b = 0 := fun b hb ↦
      hl b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons, List.prod_cons, pow_succ_apply_mul_of_forall_lt hδ
        (hl a List.mem_cons_self) fun m hm ↦ pow_apply_prod_eq_zero_of_comp_mul' hδ hl' hm,
      ih hl', List.map_cons, List.prod_cons, Nat.factorial_succ, mul_smul_comm, smul_smul]

end WithConv
