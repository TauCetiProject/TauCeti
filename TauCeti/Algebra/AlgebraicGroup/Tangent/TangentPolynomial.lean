/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.Algebra.Coalgebra.Convolution.Scalar

/-!
# Taylor polynomials of functions on an affine monoid

Let `H` be a commutative bialgebra over a commutative ring `k`, for instance the algebra of
functions on an affine group `G`, with finite projective cotangent space at the identity. Let `𝔤` be
the module of tangent vectors at the identity and let `O(𝔤) = Sym(𝔤*)` be the algebra of polynomial
functions on `𝔤`. A function `h ∈ H` has a differential at the identity, which is a linear function
on `𝔤`. This gives a linear map `u : H → O(𝔤)`, `TauCeti.tangentPolynomial k H`. It is the generic
tangent vector: its value at a vector `z ∈ A ⊗ 𝔤` is `z`, as a linear map `H → A`.

Let `uⁿ` be the `n`-th power of `u` for the convolution product. The function `uⁿ h` on `𝔤` is `n!`
times the degree `n` term of the Taylor expansion of `h (exp z)`. Its value at `z` is the value at
`h` of the `n`-th convolution power of `z`. The polynomial `uⁿ h` is homogeneous of degree `n`. If
`k` contains `ℚ`, then every homogeneous polynomial of degree `n` on `𝔤` is `uⁿ h` for some `h ∈ H`.

## Main declarations

* `TauCeti.tangentPolynomial`: the generic tangent vector.
* `TauCeti.convPostcomp_lift_tangentPolynomial`: it specializes to every tangent vector.
* `TauCeti.lift_convPow_tangentPolynomial_apply`: the value of `uⁿ h` at a vector `z`.
* `TauCeti.convPow_tangentPolynomial_apply_mem_homogeneousSubmodule`: the Taylor polynomials are
  homogeneous.
* `TauCeti.exists_convPow_tangentPolynomial_apply_eq`: each homogeneous polynomial is a Taylor
  polynomial.
-/

public section

open TensorProduct WithConv

namespace TauCeti

variable {k H : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => SymmetricAlgebra k (Module.Dual k 𝔤)

variable (k H) in
/-- **The generic tangent vector**: the linear map `H → O(𝔤)` that sends a function `h` on the group
to its differential at the identity, which is a linear function on the Lie algebra `𝔤`. It is an
element of the convolution algebra. -/
noncomputable def tangentPolynomial : WithConv (H →ₗ[k] P) :=
  toConv (SymmetricAlgebra.ι k (Module.Dual k 𝔤) ∘ₗ Module.Dual.eval k _ ∘ₗ
    Bialgebra.cotangentMap k H)

/-- The value of the generic tangent vector at `h` is evaluation of tangent vectors at `h`. -/
theorem tangentPolynomial_apply (h : H) :
    (tangentPolynomial k H).ofConv h =
      SymmetricAlgebra.ι k _ (Module.Dual.eval k _ (Bialgebra.cotangentMap k H h)) :=
  (rfl)

/-- The generic tangent vector satisfies the Leibniz rule, in the convolution algebra. -/
theorem toConv_tangentPolynomial_comp_mul' :
    toConv ((tangentPolynomial k H).ofConv ∘ₗ LinearMap.mul' k H) =
      mulTensor 1 (tangentPolynomial k H) + mulTensor (tangentPolynomial k H) 1 := by
  refine ofConv_injective (TensorProduct.ext' fun x y ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply, tangentPolynomial_apply,
    Bialgebra.cotangentMap_mul, ofConv_add, LinearMap.add_apply, mulTensor_apply_tmul,
    LinearMap.convOne_apply, map_add, map_smul, Algebra.smul_def]
  ring

/-- **The Taylor polynomials are homogeneous**: `uⁿ h` has degree `n`. -/
theorem convPow_tangentPolynomial_apply_mem_homogeneousSubmodule (n : ℕ) (h : H) :
    (tangentPolynomial k H ^ n).ofConv h ∈
      SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k 𝔤) n := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, (Coalgebra.Repr.arbitrary k h).convMul_apply, SymmetricAlgebra.homogeneousSubmodule,
      pow_succ]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mul_mem_mul (ih _) ?_
    rw [tangentPolynomial_apply]
    exact LinearMap.mem_range_self _ _

/-- The Taylor polynomials of positive degree vanish at the origin. -/
theorem algebraMapInv_convPow_tangentPolynomial_apply {n : ℕ} (hn : n ≠ 0) (h : H) :
    SymmetricAlgebra.algebraMapInv ((tangentPolynomial k H ^ n).ofConv h) = 0 := by
  let ε : P →ₐ[k] k := SymmetricAlgebra.algebraMapInv
  have h₀ : ε.convPostcomp (tangentPolynomial k H) = 0 := by
    ext x
    simp [ε, tangentPolynomial_apply, SymmetricAlgebra.algebraMapInv_ι]
  rw [← AlgHom.toLinearMap_apply, ← LinearMap.comp_apply, ← AlgHom.convPostcomp_apply_ofConv,
    map_pow, h₀, zero_pow hn, ofConv_zero, LinearMap.zero_apply]

variable {A : Type*} [CommRing A] [Algebra k A] [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]

/-- **The generic tangent vector specializes to every tangent vector**: its value at `z ∈ A ⊗ 𝔤` is
the tangent vector `z`, as a linear map `H → A`. -/
theorem convPostcomp_lift_tangentPolynomial (z : A ⊗[k] 𝔤) :
    (SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)).convPostcomp
        (tangentPolynomial k H) =
      toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
        (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z).toLinearMap) := by
  refine ofConv_injective (LinearMap.ext fun h ↦ ?_)
  simp only [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    tangentPolynomial_apply, SymmetricAlgebra.lift_ι_apply, AlgEquiv.toLinearMap_apply,
    Derivation.coeFn_coe]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, _root_.add_apply, map_add]
  | tmul a x =>
    rw [Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply]
    simp [Algebra.smul_def, mul_comm]

/-- **The values of the Taylor polynomials**: the value of `uⁿ h` at `z ∈ A ⊗ 𝔤` is the value at `h`
of the `n`-th convolution power of the tangent vector `z`. -/
theorem lift_convPow_tangentPolynomial_apply (z : A ⊗[k] 𝔤) (n : ℕ) (h : H) :
    SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)
        ((tangentPolynomial k H ^ n).ofConv h) =
      (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
        (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z).toLinearMap) ^
          n).ofConv h := by
  rw [← convPostcomp_lift_tangentPolynomial, ← map_pow, AlgHom.convPostcomp_apply_ofConv,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]

/-- **Every homogeneous polynomial on the Lie algebra is a Taylor polynomial** of a function on the
group, if the base ring contains `ℚ`. -/
theorem exists_convPow_tangentPolynomial_apply_eq [Algebra ℚ k] {n : ℕ} {p : P}
    (hp : p ∈ SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k 𝔤) n) :
    ∃ h : H, (tangentPolynomial k H ^ n).ofConv h = p := by
  rw [SymmetricAlgebra.homogeneousSubmodule_eq_span] at hp
  suffices hle : _ ≤ LinearMap.range (tangentPolynomial k H ^ n).ofConv from hle hp
  rw [Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  -- A linear function on `𝔤` is the differential of a function that vanishes at the identity.
  have hsurj (φ : Module.Dual k 𝔤) : ∃ h : H, Coalgebra.counit (R := k) h = 0 ∧
      (tangentPolynomial k H).ofConv h = SymmetricAlgebra.ι k _ φ := by
    obtain ⟨c, rfl⟩ := (Module.evalEquiv k (Bialgebra.CotangentSpace k H)).surjective φ
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective (R := k) (A := H) c
    refine ⟨h - algebraMap k H (Coalgebra.counit h), by simp, ?_⟩
    simp [tangentPolynomial_apply, Algebra.algebraMap_eq_smul_one]
  choose s hs₀ hs using hsurj
  refine ⟨algebraMap ℚ k (n.factorial : ℚ)⁻¹ • (l.map s).prod, ?_⟩
  have h := pow_length_apply_prod_of_comp_mul' toConv_tangentPolynomial_comp_mul' (l := l.map s)
    (by simpa using fun a _ ↦ hs₀ a)
  rw [List.length_map, hl, List.map_map] at h
  rw [map_smul, h, ← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), map_one, one_smul]
  simp only [Function.comp_def, hs]

end TauCeti
