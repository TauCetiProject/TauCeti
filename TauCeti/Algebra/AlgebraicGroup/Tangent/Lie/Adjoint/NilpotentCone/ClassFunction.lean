/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.TangentPolynomial
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# Taylor polynomials of class functions

Let `G = Spec H` be an affine group over a field `k` with finite-dimensional Lie algebra `𝔤`, and
let `O(𝔤) = Sym(𝔤*)` be the algebra of polynomial functions on `𝔤`. Let `u : H → O(𝔤)` be the
generic tangent vector `TauCeti.tangentPolynomial k H`, and let `uⁿ` be its `n`-th convolution
power. The function `uⁿ h` on `𝔤` is `n!` times the degree `n` term of the Taylor expansion of
`h (exp z)`. This file proves that Taylor expansion relates the class functions on `G` to the
invariant polynomials on `𝔤`.

* If `f` is a class function on `G`, then `uⁿ f` is invariant under the adjoint action.
* If `k` has characteristic zero and `G` is linearly reductive, then each invariant homogeneous
  polynomial of degree `n` is `uⁿ f` for a class function `f` on `G`.

The second statement lifts invariant polynomials on `𝔤` to invariant functions on `G`. For the
proof, let `h ∈ H` be a function with `uⁿ h` equal to the given polynomial. Then `uⁿ` sends the
conjugation coaction of `h` to the trivial coaction of `uⁿ h`. Because the group is linearly
reductive, it follows that there is an invariant function `f` with `uⁿ f = uⁿ h`.

## Main declarations

* `TauCeti.convPow_tangentPolynomial_apply_mem_adjointInvariantPolynomials`: the Taylor polynomials
  of a class function are invariant.
* `TauCeti.exists_mem_classFunctions_convPow_tangentPolynomial_apply_eq`: each invariant
  homogeneous polynomial is a Taylor polynomial of a class function.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963), 327–404.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965), §6.
-/

public section

open TensorProduct WithConv

namespace TauCeti

universe u

attribute [local instance] Derivation.adjointComodule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A : Type*} [CommRing A]
  [Algebra k A] [Module.Finite k (Bialgebra.CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => SymmetricAlgebra k (Module.Dual k 𝔤)

/-- **The Taylor polynomials of a class function are invariant polynomials** on the Lie algebra. -/
theorem convPow_tangentPolynomial_apply_mem_adjointInvariantPolynomials {f : H}
    (hf : f ∈ HopfAlgebra.classFunctions k H) (n : ℕ) :
    (tangentPolynomial k H ^ n).ofConv f ∈ adjointInvariantPolynomials k H := by
  refine mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint.mpr
    fun B _ _ g z ↦ ?_
  rw [lift_convPow_tangentPolynomial_apply, lift_convPow_tangentPolynomial_apply,
    ← ofConv_toConv g, ← Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv,
    Derivation.toConv_algEquivSelf_comp_adDerivation_pow,
    HopfAlgebra.convMul_convMul_inv_apply_of_mem_classFunctions _ _ hf]

/-- The map `uⁿ : H → O(𝔤)` is equivariant at the functions `h` with `uⁿ h` invariant: it sends the
conjugation coaction of `h` to the trivial coaction of `uⁿ h`. -/
private theorem rTensor_convPow_tangentPolynomial_conjugationCoactAlgHom {n : ℕ} {h : H}
    (hinv : (tangentPolynomial k H ^ n).ofConv h ∈ adjointInvariantPolynomials k H) :
    (tangentPolynomial k H ^ n).ofConv.rTensor H (HopfAlgebra.conjugationCoactAlgHom k H h) =
      (tangentPolynomial k H ^ n).ofConv h ⊗ₜ[k] (1 : H) := by
  let i₁ : P →ₐ[k] P ⊗[k] H := Algebra.TensorProduct.includeLeft
  let i₂ : WithConv (H →ₐ[k] P ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  -- The universal vector `z` of `𝔤`, with coefficients in `O(𝔤) ⊗ H`.
  let z : (P ⊗[k] H) ⊗[k] 𝔤 := LinearMap.tensorComponentEquiv.symm
    (i₁.toLinearMap ∘ₗ SymmetricAlgebra.ι k (Module.Dual k 𝔤))
  have hz : SymmetricAlgebra.lift ((Module.Dual.baseChange (P ⊗[k] H)).flip z) = i₁ :=
    SymmetricAlgebra.lift_flip_baseChange_tensorComponentEquiv_symm k i₁
  have hmul (t : H ⊗[k] H) : (tangentPolynomial k H ^ n).ofConv.rTensor H t =
      LinearMap.mul' k _ (TensorProduct.map (i₁.convPostcomp (tangentPolynomial k H ^ n)).ofConv
        i₂.ofConv.toLinearMap t) := by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [-map_pow, i₁, i₂]
  have hcoact := LinearMap.congr_fun (congrArg ofConv
    (HopfAlgebra.toConv_mul'_comp_map_comp_conjugationCoactAlgHom
      (i₁.convPostcomp (tangentPolynomial k H ^ n)) i₂)) h
  rw [ofConv_toConv, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hcoact
  rw [hmul, hcoact]
  -- Conjugation by `i₂⁻¹` is the adjoint action on `z`, which does not change an invariant.
  have hconj := Derivation.toConv_algEquivSelf_comp_adDerivation_pow i₂⁻¹
    (Derivation.tangentScalarExtensionEquiv z) n
  rw [Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv, inv_inv i₂] at hconj
  rw [← hz, map_pow, convPostcomp_lift_tangentPolynomial, ← hconj,
    ← lift_convPow_tangentPolynomial_apply,
    AlgHom.lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials _ _ hinv, hz,
    Algebra.TensorProduct.includeLeft_apply]

/-- **Every homogeneous invariant polynomial on the Lie algebra is a Taylor polynomial of a class
function.** Here the group is linearly reductive over a field of characteristic zero. -/
theorem exists_mem_classFunctions_convPow_tangentPolynomial_apply_eq [CharZero k]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) {n : ℕ} {p : P}
    (hinv : p ∈ adjointInvariantPolynomials k H)
    (hp : p ∈ SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k 𝔤) n) :
    ∃ f ∈ HopfAlgebra.classFunctions k H, (tangentPolynomial k H ^ n).ofConv f = p := by
  obtain ⟨h, rfl⟩ := exists_convPow_tangentPolynomial_apply_eq hp
  let := HopfAlgebra.conjugationComoduleAlgebra (R := k) (H := H)
  obtain ⟨f, hf, hfh⟩ := Comodule.exists_mem_fixedSubcomodule_apply_eq (W := H) hH
    (tangentPolynomial k H ^ n).ofConv ⟨h, by
      rw [HopfAlgebra.conjugationComoduleAlgebra_coact_apply]
      exact rTensor_convPow_tangentPolynomial_conjugationCoactAlgHom hinv⟩
  refine ⟨f, ?_, hfh⟩
  rw [← HopfAlgebra.conjugationInvariants_eq_classFunctions, HopfAlgebra.mem_conjugationInvariants,
    ← HopfAlgebra.conjugationComoduleAlgebra_coact_apply]
  exact Comodule.mem_fixedSubcomodule.mp hf

end TauCeti
