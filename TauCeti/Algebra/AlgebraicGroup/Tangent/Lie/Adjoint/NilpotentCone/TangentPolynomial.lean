/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Evaluation
import TauCeti.Algebra.Coalgebra.Convolution.Scalar

/-!
# Taylor polynomials of functions on a group

Let `G = Spec H` be an affine group over a field `k` with finite-dimensional Lie algebra `𝔤`, and
let `O(𝔤) = Sym(𝔤*)` be the algebra of polynomial functions on `𝔤`. A function `h ∈ H` has a
differential at the identity, which is a linear function on `𝔤`. This gives a linear map
`u : H → O(𝔤)`, `TauCeti.tangentPolynomial k H`. It is the generic tangent vector: its value at a
vector `z ∈ A ⊗ 𝔤` is `z`, as a linear map `H → A`.

Let `uⁿ` be the `n`-th power of `u` for the convolution product. The function `uⁿ h` on `𝔤` is `n!`
times the degree `n` term of the Taylor expansion of `h (exp z)`. Its value at `z` is the value at
`h` of the `n`-th convolution power of `z`. This file proves that Taylor expansion relates the class
functions on `G` to the invariant polynomials on `𝔤`.

* If `f` is a class function on `G`, then `uⁿ f` is invariant under the adjoint action.
* If `k` has characteristic zero, then every homogeneous polynomial of degree `n` on `𝔤` is `uⁿ h`
  for some `h ∈ H`.
* If moreover `G` is linearly reductive, then each invariant homogeneous polynomial of degree `n`
  is `uⁿ f` for a class function `f` on `G`.

The last statement lifts invariant polynomials on `𝔤` to invariant functions on `G`. For the proof,
let `h ∈ H` be a function with `uⁿ h` invariant. Then `uⁿ` sends the conjugation coaction of `h` to
the trivial coaction of `uⁿ h`. If the group is linearly reductive, it follows that there is an
invariant function `f` with `uⁿ f = uⁿ h`.

The second statement and the formulas for the values of `uⁿ h` do not use inverses in `G`. They are
proved for commutative bialgebras over a commutative ring with finite projective cotangent space.
For the second statement, the ring must contain `ℚ`.

## Main declarations

* `TauCeti.tangentPolynomial`: the generic tangent vector.
* `TauCeti.lift_convPow_tangentPolynomial_apply`: the value of `uⁿ h` at a vector `z`.
* `TauCeti.convPow_tangentPolynomial_apply_mem_adjointInvariantPolynomials`: the Taylor polynomials
  of a class function are invariant.
* `TauCeti.exists_convPow_tangentPolynomial_apply_eq`: each homogeneous polynomial is a Taylor
  polynomial.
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

section Bialgebra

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

end Bialgebra

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A : Type*} [CommRing A]
  [Algebra k A] [Module.Finite k (Bialgebra.CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => SymmetricAlgebra k (Module.Dual k 𝔤)

/-- The convolution powers of `Ad(g) z` are the conjugates by `g` of the convolution powers of
`z`. -/
private theorem toConv_tangentScalarExtensionEquiv_endOfPoint_pow (z : A ⊗[k] 𝔤)
    (g : WithConv (H →ₐ[k] A)) (n : ℕ) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
        (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A)
          (Comodule.endOfPoint 𝔤 g.ofConv z)).toLinearMap) ^ n =
      toConv g.ofConv.toLinearMap *
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
          (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z).toLinearMap) ^ n *
        toConv (g⁻¹).ofConv.toLinearMap := by
  let c : (WithConv (H →ₗ[k] A))ˣ :=
    ⟨toConv g.ofConv.toLinearMap, toConv (g⁻¹).ofConv.toLinearMap,
      algHom_toConv_mul_toConv_inv g, algHom_toConv_inv_mul_toConv g⟩
  rw [← Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv,
    Derivation.toConv_algEquivSelf_comp_adDerivation]
  simpa only [c, Units.val_mk, Units.inv_mk] using c.conj_pow _ n

/-- **The Taylor polynomials of a class function are invariant polynomials** on the Lie algebra. -/
theorem convPow_tangentPolynomial_apply_mem_adjointInvariantPolynomials {f : H}
    (hf : f ∈ HopfAlgebra.classFunctions k H) (n : ℕ) :
    (tangentPolynomial k H ^ n).ofConv f ∈ adjointInvariantPolynomials k H := by
  refine mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint.mpr
    fun B _ _ g z ↦ ?_
  rw [lift_convPow_tangentPolynomial_apply, lift_convPow_tangentPolynomial_apply,
    ← ofConv_toConv g, toConv_tangentScalarExtensionEquiv_endOfPoint_pow,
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
  have hconj := toConv_tangentScalarExtensionEquiv_endOfPoint_pow z i₂⁻¹ n
  rw [inv_inv i₂] at hconj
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

end Field

end TauCeti
