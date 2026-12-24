/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance

/-!
# The points of the nilpotent cone with values in an algebra

Let `G = Spec H` be an affine group over a field `k` with finite-dimensional Lie algebra `𝔤`, and
let `A` be a commutative `k`-algebra. A vector `z` of `A ⊗ 𝔤` is an `A`-point of the affine space
`𝔤`. It lies on the scheme-theoretic nilpotent cone if and only if every polynomial in the ideal
`TauCeti.nilpotentConeIdeal k H` vanishes at `z`. This file defines the set
`TauCeti.nilpotentConePoints k H A` of these vectors and proves the stability properties of the cone
at the level of points.

The scheme structure matters if `A` is not reduced. For a torus every polynomial is invariant, so
the cone is the origin, and its only point is `0` (`TauCeti.nilpotentConePoints_eq_singleton_zero`).
In particular the vector `ε` of `ℚ[ε] ⊗ Lie(𝔾ₘ) = ℚ[ε]` is not a point of the cone, although `ε`
is nilpotent in `ℚ[ε]`.

A vector that a point of the group scales by `c`, where `c ^ n - 1` is regular for all `n > 0`, lies
on the cone (`TauCeti.mem_nilpotentConePoints_of_endOfPoint_eq_smul`). This is why the monodromy
operator of a Weil–Deligne representation is nilpotent in characteristic zero: a Frobenius element
scales it by the order `q` of the residue field.

## Main definitions

* `TauCeti.nilpotentConePoints`: the `A`-points of the nilpotent cone, as a subset of `A ⊗ 𝔤`.

## Main results

* `TauCeti.mem_nilpotentConePoints_iff_homogeneous`: it is enough to test the homogeneous invariant
  polynomials of positive degree.
* `TauCeti.zero_mem_nilpotentConePoints`, `TauCeti.smul_mem_nilpotentConePoints`: the points are a
  cone.
* `TauCeti.rTensor_mem_nilpotentConePoints`: functoriality in the algebra `A`.
* `TauCeti.endOfPoint_mem_nilpotentConePoints_iff`: stability under the adjoint action of `G(A)`.
* `BialgHom.baseChange_dualCotangentMap_mem_nilpotentConePoints`: the differential of a homomorphism
  of groups maps the cone to the cone.
* `TauCeti.mem_nilpotentConePoints_of_endOfPoint_eq_smul`: scaled vectors lie on the cone.
* `TauCeti.nilpotentConePoints_eq_singleton_zero`: the case of a commutative group.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4 and Proposition VIII.2.11](https://arxiv.org/abs/2102.13459)
* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u

attribute [local instance] Derivation.adjointComodule

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] (A : Type*) [CommRing A] [Algebra k A]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => SymmetricAlgebra k (Module.Dual k 𝔤)

/-- The `A`-points of the nilpotent cone of the affine group `Spec H`: the vectors of `A ⊗ 𝔤` at
which every polynomial in the ideal of the cone vanishes. The value of a polynomial at `z` is its
image under the algebra map that sends a linear function `φ` to `φ(z)`. -/
def nilpotentConePoints : Set (A ⊗[k] 𝔤) :=
  {z | nilpotentConeIdeal k H ≤
    RingHom.ker
      ((SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) : P →ₐ[k] A) : P →+* A)}

variable {k H A}

/-- A vector is a point of the cone if and only if the ideal of the cone vanishes at it. -/
theorem mem_nilpotentConePoints_iff_le_ker {z : A ⊗[k] 𝔤} :
    z ∈ nilpotentConePoints k H A ↔ nilpotentConeIdeal k H ≤
      RingHom.ker
        ((SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) : P →ₐ[k] A) : P →+* A) :=
  Iff.rfl

/-- A vector is a point of the cone if and only if every invariant polynomial that vanishes at the
origin vanishes at it. -/
theorem mem_nilpotentConePoints {z : A ⊗[k] 𝔤} :
    z ∈ nilpotentConePoints k H A ↔ ∀ p ∈ adjointInvariantPolynomials k H,
      SymmetricAlgebra.algebraMapInv p = 0 →
        SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) p = 0 := by
  simp only [mem_nilpotentConePoints_iff_le_ker, nilpotentConeIdeal_le_iff, RingHom.mem_ker,
    RingHom.coe_coe]

/-- A vector is a point of the cone if and only if every homogeneous invariant polynomial of
positive degree vanishes at it. -/
theorem mem_nilpotentConePoints_iff_homogeneous {z : A ⊗[k] 𝔤} :
    z ∈ nilpotentConePoints k H A ↔ ∀ n, 0 < n → ∀ p ∈ adjointInvariantPolynomials k H,
      p ∈ SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k 𝔤) n →
        SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) p = 0 := by
  let _ := Comodule.dual k H 𝔤
  rw [mem_nilpotentConePoints_iff_le_ker, nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal,
    Subalgebra.symmetricAlgebraHilbertIdeal_le_iff_of_isHomogeneous fun n _ hp ↦
      ComoduleAlgebra.decompose_mem_coinvariants_symmetricAlgebra hp n]
  simp only [mem_adjointInvariantPolynomials_iff_mem_coinvariants, RingHom.mem_ker, RingHom.coe_coe]

/-- The nilpotent cone is stable under scaling. -/
theorem smul_mem_nilpotentConePoints (a : A) {z : A ⊗[k] 𝔤}
    (hz : z ∈ nilpotentConePoints k H A) : a • z ∈ nilpotentConePoints k H A := by
  rw [mem_nilpotentConePoints_iff_homogeneous] at hz ⊢
  intro n hn p hp hpn
  rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    (SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)) _ a (fun φ ↦ by simp) hpn,
    hz n hn p hp hpn, mul_zero]

variable (k H A) in
/-- The origin lies on the nilpotent cone. -/
@[simp]
theorem zero_mem_nilpotentConePoints : 0 ∈ nilpotentConePoints k H A := by
  refine mem_nilpotentConePoints_iff_homogeneous.mpr fun n hn p _ hpn ↦ ?_
  rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    (SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip (0 : A ⊗[k] 𝔤))) _ 0
    (fun φ ↦ by simp) hpn, zero_pow hn.ne', zero_mul]

/-- The points of the nilpotent cone are functorial in the coefficient algebra. -/
theorem rTensor_mem_nilpotentConePoints {B : Type*} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A) :
    f.toLinearMap.rTensor 𝔤 z ∈ nilpotentConePoints k H B := by
  rw [mem_nilpotentConePoints] at hz ⊢
  intro p hp hp₀
  have h : SymmetricAlgebra.lift ((Module.Dual.baseChange B).flip (f.toLinearMap.rTensor 𝔤 z)) =
      f.comp (SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)) := by
    ext φ
    simpa [Module.Dual.baseChangeEvaluation_one_tmul] using
      f.baseChangeEvaluation_rTensor (1 ⊗ₜ[k] φ) z
  rw [h, AlgHom.comp_apply, hz p hp hp₀, map_zero]

/-- **Invariant polynomials are invariant under all points of the group.** -/
theorem lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials (g : H →ₐ[k] A)
    (z : A ⊗[k] 𝔤) {p : P} (hp : p ∈ adjointInvariantPolynomials k H) :
    SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip (Comodule.endOfPoint 𝔤 g z)) p =
      SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) p := by
  let _ := Comodule.dual k H 𝔤
  exact Comodule.lift_flip_baseChange_endOfPoint_of_mem_coinvariants (WithConv.toConv g) z
    (mem_adjointInvariantPolynomials_iff_mem_coinvariants.mp hp)

/-- **The invariant polynomials are the functions on `𝔤` which are invariant under all points of the
group.** -/
theorem mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint {p : P} :
    p ∈ adjointInvariantPolynomials k H ↔
      ∀ (A : Type u) [CommRing A] [Algebra k A] (g : H →ₐ[k] A) (z : A ⊗[k] 𝔤),
        SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip (Comodule.endOfPoint 𝔤 g z)) p =
          SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) p := by
  let _ := Comodule.dual k H 𝔤
  refine ⟨fun hp A _ _ g z ↦
    lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials g z hp, fun h ↦ ?_⟩
  refine mem_adjointInvariantPolynomials_iff_mem_coinvariants.mpr <|
    Comodule.mem_coinvariants_iff_lift_flip_baseChange_endOfPoint.mpr fun A _ _ g z ↦ ?_
  -- A commutative semiring that is an algebra over the field `k` is a ring.
  let : CommRing A := { Algebra.semiringToRing k with mul_comm := mul_comm }
  exact h A g.ofConv z

/-- **The nilpotent cone is stable under the adjoint action of `G(A)`.** A vector lies on the cone
if and only if its translate by an `A`-valued point of the group does. -/
@[simp]
theorem endOfPoint_mem_nilpotentConePoints_iff (g : H →ₐ[k] A) {z : A ⊗[k] 𝔤} :
    Comodule.endOfPoint 𝔤 g z ∈ nilpotentConePoints k H A ↔ z ∈ nilpotentConePoints k H A := by
  simp only [mem_nilpotentConePoints]
  exact forall₂_congr fun p hp ↦ by
    rw [lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials g z hp]

/-- **Scaled vectors lie on the nilpotent cone.** Suppose that an `A`-valued point `g` of the group
acts on `z` as multiplication by `c`. A homogeneous invariant polynomial `p` of degree `n` then
satisfies `p(z) = c ^ n * p(z)`. So `z` lies on the nilpotent cone if `c ^ n - 1` is left regular
for all `n > 0`. -/
theorem mem_nilpotentConePoints_of_endOfPoint_eq_smul {g : H →ₐ[k] A} {c : A} {z : A ⊗[k] 𝔤}
    (hg : Comodule.endOfPoint 𝔤 g z = c • z)
    (hc : ∀ n, 0 < n → IsLeftRegular (c ^ n - 1)) :
    z ∈ nilpotentConePoints k H A := by
  refine mem_nilpotentConePoints_iff_homogeneous.mpr fun n hn p hp hpn ↦ ?_
  have h := lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials g z hp
  rw [hg, AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    (SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)) _ c (fun φ ↦ by simp) hpn] at h
  exact (hc n hn).mul_left_eq_zero_iff.mp (by rw [sub_mul, h, one_mul, sub_self])

variable (k H A) in
/-- **The nilpotent cone of a commutative group.** If the coordinate Hopf algebra is cocommutative,
then every linear function is invariant, so the cone has the single point `0` over every algebra
`A`. The algebra `A` can have nilpotent elements. -/
theorem nilpotentConePoints_eq_singleton_zero [Coalgebra.IsCocomm k H] :
    nilpotentConePoints k H A = {0} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_nilpotentConePoints k H A, fun z hz ↦ ?_⟩
  refine Module.Dual.eq_of_baseChange_eq fun φ ↦ ?_
  have hφ : SymmetricAlgebra.ι k _ φ ∈ adjointInvariantPolynomials k H :=
    mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint.mpr fun B _ _ g y ↦ by
      rw [g.adjointComodule_endOfPoint_eq_self_of_isCocomm]
  simpa using mem_nilpotentConePoints.mp hz _ hφ (SymmetricAlgebra.algebraMapInv_ι φ)

end TauCeti

namespace BialgHom

open TauCeti Derivation
open scoped TensorProduct

attribute [local instance] Derivation.adjointComodule

universe u

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [Module.Finite k (Bialgebra.CotangentSpace k K)]

omit [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Finite k (Bialgebra.CotangentSpace k K)] in
/-- The value at `z` of the pullback of a polynomial function along the differential of `φ` is its
value at the image of `z`. -/
theorem lift_flip_baseChange_map_dualMap (φ : H →ₐc[k] K) {A : Type*} [CommRing A] [Algebra k A]
    (z : A ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k K))
    (p : SymmetricAlgebra k (Module.Dual k (Module.Dual k (Bialgebra.CotangentSpace k H)))) :
    SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)
        (SymmetricAlgebra.map k (dualCotangentMap φ).dualMap p) =
      SymmetricAlgebra.lift
        ((Module.Dual.baseChange A).flip ((dualCotangentMap φ).baseChange A z)) p := by
  rw [SymmetricAlgebra.lift_map_apply]
  congr 2
  ext ψ
  simpa [Module.Dual.baseChangeEvaluation_one_tmul, LinearMap.dualMap_apply'] using
    (_root_.Module.Dual.baseChangeEvaluation_one_tmul_baseChange (dualCotangentMap φ) ψ z).symm

/-- **Pullback of invariant polynomials.** The differential of a homomorphism of groups pulls
invariant polynomials back to invariant polynomials. -/
theorem map_dualMap_mem_adjointInvariantPolynomials (φ : H →ₐc[k] K)
    {p : SymmetricAlgebra k (Module.Dual k (Module.Dual k (Bialgebra.CotangentSpace k H)))}
    (hp : p ∈ adjointInvariantPolynomials k H) :
    SymmetricAlgebra.map k (dualCotangentMap φ).dualMap p ∈ adjointInvariantPolynomials k K := by
  refine mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint.mpr fun A _ _ g z ↦ ?_
  rw [lift_flip_baseChange_map_dualMap, lift_flip_baseChange_map_dualMap,
    LinearMap.baseChange_eq_lTensor, φ.lTensor_dualCotangentMap_endOfPoint (WithConv.toConv g),
    lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials _ _ hp]

/-- **Homomorphisms of groups preserve the nilpotent cone.** The differential of the homomorphism
`Spec K → Spec H` attached to `φ` maps the points of the nilpotent cone of `Spec K` to points of the
nilpotent cone of `Spec H`. -/
theorem baseChange_dualCotangentMap_mem_nilpotentConePoints (φ : H →ₐc[k] K) {A : Type*}
    [CommRing A] [Algebra k A] {z : A ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k K)}
    (hz : z ∈ nilpotentConePoints k K A) :
    (dualCotangentMap φ).baseChange A z ∈ nilpotentConePoints k H A := by
  rw [mem_nilpotentConePoints] at hz ⊢
  intro p hp hp₀
  rw [← lift_flip_baseChange_map_dualMap]
  exact hz _ (φ.map_dualMap_mem_adjointInvariantPolynomials hp) (by simpa using hp₀)

end BialgHom
