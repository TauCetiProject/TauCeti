/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Basic
public import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# The points of the nilpotent cone with values in an algebra

Let `G = Spec H` be an affine group over a field `k` with finite-dimensional Lie algebra `𝔤`, and
let `A` be a commutative `k`-algebra. A vector `z` of `A ⊗ 𝔤` is an `A`-point of the affine space
`𝔤`. It lies on the scheme-theoretic nilpotent cone if and only if every polynomial in the ideal
`TauCeti.nilpotentConeIdeal k H` vanishes at `z`. This file defines the set
`TauCeti.nilpotentConePoints k H A` of these vectors and proves the stability properties of the cone
at the level of points.

The scheme structure matters if `A` is not reduced. For a torus every polynomial is invariant, so
the cone is the origin, and its only point is `0`
(`TauCeti.nilpotentConePoints_eq_singleton_zero_of_isCocomm`). In particular the vector `ε` of
`ℚ[ε] ⊗ Lie(𝔾ₘ) = ℚ[ε]` is not a point of the cone, although `ε` is nilpotent in `ℚ[ε]`.

A vector that a point of the group scales by `c`, where `c ^ n - 1` is regular for all `n > 0`, lies
on the cone (`TauCeti.mem_nilpotentConePoints_of_endOfPoint_eq_smul`). This is why the monodromy
operator of a Weil–Deligne representation is nilpotent in characteristic zero: a Frobenius element
scales it by the order `q` of the residue field.

## Main definitions

* `TauCeti.nilpotentConePoints`: the `A`-points of the nilpotent cone, as a subset of `A ⊗ 𝔤`.
* `TauCeti.nilpotentConePointsAlgHomEquiv`: the `A`-points of the cone as homomorphisms from its
  coordinate ring.
* `TauCeti.genericNilpotentConePoint`: the universal point of the cone.

## Main results

* `TauCeti.mem_nilpotentConePoints_iff_homogeneous`: it is enough to test the homogeneous invariant
  polynomials of positive degree.
* `TauCeti.zero_mem_nilpotentConePoints`, `TauCeti.smul_mem_nilpotentConePoints`,
  `TauCeti.nsmul_mem_nilpotentConePoints`, `TauCeti.neg_mem_nilpotentConePoints_iff`: the points are
  a cone, stable under natural multiples and negation.
* `AlgHom.rTensor_mem_nilpotentConePoints`: functoriality in the algebra `A`.
* `TauCeti.rTensor_genericNilpotentConePoint`: every point is a specialization of the universal
  point.
* `AlgHom.endOfPoint_mem_nilpotentConePoints_iff`: stability under the adjoint action of `G(A)`.
* `BialgHom.baseChange_dualCotangentMap_mem_nilpotentConePoints`: the differential of a homomorphism
  of groups maps the cone to the cone.
* `TauCeti.mem_nilpotentConePoints_of_endOfPoint_eq_smul`: scaled vectors lie on the cone.
* `TauCeti.nilpotentConePoints_eq_singleton_zero_of_isCocomm`: the case of a commutative group.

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
  rw [map_smul, SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule k _ _ a hpn,
    hz n hn p hp hpn, smul_zero]

/-- The nilpotent cone is stable under natural multiples. -/
theorem nsmul_mem_nilpotentConePoints (n : ℕ) {z : A ⊗[k] 𝔤}
    (hz : z ∈ nilpotentConePoints k H A) : n • z ∈ nilpotentConePoints k H A := by
  rw [← Nat.cast_smul_eq_nsmul A n z]
  exact smul_mem_nilpotentConePoints _ hz

/-- The nilpotent cone is stable under negation. -/
@[simp]
theorem neg_mem_nilpotentConePoints_iff {z : A ⊗[k] 𝔤} :
    -z ∈ nilpotentConePoints k H A ↔ z ∈ nilpotentConePoints k H A := by
  have h {y : A ⊗[k] 𝔤} (hy : y ∈ nilpotentConePoints k H A) : -y ∈ nilpotentConePoints k H A := by
    rw [← neg_one_smul A y]
    exact smul_mem_nilpotentConePoints (-1) hy
  exact ⟨fun hz ↦ neg_neg z ▸ h hz, h⟩

variable (k H A) in
/-- The origin lies on the nilpotent cone. -/
@[simp]
theorem zero_mem_nilpotentConePoints : 0 ∈ nilpotentConePoints k H A := by
  refine mem_nilpotentConePoints_iff_homogeneous.mpr fun n hn p _ hpn ↦ ?_
  rw [map_zero, ← zero_smul A (0 : Module.Dual k 𝔤 →ₗ[k] A),
    SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule k _ _ (0 : A) hpn, zero_pow hn.ne',
    zero_smul]

/-- The points of the nilpotent cone are functorial in the coefficient algebra. -/
theorem _root_.AlgHom.rTensor_mem_nilpotentConePoints {B : Type*} [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A) :
    f.toLinearMap.rTensor 𝔤 z ∈ nilpotentConePoints k H B := by
  rw [mem_nilpotentConePoints] at hz ⊢
  intro p hp hp₀
  rw [f.lift_flip_baseChange_rTensor, AlgHom.comp_apply, hz p hp hp₀, map_zero]

variable (k H A) in
/-- **The coordinate ring represents the nilpotent cone**: the `A`-points of the cone are the
algebra homomorphisms to `A` from the quotient of the polynomial functions on `𝔤` by the ideal of
the cone. -/
noncomputable def nilpotentConePointsAlgHomEquiv :
    nilpotentConePoints k H A ≃ (P ⧸ nilpotentConeIdeal k H →ₐ[k] A) :=
  ((LinearMap.tensorComponentEquiv.toEquiv.trans SymmetricAlgebra.lift).subtypeEquiv fun z ↦ by
    rw [mem_nilpotentConePoints_iff_le_ker, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
      LinearMap.tensorComponentEquiv_eq_flip_baseChange]).trans
    (Ideal.Quotient.liftₐEquiv k (nilpotentConeIdeal k H))

/-- The homomorphism of a point `z` of the cone sends the class of a polynomial `p` to its value at
`z`. -/
@[simp]
theorem nilpotentConePointsAlgHomEquiv_mk (z : nilpotentConePoints k H A) (p : P) :
    nilpotentConePointsAlgHomEquiv k H A z (Ideal.Quotient.mk _ p) =
      SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z.val) p := by
  simp [nilpotentConePointsAlgHomEquiv, LinearMap.tensorComponentEquiv_eq_flip_baseChange]

/-- The evaluation of polynomials at the point of the cone attached to a homomorphism `φ` from the
coordinate ring is the composite of `φ` with the quotient map. -/
@[simp]
theorem lift_flip_baseChange_nilpotentConePointsAlgHomEquiv_symm
    (φ : P ⧸ nilpotentConeIdeal k H →ₐ[k] A) :
    SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip
        ((nilpotentConePointsAlgHomEquiv k H A).symm φ).val) =
      φ.comp (Ideal.Quotient.mkₐ k (nilpotentConeIdeal k H)) := by
  refine AlgHom.ext fun p ↦ ?_
  rw [← nilpotentConePointsAlgHomEquiv_mk, Equiv.apply_symm_apply, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk]

/-- The description of the points of the cone by the coordinate ring is natural in the coefficient
algebra. -/
@[simp]
theorem nilpotentConePointsAlgHomEquiv_rTensor {B : Type*} [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) (z : nilpotentConePoints k H A) :
    nilpotentConePointsAlgHomEquiv k H B
        ⟨φ.toLinearMap.rTensor 𝔤 z.val, φ.rTensor_mem_nilpotentConePoints z.property⟩ =
      φ.comp (nilpotentConePointsAlgHomEquiv k H A z) := by
  refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun p ↦ ?_)
  simp

variable (k H) in
/-- **The universal point of the nilpotent cone**, with values in its coordinate ring. -/
noncomputable def genericNilpotentConePoint :
    nilpotentConePoints k H (P ⧸ nilpotentConeIdeal k H) :=
  (nilpotentConePointsAlgHomEquiv k H _).symm (AlgHom.id k _)

/-- The value of a polynomial at the universal point of the nilpotent cone is its class in the
coordinate ring. -/
@[simp]
theorem lift_flip_baseChange_genericNilpotentConePoint :
    SymmetricAlgebra.lift ((Module.Dual.baseChange (P ⧸ nilpotentConeIdeal k H)).flip
      (genericNilpotentConePoint k H).val) = Ideal.Quotient.mkₐ k (nilpotentConeIdeal k H) := by
  rw [genericNilpotentConePoint, lift_flip_baseChange_nilpotentConePointsAlgHomEquiv_symm,
    AlgHom.id_comp]

/-- The universal point of the nilpotent cone corresponds to the identity of its coordinate ring. -/
@[simp]
theorem nilpotentConePointsAlgHomEquiv_genericNilpotentConePoint :
    nilpotentConePointsAlgHomEquiv k H _ (genericNilpotentConePoint k H) = AlgHom.id k _ :=
  Equiv.apply_symm_apply _ _

/-- **Every point of the nilpotent cone is a specialization of the universal point**, along the
homomorphism from the coordinate ring that corresponds to it. -/
@[simp]
theorem rTensor_genericNilpotentConePoint (z : nilpotentConePoints k H A) :
    (nilpotentConePointsAlgHomEquiv k H A z).toLinearMap.rTensor 𝔤
      (genericNilpotentConePoint k H).val = z := by
  refine SymmetricAlgebra.lift_flip_baseChange_injective k A (AlgHom.ext fun p ↦ ?_)
  simp

/-- **The nilpotent cone is stable under the adjoint action of `G(A)`.** A vector lies on the cone
if and only if its translate by an `A`-valued point of the group does. -/
@[simp]
theorem _root_.AlgHom.endOfPoint_mem_nilpotentConePoints_iff (g : H →ₐ[k] A) {z : A ⊗[k] 𝔤} :
    Comodule.endOfPoint 𝔤 g z ∈ nilpotentConePoints k H A ↔ z ∈ nilpotentConePoints k H A := by
  simp only [mem_nilpotentConePoints]
  exact forall₂_congr fun p hp ↦ by
    rw [g.lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials z hp]

/-- **Scaled vectors lie on the nilpotent cone.** Suppose that an `A`-valued point `g` of the group
acts on `z` as multiplication by `c`. If `c ^ n - 1` is left regular for all `n > 0`, then `z` lies
on the nilpotent cone, because the homogeneous invariants of positive degree vanish at `z`
(`TauCeti.ComoduleAlgebra.lift_eq_zero_of_endOfPoint_eq_mul`). -/
theorem mem_nilpotentConePoints_of_endOfPoint_eq_smul {g : H →ₐ[k] A} {c : A} {z : A ⊗[k] 𝔤}
    (hg : Comodule.endOfPoint 𝔤 g z = c • z)
    (hc : ∀ n, 0 < n → IsLeftRegular (c ^ n - 1)) :
    z ∈ nilpotentConePoints k H A := by
  refine mem_nilpotentConePoints_iff_homogeneous.mpr fun n hn p hp hpn ↦ ?_
  let _ := Comodule.dual k H 𝔤
  refine ComoduleAlgebra.lift_eq_zero_of_endOfPoint_eq_mul (g := (WithConv.toConv g)⁻¹.ofConv)
    (fun φ ↦ ?_) (hc n hn) (mem_adjointInvariantPolynomials_iff_mem_coinvariants.mp hp) hpn
  have h := LinearMap.congr_fun (Comodule.flip_baseChange_endOfPoint (WithConv.toConv g) z) φ
  rw [WithConv.ofConv_toConv, hg, map_smul] at h
  simpa using h.symm

variable (k H A) in
/-- **The nilpotent cone of a commutative group.** If the coordinate Hopf algebra is cocommutative,
then every linear function is invariant, so the cone has the single point `0` over every algebra
`A`. The algebra `A` can have nilpotent elements. -/
theorem nilpotentConePoints_eq_singleton_zero_of_isCocomm [Coalgebra.IsCocomm k H] :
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

/-- **Homomorphisms of groups preserve the nilpotent cone.** The differential of the homomorphism
`Spec K → Spec H` attached to `φ` maps the points of the nilpotent cone of `Spec K` to points of the
nilpotent cone of `Spec H`. -/
theorem baseChange_dualCotangentMap_mem_nilpotentConePoints (φ : H →ₐc[k] K) {A : Type*}
    [CommRing A] [Algebra k A] {z : A ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k K)}
    (hz : z ∈ nilpotentConePoints k K A) :
    (dualCotangentMap φ).baseChange A z ∈ nilpotentConePoints k H A := by
  rw [mem_nilpotentConePoints] at hz ⊢
  intro p hp hp₀
  rw [← SymmetricAlgebra.lift_flip_baseChange_map_dualMap]
  exact hz _ (φ.map_dualMap_mem_adjointInvariantPolynomials hp) (by simpa using hp₀)

end BialgHom
