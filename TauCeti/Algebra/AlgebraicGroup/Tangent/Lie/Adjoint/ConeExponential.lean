/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.ValuePoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Semidirect
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
import TauCeti.Algebra.Polynomial.Degree.Map
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# The exponential on the nilpotent cone

Let `G = Spec H` be an affine group over a field `k` with finite-dimensional Lie algebra `𝔤`, and
let `A` be a commutative `k`-algebra. The `A`-valued points of the nilpotent cone of `𝔤`
(`TauCeti.nilpotentConePoints`) are the elements of `A ⊗ 𝔤` at which each polynomial function on `𝔤`
that is invariant under `G` and vanishes at the origin is zero.

The first result is that the left-invariant vector field of such a point `z` on the base change
`G_A` is locally nilpotent. Each function on `G` lies in a finite-dimensional subcomodule `N` of
`H`, and the coefficients of the characteristic polynomial of `z` on `N` are invariant polynomials.
So this polynomial is a power of `X`, and `z` is nilpotent on `N` by the theorem of Cayley and
Hamilton. This holds for every affine group, connected or not, over a field of any characteristic,
and for coefficients `A` with nilpotent elements.

Hence in characteristic zero the polynomial exponential is defined on the nilpotent cone, as a map
to `G(A)`. It is injective, additive on lines, natural in `A` and `G`, and equivariant for the
adjoint action. If a group `Θ` acts on `G`, then it is also equivariant for the action of the
semidirect product `G(A) ⋊ Θ`.

## Main declarations

* `TauCeti.exists_iterate_leftInvariantDerivation_eq_zero_of_mem_nilpotentConePoints`: points of the
  nilpotent cone have locally nilpotent left-invariant vector fields.
* `TauCeti.nilpotentConeExp`: the exponential on the nilpotent cone.
* `TauCeti.nilpotentConeExp_add_smul`: the additive law on a line of the cone.
* `TauCeti.nilpotentConeExp_inj`: the exponential is injective.
* `TauCeti.nilpotentConeExp_endOfPoint`: equivariance for the adjoint action.
* `AlgHom.mapValue_nilpotentConeExp` and `BialgHom.mapDomain_nilpotentConeExp`: naturality.
* `TauCeti.CommHopfAlgCat.inl_nilpotentConeExp_semidirectAdjoint`: equivariance for a semidirect
  product.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963), 327–404,
  for the nilpotent cone.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti

universe u

attribute [local instance] Derivation.adjointComodule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] {A : Type*} [CommRing A] [Algebra k A]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

section Nilpotent

variable {M : Type*} [AddCommMonoid M] [Module k M] [Comodule k H M] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The matrix by which the vector `z` of `A ⊗ 𝔤` acts on a comodule with basis `b`: the tangent
vector `z` is applied to each entry of the coefficient matrix. -/
private noncomputable def tangentActionMatrix (b : Module.Basis ι k M) (z : A ⊗[k] 𝔤) :
    Matrix ι ι A :=
  (Comodule.coefficientMatrix (C := H) b).map fun h ↦ Bialgebra.CounitAlgebra.algEquivSelf k H A
    (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z h)

/-- The matrix of polynomial functions on `𝔤` whose value at `z` is `tangentActionMatrix b z`. -/
private noncomputable def genericTangentMatrix (b : Module.Basis ι k M) :
    Matrix ι ι (SymmetricAlgebra k (Module.Dual k 𝔤)) :=
  (Comodule.coefficientMatrix (C := H) b).map fun h ↦ SymmetricAlgebra.ι k (Module.Dual k 𝔤)
    (Module.Dual.eval k _ (Bialgebra.cotangentMap k H h))

omit [Fintype ι] [DecidableEq ι] in
private theorem map_lift_genericTangentMatrix (b : Module.Basis ι k M) (z : A ⊗[k] 𝔤) :
    (genericTangentMatrix b).map
        (SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)) = tangentActionMatrix b z := by
  ext p q
  simp only [genericTangentMatrix, tangentActionMatrix, Matrix.map_apply,
    SymmetricAlgebra.lift_ι_apply]
  generalize Comodule.coefficientMatrix (C := H) b p q = h
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, _root_.add_apply, map_add]
  | tmul a x =>
    rw [Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply]
    simp [Algebra.smul_def, mul_comm]

/-- A point `g` conjugates the matrix of `z` to the matrix of `Ad(g) z`. -/
private theorem charpoly_tangentActionMatrix_endOfPoint (b : Module.Basis ι k M) (g : H →ₐ[k] A)
    (z : A ⊗[k] 𝔤) :
    (tangentActionMatrix b (Comodule.endOfPoint 𝔤 g z)).charpoly =
      (tangentActionMatrix b z).charpoly := by
  let C := Comodule.coefficientMatrix (C := H) b
  have hinv : C.map (toConv g)⁻¹.ofConv * C.map g = 1 := by
    have h : (toConv (toConv g)⁻¹.ofConv.toLinearMap * toConv g.toLinearMap :
        WithConv (H →ₗ[k] A)) = 1 :=
      congrArg (fun f : WithConv (H →ₐ[k] A) ↦ toConv f.ofConv.toLinearMap)
        (inv_mul_cancel (toConv g))
    refine (Comodule.map_convMul_coefficientMatrix b (toConv (toConv g)⁻¹.ofConv.toLinearMap)
      (toConv g.toLinearMap)).symm.trans ?_
    rw [h]
    ext p q
    rw [Matrix.map_apply, LinearMap.convOne_apply, Comodule.counit_coefficientMatrix,
      Matrix.one_apply, apply_ite (algebraMap k A), map_one, map_zero]
  have h : tangentActionMatrix b (Comodule.endOfPoint 𝔤 g z) =
      C.map g * tangentActionMatrix b z * C.map (toConv g)⁻¹.ofConv := by
    have had := congrArg (fun f ↦ C.map f.ofConv)
      (Derivation.toConv_algEquivSelf_comp_adDerivation (toConv g)
        (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z))
    rw [Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv] at had
    simp only [Comodule.map_convMul_coefficientMatrix, C] at had
    exact had
  rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- A point of the nilpotent cone acts on a comodule of dimension `n` by a matrix with `n`-th power
zero: the lower coefficients of its characteristic polynomial are invariant polynomials that vanish
at the origin. -/
private theorem tangentActionMatrix_pow_card_eq_zero (b : Module.Basis ι k M) {z : A ⊗[k] 𝔤}
    (hz : z ∈ nilpotentConePoints k H A) : tangentActionMatrix b z ^ Fintype.card ι = 0 := by
  have hinv (i : ℕ) : (genericTangentMatrix (H := H) b).charpoly.coeff i ∈
      adjointInvariantPolynomials k H := by
    refine mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint.mpr
      fun B _ _ g y ↦ ?_
    simp only [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, ← Matrix.charpoly_map]
    simp only [AlgHom.coe_toRingHom, map_lift_genericTangentMatrix,
      charpoly_tangentActionMatrix_endOfPoint]
  have hentry (p q : ι) : genericTangentMatrix (H := H) b p q ∈
      RingHom.ker ((SymmetricAlgebra.algebraMapInv :
        SymmetricAlgebra k (Module.Dual k 𝔤) →ₐ[k] k) : _ →+* k) := by
    rw [genericTangentMatrix, Matrix.map_apply, RingHom.mem_ker]
    exact SymmetricAlgebra.algebraMapInv_ι _
  apply Matrix.pow_eq_zero_of_charpoly_eq_X_pow
  rw [← map_lift_genericTangentMatrix, ← AlgHom.coe_toRingHom, Matrix.charpoly_map,
    ← (genericTangentMatrix (H := H) b).charpoly_natDegree_eq_dim]
  refine (Matrix.charpoly_monic _).map_eq_X_pow_of_map_coeff_eq_zero fun i hi ↦ ?_
  rw [Matrix.charpoly_natDegree_eq_dim] at hi
  exact mem_nilpotentConePoints.mp hz _ (hinv i)
    (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hi) (Matrix.coeff_charpoly_mem_ideal_pow hentry i))

end Nilpotent

/-- The left-invariant vector field of `z` acts on the basis `b` of a finite subcomodule `N` of `H`
through the matrix `tangentActionMatrix b z`. -/
private theorem leftInvariantDerivation_pow_one_tmul_basis {N : Subcomodule k H H} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k N) (z : A ⊗[k] 𝔤) (n : ℕ) (q : ι) :
    ((Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv
      (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z))).toLinearMap ^ n)
        (1 ⊗ₜ[k] (b q : H)) =
      ∑ p, (tangentActionMatrix (H := H) b z ^ n) p q • ((1 : A) ⊗ₜ[k] (b p : H)) := by
  set D := Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv
    (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z)) with hD
  have hb (q) : D (1 ⊗ₜ[k] (b q : H)) =
      ∑ p, tangentActionMatrix (H := H) b z p q • (1 ⊗ₜ[k] (b p : H)) := by
    have hcomul : Coalgebra.comul (R := k) (b q : H) =
        ∑ p, (b p : H) ⊗ₜ[k] Comodule.coefficientMatrix (C := H) b p q := by
      have h := LinearMap.congr_fun (Subcomodule.subtype N).map_coact (b q)
      simp only [LinearMap.comp_apply, Comodule.coact_basis_eq_sum_coefficientMatrix, map_sum,
        TensorProduct.map_tmul, LinearMap.id_apply, Comodule.Hom.coe_toLinearMap,
        Subcomodule.subtype_apply] at h
      -- The coaction of the regular comodule is the comultiplication.
      exact h.symm
    rw [hD, Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_tmul, hcomul, one_smul]
    simp only [tangentActionMatrix, map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, Matrix.map_apply,
      LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe]
  induction n generalizing q with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe, hb, map_sum]
    simp only [map_smul, ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pow_succ, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm]

/-- **Points of the nilpotent cone have locally nilpotent vector fields.** Let `z` be an `A`-valued
point of the nilpotent cone of an affine group `G = Spec H` over a field. The left-invariant vector
field of the tangent vector `z` of the base change `G_A` is locally nilpotent. The group is
arbitrary, and `A` can have nilpotent elements. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_mem_nilpotentConePoints
    {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A) (x : A ⊗[k] H) :
    ∃ n, (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv
      (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z)))^[n] x = 0 := by
  refine Derivation.exists_iterate_eq_zero_of_adjoin_eq_top _
    (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (R := k) (A := A) Set.univ
      (Algebra.adjoin_univ k H)) ?_ x
  rintro _ ⟨h, -, rfl⟩
  -- The element `h` belongs to a finite subcomodule, on which `z` acts by a nilpotent matrix.
  obtain ⟨N, hN, hh⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) h
  classical
  have : Module.Finite k N := hN
  have : Module.Free k N :=
    let : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
    Module.Free.of_divisionRing k N
  let b := Module.Free.chooseBasis k N
  have hsum : (1 : A) ⊗ₜ[k] h =
      ∑ q, algebraMap k A (b.repr ⟨h, hh⟩ q) • ((1 : A) ⊗ₜ[k] (b q : H)) := by
    have h' := congrArg (Subcomodule.subtype N) (b.sum_repr ⟨h, hh⟩)
    simp only [map_sum, map_smul, Subcomodule.subtype_apply] at h'
    simp only [algebraMap_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, h']
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex k N), ?_⟩
  rw [← Derivation.coeFn_coe, ← pow_apply_eq_iterate]
  refine (congrArg _ hsum).trans ?_
  simp only [map_sum, map_smul, leftInvariantDerivation_pow_one_tmul_basis,
    tangentActionMatrix_pow_card_eq_zero b hz, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    smul_zero]

section Exponential

variable [CharZero k]

/-- A tensor product over a field of characteristic zero is a `ℚ`-algebra. -/
private noncomputable abbrev ratAlgebraTensorProduct : Algebra ℚ (A ⊗[k] H) :=
  Algebra.compHom _ (algebraMap ℚ k)

/-- **The exponential on the nilpotent cone.** For an affine group `G = Spec H` over a field `k` of
characteristic zero and a commutative `k`-algebra `A`, the exponential sends an `A`-valued point `z`
of the nilpotent cone of the Lie algebra of `G` to a point of `G(A)`. -/
noncomputable def nilpotentConeExp (z : A ⊗[k] 𝔤) (hz : z ∈ nilpotentConePoints k H A) :
    WithConv (H →ₐ[k] A) :=
  letI := ratAlgebraTensorProduct (k := k) (H := H) (A := A)
  Bialgebra.expValuePoint (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z)
    (exists_iterate_leftInvariantDerivation_eq_zero_of_mem_nilpotentConePoints hz)

/-- The exponential on the nilpotent cone is the exponential of tangent vectors with values in
`A`. -/
theorem nilpotentConeExp_eq_expValuePoint [i : Algebra ℚ (A ⊗[k] H)] {z : A ⊗[k] 𝔤}
    (hz : z ∈ nilpotentConePoints k H A) :
    nilpotentConeExp z hz =
      Bialgebra.expValuePoint (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z)
        (exists_iterate_leftInvariantDerivation_eq_zero_of_mem_nilpotentConePoints hz) := by
  obtain rfl : i = ratAlgebraTensorProduct := Subsingleton.elim _ _
  rfl

/-- **The additive law on a line of the cone**: `exp ((a + b) z) = exp (a z) * exp (b z)`. -/
theorem nilpotentConeExp_add_smul {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A)
    (a b : A) :
    nilpotentConeExp ((a + b) • z) (smul_mem_nilpotentConePoints _ hz) =
      nilpotentConeExp (a • z) (smul_mem_nilpotentConePoints a hz) *
        nilpotentConeExp (b • z) (smul_mem_nilpotentConePoints b hz) := by
  let := ratAlgebraTensorProduct (k := k) (H := H) (A := A)
  simp only [nilpotentConeExp_eq_expValuePoint, map_smul]
  exact Bialgebra.expValuePoint_add_smul _ a b _ _ _

variable (k H A) in
/-- The exponential of the origin is the identity point. -/
@[simp]
theorem nilpotentConeExp_zero :
    nilpotentConeExp 0 (zero_mem_nilpotentConePoints k H A) = 1 := by
  let := ratAlgebraTensorProduct (k := k) (H := H) (A := A)
  simp only [nilpotentConeExp_eq_expValuePoint, map_zero, Bialgebra.expValuePoint_zero]

/-- **The exponential is injective on the nilpotent cone.** -/
@[simp]
theorem nilpotentConeExp_inj {z z' : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A)
    (hz' : z' ∈ nilpotentConePoints k H A) :
    nilpotentConeExp z hz = nilpotentConeExp z' hz' ↔ z = z' := by
  let := ratAlgebraTensorProduct (k := k) (H := H) (A := A)
  rw [nilpotentConeExp_eq_expValuePoint, nilpotentConeExp_eq_expValuePoint,
    Bialgebra.expValuePoint_inj, EmbeddingLike.apply_eq_iff_eq]

/-- **The exponential is equivariant for the adjoint action**: `exp (Ad g z) = g * exp z * g⁻¹`. -/
theorem nilpotentConeExp_endOfPoint {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A)
    (g : WithConv (H →ₐ[k] A)) :
    nilpotentConeExp (Comodule.endOfPoint 𝔤 g.ofConv z)
        ((AlgHom.endOfPoint_mem_nilpotentConePoints_iff _).mpr hz) =
      g * nilpotentConeExp z hz * g⁻¹ := by
  let := ratAlgebraTensorProduct (k := k) (H := H) (A := A)
  simp only [nilpotentConeExp_eq_expValuePoint,
    ← Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv]
  exact Bialgebra.expValuePoint_adDerivation _ g _

/-- **The exponential on the cone is natural in the coefficient algebra.** -/
theorem _root_.AlgHom.mapValue_nilpotentConeExp {B : Type*} [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A) :
    AlgHom.mapValue φ (nilpotentConeExp z hz) =
      nilpotentConeExp (φ.toLinearMap.rTensor 𝔤 z) (φ.rTensor_mem_nilpotentConePoints hz) := by
  let := ratAlgebraTensorProduct (k := k) (H := H) (A := A)
  let := ratAlgebraTensorProduct (k := k) (H := H) (A := B)
  simp only [nilpotentConeExp_eq_expValuePoint, ← Derivation.mapValue_tangentScalarExtensionEquiv]
  exact φ.mapValue_expValuePoint _ _

/-- **The exponential on the cone is natural in the group.** -/
theorem _root_.BialgHom.mapDomain_nilpotentConeExp {K : Type u} [CommRing K] [HopfAlgebra k K]
    [Module.Finite k (Bialgebra.CotangentSpace k K)] (f : K →ₐc[k] H)
    {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A) :
    BialgHom.mapDomain f (nilpotentConeExp z hz) =
      nilpotentConeExp ((Derivation.dualCotangentMap f).baseChange A z)
        (f.baseChange_dualCotangentMap_mem_nilpotentConePoints hz) := by
  let := ratAlgebraTensorProduct (k := k) (H := H) (A := A)
  let := ratAlgebraTensorProduct (k := k) (H := K) (A := A)
  simp only [nilpotentConeExp_eq_expValuePoint, LinearMap.baseChange_eq_lTensor,
    Derivation.tangentScalarExtensionEquiv_lTensor_dualCotangentMap]
  exact f.mapDomain_expValuePoint _ _

end Exponential

end TauCeti

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k} {Θ : Type*}
  [Group Θ] [Module.Finite k (Bialgebra.CotangentSpace k H)] {A : Type*} [CommRing A] [Algebra k A]

/-- **The exponential is equivariant for the semidirect product.** If `Θ` acts on the group `Spec H`
by automorphisms, then `exp (Ad x z) = x * exp z * x⁻¹` in the semidirect product of the `A`-points
by `Θ`. -/
theorem inl_nilpotentConeExp_semidirectAdjoint (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[k] A) ⋊[pointsAction ρ A] Θ)
    {z : A ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hz : z ∈ nilpotentConePoints k H A) :
    SemidirectProduct.inl (nilpotentConeExp (semidirectAdjoint ρ A x z)
        (mapsTo_semidirectAdjoint_nilpotentConePoints ρ x hz)) =
      x * SemidirectProduct.inl (nilpotentConeExp z hz) * x⁻¹ := by
  have hz' : (tangentAction ρ x.right).baseChange A z ∈ nilpotentConePoints k H A := by
    rw [tangentAction_apply]
    exact BialgHom.baseChange_dualCotangentMap_mem_nilpotentConePoints _ hz
  have hθ : nilpotentConeExp _ hz' = pointsAction ρ A x.right (nilpotentConeExp z hz) := by
    simp only [tangentAction_apply, pointsAction_apply, BialgHom.mapDomain_nilpotentConeExp]
  simp only [semidirectAdjoint_apply, nilpotentConeExp_endOfPoint hz' x.left, hθ]
  ext1 <;> simp [mul_assoc]

end TauCeti.CommHopfAlgCat
