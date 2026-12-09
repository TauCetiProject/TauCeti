/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# Polynomial exponentials commute with base change

Let `H` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid `G`, and let
`S` be a commutative `R`-algebra. A tangent vector `d` of `G` at the identity extends
`S`-linearly to the tangent vector
`tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)` of the base change
`G_S = Spec (S ⊗[R] H)`, which sends `s ⊗ h` to `s * d h`.

The left-invariant vector field of the extended tangent vector is the scalar extension
`s ⊗ h ↦ s ⊗ D h` of the left-invariant vector field `D` of `d`. Hence local nilpotence of `D`
passes to the base change, and it is reflected whenever `h ↦ 1 ⊗ h` is injective, in particular
along every extension of fields. When `D` is locally nilpotent and `H` is a `ℚ`-algebra, the
polynomial exponential curve of the extended tangent vector is the base change of the
exponential curve of `d`: its coordinate map sends `s ⊗ h` to `s` times the image of the
polynomial `exp (t d) (h)`, and its points in an `S`-algebra are the base changes of the points
of the exponential curve of `d`.

## Main declarations

* `TauCeti.Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_tmul`: the
  left-invariant vector field of the extended tangent vector is the scalar extension of that of
  `d`.
* `exists_iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_eq_zero_iff` in
  `TauCeti.Bialgebra`: local nilpotence of the invariant vector field is preserved and reflected
  by base change, when `h ↦ 1 ⊗ h` is injective.
* `TauCeti.Bialgebra.expPointPolynomial_tangentBaseChangeLieEquiv_mapValue_tmul`: the coordinate
  map of the exponential curve of the extended tangent vector.
* `TauCeti.Bialgebra.expPointAt_tangentBaseChangeLieEquiv_mapValue`: the exponential curve of the
  extended tangent vector is the base change of the exponential curve, in every `S`-algebra.
* `TauCeti.Bialgebra.toConv_expPoint_tangentBaseChangeLieEquiv_mapValue`: the exponential of the
  extended tangent vector is the base change of the exponential point.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Encyclopaedia of
  Mathematical Sciences 136, Springer (2006), Chapter 1.
-/

public section

open TensorProduct Polynomial

namespace TauCeti.Bialgebra

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H]
  [_root_.Bialgebra R H]

section InvariantDerivation

variable (d : Derivation R H (CounitAlgebra R H R))

/-- **The invariant vector field of a base-changed tangent vector is the scalar extension of the
invariant vector field**: if `D` is the left-invariant derivation of `d`, the left-invariant
derivation of the `S`-linear extension of `d` to `S ⊗[R] H` sends `s ⊗ h` to `s ⊗ D h`. -/
@[simp]
theorem leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_tmul (s : S) (h : H) :
    leftInvariantDerivation
        (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) (s ⊗ₜ[R] h) =
      s ⊗ₜ[R] leftInvariantDerivation d h := by
  rw [leftInvariantDerivation_apply, leftInvariantDerivation_apply]
  simp only [TensorProduct.comul_tmul, CommSemiring.comul_apply]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul x y =>
    -- The simp set is explicit: the general simp set would erase the coefficient synonyms.
    simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul, LinearMap.tensorComponent_tmul,
      LinearMap.comp_apply, Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply,
      tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply, Derivation.mapValue_apply,
      CounitAlgebra.algEquivSelf_map, Algebra.ofId_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, TensorProduct.tmul_smul]
    rw [Algebra.smul_def, mul_comm]

/-- The iterates of the invariant vector field of a base-changed tangent vector are the scalar
extensions of the iterates of the invariant vector field. -/
@[simp]
theorem iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_tmul (n : ℕ) (s : S)
    (h : H) :
    (leftInvariantDerivation
        (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)))^[n] (s ⊗ₜ[R] h) =
      s ⊗ₜ[R] (leftInvariantDerivation d)^[n] h := by
  induction n generalizing h with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_tmul, ih]

variable {d}

/-- Local nilpotence of the invariant vector field of a tangent vector passes to every base
change. -/
theorem exists_iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_eq_zero
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) (x : S ⊗[R] H) :
    ∃ n, (leftInvariantDerivation
      (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)))^[n] x = 0 := by
  refine Derivation.exists_iterate_eq_zero_of_adjoin_eq_top
    ((leftInvariantDerivation (tangentBaseChangeLieEquiv
      (Derivation.mapValue (Algebra.ofId R S) d))).restrictScalars R)
    (Algebra.TensorProduct.adjoin_tmul_eq_top R S H) ?_ x
  rintro _ ⟨s, h, rfl⟩
  obtain ⟨n, hn⟩ := hd h
  exact ⟨n, by
    rw [Derivation.coe_restrictScalars,
      iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_tmul, hn, tmul_zero]⟩

variable (d) in
/-- **Local nilpotence of the invariant vector field is invariant under base change** along which
`h ↦ 1 ⊗ h` is injective: for instance when `S` is faithfully flat over `R`, or when `H` is flat
over `R` and `R → S` is injective, so along every extension of fields. -/
theorem exists_iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_eq_zero_iff
    (hinj : Function.Injective (TensorProduct.mk R S H 1)) :
    (∀ x : S ⊗[R] H, ∃ n, (leftInvariantDerivation
        (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)))^[n] x = 0) ↔
      ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0 := by
  refine ⟨fun hd h ↦ ?_,
    exists_iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_eq_zero⟩
  obtain ⟨n, hn⟩ := hd (1 ⊗ₜ[R] h)
  rw [iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_tmul] at hn
  exact ⟨n, hinj (by simpa using hn)⟩

end InvariantDerivation

section Exponential

variable [Algebra ℚ H] [Algebra ℚ (S ⊗[R] H)]
variable (d : Derivation R H (CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)
  (hdS : ∀ x : S ⊗[R] H, ∃ n, (leftInvariantDerivation
    (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)))^[n] x = 0)

/-- **The polynomial exponential curve commutes with base change**: the coordinate map of the
exponential curve of the `S`-linear extension of `d` sends `s ⊗ h` to `s` times the image in
`S[X]` of the polynomial `exp (t d) (h)`. -/
theorem expPointPolynomial_tangentBaseChangeLieEquiv_mapValue_tmul (s : S) (h : H) :
    expPointPolynomial (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS
        (s ⊗ₜ[R] h) =
      C s * (expPointPolynomial d hd h).map (algebraMap R S) := by
  ext n
  -- Rational scalars pass through `s ⊗ₜ ·`, whichever `ℚ`-algebra structure `S ⊗[R] H` carries.
  have hsmul : (n.factorial : ℚ)⁻¹ • s ⊗ₜ[R] (leftInvariantDerivation d)^[n] h =
      s ⊗ₜ[R] ((n.factorial : ℚ)⁻¹ • (leftInvariantDerivation d)^[n] h) :=
    (map_rat_smul (TensorProduct.mk R S H s) _ _).symm
  rw [coeff_expPointPolynomial, coeff_C_mul, coeff_map, coeff_expPointPolynomial,
    iterate_leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue_tmul, hsmul,
    TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def, mul_comm]

/-- **The exponential curve of a base-changed tangent vector is the base change of the
exponential curve**, at every parameter `t` in every commutative `S`-algebra `B`: the point
`exp (t d_S)` of `S ⊗[R] H` is the point `s ⊗ h ↦ s • exp (t d) (h)`. -/
theorem expPointAt_tangentBaseChangeLieEquiv_mapValue {B : Type*} [CommRing B] [Algebra S B]
    [Algebra R B] [IsScalarTower R S B] (t : B) :
    expPointAt (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS t =
      AlgHom.baseChangePointsMulEquiv (expPointAt d hd t) := by
  rw [← MulEquiv.symm_apply_eq]
  apply WithConv.ext
  ext h
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, expPointAt_apply, expPointAt_apply,
    expPointPolynomial_tangentBaseChangeLieEquiv_mapValue_tmul d hd hdS, C_1, one_mul,
    aeval_map_algebraMap]

/-- **The exponential point commutes with base change**: the exponential of the `S`-linear
extension of `d` is the base change `s ⊗ h ↦ s * exp d (h)` of the exponential point of `d`. -/
theorem toConv_expPoint_tangentBaseChangeLieEquiv_mapValue :
    WithConv.toConv
        (expPoint (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS) =
      AlgHom.pointsBaseChange S (WithConv.toConv (expPoint d hd)) := by
  rw [← expPointAt_one, ← expPointAt_one,
    expPointAt_tangentBaseChangeLieEquiv_mapValue d hd hdS (1 : S), AlgHom.pointsBaseChange_def,
    MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, mapValue_expPointAt,
    map_one]

/-- The exponential of a base-changed tangent vector sends `s ⊗ h` to `s * exp d (h)`. -/
theorem expPoint_tangentBaseChangeLieEquiv_mapValue_tmul (s : S) (h : H) :
    expPoint (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS
        (s ⊗ₜ[R] h) =
      s * algebraMap R S (expPoint d hd h) := by
  rw [← AlgHom.pointsBaseChange_apply_tmul (K := S) (WithConv.toConv (expPoint d hd)) s h,
    ← toConv_expPoint_tangentBaseChangeLieEquiv_mapValue d hd hdS]

/-- The exponential one-parameter subgroup of a base-changed tangent vector is the exponential
one-parameter subgroup of the tangent vector followed by base change of points, on every
commutative `S`-algebra. -/
theorem expPointHom_tangentBaseChangeLieEquiv_mapValue (B : Type*) [CommRing B] [Algebra S B]
    [Algebra R B] [IsScalarTower R S B] :
    expPointHom (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS B =
      (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := B)).toMonoidHom.comp
        (expPointHom d hd B) := by
  refine MonoidHom.ext fun t ↦ ?_
  rw [MonoidHom.comp_apply, expPointHom_apply, expPointHom_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, expPointAt_tangentBaseChangeLieEquiv_mapValue d hd hdS]

end Exponential

end TauCeti.Bialgebra
