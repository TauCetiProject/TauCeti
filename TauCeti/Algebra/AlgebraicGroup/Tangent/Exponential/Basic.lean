/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.RingTheory.Derivation.TaylorExp
import Mathlib.Algebra.Module.Rat

/-!
# Exponentials of locally nilpotent tangent vectors

Let `H` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid, which is
also a `ℚ`-algebra, and let `d` be a tangent vector at the identity. Suppose its left-invariant
vector field `D` is locally nilpotent; this is the situation of nilpotent tangent vectors of
unipotent groups in characteristic zero. Then the Taylor exponential `exp D = ∑ Dⁿ / n!` is an
algebra endomorphism of `H`, and composing it with the counit gives a rational point

```text
exp d = ε ∘ exp D : H →ₐ[R] R.
```

The invariance `Δ ∘ D = (id ⊗ D) ∘ Δ` shows that `exp D` is right translation by this point:
`exp D h = ∑ h₍₁₎ (exp d)(h₍₂₎)`. Thus the flow of the invariant vector field is the finite
Taylor series, and its value at the identity is the exponential of the tangent vector.
Consequently the product of two exponential points in the monoid of points is
`exp d * exp e = ε ∘ exp D ∘ exp E`, whether or not `d` and `e` commute.

## Main declarations

* `TauCeti.Bialgebra.hasUniqueDiv_of_algebra_rat`: every algebra over the base ring has no
  additive torsion, so polynomial identities over it can be checked at natural numbers.
* `TauCeti.Bialgebra.expPoint`: the exponential `ε ∘ exp D` of a tangent vector whose
  left-invariant derivation is locally nilpotent.
* `TauCeti.Bialgebra.expPoint_zero`: the exponential of the zero tangent vector is the identity
  point.
* `TauCeti.Bialgebra.expPoint_smul_apply_of_mul_self_eq_zero`: to first order the exponential is
  the identity, `exp (s • d) = ε + s d` when `s * s = 0`.
* `TauCeti.Bialgebra.taylorExp_leftInvariantDerivation_apply`: the Taylor exponential of the
  invariant vector field is right translation by the exponential point.
* `TauCeti.Bialgebra.toConv_expPoint_mul_toConv_expPoint`: the product of two exponential points
  is `ε ∘ exp D ∘ exp E`.
* `TauCeti.HopfAlgebra.rightTranslationAlgHom_toConv_expPoint`: for an affine group, right
  translation by an exponential point is the Taylor exponential of the invariant vector field.
* `TauCeti.HopfAlgebra.exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero`:
  exponential points are locally unipotent.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Encyclopaedia of
  Mathematical Sciences 136, Springer (2006), Chapter 1.
-/

public section

open TensorProduct LinearMap

namespace TauCeti.Bialgebra

/-- Every algebra `B` over the base ring `R` of a bialgebra `H` which is a `ℚ`-algebra has no
additive torsion: the counit `H → R` followed by the structure map `R → B` makes `B` a
`ℚ`-module. This applies to `R` itself and to polynomials over `R`, where it shows that a
polynomial vanishing at all natural numbers is zero
(`Polynomial.eq_zero_of_eval_natCast_eq_zero`). -/
theorem hasUniqueDiv_of_algebra_rat (R H B : Type*) [CommRing R] [CommRing H]
    [_root_.Bialgebra R H] [Algebra ℚ H] [Ring B] [Algebra R B] : HasUniqueDiv B := by
  let : Module ℚ B := Module.compHom B
    ((algebraMap R B).comp ((_root_.Bialgebra.counitAlgHom R H).toRingHom.comp (algebraMap ℚ H)))
  exact .of_module_rat B

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H]

variable [Algebra ℚ H]

/-- The **exponential of a tangent vector** `d` whose left-invariant derivation `D` is locally
nilpotent: the rational point `ε ∘ exp D`, where `exp D = ∑ Dⁿ / n!` is the Taylor exponential. -/
noncomputable def expPoint (d : Derivation R H (CounitAlgebra R H R))
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) : H →ₐ[R] R :=
  (_root_.Bialgebra.counitAlgHom R H).comp ((leftInvariantDerivation d).taylorExp hd)

/-- The exponential point is the counit of the Taylor exponential of the invariant vector
field. -/
theorem expPoint_apply (d : Derivation R H (CounitAlgebra R H R))
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) (h : H) :
    expPoint d hd h = Coalgebra.counit (R := R) ((leftInvariantDerivation d).taylorExp hd h) :=
  (rfl)

/-- The exponential point is the counit after the Taylor exponential of the invariant vector
field, as a composite of algebra homomorphisms. -/
theorem expPoint_def (d : Derivation R H (CounitAlgebra R H R))
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) :
    expPoint d hd =
      (_root_.Bialgebra.counitAlgHom R H).comp ((leftInvariantDerivation d).taylorExp hd) :=
  (rfl)

/-- The exponential of the zero tangent vector is the identity point, the counit. -/
@[simp]
theorem expPoint_zero (hd : ∀ h, ∃ n, (leftInvariantDerivation (0 : Derivation R H
      (CounitAlgebra R H R)))^[n] h = 0) :
    expPoint 0 hd = _root_.Bialgebra.counitAlgHom R H := by
  ext h
  rw [expPoint_apply, Derivation.taylorExp_apply_eq_sum _ hd (n := 1) (by simp)]
  simp

/-- **The exponential to first order.** For a scalar `s` with `s * s = 0`, the exponential of
`s • d` is the point `ε + s d`: the left-invariant derivation of `s • d` has square zero, so only
the first two terms of the Taylor exponential remain. -/
theorem expPoint_smul_apply_of_mul_self_eq_zero {s : R} (hs : s * s = 0)
    (d : Derivation R H (CounitAlgebra R H R))
    (hsd : ∀ h, ∃ n, (leftInvariantDerivation (s • d))^[n] h = 0) (h : H) :
    expPoint (s • d) hsd h =
      Coalgebra.counit (R := R) h + s * CounitAlgebra.algEquivSelf R H R (d h) := by
  have hsq : (leftInvariantDerivation (s • d))^[2] h = 0 := by
    rw [leftInvariantDerivation_smul, Function.iterate_succ, Function.iterate_one,
      Function.comp_apply, smul_apply, smul_apply, Derivation.map_smul, smul_smul, hs, zero_smul]
  rw [expPoint_apply, Derivation.taylorExp_apply_eq_sum _ hsd hsq]
  -- The simp set is explicit: the general simp set would erase the coefficient synonyms.
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id_eq, Function.iterate_one, map_add, counit_leftInvariantDerivation,
    smul_apply, map_smul, smul_eq_mul]

/-- **The Taylor exponential of an invariant vector field is right translation by the
exponential point**: `exp D h = ∑ h₍₁₎ (exp d)(h₍₂₎)`. -/
theorem taylorExp_leftInvariantDerivation_apply
    (d : Derivation R H (CounitAlgebra R H R))
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) (h : H) :
    (leftInvariantDerivation d).taylorExp hd h =
      tensorComponent (expPoint d hd).toLinearMap (Coalgebra.comul (R := R) h) := by
  classical
  -- The counit makes `R` a `ℚ`-algebra, which lets the rational Taylor coefficients pass through
  -- the counit.
  let : Algebra ℚ R :=
    ((_root_.Bialgebra.counitAlgHom R H).toRingHom.comp (algebraMap ℚ H)).toAlgebra
  set D := leftInvariantDerivation d
  let 𝓡 := Coalgebra.Repr.arbitrary R h
  -- A single truncation `N` computes the Taylor exponential of `h` and of every right
  -- comultiplication factor of `h`.
  choose m hm using hd
  let N := m h + ∑ i ∈ 𝓡.index, m (𝓡.right i)
  have hN : ∀ x, m x ≤ N → D^[N] x = 0 := fun x hx => by
    simpa [pow_apply_eq_iterate] using Module.End.pow_map_zero_of_le (f := D.toLinearMap) hx
      (by simpa [pow_apply_eq_iterate] using hm x)
  have hright : ∀ i ∈ 𝓡.index, D^[N] (𝓡.right i) = 0 := fun i hi =>
    hN _ (le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (m (𝓡.right j))) hi))
  have hexp : ∀ i ∈ 𝓡.index, expPoint d hd (𝓡.right i) =
      ∑ k ∈ Finset.range N,
        (k.factorial : ℚ)⁻¹ • Coalgebra.counit (R := R) (D^[k] (𝓡.right i)) := by
    intro i hi
    rw [expPoint_apply, D.taylorExp_apply_eq_sum hd (hright i hi), map_sum]
    simp only [map_rat_smul]
  calc D.taylorExp hd h
      = ∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • D^[k] h :=
        D.taylorExp_apply_eq_sum hd (hN h (Nat.le_add_right _ _))
    _ = ∑ k ∈ Finset.range N, ∑ i ∈ 𝓡.index,
          ((k.factorial : ℚ)⁻¹ • Coalgebra.counit (R := R) (D^[k] (𝓡.right i))) • 𝓡.left i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [iterate_leftInvariantDerivation_apply, ← 𝓡.eq, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tensorComponent_tmul, smul_assoc, LinearMap.comp_apply, FunLike.coe_pow_eq_iterate,
          Derivation.coeFn_coe]
    _ = ∑ i ∈ 𝓡.index, expPoint d hd (𝓡.right i) • 𝓡.left i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hexp i hi, Finset.sum_smul]
    _ = tensorComponent (expPoint d hd).toLinearMap (Coalgebra.comul (R := R) h) := by
        rw [← 𝓡.eq, map_sum]
        simp only [tensorComponent_tmul, AlgHom.toLinearMap_apply]

/-- **The product of two exponential points** is `ε ∘ exp D ∘ exp E`: the Taylor exponential of
the second invariant vector field followed by the first exponential point. The two tangent
vectors need not commute. -/
theorem toConv_expPoint_mul_toConv_expPoint {d e : Derivation R H (CounitAlgebra R H R)}
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)
    (he : ∀ h, ∃ n, (leftInvariantDerivation e)^[n] h = 0) :
    WithConv.toConv (expPoint d hd) * WithConv.toConv (expPoint e he) =
      WithConv.toConv ((expPoint d hd).comp ((leftInvariantDerivation e).taylorExp he)) := by
  apply WithConv.ext
  ext h
  rw [WithConv.ofConv_toConv, AlgHom.comp_apply, taylorExp_leftInvariantDerivation_apply,
    AlgHom.convMul_apply]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti.Bialgebra

namespace TauCeti.HopfAlgebra

open WithConv

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [Algebra ℚ H]
  (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0)

/-- **Right translation by an exponential point** is the Taylor exponential of the invariant
vector field. -/
theorem rightTranslationAlgHom_toConv_expPoint :
    rightTranslationAlgHom (toConv (Bialgebra.expPoint d hd)) =
      (Bialgebra.leftInvariantDerivation d).taylorExp hd :=
  AlgHom.ext fun x ↦ by
    rw [rightTranslationAlgHom_apply_eq_tensorComponent, ofConv_toConv,
      Bialgebra.taylorExp_leftInvariantDerivation_apply]

/-- **Exponential points are locally unipotent.** -/
theorem exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero (x : H) :
    ∃ n : ℕ, (((rightTranslationAlgHom (toConv (Bialgebra.expPoint d hd))).toLinearMap - 1) ^ n)
      x = 0 := by
  rw [rightTranslationAlgHom_toConv_expPoint]
  exact Derivation.exists_pow_taylorExp_sub_one_apply_eq_zero _ hd x

end TauCeti.HopfAlgebra
