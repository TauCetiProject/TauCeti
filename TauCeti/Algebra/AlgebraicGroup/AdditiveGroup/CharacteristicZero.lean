/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Distribution
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Convolution
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Homomorphisms from the additive group in characteristic zero

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H`, and let
`x : 𝔾ₐ → G` be a homomorphism. Write `γₙ ∘ x` for the functional on `H` which sends a function `a`
to the coefficient of degree `n` of `a ∘ x`. In the convolution algebra of `H` one has
`n! (γₙ ∘ x) = (γ₁ ∘ x) ^ n`, and `γ₁ ∘ x` is the differential of `x` at the unit tangent vector of
`𝔾ₐ`. So if the additive group of `R` has no torsion, then `x` is determined by this tangent vector,
and properties of `x` can be read off from it. This file does so for the action of a diagonalizable
group on `x`: if the tangent vector has weight `α`, then `t x(a) t⁻¹ = x(α(t) a)`.

Over a field of characteristic zero, a nontrivial homomorphism `x : 𝔾ₐ → G` is a closed immersion.
Indeed, let `f = a ∘ x` be a nonconstant polynomial, of degree `d + 1`. The functions `a' ∘ x` are
stable under the divided derivatives, and the divided derivative of `f` of order `d` is a
polynomial of degree one.

Both statements fail in characteristic `p`: the Frobenius endomorphism of `𝔾ₐ` is nontrivial with
differential zero, and its kernel is not trivial.

## Main results

* `BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one`: a homomorphism `𝔾ₐ → G` is
  determined by its tangent vector, over a base ring without additive torsion.
* `BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace`: a diagonalizable group acts on
  `x : 𝔾ₐ → G` through the character `α` exactly when the tangent vector of `x` has weight `α`.
* `BialgHom.surjective_of_ne_unitBialgHom_comp_counitBialgHom`: a nontrivial homomorphism
  `𝔾ₐ → G` is a closed immersion, over a field of characteristic zero.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.7.8 (the distributions of
  `𝔾ₐ`).
* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
-/

public section

open SymmetricAlgebra TauCeti TauCeti.AdditiveGroup WithConv

namespace BialgHom

section Semiring

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- **The coefficients of a homomorphism `x : 𝔾ₐ → G` are divided powers of its linear
coefficient**: `n! (γₙ ∘ x) = (γ₁ ∘ x) ^ n` in the convolution algebra of the coordinate ring of
`G`. -/
theorem factorial_smul_convPrecomp_coeff (x : H →ₐc[R] SymmetricAlgebra R R) (n : ℕ) :
    n.factorial • x.toCoalgHom.convPrecomp (toConv (coeff R n)) =
      x.toCoalgHom.convPrecomp (toConv (coeff R 1)) ^ n := by
  rw [← map_pow, toConv_coeff_one_pow, map_nsmul]

/-- **The functions on `𝔾ₐ` that extend to `G` are stable under divided derivatives**: for a
homomorphism `x : 𝔾ₐ → G` and a function `a` on `G`, the divided derivative of order `d` of the
polynomial `a ∘ x` is again of the form `b ∘ x`. -/
theorem exists_coeff_eq_choose_smul (x : H →ₐc[R] SymmetricAlgebra R R) (a : H) (d : ℕ) :
    ∃ b : H, ∀ m, coeff R m (x b) = (m + d).choose m • coeff R (m + d) (x a) := by
  refine ⟨TensorProduct.rid R H ((coeff R d ∘ₗ x.toCoalgHom.toLinearMap).lTensor H
    (Coalgebra.comul (R := R) a)), fun m ↦ ?_⟩
  have h := congrArg (fun z ↦ (x.toCoalgHom.convPrecomp z).ofConv a)
    (toConv_coeff_mul_toConv_coeff R m d)
  simp only [map_mul, map_nsmul, ofConv_smul, LinearMap.smul_apply] at h
  refine .trans ?_ h
  rw [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := R) a with
  | add c d hc hd => simp only [map_add, hc, hd]
  | tmul c d => simp [mul_comm]

/-- A homomorphism `𝔾ₐ → G` is determined by its linear coefficient, if the additive group of the
base ring has no torsion. -/
theorem eq_iff_forall_coeff_one_eq [HasUniqueDiv R] {x y : H →ₐc[R] SymmetricAlgebra R R} :
    x = y ↔ ∀ a, coeff R 1 (x a) = coeff R 1 (y a) := by
  refine ⟨fun h a ↦ h ▸ rfl, fun h ↦ BialgHom.ext fun a ↦ (monomialBasis R).ext_elem fun n ↦ ?_⟩
  have h₁ : x.toCoalgHom.convPrecomp (toConv (coeff R 1)) =
      y.toCoalgHom.convPrecomp (toConv (coeff R 1)) := by
    ext a
    exact h a
  have h₂ := x.factorial_smul_convPrecomp_coeff n
  rw [h₁, ← y.factorial_smul_convPrecomp_coeff n] at h₂
  have h₃ := congrArg (fun z ↦ z.ofConv a) h₂
  simp only [ofConv_smul, LinearMap.smul_apply] at h₃
  simpa [coeff_eq_coord] using nsmul_right_injective n.factorial_ne_zero h₃

end Semiring

section Tangent

variable {R H : Type*} [CommRing R] [HasUniqueDiv R] [CommRing H]

/-- **A homomorphism from `𝔾ₐ` is determined by its tangent vector**, the image of the unit tangent
vector of `𝔾ₐ`, if the additive group of the base ring has no torsion. -/
theorem eq_iff_derivationComp_gaTangentLinearEquiv_symm_one [Bialgebra R H]
    {x y : H →ₐc[R] SymmetricAlgebra R R} :
    x = y ↔ derivationComp (B := R) x (gaTangentLinearEquiv.symm 1) =
      derivationComp (B := R) y (gaTangentLinearEquiv.symm 1) := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ eq_iff_forall_coeff_one_eq.mpr fun a ↦ ?_⟩
  rw [← cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap, h,
    cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap]

/-- **The weight of a homomorphism from `𝔾ₐ` is the weight of its tangent vector**, if the additive
group of the base ring has no torsion. Let `D(X) → G` be a homomorphism from a diagonalizable
group. Then `t x(a) t⁻¹ = x(α(t) a)` for the points `t` of `D(X)` and `a` of `𝔾ₐ` exactly when the
image of the unit tangent vector of `𝔾ₐ` under the differential of `x` has weight `α`. -/
theorem hasConjugationWeight_iff_mem_adjointWeightSpace {X : Type*} [HopfAlgebra R H] [CommGroup X]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X} :
    x.HasConjugationWeight π α ↔ Derivation.cotangentLinearEquiv.symm
      (derivationComp (B := R) x (gaTangentLinearEquiv.symm 1)) ∈
        Derivation.adjointWeightSpace π α := by
  set D := Derivation.cotangentLinearEquiv.symm
    (derivationComp (B := R) x (gaTangentLinearEquiv.symm 1))
  have hD : toConv (D ∘ₗ Bialgebra.cotangentMap R H) =
      x.toCoalgHom.convPrecomp (toConv (coeff R 1)) := by
    ext a
    exact cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap x a
  refine ⟨fun h ↦ pow_one α ▸ h.mem_adjointWeightSpace_pow
    (cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap x), fun h ↦ ?_⟩
  rw [π.mem_adjointWeightSpace_iff_forall_convPrecomp, hD] at h
  -- Iterate the commutation relation of `γ₁ ∘ x`, and divide by `n!`.
  have hpow (n : ℕ) (φ : MonoidAlgebra R X →ₗ[R] R) :
      π.toCoalgHom.convPrecomp (toConv φ) * x.toCoalgHom.convPrecomp (toConv (coeff R 1)) ^ n =
        x.toCoalgHom.convPrecomp (toConv (coeff R 1)) ^ n * π.toCoalgHom.convPrecomp
          (toConv (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R)))) := by
    induction n generalizing φ with
    | zero => simp [← MonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc, LinearMap.comp_assoc,
        ← LinearMap.mulLeft_mul, MonoidAlgebra.single_mul_single, one_mul, ← pow_succ', ← pow_succ']
  refine hasConjugationWeight_iff_forall_convPrecomp_coeff.mpr fun φ n ↦ ?_
  have hn := hpow n φ
  rw [← factorial_smul_convPrecomp_coeff, mul_smul_comm, smul_mul_assoc] at hn
  refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
  have ha := congrArg (fun z ↦ z.ofConv a) hn
  simp only [ofConv_smul, LinearMap.smul_apply] at ha
  exact nsmul_right_injective n.factorial_ne_zero ha

end Tangent

section Field

variable {k H : Type*} [Field k] [CharZero k]

/-- If some function on `G` restricts to a nonconstant polynomial along a homomorphism
`x : 𝔾ₐ → G`, then `x` is a closed immersion, over a field of characteristic zero. -/
theorem surjective_of_coeff_ne_zero [Semiring H] [Bialgebra k H]
    (x : H →ₐc[k] SymmetricAlgebra k k) {n : ℕ} (hn : n ≠ 0) {a : H} (ha : coeff k n (x a) ≠ 0) :
    Function.Surjective x := by
  classical
  -- The degree `d ≥ 1` of the polynomial `a ∘ x`.
  let S := ((monomialBasis k).repr (x a)).support
  have hS (m : ℕ) : m ∈ S ↔ coeff k m (x a) ≠ 0 := by
    simp [S, coeff_eq_coord]
  have hne : S.Nonempty := ⟨n, (hS n).mpr ha⟩
  obtain ⟨d, hd⟩ : ∃ d, S.max' hne = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by have := S.le_max' n ((hS n).mpr ha); lia)
  have hc : coeff k (d + 1) (x a) ≠ 0 := (hS _).mp (hd ▸ S.max'_mem hne)
  have hlt (m : ℕ) (hm : d + 1 < m) : coeff k m (x a) = 0 := by
    by_contra h
    have := S.le_max' m ((hS m).mpr h)
    lia
  -- The `d`-th divided derivative of `a ∘ x` is linear, and it is the restriction of a translate.
  obtain ⟨b, hb⟩ := x.exists_coeff_eq_choose_smul a d
  have h₁ : coeff k 1 (x b) ≠ 0 := by
    rw [hb, add_comm 1 d, add_comm d 1, Nat.choose_one_right, add_comm 1 d, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr d.succ_ne_zero) hc
  have hx : x b - algebraMap k _ (coeff k 0 (x b)) = coeff k 1 (x b) • ι k k 1 := by
    rw [sub_eq_iff_eq_add']
    refine (monomialBasis k).ext_elem fun m ↦ ?_
    have h0 : coeff k m (1 : SymmetricAlgebra k k) = if 0 = m then 1 else 0 := by
      rw [← pow_zero (ι k k 1), coeff_pow]
    have h1 : coeff k m (ι k k 1) = if 1 = m then 1 else 0 := by
      rw [← pow_one (ι k k 1), coeff_pow]
    rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, ← coeff_eq_coord, map_add,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h0, h1]
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 => simp [hb, hlt (m + 2 + d) (by lia)]
  have hι : ι k k 1 ∈ x.toAlgHom.range := by
    have h : coeff k 1 (x b) • ι k k 1 ∈ x.toAlgHom.range :=
      hx ▸ sub_mem ⟨b, rfl⟩ (algebraMap_mem _ _)
    simpa [h₁] using Subalgebra.smul_mem _ h (coeff k 1 (x b))⁻¹
  have h : x.toAlgHom.range = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_ι, Algebra.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    simpa [← map_smul] using Subalgebra.smul_mem _ hι c
  exact (AlgHom.range_eq_top _).mp h

/-- **A nontrivial homomorphism from `𝔾ₐ` is a closed immersion** over a field of characteristic
zero. -/
theorem surjective_of_ne_unitBialgHom_comp_counitBialgHom [Ring H] [Bialgebra k H]
    {x : H →ₐc[k] SymmetricAlgebra k k}
    (hx : x ≠ (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)) :
    Function.Surjective x := by
  simp only [ne_eq, eq_unitBialgHom_comp_counitBialgHom_iff_coeff_eq_zero, not_forall] at hx
  obtain ⟨n, hn, a, ha⟩ := hx
  exact x.surjective_of_coeff_ne_zero hn ha

/-- A homomorphism from `𝔾ₐ` with a nonzero tangent vector is a closed immersion over a field of
characteristic zero. -/
theorem surjective_of_derivationComp_ne_zero [CommRing H] [Bialgebra k H]
    {x : H →ₐc[k] SymmetricAlgebra k k}
    (hx : derivationComp (B := k) x (gaTangentLinearEquiv.symm 1) ≠ 0) :
    Function.Surjective x := by
  refine surjective_of_ne_unitBialgHom_comp_counitBialgHom fun h ↦ hx ?_
  rw [h, derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_apply]

end Field

end BialgHom
