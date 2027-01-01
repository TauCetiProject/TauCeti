/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.HallLittlewood
import TauCeti.Algebra.BigOperators.Finset.Pairs.Perm
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.HeckeFunction
import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Macdonald.Average
import TauCeti.RingTheory.MvPolynomial.Symmetric.HallLittlewood.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.HallLittlewood.Triangular

/-!
# Macdonald's formula for the spherical functions of `GL_n`

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` and a residue field
with `q` elements. The constant terms of the indicator function of a double coset
`GL_n(R) ϖ ^ λ GL_n(R)` are the coefficients of its unnormalized Satake transform
(`HeckeRing.GLn.constantTerm`): at `a : Fin n → ℤ` the constant term is the number of cosets `u` in
`N(K) ⧸ N(R)` with `ϖ ^ a * u ∈ GL_n(R) ϖ ^ λ GL_n(R)`, where `N` is the group of upper
unitriangular matrices. Macdonald's formula computes them: for a decreasing `λ` in `ℕ ^ n` they are,
up to an explicit power of `q`, the coefficients of the Hall–Littlewood polynomial `P_λ(x; q⁻¹)`
(`TauCeti.hallLittlewood`). The formula holds over every commutative ring in which `q` is
invertible.

## Main results

* `HeckeRing.GLn.constantTerm_indicatorDoubleCoset_eq_zpow_mul_coeff_hallLittlewood`: Macdonald's
  formula for the constant terms.
* `HeckeRing.GLn.zpow_mul_constantTerm_indicatorDoubleCoset_add_const_of_sq`: the formula
  `S(1_λ) = q ^ (⟨λ, 2ρ⟩ / 2) P_λ(x; q⁻¹)` for the normalized Satake transform, over a ring with a
  square root of `q`, and for all decreasing integral vectors `λ`.

## Proof

Let `t = q⁻¹`, let `x` be the vector of the variables in the field `ℚ(x₀, …, x_{n-1})`, let `R_a(x)`
be the alternating sum `TauCeti.hallLittlewoodAlternant`, and let `Ψ` be the function on `GL_n(K)`,
left invariant under `N(K)` and right invariant under `GL_n(R)`, with the values
`t ^ (∑_{i < j} a_i) R_a(x)` at `ϖ ^ a`. These values satisfy the rank one relations, so the average
of `Ψ` over `GL_n(R) ϖ ^ λ GL_n(R)` is `Ψ (ϖ ^ λ)`. On the other hand, by the Iwasawa decomposition
the sum of `Ψ` over this double coset is the sum over `a` of the constant terms times `Ψ (ϖ ^ a)`.
The constant terms multiplied by `t ^ (∑_{i < j} a_i)` are the coefficients of a symmetric
polynomial `P`, so this sum is `P(x) R_0(x)`. Since `R_λ` and `R_0` are nonzero scalar multiples of
the Vandermonde alternant times `P_λ(x; t)` and times `P_0 = 1`, it follows that `P` is a scalar
multiple of `P_λ(x; t)`. Finally, both the coefficient of `P_λ` and the constant term at the
increasing rearrangement of `λ` are `1`.

## References

* I. G. Macdonald, *Spherical functions on a group of `p`-adic type*, Publications of the Ramanujan
  Institute 2, 1971.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter V, §3.
* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. 40 (1980), 387–406.
-/

public section

open Matrix TauCeti IsLocalRing Finset Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace HeckeRing.GLn

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {n : ℕ} {ϖ : R} {π : Kˣ}

section Iwasawa

variable {m A : Type*} [Fintype m] [LinearOrder m]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The coset of `u * ϖ ^ a * κ`, for `u` upper unitriangular and `κ` in `GL_m(R)`, is the one of
`ϖ ^ a * v` for a representative `v` of a coset in `N(K) ⧸ N(R)`. -/
private theorem exists_mk_diagonal_zpow_mul_out_eq (π : Kˣ) (a : m → ℤ) {u κ : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K) (hκ : κ ∈ integralGL R K m) :
    ∃ v : upperUnitriangularGroup m K ⧸ (integralGL R K m).subgroupOf (upperUnitriangularGroup m K),
      (QuotientGroup.mk (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (v.out : GL m K)) :
        GL m K ⧸ integralGL R K m) =
      QuotientGroup.mk (u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * κ) := by
  have hu' := (Subgroup.mem_normalizer_iff''.1
    (UpperUnitriangularGroup.diagGL_mem_normalizer fun i ↦ π ^ a i) u).1 hu
  obtain ⟨κ', hκ'⟩ := QuotientGroup.mk_out_eq_mul ((integralGL R K m).subgroupOf
    (upperUnitriangularGroup m K)) ⟨_, hu'⟩
  refine ⟨QuotientGroup.mk ⟨_, hu'⟩, ?_⟩
  rw [hκ', Subgroup.coe_mul, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hκ,
    QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_subgroupOf.1 κ'.property)]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The Iwasawa decomposition on cosets: the left cosets of `GL_m(R)` are represented exactly once
by the products `ϖ ^ a * u`, with `u` in a set of representatives of `N(K) ⧸ N(R)`. -/
private theorem bijective_mk_diagonal_zpow_mul_out (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    Function.Bijective fun p : (m → ℤ) × upperUnitriangularGroup m K ⧸
        (integralGL R K m).subgroupOf (upperUnitriangularGroup m K) ↦
      (QuotientGroup.mk (GeneralLinearGroup.diagonal (fun i ↦ π ^ p.1 i) * (p.2.out : GL m K)) :
        GL m K ⧸ integralGL R K m) := by
  refine ⟨fun ⟨a, u⟩ ⟨b, v⟩ h ↦ ?_, fun x ↦ QuotientGroup.induction_on x fun g ↦ ?_⟩
  · replace h := QuotientGroup.eq.1 h
    obtain rfl := eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL hϖ.not_isUnit hπ u.out.property
      v.out.property h
    exact Prod.ext rfl (QuotientGroup.eq_of_out_inv_mul_out_mem (by simpa [mul_assoc] using h))
  · obtain ⟨u, hu, a, κ, hκ, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ g
    obtain ⟨v, hv⟩ := exists_mk_diagonal_zpow_mul_out_eq π a hu hκ
    exact ⟨(a, v), hv⟩

/-- For every function `F` on exponent vectors there is a function on `GL_m(K)`, left invariant
under the upper unitriangular matrices and right invariant under `GL_m(R)`, whose value at `ϖ ^ a`
is `F a`. -/
private theorem exists_forall_apply_diagonal_zpow_eq {V : Type*} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (F : (m → ℤ) → V) : ∃ Ψ : GL m K → V,
      (∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g) ∧
      (∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) ∧
      ∀ a, Ψ (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) = F a := by
  let e := Equiv.ofBijective _ (bijective_mk_diagonal_zpow_mul_out (m := m) hϖ hπ)
  have he (a : m → ℤ) {u κ : GL m K} (hu : u ∈ upperUnitriangularGroup m K)
      (hκ : κ ∈ integralGL R K m) : (e.symm (QuotientGroup.mk
        (u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * κ))).1 = a := by
    obtain ⟨v, hv⟩ := exists_mk_diagonal_zpow_mul_out_eq π a hu hκ
    exact (congrArg (fun x ↦ (e.symm x).1) hv.symm).trans
      (congrArg Prod.fst (e.symm_apply_apply (a, v)))
  refine ⟨fun g ↦ F (e.symm (QuotientGroup.mk g)).1, fun v hv g ↦ ?_, fun g κ hκ ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨u, hu, a, κ, hκ, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ g
    dsimp only
    rw [← mul_assoc, ← mul_assoc, he a (mul_mem hv hu) hκ, he a hu hκ]
  · dsimp only
    rw [QuotientGroup.mk_mul_of_mem _ hκ]
  · simpa using congrArg F (he a (one_mem _) (one_mem _))

/-- Let `f` be a spherical function, and let `Ψ` be left invariant under the upper unitriangular
matrices and right invariant under `GL_m(R)`. The sum of `f * Ψ` over `GL_m(K) ⧸ GL_m(R)` is the sum
over `a` of the constant term of `f` at `a` times `Ψ (ϖ ^ a)`. -/
private theorem finsum_apply_out_mul_eq_finsum_constantTerm_mul [CommSemiring A]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) {Ψ : GL m K → A}
    (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) :
    ∑ᶠ x : GL m K ⧸ integralGL R K m, f x.out * Ψ x.out =
      ∑ᶠ a : m → ℤ, constantTerm π f a * Ψ (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) := by
  have hbij := bijective_mk_diagonal_zpow_mul_out (m := m) hϖ hπ
  have hfin : (Function.support fun x : GL m K ⧸ integralGL R K m ↦ f x.out * Ψ x.out).Finite :=
    f.isHeckeFunction.finite_support.subset fun x hx ↦ left_ne_zero_of_mul hx
  rw [← finsum_comp _ hbij, finsum_curry _ (hfin.preimage hbij.injective.injOn)]
  refine finsum_congr fun a ↦ ?_
  rw [constantTerm_apply, finsum_mul' _ _ (f.finite_support_apply_mul_out _ _)]
  refine finsum_congr fun u ↦ ?_
  have hu := (Subgroup.mem_normalizer_iff.1
    (UpperUnitriangularGroup.diagGL_mem_normalizer fun i ↦ π ^ a i) _).1 u.out.property
  dsimp only
  rw [QuotientGroup.apply_out_mk (fun g _ hk ↦ f.isHeckeFunction.mul_right g hk),
    QuotientGroup.apply_out_mk hK, ← hN _ hu (GeneralLinearGroup.diagonal _), inv_mul_cancel_right]

end Iwasawa

/-- The exponent `∑_{i < j} a_i` of the twist. -/
private abbrev pairSum (a : Fin n → ℤ) : ℤ := ∑ p : Fin n × Fin n with p.1 < p.2, a p.1

section Rat

variable {lam : Fin n → ℤ} [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ lam i) •
  integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))]

variable (R π lam) in
/-- The constant terms of the indicator function of `GL_n(R) ϖ ^ λ GL_n(R)`, as natural numbers. -/
private noncomputable def constantTermNat (a : Fin n → ℤ) : ℕ :=
  constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) ℕ
    (GeneralLinearGroup.diagonal fun i ↦ π ^ lam i)) a

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem natCast_constantTermNat {A : Type*} [CommSemiring A] (a : Fin n → ℤ) :
    (constantTermNat R π lam a : A) =
      constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
        (GeneralLinearGroup.diagonal fun i ↦ π ^ lam i)) a :=
  map_constantTerm_indicatorDoubleCoset (Nat.castRingHom A) π _ a

/-- The function with values `t ^ (∑_{i < j} a_i) R_a(x)` at the matrices `ϖ ^ a`, where `R_a` is
the alternating sum of Hall–Littlewood theory, has a multiple of its value at `ϖ ^ λ` as its sum
over `GL_n(R) ϖ ^ λ GL_n(R)`. In terms of constant terms, this is the following identity. -/
private theorem exists_finsum_constantTermNat_mul_eq [Finite (ResidueField R)] {L : Type*} [Field L]
    [Algebra ℚ L] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hlam : Antitone lam) {t : ℚ} (ht : t = (Nat.card (ResidueField R) : ℚ)⁻¹) {x : Fin n → L}
    (hx : ∀ i, x i ≠ 0) : ∃ c : ℕ,
      ∑ᶠ a, (constantTermNat R π lam a : L) *
          (algebraMap ℚ L t ^ pairSum a * hallLittlewoodAlternant t x a) =
        c • (algebraMap ℚ L t ^ pairSum lam * hallLittlewoodAlternant t x lam) := by
  have : CharZero L := Algebra.charZero_of_charZero ℚ L
  obtain ⟨Ψ, hN, hK, hΨ⟩ := exists_forall_apply_diagonal_zpow_eq (m := Fin n) hϖ hπ
    fun a ↦ algebraMap ℚ L t ^ pairSum a * hallLittlewoodAlternant t x a
  have ht' : algebraMap ℚ L t = (Nat.card (ResidueField R) : L)⁻¹ := by simp [ht]
  set f := indicatorDoubleCoset (integralGL R K (Fin n)) L
    (GeneralLinearGroup.diagonal fun i ↦ π ^ lam i) with hf
  let X : Set (GL (Fin n) K ⧸ integralGL R K (Fin n)) := {x | f x.out ≠ 0}
  have h := finsum_mem_apply_out_eq_card_nsmul (V := L) hϖ hπ hN hK (fun i j hij μ d hd ↦ by
    rw [← ht']
    exact sum_range_pow_mul_sub_eq_zero hx (by simp [ht, Nat.card_pos.ne']) hij hd hΨ) hlam (X := X)
    fun g ↦ by
      rw [Set.mem_ofPred_eq, f.apply_out, ← Function.mem_support, support_indicatorDoubleCoset]
  refine ⟨Nat.card X, ?_⟩
  rw [← hΨ, ← h, finsum_mem_def]
  have hterm (x : GL (Fin n) K ⧸ integralGL R K (Fin n)) :
      X.indicator (fun x ↦ Ψ x.out) x = f x.out * Ψ x.out := by
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
      have : x.out ∈ DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ lam i)
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
        rw [← support_indicatorDoubleCoset _ L]
        exact hx
      rw [hf, coe_indicatorDoubleCoset, Set.indicator_of_mem this, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hx, show f x.out = 0 from not_not.1 hx, zero_mul]
  rw [finsum_congr hterm, finsum_apply_out_mul_eq_finsum_constantTerm_mul hϖ hπ f hN hK]
  exact finsum_congr fun a ↦ by
    rw [hΨ, natCast_constantTermNat]

/-- Weyl invariance of the twisted constant terms. -/
private theorem zpow_mul_constantTermNat_comp_perm [Finite (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {t : ℚ}
    (ht : t = (Nat.card (ResidueField R) : ℚ)⁻¹) (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    t ^ pairSum (a ∘ σ) * constantTermNat R π lam (a ∘ σ) =
      t ^ pairSum a * constantTermNat R π lam a := by
  have hq : (Nat.card (ResidueField R) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h := zpow_mul_finsum_apply_diagonal_comp_perm
    (indicatorDoubleCoset (integralGL R K (Fin n)) ℚ
      (GeneralLinearGroup.diagonal fun i ↦ π ^ lam i)) hϖ hπ (u := Units.mk0 _ hq) rfl a σ
  simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    ← _root_.inv_zpow', ← ht] at h
  rw [natCast_constantTermNat, natCast_constantTermNat, constantTerm_apply, constantTerm_apply]
  exact h

/-- The constant terms at exponents in `ℕ ^ n`, as coefficients of a polynomial. -/
private theorem exists_coeff_eq_zpow_mul_constantTermNat (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (t : ℚ) : ∃ P : MvPolynomial (Fin n) ℚ, ∀ d : Fin n →₀ ℕ,
      P.coeff d = t ^ pairSum (fun i ↦ d i) * constantTermNat R π lam fun i ↦ d i := by
  have hfin : {d : Fin n →₀ ℕ | constantTermNat R π lam (fun i ↦ d i) ≠ 0}.Finite :=
    (finite_support_constantTerm hϖ.not_isUnit hπ _).preimage
      (f := fun d : Fin n →₀ ℕ ↦ fun i ↦ (d i : ℤ)) fun d _ e _ h ↦ by
        ext i
        exact Nat.cast_injective (congrFun h i)
  refine ⟨∑ d ∈ hfin.toFinset, MvPolynomial.monomial d
    (t ^ pairSum (fun i ↦ d i) * constantTermNat R π lam fun i ↦ d i), fun d ↦ ?_⟩
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sum_ite_eq,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, Nat.cast_zero, mul_zero]

/-- The polynomial of the constant terms is symmetric. -/
private theorem isSymmetric_of_coeff_eq [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {t : ℚ} (ht : t = (Nat.card (ResidueField R) : ℚ)⁻¹)
    {P : MvPolynomial (Fin n) ℚ} (hP : ∀ d : Fin n →₀ ℕ,
      P.coeff d = t ^ pairSum (fun i ↦ d i) * constantTermNat R π lam fun i ↦ d i) :
    P.IsSymmetric := by
  intro σ
  ext d
  have hd : d = (d.mapDomain σ.symm).mapDomain σ := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  have hcoe : (fun i ↦ (d.mapDomain σ.symm i : ℤ)) = (fun i ↦ (d i : ℤ)) ∘ σ := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  conv_lhs => rw [hd]
  rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective, hP, hP, hcoe,
    zpow_mul_constantTermNat_comp_perm hϖ hπ ht]

/-- If `λ` has nonnegative entries and `P` is the polynomial of the constant terms, then the sum of
the constant terms against the twisted alternating sums is `P(x) R_0(x)`, since `P` is symmetric. -/
private theorem finsum_mul_hallLittlewoodAlternant_eq {L : Type*} [Field L]
    [Algebra ℚ L] (hlam0 : ∀ i, 0 ≤ lam i) (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {t : ℚ} {x : Fin n → L} {P : MvPolynomial (Fin n) ℚ} (hPs : P.IsSymmetric)
    (hP : ∀ d : Fin n →₀ ℕ,
      P.coeff d = t ^ pairSum (fun i ↦ d i) * constantTermNat R π lam fun i ↦ d i) :
    ∑ᶠ a, (constantTermNat R π lam a : L) *
        (algebraMap ℚ L t ^ pairSum a * hallLittlewoodAlternant t x a) =
      MvPolynomial.aeval x P * hallLittlewoodAlternant t x fun i ↦ ((0 : Fin n → ℕ) i : ℤ) := by
  have : CharZero L := Algebra.charZero_of_charZero ℚ L
  let ι (d : Fin n →₀ ℕ) : Fin n → ℤ := fun i ↦ d i
  have hι : Function.Injective ι := fun d e h ↦ by
    ext i
    exact Nat.cast_injective (congrFun h i)
  have hsupp : (Function.support fun a ↦ (constantTermNat R π lam a : L) *
      (algebraMap ℚ L t ^ pairSum a * hallLittlewoodAlternant t x a)) ⊆
        (P.support.map ⟨ι, hι⟩ : Finset (Fin n → ℤ)) := by
    intro a ha
    have hne : constantTermNat R π lam a ≠ 0 := fun h ↦ left_ne_zero_of_mul ha (by simp [h])
    have ht := left_ne_zero_of_mul (right_ne_zero_of_mul ha)
    rw [← map_zpow₀, map_ne_zero] at ht
    lift a to Fin n → ℕ using
      (majorizes_of_constantTerm_indicatorDoubleCoset_ne_zero hϖ hπ hne).le_apply hlam0
    refine mem_coe.2 (mem_map.2 ⟨Finsupp.equivFunOnFinite.symm a, ?_, by ext; simp [ι]⟩)
    rw [MvPolynomial.mem_support_iff, hP]
    exact mul_ne_zero ht (Nat.cast_ne_zero.2 hne)
  have hw (w : Equiv.Perm (Fin n)) :
      MvPolynomial.aeval (fun i ↦ x (w i)) P = MvPolynomial.aeval x P := by
    conv_rhs => rw [← hPs w, MvPolynomial.aeval_rename]
    rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_map]
  simp only [hallLittlewoodAlternant_def, mul_sum, mul_smul_comm]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← smul_sum, ← hw w, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', sum_mul]
  refine congrArg _ (sum_congr rfl fun d _ ↦ ?_)
  simp [hP, ι]
  ring

end Rat

/-- The polynomial of the constant terms is a scalar multiple of the Hall–Littlewood polynomial. -/
private theorem exists_eq_C_mul_hallLittlewood [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {t : ℚ} (ht : t = (Nat.card (ResidueField R) : ℚ)⁻¹)
    {lam : Fin n → ℕ} (hlam : Antitone lam)
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ (lam i : ℤ)) •
      integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))]
    {P : MvPolynomial (Fin n) ℚ} (hP : ∀ d : Fin n →₀ ℕ, P.coeff d =
      t ^ pairSum (fun i ↦ d i) * constantTermNat R π (fun i ↦ lam i) fun i ↦ d i) :
    ∃ c : ℚ, P = MvPolynomial.C c * hallLittlewood t lam := by
  have htpos : 0 < t := ht ▸ inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)
  let L := FractionRing (MvPolynomial (Fin n) ℚ)
  have hL := FaithfulSMul.algebraMap_injective (MvPolynomial (Fin n) ℚ) L
  let x (i : Fin n) : L := algebraMap (MvPolynomial (Fin n) ℚ) L (MvPolynomial.X i)
  have hx (i : Fin n) : x i ≠ 0 := (map_ne_zero_iff _ hL).2 (MvPolynomial.X_ne_zero i)
  have hinj : Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin n) ℚ →ₐ[ℚ] L) := by
    rwa [show MvPolynomial.aeval x = IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin n) ℚ) L by
      ext i; simp [x]]
  have hq (ν : Fin n → ℕ) : algebraMap ℚ L (∏ b ∈ univ.image ν, qFactorial t #{i | ν i = b}) ≠ 0 :=
    (map_ne_zero (algebraMap ℚ L)).2 (prod_pos fun b _ ↦ by
      rw [qFactorial_def]
      exact prod_pos fun i _ ↦ sum_pos (fun j _ ↦ pow_pos htpos j) ⟨0, by simp⟩).ne'
  obtain ⟨c, h⟩ := exists_finsum_constantTermNat_mul_eq (R := R) (L := L) hϖ hπ
    (fun i j h ↦ Nat.cast_le.2 (hlam h)) ht hx
  rw [finsum_mul_hallLittlewoodAlternant_eq (fun i ↦ Nat.cast_nonneg _) hϖ hπ
      (isSymmetric_of_coeff_eq hϖ hπ ht hP) hP, hallLittlewoodAlternant_natCast x hlam,
    hallLittlewoodAlternant_natCast x (lam := 0) antitone_const, hallLittlewood_zero, map_one,
    nsmul_eq_mul] at h
  have halt : MvPolynomial.aeval x (alternant (Fin n) ℚ fun i ↦ (Fin.rev i).val) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 isRegular_alternant_rev_fin_val.ne_zero
  set v := ∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b}
  have hv₀ := hq 0
  set v₀ := ∏ b ∈ univ.image (0 : Fin n → ℕ), qFactorial t #{i | (0 : Fin n → ℕ) i = b}
  have hc : algebraMap ℚ L (c * t ^ pairSum (fun i ↦ lam i) * v / v₀) * algebraMap ℚ L v₀ =
      c * algebraMap ℚ L t ^ pairSum (fun i ↦ lam i) * algebraMap ℚ L v := by
    rw [map_div₀, div_mul_cancel₀ _ hv₀, map_mul, map_mul, map_zpow₀, map_natCast]
  refine ⟨c * t ^ pairSum (fun i ↦ lam i) * v / v₀, hinj ?_⟩
  rw [map_mul, MvPolynomial.aeval_C]
  refine mul_right_cancel₀ (mul_ne_zero halt hv₀) ?_
  linear_combination h - MvPolynomial.aeval x (alternant (Fin n) ℚ fun i ↦ (Fin.rev i).val) *
    MvPolynomial.aeval x (hallLittlewood t lam) * hc

/-- The coefficient of `x ^ (λ ∘ rev)` in `P_λ` is `1`. -/
private theorem coeff_hallLittlewood_rev {A : Type*} [CommRing A] (t : A) {lam : Fin n → ℕ}
    (hlam : Antitone lam) :
    (hallLittlewood t lam).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ lam (Fin.rev i)) = 1 := by
  have he : Finsupp.equivFunOnFinite.symm (fun i ↦ lam (Fin.rev i)) =
      (Finsupp.equivFunOnFinite.symm lam).mapDomain Fin.revPerm := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  rw [he, ← hallLittlewood_isSymmetric t lam Fin.revPerm,
    MvPolynomial.coeff_rename_mapDomain _ Fin.revPerm.injective, coeff_hallLittlewood_self t hlam]

variable {lam : Fin n → ℕ}
  [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ (lam i : ℤ)) •
      integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))]

/-- The rational form of Macdonald's formula. -/
private theorem zpow_mul_constantTermNat_eq [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {t : ℚ} (ht : t = (Nat.card (ResidueField R) : ℚ)⁻¹)
    (hlam : Antitone lam) (d : Fin n →₀ ℕ) :
    t ^ pairSum (fun i ↦ d i) * constantTermNat R π (fun i ↦ lam i) (fun i ↦ d i) =
      t ^ (∑ p : Fin n × Fin n with p.1 < p.2, (lam p.2 : ℤ)) *
        (hallLittlewood t lam).coeff d := by
  obtain ⟨P, hP⟩ := exists_coeff_eq_zpow_mul_constantTermNat (lam := fun i ↦ (lam i : ℤ)) hϖ hπ t
  obtain ⟨c, hc⟩ := exists_eq_C_mul_hallLittlewood hϖ hπ ht hlam hP
  -- compare the coefficients at the reversed weight
  have hrev : (fun i ↦ (lam i : ℤ)) ∘ Tuple.sort (fun i ↦ (lam i : ℤ)) =
      (fun i ↦ (lam i : ℤ)) ∘ Fin.rev :=
    (Tuple.unique_monotone (σ := Fin.revPerm)
      (fun i j h ↦ Nat.cast_le.2 (hlam (Fin.rev_le_rev.2 h))) (Tuple.monotone_sort _)).symm
  have h1 := constantTerm_indicatorDoubleCoset_comp_sort (A := ℕ) (b := fun i ↦ (lam i : ℤ)) hϖ hπ
  rw [hrev] at h1
  have h3 := hP (Finsupp.equivFunOnFinite.symm fun i ↦ lam (Fin.rev i))
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h3
  rw [hc, MvPolynomial.coeff_C_mul, coeff_hallLittlewood_rev t hlam, mul_one,
    show constantTermNat R π (fun i ↦ (lam i : ℤ)) (fun i ↦ lam (Fin.rev i)) = 1 from h1,
    Nat.cast_one, mul_one] at h3
  have hW : pairSum (fun i ↦ lam (Fin.rev i)) =
      ∑ p : Fin n × Fin n with p.1 < p.2, (lam p.2 : ℤ) :=
    sum_filter_lt_comp_of_strictAnti (fun i _ ↦ (lam i : ℤ)) (e := Fin.revPerm) Fin.rev_strictAnti
  rw [← hP, hc, MvPolynomial.coeff_C_mul, h3, hW]

/-- The right-hand side of Macdonald's formula is compatible with ring homomorphisms. -/
private theorem map_zpow_mul_coeff_hallLittlewood {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (u : Aˣ) (k : ℤ) (lam : Fin n → ℕ) (d : Fin n →₀ ℕ) :
    f (((u ^ k : Aˣ) : A) * (hallLittlewood ((u⁻¹ : Aˣ) : A) lam).coeff d) =
      ((Units.map (f : A →* B) u ^ k : Bˣ) : B) *
        (hallLittlewood (((Units.map (f : A →* B) u)⁻¹ : Bˣ) : B) lam).coeff d := by
  rw [map_mul, ← MvPolynomial.coeff_map, RingHom.map_hallLittlewood, ← map_zpow, ← map_inv]
  rfl

/-- Macdonald's formula over `ℚ`, in terms of the residue cardinality. -/
private theorem constantTerm_indicatorDoubleCoset_rat [Finite (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {u : ℚˣ}
    (hu : (u : ℚ) = Nat.card (ResidueField R)) (hlam : Antitone lam) (a : Fin n → ℕ) :
    constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) ℚ
        (GeneralLinearGroup.diagonal fun i ↦ π ^ (lam i : ℤ))) (fun i ↦ a i) =
      ((u ^ (∑ p : Fin n × Fin n with p.1 < p.2, ((a p.1 : ℤ) - lam p.2)) : ℚˣ) : ℚ) *
        (hallLittlewood ((u⁻¹ : ℚˣ) : ℚ) lam).coeff (Finsupp.equivFunOnFinite.symm a) := by
  have h := zpow_mul_constantTermNat_eq (t := ((u⁻¹ : ℚˣ) : ℚ)) hϖ hπ (by simp [hu]) hlam
    (Finsupp.equivFunOnFinite.symm a)
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Units.val_zpow_eq_zpow_val] at h
  rw [sum_sub_distrib, _root_.zpow_sub, ← _root_.inv_zpow, Units.val_mul, mul_assoc, ← h,
    natCast_constantTermNat, ← mul_assoc, ← Units.val_mul,
    _root_.inv_zpow, mul_inv_cancel, Units.val_one, one_mul]

/-- **Macdonald's formula for `GL_n`.** Let `λ` be a decreasing vector of natural numbers, and let
the residue cardinality `q` be the unit `u` of the commutative ring `A`. The constant term of the
indicator function of `GL_n(R) ϖ ^ λ GL_n(R)` at `a ∈ ℕ ^ n` is `q ^ (∑_{i < j} (a_i - λ_j))` times
the coefficient of `x ^ a` in the Hall–Littlewood polynomial `P_λ(x; q⁻¹)`. The constant terms at
the other integral vectors vanish, by
`HeckeRing.GLn.majorizes_of_constantTerm_indicatorDoubleCoset_ne_zero`. -/
theorem constantTerm_indicatorDoubleCoset_eq_zpow_mul_coeff_hallLittlewood {A : Type*} [CommRing A]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {u : Aˣ}
    (hu : (u : A) = Nat.card (ResidueField R)) (hlam : Antitone lam) (a : Fin n → ℕ) :
    constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
        (GeneralLinearGroup.diagonal fun i ↦ π ^ (lam i : ℤ))) (fun i ↦ a i) =
      ((u ^ (∑ p : Fin n × Fin n with p.1 < p.2, ((a p.1 : ℤ) - lam p.2)) : Aˣ) : A) *
        (hallLittlewood ((u⁻¹ : Aˣ) : A) lam).coeff (Finsupp.equivFunOnFinite.symm a) := by
  cases finite_or_infinite (ResidueField R) with
  | inr h =>
    have : Subsingleton A :=
      subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa [hu] using u.isUnit))
    exact Subsingleton.elim _ _
  | inl h =>
  -- the formula holds over `ℤ[1 / q]`, which embeds into `ℚ` and maps to `A`
  let q : ℤ := Nat.card (ResidueField R)
  have hq : (q : ℚ) ≠ 0 := by simpa [q] using Nat.card_pos.ne'
  let B := Localization.Away q
  let v : Bˣ := (IsLocalization.Away.algebraMap_isUnit q).unit
  have hv : (v : B) = Nat.card (ResidueField R) := by simp [v, q]
  let f : B →+* ℚ := IsLocalization.Away.lift q (g := Int.castRingHom ℚ) (by simpa using hq)
  have hM : Submonoid.powers q ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (by exact_mod_cast hq)
  have hf : Function.Injective f := (IsLocalization.lift_injective_iff _).2 fun a b ↦
    (IsLocalization.injective B hM).eq_iff.trans Int.cast_injective.eq_iff.symm
  have hB : constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) B
        (GeneralLinearGroup.diagonal fun i ↦ π ^ (lam i : ℤ))) (fun i ↦ a i) =
      ((v ^ (∑ p : Fin n × Fin n with p.1 < p.2, ((a p.1 : ℤ) - lam p.2)) : Bˣ) : B) *
        (hallLittlewood ((v⁻¹ : Bˣ) : B) lam).coeff (Finsupp.equivFunOnFinite.symm a) := hf <| by
    rw [map_constantTerm_indicatorDoubleCoset, map_zpow_mul_coeff_hallLittlewood]
    exact constantTerm_indicatorDoubleCoset_rat hϖ hπ (by simp [hv]) hlam a
  let g : B →+* A := IsLocalization.Away.lift q (g := Int.castRingHom A) (by simp [q, ← hu])
  have hg : Units.map (g : B →* A) v = u := Units.ext (by simp [hv, hu])
  have h := congrArg g hB
  rwa [map_constantTerm_indicatorDoubleCoset, map_zpow_mul_coeff_hallLittlewood, hg] at h

/-- The sum of `a_i + a_j` over the pairs `i < j` only depends on the sum of the entries of `a`. -/
private theorem sum_filter_lt_add_eq {a b : Fin n → ℕ} (h : ∑ i, a i = ∑ i, b i) :
    ∑ p : Fin n × Fin n with p.1 < p.2, ((a p.1 : ℤ) + a p.2) =
      ∑ p : Fin n × Fin n with p.1 < p.2, ((b p.1 : ℤ) + b p.2) := by
  have key (a : Fin n → ℕ) : ∑ p : Fin n × Fin n with p.1 < p.2, ((a p.1 : ℤ) + a p.2) =
      (n - 1) * (∑ i, a i : ℕ) := by
    rw [sum_finset_product' _ univ Ioi (by simp) (f := fun i j ↦ (a i : ℤ) + a j),
      sum_sum_Ioi_add_eq_card_sub_one_mul, Fintype.card_fin, Nat.cast_sum]
  rw [key, key, h]

/-- **Macdonald's formula for `GL_n`, normalized.** Let `s` be a unit of the commutative ring `A`
with `s ^ 2 = q`, the residue cardinality. Write a decreasing integral vector as `λ + c` with
`λ ∈ ℕ ^ n` and a constant `c`. The coefficient at `a + c` of the normalized Satake transform of the
indicator function of `GL_n(R) ϖ ^ (λ + c) GL_n(R)`, that is, the constant term times
`s ^ (-∑_{i < j} (a_i - a_j))`, is `s ^ (∑_{i < j} (λ_i - λ_j))` times the coefficient of `x ^ a` in
`P_λ(x; q⁻¹)`.

The exponent on the right is `⟨λ, 2ρ⟩`, the pairing of `λ` with the sum of the positive roots. If
`q = q₀ ^ 2`, as for the quadratic unramified extension of a field with residue cardinality `q₀`,
then one can take `s = q₀`, and the formula reads `S(1_λ) = q₀ ^ ⟨λ, 2ρ⟩ P_λ(x; q₀⁻²)`. -/
theorem zpow_mul_constantTerm_indicatorDoubleCoset_add_const_of_sq {A : Type*} [CommRing A]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {s : Aˣ}
    (hs : (s : A) ^ 2 = Nat.card (ResidueField R)) {lam : Fin n → ℕ} (hlam : Antitone lam)
    (a : Fin n → ℕ) (c : ℤ)
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ ((lam i : ℤ) + c)) •
      integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))] :
    ((s ^ (-∑ p : Fin n × Fin n with p.1 < p.2, ((a p.1 : ℤ) - a p.2)) : Aˣ) : A) *
        constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
          (GeneralLinearGroup.diagonal fun i ↦ π ^ ((lam i : ℤ) + c))) (fun i ↦ a i + c) =
      ((s ^ (∑ p : Fin n × Fin n with p.1 < p.2, ((lam p.1 : ℤ) - lam p.2)) : Aˣ) : A) *
        (hallLittlewood (((s ^ 2)⁻¹ : Aˣ) : A) lam).coeff (Finsupp.equivFunOnFinite.symm a) := by
  have hconj : ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ ((lam i : ℤ) + c)) •
      integralGL R K (Fin n) = ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦
        π ^ (lam i : ℤ)) • integralGL R K (Fin n) := by
    have hz := scalar_mem_center (ι := Fin n) (π ^ c)
    rw [diagGL_zpow_add_const, ← Subgroup.mem_center_iff.1 hz, map_mul, mul_smul,
      Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.center_le_normalizer _ hz)]
  have : (ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ (lam i : ℤ)) •
      integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n)) := hconj ▸ ‹_›
  rw [constantTerm_indicatorDoubleCoset_add_const,
    constantTerm_indicatorDoubleCoset_eq_zpow_mul_coeff_hallLittlewood hϖ hπ (u := s ^ 2)
      (by simpa using hs) hlam, ← mul_assoc, ← Units.val_mul, ← zpow_natCast s 2, ← _root_.zpow_mul,
    ← _root_.zpow_add]
  by_cases h : ∑ i, a i = ∑ i, lam i
  · congr 3
    have h := sum_filter_lt_add_eq h
    simp only [sum_sub_distrib, sum_add_distrib] at h ⊢
    push_cast
    linarith
  · rw [(isHomogeneous_hallLittlewood _ lam).coeff_eq_zero, mul_zero, mul_zero]
    simpa [Finsupp.degree_eq_sum] using h

end HeckeRing.GLn
