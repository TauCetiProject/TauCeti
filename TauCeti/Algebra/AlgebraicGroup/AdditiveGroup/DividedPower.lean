/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Representations of the additive group are locally finite divided-power families

Let `R` be a commutative semiring and `R[x] = SymmetricAlgebra R R` the coordinate bialgebra of
`𝔾ₐ`. When `R` is a ring this is the coordinate Hopf algebra of the additive group. Over a semiring
such as `ℕ` there need not be an antipode; then `𝔾ₐ` denotes the additive monoid scheme, and a
representation of `𝔾ₐ` means a comodule over `R[x]`. The coaction of a comodule `V` expands in the
monomial basis as `ρ v = ∑ₙ Nₙ v ⊗ xⁿ`, and the operators
`Nₙ = TauCeti.AdditiveGroup.coactComponent R V n` satisfy

* `N₀ = 1`,
* `Nᵢ Nⱼ = (i + j choose i) Nᵢ₊ⱼ`,
* for every `v`, only finitely many `Nₙ v` are nonzero.

A family of endomorphisms with these three properties is called here a *locally finite
divided-power family* (`TauCeti.AdditiveGroup.IsDividedPowerFamily`): the relations are those of
the divided powers `E⁽ⁿ⁾ = Eⁿ / n!` of one operator, and `N₁ ^ n = n! Nₙ`
(`TauCeti.AdditiveGroup.IsDividedPowerFamily.apply_one_pow`), so over a `ℚ`-algebra the family is
determined by the locally nilpotent operator `N₁`. The same rule governs the convolution of the
coefficient functionals `γₙ` of `R[x]`, the distributions of `𝔾ₐ`
(`TauCeti.AdditiveGroup.coeff_comp_tensorComponent_comp_comul`), and `Nₙ` is the action of `γₙ`.

This file proves that the three properties characterize the comodules: every locally finite
divided-power family is the family of components of exactly one comodule structure
(`TauCeti.AdditiveGroup.IsDividedPowerFamily.comodule`), whose coaction is
`v ↦ ∑ₙ Nₙ v ⊗ xⁿ`. So a representation of `𝔾ₐ` on `V` is the same thing as a locally finite
divided-power family on `V` (`TauCeti.AdditiveGroup.comoduleEquivDividedPowerFamily`). Under this
dictionary the morphisms of representations are the linear maps commuting with every `Nₙ`, and
the subrepresentations are the submodules stable under every `Nₙ`.

For a root subgroup `x_α : 𝔾ₐ → G` of a split reductive group, restricting a representation of
`G` along `x_α` gives the operators `E_α⁽ⁿ⁾`, the coefficients of `tⁿ` in the action of `x_α(t)`.
The construction here is the converse step for one root subgroup: operators `E_α⁽ⁿ⁾` obeying the
divided-power relations and locally finite integrate to an action of the root subgroup.

The last part of the file names the operators of the first step. For a coalgebra morphism `φ`
from a coalgebra `C` to the coordinate algebra of `𝔾ₐ` and a `C`-comodule `V`, the operators
`TauCeti.AdditiveGroup.dividedPower V φ n` are the components of the coaction of `V` corestricted
along `φ`, so they are a locally finite divided-power family. When `φ` is a morphism of
bialgebras, the coordinate morphism of a homomorphism `𝔾ₐ → G`, the image in `G` of the point `a`
of `𝔾ₐ` acts on `V` by `∑ₙ aⁿ E⁽ⁿ⁾` with `E⁽ⁿ⁾ = dividedPower V φ n`
(`TauCeti.AdditiveGroup.endOfPoint_comp_tmul_eq_finsum`).

## Main definitions

* `TauCeti.AdditiveGroup.IsDividedPowerFamily`: a locally finite divided-power family of
  endomorphisms.
* `TauCeti.AdditiveGroup.IsDividedPowerFamily.comodule`: the comodule over `R[x]` with coaction
  `v ↦ ∑ₙ Nₙ v ⊗ xⁿ`.
* `TauCeti.AdditiveGroup.comoduleEquivDividedPowerFamily`: comodule structures over `R[x]` on `V`
  are the locally finite divided-power families on `V`.
* `LinearMap.toAdditiveGroupComoduleHom`: a linear map commuting with the components is a
  morphism of comodules.
* `TauCeti.AdditiveGroup.dividedPower`: the divided-power operators `E⁽ⁿ⁾` on a comodule of a
  coalgebra morphism to the coordinate algebra of `𝔾ₐ`.

## Main results

* `TauCeti.AdditiveGroup.isDividedPowerFamily_coactComponent`: the components of the coaction of
  a comodule are a locally finite divided-power family.
* `TauCeti.AdditiveGroup.isDividedPowerFamily_hasseDeriv`: the Hasse derivatives of polynomials
  are a locally finite divided-power family.
* `TauCeti.AdditiveGroup.IsDividedPowerFamily.commute`,
  `TauCeti.AdditiveGroup.IsDividedPowerFamily.apply_pow`: the operators commute, and
  `Nₘ ^ k = (∏_{i < k} ((i + 1) m choose m)) Nₖₘ`.
* `TauCeti.AdditiveGroup.IsDividedPowerFamily.apply_pow_eq_zero`: if a natural number `p ≠ 0`
  kills `V`, then `Nₘ ^ p = 0` for `m ≠ 0`.
* `TauCeti.AdditiveGroup.IsDividedPowerFamily.comp_prime_mul`,
  `TauCeti.AdditiveGroup.IsDividedPowerFamily.factorial_mod_smul_apply`,
  `TauCeti.AdditiveGroup.IsDividedPowerFamily.eq_of_apply_prime_pow_eq`: if `p` kills `V`, then
  `(n % p)! • Nₙ = N₁ ^ (n % p) * N_{p (n / p)}`; if moreover `p` is prime, then `n ↦ N_{p n}` is a
  divided-power family, and the family is determined by the operators `N_{pʲ}`.
* `TauCeti.AdditiveGroup.IsDividedPowerFamily.coact_comodule` and
  `TauCeti.AdditiveGroup.IsDividedPowerFamily.coactComponent_comodule`: the coaction and the
  components of the comodule of a family.
* `TauCeti.AdditiveGroup.comodule_ext`: a comodule structure over `R[x]` is determined by its
  components.
* `TauCeti.AdditiveGroup.map_coactComponent`: a morphism of comodules commutes with the
  components.
* `Submodule.coact_mem_range_iff_forall_additiveGroupCoactComponent_mem`: a submodule is a
  subcomodule exactly when it is stable under the components.
* `TauCeti.AdditiveGroup.isDividedPowerFamily_dividedPower`: the operators `E⁽ⁿ⁾` of a coalgebra
  morphism to the coordinate algebra of `𝔾ₐ` are a locally finite divided-power family.
* `TauCeti.AdditiveGroup.endOfPoint_comp_tmul_eq_finsum`: for a homomorphism `x : 𝔾ₐ → G`, the
  point `x(a)` acts by `∑ₙ aⁿ E⁽ⁿ⁾`.
* `TauCeti.AdditiveGroup.endOfPoint_comp_eq_exp`: if `E⁽¹⁾` is nilpotent and `A ⊗[R] V` is a
  `ℚ`-module, then for a point `a` with values in the commutative ring `A`, the point `x(a)` acts by
  `exp (a E⁽¹⁾)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.7.8 (the distributions
  of `𝔾ₐ`), I.7.11 (the action of distributions on a representation) and II.1.19–II.1.20
  (representations of a split reductive group as modules over its distributions).
-/

public section

open SymmetricAlgebra
open scoped TensorProduct Nat

namespace TauCeti.AdditiveGroup

universe u v w

variable {R : Type u} [CommSemiring R] {V : Type v} [AddCommMonoid V] [Module R V]

/-- **A locally finite divided-power family of endomorphisms.** The operators `N₀, N₁, …` satisfy
`N₀ = 1` and `Nᵢ Nⱼ = (i + j choose i) Nᵢ₊ⱼ`, and each vector is killed by all but finitely many
of them. These are the relations of the divided powers `Eⁿ / n!` of a locally nilpotent operator,
and the families of this kind are the comodules over the coordinate bialgebra `R[x]` of `𝔾ₐ`
(`TauCeti.AdditiveGroup.comoduleEquivDividedPowerFamily`), that is, when `R` is a ring, the
representations of the additive group. -/
structure IsDividedPowerFamily (N : ℕ → Module.End R V) : Prop where
  /-- The zeroth operator is the identity. -/
  zero : N 0 = 1
  /-- The operators compose by the binomial rule. -/
  mul (i j : ℕ) : N i * N j = (i + j).choose i • N (i + j)
  /-- Each vector is killed by all but finitely many of the operators. -/
  finite_support (v : V) : (Function.support fun n ↦ N n v).Finite

variable (R V) in
/-- **The components of a coaction are a locally finite divided-power family.** Writing the
coaction of a comodule over the coordinate algebra of `𝔾ₐ` as `ρ v = ∑ₙ Nₙ v ⊗ xⁿ`, the operators
`Nₙ` satisfy `N₀ = 1` and `Nᵢ Nⱼ = (i + j choose i) Nᵢ₊ⱼ`, and only finitely many `Nₙ v` are
nonzero. -/
theorem isDividedPowerFamily_coactComponent [Comodule R (SymmetricAlgebra R R) V] :
    IsDividedPowerFamily (coactComponent R V) where
  zero := coactComponent_zero R V
  mul i j := LinearMap.ext fun v ↦ by
    rw [mul_apply_eq_comp, coactComponent_coactComponent, LinearMap.smul_apply]
  finite_support v := (coactDecomposition R V v).support.finite_toSet.subset fun n hn ↦ by
    rwa [Finset.mem_coe, Finsupp.mem_support_iff, coactDecomposition_apply]

/-- **The Hasse derivatives are a locally finite divided-power family** on the polynomials: the
`n`-th Hasse derivative `Dₙ` is the divided power `Dⁿ / n!` of the derivative, defined over every
commutative semiring, and `Dₙ f = 0` for `n` larger than the degree of `f`. -/
theorem isDividedPowerFamily_hasseDeriv :
    IsDividedPowerFamily (Polynomial.hasseDeriv : ℕ → Module.End R (Polynomial R)) where
  zero := Polynomial.hasseDeriv_zero
  mul := Polynomial.hasseDeriv_comp
  finite_support f := (Set.finite_Iic f.natDegree).subset fun n hn ↦
    not_lt.mp fun hlt ↦ hn (Polynomial.hasseDeriv_eq_zero_of_lt_natDegree f n hlt)

namespace IsDividedPowerFamily

variable {N : ℕ → Module.End R V} (h : IsDividedPowerFamily N)
include h

/-- The binomial rule of a divided-power family, evaluated at a vector. -/
theorem apply_apply (i j : ℕ) (v : V) : N i (N j v) = (i + j).choose i • N (i + j) v := by
  rw [← mul_apply_eq_comp, h.mul, LinearMap.smul_apply]

/-- The operators of a divided-power family commute with each other. -/
theorem commute (i j : ℕ) : Commute (N i) (N j) := by
  rw [Commute, SemiconjBy, h.mul, h.mul, Nat.add_comm j i, Nat.choose_symm_add]

/-- **Powers of one operator of a divided-power family**:
`Nₘ ^ k = (∏_{i < k} ((i + 1) m choose m)) Nₖₘ`. For `m = 1` the coefficient is `k!`
(`TauCeti.AdditiveGroup.IsDividedPowerFamily.apply_one_pow`). -/
theorem apply_pow (m k : ℕ) :
    N m ^ k = (∏ i ∈ Finset.range k, ((i + 1) * m).choose m) • N (k * m) := by
  induction k with
  | zero => rw [pow_zero, Finset.prod_range_zero, one_smul, Nat.zero_mul, h.zero]
  | succ k ih =>
    rw [pow_succ', ih, mul_smul_comm, h.mul, smul_smul, Finset.prod_range_succ,
      show m + k * m = (k + 1) * m by ring, mul_comm]

/-- **The first operator determines a divided-power family up to factorials**: `N₁ ^ n = n! Nₙ`.
Over a `ℚ`-algebra this says `Nₙ = N₁ ^ n / n!`. -/
theorem apply_one_pow (n : ℕ) : N 1 ^ n = n ! • N n := by
  simpa only [Nat.mul_one, Nat.choose_one_right, Finset.prod_range_add_one_eq_factorial] using
    h.apply_pow 1 n

/-- **The operators of positive index are nilpotent in characteristic `p`.** If a natural number
`p ≠ 0` kills `V`, then `Nₘ ^ p = 0` for every `m ≠ 0`. In particular `N₁ ^ p = 0`. -/
theorem apply_pow_eq_zero {p m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0) (hV : ∀ v : V, p • v = 0) :
    N m ^ p = 0 := by
  -- The coefficient of `N (p * m)` in `N m ^ p` has the factor `(p m choose m)`, which `p`
  -- divides.
  have hdvd : p ∣ ∏ i ∈ Finset.range p, ((i + 1) * m).choose m := by
    have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.2 (by omega)
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
    rw [Nat.sub_add_cancel (by omega)]
    exact ⟨_, Nat.choose_mul_right hm⟩
  obtain ⟨c, hc⟩ := hdvd
  refine LinearMap.ext fun v ↦ ?_
  rw [h.apply_pow, hc, LinearMap.smul_apply, mul_comm, mul_smul, hV, smul_zero,
    LinearMap.zero_apply]

/-- **The Frobenius family.** If a prime `p` kills `V`, then `n ↦ N_{p n}` is again a locally
finite divided-power family: by Lucas's theorem, `(p (i + j) choose p i)` is congruent to
`(i + j choose i)` modulo `p`. -/
theorem comp_prime_mul {p : ℕ} (hp : p.Prime) (hV : ∀ v : V, p • v = 0) :
    IsDividedPowerFamily fun n ↦ N (p * n) where
  zero := by rw [Nat.mul_zero, h.zero]
  mul i j := LinearMap.ext fun v ↦ by
    have : Fact p.Prime := ⟨hp⟩
    have hmod : (p * (i + j)).choose (p * i) ≡ (i + j).choose i [MOD p] := by
      simpa [Nat.mul_div_cancel_left _ hp.pos] using
        Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * (i + j)) (k := p * i)
    rw [mul_apply_eq_comp, h.apply_apply, LinearMap.smul_apply, ← mul_add,
      nsmul_eq_mod_nsmul _ (hV _), hmod, ← nsmul_eq_mod_nsmul _ (hV _)]
  finite_support v := (h.finite_support v).preimage fun a _ b _ hab ↦
    Nat.eq_of_mul_eq_mul_left hp.pos hab

/-- **The base-`p` recursion.** If a natural number `p` kills `V`, then
`(n % p)! • Nₙ = N₁ ^ (n % p) * N_{p (n / p)}`. For a prime `p`, together with the Frobenius family
(`TauCeti.AdditiveGroup.IsDividedPowerFamily.comp_prime_mul`), this computes `Nₙ` from the
operators `N_{pʲ}` and the base-`p` digits `nⱼ` of `n` as `Nₙ = ∏ⱼ N_{pʲ} ^ nⱼ / nⱼ!`, where the
`nⱼ!` are invertible modulo `p`. -/
theorem factorial_mod_smul_apply {p : ℕ} (hV : ∀ v : V, p • v = 0) (n : ℕ) :
    (n % p).factorial • N n = N 1 ^ (n % p) * N (p * (n / p)) := by
  -- `(n % p)! * (n choose n % p)` is the falling factorial `n (n - 1) ⋯ (n - n % p + 1)`, which
  -- is congruent to `(n % p)!` modulo `p`.
  have hmod : (n % p).factorial * n.choose (n % p) ≡ (n % p).factorial [MOD p] := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_self,
      Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    refine Nat.ModEq.prod fun i hi ↦ ?_
    have hi : i < n % p := Finset.mem_range.1 hi
    have hn : n - i = n % p - i + p * (n / p) := by
      have := Nat.mod_add_div n p
      omega
    rw [hn]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [h.apply_one_pow, smul_mul_assoc, h.mul, Nat.mod_add_div, smul_smul]
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mod_nsmul _ (hV _), ← hmod,
    ← nsmul_eq_mod_nsmul _ (hV _)]

/-- **In characteristic `p`, a divided-power family is determined by its operators of prime-power
index.** If a prime `p` kills `V`, two locally finite divided-power families `N` and `M` with
`N_{pʲ} = M_{pʲ}` for all `j` are equal. -/
theorem eq_of_apply_prime_pow_eq {M : ℕ → Module.End R V} (hM : IsDividedPowerFamily M)
    {p : ℕ} (hp : p.Prime) (hV : ∀ v : V, p • v = 0) (hNM : ∀ j, N (p ^ j) = M (p ^ j)) :
    N = M := by
  funext n
  induction n using Nat.strong_induction_on generalizing N M with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h.zero, hM.zero]
    -- Both sides satisfy the base-`p` recursion, whose right-hand sides agree by induction,
    -- applied to the Frobenius families. The factor `(n % p)!` is invertible modulo `p`.
    have hq : N (p * (n / p)) = M (p * (n / p)) :=
      ih (n / p) (Nat.div_lt_self hn hp.one_lt) (h.comp_prime_mul hp hV) (hM.comp_prime_mul hp hV)
        fun j ↦ by simpa only [pow_succ'] using hNM (j + 1)
    have h1 : N 1 = M 1 := by simpa only [pow_zero] using hNM 0
    have key : (n % p).factorial • N n = (n % p).factorial • M n := by
      rw [h.factorial_mod_smul_apply hV, hM.factorial_mod_smul_apply hV, h1, hq]
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.coprime_factorial_of_lt (Nat.mod_lt n hp.pos)).symm hp.one_lt
    have hu' : u * (n % p).factorial % p = 1 := by rw [mul_comm, hu]
    refine LinearMap.ext fun v ↦ ?_
    have hv := congrArg (fun f : Module.End R V ↦ u • f v) key
    simp only [LinearMap.smul_apply, smul_smul] at hv
    rwa [nsmul_eq_mod_nsmul _ (hV (N n v)), nsmul_eq_mod_nsmul _ (hV (M n v)), hu', one_smul,
      one_smul] at hv

/-- The finitely supported family `n ↦ Nₙ v` of a vector `v`. -/
private noncomputable def decomposition : V →ₗ[R] ℕ →₀ V where
  toFun v := Finsupp.ofSupportFinite (fun n ↦ N n v) (h.finite_support v)
  map_add' v w := Finsupp.ext fun n ↦ by simp
  map_smul' c v := Finsupp.ext fun n ↦ by simp

/-- The coaction `v ↦ ∑ₙ Nₙ v ⊗ xⁿ` of a locally finite divided-power family. -/
private noncomputable def coact : V →ₗ[R] V ⊗[R] SymmetricAlgebra R R :=
  (TensorProduct.equivFinsuppOfBasisRight (monomialBasis R)).symm.toLinearMap ∘ₗ h.decomposition

/-- The coefficient of `xⁿ` in the coaction of a divided-power family is `Nₙ`. -/
private theorem tensorComponent_coeff_coact (n : ℕ) (v : V) :
    _root_.LinearMap.tensorComponent (coeff R n) (h.coact v) = N n v := by
  rw [← TensorProduct.equivFinsuppOfBasisRight_additiveGroupMonomialBasis_apply, coact,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    decomposition, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.ofSupportFinite_coe]

/-- **The representation of `𝔾ₐ` of a locally finite divided-power family.** The
comodule over the coordinate bialgebra `R[x]` of `𝔾ₐ` whose coaction is `v ↦ ∑ₙ Nₙ v ⊗ xⁿ`
(`TauCeti.AdditiveGroup.IsDividedPowerFamily.coact_comodule`). The counit axiom is `N₀ = 1` and
coassociativity is the binomial rule. This structure is not an instance: use it as a local
instance. -/
@[instance_reducible]
noncomputable def comodule : Comodule R (SymmetricAlgebra R R) V where
  coact := h.coact
  coassoc := by
    refine LinearMap.ext fun v ↦ (TensorProduct.assoc R V _ _).symm.injective ?_
    -- Compare the coefficients of `xⁱ ⊗ xʲ` on the two sides.
    refine tensor_eq_of_forall_tensorComponent_coeff_eq fun j ↦
      tensor_eq_of_forall_tensorComponent_coeff_eq fun i ↦ ?_
    simp [h.tensorComponent_coeff_coact, h.apply_apply, LinearMap.lTensor_def,
      LinearMap.comp_assoc, coeff_comp_tensorComponent_comp_comul]
  lTensor_counit_comp_coact := LinearMap.ext fun v ↦ (TensorProduct.rid R V).injective <| by
    simpa [coeff_zero_eq_counit, _root_.LinearMap.tensorComponent_def, h.zero] using
      h.tensorComponent_coeff_coact 0 v

/-- The components of the comodule of a locally finite divided-power family `N` are the
operators `Nₙ`. -/
@[simp]
theorem coactComponent_comodule (n : ℕ) :
    letI := h.comodule
    coactComponent R V n = N n := by
  let _ := h.comodule
  exact LinearMap.ext fun v ↦
    (coactComponent_apply R V n v).trans (h.tensorComponent_coeff_coact n v)

/-- **The coaction of the comodule of a locally finite divided-power family** is
`v ↦ ∑ₙ Nₙ v ⊗ xⁿ`, a sum with finitely many nonzero terms. -/
theorem coact_comodule (v : V) :
    letI := h.comodule
    Comodule.coact (R := R) (C := SymmetricAlgebra R R) v =
      ∑ᶠ n, N n v ⊗ₜ[R] ((ι R R 1 : SymmetricAlgebra R R) ^ n) := by
  let _ := h.comodule
  have hN (n : ℕ) : coactDecomposition R V v n = N n v := by
    rw [coactDecomposition_apply, h.coactComponent_comodule]
  rw [coact_eq_sum, Finsupp.sum, finsum_eq_sum_of_support_subset]
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [hN]
  · intro n hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hN]
    exact fun h0 ↦ hn (by simp only [h0, TensorProduct.zero_tmul])

end IsDividedPowerFamily

/-- **A representation of `𝔾ₐ` is determined by its divided-power components.**
Two comodule structures over the coordinate bialgebra of `𝔾ₐ` on the same module with the same
components `Nₙ` are equal. -/
theorem comodule_ext {c c' : Comodule R (SymmetricAlgebra R R) V}
    (hc : ∀ n, @coactComponent R _ V _ _ c n = @coactComponent R _ V _ _ c' n) : c = c' :=
  Comodule.ext <| LinearMap.ext fun v ↦ tensor_eq_of_forall_tensorComponent_coeff_eq fun n ↦ by
    rw [← @coactComponent_apply R _ V _ _ c, ← @coactComponent_apply R _ V _ _ c', hc]

variable (R V) in
/-- **Representations of `𝔾ₐ` are locally finite divided-power families.** The
comodule structures on `V` over the coordinate bialgebra `R[x]` of `𝔾ₐ` correspond to the families
of endomorphisms `Nₙ` of `V` with `N₀ = 1` and `Nᵢ Nⱼ = (i + j choose i) Nᵢ₊ⱼ` such that each
vector is killed by all but finitely many `Nₙ`: a comodule is sent to the components of its
coaction, and a family to the comodule with coaction `v ↦ ∑ₙ Nₙ v ⊗ xⁿ`. -/
noncomputable def comoduleEquivDividedPowerFamily :
    Comodule R (SymmetricAlgebra R R) V ≃
      {N : ℕ → Module.End R V // IsDividedPowerFamily N} where
  toFun c := ⟨@coactComponent R _ V _ _ c, @isDividedPowerFamily_coactComponent R _ V _ _ c⟩
  invFun N := N.property.comodule
  left_inv c := comodule_ext
    (@isDividedPowerFamily_coactComponent R _ V _ _ c).coactComponent_comodule
  right_inv N := Subtype.ext <| funext N.property.coactComponent_comodule

@[simp]
theorem coe_comoduleEquivDividedPowerFamily_apply [c : Comodule R (SymmetricAlgebra R R) V] :
    (comoduleEquivDividedPowerFamily R V c : ℕ → Module.End R V) = coactComponent R V :=
  (rfl)

@[simp]
theorem comoduleEquivDividedPowerFamily_symm_apply
    (N : {N : ℕ → Module.End R V // IsDividedPowerFamily N}) :
    (comoduleEquivDividedPowerFamily R V).symm N = N.property.comodule :=
  (rfl)

section Morphisms

variable {W : Type w} [AddCommMonoid W] [Module R W]
variable [Comodule R (SymmetricAlgebra R R) V] [Comodule R (SymmetricAlgebra R R) W]

/-- A morphism of comodules over the coordinate algebra of `𝔾ₐ` commutes with the divided-power
components of the coactions. -/
theorem map_coactComponent (f : Comodule.Hom R (SymmetricAlgebra R R) V W) (n : ℕ) (v : V) :
    f (coactComponent R V n v) = coactComponent R W n (f v) := by
  rw [coactComponent_apply, ← Comodule.coactComponent_apply, f.map_coactComponent,
    Comodule.coactComponent_apply, ← coactComponent_apply]

/-- **A linear map commuting with the divided-power components is a morphism of representations
of `𝔾ₐ`**, that is, of comodules over its coordinate bialgebra. -/
noncomputable def _root_.LinearMap.toAdditiveGroupComoduleHom (f : V →ₗ[R] W)
    (hf : ∀ n v, f (coactComponent R V n v) = coactComponent R W n (f v)) :
    Comodule.Hom R (SymmetricAlgebra R R) V W where
  toLinearMap := f
  map_coact := LinearMap.ext fun v ↦ tensor_eq_of_forall_tensorComponent_coeff_eq fun n ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, _root_.LinearMap.tensorComponent_map,
      LinearMap.comp_id, ← coactComponent_apply, ← coactComponent_apply, hf]

@[simp]
theorem _root_.LinearMap.toAdditiveGroupComoduleHom_toLinearMap (f : V →ₗ[R] W)
    (hf : ∀ n v, f (coactComponent R V n v) = coactComponent R W n (f v)) :
    (f.toAdditiveGroupComoduleHom hf).toLinearMap = f :=
  (rfl)

@[simp]
theorem _root_.LinearMap.toAdditiveGroupComoduleHom_apply (f : V →ₗ[R] W)
    (hf : ∀ n v, f (coactComponent R V n v) = coactComponent R W n (f v)) (v : V) :
    f.toAdditiveGroupComoduleHom hf v = f v :=
  (rfl)

end Morphisms

section Subcomodules

variable [Comodule R (SymmetricAlgebra R R) V]

/-- A subcomodule of a comodule over the coordinate algebra of `𝔾ₐ` is stable under the
divided-power components of the coaction. -/
theorem coactComponent_mem (W : Subcomodule R (SymmetricAlgebra R R) V) (n : ℕ) {v : V}
    (hv : v ∈ W) : coactComponent R V n v ∈ W := by
  rw [coactComponent_apply, _root_.LinearMap.tensorComponent_def]
  exact W.rid_lTensor_coact_mem (coeff R n) hv

/-- **The subrepresentations of a representation of `𝔾ₐ` are the submodules stable under the
divided-power components**: the coaction `ρ v = ∑ₙ Nₙ v ⊗ xⁿ` maps a submodule `W` into the image
of `W ⊗ R[x]` in `V ⊗ R[x]` exactly when every `Nₙ` maps `W` into itself. -/
theorem _root_.Submodule.coact_mem_range_iff_forall_additiveGroupCoactComponent_mem
    (W : Submodule R V) :
    (∀ v ∈ W, Comodule.coact (R := R) (C := SymmetricAlgebra R R) v ∈
        LinearMap.range (TensorProduct.map W.subtype
          (LinearMap.id : SymmetricAlgebra R R →ₗ[R] _))) ↔
      ∀ n, ∀ v ∈ W, coactComponent R V n v ∈ W := by
  refine ⟨fun hW n v hv ↦ ?_, fun hW v hv ↦ ?_⟩
  · exact coactComponent_mem (Subcomodule.ofSubmodule W fun _ hm ↦ hW _ hm) n
      (Subcomodule.mem_ofSubmodule.mpr hv)
  · refine ⟨∑ n ∈ (coactDecomposition R V v).support,
      (⟨coactComponent R V n v, hW n v hv⟩ : W) ⊗ₜ[R] ((ι R R 1 : SymmetricAlgebra R R) ^ n), ?_⟩
    rw [map_sum, coact_eq_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
        coactDecomposition_apply]

end Subcomodules

section DividedPower

variable {C : Type w} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable (V) [Comodule R C V]

/-- **The `n`-th divided-power operator of a homomorphism from `𝔾ₐ`.** For a
coalgebra morphism `x : C → R[s]` to the coordinate algebra of `𝔾ₐ` and a right `C`-comodule `V`
with coaction `ρ`, this is the operator `E⁽ⁿ⁾` with `(id ⊗ x) (ρ v) = ∑ₙ E⁽ⁿ⁾ v ⊗ sⁿ`.

If `C` is the coordinate bialgebra of an affine monoid scheme `G` and `x` is moreover a morphism
of bialgebras, then `x` is the coordinate morphism of a homomorphism `𝔾ₐ → G`, `V` is a
representation of `G`, and `E⁽ⁿ⁾` is the coefficient of `aⁿ` in the action of the point `x(a)`
(`TauCeti.AdditiveGroup.endOfPoint_comp_tmul_eq_finsum`). -/
noncomputable def dividedPower (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ) : Module.End R V :=
  Comodule.coactComponent (R := R) (C := C) (M := V) (coeff R n ∘ₗ x.toLinearMap)

variable {V} in
/-- The `n`-th divided-power operator contracts the coaction against the `n`-th coefficient
functional of `R[s]` pulled back along `x`. -/
theorem dividedPower_apply (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ) (v : V) :
    dividedPower V x n v =
      _root_.LinearMap.tensorComponent (coeff R n ∘ₗ x.toLinearMap)
        (Comodule.coact (R := R) (C := C) v) :=
  Comodule.coactComponent_apply _ v

/-- The divided-power operators of `x` are the divided-power components of the coaction of the
comodule corestricted along `x`. -/
theorem dividedPower_eq_coactComponent (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ) :
    letI : Comodule R (SymmetricAlgebra R R) V := Comodule.Corestrict (M := V) x
    dividedPower V x n = coactComponent R V n := by
  let : Comodule R (SymmetricAlgebra R R) V := Comodule.Corestrict (M := V) x
  ext v
  rw [dividedPower_apply, coactComponent_apply, Comodule.corestrict_coact_apply,
    _root_.LinearMap.tensorComponent_map, LinearMap.id_apply]

/-- The `n`-th divided-power operator of `x` is the action of the `n`-th coefficient functional
of `R[s]`, pulled back along `x` to the convolution algebra of `C`. -/
theorem dividedPower_eq_convolutionAction (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ) :
    dividedPower V x n =
      Comodule.convolutionAction (M := V) (x.convPrecomp (WithConv.toConv (coeff R n))) := by
  ext v
  rw [dividedPower_apply, Comodule.convolutionAction_apply]
  simp

/-- **The divided-power operators of a coalgebra morphism `x` to the coordinate algebra of `𝔾ₐ`
are a locally finite divided-power family**: `E⁽⁰⁾ = 1`, `E⁽ⁱ⁾ E⁽ʲ⁾ = (i + j choose i) E⁽ⁱ⁺ʲ⁾`,
and each vector is killed by all but finitely many `E⁽ⁿ⁾`. -/
theorem isDividedPowerFamily_dividedPower (x : C →ₗc[R] SymmetricAlgebra R R) :
    IsDividedPowerFamily (dividedPower V x) := by
  let : Comodule R (SymmetricAlgebra R R) V := Comodule.Corestrict (M := V) x
  rw [funext (dividedPower_eq_coactComponent V x)]
  exact isDividedPowerFamily_coactComponent R V

/-- The zeroth divided-power operator of `x` is the identity. -/
@[simp]
theorem dividedPower_zero (x : C →ₗc[R] SymmetricAlgebra R R) : dividedPower V x 0 = 1 :=
  (isDividedPowerFamily_dividedPower V x).zero

variable {V} in
/-- **The divided-power operators of `x` compose by the binomial rule**
`E⁽ⁱ⁾ E⁽ʲ⁾ = (i + j choose i) E⁽ⁱ⁺ʲ⁾`. -/
@[simp]
theorem dividedPower_dividedPower (x : C →ₗc[R] SymmetricAlgebra R R) (i j : ℕ) (v : V) :
    dividedPower V x i (dividedPower V x j v) =
      ((i + j).choose i) • dividedPower V x (i + j) v :=
  (isDividedPowerFamily_dividedPower V x).apply_apply i j v

/-- The divided-power operators of the identity of `𝔾ₐ` are the divided-power components of the
coaction. -/
@[simp]
theorem dividedPower_id (V : Type w) [AddCommMonoid V] [Module R V]
    [Comodule R (SymmetricAlgebra R R) V] (n : ℕ) :
    dividedPower V (CoalgHom.id R (SymmetricAlgebra R R)) n = coactComponent R V n := by
  ext v
  rw [dividedPower_apply, coactComponent_apply]
  simp

variable {V} in
/-- A morphism of comodules commutes with the divided-power operators. -/
theorem _root_.TauCeti.Comodule.Hom.map_dividedPower {W : Type*} [AddCommMonoid W] [Module R W]
    [Comodule R C W] (f : Comodule.Hom R C V W) (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ)
    (v : V) : f (dividedPower V x n v) = dividedPower W x n (f v) :=
  f.map_coactComponent _ v

end DividedPower

section Points

variable {H : Type w} [Semiring H] [Bialgebra R H] (V) [Comodule R H V]
variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- **A point of `𝔾ₐ` acts through the divided-power operators.** For a
homomorphism `x : 𝔾ₐ → G` and a point `g` of `𝔾ₐ` with parameter `b = g (ι R R 1)`, the point `x(g)`
of `G` sends `a ⊗ v` to `∑ₙ a bⁿ ⊗ E⁽ⁿ⁾ v`, a sum with finitely many nonzero terms. -/
theorem endOfPoint_comp_tmul_eq_finsum (x : H →ₐc[R] SymmetricAlgebra R R)
    (g : SymmetricAlgebra R R →ₐ[R] A) (a : A) (v : V) :
    Comodule.endOfPoint V (g.comp (x : H →ₐ[R] SymmetricAlgebra R R)) (a ⊗ₜ[R] v) =
      ∑ᶠ n, (a * g (ι R R 1) ^ n) ⊗ₜ[R] dividedPower V x.toCoalgHom n v := by
  let : Comodule R (SymmetricAlgebra R R) V := Comodule.Corestrict (M := V) x.toCoalgHom
  have hN (n : ℕ) : coactDecomposition R V v n = dividedPower V x.toCoalgHom n v := by
    rw [coactDecomposition_apply, dividedPower_eq_coactComponent]
  rw [← Comodule.endOfPoint_corestrict x g, endOfPoint_tmul_eq_sum, Finsupp.sum,
    finsum_eq_sum_of_support_subset]
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [hN]
  · intro n hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hN]
    exact fun h0 ↦ hn (by simp only [h0, TensorProduct.tmul_zero])

end Points

section Exponential

variable {R : Type u} [CommSemiring R] (V : Type v) [AddCommGroup V] [Module R V]
variable {H : Type w} [Semiring H] [Bialgebra R H] [Comodule R H V]
variable {A : Type*} [CommRing A] [Algebra R A] [Module ℚ (A ⊗[R] V)]

/-- **A point of `𝔾ₐ` acts by an exponential.** Let `x : 𝔾ₐ → G` be a homomorphism
whose first divided-power operator `E = E⁽¹⁾` on a representation `V` of `G` is nilpotent. If
`A ⊗[R] V` is a `ℚ`-module, then the image in `G` of the point `g` of `𝔾ₐ` with parameter
`b = g (ι R R 1)` acts on it by `exp (b • E)`. -/
theorem endOfPoint_comp_eq_exp (x : H →ₐc[R] SymmetricAlgebra R R)
    (hx : IsNilpotent (dividedPower V x.toCoalgHom 1)) (g : SymmetricAlgebra R R →ₐ[R] A) :
    Comodule.endOfPoint V (g.comp (x : H →ₐ[R] SymmetricAlgebra R R)) =
      IsNilpotent.exp (g (ι R R 1) • (dividedPower V x.toCoalgHom 1).baseChange A) := by
  obtain ⟨k, hk⟩ := hx
  have hpow (n : ℕ) (a : A) (v : V) :
      ((g (ι R R 1) • (dividedPower V x.toCoalgHom 1).baseChange A) ^ n) (a ⊗ₜ[R] v) =
        (n ! : ℚ) • ((a * g (ι R R 1) ^ n) ⊗ₜ[R] dividedPower V x.toCoalgHom n v) := by
    rw [smul_pow, ← LinearMap.baseChange_pow, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      (isDividedPowerFamily_dividedPower V x.toCoalgHom).apply_one_pow]
    simp [TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul, mul_assoc, mul_comm,
      mul_left_comm]
  have hzero : (g (ι R R 1) • (dividedPower V x.toCoalgHom 1).baseChange A) ^ k = 0 := by
    rw [smul_pow, ← LinearMap.baseChange_pow, hk, LinearMap.baseChange_zero, smul_zero]
  refine TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_
  rw [endOfPoint_comp_tmul_eq_finsum, IsNilpotent.exp_eq_sum hzero, LinearMap.sum_apply]
  have hterm (n : ℕ) : (a * g (ι R R 1) ^ n) ⊗ₜ[R] dividedPower V x.toCoalgHom n v =
      ((n ! : ℚ)⁻¹ • (g (ι R R 1) • (dividedPower V x.toCoalgHom 1).baseChange A) ^ n)
        (a ⊗ₜ[R] v) := by
    rw [LinearMap.smul_apply, hpow, inv_smul_smul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
  simp only [hterm]
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra! h
  exact hn (by simp only [pow_eq_zero_of_le h hzero, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_zero])

end Exponential

end TauCeti.AdditiveGroup
