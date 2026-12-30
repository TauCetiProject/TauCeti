/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Data.Matrix.Block
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Parahoric
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.GaussFiltration
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# The twisted action of a Frobenius cycle on forms, and conditions on translates

Let `T` be a Frobenius cycle with `N` letters from a local ring `W` to a commutative ring `R`.
The group `GL_k(W)` acts on polynomials over `R` in the variables `x (b, s)`, `b : Fin k`,
`s : ZMod N`, by the `R`-algebra maps sending `x (c, s)` to `∑ b, (g_s) b c • x (b, s)`, where
`g_s = T.letterMatrix s g` is the letter matrix of `g` (`ι s` of `g` on the even letters, of its
inverse transpose on the odd ones). A form of degree `n` in each letter is a vector indexed by
the exponents `Exponent N k n`, and `letterRep n g` is the matrix of the action of `g` on such
forms. The conditions on translates cut out the forms all of whose translates by a Levi subgroup
have their coefficients at given exponents in a given ideal; the defect conditions and the deep
forms are two instances.

## Main definitions

* `TauCeti.FrobeniusCycle.twistedAction`: the twisted action of `GL_k(W)` on
  `MvPolynomial (Fin k × ZMod N) R`, as a monoid homomorphism to its algebra endomorphisms.
* `TauCeti.FrobeniusCycle.Exponent`, `TauCeti.FrobeniusCycle.exponentEquivFunSym`,
  `TauCeti.FrobeniusCycle.formToMvPolynomial`: the exponents of degree `n` in each letter, their
  equivalence with letterwise multisets, and the polynomial of a form.
* `TauCeti.FrobeniusCycle.letterDegree`: the degree in each letter, as a weight with values in
  `ZMod N → ℕ`.
* `TauCeti.FrobeniusCycle.letterRep`: the matrix `ρ_n(g)` of the action on forms of degree `n`
  in each letter, as a monoid homomorphism.
* `TauCeti.FrobeniusCycle.blockLetterRep`: the matrix on forms of degree `n` in each letter of
  acting by a family of `k × k` matrices, one per letter.
* `TauCeti.FrobeniusCycle.realDepthWeight`: weight one on deep variables and zero elsewhere,
  for Gauss filtrations indexed by real levels.
* `TauCeti.FrobeniusCycle.translatesIn`, `TauCeti.FrobeniusCycle.defectConditions`,
  `TauCeti.FrobeniusCycle.deepForms`: forms all of whose Levi translates have the coefficients
  at a set of exponents in an ideal.

## Main results

* `TauCeti.FrobeniusCycle.twistedAction_X`, `TauCeti.FrobeniusCycle.twistedAction_X_eq_sum_C_mul`,
  `TauCeti.FrobeniusCycle.commute_twistedAction_expand`,
  `TauCeti.FrobeniusCycle.twistedAction_expand`: the action on a variable, the second
  through `g` at even and its inverse transpose at odd letters, and commutation (as `Commute` and
  pointwise) with variable expansion `x ↦ x ^ T.q ^ j` in characteristic `T.p`.
* `TauCeti.FrobeniusCycle.card_exponent`: the number of exponents of degree `n` in each letter.
* `TauCeti.FrobeniusCycle.mul_sum_exponent_apply`: every variable has the mean exponent `n / k`.
* `TauCeti.FrobeniusCycle.isWeightedHomogeneous_twistedAction`: the action preserves the degree
  in each letter.
* `TauCeti.FrobeniusCycle.isWeightedHomogeneous_twistedAction_of_mem_leviSubgroup`: the two-block
  Levi action preserves homogeneity for the depth weight.
* `TauCeti.FrobeniusCycle.isWeightedHomogeneous_formToMvPolynomial`,
  `TauCeti.FrobeniusCycle.eq_formToMvPolynomial_of_isWeightedHomogeneous`,
  `TauCeti.FrobeniusCycle.expand_formToMvPolynomial`: the polynomials of forms are exactly the
  polynomials of degree `n` in each letter, and their expansion by `m`.
* `TauCeti.FrobeniusCycle.isWeightedHomogeneous_polynomialAction_blockDiagonal`,
  `TauCeti.FrobeniusCycle.polynomialAction_blockDiagonal_formToMvPolynomial`: the action of a
  family of matrices, one per letter, preserves the degree in each letter, and `blockLetterRep`
  is its matrix on forms.
* `TauCeti.FrobeniusCycle.twistedAction_formToMvPolynomial`: `letterRep n g` is the matrix of
  the twisted action on forms of degree `n` in each letter.
* `TauCeti.FrobeniusCycle.map_twistedAction`, `TauCeti.FrobeniusCycle.map_letterRep`: changing
  the coefficients along `f : R →+* S` takes the action of the cycle to that of `T.map f`.
* `TauCeti.FrobeniusCycle.blockLetterRep_one`, `TauCeti.FrobeniusCycle.blockLetterRep_mul`,
  `TauCeti.FrobeniusCycle.blockLetterRep_map`,
  `TauCeti.FrobeniusCycle.blockLetterRep_eq_prod_coeff`,
  `TauCeti.FrobeniusCycle.blockLetterRep_letterMatrix`,
  `TauCeti.FrobeniusCycle.blockLetterRep_diagonal_depth`,
  `TauCeti.FrobeniusCycle.totalDegree_blockLetterRep_le`: monoid, base-change, factorization,
  compatibility, depth-diagonal, and degree-bound properties of the general letterwise matrix
  action on forms.
* `TauCeti.FrobeniusCycle.letterRep_mulVec_mem_translatesIn`: the conditions on translates by
  the Levi subgroup of `τ` are stable under that subgroup.
* `TauCeti.FrobeniusCycle.translatesIn_mono`, `TauCeti.FrobeniusCycle.defectConditions_mono`,
  `TauCeti.FrobeniusCycle.deepForms_anti`: monotonicity in the ideal, the set of exponents, the
  defect bound and the depth.
* `TauCeti.FrobeniusCycle.mem_deepForms_iff_forall_coset_representatives`: in characteristic
  `p`, testing depth of translates needs only one test per right parahoric coset.

## References

* The formal proof whose route the definitions of this file belong to: the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  `New/UpperBound/ElementaryDivisors/TwistingData.lean`; the definitions here correspond to
  `New.FrobeniusCycle.letterRep`, `New.FrobeniusCycle.translatesIn`,
  `New.FrobeniusCycle.defectConditions` and `New.FrobeniusCycle.deepForms` there.
  `TauCeti.FrobeniusCycle.twistedAction_X_eq_sum_C_mul` is adapted from the file
  `New/UpperBound/ElementaryDivisors/RootLemma.lean` there (Apache 2.0, Copyright 2026 Anthropic,
  PBC).
* The parahoric depth test is used in
  `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd` in
  `New/UpperBound/ElementaryDivisors/Edges.lean` at the same revision.
* `TauCeti.FrobeniusCycle.commute_twistedAction_expand` and
  `TauCeti.FrobeniusCycle.expand_formToMvPolynomial` are adapted from
  `New.FrobeniusCycle.polyAction_commute_expand` and its helpers in
  `New/UpperBound/ElementaryDivisors/DefectCount.lean` at the same revision (commit `72fead1`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MvPolynomial Matrix TauCeti.GeneralLinear IsLocalRing

namespace TauCeti.FrobeniusCycle

variable {W : Type*} [CommRing W] [IsLocalRing W] {R : Type*} [CommRing R] {N : ℕ}
  (T : FrobeniusCycle W R N) {k : ℕ}

/-! ### The twisted action on polynomials -/

/-- The twisted action of `g ∈ GL_k(W)` on polynomials in the variables `x (b, s)`: the
`R`-algebra map sending `x (c, s)` to `∑ b, (g_s) b c • x (b, s)` (`twistedAction_X`), that is,
the substitution of standard vectors by the block diagonal matrix with the blocks
`g_s = T.letterMatrix s g` (`twistedAction_apply`). -/
noncomputable def twistedAction :
    GL (Fin k) W →* (MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) R) :=
  letI := T.neZero
  { toFun g := polynomialAction (blockDiagonal fun s ↦ T.letterMatrix s g)
    map_one' := by
      simp only [map_one]
      rw [← Pi.one_def, blockDiagonal_one, polynomialAction_one]
      -- `1` in the monoid of algebra endomorphisms is the identity
      rfl
    map_mul' g h := by
      simp only [map_mul]
      rw [blockDiagonal_mul, polynomialAction_mul]
      -- multiplication in the monoid of algebra endomorphisms is composition
      rfl }

/-- The twisted action is the substitution of standard vectors by the block diagonal matrix of
the letter matrices. -/
theorem twistedAction_apply [NeZero N] (g : GL (Fin k) W) :
    T.twistedAction g = polynomialAction (blockDiagonal fun s ↦ T.letterMatrix s g) :=
  (rfl)

/-- Acting by `g` after acting by `g⁻¹` gives back the original polynomial. -/
@[simp]
theorem twistedAction_apply_inv_apply (g : GL (Fin k) W) (p : MvPolynomial (Fin k × ZMod N) R) :
    T.twistedAction g (T.twistedAction g⁻¹ p) = p := by
  rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgHom.one_apply]

/-- Acting by `g⁻¹` after acting by `g` gives back the original polynomial. -/
@[simp]
theorem twistedAction_inv_apply_apply (g : GL (Fin k) W) (p : MvPolynomial (Fin k × ZMod N) R) :
    T.twistedAction g⁻¹ (T.twistedAction g p) = p := by
  simpa only [inv_inv] using T.twistedAction_apply_inv_apply g⁻¹ p

/-- The twisted action on a variable. -/
@[simp]
theorem twistedAction_X (g : GL (Fin k) W) (c : Fin k) (s : ZMod N) :
    T.twistedAction g (X (c, s)) = ∑ b, T.letterMatrix s g b c • X (b, s) := by
  have := T.neZero
  simp [twistedAction_apply, blockDiagonal_apply, Fintype.sum_prod_type, smul_eq_C_mul,
    apply_ite C, ite_mul]

/-- The action on a variable, through `g` at even and its inverse transpose at odd letters. -/
theorem twistedAction_X_eq_sum_C_mul (g : GL (Fin k) W) (z : Fin k × ZMod N) :
    T.twistedAction g (X z) = ∑ b, C (T.ι z.2
      ((if T.isEven z.2 then g else GeneralLinearGroup.inverseTranspose g : GL (Fin k) W) b z.1)) *
        X (b, z.2) := by
  obtain ⟨c, s⟩ := z
  rw [twistedAction_X]
  cases h : T.isEven s <;> simp [h, GeneralLinearGroup.coe_inverseTranspose, smul_eq_C_mul]

/-- The twisted action does not raise the total degree. -/
theorem totalDegree_twistedAction_le (g : GL (Fin k) W) (f : MvPolynomial (Fin k × ZMod N) R) :
    (T.twistedAction g f).totalDegree ≤ f.totalDegree := by
  have := T.neZero
  rw [twistedAction_apply]
  exact totalDegree_polynomialAction_le _ f

/-- In characteristic `T.p`, the twisted action `T.twistedAction g` commutes with variable
expansion `x ↦ x ^ m` for every power `m = T.q ^ j`. -/
theorem commute_twistedAction_expand [CharP R T.p] {m j : ℕ} (hm : m = T.q ^ j)
    (g : GL (Fin k) W) :
    Commute (T.twistedAction g) (expand m) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  have hpow : m = T.p ^ (T.e * (N * j)) := by
    rw [hm, T.q_def, T.P_def, ← pow_mul, ← pow_mul]
  have hfixed (s : ZMod N) (y : W) : T.ι s y ^ m = T.ι s y := by
    rw [hm, T.ι_pow_q_pow]
  refine MvPolynomial.algHom_ext fun ⟨c, s⟩ ↦ ?_
  rw [AlgHom.mul_apply, AlgHom.mul_apply, expand_X, map_pow, T.twistedAction_X_eq_sum_C_mul,
    map_sum, hpow, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_pow, ← C_pow, ← hpow, hfixed, map_mul, expand_C, expand_X]

/-- In characteristic `T.p`, the twisted action `T.twistedAction g` commutes pointwise with
variable expansion `x ↦ x ^ T.q ^ j`. -/
@[simp]
theorem twistedAction_expand [CharP R T.p] (j : ℕ) (g : GL (Fin k) W)
    (f : MvPolynomial (Fin k × ZMod N) R) :
    T.twistedAction g (expand (T.q ^ j) f) = expand (T.q ^ j) (T.twistedAction g f) := by
  simpa only [AlgHom.mul_apply] using
    AlgHom.congr_fun (T.commute_twistedAction_expand rfl g).eq f

/-! ### Forms of degree `n` in each letter -/

/-- The exponents of degree `n` in each letter: the monomials `x ^ β` in the variables
`x (b, s)` with `∑ b, β (b, s) = n` for every letter `s`. -/
abbrev Exponent (N k n : ℕ) : Type := {β : Fin k × ZMod N →₀ ℕ // ∀ s, ∑ b, β (b, s) = n}

variable {n : ℕ}

/-- If there is an exponent of positive degree in each letter, there are finitely many letters:
every letter carries a variable of the finite support. -/
private theorem finite_zMod_of_exponent (hn : 0 < n) (β : Exponent N k n) : Finite (ZMod N) := by
  have h : ∀ s, ∃ b, (b, s) ∈ β.val.support := fun s ↦ by
    by_contra! h
    have h0 : ∑ b, β.val (b, s) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finsupp.notMem_support_iff.mp (h b)
    have := β.property s
    omega
  choose b hb using h
  exact Finite.of_injective (fun s ↦ (⟨(b s, s), hb s⟩ : β.val.support))
    fun s t hst ↦ congrArg (fun x : β.val.support ↦ x.val.2) hst

instance : Finite (Exponent N k n) := by
  rcases isEmpty_or_nonempty (Exponent N k n) with h | h
  · infer_instance
  obtain ⟨β₀⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- in degree `0` the only exponent is `0`
    have : Subsingleton (Exponent N k 0) := ⟨fun β γ ↦ Subtype.ext (Finsupp.ext fun x ↦ by
      rw [(Finset.sum_eq_zero_iff.mp (β.property x.2)) x.1 (Finset.mem_univ _),
        (Finset.sum_eq_zero_iff.mp (γ.property x.2)) x.1 (Finset.mem_univ _)])⟩
    infer_instance
  have := finite_zMod_of_exponent hn β₀
  -- an exponent is determined by its values, which are at most `n`
  refine Finite.of_injective (fun (β : Exponent N k n) (x : Fin k × ZMod N) ↦
    (⟨β.val x, Nat.lt_succ_of_le ?_⟩ : Fin (n + 1)))
    fun β γ h ↦ Subtype.ext (Finsupp.ext fun x ↦ by simpa using congrFun h x)
  exact (Finset.single_le_sum (f := fun b ↦ β.val (b, x.2)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ x.1)).trans_eq (β.property x.2)

noncomputable instance : Fintype (Exponent N k n) := Fintype.ofFinite _

/-- Two exponents with the same values are equal. -/
@[ext]
theorem Exponent.ext {β γ : Exponent N k n} (h : ∀ x, β.val x = γ.val x) : β = γ :=
  Subtype.ext (Finsupp.ext h)

/-- Exponents of degree `n` in each letter are equivalent to families of size-`n` multisets on
`Fin k`, one for each letter `s : ZMod N`. -/
noncomputable def exponentEquivFunSym {N : ℕ} [NeZero N] (k n : ℕ) :
    Exponent N k n ≃ (ZMod N → Sym (Fin k) n) :=
  { toFun := fun β s ↦ (Sym.equivNatSumOfFintype (Fin k) n).symm
      ⟨fun b ↦ β.val (b, s), β.property s⟩
    invFun := fun β ↦ ⟨Finsupp.equivFunOnFinite.symm fun p ↦
        (Sym.equivNatSumOfFintype (Fin k) n (β p.2)).val p.1,
      fun s ↦ by simp⟩
    left_inv := fun β ↦ Exponent.ext fun ⟨b, s⟩ ↦ by simp
    right_inv := fun β ↦ funext fun s ↦ (Sym.equivNatSumOfFintype (Fin k) n).injective (by
      apply Subtype.ext
      funext b
      simp) }

/-- The entry of `(exponentEquivFunSym k n).symm f` at `(b, s)` is the multiplicity of `b` in
`f s`. -/
@[simp]
theorem exponentEquivFunSym_symm_apply_val {N : ℕ} [NeZero N] (k n : ℕ)
    (f : ZMod N → Sym (Fin k) n) (b : Fin k) (s : ZMod N) :
    ((exponentEquivFunSym k n).symm f).val (b, s) = Multiset.count b (f s : Multiset (Fin k)) := by
  simp [exponentEquivFunSym, Sym.equivNatSumOfFintype, Sym.coe_equivNatSum_apply_apply]

/-- The multiplicity of `b` in `exponentEquivFunSym k n β s` is `β.val (b, s)`. -/
@[simp]
theorem count_exponentEquivFunSym_apply {N : ℕ} [NeZero N] (k n : ℕ)
    (β : Exponent N k n) (s : ZMod N) (b : Fin k) :
    Multiset.count b (exponentEquivFunSym k n β s : Multiset (Fin k)) = β.val (b, s) := by
  rw [← exponentEquivFunSym_symm_apply_val, Equiv.symm_apply_apply]

/-- The exponents of block degree `n` are independently counted by stars and bars in
each letter. -/
theorem card_exponent {N : ℕ} [NeZero N] (k n : ℕ) :
    Fintype.card (Exponent N (k + 1) n) = (n + k).choose k ^ N := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (exponentEquivFunSym (k + 1) n), Nat.card_fun,
    Sym.natCard_sym_eq_choose, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  have h : k + 1 + n - 1 = n + k := by omega
  rw [h, Nat.choose_symm_add]

/-- Every variable has the same mean exponent over the exponents of degree `n` in each letter:
`k * ∑ β, β x = n * #Exp(N, k, n)`. -/
theorem mul_sum_exponent_apply (n : ℕ) (x : Fin k × ZMod N) :
    k * ∑ β : Exponent N k n, β.val x = n * Fintype.card (Exponent N k n) := by
  have h_symm (a b : Fin k) (s : ZMod N) :
      ∑ β : Exponent N k n, β.val (a, s) = ∑ β : Exponent N k n, β.val (b, s) := by
    let σ : Fin k × ZMod N ≃ Fin k × ZMod N := (Equiv.swap a b).prodCongr (Equiv.refl _)
    have hσ (β : Fin k × ZMod N →₀ ℕ) (t : ZMod N) :
        ∑ c, Finsupp.equivMapDomain σ β (c, t) = ∑ c, β (c, t) := by
      simpa [σ] using Equiv.sum_comp (Equiv.swap a b) fun c ↦ β (c, t)
    let e : Exponent N k n ≃ Exponent N k n :=
      { toFun := fun β ↦ ⟨Finsupp.equivMapDomain σ β.val, fun t ↦ (hσ _ t).trans (β.prop t)⟩
        invFun := fun β ↦ ⟨Finsupp.equivMapDomain σ β.val, fun t ↦ (hσ _ t).trans (β.prop t)⟩
        left_inv := fun β ↦ Exponent.ext fun ⟨c, t⟩ ↦ by simp [σ]
        right_inv := fun β ↦ Exponent.ext fun ⟨c, t⟩ ↦ by simp [σ] }
    calc ∑ β : Exponent N k n, β.val (a, s)
        = ∑ β : Exponent N k n, (e β).val (a, s) := (e.sum_comp fun β ↦ β.val (a, s)).symm
      _ = ∑ β : Exponent N k n, β.val (b, s) := by simp [e, σ]
  calc k * ∑ β : Exponent N k n, β.val x
      = ∑ b : Fin k, ∑ β : Exponent N k n, β.val (b, x.2) := by
        rw [Finset.sum_congr rfl fun b _ ↦ h_symm b x.1 x.2]
        simp
    _ = ∑ _β : Exponent N k n, n := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ ↦ β.prop x.2
    _ = n * Fintype.card (Exponent N k n) := by simp [mul_comm]

/-- The degree in each letter, as a weight with values in `ZMod N → ℕ`: the variable `x (b, s)`
has the weight `Pi.single s 1`, so that a polynomial is weighted homogeneous of weight `m` for
`letterDegree` if and only if it has degree `m s` in the variables of each letter `s`
(`weight_letterDegree`). -/
def letterDegree (x : Fin k × ZMod N) : ZMod N → ℕ := Pi.single x.2 1

/-- The weight of an exponent for `letterDegree` is its family of degrees in the letters. -/
theorem weight_letterDegree (β : Fin k × ZMod N →₀ ℕ) :
    Finsupp.weight letterDegree β = fun s ↦ ∑ b, β (b, s) := by
  classical
  induction β using Finsupp.induction with
  | zero => ext; simp
  | single_add x m β _ _ ih =>
    ext s
    rw [map_add, Pi.add_apply, ih]
    simp [Finsupp.weight_single, letterDegree, Pi.single_apply, Finsupp.single_apply,
      Finset.sum_add_distrib, Prod.ext_iff, eq_comm, ite_and]

section Semiring

variable {A : Type*} [CommSemiring A]

/-- The polynomial `∑ β, F β • x ^ β` of a form of degree `n` in each letter. -/
noncomputable def formToMvPolynomial (F : Exponent N k n → A) :
    MvPolynomial (Fin k × ZMod N) A :=
  ∑ β, monomial β.val (F β)

/-- The polynomial of the zero form is zero. -/
@[simp]
theorem formToMvPolynomial_zero :
    formToMvPolynomial (0 : Exponent N k n → A) = 0 := by
  simp [formToMvPolynomial]

/-- The coefficient of the polynomial of a form at an exponent is the entry of the form. -/
@[simp]
theorem coeff_formToMvPolynomial (F : Exponent N k n → A) (β : Exponent N k n) :
    (formToMvPolynomial F).coeff β.val = F β := by
  classical
  simp [formToMvPolynomial, coeff_monomial, Subtype.val_inj]

/-- The polynomial of a form has degree `n` in the variables of each letter. -/
theorem isWeightedHomogeneous_formToMvPolynomial (F : Exponent N k n → A) :
    IsWeightedHomogeneous letterDegree (formToMvPolynomial F) fun _ ↦ n :=
  IsWeightedHomogeneous.sum _ _ _ fun β _ ↦
    isWeightedHomogeneous_monomial _ _ _ (by rw [weight_letterDegree]; exact funext β.property)

/-- The polynomial of a form has no monomial outside the exponents of degree `n` in each
letter. -/
@[simp]
theorem coeff_formToMvPolynomial_eq_zero (F : Exponent N k n → A)
    {α : Fin k × ZMod N →₀ ℕ} (hα : ¬∀ s, ∑ b, α (b, s) = n) :
    (formToMvPolynomial F).coeff α = 0 :=
  (isWeightedHomogeneous_formToMvPolynomial F).coeff_eq_zero α fun h ↦
    hα fun s ↦ by simpa [weight_letterDegree] using congrFun h s

/-- A supported monomial of a form comes from a per-letter exponent with nonzero coefficient. -/
theorem exists_of_mem_support_formToMvPolynomial {F : Exponent N k n → A}
    {α : Fin k × ZMod N →₀ ℕ} (hα : α ∈ (formToMvPolynomial F).support) :
    ∃ β : Exponent N k n, β.val = α ∧ F β ≠ 0 := by
  have hne := mem_support_iff.mp hα
  have hdeg : ∀ s, ∑ b, α (b, s) = n := by
    by_contra h
    exact hne (coeff_formToMvPolynomial_eq_zero F h)
  exact ⟨⟨α, hdeg⟩, rfl, by simpa only [coeff_formToMvPolynomial F ⟨α, hdeg⟩] using hne⟩

/-- A polynomial of degree `n` in the variables of each letter is the polynomial of the form of
its coefficients at the exponents. -/
theorem eq_formToMvPolynomial_of_isWeightedHomogeneous {φ : MvPolynomial (Fin k × ZMod N) A}
    (hφ : IsWeightedHomogeneous letterDegree φ fun _ ↦ n) :
    φ = formToMvPolynomial fun β : Exponent N k n ↦ φ.coeff β.val := by
  ext α
  by_cases hα : ∀ s, ∑ b, α (b, s) = n
  · exact (coeff_formToMvPolynomial (fun β : Exponent N k n ↦ φ.coeff β.val) ⟨α, hα⟩).symm
  · rw [coeff_formToMvPolynomial_eq_zero _ hα]
    exact hφ.coeff_eq_zero α fun h ↦ hα fun s ↦ by simpa [weight_letterDegree] using congrFun h s

/-- A form is determined by its polynomial. -/
theorem formToMvPolynomial_injective :
    Function.Injective (formToMvPolynomial : (Exponent N k n → A) → _) := fun F G h ↦
  funext fun β ↦ by rw [← coeff_formToMvPolynomial F β, h, coeff_formToMvPolynomial]

/-- Expanding a form's polynomial by `m` scales every exponent by `m`. -/
theorem expand_formToMvPolynomial (n m : ℕ) (G : Exponent N k n → A) :
    expand m (formToMvPolynomial G) = ∑ δ : Exponent N k n, monomial (m • δ.val) (G δ) := by
  simp only [formToMvPolynomial, map_sum, expand_monomial]

end Semiring

/-! ### Letterwise matrix action on forms -/

section BlockLetterRep

variable {S : Type*} [CommSemiring S]

/-- The matrix on forms of degree `n` in each letter of acting by a family of `k × k` matrices
`M : ZMod N → Matrix (Fin k) (Fin k) S`, one for each letter. Its `(α, β)` entry is the
coefficient of `x ^ α` in the image of `x ^ β` under `polynomialAction (blockDiagonal M)`. -/
noncomputable def blockLetterRep [NeZero N] (n : ℕ) (M : ZMod N → Matrix (Fin k) (Fin k) S) :
    Matrix (Exponent N k n) (Exponent N k n) S :=
  Matrix.of fun α β ↦ (polynomialAction (blockDiagonal M) (monomial β.val 1)).coeff α.val

/-- The `(α, β)` entry of `blockLetterRep n M` is the coefficient of `x ^ α` in the image of
`x ^ β`. -/
@[simp]
theorem blockLetterRep_apply [NeZero N] (n : ℕ) (M : ZMod N → Matrix (Fin k) (Fin k) S)
    (α β : Exponent N k n) :
    blockLetterRep n M α β =
      (polynomialAction (blockDiagonal M) (monomial β.val 1)).coeff α.val :=
  (rfl)

/-- The identity family acts as the identity matrix on forms. -/
@[simp]
theorem blockLetterRep_one [NeZero N] (n : ℕ) :
    blockLetterRep n (fun _ : ZMod N ↦ (1 : Matrix (Fin k) (Fin k) S)) = 1 := by
  classical
  ext α β
  rw [blockLetterRep_apply, polynomialAction_blockDiagonal_one]
  simp [coeff_monomial, Matrix.one_apply, Subtype.val_inj]

/-- The action of a family of matrices, one for each letter, preserves the degree in each letter:
it sends a polynomial of degree `m s` in the variables of each letter `s` to such a polynomial. -/
theorem isWeightedHomogeneous_polynomialAction_blockDiagonal [NeZero N]
    (M : ZMod N → Matrix (Fin k) (Fin k) S) {φ : MvPolynomial (Fin k × ZMod N) S} {m : ZMod N → ℕ}
    (hφ : IsWeightedHomogeneous letterDegree φ m) :
    IsWeightedHomogeneous letterDegree (polynomialAction (blockDiagonal M) φ) m := by
  rw [aeval_unique (polynomialAction (blockDiagonal M))]
  refine hφ.aeval fun ⟨c, s⟩ ↦ ?_
  -- a variable goes to a linear form in the variables of the same letter
  rw [Function.comp_apply, polynomialAction_blockDiagonal_X]
  exact IsWeightedHomogeneous.sum _ _ _ fun b _ ↦
    (isWeightedHomogeneous_X S letterDegree (b, s)).C_mul _

/-- `blockLetterRep n M` is the matrix of `polynomialAction (blockDiagonal M)` on forms of degree
`n` in each letter. -/
theorem polynomialAction_blockDiagonal_formToMvPolynomial [NeZero N]
    (M : ZMod N → Matrix (Fin k) (Fin k) S) (F : Exponent N k n → S) :
    polynomialAction (blockDiagonal M) (formToMvPolynomial F) =
      formToMvPolynomial (blockLetterRep n M *ᵥ F) := by
  rw [eq_formToMvPolynomial_of_isWeightedHomogeneous
    (isWeightedHomogeneous_polynomialAction_blockDiagonal M
      (isWeightedHomogeneous_formToMvPolynomial F))]
  congr 1
  ext α
  have hmono (β : Exponent N k n) : monomial β.val (F β) = F β • monomial β.val (1 : S) := by
    simp [smul_monomial]
  simp only [formToMvPolynomial, map_sum, hmono, map_smul, coeff_sum]
  simp only [smul_eq_C_mul, coeff_C_mul, Matrix.mulVec, dotProduct, blockLetterRep_apply, mul_comm]

/-- `blockLetterRep` turns letterwise matrix multiplication into matrix multiplication on forms. -/
theorem blockLetterRep_mul [NeZero N] (n : ℕ) (M M' : ZMod N → Matrix (Fin k) (Fin k) S) :
    blockLetterRep n (fun s ↦ M s * M' s) = blockLetterRep n M * blockLetterRep n M' := by
  refine Matrix.mulVec_injective (funext fun F ↦ formToMvPolynomial_injective ?_)
  simp only [← mulVec_mulVec, ← polynomialAction_blockDiagonal_formToMvPolynomial,
    blockDiagonal_mul, polynomialAction_mul_apply]

/-- Applying a ring homomorphism commutes with `blockLetterRep`. -/
theorem blockLetterRep_map [NeZero N] {S' : Type*} [CommSemiring S'] (f : S →+* S') (n : ℕ)
    (M : ZMod N → Matrix (Fin k) (Fin k) S) :
    (blockLetterRep n M).map f = blockLetterRep n (fun s ↦ (M s).map f) := by
  ext α β
  simp only [Matrix.map_apply, blockLetterRep_apply, ← coeff_map, map_polynomialAction,
    map_monomial, map_one, Matrix.blockDiagonal_map M f (map_zero f)]

/-- `blockLetterRep n M` factors as the product over letters `s : ZMod N` of the one-letter
`polynomialAction` coefficients. -/
theorem blockLetterRep_eq_prod_coeff [NeZero N] (n : ℕ)
    (M : ZMod N → Matrix (Fin k) (Fin k) S) (α β : Exponent N k n) :
    blockLetterRep n M α β =
      ∏ s : ZMod N, (polynomialAction (M s)
        (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ β.val (i, s)) 1)).coeff
        (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ α.val (i, s)) := by
  classical
  rw [blockLetterRep_apply]
  have hcurry (s : ZMod N) :
      (β.val.mapDomain Prod.swap).curry s =
        Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ β.val (i, s) := by
    ext i
    rw [Finsupp.curry_apply, show (s, i) = Prod.swap (i, s) from rfl,
      Finsupp.mapDomain_apply_of_injective Prod.swap_injective]
    simp
  have hmono : (monomial β.val (1 : S)) =
      ∏ s : ZMod N, MvPolynomial.rename (fun i : Fin k ↦ (i, s))
        (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ β.val (i, s)) 1) := by
    have h := congrArg (rename Prod.swap)
      (MvPolynomial.monomial_eq_prod_rename_curry (R := S) (β.val.mapDomain Prod.swap))
    rw [rename_monomial, ← Finsupp.mapDomain_comp,
      show Prod.swap ∘ Prod.swap = id from funext Prod.swap_swap, Finsupp.mapDomain_id,
      map_prod] at h
    refine h.trans (Finset.prod_congr rfl fun s _ ↦ ?_)
    rw [← AlgHom.comp_apply, rename_comp_rename, hcurry s]
    exact congrArg (fun f ↦ rename f _) (funext fun _ ↦ rfl)
  rw [hmono, map_prod]
  simp_rw [polynomialAction_blockDiagonal_rename]
  let e : Fin k × ZMod N ≃ Σ _ : ZMod N, Fin k :=
    (Equiv.prodComm (Fin k) (ZMod N)).trans (Equiv.sigmaEquivProd (ZMod N) (Fin k)).symm
  rw [← MvPolynomial.coeff_rename_mapDomain e e.injective, map_prod]
  have hren (s : ZMod N) (p : MvPolynomial (Fin k) S) :
      rename e (rename (fun i : Fin k ↦ (i, s)) p) = rename (Sigma.mk s) p := by
    rw [← AlgHom.comp_apply, rename_comp_rename]
    exact congrArg (fun f ↦ rename f p) (funext fun i ↦ by simp [e])
  simp_rw [hren]
  rw [MvPolynomial.coeff_prod_rename]
  refine Finset.prod_congr rfl fun s _ ↦ congrArg _ (Finsupp.ext fun i ↦ ?_)
  have he : (⟨s, i⟩ : Σ _ : ZMod N, Fin k) = e (i, s) := by simp [e]
  rw [Finsupp.sigmaFinsuppEquivPiFinsupp_apply, he,
    Finsupp.mapDomain_apply_of_injective e.injective]
  simp

/-- If every entry of each `M s` is a polynomial of total degree at most `D`, then every entry of
`blockLetterRep n M` has total degree at most `N * n * D`. -/
theorem totalDegree_blockLetterRep_le [NeZero N] {σ : Type*} {D : ℕ} (n : ℕ)
    (M : ZMod N → Matrix (Fin k) (Fin k) (MvPolynomial σ S))
    (hM : ∀ s b c, (M s b c).totalDegree ≤ D) (α β : Exponent N k n) :
    (blockLetterRep n M α β).totalDegree ≤ N * n * D := by
  have haux (γ : Fin k × ZMod N →₀ ℕ) :
      ∀ δ, ((polynomialAction (blockDiagonal M) (monomial γ 1)).coeff δ).totalDegree ≤
        γ.sum (fun _ e ↦ e) * D := by
    induction γ using Finsupp.induction with
    | zero => intro δ; by_cases hδ : δ = 0 <;> simp [hδ, coeff_one]
    | single_add x e γ _ _ ih =>
      intro δ
      rw [monomial_single_add, map_mul, map_pow,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Nat.add_mul]
      have hX (η : Fin k × ZMod N →₀ ℕ) :
          ((polynomialAction (blockDiagonal M) (X x)).coeff η).totalDegree ≤ D := by
        rcases x with ⟨xb, xs⟩
        rw [polynomialAction_blockDiagonal_X, coeff_sum]
        refine totalDegree_finsetSum_le fun yb _ ↦ ?_
        rw [C_mul_X_eq_monomial, coeff_monomial]
        split_ifs
        · exact hM xs yb xb
        · simp
      exact totalDegree_coeff_mul_le (totalDegree_coeff_pow_le hX e) ih δ
  have hsum : β.val.sum (fun _ e ↦ e) = N * n := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type_right]
    simp [β.property, ZMod.card]
  simpa only [blockLetterRep_apply, hsum] using haux β.val α.val

end BlockLetterRep

/-! ### The twisted action on forms -/

/-- The twisted action preserves the degree in each letter: it sends a polynomial of degree
`m s` in the variables of each letter `s` to such a polynomial. -/
theorem isWeightedHomogeneous_twistedAction (g : GL (Fin k) W)
    {φ : MvPolynomial (Fin k × ZMod N) R} {m : ZMod N → ℕ}
    (hφ : IsWeightedHomogeneous letterDegree φ m) :
    IsWeightedHomogeneous letterDegree (T.twistedAction g φ) m := by
  have := T.neZero
  rw [twistedAction_apply]
  exact isWeightedHomogeneous_polynomialAction_blockDiagonal _ hφ

/-- Translating a polynomial by the two-block Levi preserves homogeneity for the depth weight. -/
theorem isWeightedHomogeneous_twistedAction_of_mem_leviSubgroup {r m : ℕ}
    {g : GL (Fin k) W} (hg : g ∈ leviSubgroup (twoBlockLabel r) W)
    {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : IsWeightedHomogeneous (fun x ↦ if T.IsDeep r x then (1 : ℕ) else 0) f m) :
    IsWeightedHomogeneous (fun x ↦ if T.IsDeep r x then (1 : ℕ) else 0)
      (T.twistedAction g f) m := by
  let ω : Fin k × ZMod N → ℕ := fun x ↦ if T.IsDeep r x then 1 else 0
  rw [aeval_unique (T.twistedAction g)]
  apply hf.aeval
  rintro ⟨c, s⟩
  rw [Function.comp_apply, T.twistedAction_X]
  refine IsWeightedHomogeneous.sum _ _ _ fun b _ ↦ ?_
  by_cases hb : twoBlockLabel r b = twoBlockLabel r c
  · have hw : ω (b, s) = ω (c, s) :=
      if_congr ((T.twoBlockLabel_eq_iff_isDeep_iff r b c s).mp hb) rfl rfl
    rw [smul_eq_C_mul]
    have hterm : IsWeightedHomogeneous ω (C (T.letterMatrix s g b c) * X (b, s)) (ω (c, s)) := by
      rw [← hw]
      exact (isWeightedHomogeneous_X R ω (b, s)).C_mul _
    exact hterm
  · rw [T.letterMatrix_apply_eq_zero_of_mem_leviSubgroup hg s hb, zero_smul]
    exact isWeightedHomogeneous_zero R _ _

/-- The matrix `ρ_n(g)` of the twisted action of `g` on forms of degree `n` in each letter: its
entry at `(α, β)` is the coefficient of `x ^ α` in `g • x ^ β` (`letterRep_apply`), and
`ρ_n(g) *ᵥ F` is the form of `g • F` (`twistedAction_formToMvPolynomial`). As `g` acts on the
variables of each letter `s` separately, through `g_s`, this is the Kronecker product over the
letters of the `n`-th symmetric powers of the `g_s`; that description is not used here. -/
noncomputable def letterRep (n : ℕ) :
    GL (Fin k) W →* Matrix (Exponent N k n) (Exponent N k n) R :=
  letI := T.neZero
  { toFun g := blockLetterRep n fun s ↦ T.letterMatrix s g
    map_one' := by simp only [map_one, blockLetterRep_one]
    map_mul' g h := by simp only [map_mul, blockLetterRep_mul] }

/-- `blockLetterRep` of the letter matrices of `g` is `T.letterRep n g`. -/
@[simp]
theorem blockLetterRep_letterMatrix (n : ℕ) (g : GL (Fin k) W) :
    letI := T.neZero
    blockLetterRep n (fun s ↦ T.letterMatrix s g) = T.letterRep n g := by
  rfl

/-- `blockLetterRep` of a diagonal family scaling deep variables by `a` and shallow variables by
`1` is `diagonal (fun β ↦ a ^ depth r β)`. -/
theorem blockLetterRep_diagonal_depth {S : Type*} [CommSemiring S] (n r : ℕ) (a : S) :
    letI := T.neZero
    blockLetterRep n (fun s : ZMod N ↦
        diagonal fun i : Fin k ↦ if T.IsDeep r (i, s) then a else 1) =
      diagonal fun β : Exponent N k n ↦ a ^ T.depth r β.val := by
  have := T.neZero
  classical
  ext α β
  rw [blockLetterRep_apply, Matrix.blockDiagonal_diagonal, polynomialAction_diagonal,
    rescale_monomial, coeff_monomial, diagonal_apply]
  by_cases h : β = α
  · subst h
    simp only [↓reduceIte, mul_one]
    exact T.prod_ite_pow_eq_pow_depth r a β.val
  · have hne : α.val ≠ β.val := fun hv ↦ h (Subtype.ext hv.symm)
    rw [ite_eq_right (fun hc ↦ (hne hc).elim), ite_eq_right (fun hc ↦ (h hc.symm).elim)]

/-- The entry `(α, β)` of `ρ_n(g)` is the coefficient of `x ^ α` in `g • x ^ β`. -/
theorem letterRep_apply (g : GL (Fin k) W) (α β : Exponent N k n) :
    T.letterRep n g α β = (T.twistedAction g (monomial β.val 1)).coeff α.val := by
  have := T.neZero
  rw [← blockLetterRep_letterMatrix, blockLetterRep_apply, twistedAction_apply]

/-- `letterRep n g` is the matrix of the twisted action of `g` on forms of degree `n` in each
letter. -/
theorem twistedAction_formToMvPolynomial (g : GL (Fin k) W) (F : Exponent N k n → R) :
    T.twistedAction g (formToMvPolynomial F) = formToMvPolynomial (T.letterRep n g *ᵥ F) := by
  have := T.neZero
  rw [twistedAction_apply, polynomialAction_blockDiagonal_formToMvPolynomial,
    blockLetterRep_letterMatrix]

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- Changing the coefficients along `f` takes the twisted action of the cycle to that of
`T.map f`. -/
theorem map_twistedAction (g : GL (Fin k) W) (φ : MvPolynomial (Fin k × ZMod N) R) :
    MvPolynomial.map f (T.twistedAction g φ) =
      (T.map f).twistedAction g (MvPolynomial.map f φ) := by
  have := T.neZero
  rw [twistedAction_apply, twistedAction_apply, polynomialAction_eq_linearSubst_transpose,
    polynomialAction_eq_linearSubst_transpose, map_linearSubst, Matrix.transpose_map,
    blockDiagonal_map _ _ (map_zero f)]
  simp only [map_letterMatrix]

/-- The matrix of the twisted action of `T.map f` on forms is that of the cycle with `f` applied
entrywise. -/
@[simp]
theorem map_letterRep (g : GL (Fin k) W) :
    (T.map f).letterRep n g = (T.letterRep n g).map f := by
  have := T.neZero
  rw [← blockLetterRep_letterMatrix, ← blockLetterRep_letterMatrix, blockLetterRep_map]
  simp only [map_letterMatrix]

end Map

/-! ### Conditions on translates -/

/-- `translatesIn τ I B`: the forms `F` of degree `n` in each letter such that every translate
`ρ_n(g) F` by the Levi subgroup of `τ` has its coefficients at the exponents in `B` in `I`. -/
def translatesIn (τ : Fin k → ℕ) (I : Ideal R) (B : Set (Exponent N k n)) :
    Submodule R (Exponent N k n → R) where
  carrier := {F | ∀ g ∈ leviSubgroup τ W, ∀ β ∈ B, (T.letterRep n g *ᵥ F) β ∈ I}
  add_mem' hF hG g hg β hβ := by
    rw [Matrix.mulVec_add, Pi.add_apply]
    exact I.add_mem (hF g hg β hβ) (hG g hg β hβ)
  zero_mem' g _ β _ := by simp
  smul_mem' c F hF g hg β hβ := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact I.mul_mem_left c (hF g hg β hβ)

/-- Unfolding `translatesIn`. -/
theorem mem_translatesIn_iff {τ : Fin k → ℕ} {I : Ideal R} {B : Set (Exponent N k n)}
    {F : Exponent N k n → R} :
    F ∈ T.translatesIn τ I B ↔ ∀ g ∈ leviSubgroup τ W, ∀ β ∈ B, (T.letterRep n g *ᵥ F) β ∈ I :=
  Iff.rfl

/-- The translate `g = 1`: a form satisfying the conditions on translates has its own
coefficients at the exponents in `B` in `I`. -/
theorem apply_mem_of_mem_translatesIn {τ : Fin k → ℕ} {I : Ideal R} {B : Set (Exponent N k n)}
    {F : Exponent N k n → R} (hF : F ∈ T.translatesIn τ I B) {β : Exponent N k n} (hβ : β ∈ B) :
    F β ∈ I := by
  simpa using hF 1 (leviSubgroup τ W).one_mem β hβ

/-- The conditions on translates by the Levi subgroup of `τ` are stable under that subgroup. -/
theorem letterRep_mulVec_mem_translatesIn {τ : Fin k → ℕ} {I : Ideal R}
    {B : Set (Exponent N k n)} {F : Exponent N k n → R} (hF : F ∈ T.translatesIn τ I B)
    {h : GL (Fin k) W} (hh : h ∈ leviSubgroup τ W) :
    T.letterRep n h *ᵥ F ∈ T.translatesIn τ I B := fun g hg β hβ ↦ by
  rw [mulVec_mulVec, ← map_mul]
  exact hF (g * h) ((leviSubgroup τ W).mul_mem hg hh) β hβ

/-- The conditions on translates are monotone in the ideal and antitone in the set of
exponents. -/
theorem translatesIn_mono {τ : Fin k → ℕ} {I J : Ideal R} {B B' : Set (Exponent N k n)}
    (hIJ : I ≤ J) (hB : B' ⊆ B) : T.translatesIn τ I B ≤ T.translatesIn τ J B' :=
  fun _ hF g hg β hβ ↦ hIJ (hF g hg β (hB hβ))

/-- No condition is imposed by the unit ideal. -/
@[simp]
theorem translatesIn_top (τ : Fin k → ℕ) (B : Set (Exponent N k n)) :
    T.translatesIn τ ⊤ B = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ _ ↦ Submodule.mem_top

/-- No condition is imposed at no exponent. -/
@[simp]
theorem translatesIn_empty (τ : Fin k → ℕ) (I : Ideal R) :
    T.translatesIn τ I (∅ : Set (Exponent N k n)) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ hβ ↦ hβ.elim

variable (k n) in
/-- The defect conditions `DC(a, a'; I; h)`: the forms all of whose translates by the Levi
subgroup of `twoBlockLabel a'` have their coefficients in `I` at the exponents whose defect along
`(a, a')` exceeds `h` at some letter. For `a = a'` the defect weights are those of
`defectWeight` in that case (only the positive weights occur). -/
noncomputable def defectConditions (a a' : Fin k) (I : Ideal R) (h : ℝ) :
    Submodule R (Exponent N k n → R) :=
  T.translatesIn (twoBlockLabel a') I {β | ∃ i, h < T.defect a a' i β.val}

/-- Unfolding `defectConditions`. -/
theorem mem_defectConditions_iff {a a' : Fin k} {I : Ideal R} {h : ℝ}
    {F : Exponent N k n → R} :
    F ∈ T.defectConditions k n a a' I h ↔ ∀ g ∈ leviSubgroup (twoBlockLabel a') W,
      ∀ β : Exponent N k n, (∃ i, h < T.defect a a' i β.val) → (T.letterRep n g *ᵥ F) β ∈ I :=
  Iff.rfl

/-- The defect conditions are monotone in the ideal and in the bound on the defect. -/
theorem defectConditions_mono {a a' : Fin k} {I J : Ideal R} {h h' : ℝ} (hIJ : I ≤ J)
    (hh : h ≤ h') : T.defectConditions k n a a' I h ≤ T.defectConditions k n a a' J h' :=
  T.translatesIn_mono hIJ fun _ ⟨i, hi⟩ ↦ ⟨i, hh.trans_lt hi⟩

variable (k n) in
/-- The deep forms `Deep(r, d)`: the forms every translate of which by `GL_k(W)` has only
monomials of depth at least `d`. -/
noncomputable def deepForms (r d : ℕ) : Submodule R (Exponent N k n → R) :=
  T.translatesIn (fun _ ↦ 0) ⊥ {β | T.depth r β.val < d}

/-- Unfolding `deepForms`: the Levi subgroup of the constant labelling is all of `GL_k(W)`. -/
theorem mem_deepForms_iff {r d : ℕ} {F : Exponent N k n → R} :
    F ∈ T.deepForms k n r d ↔ ∀ g : GL (Fin k) W, ∀ β : Exponent N k n,
      T.depth r β.val < d → (T.letterRep n g *ᵥ F) β = 0 := by
  simp [deepForms, mem_translatesIn_iff]

/-- Every form is deep to order `0`. -/
@[simp]
theorem deepForms_zero (r : ℕ) : T.deepForms k n r 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ T.mem_deepForms_iff.mpr fun _ _ h ↦ absurd h (Nat.not_lt_zero _)

/-- Deep forms of a larger depth are deep forms of a smaller depth. -/
theorem deepForms_anti (r : ℕ) {d d' : ℕ} (hd : d ≤ d') :
    T.deepForms k n r d' ≤ T.deepForms k n r d :=
  T.translatesIn_mono le_rfl fun _ hβ ↦ lt_of_lt_of_le hβ hd

/-! ### Testing depth on parahoric cosets -/

/-- Real weights for the depth filtration: deep variables have weight one. -/
def realDepthWeight (r : ℕ) (x : Fin k × ZMod N) : ℝ := if T.IsDeep r x then 1 else 0

/-- Evaluating the real depth weight tests whether the variable is deep. -/
@[simp]
theorem realDepthWeight_apply (r : ℕ) (x : Fin k × ZMod N) :
    T.realDepthWeight r x = if T.IsDeep r x then 1 else 0 := (rfl)

/-- A monomial's weight for the real depth weights is its depth, viewed as a real number. -/
theorem weight_realDepthWeight (r : ℕ) (α : Fin k × ZMod N →₀ ℕ) :
    Finsupp.weight (T.realDepthWeight r) α = (T.depth r α : ℝ) := by
  simp [Finsupp.weight_apply, depth_apply, Finsupp.sum, apply_ite]

/-- In residue characteristic the parahoric action preserves the depth weight of a variable. -/
private theorem twistedAction_X_mem_depthFiltration {r : ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W)) (hp : (T.p : R) = 0)
    (x : Fin k × ZMod N) :
    T.twistedAction g (X x) ∈ gaussFiltration (adicFiltration (0 : R)) (T.realDepthWeight r)
      (T.realDepthWeight r x) := by
  obtain ⟨i, s⟩ := x
  rw [T.twistedAction_X]
  apply sum_mem
  intro j _
  rw [smul_eq_C_mul, C_mul_X_eq_monomial]
  apply monomial_mem_gaussFiltration
  apply mem_adicFiltration_of_nonpos
  intro hne
  rw [Finsupp.weight_single, one_smul]
  by_contra! h
  have hdeep : T.IsDeep r (i, s) ∧ ¬T.IsDeep r (j, s) := by
    by_cases hi : T.IsDeep r (i, s) <;> by_cases hj : T.IsDeep r (j, s)
    all_goals
      first
      | exact ⟨hi, hj⟩
      | simp only [realDepthWeight_apply, hi, hj, ite_true, ite_false] at h; norm_num at h
  obtain ⟨hi, hj⟩ := hdeep
  apply hne
  simpa [hp] using T.p_dvd_letterMatrix_of_isDeep_of_not_isDeep hg hi hj

/-- Over a coefficient ring where the cycle prime vanishes, a parahoric translate of a form
supported at depth at least `d` is still supported at depth at least `d`. -/
theorem letterRep_mulVec_apply_eq_zero_of_depth_lt {r : ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W)) (hp : (T.p : R) = 0)
    {d : ℕ} {F : Exponent N k n → R} (hF : ∀ β, T.depth r β.val < d → F β = 0)
    {β : Exponent N k n} (hβ : T.depth r β.val < d) : (T.letterRep n g *ᵥ F) β = 0 := by
  let G := gaussFiltration (adicFiltration (0 : R)) (T.realDepthWeight (k := k) r)
  have hpoly : formToMvPolynomial F ∈ G d := by
    refine mem_gaussFiltration_iff.mpr fun α ↦ ?_
    apply mem_adicFiltration_of_nonpos
    intro hα
    obtain ⟨γ, rfl, hγ⟩ := exists_of_mem_support_formToMvPolynomial (mem_support_iff.mpr hα)
    rw [T.weight_realDepthWeight]
    exact sub_nonpos.mpr (by exact_mod_cast le_of_not_gt fun h ↦ hγ (hF γ h))
  have hconst {s : ℝ} {x : R} (hx : x ∈ adicFiltration (0 : R) s) :
      algebraMap R (MvPolynomial (Fin k × ZMod N) R) x ∈ G s := by
    simpa only [MvPolynomial.algebraMap_eq] using
      C_mem_gaussFiltration (c := T.realDepthWeight r) hx
  have h := (T.twistedAction g).mem_of_mem_gaussFiltration G hpoly
    (T.twistedAction_X_mem_depthFiltration hg hp) hconst
  rw [T.twistedAction_formToMvPolynomial] at h
  have hm := (mem_gaussFiltration_iff.mp h) β.val
  rw [T.weight_realDepthWeight, coeff_formToMvPolynomial] at hm
  have ht : 0 < (d : ℝ) - T.depth r β.val := sub_pos.mpr (by exact_mod_cast hβ)
  simpa only [mem_adicFiltration_iff, zero_pow (Nat.ceil_pos.mpr ht).ne', zero_dvd_iff] using hm

/-- One test per right parahoric coset suffices to characterize deep forms in residue
characteristic. The test family can repeat representatives. -/
theorem mem_deepForms_iff_forall_coset_representatives {r : ℕ} {E : Type*} (g₀ : E → GL (Fin k) W)
    (hcover : ∀ g : GL (Fin k) W, ∃ e,
      g * (g₀ e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))
    (hp : (T.p : R) = 0) {d : ℕ} {F : Exponent N k n → R} :
    F ∈ T.deepForms k n r d ↔ ∀ e β, T.depth r β.val < d → (T.letterRep n (g₀ e) *ᵥ F) β = 0 := by
  rw [T.mem_deepForms_iff]
  refine ⟨fun h e ↦ h (g₀ e), fun h g β hβ ↦ ?_⟩
  obtain ⟨e, he⟩ := hcover g
  have hz := T.letterRep_mulVec_apply_eq_zero_of_depth_lt he hp (h e) hβ
  rwa [mulVec_mulVec, ← map_mul, inv_mul_cancel_right] at hz

end TauCeti.FrobeniusCycle
