/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OrderedProduct
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OpenCell.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Commutator
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.LinearAlgebra.Dual.Torsionless

/-!
# The Chevalley commutator formula

Let `x_i : 𝔾ₐ → G` be a system of root groups for a split maximal torus `T` of an affine group `G`
over a commutative ring `R`, and let `α_i` and `α_j` be linearly independent roots. This file proves
the commutator formula

`⁅x_i(a), x_j(b)⁆ = ∏ x_k(c_k a ^ m_k b ^ n_k)`,

where the product runs over the roots `α_k` of the form `m_k α_i + n_k α_j` with `m_k, n_k ≥ 1`, in
any chosen order, and the constants `c_k` lie in `R`. The constants are unique. If
`α_k = α_i + α_j`, then `c_k` is a structure constant of the Lie algebra: `⁅X_i, X_j⁆ = c_k X_k`.

In a reduced root datum two roots are linearly independent if `α_i ≠ ±α_j`, by
`RootPairing.IsReduced.linearIndependent`.

For the consequences about subgroups it is enough that the roots are not opposite, that is, no
`m α_i + n α_j` with `m, n ≥ 1` is zero. So they also cover `α_j = α_i` and, if the root datum is
not reduced, `α_j = 2 α_i`. For such roots the commutator is still an ordered product over the roots
`m α_i + n α_j`, but the parameters are polynomials in `a` and `b` which may have several terms.

The formula uses only the defining properties of a system of root groups. The base ring is
arbitrary, and the group need not be smooth, connected or constructed from a Lie algebra; the
cotangent space at the identity has to be projective. If `α_i` and `α_j` are not opposite, then some
cocharacter `ψ` of `T` is positive on both. The commutator of the two universal elements `x_i(X_0)`
and `x_j(X_1)` is a point of the unipotent subgroup `U(ψ)` with values in `R[X_0, X_1]`, so it is an
ordered product of root group elements in a unique way. Conjugation by `T` shows that the coordinate
at `α_k` has weight `α_k`: its monomials `X_0 ^ m X_1 ^ n` satisfy `α_k = m α_i + n α_j`. Moreover
`m, n ≥ 1`, since the coordinates vanish for `X_0 = 0` and for `X_1 = 0`. If `α_i` and `α_j` are
linearly independent, then `m` and `n` are determined by `α_k`, so the coordinate is a multiple of a
single monomial.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_commutatorElement_rootPoints_X_eq`: the
  commutator formula for the universal elements, with unique constants.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_commutatorElement_rootPoints_eq`: the commutator
  formula for all elements of all commutative `R`-algebras.
* `TauCeti.SplitMaximalTorus.RootGroups.lie_rootVector_eq_sum`: the commutator formula
  determines the Lie bracket of the root vectors.
* `TauCeti.SplitMaximalTorus.RootGroups.lie_rootVector_eq_smul`: the constant at `α_i + α_j` is a
  structure constant of `Lie G`.
* `TauCeti.SplitMaximalTorus.RootGroups.commutatorElement_rootPoints_mem`: for roots
  which are not opposite, a subgroup containing the possible factors contains the commutator.
* `TauCeti.SplitMaximalTorus.RootGroups.commute_rootPoints`: root groups which commute.
* `TauCeti.SplitMaximalTorus.RootGroups.commutator_map_rootPoints_le`: commutators of root groups
  filtered by submodules.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 15.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §5.5.
* B. Conrad, *Reductive group schemes*, §5.1.
-/

public section

open MvPolynomial WithConv TrivSqZeroExt
open TauCeti.AdditiveGroup TauCeti.Cocharacter TauCeti.ComoduleAlgebra TauCeti.HopfAlgebra
open scoped TensorProduct commutatorElement

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)
variable {A : Type*} [CommRing A] [Algebra R A] {i j : ι} {N : ℕ} {e : Fin N → ι}

/-- **Commutator formulas can be checked on the universal elements.** If the commutator of
`x_i(X_0)` and `x_j(X_1)` is the ordered product of the elements `x_{e k}(p_k)` for polynomials
`p_k ∈ R[X_0, X_1]`, then the commutator of `x_i(a)` and `x_j(b)` is the ordered product of the
elements `x_{e k}(p_k(a, b))`, for all elements `a` and `b` of all commutative `R`-algebras. -/
theorem commutatorElement_rootPoints_eq_of_X {p : Fin N → MvPolynomial (Fin 2) R}
    (h : ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ = D.rootProd e p)
    (a b : A) :
    ⁅D.rootPoints i (.ofAdd a), D.rootPoints j (.ofAdd b)⁆ =
      D.rootProd e fun k ↦ aeval ![a, b] (p k) := by
  have := congrArg (AlgHom.mapValue (aeval ![a, b])) h
  simpa only [map_commutatorElement, mapValue_rootPoints, mapValue_rootProd, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_def] using this

/-- **The commutator formula determines the Lie bracket of the root vectors.** If the commutator
formula holds for a sequence `e` of roots with constants `c_k` and exponents `m_k`, `n_k`, and all
factors with `m_k + n_k ≤ 1` have the constant `0`, then `⁅X_i, X_j⁆` is the sum of the vectors
`c_k X_{e k}` over the factors with `m_k = n_k = 1`.

The sequence may repeat a root, and the exponents need not be related to the roots, so in general
the single constants are not structure constants. If `e` is injective and
`α_{e k} = m_k α_i + n_k α_j` for all `k`, as in `existsUnique_commutatorElement_rootPoints_X_eq`,
then at most one factor has `m_k = n_k = 1`, and its constant is the structure constant, by
`lie_rootVector_eq_smul`. If there is no such factor, the bracket is zero. -/
theorem lie_rootVector_eq_sum {m n : Fin N → ℕ} {c : Fin N → R}
    (hmn : ∀ k, c k ≠ 0 → 2 ≤ m k + n k)
    (h : ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ =
      D.rootProd e fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k)) :
    ⁅D.rootVector i, D.rootVector j⁆ =
      ∑ k, if m k = 1 ∧ n k = 1 then c k • D.rootVector (e k) else 0 := by
  have hv (j : ι) := D.dualNumberPoint_smul_rootVector j 1
  simp only [one_smul] at hv
  have hs : ∑ k, (if m k = 1 ∧ n k = 1 then c k • D.rootVector (e k) else 0) =
      ∑ k, (if m k = 1 ∧ n k = 1 then c k else 0) • D.rootVector (e k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      split_ifs
      · rfl
      -- Compare the dual-number points: `rw [zero_smul]` finds the other action of `R`.
      · refine Derivation.dualNumberPoint_injective ?_
        rw [dualNumberPoint_smul_rootVector, inr_zero, ofAdd_zero, map_one,
          Derivation.dualNumberPoint_zero]
  refine (Derivation.eq_lie_iff_commutatorElement_dualNumberPoint.mpr ?_).symm
  simp only [hv, mapValue_rootPoints]
  rw [D.commutatorElement_rootPoints_eq_of_X h, hs, ← rootProd_inr, mapValue_rootProd]
  refine congrArg (D.rootProd e) (funext fun k ↦ Eq.symm ?_)
  simp only [map_smul, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply]
  split_ifs with h₁
  · rw [h₁.1, h₁.2, pow_one, pow_one]
    ext <;> simp
  · obtain hc | hc := eq_or_ne (c k) 0
    · rw [hc, zero_smul, inr_zero, map_zero]
    -- One of the exponents is at least `2`, and both infinitesimals have square zero.
    obtain hm | hn : 2 ≤ m k ∨ 2 ≤ n k := by
      have := hmn k hc
      lia
    · rw [pow_eq_zero_of_le hm (by rw [← map_pow, sq, inr_mul_inr, map_zero]), zero_mul,
        smul_zero, inr_zero, map_zero]
    · rw [pow_eq_zero_of_le hn (by rw [← map_pow, sq, inr_mul_inr, map_zero]), mul_zero,
        smul_zero, inr_zero, map_zero]

/-- In a commutator formula for distinct roots in which no factor has the exponents `m_k = n_k = 0`,
the factors with `m_k + n_k = 1` have the constant `0`. -/
private theorem eq_zero_of_add_eq_one (he : Function.Injective e) {m n : Fin N → ℕ}
    {c : Fin N → R} (hmn : ∀ k, m k + n k ≠ 0)
    (h : ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ =
      D.rootProd e fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k))
    {k : Fin N} (hk : m k + n k = 1) : c k = 0 := by
  -- The elements `x_i(ε)` and `x_j(ε)` commute, since tangent vectors add up commutatively.
  have h₁ := D.commutatorElement_rootPoints_eq_of_X h (inr 1 : DualNumber R) (inr 1)
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (by
    rw [← dualNumberPoint_smul_rootVector, ← dualNumberPoint_smul_rootVector,
      ← Derivation.dualNumberPoint_add, ← Derivation.dualNumberPoint_add, add_comm])] at h₁
  have h₂ : (fun k ↦ aeval (R := R) ![(inr 1 : DualNumber R), inr 1]
      (c k • (X 0 ^ m k * X 1 ^ n k))) =
      fun k ↦ inr (if m k + n k = 1 then c k else 0) := by
    funext l
    simp only [map_smul, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← pow_add]
    split_ifs with hl
    · rw [hl, pow_one, ← inr_smul, smul_eq_mul, mul_one]
    · have := hmn l
      rw [pow_eq_zero_of_le (show 2 ≤ m l + n l by lia) (by rw [sq, inr_mul_inr]), smul_zero,
        inr_zero]
  rw [h₂, rootProd_inr, eq_comm, Derivation.dualNumberPoint_eq_one_iff] at h₁
  simpa [hk] using
    Fintype.linearIndependent_iff.mp (D.linearIndependent_rootVector.comp e he) _ h₁ k

/-- **The constant of the factor `x_{e k}(c_k a b)` in the commutator formula is a structure
constant of the Lie algebra**: `⁅X_i, X_j⁆ = c_k X_{e k}`. Here `e` is a sequence of distinct roots
`α_{e l} = m_l α_i + n_l α_j`, and `m_k = n_k = 1`, so `α_{e k} = α_i + α_j`. As in
`existsUnique_commutatorElement_rootPoints_X_eq`, the sequence may contain `α_i` and `α_j`. -/
theorem lie_rootVector_eq_smul (he : Function.Injective e) {m n : Fin N → ℕ} {c : Fin N → R}
    (hroot : ∀ k, P.root (e k) = m k • P.root i + n k • P.root j)
    (h : ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ =
      D.rootProd e fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k))
    {k : Fin N} (hmk : m k = 1) (hnk : n k = 1) :
    ⁅D.rootVector i, D.rootVector j⁆ = c k • D.rootVector (e k) := by
  have hne (l : Fin N) : m l + n l ≠ 0 := fun hl ↦ P.ne_zero (e l) <| by
    rw [hroot, (Nat.add_eq_zero_iff.mp hl).1, (Nat.add_eq_zero_iff.mp hl).2, zero_smul, zero_smul,
      add_zero]
  have hmn (l : Fin N) (hl : c l ≠ 0) : 2 ≤ m l + n l := by
    have := hne l
    have := mt (D.eq_zero_of_add_eq_one he hne h) hl
    lia
  rw [D.lie_rootVector_eq_sum hmn h, Finset.sum_eq_single k, ite_eq_left ⟨hmk, hnk⟩]
  · refine fun l _ hl ↦ ite_eq_right fun ⟨hml, hnl⟩ ↦ hl (he (P.root.injective ?_))
    rw [hroot, hroot, hml, hnl, hmk, hnk]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

section Coordinates

variable {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
  {a : Fin N → MvPolynomial (Fin 2) R}

/-- **The root coordinates of the universal commutator are weight vectors.** Every monomial
`X_0 ^ s_0 X_1 ^ s_1` in the coordinate at `α_k` satisfies `α_k = s_0 α_i + s_1 α_j`. -/
private theorem root_eq_of_coeff_ne_zero (he : Function.Injective e)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ)
    (ha : D.rootProd e a = ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
      D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆)
    {k : Fin N} {s : Fin 2 →₀ ℕ} (hs : (a k).coeff s ≠ 0) :
    P.root (e k) = s 0 • P.root i + s 1 • P.root j := by
  let w : Fin 2 → Multiplicative (ULift.{u} (Fin r) →₀ ℤ) := ![.ofAdd (P.root i), .ofAdd (P.root j)]
  let t := toConv (Algebra.TensorProduct.includeRight : MonoidAlgebra R
    (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] MvPolynomial (Fin 2) R ⊗[R] _)
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R ⊗[R]
    MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) := Algebra.TensorProduct.includeLeft
  -- Conjugation by the universal point `t` of `T` is the coaction on the variables.
  have hX (q : Fin 2) (i' : ι) (h : w q = .ofAdd (P.root i')) :
      MulAut.conj (T.coordinateMap.hom.mapDomain t)
          (AlgHom.mapValue φ (D.rootPoints i' (.ofAdd (X q)))) =
        AlgHom.mapValue (mvPolynomialWeightCoact w) (D.rootPoints i' (.ofAdd (X q))) := by
    simp only [mapValue_rootPoints, mvPolynomialWeightCoact_X, h]
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mapDomain_mul_rootPoints]
    simp [φ, t]
  have hp : MulAut.conj (T.coordinateMap.hom.mapDomain t) (AlgHom.mapValue φ (D.rootProd e a)) =
      AlgHom.mapValue (mvPolynomialWeightCoact w) (D.rootProd e a) := by
    simp only [ha, map_commutatorElement, hX 0 i (by simp [w]), hX 1 j (by simp [w])]
  simp only [mapValue_rootProd] at hp
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul.mpr (D.mapDomain_mul_rootProd e t _)] at hp
  have hk := congrFun (D.rootProd_injective he hpos hp) k
  have hw := (mvPolynomialWeightCoact_eq_tmul_single_iff w (p := a k)
    (g := .ofAdd (P.root (e k)))).mp (by simpa [φ, t] using hk.symm) hs
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, w, eq_comm] using
    congrArg (fun x ↦ x.toMul.toAdd) hw

/-- **Both variables occur in every monomial of the root coordinates of the universal commutator**,
because the commutator is trivial if one of the two elements is. -/
private theorem apply_ne_zero_of_coeff_ne_zero (he : Function.Injective e)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ)
    (ha : D.rootProd e a = ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
      D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆)
    {k : Fin N} {s : Fin 2 →₀ ℕ} (hs : (a k).coeff s ≠ 0) (q : Fin 2) : s q ≠ 0 := by
  have hz {B : Type u} [CommRing B] [Algebra R B] (φ : MvPolynomial (Fin 2) R →ₐ[R] B)
      (hX : φ (X q) = 0) : φ (a k) = 0 := by
    have h : D.rootProd e (φ ∘ a) = D.rootProd e 0 := by
      rw [rootProd_zero, ← mapValue_rootProd, ha]
      simp only [map_commutatorElement, mapValue_rootPoints]
      obtain rfl | rfl := Fin.exists_fin_two.mp ⟨q, rfl⟩ <;> simp [hX]
    exact congrFun (D.rootProd_injective he hpos h) k
  -- Apply this to the reduction modulo the ideal generated by the variable `X_q`.
  have hk : a k ∈ Ideal.span (X '' {q}) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R]
    refine hz _ ?_
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_image_of_mem X rfl)
  obtain ⟨_, rfl, hq⟩ := mem_ideal_span_X_image.mp hk s (mem_support_iff.mpr hs)
  exact hq

end Coordinates

/-- If `α_i` and `α_j` are not opposite, then some cocharacter of the torus is positive on all
combinations of `α_i` and `α_j` with coefficients in `ℕ` which are not both zero. -/
private theorem exists_forall_pairing_pos
    (hij : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m • P.root i + n • P.root j ≠ 0) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ, ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 →
      0 < DiagonalizableGroup.pairing (.ofAdd (m • P.root i + n • P.root j)) ψ := by
  obtain ⟨f, hi, hj⟩ := (Module.exists_dual_pos_and_pos_iff (Module.eval_apply_injective ℤ)
    (P.ne_zero i) (P.ne_zero j)).mpr fun a b ha hb ↦ by
    lift a to ℕ using ha.le
    lift b to ℕ using hb.le
    simpa only [natCast_zsmul] using hij a b (by lia) (by lia)
  refine ⟨AddMonoidHom.toMultiplicative f.toAddMonoidHom, fun m n h ↦ ?_⟩
  rw [DiagonalizableGroup.pairing_def, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, map_add, map_nsmul, map_nsmul]
  obtain h | h := h.imp Nat.pos_of_ne_zero Nat.pos_of_ne_zero <;> positivity

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The commutator formula for two roots on which some cocharacter is positive.** Let
`e` be a sequence of distinct roots on which the cocharacter is positive. If it contains all roots
of the form `m α_i + n α_j` with `m, n ≥ 1`, then the commutator of the universal elements is an
ordered product over `e`. The coordinate at `α_{e k}`
is a linear combination of the monomials `X_0 ^ m X_1 ^ n` with `m, n ≥ 1` and
`α_{e k} = m α_i + n α_j`. -/
private theorem exists_rootProd_eq_commutatorElement_rootPoints_X
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hi : 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ)
    (hj : 0 < DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ)
    (he : Function.Injective e)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ)
    (hmem : ∀ k (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k = m • P.root i + n • P.root j →
      k ∈ Set.range e) :
    ∃ a : Fin N → MvPolynomial (Fin 2) R,
      D.rootProd e a = ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ ∧
      ∀ k s, (a k).coeff s ≠ 0 →
        s 0 ≠ 0 ∧ s 1 ≠ 0 ∧ P.root (e k) = s 0 • P.root i + s 1 • P.root j := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · -- Over the zero ring the group of points is trivial.
    exact ⟨0, ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _),
      fun _ _ hs ↦ absurd (Subsingleton.elim _ _) hs⟩
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  -- Extend `e` to a list of all roots which are positive on `ψ`.
  let S : Set ι := {k | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root k)) ψ}
  obtain ⟨M, f, hf, hfS⟩ := (Set.toFinite (S \ Set.range e)).fin_param
  have hf' (k : Fin M) : f k ∈ S \ Set.range e := hfS ▸ Set.mem_range_self k
  have hinj : Function.Injective (Fin.append e f) :=
    Fin.append_injective_iff.mpr ⟨he, hf, fun k l h ↦ (hf' l).2 ⟨k, h⟩⟩
  have hpos' : ∀ k, Fin.append e f k ∈ S := Fin.addCases
    (fun k ↦ by rw [Fin.append_left]; exact hpos k)
    (fun k ↦ by rw [Fin.append_right]; exact (hf' k).1)
  have hbij : Set.BijOn (Fin.append e f) .univ S := by
    refine ⟨fun k _ ↦ hpos' k, hinj.injOn, fun k hk ↦ ?_⟩
    by_cases hke : k ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hke
      exact ⟨Fin.castAdd M l, Set.mem_univ _, Fin.append_left ..⟩
    · obtain ⟨l, rfl⟩ : k ∈ Set.range f := hfS ▸ ⟨hk, hke⟩
      exact ⟨Fin.natAdd N l, Set.mem_univ _, Fin.append_right ..⟩
  have hU (i : ι) (hi : i ∈ S) (x : MvPolynomial (Fin 2) R) :
      D.rootPoints i (.ofAdd x) ∈ unipotent _ (T.coordinateMap.hom.cocharacter ψ) := by
    simpa [rootProd_def] using D.rootProd_mem_unipotent (e := fun _ : Fin 1 ↦ i) (fun _ ↦ hi)
      fun _ ↦ x
  obtain ⟨a, ha⟩ := (D.mem_unipotent_iff_exists_rootProd hbij).mp <|
    Subgroup.commutator_le_self _ <| Subgroup.commutator_mem_commutator
      (hU i hi (X 0)) (hU j hj (X 1))
  have key {k s} (hs : (a k).coeff s ≠ 0) :=
    And.intro (D.apply_ne_zero_of_coeff_ne_zero hinj hpos' ha hs)
      (D.root_eq_of_coeff_ne_zero hinj hpos' ha hs)
  have h₀ (k : Fin M) : a (Fin.natAdd N k) = 0 := by
    by_contra h
    obtain ⟨s, hs⟩ := ne_zero_iff.mp h
    obtain ⟨hs', hk⟩ := key hs
    rw [Fin.append_right] at hk
    exact (hf' k).2 (hmem _ _ _ (hs' 0) (hs' 1) hk)
  refine ⟨fun k ↦ a (Fin.castAdd M k), ?_, fun k s hs ↦ ?_⟩
  · rw [← ha, ← Fin.append_castAdd_natAdd (f := a), rootProd_append, funext h₀,
      ← Pi.zero_def, rootProd_zero, mul_one]
    simp only [Fin.append_left]
  · obtain ⟨hs', hk⟩ := key hs
    rw [Fin.append_left] at hk
    exact ⟨hs' 0, hs' 1, hk⟩

/-- **The Chevalley commutator formula for the universal elements.** Let `α_i` and `α_j` be linearly
independent roots, and let `e` list all roots of the form `α_{e k} = m_k α_i + n_k α_j` with
`m_k, n_k ≥ 1`, each once and in any order. Then there are unique constants `c_k` in the base ring
`R` such that

`⁅x_i(X_0), x_j(X_1)⁆ = ∏ x_{e k}(c_k X_0 ^ m_k X_1 ^ n_k)`

in the group of points of `G` with values in `R[X_0, X_1]`. The constants depend on the order. The
list may also contain `α_i` and `α_j`, with the constant `0`. By
`commutatorElement_rootPoints_eq_of_X` the formula holds with the same constants for all elements
of all commutative `R`-algebras. -/
theorem existsUnique_commutatorElement_rootPoints_X_eq
    (hli : LinearIndependent ℤ ![P.root i, P.root j]) (he : Function.Injective e) {m n : Fin N → ℕ}
    (hroot : ∀ k, P.root (e k) = m k • P.root i + n k • P.root j)
    (hmem : ∀ k (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k = m • P.root i + n • P.root j →
      k ∈ Set.range e) :
    ∃! c : Fin N → R,
      ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ =
        D.rootProd e fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k) := by
  -- The coefficients in `ℕ` of a combination of `α_i` and `α_j` are determined.
  have hli' {m n m' n' : ℕ} (h : m • P.root i + n • P.root j = m' • P.root i + n' • P.root j) :
      m = m' ∧ n = n' := (hli.restrict_scalars' ℕ).eq_of_pair h
  obtain ⟨ψ, hψ⟩ := exists_forall_pairing_pos (P := P) (i := i) (j := j) fun m n hm _ h ↦
    hm (hli' (m' := 0) (n' := 0) (by simpa using h)).1
  have hpos (k) : 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ := by
    rw [hroot]
    refine hψ _ _ (not_and_or.mp fun h ↦ P.ne_zero (e k) ?_)
    rw [hroot, h.1, h.2, zero_smul, zero_smul, add_zero]
  obtain ⟨a, ha, hcoeff⟩ := D.exists_rootProd_eq_commutatorElement_rootPoints_X
    (by simpa using hψ 1 0 (by simp)) (by simpa using hψ 0 1 (by simp)) he hpos hmem
  let s (k : Fin N) : Fin 2 →₀ ℕ := Finsupp.single 0 (m k) + Finsupp.single 1 (n k)
  -- The exponents are determined by the root, so every coordinate is a multiple of one monomial.
  have hak (k) : a k = (a k).coeff (s k) • (X 0 ^ m k * X 1 ^ n k) := by
    have hs₀ : s k 0 = m k := by simp [s]
    have hs₁ : s k 1 = n k := by simp [s]
    refine (eq_monomial_of_support_subset_singleton (d₀ := s k) fun t ht ↦ ?_).trans ?_
    · obtain ⟨h₀, h₁⟩ :=
        hli' ((hcoeff k t (mem_support_iff.mp ht)).2.2.symm.trans (hroot k))
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h₀.trans hs₀.symm, h₁.trans hs₁.symm⟩)
    · rw [monomial_fin_two, hs₀, hs₁, smul_eq_C_mul, mul_assoc]
  refine ⟨fun k ↦ (a k).coeff (s k), ?_, fun c hc ↦ funext fun k ↦ ?_⟩
  · simp only [← hak, ha]
  · rw [congrFun (D.rootProd_injective he hpos (ha.trans hc)) k]
    simp [s]

/-- **The Chevalley commutator formula.** Let `α_i` and `α_j` be linearly independent roots, and let
`e` list all roots of the form `α_{e k} = m_k α_i + n_k α_j` with `m_k, n_k ≥ 1`, each once and in
any order. Then there are constants `c_k` in the base ring `R` such that

`⁅x_i(a), x_j(b)⁆ = ∏ x_{e k}(c_k a ^ m_k b ^ n_k)`

for all `a` and `b` in all commutative `R`-algebras. By
`existsUnique_commutatorElement_rootPoints_X_eq` the constants are unique. -/
theorem exists_commutatorElement_rootPoints_eq
    (hli : LinearIndependent ℤ ![P.root i, P.root j]) (he : Function.Injective e) {m n : Fin N → ℕ}
    (hroot : ∀ k, P.root (e k) = m k • P.root i + n k • P.root j)
    (hmem : ∀ k (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k = m • P.root i + n • P.root j →
      k ∈ Set.range e) :
    ∃ c : Fin N → R, ∀ (A : Type*) [CommRing A] [Algebra R A] (a b : A),
      ⁅D.rootPoints i (.ofAdd a), D.rootPoints j (.ofAdd b)⁆ =
        D.rootProd e fun k ↦ c k • (a ^ m k * b ^ n k) :=
  (D.existsUnique_commutatorElement_rootPoints_X_eq hli he hroot hmem).exists.imp
    fun _ hc _ _ _ a b ↦ by simpa using D.commutatorElement_rootPoints_eq_of_X hc a b

/-- Let `α_i` and `α_j` be roots which are not opposite: no `m α_i + n α_j` with `m, n ≥ 1` is zero.
They may be equal, or positive multiples of each other. **The commutator of `x_i(a)` and `x_j(b)`
lies in every subgroup which contains the elements `x_k(c a ^ m b ^ n)`** for `m, n ≥ 1`,
`α_k = m α_i + n α_j` and `c` in the base ring. -/
theorem commutatorElement_rootPoints_mem
    (hij : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m • P.root i + n • P.root j ≠ 0)
    {U : Subgroup (WithConv (H →ₐ[R] A))} {a b : A}
    (hU : ∀ (k : ι) (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k = m • P.root i + n • P.root j →
      ∀ c : R, D.rootPoints k (.ofAdd (c • (a ^ m * b ^ n))) ∈ U) :
    ⁅D.rootPoints i (.ofAdd a), D.rootPoints j (.ofAdd b)⁆ ∈ U := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · -- Over the zero ring the group of points is trivial.
    have : Subsingleton A := Module.subsingleton R A
    rw [show ⁅D.rootPoints i (.ofAdd a), D.rootPoints j (.ofAdd b)⁆ = 1 from
      ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)]
    exact one_mem U
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  obtain ⟨N, e, he, heS⟩ := (Set.toFinite {k | ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧
    P.root k = m • P.root i + n • P.root j}).fin_param
  obtain ⟨ψ, hψ⟩ := exists_forall_pairing_pos hij
  have hpos (k : Fin N) : 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ := by
    obtain ⟨m, n, hm, -, h⟩ := heS.subset (Set.mem_range_self k)
    exact h ▸ hψ m n (.inl hm)
  obtain ⟨p, hp, hcoeff⟩ := D.exists_rootProd_eq_commutatorElement_rootPoints_X
    (by simpa using hψ 1 0 (by simp)) (by simpa using hψ 0 1 (by simp)) he hpos
    fun k m n hm hn h ↦ heS.superset ⟨m, n, hm, hn, h⟩
  rw [D.commutatorElement_rootPoints_eq_of_X hp.symm, rootProd_def]
  refine Subgroup.list_prod_mem _ <| List.forall_mem_ofFn_iff.mpr fun k ↦ ?_
  -- The factor at `α_{e k}` is the product of the elements given by the monomials of `p k`.
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_induction _ (fun x ↦ D.rootPoints (e k) (.ofAdd x) ∈ U)
    (fun x y hx hy ↦ by rw [ofAdd_add, map_mul]; exact mul_mem hx hy)
    (by rw [ofAdd_zero, map_one]; exact one_mem U) fun s hs ↦ ?_
  obtain ⟨hs₀, hs₁, h⟩ := hcoeff k s (mem_support_iff.mp hs)
  simpa [Algebra.smul_def] using hU _ _ _ hs₀ hs₁ h ((p k).coeff s)

/-- **The root groups of two roots `α_i` and `α_j` commute if no `m α_i + n α_j` with `m, n ≥ 1` is
a root.** In particular the two roots are not opposite, since otherwise some `m α_i + n α_j` with
`m, n ≥ 1` is `α_i`. -/
theorem commute_rootPoints
    (hk : ∀ (k : ι) (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k ≠ m • P.root i + n • P.root j)
    (a b : A) : Commute (D.rootPoints i (.ofAdd a)) (D.rootPoints j (.ofAdd b)) := by
  rw [← commutatorElement_eq_one_iff_commute, ← Subgroup.mem_bot]
  refine D.commutatorElement_rootPoints_mem (fun m n _ hn h ↦ hk i (m + 1) n m.succ_ne_zero hn ?_)
    fun k m n hm hn h ↦ absurd h (hk k m n hm hn)
  rw [succ_nsmul', add_assoc, h, add_zero]

/-- **Commutators of filtered root groups.** Let `α_i` and `α_j` be roots which are not opposite: no
`m α_i + n α_j` with `m, n ≥ 1` is zero. For `R`-submodules `M` and `N` of `A`, for instance
fractional ideals, the commutator of `x_i(M)` and `x_j(N)` lies in the subgroup generated by the
groups `x_k(M ^ m N ^ n)` with `m, n ≥ 1` and `α_k = m α_i + n α_j`. -/
theorem commutator_map_rootPoints_le
    (hij : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m • P.root i + n • P.root j ≠ 0)
    (M N : Submodule R A) :
    ⁅M.toAddSubgroup.toSubgroup.map (D.rootPoints i),
        N.toAddSubgroup.toSubgroup.map (D.rootPoints j)⁆ ≤
      ⨆ (q : ι × ℕ × ℕ) (_ : q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 ∧
          P.root q.1 = q.2.1 • P.root i + q.2.2 • P.root j),
        (M ^ q.2.1 * N ^ q.2.2).toAddSubgroup.toSubgroup.map (D.rootPoints q.1) := by
  rw [Subgroup.commutator_le]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  simp only [SetLike.mem_coe, Multiplicative.mem_toSubgroup, Submodule.mem_toAddSubgroup] at ha hb
  rw [← ofAdd_toAdd a, ← ofAdd_toAdd b]
  refine D.commutatorElement_rootPoints_mem hij fun k m n hm hn h c ↦ ?_
  refine Subgroup.mem_iSup_of_mem (k, m, n) (Subgroup.mem_iSup_of_mem ⟨hm, hn, h⟩ ?_)
  refine Subgroup.mem_map_of_mem _ ?_
  simp only [Multiplicative.mem_toSubgroup, Submodule.mem_toAddSubgroup, toAdd_ofAdd]
  exact Submodule.smul_mem _ c
    (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ ha m) (Submodule.pow_mem_pow _ hb n))

/-- **Commutators of root groups.** The commutator of `x_i(A)` and `x_j(A)` lies in the subgroup
generated by the root groups `x_k(A)` with `α_k = m α_i + n α_j` for some `m, n ≥ 1`. If `α_i` and
`α_j` are opposite, then `α_i` and `α_j` themselves are of this form. -/
theorem commutator_range_rootPoints_le :
    ⁅(D.rootPoints (A := A) i).range, (D.rootPoints (A := A) j).range⁆ ≤
      ⨆ (k : ι) (_ : ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧ P.root k = m • P.root i + n • P.root j),
        (D.rootPoints k).range := by
  by_cases hij : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m • P.root i + n • P.root j ≠ 0
  · rw [Subgroup.commutator_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← ofAdd_toAdd a, ← ofAdd_toAdd b]
    exact D.commutatorElement_rootPoints_mem hij fun k m n hm hn h c ↦
      Subgroup.mem_iSup_of_mem k (Subgroup.mem_iSup_of_mem ⟨m, n, hm, hn, h⟩ ⟨_, rfl⟩)
  · push Not at hij
    obtain ⟨m, n, hm, hn, h⟩ := hij
    refine (Subgroup.commutator_mono ?_ ?_).trans (Subgroup.commutator_le_self _)
    · exact le_iSup₂_of_le i ⟨m + 1, n, m.succ_ne_zero, hn, by
        rw [succ_nsmul', add_assoc, h, add_zero]⟩ le_rfl
    · exact le_iSup₂_of_le j ⟨m, n + 1, hm, n.succ_ne_zero, by
        rw [succ_nsmul, ← add_assoc, h, zero_add]⟩ le_rfl

end TauCeti.SplitMaximalTorus.RootGroups
