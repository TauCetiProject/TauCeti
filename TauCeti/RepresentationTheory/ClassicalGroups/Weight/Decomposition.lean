/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.weightSpace` and `TauCeti.iSupIndep_weightSpace`; this module also re-exports
-- `Matrix.GeneralLinearGroup.diagonal` and the characters `TauCeti.weightChar` of the diagonal
-- torus.
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
-- `TauCeti.IsRationalRep` and its basis-free coordinate-entry form.
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
-- The restriction of a rational function to the diagonal torus; this module also re-exports
-- `TauCeti.laurentFunctions` and `TauCeti.linearIndependent_weightCharHom`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LaurentFunctions

/-!
# The weight-space decomposition of a rational representation

A rational representation of `GL n ℂ` is the internal direct sum of its weight spaces: the
diagonal torus is simultaneously diagonalizable on it, and every joint eigencharacter occurring in
it is among the monomial characters `t ↦ ∏ i, tᵢ ^ lᵢ` of the torus. Which of those characters
actually occur — equivalently, which weight spaces are nonzero — is not determined here, except
that those of a polynomial representation have nonnegative exponents; the decomposition is indexed
by all of `Fin n → ℤ`. This file proves that
(`TauCeti.IsRationalRep.isInternal_weightSpace`), completing the decomposition that
`TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic` establishes only for the standard
representation.

Rationality is what carries the argument, and it cannot be dropped: an abstract representation of
the torus `(ℂˣ)ⁿ` on a finite-dimensional space need not be diagonalizable at all, and even a
diagonalizable one has joint eigencharacters that are arbitrary homomorphisms `(ℂˣ)ⁿ → ℂˣ`,
almost none of which is a monomial `t ↦ ∏ tᵢ ^ lᵢ`. Rationality forces both.

The proof is the **Laurent expansion** of the torus action. Restricted along
`Matrix.GeneralLinearGroup.diagonal`, the
matrix entries of `ρ` are Laurent functions on the torus
(`TauCeti.comp_diagGL_mem_laurentFunctions`), so `ρ (GeneralLinearGroup.diagonal t)` is a finite sum
`∑_l (∏ i, tᵢ ^ lᵢ) • A l` with coefficients `A l` in `Module.End ℂ W` that do not depend on `t`
(`TauCeti.IsRationalRep.exists_forall_diagGL_eq_sum_smul`). Comparing the expansion of
`ρ (GeneralLinearGroup.diagonal (s * t))` with that of
`ρ (GeneralLinearGroup.diagonal s) ∘ ρ (GeneralLinearGroup.diagonal t)` and using the linear
independence
of distinct characters
(`TauCeti.linearIndependent_weightCharHom`) identifies the coefficients term by term:
`ρ (GeneralLinearGroup.diagonal s)`
acts on the image of `A l` by the character of `l`, so that image lies in the weight space of `l`
(`TauCeti.apply_mem_weightSpace_of_forall_diagGL_eq_sum_smul`). Evaluating the expansion at `t = 1`
writes the identity as `∑_l A l`, so every vector is a sum of weight vectors.

The tensor, symmetric and exterior powers of the standard representation are polynomial
(`TauCeti.isPolynomialRep_tensorPowerRep` and its companions), hence rational
(`TauCeti.IsPolynomialRep.isRationalRep`), so their decompositions are instances of the theorem
below and are not restated as separate declarations.

No `[FiniteDimensional ℂ W]` hypothesis is assumed: it is implied by `TauCeti.IsRationalRep.finite`,
and an unused hypothesis on the statement would be both weaker and flagged by the linter.

## Main results

* `TauCeti.IsRationalRep.exists_forall_diagGL_eq_sum_smul`: the Laurent expansion of a rational
  representation on the diagonal torus.
* `TauCeti.apply_mem_weightSpace_of_forall_diagGL_eq_sum_smul`: the coefficients of such an
  expansion take their values in the weight space of their exponent. This step mentions no
  rationality, so it is stated over an arbitrary infinite field; only the results whose hypothesis
  is the `ℂ`-pinned `TauCeti.IsRationalRep` or `TauCeti.IsPolynomialRep` are stated over `ℂ`.
* `TauCeti.IsRationalRep.iSup_weightSpace_eq_top` and
  `TauCeti.IsRationalRep.isInternal_weightSpace`: **a rational representation of `GL n ℂ` is the
  internal direct sum of its weight spaces.**
* `TauCeti.IsRationalRep.exists_weightSpace_ne_bot`: a nonzero rational representation has a
  weight.
* `TauCeti.IsPolynomialRep.nonneg_of_weightSpace_ne_bot`: the weights of a polynomial representation
  have nonnegative coordinates.
* `TauCeti.finite_setOf_weightSpace_ne_bot`: a finite-dimensional representation has only finitely
  many weights. This reads off the independence of the weight spaces alone, so it needs neither
  rationality nor an infinite field.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants* (2009), Section 1.5.
-/

public section

open Matrix

universe u v

namespace TauCeti

variable {n : ℕ}

section Expansion

variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **The Laurent expansion of a rational representation on the diagonal torus.** The action of
`GeneralLinearGroup.diagonal t` is a finite sum `∑ l ∈ S, (∏ i, tᵢ ^ lᵢ) • A l` whose coefficients
`A l` do not depend
on `t`: the matrix entries of `ρ` restrict to Laurent functions on the torus, and a Laurent
function is a finite combination of characters. -/
theorem IsRationalRep.exists_forall_diagGL_eq_sum_smul (h : IsRationalRep ρ) :
    ∃ (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → Module.End ℂ W),
      ∀ t : Fin n → ℂˣ, ρ (GeneralLinearGroup.diagonal t) = ∑ l ∈ S, weightCharHom ℂ l t • A l := by
  classical
  obtain ⟨b, -, -, -⟩ := (isRationalRep_iff ρ).mp h
  have hlaurent : ∀ q : Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W),
      (fun t : Fin n → ℂˣ ↦ LinearMap.toMatrix b b (ρ (GeneralLinearGroup.diagonal t)) q.1 q.2)
        ∈ laurentFunctions ℂ (Fin n) := fun q ↦
    comp_diagGL_mem_laurentFunctions
      ((isRationalRep_iff_forall_mem_rationalFunctions b).mp h q.1 q.2)
  choose c hc using fun q ↦
    Finsupp.mem_span_range_iff_exists_finsupp.mp
      ((mem_laurentFunctions_iff ℂ (Fin n)).mp (hlaurent q))
  refine ⟨Finset.univ.biUnion fun q ↦ (c q).support,
    fun l ↦ (LinearMap.toMatrix b b).symm (Matrix.of fun i j ↦ c (i, j) l), fun t ↦ ?_⟩
  refine (LinearMap.toMatrix b b).injective ?_
  rw [map_sum]
  ext i j
  have hsub : (c (i, j)).support ⊆ Finset.univ.biUnion fun q ↦ (c q).support :=
    fun l hl ↦ Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hl⟩
  have hleft : LinearMap.toMatrix b b (ρ (GeneralLinearGroup.diagonal t)) i j
      = ∑ l ∈ Finset.univ.biUnion fun q ↦ (c q).support, c (i, j) l * weightCharHom ℂ l t := by
    rw [← congrFun (hc (i, j)) t, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_subset hsub fun l _ hl ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hl, zero_smul, Pi.zero_apply]
  rw [hleft, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, LinearEquiv.apply_symm_apply]
  rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_comm]

end Expansion

section Coefficients

variable {K : Type v} [Field K] [Infinite K]
variable {W : Type u} [AddCommGroup W] [Module K W]
variable {ρ : Representation K (GL (Fin n) K) W}

/-- **The coefficient operators are torus-equivariant against every functional.** If a
representation expands over a finite set of characters with `End`-valued coefficients, then each
coefficient `A l` scales by its own character `l` under the diagonal torus, as tested by any
linear functional. -/
private theorem apply_diagGL_coeff_eq_weightCharHom_mul {S : Finset (Fin n → ℤ)}
    {A : (Fin n → ℤ) → Module.End K W}
    (hA : ∀ t : Fin n → Kˣ, ρ (GeneralLinearGroup.diagonal t) = ∑ l ∈ S, weightCharHom K l t • A l)
    {l : Fin n → ℤ} (hl : l ∈ S) (ψ : W →ₗ[K] K) (s : Fin n → Kˣ) (w : W) :
    ψ (ρ (GeneralLinearGroup.diagonal s) (A l w)) = weightCharHom K l s * ψ (A l w) := by
  -- compare the expansion of `ρ (GeneralLinearGroup.diagonal (s * t))` with the composite
  -- `ρ (GeneralLinearGroup.diagonal s) ∘ ρ (GeneralLinearGroup.diagonal t)`:
  -- both are combinations of the characters with `End`-valued coefficients, and distinct characters
  -- are linearly independent, so the coefficients agree term by term
  have hψ : ∀ (ψ : W →ₗ[K] K) (t : Fin n → Kˣ) (v : W),
      ψ (ρ (GeneralLinearGroup.diagonal t) v) = ∑ l' ∈ S, weightCharHom K l' t * ψ (A l' v) := by
    intro ψ t v
    rw [hA t, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun l' _ ↦ by
      rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
  have hli := linearIndependent_weightCharHom (K := K) (κ := Fin n)
  rw [linearIndependent_iff'] at hli
  have hsum : ∑ l' ∈ S,
      (ψ (ρ (GeneralLinearGroup.diagonal s) (A l' w)) - weightCharHom K l' s * ψ (A l' w)) •
        ⇑(weightCharHom K l') = 0 := by
    funext t
    have e1 := hψ (ψ ∘ₗ ρ (GeneralLinearGroup.diagonal s)) t w
    have e2 := hψ ψ (s * t) w
    have e3 : ρ (GeneralLinearGroup.diagonal (s * t)) w =
        ρ (GeneralLinearGroup.diagonal s) (ρ (GeneralLinearGroup.diagonal t) w) := by
      rw [map_mul, map_mul, mul_apply_eq_comp]
    rw [e3] at e2
    simp only [LinearMap.coe_comp, Function.comp_apply] at e1
    have e4 : ∑ l' ∈ S, weightCharHom K l' t * ψ (ρ (GeneralLinearGroup.diagonal s) (A l' w))
        = ∑ l' ∈ S, weightCharHom K l' s * weightCharHom K l' t * ψ (A l' w) := by
      rw [← e1, e2]
      exact Finset.sum_congr rfl fun l' _ ↦ by rw [map_mul, mul_assoc]
    rw [Finset.sum_apply, Pi.zero_apply]
    have e5 : ∀ l' : Fin n → ℤ,
        ((ψ (ρ (GeneralLinearGroup.diagonal s) (A l' w)) - weightCharHom K l' s * ψ (A l' w)) •
          ⇑(weightCharHom K l')) t
          = weightCharHom K l' t * ψ (ρ (GeneralLinearGroup.diagonal s) (A l' w))
            - weightCharHom K l' s * weightCharHom K l' t * ψ (A l' w) := by
      intro l'
      rw [Pi.smul_apply, smul_eq_mul, sub_mul]
      ring
    rw [Finset.sum_congr rfl fun l' _ ↦ e5 l', Finset.sum_sub_distrib, e4, sub_self]
  exact sub_eq_zero.mp (hli S _ hsum l hl)

/-- **The coefficients of a Laurent expansion take their values in the weight spaces.** If the
torus acts through a finite sum `∑ l ∈ S, (∏ i, tᵢ ^ lᵢ) • A l`, then every value of `A l` is a
weight vector of weight `l`. Nothing is claimed here about `A l` being idempotent, or acting as
the identity on the weight space of `l`; only its image is located.

Nothing in this statement refers to rationality, so the base field is an arbitrary infinite field:
the argument only needs distinct characters of the torus to stay linearly independent. -/
theorem apply_mem_weightSpace_of_forall_diagGL_eq_sum_smul {S : Finset (Fin n → ℤ)}
    {A : (Fin n → ℤ) → Module.End K W}
    (hA : ∀ t : Fin n → Kˣ, ρ (GeneralLinearGroup.diagonal t) = ∑ l ∈ S, weightCharHom K l t • A l)
    {l : Fin n → ℤ} (hl : l ∈ S) (w : W) : A l w ∈ weightSpace ρ l := by
  -- vectors are separated by the dual, so the all-functionals statement gives the equality
  refine (mem_weightSpace_iff ρ l (A l w)).mpr fun s ↦ ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro ψ
  rw [map_sub, map_smul, smul_eq_mul, ← weightCharHom_apply K l s, sub_eq_zero]
  exact apply_diagGL_coeff_eq_weightCharHom_mul hA hl ψ s w

end Coefficients

section Decomposition

variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **The weight spaces of a rational representation span it.** Evaluating the Laurent expansion
at the identity of the torus writes the identity endomorphism as the sum of the expansion
coefficients, and each of those takes its values in a weight space. -/
theorem IsRationalRep.iSup_weightSpace_eq_top (h : IsRationalRep ρ) :
    ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤ := by
  obtain ⟨S, A, hA⟩ := h.exists_forall_diagGL_eq_sum_smul
  have hone : (1 : Module.End ℂ W) = ∑ l ∈ S, A l := by
    have h1 := hA 1
    rw [map_one, map_one] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_one, one_smul]
  refine top_le_iff.mp fun w _ ↦ ?_
  have hw : w = ∑ l ∈ S, A l w := by
    have hval := congrArg (fun f : Module.End ℂ W ↦ f w) hone
    simpa only [one_apply_eq_self, LinearMap.sum_apply] using hval
  rw [hw]
  exact Submodule.sum_mem _ fun l hl ↦ Submodule.mem_iSup_of_mem l
    (apply_mem_weightSpace_of_forall_diagGL_eq_sum_smul hA hl w)

/-- **A nonzero rational representation has a weight.** Its weight spaces span it, so they cannot
all be zero. -/
theorem IsRationalRep.exists_weightSpace_ne_bot [Nontrivial W] (h : IsRationalRep ρ) :
    ∃ l : Fin n → ℤ, weightSpace ρ l ≠ ⊥ := by
  by_contra! hbot
  have htop := h.iSup_weightSpace_eq_top
  simp only [hbot, iSup_bot] at htop
  exact bot_ne_top htop

/-- **The weights of a polynomial representation are nonnegative.** If the weight `l` occurs in a
polynomial representation of `GL n ℂ`, then every coordinate of `l` is nonnegative: on the one
parameter subgroup `z ↦ diag(1, …, z, …, 1)` the matrix entries are polynomials in `z`, while a
vector of weight `l` is scaled by `z ^ lᵢ`. -/
theorem IsPolynomialRep.nonneg_of_weightSpace_ne_bot (h : IsPolynomialRep ρ) {l : Fin n → ℤ}
    (hl : weightSpace ρ l ≠ ⊥) (i : Fin n) : 0 ≤ l i := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
  obtain ⟨b, P, hP⟩ := (isPolynomialRep_iff ρ).mp h
  obtain ⟨j, hj⟩ : ∃ j, b.repr w j ≠ 0 := by
    by_contra! h0
    exact hw0 (b.ext_elem fun j ↦ by rw [h0 j, map_zero, zero_apply])
  by_contra! hi
  -- The entries of `diag(1, …, X, …, 1)` specialize at `X = z` to those of `diag(1, …, z, …, 1)`.
  let D : Matrix (Fin n) (Fin n) (Polynomial ℂ) := diagonal (Pi.mulSingle i Polynomial.X)
  have hD (z : ℂˣ) (r : Fin n × Fin n) : (D r.1 r.2).eval (z : ℂ) =
      (GeneralLinearGroup.diagonal (Pi.mulSingle i z) : Matrix (Fin n) (Fin n) ℂ) r.1 r.2 := by
    rw [GeneralLinearGroup.coe_diagonal_apply]
    simp only [D, diagonal_apply, Pi.mulSingle_apply]
    split_ifs <;> simp
  -- The `j`-th coordinate of `ρ (diag(1, …, z, …, 1)) w`, as a polynomial in `z`.
  let p : Polynomial ℂ :=
    ∑ q, MvPolynomial.aeval (fun r ↦ D r.1 r.2) (P j q) * Polynomial.C (b.repr w q)
  have hp (z : ℂˣ) : p.eval (z : ℂ) = (z : ℂ) ^ l i * b.repr w j := by
    have hentry (q) : (MvPolynomial.aeval (fun r ↦ D r.1 r.2) (P j q)).eval (z : ℂ) =
        LinearMap.toMatrix b b (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle i z))) j q := by
      rw [hP, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
      simp only [Polynomial.coe_aeval_eq_eval, hD, MvPolynomial.aeval_eq_eval]
    have hw' := congrFun (LinearMap.toMatrix_mulVec_repr b b
      (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle i z))) w) j
    rw [apply_of_mem_weightSpace hw, weightChar_apply, torusCharacter_mulSingle] at hw'
    simpa [p, Polynomial.eval_finsetSum, hentry, mulVec, dotProduct] using hw'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, l i = -((k + 1 : ℕ) : ℤ) := ⟨(-l i - 1).toNat, by lia⟩
  have hX : Polynomial.X ^ (k + 1) * p = Polynomial.C (b.repr w j) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z hz ↦ ?_)
    have hz' : z ≠ 0 := hz
    have := hp (Units.mk0 z hz')
    rw [Units.val_mk0, hk, _root_.zpow_neg, zpow_natCast] at this
    simp [this, hz']
  exact hj (by simpa using (congrArg (Polynomial.eval 0) hX).symm)

/-- **The weight-space decomposition.** A rational representation of `GL n ℂ` is the internal direct
sum of its weight spaces: the diagonal torus is simultaneously diagonalizable on it, and the
decomposition is indexed by the integer weights `l`, the summand at `l` being the joint eigenspace
of the character `t ↦ ∏ i, tᵢ ^ lᵢ`. The sum runs over all of `Fin n → ℤ`; which weights actually
occur — that is, for which `l` the summand is nonzero — is not part of the statement. It is named
for its conclusion, matching the standard- representation case
`TauCeti.isInternal_weightSpace_stdRep`. -/
theorem IsRationalRep.isInternal_weightSpace (h : IsRationalRep ρ) :
    DirectSum.IsInternal fun l : Fin n → ℤ ↦ weightSpace ρ l :=
  isInternal_weightSpace_of_iSup_eq_top weightChar_injective h.iSup_weightSpace_eq_top

end Decomposition

section Finiteness

variable {K : Type v} [Field K]
variable {W : Type u} [AddCommGroup W] [Module K W]

/-- **A finite-dimensional representation has only finitely many weights.** Its weight spaces are
independent as soon as distinct weights give distinct characters, and an independent family of
submodules of a finite-dimensional module has only finitely many nonzero members. For a rational
representation the finiteness hypothesis comes from `TauCeti.IsRationalRep.finite`. -/
theorem finite_setOf_weightSpace_ne_bot [Module.Finite K W]
    (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (ρ : Representation K (GL (Fin n) K) W) :
    {l : Fin n → ℤ | weightSpace ρ l ≠ ⊥}.Finite :=
  Set.finite_coe_iff.mp
    (@Fintype.finite _ (iSupIndep_weightSpace hchar ρ).fintypeNeBotOfFiniteDimensional)

end Finiteness

end TauCeti
