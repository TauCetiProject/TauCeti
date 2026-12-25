/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Polynomials supported on a set of variables: linear maps, derivatives, restriction

A polynomial in `MvPolynomial.supported R s` is a linear combination of the monomials in the
variables of `s`, so two linear maps agree on it once they agree on these monomials
(`MvPolynomial.linearMap_eqOn_supported`). This is the linear analogue of
`MvPolynomial.derivation_eqOn_supported`.

The partial derivatives of such a polynomial are again polynomials in the variables of `s`
(`MvPolynomial.pderiv_mem_supported`), and those along the variables outside `s` vanish
(`MvPolynomial.pderiv_eq_zero_of_mem_supported`), as do the second derivatives along a pair of
variables not both in `s` (`MvPolynomial.pderiv_pderiv_eq_zero_of_mem_supported`).

The products of a polynomial in the variables of `s` and one in the variables of `t` span the
polynomials in the variables of `s ∪ t` (`MvPolynomial.toSubmodule_supported_mul_supported`). For
variables renamed along two maps whose ranges cover all variables, every polynomial is a finite sum
of such products (`MvPolynomial.toSubmodule_range_rename_mul_range_rename`).

The algebra endomorphism `MvPolynomial.restrictVars R s` keeps the variables of `s` and sends the
other variables to zero. It keeps exactly the monomials all of whose variables lie in `s`
(`MvPolynomial.coeff_restrictVars`), and it is a retraction onto `MvPolynomial.supported R s`
(`MvPolynomial.restrictVars_eq_self_iff`). It creates no new monomials
(`MvPolynomial.support_restrictVars_subset`), so it preserves every space
`MvPolynomial.restrictSupport R T` of polynomials whose exponent vectors lie in a set `T`
(`MvPolynomial.restrictVars_mem_restrictSupport`). Setting a variable `X j` to zero kills `p`
exactly when `X j` divides `p` (`MvPolynomial.restrictVars_compl_singleton_eq_zero_iff`).
Polynomials given on the variables of each set of a
family `A b`, which agree on the variables of every intersection `A b ∩ A b'`, are the restrictions
of one polynomial when there are finitely many variables
(`MvPolynomial.exists_forall_restrictVars_eq`). This is the gluing step used in
`TauCeti.Toric.mem_range_vertexRestriction_iff` to describe the image of the restriction of a
facet ring to the vertices of a polytope.

## References

* R. P. Stanley, *Combinatorics and Commutative Algebra*, second edition, Progress in Mathematics
  41, Birkhäuser, 1996, Chapter III (face rings of simplicial complexes).

## Attribution

`MvPolynomial.toSubmodule_range_rename_mul_range_rename` is adapted from `New.mem_rename_range_mul`
in `src/Lib/General/Algebra/MultivariatePolynomials.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache
2.0), which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0).
`MvPolynomial.pderiv_pderiv_eq_zero_of_mem_supported` is adapted from a step of
`New.Rows.polyMatrixCoeff_eq_of_linSubst_eq_smul` in `src/Lib/SiegelWeil/Reproduction.lean` of the
same repository at the same commit (Copyright 2026 Anthropic, PBC).
-/

public section

namespace MvPolynomial

variable {σ R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Two linear maps out of `MvPolynomial σ R` agree on the polynomials in the variables of `s`
once they agree on the monomials with coefficient `1` in these variables. -/
theorem linearMap_eqOn_supported {s : Set σ} {f g : MvPolynomial σ R →ₗ[R] M}
    (h : ∀ m : σ →₀ ℕ, ↑m.support ⊆ s → f (monomial m 1) = g (monomial m 1)) :
    Set.EqOn f g (supported R s) := by
  intro p hp
  rw [SetLike.mem_coe, mem_supported] at hp
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← mul_one (p.coeff m), ← smul_eq_mul, ← smul_monomial, map_smul, map_smul,
    h m fun i hi ↦ hp (support_subset_vars_of_mem_support hm hi)]

/-- The partial derivative of a polynomial in the variables of `s` along a variable outside `s`
vanishes. -/
theorem pderiv_eq_zero_of_mem_supported {s : Set σ} {p : MvPolynomial σ R}
    (hp : p ∈ supported R s) {i : σ} (hi : i ∉ s) : pderiv i p = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h ↦ hi (mem_supported.1 hp h)

/-- The partial derivatives of a polynomial in the variables of `s` are polynomials in the
variables of `s`. -/
theorem pderiv_mem_supported {s : Set σ} {p : MvPolynomial σ R} (hp : p ∈ supported R s) (i : σ) :
    pderiv i p ∈ supported R s :=
  mem_supported.2 ((Finset.coe_subset.2 (vars_pderiv_subset i p)).trans (mem_supported.1 hp))

/-- The second partial derivatives of a polynomial in the variables of `s` along two variables
that are not both in `s` vanish. -/
theorem pderiv_pderiv_eq_zero_of_mem_supported {s : Set σ} {p : MvPolynomial σ R}
    (hp : p ∈ supported R s) {i j : σ} (h : ¬(i ∈ s ∧ j ∈ s)) : pderiv i (pderiv j p) = 0 := by
  by_cases hj : j ∈ s
  · exact pderiv_eq_zero_of_mem_supported (pderiv_mem_supported hp j) fun hi ↦ h ⟨hi, hj⟩
  · rw [pderiv_eq_zero_of_mem_supported hp hj, map_zero]

/-! ### Products of polynomials in two sets of variables -/

/-- The products of a polynomial in the variables of `s` and one in the variables of `t` span the
polynomials in the variables of `s ∪ t`. -/
theorem toSubmodule_supported_mul_supported (s t : Set σ) :
    Subalgebra.toSubmodule (supported R s) * Subalgebra.toSubmodule (supported R t) =
      Subalgebra.toSubmodule (supported R (s ∪ t)) := by
  rw [supported_eq_adjoin_X, supported_eq_adjoin_X, supported_eq_adjoin_X, Set.image_union,
    Algebra.adjoin_union_coe_submodule]

/-- If the ranges of `p` and `q` cover the variables, every polynomial is a finite sum of products
of a polynomial in the variables `p k` and one in the variables `q k`. -/
theorem toSubmodule_range_rename_mul_range_rename {κ κ' : Type*} {p : κ → σ} {q : κ' → σ}
    (h : Set.range p ∪ Set.range q = Set.univ) :
    Subalgebra.toSubmodule (rename (R := R) p).range *
      Subalgebra.toSubmodule (rename (R := R) q).range = ⊤ := by
  simp only [rename_eq_aeval, aeval_range, ← Algebra.adjoin_union_coe_submodule, Set.range_comp,
    ← Set.image_union, h, Set.image_univ, adjoin_range_X, Algebra.top_toSubmodule]

/-! ### Keeping the variables of a set -/

section RestrictVars

variable (R) in
/-- The algebra endomorphism of `MvPolynomial σ R` keeping the variables in `s` and sending the
other variables to zero. It keeps exactly the monomials all of whose variables lie in `s`
(`MvPolynomial.coeff_restrictVars`) and is a retraction onto `MvPolynomial.supported R s`
(`MvPolynomial.restrictVars_eq_self_iff`). -/
noncomputable def restrictVars (s : Set σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (s.indicator X)

variable {s t : Set σ}

theorem restrictVars_def (s : Set σ) : restrictVars R s = aeval (s.indicator X) :=
  (rfl)

@[simp]
theorem restrictVars_X_of_mem {i : σ} (hi : i ∈ s) : restrictVars R s (X i) = X i := by
  simp [restrictVars_def, hi]

@[simp]
theorem restrictVars_X_of_notMem {i : σ} (hi : i ∉ s) : restrictVars R s (X i) = 0 := by
  simp [restrictVars_def, hi]

/-- `restrictVars R s` sends `X i` to `if i ∈ s then X i else 0`; this is the form of the map in
Mathlib's `MvPolynomial.aeval_ite_mem_eq` and `MvPolynomial.aeval_ite_mem_eq_self`. -/
theorem restrictVars_eq_aeval_ite (s : Set σ) [DecidablePred (· ∈ s)] :
    restrictVars R s = aeval fun i ↦ if i ∈ s then X i else 0 := by
  rw [restrictVars_def]
  congr 1
  exact funext fun i ↦ Set.indicator_apply s X i

/-- **The coefficients of `restrictVars R s p`**: those of `p` at the monomials all of whose
variables lie in `s`, and zero elsewhere. -/
@[simp]
theorem coeff_restrictVars (d : σ →₀ ℕ) [Decidable (↑d.support ⊆ s)] (p : MvPolynomial σ R) :
    (restrictVars R s p).coeff d = if ↑d.support ⊆ s then p.coeff d else 0 := by
  classical
  rw [restrictVars_eq_aeval_ite, aeval_ite_mem_eq, coeff_sum]
  simp only [apply_ite (fun q : MvPolynomial σ R ↦ q.coeff d), coeff_monomial]
  rw [Finset.sum_eq_single d (fun e _ hed ↦ by simp [Ne.symm hed]) (fun hd ↦ by
    simp [notMem_support_iff.1 hd])]
  split_ifs <;> simp_all

/-- Every monomial of `restrictVars R s p` is a monomial of `p`. -/
theorem support_restrictVars_subset (s : Set σ) (p : MvPolynomial σ R) :
    (restrictVars R s p).support ⊆ p.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_restrictVars] at hd
  exact mem_support_iff.2 fun h ↦ hd (by rw [h, ite_self])

/-- If the exponent vector of every monomial of `p` lies in `T`, then the same holds for
`restrictVars R s p`. -/
theorem restrictVars_mem_restrictSupport {T : Set (σ →₀ ℕ)} {p : MvPolynomial σ R}
    (hp : p ∈ restrictSupport R T) (s : Set σ) : restrictVars R s p ∈ restrictSupport R T :=
  (mem_restrictSupport_iff R).2 <|
    (Finset.coe_subset.2 (support_restrictVars_subset s p)).trans ((mem_restrictSupport_iff R).1 hp)

/-- A monomial all of whose variables lie in `s` is kept. -/
theorem restrictVars_monomial_of_subset {d : σ →₀ ℕ} (hd : ↑d.support ⊆ s) (r : R) :
    restrictVars R s (monomial d r) = monomial d r := by
  classical
  ext e
  rw [coeff_restrictVars, coeff_monomial]
  split_ifs <;> simp_all

/-- A monomial with a variable outside `s` is sent to zero. -/
theorem restrictVars_monomial_of_not_subset {d : σ →₀ ℕ} (hd : ¬↑d.support ⊆ s) (r : R) :
    restrictVars R s (monomial d r) = 0 := by
  classical
  ext e
  rw [coeff_restrictVars, coeff_monomial]
  split_ifs <;> simp_all

@[simp]
theorem restrictVars_restrictVars (p : MvPolynomial σ R) :
    restrictVars R s (restrictVars R t p) = restrictVars R (s ∩ t) p := by
  classical
  ext d
  simp only [coeff_restrictVars, Set.subset_inter_iff]
  split_ifs <;> tauto

theorem restrictVars_mem_supported (p : MvPolynomial σ R) :
    restrictVars R s p ∈ supported R s := by
  classical
  refine mem_supported.2 fun i hi ↦ ?_
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).1 hi
  rw [mem_support_iff, coeff_restrictVars] at hd
  split_ifs at hd with hds
  · exact hds hid
  · exact absurd rfl hd

/-- `restrictVars R s` fixes exactly the polynomials in the variables of `s`. -/
theorem restrictVars_eq_self_iff {p : MvPolynomial σ R} :
    restrictVars R s p = p ↔ p ∈ supported R s := by
  classical
  refine ⟨fun h ↦ h ▸ restrictVars_mem_supported p, fun h ↦ ?_⟩
  rw [restrictVars_eq_aeval_ite]
  exact aeval_ite_mem_eq_self p (mem_supported.1 h)

/-- `restrictVars R s p` vanishes exactly when every monomial of `p` has a variable outside `s`. -/
theorem restrictVars_eq_zero_iff {p : MvPolynomial σ R} :
    restrictVars R s p = 0 ↔ ∀ d ∈ p.support, ¬↑d.support ⊆ s := by
  classical
  have hker := span_X_image_eq_ker_aeval_ite_mem (R := R) sᶜ
  simp only [compl_compl] at hker
  rw [restrictVars_eq_aeval_ite, ← RingHom.coe_coe, ← RingHom.mem_ker, ← hker,
    mem_ideal_span_X_image]
  simp only [Set.not_subset, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff]
  exact forall₂_congr fun d _ ↦ ⟨fun ⟨i, his, hi⟩ ↦ ⟨i, hi, his⟩, fun ⟨i, hi, his⟩ ↦ ⟨i, his, hi⟩⟩

/-- Setting the variable `X j` to zero kills `p` exactly when `X j` divides `p`, that is, when `X j`
occurs in every monomial of `p`. -/
theorem restrictVars_compl_singleton_eq_zero_iff {j : σ} {p : MvPolynomial σ R} :
    restrictVars R {j}ᶜ p = 0 ↔ X j ∣ p := by
  rw [restrictVars_eq_zero_iff, X_dvd_iff]
  refine forall₂_congr fun d _ ↦ ?_
  rw [Set.subset_compl_singleton_iff, Finset.mem_coe, Finsupp.mem_support_iff, not_not]

/-- **Gluing polynomials along a family of sets of variables.** Suppose there are finitely many
variables, let `A b` be any family of sets of variables, and let `f b` be a polynomial in the
variables of `A b` for each `b`. If `f b` and `f b'` agree on the variables of `A b ∩ A b'`, then
the `f b` are the restrictions of a single polynomial. -/
theorem exists_forall_restrictVars_eq [Finite σ] {β : Type*} (A : β → Set σ)
    (f : β → MvPolynomial σ R) (hf : ∀ b, restrictVars R (A b) (f b) = f b)
    (h : ∀ b b', restrictVars R (A b ∩ A b') (f b) = restrictVars R (A b ∩ A b') (f b')) :
    ∃ p, ∀ b, restrictVars R (A b) p = f b := by
  classical
  have := Fintype.ofFinite σ
  -- The coefficient at `d` is read off from any `f b` with `A b` containing the variables of `d`;
  -- the choice depends only on the support of `d`, so finitely many `f b` are involved.
  let g : (σ →₀ ℕ) → R := fun d ↦ if hd : ∃ b, ↑d.support ⊆ A b then (f hd.choose).coeff d else 0
  have hg (b : β) (d : σ →₀ ℕ) (hd : ↑d.support ⊆ A b) : g d = (f b).coeff d := by
    have hex : ∃ b, ↑d.support ⊆ A b := ⟨b, hd⟩
    have hb := congr_arg (·.coeff d) (h hex.choose b)
    simp only [coeff_restrictVars, Set.subset_inter hex.choose_spec hd, ite_true] at hb
    simp only [g, hex, dite_true, hb]
  let T : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun t : Finset σ ↦
    if ht : ∃ b, ↑t ⊆ A b then (f ht.choose).support else ∅
  have hT (d : σ →₀ ℕ) (hd : g d ≠ 0) : d ∈ T := by
    have hex : ∃ b, ↑d.support ⊆ A b := by
      by_contra hne
      exact hd (by simp only [g, hne, dite_false])
    refine Finset.mem_biUnion.2 ⟨d.support, Finset.mem_univ _, ?_⟩
    simp only [hex, dite_true, mem_support_iff]
    simpa only [g, hex, dite_true] using hd
  refine ⟨∑ d ∈ T, monomial d (g d), fun b ↦ ?_⟩
  ext d
  have hcoeff : (∑ e ∈ T, monomial e (g e)).coeff d = g d := by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq, ite_eq_left_iff]
    exact fun hdT ↦ (not_imp_comm.1 (hT d) hdT).symm
  rw [coeff_restrictVars, hcoeff]
  split_ifs with hd
  · exact hg b d hd
  · rw [← hf b, coeff_restrictVars, ite_eq_right hd]

end RestrictVars

end MvPolynomial
