/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Rename

/-!
# Linear maps and partial derivatives on polynomials supported on a set of variables

A polynomial in `MvPolynomial.supported R s` is a linear combination of the monomials in the
variables of `s`, so two linear maps agree on it once they agree on these monomials
(`MvPolynomial.linearMap_eqOn_supported`). This is the linear analogue of
`MvPolynomial.derivation_eqOn_supported`.

The partial derivatives of such a polynomial are again polynomials in the variables of `s`
(`MvPolynomial.pderiv_mem_supported`), and those along the variables outside `s` vanish
(`MvPolynomial.pderiv_eq_zero_of_mem_supported`).

The algebra endomorphism `MvPolynomial.restrictVars R s` keeps the variables of `s` and sends the
other variables to zero. It keeps exactly the monomials all of whose variables lie in `s`
(`MvPolynomial.coeff_restrictVars`), and it is a retraction onto `MvPolynomial.supported R s`
(`MvPolynomial.restrictVars_eq_self_iff`). Polynomials given on the variables of each set of a
family `A b`, which agree on the variables of every intersection `A b ∩ A b'`, are the restrictions
of one polynomial when there are finitely many variables
(`MvPolynomial.exists_forall_restrictVars_eq`). For the vertex sets of the facets of a simplicial
complex this describes the Stanley–Reisner ring as a ring of compatible families of polynomials
on its facets.

## References

* R. P. Stanley, *Combinatorics and Commutative Algebra*, second edition, Progress in Mathematics
  41, Birkhäuser, 1996, Chapter III (face rings of simplicial complexes).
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

/-- A monomial all of whose variables lie in `s` is kept. -/
theorem restrictVars_monomial_of_subset {d : σ →₀ ℕ} (hd : ↑d.support ⊆ s) (r : R) :
    restrictVars R s (monomial d r) = monomial d r := by
  rw [restrictVars_def, aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  exact Finsupp.prod_congr fun i hi ↦ by rw [Set.indicator_of_mem (hd hi)]

/-- A monomial with a variable outside `s` is sent to zero. -/
theorem restrictVars_monomial_of_not_subset {d : σ →₀ ℕ} (hd : ¬↑d.support ⊆ s) (r : R) :
    restrictVars R s (monomial d r) = 0 := by
  obtain ⟨i, hi, his⟩ := Set.not_subset.1 hd
  rw [restrictVars_def, aeval_monomial, Finsupp.prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hi ?_)
  rw [Set.indicator_of_notMem his, zero_pow (Finsupp.mem_support_iff.1 hi)]

/-- `restrictVars R s` is Mathlib's `MvPolynomial.killCompl` onto the polynomials in the variables
of `s`, followed by the inclusion of these polynomials back into `MvPolynomial σ R`. -/
theorem rename_killCompl_subtypeVal (p : MvPolynomial σ R) :
    rename Subtype.val (killCompl (R := R) (Subtype.val_injective (p := (· ∈ s))) p) =
      restrictVars R s p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun j ↦ ?_
  by_cases hj : j ∈ s
  · rw [AlgHom.comp_apply, restrictVars_X_of_mem hj, ← rename_X (R := R) Subtype.val ⟨j, hj⟩,
      killCompl_rename_app, rename_X]
  · rw [AlgHom.comp_apply, restrictVars_X_of_notMem hj, killCompl_X_of_notMem_range _ (by simpa),
      map_zero]

/-- **The coefficients of `restrictVars R s p`**: those of `p` at the monomials all of whose
variables lie in `s`, and zero elsewhere. -/
@[simp]
theorem coeff_restrictVars (d : σ →₀ ℕ) [Decidable (↑d.support ⊆ s)] (p : MvPolynomial σ R) :
    (restrictVars R s p).coeff d = if ↑d.support ⊆ s then p.coeff d else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    by_cases he : ↑e.support ⊆ s
    · rw [restrictVars_monomial_of_subset he, coeff_monomial]
      split_ifs <;> simp_all
    · rw [restrictVars_monomial_of_not_subset he, coeff_monomial]
      split_ifs <;> simp_all
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp

@[simp]
theorem restrictVars_restrictVars (p : MvPolynomial σ R) :
    restrictVars R s (restrictVars R t p) = restrictVars R (s ∩ t) p := by
  classical
  ext d
  simp only [coeff_restrictVars, Set.subset_inter_iff]
  split_ifs <;> tauto

/-- `restrictVars R s` fixes exactly the polynomials in the variables of `s`. -/
theorem restrictVars_eq_self_iff {p : MvPolynomial σ R} :
    restrictVars R s p = p ↔ p ∈ supported R s := by
  classical
  rw [mem_supported]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).1 hi
    rw [← h, mem_support_iff, coeff_restrictVars] at hd
    exact (ite_ne_right_iff.1 hd).1 hid
  · ext d
    rw [coeff_restrictVars, ite_eq_left_iff]
    intro hd
    by_contra hne
    exact hd ((Finset.coe_subset.2 (support_subset_vars_of_mem_support
      (mem_support_iff.2 (Ne.symm hne)))).trans h)

theorem restrictVars_mem_supported (p : MvPolynomial σ R) : restrictVars R s p ∈ supported R s :=
  restrictVars_eq_self_iff.1 (by rw [restrictVars_restrictVars, Set.inter_self])

/-- `restrictVars R s p` vanishes exactly when every monomial of `p` has a variable outside `s`. -/
theorem restrictVars_eq_zero_iff {p : MvPolynomial σ R} :
    restrictVars R s p = 0 ↔ ∀ d ∈ p.support, ¬↑d.support ⊆ s := by
  classical
  refine ⟨fun h d hd hds ↦ mem_support_iff.1 hd ?_, fun h ↦ ?_⟩
  · simpa [coeff_restrictVars, hds] using congr_arg (·.coeff d) h
  · ext d
    rw [coeff_restrictVars]
    split_ifs with hds
    · exact (notMem_support_iff.1 fun hd ↦ h d hd hds).trans (by simp)
    · simp

/-- **Gluing polynomials along a family of sets of variables.** Let `A b` be a family of sets of
variables, finitely many in all, and let `f b` be a polynomial in the variables of `A b` for
each `b`. If `f b` and `f b'` agree on the variables of `A b ∩ A b'`, then the `f b` are the
restrictions of a single polynomial. -/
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
    simp only [coeff_monomial, Finset.sum_ite_eq', ite_eq_left_iff]
    exact fun hdT ↦ (not_imp_comm.1 (hT d) hdT).symm
  rw [coeff_restrictVars, hcoeff]
  split_ifs with hd
  · exact hg b d hd
  · rw [← hf b, coeff_restrictVars, ite_eq_right hd]

end RestrictVars

end MvPolynomial
