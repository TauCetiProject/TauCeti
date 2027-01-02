/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Euler
public import TauCeti.Geometry.Variational.PolynomialJet.FieldEvaluation
import Mathlib.Algebra.MvPolynomial.Monad
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.Finsupp.Multiset

/-!
# Differential substitutions and the Euler chain rule

A *differential substitution* expresses new field components `vᵇ` as jet expressions
`vᵇ = ψ_b(x, j u)` in old ones. On polynomial jets it is the algebra map
`PolynomialJet.substitution ψ`, which fixes the base coordinates and sends `vᵇ_K` to the total
derivative `D_K ψ_b`. It is evaluation along the field `ψ` (`TauCeti.PolynomialJet.fieldEval`) in
the algebra of polynomial jets itself, so it commutes with total derivatives. Conversely, every
algebra map that fixes the base coordinates and commutes with total derivatives is a differential
substitution (`PolynomialJet.eq_substitution`), and differential substitutions compose
(`PolynomialJet.substitution_comp`).

The Euler chain rule is stated with the formal transpose `ℓ_gᵗ` of the linearization of a jet
expression (`PolynomialJet.linearizationTranspose`, in `PolynomialJet.Euler`), which sends `F` to
`ℓ_gᵗ(F)_a = ∑_J (-D)_J ((∂g/∂uᵃ_J) F)`.

## Main results

* `PolynomialJet.eq_substitution`: the algebra maps of polynomial jets which fix the base
  coordinates and commute with total derivatives are exactly the differential substitutions.
* `PolynomialJet.euler_substitution`: **the Euler chain rule** for a differential substitution,

  `E_a(L ∘ ψ) = ∑_b ℓ_(ψ_b)ᵗ(E_b(L) ∘ ψ)_a`.

  The Euler expression of the substituted Lagrangian is the transpose of the linearization of the
  substitution, applied to the substituted Euler expression of `L`.
* `PolynomialJet.euler_substitution_mem_stage`: for a Lagrangian of jet order `r` and a
  substitution of jet order `s`, this Euler expression has jet order at most `2 r + 2 s`.

For instance, for one field and the substitution `v = u + D₁ u`, the linearization is `1 + D₁`
and its transpose is `1 - D₁`, so `E_u(L ∘ ψ) = (1 - D₁)(E_v(L) ∘ ψ)`. A pointwise substitution
`v = u²` has the order-zero transpose `2u`.

These are identities of polynomial jet expressions over an arbitrary commutative ring: no smooth
sections, integrals or fundamental lemma are involved, and the transpose is taken with respect to
the coordinate density `dⁿx`.

## References

* P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed. (1993), Chapter 5,
  for Fréchet derivatives of differential functions and their adjoints.
* I. M. Anderson, *The Variational Bicomplex* (1989), Chapter 2, §B.
* G. Barnich, R. Fulp, T. Lada, J. Stasheff, *The sh Lie structure of Poisson brackets in field
  theory*, arXiv:hep-th/9702176v1, §3.2, equations (25)–(26), for the transpose of a differential
  operator by integration by parts.
-/

public section

namespace TauCeti

namespace PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι α β γ : Type*} [CommRing R] [Fintype ι]

/-! ### Differential substitutions -/

section Substitution

/-- The differential substitution `vᵇ ↦ ψ_b`: the algebra map of polynomial jets which fixes the
base coordinates and sends the field coordinate `vᵇ_K` to the total derivative `D_K ψ_b`. It is
evaluation along the field `ψ` in the algebra of polynomial jets with its total derivatives. -/
def substitution (ψ : β → PolynomialJet R ι α) :
    PolynomialJet R ι β →ₐ[R] PolynomialJet R ι α :=
  fieldEval (fun i ↦ totalDeriv i) commute_totalDeriv (fun j ↦ X (Sum.inl j)) ψ

theorem substitution_def (ψ : β → PolynomialJet R ι α) :
    substitution ψ =
      aeval (Sum.elim (fun j ↦ X (Sum.inl j)) fun bK ↦ iteratedTotalDeriv bK.2 (ψ bK.1)) := by
  simp_rw [substitution, fieldEval_def, iteratedTotalDeriv_def]

@[simp]
theorem substitution_X_base (ψ : β → PolynomialJet R ι α) (j : ι) :
    substitution ψ (X (Sum.inl j)) = X (Sum.inl j) :=
  fieldEval_X_base _ _ _ _ j

@[simp]
theorem substitution_X_field (ψ : β → PolynomialJet R ι α) (b : β) (K : ι →₀ ℕ) :
    substitution ψ (X (Sum.inr (b, K))) = iteratedTotalDeriv K (ψ b) := by
  rw [substitution, fieldEval_X_field, iteratedTotalDeriv_def]

/-- Differential substitutions commute with total derivatives. -/
@[simp]
theorem totalDeriv_substitution (ψ : β → PolynomialJet R ι α) (i : ι)
    (p : PolynomialJet R ι β) :
    totalDeriv i (substitution ψ p) = substitution ψ (totalDeriv i p) :=
  apply_fieldEval _ _ _ _ i (fun j ↦ totalDeriv_X_base i j) p

/-- Differential substitutions commute with iterated total derivatives. -/
@[simp]
theorem iteratedTotalDeriv_substitution (ψ : β → PolynomialJet R ι α) (K : ι →₀ ℕ)
    (p : PolynomialJet R ι β) :
    iteratedTotalDeriv K (substitution ψ p) = substitution ψ (iteratedTotalDeriv K p) := by
  induction K using Finsupp.induction_add_single_one with
  | zero => simp
  | add_single_one i K ih =>
    rw [iteratedTotalDeriv_add_single_one, iteratedTotalDeriv_add_single_one, ih,
      totalDeriv_substitution]

/-- **Characterization of differential substitutions**: an algebra map of polynomial jets which
fixes the base coordinates and commutes with every total derivative is the differential
substitution of its values on the undifferentiated field coordinates. -/
theorem eq_substitution (Φ : PolynomialJet R ι β →ₐ[R] PolynomialJet R ι α)
    (hx : ∀ j, Φ (X (Sum.inl j)) = X (Sum.inl j))
    (hD : ∀ i p, Φ (totalDeriv i p) = totalDeriv i (Φ p)) :
    Φ = substitution fun b ↦ Φ (X (Sum.inr (b, 0))) := by
  refine MvPolynomial.algHom_ext ?_
  rintro (j | ⟨b, K⟩)
  · simp [hx]
  · rw [substitution_X_field]
    induction K using Finsupp.induction_add_single_one with
    | zero => simp
    | add_single_one i K ih =>
      rw [← totalDeriv_X_field, hD, ih, iteratedTotalDeriv_add_single_one]

/-- Substituting the field coordinates themselves is the identity. -/
@[simp]
theorem substitution_X :
    substitution (fun a ↦ X (Sum.inr (a, 0))) = AlgHom.id R (PolynomialJet R ι α) :=
  (eq_substitution (AlgHom.id R _) (fun _ ↦ rfl) fun _ _ ↦ rfl).symm

/-- Differential substitutions compose: substituting `ψ` and then `χ` is substituting the
expressions `ψ_b` after `χ`. -/
theorem substitution_comp (χ : α → PolynomialJet R ι γ) (ψ : β → PolynomialJet R ι α) :
    (substitution χ).comp (substitution ψ) = substitution fun b ↦ substitution χ (ψ b) := by
  rw [eq_substitution ((substitution χ).comp (substitution ψ)) (by simp)
    fun i p ↦ by simp [totalDeriv_substitution]]
  simp

@[simp]
theorem substitution_substitution (χ : α → PolynomialJet R ι γ) (ψ : β → PolynomialJet R ι α)
    (p : PolynomialJet R ι β) :
    substitution χ (substitution ψ p) = substitution (fun b ↦ substitution χ (ψ b)) p := by
  rw [← substitution_comp, AlgHom.comp_apply]

section

variable {B : Type*} [CommSemiring B] [Algebra R B]
  (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
  (x : ι → B) (f : α → B) [DecidableEq ι]

/-- Substituting a differential expression and evaluating at `f` gives the jets of the
transformed field, including all derivatives of the coefficients of the substitution. -/
theorem fieldEval_substitution (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (ψ : β → PolynomialJet R ι α) (p : PolynomialJet R ι β) :
    fieldEval δ hδ x f (substitution ψ p) =
      fieldEval δ hδ x (fun b ↦ fieldEval δ hδ x f (ψ b)) p := by
  have h : (fieldEval δ hδ x f).comp (substitution ψ) =
      fieldEval δ hδ x (fun b ↦ fieldEval δ hδ x f (ψ b)) := by
    refine MvPolynomial.algHom_ext ?_
    rintro (j | ⟨b, K⟩)
    · simp
    · induction K using Finsupp.induction_add_single_one with
      | zero => simp
      | add_single_one i K ih =>
        rw [← totalDeriv_X_field, AlgHom.comp_apply, ← totalDeriv_substitution,
          ← apply_fieldEval _ _ _ _ i (fun j ↦ by by_cases e : i = j <;> simp [hx, e]),
          ← apply_fieldEval _ _ _ _ i (fun j ↦ by by_cases e : i = j <;> simp [hx, e])]
        rw [AlgHom.comp_apply] at ih
        rw [ih]
  exact DFunLike.congr_fun h p

variable {δ hδ x} {ψ : β → PolynomialJet R ι α}

/-- A one-sided inverse on jet coordinates induces a left inverse on actual fields.
In particular a noninjective map on fields cannot admit a differential left inverse. -/
theorem leftInverse_fieldEval_of_substitution
    (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    {χ : α → PolynomialJet R ι β} (hχψ : ∀ a, substitution ψ (χ a) = X (Sum.inr (a, 0))) :
    Function.LeftInverse (fun g a ↦ fieldEval δ hδ x g (χ a))
      (fun f b ↦ fieldEval δ hδ x f (ψ b)) := by
  intro f
  funext a
  dsimp only
  rw [← fieldEval_substitution _ _ _ _ hx, hχψ]
  simp

end

/-- Substituting expressions of jet order at most `s` into an expression of jet order at most `r`
gives an expression of jet order at most `r + s`. -/
theorem substitution_mem_stage {ψ : β → PolynomialJet R ι α} {s : ℕ}
    (hψ : ∀ b, ψ b ∈ stage R ι α s) {r : ℕ} {p : PolynomialJet R ι β}
    (hp : p ∈ stage R ι β r) : substitution ψ p ∈ stage R ι α (r + s) := by
  rw [mem_stage_iff] at hp ⊢
  intro a I hI
  obtain ⟨v, hv, hIv⟩ := mem_vars_aeval _ p (by rwa [← substitution_def])
  rcases v with j | ⟨b, K⟩
  · -- the base coordinate `xⱼ` involves no field coordinate
    obtain ⟨d, hd, hId⟩ := (mem_vars_iff_mem_support _).1 hIv
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hd)
    simp at hId
  · have hK := hp b K hv
    have := (mem_stage_iff _ _).1 (iteratedTotalDeriv_mem_stage K (hψ b)) a I hIv
    omega

end Substitution

/-! ### The Euler chain rule -/

/-- **The Euler chain rule** for a differential substitution `vᵇ = ψ_b(x, j u)`: the Euler
expression of the substituted Lagrangian is the transpose of the linearization of `ψ` applied to
the substituted Euler expression,

`E_a(L ∘ ψ) = ∑_b ℓ_(ψ_b)ᵗ(E_b(L) ∘ ψ)_a`. -/
theorem euler_substitution (ψ : β → PolynomialJet R ι α) (L : PolynomialJet R ι β) (a : α) :
    euler a (substitution ψ L) =
      ∑ᶠ b, linearizationTranspose (ψ b) a (substitution ψ (euler b L)) := by
  classical
  set f : ι ⊕ β × (ι →₀ ℕ) → PolynomialJet R ι α :=
    Sum.elim (fun j ↦ X (Sum.inl j)) fun bK ↦ iteratedTotalDeriv bK.2 (ψ bK.1)
  have hΦ (p : PolynomialJet R ι β) : substitution ψ p = aeval f p := by rw [substitution_def]
  -- by the chain rule for partial derivatives, `E_a(L ∘ ψ)` is a sum over the variables of `L`
  have hA : euler a (substitution ψ L) =
      ∑ v ∈ L.vars, linearizationTranspose (f v) a (substitution ψ (pderiv v L)) := by
    have hpderiv (J : ι →₀ ℕ) : pderiv (Sum.inr (a, J)) (substitution ψ L) =
        ∑ v ∈ L.vars, pderiv (Sum.inr (a, J)) (f v) * substitution ψ (pderiv v L) := by
      rw [hΦ L, pderiv_aeval_of_vars_subset _ _ subset_rfl]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_comm, hΦ]
    simp_rw [euler_apply, hpderiv, map_sum, Finset.smul_sum]
    rw [finsum_sum_comm]
    · exact Finset.sum_congr rfl fun v _ ↦ (linearizationTranspose_apply _ _ _).symm
    · exact fun v _ ↦ hasFiniteSupport_linearizationTranspose (f v) a _
  -- only the field coordinates contribute, through `ℓ_(D_K ψ_b)ᵗ = (-1)^|K| ℓ_(ψ_b)ᵗ ∘ D_K`
  rw [hA, ← Finset.sum_preimage Sum.inr L.vars Sum.inr_injective.injOn _ fun v _ hv ↦ by
    rcases v with j | bK
    · simp [f]
    · exact absurd ⟨bK, rfl⟩ hv]
  have hfin := hasFiniteSupport_pderiv Sum.inr_injective L
    (fun bK x ↦ linearizationTranspose (ψ bK.1) a
      (substitution ψ ((-1 : R) ^ bK.2.degree • iteratedTotalDeriv bK.2 x))) (by simp)
  have hE (b : β) : linearizationTranspose (ψ b) a (substitution ψ (euler b L)) =
      ∑ᶠ K, linearizationTranspose (ψ b) a (substitution ψ
        ((-1 : R) ^ K.degree • iteratedTotalDeriv K (pderiv (Sum.inr (b, K)) L))) := by
    rw [euler_apply, map_finsum _ (hasFiniteSupport_pderiv (injective_field b) L
        (fun K x ↦ (-1 : R) ^ K.degree • iteratedTotalDeriv K x) (by simp)),
      map_finsum _ (hasFiniteSupport_pderiv (injective_field b) L
        (fun K x ↦ substitution ψ ((-1 : R) ^ K.degree • iteratedTotalDeriv K x)) (by simp))]
  rw [finsum_congr hE, ← finsum_curry _ hfin,
    finsum_eq_sum_of_support_subset _ (s := L.vars.preimage Sum.inr Sum.inr_injective.injOn)
      fun bK hbK ↦ ?_]
  · refine Finset.sum_congr rfl fun bK _ ↦ ?_
    simp [f, linearizationTranspose_iteratedTotalDeriv, iteratedTotalDeriv_substitution]
  · by_contra h
    exact hbK (by simp [pderiv_eq_zero_of_notMem_vars (by simpa using h)])

/-- The Euler expression of a Lagrangian of jet order at most `r`, after a differential
substitution of jet order at most `s`, has jet order at most `2 r + 2 s`. -/
theorem euler_substitution_mem_stage {ψ : β → PolynomialJet R ι α} {s : ℕ}
    (hψ : ∀ b, ψ b ∈ stage R ι α s) {r : ℕ} {L : PolynomialJet R ι β}
    (hL : L ∈ stage R ι β r) (a : α) :
    euler a (substitution ψ L) ∈ stage R ι α (2 * r + 2 * s) := by
  simpa [mul_add] using euler_mem_stage a (substitution_mem_stage hψ hL)

end

end PolynomialJet

end TauCeti
