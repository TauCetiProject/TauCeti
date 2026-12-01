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

The linearization of a jet expression `g` sends a characteristic `Q` to
`pr Q (g) = ∑_(a,J) (∂g/∂uᵃ_J) D_J Qᵃ`, the prolonged evolutionary derivative. Its formal transpose
`PolynomialJet.linearizationTranspose g` sends `F` to the family

`ℓ_gᵗ(F)_a = ∑_J (-D)_J ((∂g/∂uᵃ_J) F)`,

with the coefficients inside the total derivatives. It is the transpose for the pairing modulo
total divergences: `F · pr Q (g) = ∑ₐ Qᵃ ℓ_gᵗ(F)_a + ∑ᵢ Dᵢ Θⁱ` for a current `Θ` (Green's
identity). For `F = 1` it is the Euler operator, `ℓ_gᵗ(1)_a = E_a(g)`.

## Main results

* `exists_mul_evolutionaryDeriv_eq_finsum_mul_linearizationTranspose_add_totalDivergence`:
  Green's identity for the linearization of `g` and its transpose.
* `PolynomialJet.linearizationTranspose_totalDeriv`: `ℓ_(Dᵢ g)ᵗ(F) = -ℓ_gᵗ(Dᵢ F)`. For `F = 1` this
  is the vanishing of Euler expressions of total derivatives.
* `PolynomialJet.linearizationTranspose_mul`: the product rule
  `ℓ_(g h)ᵗ(F) = ℓ_gᵗ(h F) + ℓ_hᵗ(g F)`; for `F = 1` it gives
  `E_a(g h) = ℓ_gᵗ(h)_a + ℓ_hᵗ(g)_a` (`PolynomialJet.euler_mul`).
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
  for Fréchet derivatives of differential functions, their adjoints and the product rule
  `E(P · Q) = D_P^*(Q) + D_Q^*(P)`.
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

/-! ### The transpose of a linearization -/

section Transpose

private theorem hasFiniteSupport_linearizationTranspose (g : PolynomialJet R ι α) (a : α)
    (F : PolynomialJet R ι α) :
    Function.HasFiniteSupport fun J : ι →₀ ℕ ↦
      (-1 : R) ^ J.degree • iteratedTotalDeriv J (pderiv (Sum.inr (a, J)) g * F) :=
  hasFiniteSupport_pderiv (Sum.inr_injective.comp (Prod.mk_right_injective a)) g
    (fun J x ↦ (-1 : R) ^ J.degree • iteratedTotalDeriv J (x * F)) (by simp)

/-- The formal transpose of the linearization `Q ↦ pr Q (g)` of a jet expression `g`, for the
pairing modulo total divergences: its component `a` sends `F` to
`ℓ_gᵗ(F)_a = ∑_J (-D)_J ((∂g/∂uᵃ_J) F)`. -/
def linearizationTranspose (g : PolynomialJet R ι α) (a : α) :
    PolynomialJet R ι α →ₗ[R] PolynomialJet R ι α where
  toFun F := ∑ᶠ J, (-1 : R) ^ J.degree • iteratedTotalDeriv J (pderiv (Sum.inr (a, J)) g * F)
  map_add' F G := by
    simp only [mul_add, map_add, smul_add]
    exact finsum_add_distrib (hasFiniteSupport_linearizationTranspose g a F)
      (hasFiniteSupport_linearizationTranspose g a G)
  map_smul' c F := by
    rw [RingHom.id_apply, smul_finsum' c (hasFiniteSupport_linearizationTranspose g a F)]
    refine finsum_congr fun J ↦ ?_
    rw [mul_smul_comm, LinearMap.map_smul, smul_comm]

theorem linearizationTranspose_apply (g : PolynomialJet R ι α) (a : α)
    (F : PolynomialJet R ι α) :
    linearizationTranspose g a F =
      ∑ᶠ J, (-1 : R) ^ J.degree • iteratedTotalDeriv J (pderiv (Sum.inr (a, J)) g * F) :=
  (rfl)

/-- The transpose of a linearization is the finite sum over any set of multi-indices outside
which the partial derivatives vanish. -/
theorem linearizationTranspose_eq_sum (g : PolynomialJet R ι α) (a : α)
    (F : PolynomialJet R ι α) (s : Finset (ι →₀ ℕ))
    (hs : ∀ J ∉ s, pderiv (Sum.inr (a, J)) g = 0) :
    linearizationTranspose g a F =
      ∑ J ∈ s, (-1 : R) ^ J.degree • iteratedTotalDeriv J (pderiv (Sum.inr (a, J)) g * F) := by
  refine finsum_eq_sum_of_support_subset _ fun J hJ ↦ ?_
  by_contra h
  exact hJ (by simp [hs J h])

/-- The Euler expression is the transpose of the linearization applied to `1`:
`E_a(g) = ℓ_gᵗ(1)_a`. -/
@[simp]
theorem linearizationTranspose_one (g : PolynomialJet R ι α) (a : α) :
    linearizationTranspose g a 1 = euler a g := by
  simp [linearizationTranspose_apply, euler_apply]

@[simp]
theorem linearizationTranspose_C (c : R) (a : α) :
    linearizationTranspose (C c : PolynomialJet R ι α) a = 0 := by
  ext F
  simp [linearizationTranspose_apply]

@[simp]
theorem linearizationTranspose_X_base (j : ι) (a : α) :
    linearizationTranspose (X (Sum.inl j) : PolynomialJet R ι α) a = 0 := by
  ext F
  simp [linearizationTranspose_apply]

@[simp]
theorem linearizationTranspose_add (g h : PolynomialJet R ι α) (a : α) :
    linearizationTranspose (g + h) a = linearizationTranspose g a + linearizationTranspose h a := by
  refine LinearMap.ext fun F ↦ ?_
  simp only [linearizationTranspose_apply, LinearMap.add_apply, map_add, add_mul, smul_add]
  exact finsum_add_distrib (hasFiniteSupport_linearizationTranspose g a F)
    (hasFiniteSupport_linearizationTranspose h a F)

@[simp]
theorem linearizationTranspose_smul (c : R) (g : PolynomialJet R ι α) (a : α) :
    linearizationTranspose (c • g) a = c • linearizationTranspose g a := by
  refine LinearMap.ext fun F ↦ ?_
  rw [LinearMap.smul_apply, linearizationTranspose_apply, linearizationTranspose_apply,
    smul_finsum' c (hasFiniteSupport_linearizationTranspose g a F)]
  refine finsum_congr fun J ↦ ?_
  rw [Derivation.map_smul, smul_mul_assoc, LinearMap.map_smul, smul_comm]

/-- **The product rule** for transposes of linearizations: `ℓ_(g h)ᵗ(F) = ℓ_gᵗ(h F) + ℓ_hᵗ(g F)`. -/
theorem linearizationTranspose_mul (g h : PolynomialJet R ι α) (a : α) (F : PolynomialJet R ι α) :
    linearizationTranspose (g * h) a F =
      linearizationTranspose g a (h * F) + linearizationTranspose h a (g * F) := by
  rw [linearizationTranspose_apply, linearizationTranspose_apply, linearizationTranspose_apply,
    ← finsum_add_distrib (hasFiniteSupport_linearizationTranspose g a _)
      (hasFiniteSupport_linearizationTranspose h a _)]
  refine finsum_congr fun J ↦ ?_
  rw [← smul_add, ← map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring_nf

/-- The Euler expression of a product: `E_a(g h) = ℓ_gᵗ(h)_a + ℓ_hᵗ(g)_a`. -/
theorem euler_mul (g h : PolynomialJet R ι α) (a : α) :
    euler a (g * h) = linearizationTranspose g a h + linearizationTranspose h a g := by
  simpa using linearizationTranspose_mul g h a 1

open Classical in
/-- The linearization of a field coordinate `uᵇ_K` is `D_K` on the component `b`, and its
transpose is `(-D)_K`. -/
@[simp]
theorem linearizationTranspose_X_field (a b : α) (K : ι →₀ ℕ) (F : PolynomialJet R ι α) :
    linearizationTranspose (X (Sum.inr (b, K))) a F =
      if a = b then (-1 : R) ^ K.degree • iteratedTotalDeriv K F else 0 := by
  rw [linearizationTranspose_eq_sum _ a F {K} fun J hJ ↦ pderiv_X_of_ne fun h ↦ by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact hJ (Finset.mem_singleton.2 h.2.symm)]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab]

/-- **Moving a total derivative across the transpose**: `ℓ_(Dᵢ g)ᵗ(F) = -ℓ_gᵗ(Dᵢ F)`. For `F = 1`
this is the vanishing of Euler expressions of total derivatives, `euler_totalDeriv`. -/
theorem linearizationTranspose_totalDeriv (g : PolynomialJet R ι α) (a : α) (i : ι)
    (F : PolynomialJet R ι α) :
    linearizationTranspose (totalDeriv i g) a F =
      -linearizationTranspose g a (totalDeriv i F) := by
  classical
  -- `T` collects the multi-indices of the component `a` occurring in `g`
  have hinj : Function.Injective fun I : ι →₀ ℕ ↦ (Sum.inr (a, I) : ι ⊕ α × (ι →₀ ℕ)) :=
    Sum.inr_injective.comp (Prod.mk_right_injective a)
  set T : Finset (ι →₀ ℕ) := g.vars.preimage _ hinj.injOn
  have hT : ∀ I ∉ T, pderiv (Sum.inr (a, I)) g = 0 := fun I hI ↦
    pderiv_eq_zero_of_notMem_vars (by simpa [T] using hI)
  -- the correction terms `∂g/∂uᵃ_(I-eᵢ)` live on the shifted index set `T + eᵢ`
  have hshift : ∀ I ∉ T.image (· + Finsupp.single i 1),
      (if I i = 0 then 0 else pderiv (Sum.inr (a, I - Finsupp.single i 1)) g) = 0 := by
    intro I hI
    split_ifs with h
    · rfl
    · exact hT _ fun hmem ↦ hI (Finset.mem_image.2 ⟨_, hmem, Finsupp.sub_add_single_one_cancel h⟩)
  rw [linearizationTranspose_eq_sum _ a F (T ∪ T.image (· + Finsupp.single i 1)) fun I hI ↦ by
      rw [Finset.mem_union, not_or] at hI
      rw [pderiv_totalDeriv, hT I hI.1, hshift I hI.2, map_zero, add_zero],
    linearizationTranspose_eq_sum g a _ T hT]
  simp only [pderiv_totalDeriv, add_mul, map_add, smul_add, Finset.sum_add_distrib]
  -- after shifting the correction sum back to `T`, the sums combine termwise
  rw [← Finset.sum_subset Finset.subset_union_left fun I _ hI ↦ by simp [hT I hI],
    ← Finset.sum_subset Finset.subset_union_right fun I _ hI ↦ by simp [hshift I hI],
    Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp [iteratedTotalDeriv_add_single_one, totalDeriv_iteratedTotalDeriv_comm, pow_succ,
    Derivation.leibniz, mul_comm F]

/-- Moving an iterated total derivative across the transpose:
`ℓ_(D_K g)ᵗ(F) = (-1)^|K| ℓ_gᵗ(D_K F)`. -/
theorem linearizationTranspose_iteratedTotalDeriv (g : PolynomialJet R ι α) (a : α)
    (K : ι →₀ ℕ) (F : PolynomialJet R ι α) :
    linearizationTranspose (iteratedTotalDeriv K g) a F =
      (-1 : R) ^ K.degree • linearizationTranspose g a (iteratedTotalDeriv K F) := by
  induction K using Finsupp.induction_add_single_one generalizing F with
  | zero => simp
  | add_single_one i K ih =>
    rw [iteratedTotalDeriv_add_single_one, linearizationTranspose_totalDeriv, ih,
      ← totalDeriv_iteratedTotalDeriv_comm, ← iteratedTotalDeriv_add_single_one]
    simp [pow_succ]

/-- **Green's identity** for the linearization of `g`: for every characteristic `Q` and every
`F` there is a current `Θ` with `F · pr Q (g) = ∑ₐ Qᵃ ℓ_gᵗ(F)_a + ∑ᵢ Dᵢ Θⁱ`. For `F = 1` this is
the first variation formula. -/
theorem exists_mul_evolutionaryDeriv_eq_finsum_mul_linearizationTranspose_add_totalDivergence
    (Q : α → PolynomialJet R ι α) (g F : PolynomialJet R ι α) :
    ∃ Θ : ι →₀ PolynomialJet R ι α,
      F * evolutionaryDeriv Q g =
        ∑ᶠ a, Q a * linearizationTranspose g a F + totalDivergence R ι α Θ := by
  have hfin₀ := hasFiniteSupport_pderiv Sum.inr_injective g
    (fun aI x ↦ x * iteratedTotalDeriv aI.2 (Q aI.1)) (by simp)
  have hfin₁ := hasFiniteSupport_pderiv Sum.inr_injective g
    (fun aI x ↦ F * (x * iteratedTotalDeriv aI.2 (Q aI.1))) (by simp)
  have hfin₂ := hasFiniteSupport_pderiv Sum.inr_injective g
    (fun aI x ↦ Q aI.1 * ((-1 : R) ^ aI.2.degree • iteratedTotalDeriv aI.2 (x * F))) (by simp)
  have hT : ∑ᶠ a, Q a * linearizationTranspose g a F = ∑ᶠ aI : α × (ι →₀ ℕ),
      Q aI.1 * ((-1 : R) ^ aI.2.degree •
        iteratedTotalDeriv aI.2 (pderiv (Sum.inr aI) g * F)) := by
    rw [finsum_curry _ hfin₂]
    exact finsum_congr fun a ↦ mul_finsum' _ _ (hasFiniteSupport_linearizationTranspose g a F)
  suffices F * evolutionaryDeriv Q g - ∑ᶠ a, Q a * linearizationTranspose g a F ∈
      LinearMap.range (totalDivergence R ι α) by
    obtain ⟨Θ, hΘ⟩ := this
    exact ⟨Θ, by rw [hΘ, add_sub_cancel]⟩
  -- integrate each term `F · (∂g/∂uᵃ_I) · D_I Qᵃ` by parts
  rw [evolutionaryDeriv_apply, mul_finsum' _ _ hfin₀, hT, ← finsum_sub_distrib hfin₁ hfin₂]
  refine finsum_induction _ (zero_mem _) (fun _ _ ↦ add_mem) fun aI ↦ ?_
  convert mul_iteratedTotalDeriv_sub_mem_range_totalDivergence aI.2
    (pderiv (Sum.inr aI) g * F) (Q aI.1) using 2
  · ring
  · rw [mul_smul_comm, mul_comm]

end Transpose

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
theorem totalDeriv_substitution (ψ : β → PolynomialJet R ι α) (i : ι)
    (p : PolynomialJet R ι β) :
    totalDeriv i (substitution ψ p) = substitution ψ (totalDeriv i p) :=
  apply_fieldEval _ _ _ _ i (fun j ↦ totalDeriv_X_base i j) p

/-- Differential substitutions commute with iterated total derivatives. -/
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
    have hinj : Function.Injective fun K : ι →₀ ℕ ↦ (Sum.inr (b, K) : ι ⊕ β × (ι →₀ ℕ)) :=
      Sum.inr_injective.comp (Prod.mk_right_injective b)
    rw [euler_apply, map_finsum _ (hasFiniteSupport_pderiv hinj L
        (fun K x ↦ (-1 : R) ^ K.degree • iteratedTotalDeriv K x) (by simp)),
      map_finsum _ (hasFiniteSupport_pderiv hinj L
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
