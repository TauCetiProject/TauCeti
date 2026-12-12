/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Euler
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation
import TauCeti.Geometry.Variational.PolynomialJet.FieldDegree
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Noether's second theorem for polynomial jets

A gauge symmetry is a field variation depending linearly on an arbitrary parameter. Its
generator is a family `G = (Gᵃ)ₐ` of jet expressions in the *joint jets*
`PolynomialJet R ι (α ⊕ β)`: the field components `uᵃ` are labelled by `Sum.inl a` and the
parameter components `εᵇ` by `Sum.inr b`. Each `Gᵃ = ∑_(b,J) gᵃ_(b,J)(x, j u) εᵇ_J` is linear and
homogeneous in the parameter jets, that is, weighted homogeneous of degree `1` for the
*parameter weight* (`PolynomialJet.parameterWeight`), which gives each parameter coordinate `εᵇ_J`
weight `1` and every other coordinate weight `0`. The variation of a Lagrangian `L` of the fields
alone is `pr Q (L)` for the characteristic `Q = (G, 0)`, which varies the fields by `G` and keeps
the parameter fixed.

The formal transpose of the generator (`PolynomialJet.generatorTranspose`) sends a family
`F = (F_a)ₐ` to

`Gᵗ(F)_b = ∑ₐ ∑_J (-D)_J (gᵃ_(b,J) F_a)`,

the transpose `ℓ_(Gᵃ)ᵗ` of the linearization of `Gᵃ`, taken in the parameter directions. When `F`
does not involve the parameter, `Gᵗ(F)` is the unique parameter-free family with
`∑ₐ F_a Gᵃ ≡ ∑_b εᵇ Gᵗ(F)_b` modulo total divergences (`PolynomialJet.eq_generatorTranspose_iff`).
Uniqueness replaces the fundamental lemma of the calculus of variations: the Euler operator in the
parameter direction `b` recovers the coefficient of `εᵇ` and annihilates total divergences.

## Main results

* `PolynomialJet.exists_evolutionaryDeriv_eq_sum_mul_generatorTranspose_add_totalDivergence`: the
  joint-jet identity

  `pr Q (L) = ∑_b εᵇ Gᵗ(E(L))_b + ∑ᵢ Dᵢ Bⁱ`,

  for a single current `B` that is linear and homogeneous in the parameter jets, where
  `E(L) = (E_a(L))ₐ` is the family of Euler expressions of `L`.
* `PolynomialJet.forall_generatorTranspose_euler_eq_zero_iff_exists_eq_totalDivergence`:
  **Noether's second theorem**. The Noether identity `Gᵗ(E(L)) = 0` holds exactly when the gauge
  variation `pr Q (L)` is the total divergence of one current linear and homogeneous in the
  parameter jets. This is equivalent to `pr Q (L)` being the total divergence of any joint jet
  expression
  (`PolynomialJet.forall_generatorTranspose_euler_eq_zero_iff_mem_range_totalDivergence`).
* `PolynomialJet.evolutionaryDeriv_eq_sum_mul_generatorTranspose`: with no base directions there
  are no currents, and `pr Q (L) = ∑_b εᵇ Gᵗ(E(L))_b`.

For example, in one base direction the Lagrangian `L = u₁²/2` has `E(L) = -u₂`, and the generator
`G = ε₁` has `Gᵗ(F) = -D F`, so `Gᵗ(E(L)) = u₃`. The variation `pr Q (L) = u₁ ε₂` equals
`u₃ ε + D(u₁ ε₁ - u₂ ε)`, and since `u₃ ≠ 0` it is not a total divergence.

The field and parameter components are finite in number, as for the fibres of finite-rank field
and parameter bundles. These are identities of polynomial jet expressions over an arbitrary
commutative ring: no smooth sections, integrals, supports or fundamental lemma are involved, and
the transpose is taken with respect to the coordinate density `dⁿx`.

## References

* E. Noether, *Invariante Variationsprobleme*, Nachr. Ges. Wiss. Göttingen (1918), 235–257,
  Theorem II.
* P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed. (1993), §5.3,
  Noether's second theorem.
* G. Barnich, F. Brandt, M. Henneaux, *Local BRST cohomology in gauge theories*, Phys. Rep. 338
  (2000), arXiv:hep-th/0002245, §6.6, equation (6.27), for the enlarged parameter-jet formulation.
-/

public section

namespace TauCeti

namespace PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι α β : Type*}

/-! ### The parameter weight -/

variable (ι α β) in
/-- The parameter weight on the variables of the joint jets `PolynomialJet R ι (α ⊕ β)`: the
parameter coordinates `εᵇ_J`, labelled by `Sum.inr b`, have weight `1`, while the base coordinates
and the field coordinates `uᵃ_I`, labelled by `Sum.inl a`, have weight `0`. -/
def parameterWeight : ι ⊕ ((α ⊕ β) × (ι →₀ ℕ)) → ℕ :=
  Sum.elim 0 fun cJ ↦ Sum.elim 0 1 cJ.1

@[simp]
theorem parameterWeight_inl (j : ι) : parameterWeight ι α β (Sum.inl j) = 0 :=
  (rfl)

@[simp]
theorem parameterWeight_inr_inl (a : α) (I : ι →₀ ℕ) :
    parameterWeight ι α β (Sum.inr (Sum.inl a, I)) = 0 :=
  (rfl)

@[simp]
theorem parameterWeight_inr_inr (b : β) (J : ι →₀ ℕ) :
    parameterWeight ι α β (Sum.inr (Sum.inr b, J)) = 1 :=
  (rfl)

/-- The parameter weight is the weight `Sum.elim 0 fun cJ ↦ c cJ.1` for the field-label weight
`c = Sum.elim 0 1`, which is `0` on the field labels and `1` on the parameter labels. -/
theorem parameterWeight_eq_sumElim :
    parameterWeight ι α β = Sum.elim (0 : ι → ℕ) fun cJ ↦ (Sum.elim 0 1 : α ⊕ β → ℕ) cJ.1 :=
  (rfl)

section CommSemiring

variable [CommSemiring R]

/-- An expression has parameter degree `0` exactly when no parameter coordinate occurs in it. -/
theorem isWeightedHomogeneous_parameterWeight_zero_iff {p : PolynomialJet R ι (α ⊕ β)} :
    p.IsWeightedHomogeneous (parameterWeight ι α β) 0 ↔
      ∀ b J, Sum.inr (Sum.inr b, J) ∉ p.vars := by
  rw [isWeightedHomogeneous_zero_iff_forall_mem_vars]
  constructor
  · intro h b J hv
    simpa using h _ hv
  · rintro h (j | ⟨a | b, J⟩) hv
    · exact parameterWeight_inl j
    · exact parameterWeight_inr_inl a J
    · exact absurd hv (h b J)

/-- Total derivatives commute with taking the component of a given parameter degree. -/
theorem weightedHomogeneousComponent_parameterWeight_totalDeriv (i : ι) (m : ℕ)
    (p : PolynomialJet R ι (α ⊕ β)) :
    weightedHomogeneousComponent (parameterWeight ι α β) m (totalDeriv i p) =
      totalDeriv i (weightedHomogeneousComponent (parameterWeight ι α β) m p) := by
  rw [parameterWeight_eq_sumElim]
  exact weightedHomogeneousComponent_sumElim_totalDeriv (Sum.elim 0 1) i m p

/-- A total divergence that is homogeneous in the parameter jets is the total divergence of a
current with the same parameter degree. -/
theorem exists_isWeightedHomogeneous_parameterWeight_and_eq_totalDivergence
    {p : PolynomialJet R ι (α ⊕ β)} {m : ℕ}
    (hp : p.IsWeightedHomogeneous (parameterWeight ι α β) m)
    (h : p ∈ LinearMap.range (totalDivergence R ι (α ⊕ β))) :
    ∃ B : ι →₀ PolynomialJet R ι (α ⊕ β),
      (∀ i, (B i).IsWeightedHomogeneous (parameterWeight ι α β) m) ∧
        p = totalDivergence R ι (α ⊕ β) B := by
  obtain ⟨Θ, rfl⟩ := h
  refine ⟨Θ.mapRange (weightedHomogeneousComponent (parameterWeight ι α β) m) (map_zero _),
    fun i ↦ by simpa using weightedHomogeneousComponent_isWeightedHomogeneous m (Θ i), ?_⟩
  rw [← hp.weightedHomogeneousComponent_same, totalDivergence_apply, totalDivergence_apply,
    Finsupp.sum_mapRange_index fun i ↦ map_zero _, map_finsuppSum]
  simp only [weightedHomogeneousComponent_parameterWeight_totalDeriv]

end CommSemiring

section CommRing

variable [CommRing R] [Fintype ι]

/-- Iterated total derivatives preserve the parameter degree. -/
theorem isWeightedHomogeneous_parameterWeight_iteratedTotalDeriv (I : ι →₀ ℕ)
    {p : PolynomialJet R ι (α ⊕ β)} {m : ℕ}
    (hp : p.IsWeightedHomogeneous (parameterWeight ι α β) m) :
    (iteratedTotalDeriv I p).IsWeightedHomogeneous (parameterWeight ι α β) m := by
  rw [parameterWeight_eq_sumElim] at hp ⊢
  exact isWeightedHomogeneous_sumElim_iteratedTotalDeriv (Sum.elim 0 1) I hp

/-- In a parameter direction `b`, the transpose `ℓ_gᵗ(F)_b` of the linearization of an expression
`g` of parameter degree `m + 1`, applied to an expression `F` of parameter degree `k`, has
parameter degree `m + k`. -/
theorem isWeightedHomogeneous_parameterWeight_linearizationTranspose_inr (b : β)
    {g F : PolynomialJet R ι (α ⊕ β)} {m k : ℕ}
    (hg : g.IsWeightedHomogeneous (parameterWeight ι α β) (m + 1))
    (hF : F.IsWeightedHomogeneous (parameterWeight ι α β) k) :
    (linearizationTranspose g (Sum.inr b) F).IsWeightedHomogeneous (parameterWeight ι α β)
      (m + k) := by
  rw [parameterWeight_eq_sumElim] at hg hF ⊢
  exact isWeightedHomogeneous_sumElim_linearizationTranspose (Sum.elim 0 1)
    (by rwa [Sum.elim_inr, Pi.one_apply]) hF

/-- **Euler's homogeneity identity for the parameter degree.** The prolonged evolutionary
derivation of the parameter scaling characteristic `(0, ε)`, which is `∑_(b,J) εᵇ_J ∂/∂εᵇ_J`,
multiplies an expression of parameter degree `m` by `m`. -/
theorem evolutionaryDeriv_sumElim_zero_X_eq_nsmul {p : PolynomialJet R ι (α ⊕ β)} {m : ℕ}
    (hp : p.IsWeightedHomogeneous (parameterWeight ι α β) m) :
    evolutionaryDeriv (Sum.elim 0 fun b ↦ X (Sum.inr (Sum.inr b, 0))) p = m • p :=
  hp.derivation_eq_nsmul _ fun (v : ι ⊕ ((α ⊕ β) × (ι →₀ ℕ))) ↦ by
    rcases v with j | ⟨a | b, I⟩ <;> simp

/-- An expression of parameter degree `0` does not involve the parameter, so the transpose of its
linearization vanishes in every parameter direction. -/
theorem linearizationTranspose_inr_eq_zero_of_isWeightedHomogeneous_parameterWeight_zero
    {p : PolynomialJet R ι (α ⊕ β)} (hp : p.IsWeightedHomogeneous (parameterWeight ι α β) 0)
    (b : β) : linearizationTranspose p (Sum.inr b) = 0 := by
  have hpd : ∀ J, pderiv (Sum.inr (Sum.inr b, J)) p = 0 := fun J ↦
    pderiv_eq_zero_of_notMem_vars (isWeightedHomogeneous_parameterWeight_zero_iff.1 hp b J)
  ext F
  simp [linearizationTranspose_apply, hpd]

omit [Fintype ι] in
private theorem isWeightedHomogeneous_sum_X_inr_mul [Fintype β]
    {H : β → PolynomialJet R ι (α ⊕ β)}
    (hH : ∀ b, (H b).IsWeightedHomogeneous (parameterWeight ι α β) 0) :
    (∑ b, X (Sum.inr (Sum.inr b, 0)) * H b).IsWeightedHomogeneous (parameterWeight ι α β) 1 := by
  rw [← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun b _ ↦ ?_
  simpa using (isWeightedHomogeneous_X R (parameterWeight ι α β) (Sum.inr (Sum.inr b, 0))).mul
    (hH b)

/-- The Euler operator in the parameter direction `b` extracts the coefficient of `εᵇ` from a
combination `∑_c εᶜ H_c` with parameter-free coefficients. -/
theorem euler_inr_sum_X_inr_mul [Fintype β] {H : β → PolynomialJet R ι (α ⊕ β)}
    (hH : ∀ b, (H b).IsWeightedHomogeneous (parameterWeight ι α β) 0) (b : β) :
    euler (Sum.inr b) (∑ c, X (Sum.inr (Sum.inr c, 0)) * H c) = H b := by
  classical
  simp [euler_mul,
    linearizationTranspose_inr_eq_zero_of_isWeightedHomogeneous_parameterWeight_zero (hH _)]

omit [Fintype ι] in
/-- **Uniqueness of parameter coefficients.** If `∑_b εᵇ H_b` is a total divergence and the
coefficients `H_b` do not involve the parameter, then every `H_b` vanishes. -/
theorem eq_zero_of_sum_X_inr_mul_mem_range_totalDivergence [Finite ι] [Fintype β]
    {H : β → PolynomialJet R ι (α ⊕ β)}
    (hH : ∀ b, (H b).IsWeightedHomogeneous (parameterWeight ι α β) 0)
    (h : ∑ b, X (Sum.inr (Sum.inr b, 0)) * H b ∈ LinearMap.range (totalDivergence R ι (α ⊕ β))) :
    H = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨Θ, hΘ⟩ := h
  funext b
  rw [Pi.zero_apply, ← euler_inr_sum_X_inr_mul hH b, ← hΘ, euler_totalDivergence]

/-- The Euler operator in a field direction preserves the parameter degree. -/
private theorem isWeightedHomogeneous_parameterWeight_euler_inl {L : PolynomialJet R ι (α ⊕ β)}
    {m : ℕ} (hL : L.IsWeightedHomogeneous (parameterWeight ι α β) m) (a : α) :
    (euler (Sum.inl a) L).IsWeightedHomogeneous (parameterWeight ι α β) m := by
  rw [parameterWeight_eq_sumElim] at hL ⊢
  exact isWeightedHomogeneous_sumElim_euler (Sum.elim 0 1) (Sum.inl a)
    (by rwa [Sum.elim_inl, Pi.zero_apply, add_zero])

/-- The prolonged evolutionary derivation along `(G, 0)`, for a generator `G` linear and
homogeneous in the parameter jets, raises the parameter degree by one. -/
theorem isWeightedHomogeneous_parameterWeight_evolutionaryDeriv_sumElim_zero
    {G : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    {L : PolynomialJet R ι (α ⊕ β)} {m : ℕ}
    (hL : L.IsWeightedHomogeneous (parameterWeight ι α β) m) :
    (evolutionaryDeriv (Sum.elim G 0) L).IsWeightedHomogeneous (parameterWeight ι α β)
      (m + 1) := by
  refine hL.derivation 1 _ fun v ↦ ?_
  rcases v with j | ⟨a | b, I⟩
  · simpa using isWeightedHomogeneous_zero R (parameterWeight ι α β) 1
  · simpa using isWeightedHomogeneous_parameterWeight_iteratedTotalDeriv I (hG a)
  · simpa using isWeightedHomogeneous_zero R (parameterWeight ι α β) 2

/-! ### The transpose of a gauge generator -/

variable [Fintype α]

/-- The formal transpose of a gauge generator `G = (Gᵃ)ₐ` on the joint jets, sending a family
`F = (F_a)ₐ` to `Gᵗ(F)_b = ∑ₐ ℓ_(Gᵃ)ᵗ(F_a)_b`, where `ℓ_(Gᵃ)ᵗ` is the transpose of the linearization
of `Gᵃ` and `b` labels a parameter direction. For `Gᵃ = ∑_(b,J) gᵃ_(b,J) εᵇ_J` it is
`Gᵗ(F)_b = ∑ₐ ∑_J (-D)_J (gᵃ_(b,J) F_a)`. -/
def generatorTranspose (G F : α → PolynomialJet R ι (α ⊕ β)) (b : β) :
    PolynomialJet R ι (α ⊕ β) :=
  ∑ a, linearizationTranspose (G a) (Sum.inr b) (F a)

theorem generatorTranspose_apply (G F : α → PolynomialJet R ι (α ⊕ β)) (b : β) :
    generatorTranspose G F b = ∑ a, linearizationTranspose (G a) (Sum.inr b) (F a) :=
  (rfl)

/-- The transpose of a generator linear in the parameter jets, applied to a parameter-free family,
does not involve the parameter. -/
theorem isWeightedHomogeneous_generatorTranspose {G F : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    (hF : ∀ a, (F a).IsWeightedHomogeneous (parameterWeight ι α β) 0) (b : β) :
    (generatorTranspose G F b).IsWeightedHomogeneous (parameterWeight ι α β) 0 := by
  rw [← mem_weightedHomogeneousSubmodule, generatorTranspose_apply]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  -- `Gᵃ` has parameter degree `0 + 1`, so the transpose has parameter degree `0 + 0`
  have h := isWeightedHomogeneous_parameterWeight_linearizationTranspose_inr b (g := G a) (m := 0)
    (by rw [zero_add]; exact hG a) (hF a)
  rwa [zero_add, ← mem_weightedHomogeneousSubmodule] at h

/-- **Green's identity for a gauge generator.** For a generator `G` linear and homogeneous in the
parameter jets and any family `F`, there is a current `B` with
`∑ₐ F_a Gᵃ = ∑_b εᵇ Gᵗ(F)_b + ∑ᵢ Dᵢ Bⁱ`. -/
theorem exists_sum_mul_eq_sum_mul_generatorTranspose_add_totalDivergence [Fintype β]
    {G : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    (F : α → PolynomialJet R ι (α ⊕ β)) :
    ∃ B : ι →₀ PolynomialJet R ι (α ⊕ β),
      ∑ a, F a * G a = ∑ b, X (Sum.inr (Sum.inr b, 0)) * generatorTranspose G F b +
        totalDivergence R ι (α ⊕ β) B := by
  -- Green's identity for each `Gᵃ` and the parameter scaling, which fixes `Gᵃ`
  choose Θ hΘ using fun a ↦
    exists_mul_evolutionaryDeriv_eq_finsum_mul_linearizationTranspose_add_totalDivergence
      (Sum.elim 0 fun b ↦ X (Sum.inr (Sum.inr b, 0))) (G a) (F a)
  simp only [evolutionaryDeriv_sumElim_zero_X_eq_nsmul (hG _), one_smul, finsum_eq_sum_of_fintype,
    Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, Sum.elim_inr] at hΘ
  refine ⟨∑ a, Θ a, ?_⟩
  simp only [hΘ, Finset.sum_add_distrib, map_sum, generatorTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Characterization of the generator transpose.** For a parameter-free family `F`, the
transpose `Gᵗ(F)` is the unique parameter-free family `H` with `∑ₐ F_a Gᵃ ≡ ∑_b εᵇ H_b` modulo
total divergences. -/
theorem eq_generatorTranspose_iff [Fintype β] {G F : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    (hF : ∀ a, (F a).IsWeightedHomogeneous (parameterWeight ι α β) 0)
    {H : β → PolynomialJet R ι (α ⊕ β)}
    (hH : ∀ b, (H b).IsWeightedHomogeneous (parameterWeight ι α β) 0) :
    H = generatorTranspose G F ↔
      ∑ a, F a * G a - ∑ b, X (Sum.inr (Sum.inr b, 0)) * H b ∈
        LinearMap.range (totalDivergence R ι (α ⊕ β)) := by
  obtain ⟨B, hB⟩ := exists_sum_mul_eq_sum_mul_generatorTranspose_add_totalDivergence hG F
  constructor
  · rintro rfl
    exact ⟨B, by rw [hB, add_sub_cancel_left]⟩
  · rintro ⟨Θ, hΘ⟩
    -- the difference `Gᵗ(F) - H` has a parameter combination that is a total divergence
    have hdiff := eq_zero_of_sum_X_inr_mul_mem_range_totalDivergence
      (H := fun b ↦ generatorTranspose G F b - H b)
      (fun b ↦ (isWeightedHomogeneous_generatorTranspose hG hF b).sub (hH b))
      ⟨Θ - B, by simp only [map_sub, hΘ, hB, mul_sub, Finset.sum_sub_distrib]; abel⟩
    funext b
    exact (sub_eq_zero.1 (congr_fun hdiff b)).symm

/-! ### Noether's second theorem -/

/-- **The joint-jet first variation along a gauge generator, modulo total divergences.** For a
generator `G` linear and homogeneous in the parameter jets and any joint jet expression `L`, the
variation of `L` along `(G, 0)` agrees with `∑_b εᵇ Gᵗ(E(L))_b` up to a total divergence. -/
theorem evolutionaryDeriv_sub_sum_mul_generatorTranspose_mem_range_totalDivergence [Fintype β]
    {G : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    (L : PolynomialJet R ι (α ⊕ β)) :
    evolutionaryDeriv (Sum.elim G 0) L -
        ∑ b, X (Sum.inr (Sum.inr b, 0)) * generatorTranspose G (fun a ↦ euler (Sum.inl a) L) b ∈
      LinearMap.range (totalDivergence R ι (α ⊕ β)) := by
  -- the first variation formula, followed by Green's identity for the generator
  obtain ⟨Θ₁, h₁⟩ := exists_evolutionaryDeriv_eq_finsum_mul_euler_add_totalDivergence
    (Sum.elim G 0) L
  obtain ⟨Θ₂, h₂⟩ :=
    exists_sum_mul_eq_sum_mul_generatorTranspose_add_totalDivergence hG
      fun a ↦ euler (Sum.inl a) L
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h₁
  refine ⟨Θ₁ + Θ₂, ?_⟩
  rw [map_add, h₁, Finset.sum_congr rfl fun a _ ↦ mul_comm (G a) _, h₂]
  abel

/-- **The joint-jet first variation along a gauge generator.** Let `G` be linear and homogeneous
in the parameter jets and let `L` be a Lagrangian of the fields alone. Then the variation of `L`
along the characteristic `(G, 0)` is
`pr Q (L) = ∑_b εᵇ Gᵗ(E(L))_b + ∑ᵢ Dᵢ Bⁱ`
for one current `B` that is linear and homogeneous in the parameter jets, where `E(L)` is the
family of Euler expressions `E_a(L)` of the field components. -/
theorem exists_evolutionaryDeriv_eq_sum_mul_generatorTranspose_add_totalDivergence [Fintype β]
    {G : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    {L : PolynomialJet R ι (α ⊕ β)} (hL : L.IsWeightedHomogeneous (parameterWeight ι α β) 0) :
    ∃ B : ι →₀ PolynomialJet R ι (α ⊕ β),
      (∀ i, (B i).IsWeightedHomogeneous (parameterWeight ι α β) 1) ∧
        evolutionaryDeriv (Sum.elim G 0) L =
          ∑ b, X (Sum.inr (Sum.inr b, 0)) *
              generatorTranspose G (fun a ↦ euler (Sum.inl a) L) b +
            totalDivergence R ι (α ⊕ β) B := by
  -- both terms have parameter degree one, so the current may be taken to have degree one
  have hQ := isWeightedHomogeneous_parameterWeight_evolutionaryDeriv_sumElim_zero hG hL
  rw [zero_add] at hQ
  have hT := isWeightedHomogeneous_sum_X_inr_mul fun b ↦
    isWeightedHomogeneous_generatorTranspose hG
      (isWeightedHomogeneous_parameterWeight_euler_inl hL) b
  obtain ⟨B, hB, hBeq⟩ :=
    exists_isWeightedHomogeneous_parameterWeight_and_eq_totalDivergence (hQ.sub hT)
      (evolutionaryDeriv_sub_sum_mul_generatorTranspose_mem_range_totalDivergence hG L)
  exact ⟨B, hB, by rw [← hBeq, add_sub_cancel]⟩

/-- **Noether's second theorem**, with an arbitrary current. Let `G` be linear and homogeneous in
the parameter jets and let `L` be a Lagrangian of the fields alone. Then the Noether identity
`Gᵗ(E(L)) = 0` holds exactly when the variation of `L` along `(G, 0)` is a total divergence of
joint jet expressions. -/
theorem forall_generatorTranspose_euler_eq_zero_iff_mem_range_totalDivergence [Finite β]
    {G : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    {L : PolynomialJet R ι (α ⊕ β)} (hL : L.IsWeightedHomogeneous (parameterWeight ι α β) 0) :
    (∀ b, generatorTranspose G (fun a ↦ euler (Sum.inl a) L) b = 0) ↔
      evolutionaryDeriv (Sum.elim G 0) L ∈ LinearMap.range (totalDivergence R ι (α ⊕ β)) := by
  have := Fintype.ofFinite β
  obtain ⟨B, -, hB⟩ :=
    exists_evolutionaryDeriv_eq_sum_mul_generatorTranspose_add_totalDivergence hG hL
  constructor
  · intro h
    exact ⟨B, by simp [hB, h]⟩
  · rintro ⟨Θ, hΘ⟩
    have h := eq_zero_of_sum_X_inr_mul_mem_range_totalDivergence
      (fun b ↦ isWeightedHomogeneous_generatorTranspose hG
        (isWeightedHomogeneous_parameterWeight_euler_inl hL) b)
      ⟨Θ - B, by rw [map_sub, hΘ, hB, add_sub_cancel_right]⟩
    exact congr_fun h

/-- **Noether's second theorem.** Let `G` be linear and homogeneous in the parameter jets and let
`L` be a Lagrangian of the fields alone. Then the Noether identity `Gᵗ(E(L)) = 0` holds exactly
when the variation of `L` along `(G, 0)` is the total divergence `∑ᵢ Dᵢ Bⁱ` of one current `B`
that is linear and homogeneous in the parameter jets. -/
theorem forall_generatorTranspose_euler_eq_zero_iff_exists_eq_totalDivergence [Finite β]
    {G : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    {L : PolynomialJet R ι (α ⊕ β)} (hL : L.IsWeightedHomogeneous (parameterWeight ι α β) 0) :
    (∀ b, generatorTranspose G (fun a ↦ euler (Sum.inl a) L) b = 0) ↔
      ∃ B : ι →₀ PolynomialJet R ι (α ⊕ β),
        (∀ i, (B i).IsWeightedHomogeneous (parameterWeight ι α β) 1) ∧
          evolutionaryDeriv (Sum.elim G 0) L = totalDivergence R ι (α ⊕ β) B := by
  have := Fintype.ofFinite β
  constructor
  · intro h
    obtain ⟨B, hB, hQ⟩ :=
      exists_evolutionaryDeriv_eq_sum_mul_generatorTranspose_add_totalDivergence hG hL
    exact ⟨B, hB, by simp [hQ, h]⟩
  · rintro ⟨B, -, hB⟩
    exact (forall_generatorTranspose_euler_eq_zero_iff_mem_range_totalDivergence hG hL).2
      ⟨B, hB.symm⟩

/-- **Noether's second theorem without base directions.** With no base directions there are no
currents, and the variation of any joint jet expression `L` along `(G, 0)` is
`pr Q (L) = ∑_b εᵇ Gᵗ(E(L))_b`. -/
theorem evolutionaryDeriv_eq_sum_mul_generatorTranspose [IsEmpty ι] [Fintype β]
    {G : α → PolynomialJet R ι (α ⊕ β)}
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι α β) 1)
    (L : PolynomialJet R ι (α ⊕ β)) :
    evolutionaryDeriv (Sum.elim G 0) L =
      ∑ b, X (Sum.inr (Sum.inr b, 0)) * generatorTranspose G (fun a ↦ euler (Sum.inl a) L) b := by
  -- the current relating the two sides vanishes
  obtain ⟨Θ, hΘ⟩ := evolutionaryDeriv_sub_sum_mul_generatorTranspose_mem_range_totalDivergence hG L
  rw [Subsingleton.elim Θ 0, map_zero] at hΘ
  exact sub_eq_zero.1 hΘ.symm

end CommRing

end

end PolynomialJet

end TauCeti
