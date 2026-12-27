/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MahlerBasis.BinomialAnalytic

/-!
# Comultiplication and antipode of binomial-analytic functions on `ℤ_pᶥ`

The binomial-analytic functions of radius `ρ` on `ℤ_pᶥ`
(`TauCeti.PadicInt.binomialAnalyticSubalgebra`) and their integral version
(`TauCeti.PadicInt.integralBinomialAnalyticSubring`) are function algebras on the group `ℤ_pᶥ`.
Its group law `ℤ_pᶥ × ℤ_pᶥ → ℤ_pᶥ` and inversion `x ↦ -x` act on them by precomposition: the
comultiplication sends `f` to `(x, y) ↦ f (x + y)`, a function on `ℤ_pᶥ × ℤ_pᶥ`, which we write in
the coordinates `ι ⊕ ι` (`TauCeti.PadicInt.sumAdd`), and the antipode sends `f` to `x ↦ f (-x)`.
This file shows that both preserve the binomial-analytic conditions. On the product the radius is
`ρ` in each factor, `Sum.elim ρ ρ`, and the algebras of radius `Sum.elim ρ ρ` on `ℤ_p^(ι ⊕ ι)` play
the role of the completed tensor square.

The comultiplication preserves the Mahler coefficients exactly: by Vandermonde's identity
(`TauCeti.PadicInt.mvMahlerCoeff_comp_sumAdd`) the coefficient of `(x, y) ↦ f (x + y)` at `(β, β')`
is the coefficient of `f` at `β + β'`, and the weight `ρ ^ β ρ ^ β'` is `ρ ^ (β + β')`. So the
weighted coefficients of the comultiplied function are those of `f`, reindexed along the
finite-to-one surjection `(β, β') ↦ β + β'`. The antipode mixes coefficients, but only downwards:
the coefficient of `x ↦ f (-x)` at `γ` is bounded by the coefficients of `f` at the multi-indices
`γ + β` above `γ` (`TauCeti.PadicInt.norm_mvMahlerCoeff_comp_sub_left_le`), whose weights
`ρ ^ (γ + β)` are at least `ρ ^ γ` because every `ρᵢ ≥ 1`.

The counit is evaluation at `0`. Coassociativity, the counit laws and the antipode laws are
identities between precompositions with the group operations, so they hold for these algebras
because they hold in the group `ℤ_pᶥ`.

In the coordinates `ℤ_p^d ≃ G` of a uniform pro-`p` group `G`, these are the comultiplication and
antipode of the algebras `C_{r,ϖ}(G, Λ)` and `C_{r,ϖ}(G, Λ°)` of Anschütz, Le Bras, Rodríguez
Camargo and Scholze when the group law of `G` is addition in these coordinates, that is, when `G`
is commutative. For noncommutative `G` the group law is only analytic on suitable polydiscs, which
is where their condition `|p|_ϖ ≤ 1/2` and `1 < r < 2` enters.

## Main definitions

* `TauCeti.PadicInt.binomialAnalyticComul`: the comultiplication of binomial-analytic functions of
  radius `ρ`, an algebra homomorphism into those of radius `Sum.elim ρ ρ` on `ℤ_p^(ι ⊕ ι)`.
* `TauCeti.PadicInt.binomialAnalyticAntipode`: the antipode, an involutive algebra automorphism.
* `TauCeti.PadicInt.integralBinomialAnalyticComul`,
  `TauCeti.PadicInt.integralBinomialAnalyticAntipode`: the same for integral binomial-analytic
  functions.

## Main results

* `TauCeti.PadicInt.comp_sumAdd_mem_binomialAnalyticSubalgebra_iff`,
  `TauCeti.PadicInt.comp_sumAdd_mem_integralBinomialAnalyticSubring_iff`: `(x, y) ↦ f (x + y)` is
  (integral) binomial-analytic of radius `Sum.elim ρ ρ` exactly when `f` is so of radius `ρ`.
* `TauCeti.PadicInt.comp_neg_mem_binomialAnalyticSubalgebra_iff`,
  `TauCeti.PadicInt.comp_neg_mem_integralBinomialAnalyticSubring_iff`: `x ↦ f (-x)` is (integral)
  binomial-analytic of radius `ρ` exactly when `f` is.

## References

* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Chapitre III, §1.3.
* J. Anschütz, A.-C. Le Bras, J. E. Rodríguez Camargo, P. Scholze, *Analytic prismatization*,
  §5.2, Definition 5.2.15 and Lemma 5.2.17.
-/

public section

open Finset Filter Function Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti.PadicInt

/-! ### Weights and the cofinite filter -/

section Weight

omit [DecidableEq ι] in
/-- The weight of a multi-index of `ι ⊕ ι` for the radius `Sum.elim ρ ρ` is the weight of the sum
of its two halves for the radius `ρ`. -/
private theorem prod_sumElim_pow (ρ : ι → ℝ) (γ : ι ⊕ ι → ℕ) :
    ∏ k, Sum.elim ρ ρ k ^ γ k = ∏ i, ρ i ^ (γ ∘ Sum.inl + γ ∘ Sum.inr) i := by
  simp [Fintype.prod_sum_type, ← prod_mul_distrib, pow_add]

omit [Fintype ι] [DecidableEq ι] in
/-- Reindexing along `(β, β') ↦ β + β'`, which is surjective with finite fibres, preserves
convergence along the cofinite filter. -/
private theorem tendsto_comp_sumAdd_iff [Finite ι] {Y : Type*} {u : (ι → ℕ) → Y} {l : Filter Y} :
    Tendsto (fun γ : ι ⊕ ι → ℕ ↦ u (γ ∘ Sum.inl + γ ∘ Sum.inr)) cofinite l ↔
      Tendsto u cofinite l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp <| Tendsto.cofinite_of_finite_preimage_singleton fun α ↦ ?_⟩
  · -- `u` is the reindexed family restricted along the injection `α ↦ (α, 0)`.
    have hinj : Injective fun α : ι → ℕ ↦ (Sum.elim α 0 : ι ⊕ ι → ℕ) := fun α α' hα ↦
      funext fun i ↦ congrFun hα (Sum.inl i)
    have hu : (fun γ : ι ⊕ ι → ℕ ↦ u (γ ∘ Sum.inl + γ ∘ Sum.inr)) ∘ (fun α ↦ Sum.elim α 0) = u :=
      funext fun α ↦ by simp
    exact hu ▸ h.comp hinj.tendsto_cofinite
  · -- A multi-index `γ` with `γ ∘ inl + γ ∘ inr = α` is bounded by `α` in both halves.
    refine (Set.Finite.pi (t := fun k ↦ Set.Iic (Sum.elim α α k)) fun _ ↦ Set.finite_Iic _).subset
      fun γ hγ k _ ↦ ?_
    have hγ' := congrFun (Set.mem_singleton_iff.1 hγ)
    rcases k with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, Set.mem_Iic, ← hγ' i,
      Pi.add_apply, comp_apply] <;> omega

omit [DecidableEq ι] in
/-- The weight `ρ ^ γ` is positive for radii `ρᵢ ≥ 1`. -/
private theorem prod_pow_pos {ρ : ι → ℝ} (hρ : ∀ i, 1 ≤ ρ i) (γ : ι → ℕ) :
    0 < ∏ i, ρ i ^ γ i :=
  prod_pos fun i _ ↦ pow_pos (zero_lt_one.trans_le (hρ i)) _

omit [Fintype ι] [DecidableEq ι] in
/-- If a nonnegative family `v` is bounded at `γ` by every bound of `u` above `γ`, then `v` tends
to zero along the cofinite filter when `u` does. -/
private theorem tendsto_of_forall_le_of_forall_add_le [Finite ι] {u v : (ι → ℕ) → ℝ}
    (hv : ∀ γ, 0 ≤ v γ) (huv : ∀ γ C, (∀ β, u (γ + β) ≤ C) → v γ ≤ C)
    (hu : Tendsto u cofinite (𝓝 0)) :
    Tendsto v cofinite (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun γ ↦ ha.trans_le (hv γ),
    fun ε hε ↦ ?_⟩
  -- Outside the finitely many `γ` below some `α` with `ε / 2 ≤ u α`, every `u (γ + β)` is less
  -- than `ε / 2`.
  have hS : {α | ε / 2 ≤ u α}.Finite := by
    simpa [not_lt] using eventually_cofinite.1 (hu.eventually (gt_mem_nhds (half_pos hε)))
  refine eventually_cofinite.2 <| (hS.biUnion fun α _ ↦
    Set.Finite.pi (t := fun i ↦ Set.Iic (α i)) fun i ↦ Set.finite_Iic _).subset fun γ hγ ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const, exists_prop]
  by_contra hbad
  push Not at hbad
  refine hγ ((huv γ (ε / 2) fun β ↦ ?_).trans_lt (half_lt_self hε))
  by_contra hβ
  obtain ⟨i, hi⟩ := hbad (γ + β) (not_le.1 hβ).le
  simp at hi

end Weight

/-! ### Mahler coefficients of the antipode -/

section Antipode

variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ρ : ι → ℝ}

/-- The weighted Mahler coefficient of `x ↦ f (-x)` at `γ` is bounded by any bound on the weighted
Mahler coefficients of `f` at the multi-indices `γ + β` above `γ`, for radii `ρᵢ ≥ 1`. -/
private theorem norm_mvMahlerCoeff_comp_neg_mul_prod_pow_le (hρ : ∀ i, 1 ≤ ρ i)
    (f : C(ι → ℤ_[p], E)) {γ : ι → ℕ} {C : ℝ}
    (h : ∀ β, ‖mvMahlerCoeff f (γ + β)‖ * ∏ i, ρ i ^ (γ + β) i ≤ C) :
    ‖mvMahlerCoeff (f.comp ⟨Neg.neg, continuous_neg⟩) γ‖ * ∏ i, ρ i ^ γ i ≤ C := by
  have hw := prod_pow_pos hρ γ
  rw [← le_div_iff₀ hw]
  refine (norm_mvMahlerCoeff_comp_sub_left_le f 0 fun β ↦ (le_div_iff₀ hw).2 <|
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (h β)).trans_eq' ?_
  · exact prod_le_prod₀ (fun i _ ↦ pow_nonneg (zero_le_one.trans (hρ i)) _)
      fun i _ ↦ pow_le_pow_right₀ (hρ i) (Nat.le_add_right _ _)
  · simp [comp_def]

end Antipode

/-! ### Binomial-analytic functions -/

section Subalgebra

variable {𝕜 Λ : Type*} [CommSemiring 𝕜] [NormedRing Λ] [IsUltrametricDist Λ] [Algebra 𝕜 Λ]
  {ρ : ι → ℝ} {hρ : ∀ i, 1 ≤ ρ i}

/-- The function `(x, y) ↦ f (x + y)` on `ℤ_pᶥ × ℤ_pᶥ` is binomial-analytic of radius `ρ` in each
factor exactly when `f` is binomial-analytic of radius `ρ`. -/
theorem comp_sumAdd_mem_binomialAnalyticSubalgebra_iff {f : C(ι → ℤ_[p], Λ)} :
    f.comp sumAdd ∈ binomialAnalyticSubalgebra p 𝕜 Λ (Sum.elim ρ ρ) (Sum.forall.2 ⟨hρ, hρ⟩) ↔
      f ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ := by
  simp only [mem_binomialAnalyticSubalgebra, ContinuousMap.coe_comp, mvMahlerCoeff_comp_sumAdd,
    prod_sumElim_pow]
  exact tendsto_comp_sumAdd_iff (u := fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i)

/-- The function `x ↦ f (-x)` is binomial-analytic of radius `ρ` when `f` is. -/
private theorem comp_neg_mem_binomialAnalyticSubalgebra {f : C(ι → ℤ_[p], Λ)}
    (hf : f ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ) :
    f.comp ⟨Neg.neg, continuous_neg⟩ ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ := by
  rw [mem_binomialAnalyticSubalgebra] at hf ⊢
  exact tendsto_of_forall_le_of_forall_add_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (prod_pow_pos hρ _).le)
    (fun _ _ h ↦ norm_mvMahlerCoeff_comp_neg_mul_prod_pow_le hρ f h) hf

/-- The function `x ↦ f (-x)` is binomial-analytic of radius `ρ` exactly when `f` is. -/
theorem comp_neg_mem_binomialAnalyticSubalgebra_iff {f : C(ι → ℤ_[p], Λ)} :
    f.comp ⟨Neg.neg, continuous_neg⟩ ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ ↔
      f ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ :=
  ⟨fun h ↦ by simpa [ContinuousMap.comp_assoc] using comp_neg_mem_binomialAnalyticSubalgebra h,
    comp_neg_mem_binomialAnalyticSubalgebra⟩

variable (p 𝕜 Λ ρ hρ)

/-- The **comultiplication** of binomial-analytic functions on `ℤ_pᶥ`: the algebra homomorphism
sending `f` to `(x, y) ↦ f (x + y)`, a binomial-analytic function of radius `ρ` in each factor on
`ℤ_pᶥ × ℤ_pᶥ`, written in the coordinates `ι ⊕ ι`. -/
noncomputable def binomialAnalyticComul :
    binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ →ₐ[𝕜]
      binomialAnalyticSubalgebra p 𝕜 Λ (Sum.elim ρ ρ) (Sum.forall.2 ⟨hρ, hρ⟩) :=
  ((ContinuousMap.compRightAlgHom 𝕜 Λ sumAdd).comp (Subalgebra.val _)).codRestrict _ fun f ↦
    comp_sumAdd_mem_binomialAnalyticSubalgebra_iff.2 f.property

/-- The **antipode** of binomial-analytic functions on `ℤ_pᶥ`: the involutive algebra automorphism
sending `f` to `x ↦ f (-x)`. -/
noncomputable def binomialAnalyticAntipode :
    binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ ≃ₐ[𝕜] binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ :=
  let S := ((ContinuousMap.compRightAlgHom 𝕜 Λ ⟨Neg.neg, continuous_neg⟩).comp
    (Subalgebra.val _)).codRestrict _ fun f ↦ comp_neg_mem_binomialAnalyticSubalgebra f.property
  -- `S (S f)` is `x ↦ f (-(-x))` by definition.
  have hS : S.comp S = AlgHom.id 𝕜 _ := AlgHom.ext fun f ↦ Subtype.ext <|
    ContinuousMap.ext fun x ↦ congrArg (f : C(ι → ℤ_[p], Λ)) (neg_neg x)
  AlgEquiv.ofAlgHom S S hS hS

variable {p 𝕜 Λ ρ hρ}

@[simp]
theorem coe_binomialAnalyticComul_apply (f : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ) :
    (binomialAnalyticComul p 𝕜 Λ ρ hρ f : C(ι ⊕ ι → ℤ_[p], Λ)) =
      (f : C(ι → ℤ_[p], Λ)).comp sumAdd :=
  (rfl)

@[simp]
theorem coe_binomialAnalyticAntipode_apply (f : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ) :
    (binomialAnalyticAntipode p 𝕜 Λ ρ hρ f : C(ι → ℤ_[p], Λ)) =
      (f : C(ι → ℤ_[p], Λ)).comp ⟨Neg.neg, continuous_neg⟩ :=
  (rfl)

/-- The antipode is an involution. -/
@[simp]
theorem binomialAnalyticAntipode_symm :
    (binomialAnalyticAntipode p 𝕜 Λ ρ hρ).symm = binomialAnalyticAntipode p 𝕜 Λ ρ hρ :=
  (rfl)

end Subalgebra

/-! ### Integral binomial-analytic functions -/

section Subring

variable {R : Type*} [NormedRing R] [NormOneClass R] [IsUltrametricDist R]
  {ρ : ι → ℝ} {hρ : ∀ i, 1 ≤ ρ i}

/-- The function `(x, y) ↦ f (x + y)` on `ℤ_pᶥ × ℤ_pᶥ` is integral binomial-analytic of radius `ρ`
in each factor exactly when `f` is integral binomial-analytic of radius `ρ`. -/
theorem comp_sumAdd_mem_integralBinomialAnalyticSubring_iff {f : C(ι → ℤ_[p], R)} :
    f.comp sumAdd ∈
        integralBinomialAnalyticSubring p R (Sum.elim ρ ρ) (Sum.forall.2 ⟨hρ, hρ⟩) ↔
      f ∈ integralBinomialAnalyticSubring p R ρ hρ := by
  simp only [mem_integralBinomialAnalyticSubring, ContinuousMap.coe_comp,
    mvMahlerCoeff_comp_sumAdd, prod_sumElim_pow]
  exact and_congr ⟨fun h α ↦ by simpa using h (Sum.elim α 0), fun h γ ↦ h _⟩
    (tendsto_comp_sumAdd_iff (u := fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i))

/-- The function `x ↦ f (-x)` is integral binomial-analytic of radius `ρ` when `f` is. -/
private theorem comp_neg_mem_integralBinomialAnalyticSubring {f : C(ι → ℤ_[p], R)}
    (hf : f ∈ integralBinomialAnalyticSubring p R ρ hρ) :
    f.comp ⟨Neg.neg, continuous_neg⟩ ∈ integralBinomialAnalyticSubring p R ρ hρ := by
  rw [mem_integralBinomialAnalyticSubring] at hf ⊢
  exact ⟨fun _ ↦ norm_mvMahlerCoeff_comp_neg_mul_prod_pow_le hρ f fun β ↦ hf.1 _,
      tendsto_of_forall_le_of_forall_add_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (prod_pow_pos hρ _).le)
        (fun _ _ h ↦ norm_mvMahlerCoeff_comp_neg_mul_prod_pow_le hρ f h) hf.2⟩

/-- The function `x ↦ f (-x)` is integral binomial-analytic of radius `ρ` exactly when `f` is. -/
theorem comp_neg_mem_integralBinomialAnalyticSubring_iff {f : C(ι → ℤ_[p], R)} :
    f.comp ⟨Neg.neg, continuous_neg⟩ ∈ integralBinomialAnalyticSubring p R ρ hρ ↔
      f ∈ integralBinomialAnalyticSubring p R ρ hρ :=
  ⟨fun h ↦ by
    simpa [ContinuousMap.comp_assoc] using comp_neg_mem_integralBinomialAnalyticSubring h,
    comp_neg_mem_integralBinomialAnalyticSubring⟩

variable (p R ρ hρ)

/-- The **comultiplication** of integral binomial-analytic functions on `ℤ_pᶥ`: the ring
homomorphism sending `f` to `(x, y) ↦ f (x + y)`, an integral binomial-analytic function of radius
`ρ` in each factor on `ℤ_pᶥ × ℤ_pᶥ`, written in the coordinates `ι ⊕ ι`. -/
noncomputable def integralBinomialAnalyticComul :
    integralBinomialAnalyticSubring p R ρ hρ →+*
      integralBinomialAnalyticSubring p R (Sum.elim ρ ρ) (Sum.forall.2 ⟨hρ, hρ⟩) :=
  ((ContinuousMap.compRightAlgHom ℤ R sumAdd).toRingHom.comp (Subring.subtype _)).codRestrict _
    fun f ↦ comp_sumAdd_mem_integralBinomialAnalyticSubring_iff.2 f.property

/-- The **antipode** of integral binomial-analytic functions on `ℤ_pᶥ`: the involutive ring
automorphism sending `f` to `x ↦ f (-x)`. -/
noncomputable def integralBinomialAnalyticAntipode :
    integralBinomialAnalyticSubring p R ρ hρ ≃+* integralBinomialAnalyticSubring p R ρ hρ :=
  let S := ((ContinuousMap.compRightAlgHom ℤ R ⟨Neg.neg, continuous_neg⟩).toRingHom.comp
    (Subring.subtype _)).codRestrict _ fun f ↦
      comp_neg_mem_integralBinomialAnalyticSubring f.property
  -- `S (S f)` is `x ↦ f (-(-x))` by definition.
  have hS : S.comp S = RingHom.id _ := RingHom.ext fun f ↦ Subtype.ext <|
    ContinuousMap.ext fun x ↦ congrArg (f : C(ι → ℤ_[p], R)) (neg_neg x)
  RingEquiv.ofRingHom S S hS hS

variable {p R ρ hρ}

@[simp]
theorem coe_integralBinomialAnalyticComul_apply (f : integralBinomialAnalyticSubring p R ρ hρ) :
    (integralBinomialAnalyticComul p R ρ hρ f : C(ι ⊕ ι → ℤ_[p], R)) =
      (f : C(ι → ℤ_[p], R)).comp sumAdd :=
  (rfl)

@[simp]
theorem coe_integralBinomialAnalyticAntipode_apply
    (f : integralBinomialAnalyticSubring p R ρ hρ) :
    (integralBinomialAnalyticAntipode p R ρ hρ f : C(ι → ℤ_[p], R)) =
      (f : C(ι → ℤ_[p], R)).comp ⟨Neg.neg, continuous_neg⟩ :=
  (rfl)

/-- The antipode is an involution. -/
@[simp]
theorem integralBinomialAnalyticAntipode_symm :
    (integralBinomialAnalyticAntipode p R ρ hρ).symm = integralBinomialAnalyticAntipode p R ρ hρ :=
  (rfl)

end Subring

end TauCeti.PadicInt
