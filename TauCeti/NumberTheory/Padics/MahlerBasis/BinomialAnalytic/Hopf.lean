/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MahlerBasis.BinomialAnalytic

import Mathlib.Data.Pi.Interval
import TauCeti.Data.Fintype.BigOperators
import TauCeti.Order.Filter.Cofinite.Basic
import TauCeti.Topology.Order.Cofinite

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

The counit is evaluation at `0` (`TauCeti.PadicInt.binomialAnalyticCounit`). The counit laws and
the antipode laws are stated pointwise, as values of the comultiplied function `(x, y) ↦ f (x + y)`:
at `(x, 0)` and `(0, x)` it is `f x`, and at `(-x, x)` and `(x, -x)` it is the counit `f 0`. They
hold because they hold in the group `ℤ_pᶥ`. Coassociativity, and these laws as identities between
maps of algebras, are not formalized here. They need the iterated comultiplication into functions
on `ℤ_p^((ι ⊕ ι) ⊕ ι)` and the multiplication map, restriction to the diagonal from radius
`Sum.elim ρ ρ` back to radius `ρ`; that these maps preserve the weighted algebras is a separate
coefficient estimate.

In the coordinates `ℤ_p^d ≃ G` of a uniform pro-`p` group `G`, these are the comultiplication and
antipode of the algebras `C_{r,ϖ}(G, Λ)` and `C_{r,ϖ}(G, Λ°)` of Anschütz, Le Bras, Rodríguez
Camargo and Scholze when the group law of `G` is addition in these coordinates, that is, when `G`
is commutative. For noncommutative `G` the group law is only analytic on suitable polydiscs, which
is where their condition `|p|_ϖ ≤ 1/2` and `1 < r < 2` enters.

## Main definitions

* `TauCeti.PadicInt.binomialAnalyticComul`: the comultiplication of binomial-analytic functions of
  radius `ρ`, an algebra homomorphism into those of radius `Sum.elim ρ ρ` on `ℤ_p^(ι ⊕ ι)`.
* `TauCeti.PadicInt.binomialAnalyticAntipode`: the antipode, an involutive algebra automorphism.
* `TauCeti.PadicInt.binomialAnalyticCounit`: the counit, evaluation at `0`.
* `TauCeti.PadicInt.integralBinomialAnalyticComul`,
  `TauCeti.PadicInt.integralBinomialAnalyticAntipode`,
  `TauCeti.PadicInt.integralBinomialAnalyticCounit`: the same for integral binomial-analytic
  functions.

## Main results

* `TauCeti.PadicInt.comp_sumAdd_mem_binomialAnalyticSubalgebra_iff`,
  `TauCeti.PadicInt.comp_sumAdd_mem_integralBinomialAnalyticSubring_iff`: `(x, y) ↦ f (x + y)` is
  (integral) binomial-analytic of radius `Sum.elim ρ ρ` exactly when `f` is so of radius `ρ`.
* `TauCeti.PadicInt.comp_neg_mem_binomialAnalyticSubalgebra_iff`,
  `TauCeti.PadicInt.comp_neg_mem_integralBinomialAnalyticSubring_iff`: `x ↦ f (-x)` is (integral)
  binomial-analytic of radius `ρ` exactly when `f` is.
* `TauCeti.PadicInt.coe_binomialAnalyticComul_sumElim_zero_right`,
  `TauCeti.PadicInt.coe_binomialAnalyticComul_sumElim_zero_left`: the counit laws, pointwise.
* `TauCeti.PadicInt.coe_binomialAnalyticComul_sumElim_neg_left`,
  `TauCeti.PadicInt.coe_binomialAnalyticComul_sumElim_neg_right`: the antipode laws, pointwise.
* `TauCeti.PadicInt.coe_integralBinomialAnalyticComul_sumElim_zero_right` and its three companions:
  the same laws for integral binomial-analytic functions.

## References

* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Chapitre III, §1.3.
* J. Anschütz, A.-C. Le Bras, J. E. Rodríguez Camargo, P. Scholze, *Analytic prismatization*,
  §5.2, Definition 5.2.15 and Lemma 5.2.17.
-/

public section

open Finset Filter Function Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti.PadicInt

/-! ### Mahler coefficients of the antipode -/

section Antipode

variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ρ : ι → ℝ}

/-- The weighted Mahler coefficient of `x ↦ f (-x)` at `γ` is bounded by any bound on the weighted
Mahler coefficients of `f` at the multi-indices `γ + β` above `γ`, for radii `ρᵢ ≥ 1`. -/
private theorem norm_mvMahlerCoeff_comp_neg_mul_prod_pow_le (hρ : ∀ i, 1 ≤ ρ i)
    (f : C(ι → ℤ_[p], E)) {γ : ι → ℕ} {C : ℝ}
    (h : ∀ β, ‖mvMahlerCoeff f (γ + β)‖ * ∏ i, ρ i ^ (γ + β) i ≤ C) :
    ‖mvMahlerCoeff (f.comp ⟨Neg.neg, continuous_neg⟩) γ‖ * ∏ i, ρ i ^ γ i ≤ C := by
  have hw := prod_radius_pow_pos hρ γ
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
-- Priority `high`: `simp` removes the precomposition before `mem_binomialAnalyticSubalgebra`
-- unfolds the membership into coefficient conditions.
@[simp high]
theorem comp_sumAdd_mem_binomialAnalyticSubalgebra_iff {f : C(ι → ℤ_[p], Λ)}
    {hρρ : ∀ k, 1 ≤ Sum.elim ρ ρ k} :
    f.comp sumAdd ∈ binomialAnalyticSubalgebra p 𝕜 Λ (Sum.elim ρ ρ) hρρ ↔
      f ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ fun i ↦
        (hρρ (Sum.inl i)).trans_eq (Sum.elim_inl ..) := by
  simp only [mem_binomialAnalyticSubalgebra, ContinuousMap.coe_comp, mvMahlerCoeff_comp_sumAdd,
    Fintype.prod_sumElim_pow]
  exact tendsto_comp_inl_add_comp_inr_cofinite_iff
    (u := fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i)

/-- The function `x ↦ f (-x)` is binomial-analytic of radius `ρ` when `f` is. -/
private theorem comp_neg_mem_binomialAnalyticSubalgebra {f : C(ι → ℤ_[p], Λ)}
    (hf : f ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ) :
    f.comp ⟨Neg.neg, continuous_neg⟩ ∈ binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ := by
  rw [mem_binomialAnalyticSubalgebra] at hf ⊢
  exact tendsto_cofinite_nhds_zero_of_forall_ge_le (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ _)
    (fun _ _ h ↦ norm_mvMahlerCoeff_comp_neg_mul_prod_pow_le hρ f fun _ ↦ h _ le_self_add) hf

/-- The function `x ↦ f (-x)` is binomial-analytic of radius `ρ` exactly when `f` is. -/
-- Priority `high`: `simp` removes the precomposition before `mem_binomialAnalyticSubalgebra`
-- unfolds the membership into coefficient conditions.
@[simp high]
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

/-- The **counit** of binomial-analytic functions on `ℤ_pᶥ`: the algebra homomorphism evaluating
`f` at `0`. -/
noncomputable def binomialAnalyticCounit : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ →ₐ[𝕜] Λ :=
  (FunLike.evalAlgHom 𝕜 C(ι → ℤ_[p], Λ) 0).comp (Subalgebra.val _)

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

/-- Applying the antipode twice gives back `f`. -/
@[simp]
theorem binomialAnalyticAntipode_apply_apply (f : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ) :
    binomialAnalyticAntipode p 𝕜 Λ ρ hρ (binomialAnalyticAntipode p 𝕜 Λ ρ hρ f) = f :=
  (binomialAnalyticAntipode p 𝕜 Λ ρ hρ).apply_symm_apply f

@[simp]
theorem binomialAnalyticCounit_apply (f : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ) :
    binomialAnalyticCounit p 𝕜 Λ ρ hρ f = (f : C(ι → ℤ_[p], Λ)) 0 :=
  (rfl)

/-- The **right counit law**, pointwise: the comultiplied function at `(x, 0)` is `f x`. -/
theorem coe_binomialAnalyticComul_sumElim_zero_right (f : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ)
    (x : ι → ℤ_[p]) :
    (binomialAnalyticComul p 𝕜 Λ ρ hρ f : C(ι ⊕ ι → ℤ_[p], Λ)) (Sum.elim x 0) =
      (f : C(ι → ℤ_[p], Λ)) x := by
  simp

/-- The **left counit law**, pointwise: the comultiplied function at `(0, x)` is `f x`. -/
theorem coe_binomialAnalyticComul_sumElim_zero_left (f : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ)
    (x : ι → ℤ_[p]) :
    (binomialAnalyticComul p 𝕜 Λ ρ hρ f : C(ι ⊕ ι → ℤ_[p], Λ)) (Sum.elim 0 x) =
      (f : C(ι → ℤ_[p], Λ)) x := by
  simp

/-- The **left antipode law**, pointwise: the comultiplied function at `(-x, x)` is the counit of
`f`. -/
theorem coe_binomialAnalyticComul_sumElim_neg_left (f : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ)
    (x : ι → ℤ_[p]) :
    (binomialAnalyticComul p 𝕜 Λ ρ hρ f : C(ι ⊕ ι → ℤ_[p], Λ)) (Sum.elim (-x) x) =
      binomialAnalyticCounit p 𝕜 Λ ρ hρ f := by
  simp

/-- The **right antipode law**, pointwise: the comultiplied function at `(x, -x)` is the counit of
`f`. -/
theorem coe_binomialAnalyticComul_sumElim_neg_right (f : binomialAnalyticSubalgebra p 𝕜 Λ ρ hρ)
    (x : ι → ℤ_[p]) :
    (binomialAnalyticComul p 𝕜 Λ ρ hρ f : C(ι ⊕ ι → ℤ_[p], Λ)) (Sum.elim x (-x)) =
      binomialAnalyticCounit p 𝕜 Λ ρ hρ f := by
  simp

end Subalgebra

/-! ### Integral binomial-analytic functions -/

section Subring

variable {R : Type*} [NormedRing R] [NormOneClass R] [IsUltrametricDist R]
  {ρ : ι → ℝ} {hρ : ∀ i, 1 ≤ ρ i}

/-- The function `(x, y) ↦ f (x + y)` on `ℤ_pᶥ × ℤ_pᶥ` is integral binomial-analytic of radius `ρ`
in each factor exactly when `f` is integral binomial-analytic of radius `ρ`. -/
-- Priority `high`: `simp` removes the precomposition before `mem_integralBinomialAnalyticSubring`
-- unfolds the membership into coefficient conditions.
@[simp high]
theorem comp_sumAdd_mem_integralBinomialAnalyticSubring_iff {f : C(ι → ℤ_[p], R)}
    {hρρ : ∀ k, 1 ≤ Sum.elim ρ ρ k} :
    f.comp sumAdd ∈ integralBinomialAnalyticSubring p R (Sum.elim ρ ρ) hρρ ↔
      f ∈ integralBinomialAnalyticSubring p R ρ fun i ↦
        (hρρ (Sum.inl i)).trans_eq (Sum.elim_inl ..) := by
  simp only [mem_integralBinomialAnalyticSubring, ContinuousMap.coe_comp,
    mvMahlerCoeff_comp_sumAdd, Fintype.prod_sumElim_pow]
  exact and_congr ⟨fun h α ↦ by simpa using h (Sum.elim α 0), fun h γ ↦ h _⟩
    (tendsto_comp_inl_add_comp_inr_cofinite_iff
      (u := fun α ↦ ‖mvMahlerCoeff f α‖ * ∏ i, ρ i ^ α i))

/-- The function `x ↦ f (-x)` is integral binomial-analytic of radius `ρ` when `f` is. -/
private theorem comp_neg_mem_integralBinomialAnalyticSubring {f : C(ι → ℤ_[p], R)}
    (hf : f ∈ integralBinomialAnalyticSubring p R ρ hρ) :
    f.comp ⟨Neg.neg, continuous_neg⟩ ∈ integralBinomialAnalyticSubring p R ρ hρ := by
  rw [mem_integralBinomialAnalyticSubring] at hf ⊢
  exact ⟨fun _ ↦ norm_mvMahlerCoeff_comp_neg_mul_prod_pow_le hρ f fun β ↦ hf.1 _,
      tendsto_cofinite_nhds_zero_of_forall_ge_le (norm_mvMahlerCoeff_mul_prod_pow_nonneg hρ _)
        (fun _ _ h ↦ norm_mvMahlerCoeff_comp_neg_mul_prod_pow_le hρ f fun _ ↦ h _ le_self_add)
        hf.2⟩

/-- The function `x ↦ f (-x)` is integral binomial-analytic of radius `ρ` exactly when `f` is. -/
-- Priority `high`: `simp` removes the precomposition before `mem_integralBinomialAnalyticSubring`
-- unfolds the membership into coefficient conditions.
@[simp high]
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

/-- The **counit** of integral binomial-analytic functions on `ℤ_pᶥ`: the ring homomorphism
evaluating `f` at `0`. -/
noncomputable def integralBinomialAnalyticCounit : integralBinomialAnalyticSubring p R ρ hρ →+* R :=
  (FunLike.evalRingHom C(ι → ℤ_[p], R) 0).comp (Subring.subtype _)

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

/-- Applying the antipode twice gives back `f`. -/
@[simp]
theorem integralBinomialAnalyticAntipode_apply_apply
    (f : integralBinomialAnalyticSubring p R ρ hρ) :
    integralBinomialAnalyticAntipode p R ρ hρ (integralBinomialAnalyticAntipode p R ρ hρ f) = f :=
  (integralBinomialAnalyticAntipode p R ρ hρ).apply_symm_apply f

@[simp]
theorem integralBinomialAnalyticCounit_apply (f : integralBinomialAnalyticSubring p R ρ hρ) :
    integralBinomialAnalyticCounit p R ρ hρ f = (f : C(ι → ℤ_[p], R)) 0 :=
  (rfl)

/-- The **right counit law**, pointwise: the comultiplied function at `(x, 0)` is `f x`. -/
theorem coe_integralBinomialAnalyticComul_sumElim_zero_right
    (f : integralBinomialAnalyticSubring p R ρ hρ) (x : ι → ℤ_[p]) :
    (integralBinomialAnalyticComul p R ρ hρ f : C(ι ⊕ ι → ℤ_[p], R)) (Sum.elim x 0) =
      (f : C(ι → ℤ_[p], R)) x := by
  simp

/-- The **left counit law**, pointwise: the comultiplied function at `(0, x)` is `f x`. -/
theorem coe_integralBinomialAnalyticComul_sumElim_zero_left
    (f : integralBinomialAnalyticSubring p R ρ hρ) (x : ι → ℤ_[p]) :
    (integralBinomialAnalyticComul p R ρ hρ f : C(ι ⊕ ι → ℤ_[p], R)) (Sum.elim 0 x) =
      (f : C(ι → ℤ_[p], R)) x := by
  simp

/-- The **left antipode law**, pointwise: the comultiplied function at `(-x, x)` is the counit of
`f`. -/
theorem coe_integralBinomialAnalyticComul_sumElim_neg_left
    (f : integralBinomialAnalyticSubring p R ρ hρ) (x : ι → ℤ_[p]) :
    (integralBinomialAnalyticComul p R ρ hρ f : C(ι ⊕ ι → ℤ_[p], R)) (Sum.elim (-x) x) =
      integralBinomialAnalyticCounit p R ρ hρ f := by
  simp

/-- The **right antipode law**, pointwise: the comultiplied function at `(x, -x)` is the counit of
`f`. -/
theorem coe_integralBinomialAnalyticComul_sumElim_neg_right
    (f : integralBinomialAnalyticSubring p R ρ hρ) (x : ι → ℤ_[p]) :
    (integralBinomialAnalyticComul p R ρ hρ f : C(ι ⊕ ι → ℤ_[p], R)) (Sum.elim x (-x)) =
      integralBinomialAnalyticCounit p R ρ hρ f := by
  simp

end Subring

end TauCeti.PadicInt
