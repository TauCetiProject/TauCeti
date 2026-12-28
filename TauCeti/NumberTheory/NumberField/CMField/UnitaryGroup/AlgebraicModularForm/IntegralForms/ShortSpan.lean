/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.Kronecker.ShortGenerators
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Spanning
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Standard
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.CMField
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.ShortEvaluation
import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Short integral forms span

Let `E` be a CM field of degree `2f` with a CM type `Φ`, let `N` be a positive integer in the
different of `E`, and put `C = f n N`. Consider the algebraic modular forms of a weight `(μ, e)`
and trivial character on the standard definite hermitian space of rank `n`, at a level `K` whose
class stabilizers act trivially on the weight (for instance, a free level). The forms `φ` with

* `φ` integral for every prime `p` and every embedding `ℂ → ℂ_p`, and
* `‖σ(φ(g))‖² ≤ B` in the Gram norm, for every finite adelic point `g` and every ring
  endomorphism `σ` of `ℂ`,

span all forms once `B ≥ ∏_τ (n! Cⁿ)² (n (n C)²)^{|μ_τ|}`. No height condition on `μ` is
needed: if some `μ_τ` has more than `n` rows, the weight is zero.

At each point `c` the values with these two properties already span the weight. A short frame
`Y ∈ GL_n(E)` with `c⁻¹ Y` integral and entries of size at most `C` exists
(`TauCeti.finiteAdelicUnitaryGroup.exists_inv_mul_mem_integralAdeles_norm_le`), and so does one
`Z` at `c^{e_τ}`. The Weyl evaluations of `Y` on arrays of roots of unity, scaled by `det Z`,
span each factor (`TauCeti.DualWeylModule.span_range_smul_evalVector_mul_eq_top`) and satisfy
both bounds there
(`TauCeti.DualWeylModule.schurMatrix_mulVec_smul_evalVector_mul_apply_mem`,
`TauCeti.DualWeylModule.norm_star_det_smul_evalVector_mul_dotProduct_gramMatrix_mulVec_le`), so
their tensor products span the weight and satisfy both bounds
(`TauCeti.span_integral_short_kroneckerPi_eq_top`). Both properties are preserved by rational
points and by the level, so
`TauCeti.FramedHermitianSpace.span_algebraicModularFormsOfLevel_eq_top_of_span_values` applies.

## Main results

* `TauCeti.CMType.span_short_integral_coords_eq_top`: at one point the short integral values span.
* `TauCeti.CMType.span_short_integralFormsOfLevel_eq_top_of_stabilizer_fixes`: the short integral
  forms span when the class stabilizers act trivially on the weight.
* `TauCeti.CMType.span_short_integralFormsOfLevel_eq_top`: the short integral forms span at a
  free level.

## Provenance

This is `New.span_isShort_eq_top`, with the coefficient estimate
`New.weylNormSq_det_smul_weylRep_mulVec_weylEval_le`, in
`src/New/UpperBound/Size/ShortColumns.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6)
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC, descended from lsernau/grh-lean).
There the bound is `(6 N (f n)²)^{6M}`, `M` the total number of boxes.
-/

public section

open IsDedekindDomain Matrix Module NumberField TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup
open scoped Nat NumberField.AdeleRing

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

local notation "X" => FramedHermitianSpace.standard E (Fin n)

/-- **One tensor factor is integral.** Let `c⁻¹ Y` and `(c ^ k)⁻¹ Z` be integral. The Weyl
evaluation in the frame `ψ(Y)` of an array of roots of unity, scaled by `ψ(det Z)`, has integral
translate by `c⁻¹` in the weight `(ν, k)` at the `p`-adic embedding `j ∘ ψ`. -/
private theorem schurRep_mulVec_smul_evalVector_mem_unitClosedBall {p : ℕ} [Fact p.Prime]
    (j : ℂ →+* ℂ_[p]) (ψ : E →+* ℂ) {c : finiteAdelicUnitaryGroup E (Fin n)} {k : ℤ}
    {Y Z : GL (Fin n) E}
    (hY : ∀ a b, ((↑(c : GL (Fin n) 𝔸ᶠ[E])⁻¹ : Matrix (Fin n) (Fin n) 𝔸ᶠ[E]) *
      (Y : Matrix (Fin n) (Fin n) E).map (algebraMap E 𝔸ᶠ[E])) a b ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hZ : ∀ a b, ((↑((c ^ k : finiteAdelicUnitaryGroup E (Fin n)) : GL (Fin n) 𝔸ᶠ[E])⁻¹ :
      Matrix (Fin n) (Fin n) 𝔸ᶠ[E]) * (Z : Matrix (Fin n) (Fin n) E).map (algebraMap E 𝔸ᶠ[E])) a b ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (ν : YoungDiagram) [DecidableEq (BoundedSSYT n ν)] (hν : ν.colLen 0 ≤ n)
    {B : GL (Fin n) ℂ} (hB : B.val = Y.val.map ψ) {d : ℂ} (hd : d = ψ Z.val.det)
    {x : Matrix (Fin n) (Fin n) ℂ} (hx : ∀ a i, IsOfFinOrder (x a i)) (A : BoundedSSYT n ν) :
    ((schurRep ν k (GeneralLinearGroup.map ((j.comp ψ).finiteAdeleRingExtension p)
        (c⁻¹ : finiteAdelicUnitaryGroup E (Fin n)).val) : Matrix _ _ ℂ_[p]) *ᵥ
      (j ∘ (d • evalVector ν hν (B.val * x)))) A ∈ Subring.unitClosedBall ℂ_[p] := by
  set ext := (j.comp ψ).finiteAdeleRingExtension p
  have hext (y : E) : ext (algebraMap E 𝔸ᶠ[E] y) = j (ψ y) :=
    (j.comp ψ).finiteAdeleRingExtension_algebraMap p y
  have hball {y : 𝔸ᶠ[E]} (hy : y ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
      ext y ∈ Subring.unitClosedBall ℂ_[p] :=
    Subring.mem_unitClosedBall.2
      ((j.comp ψ).norm_finiteAdeleRingExtension_le_one_of_mem_integralAdeles p hy)
  have hjv : j ∘ (d • evalVector ν hν (B.val * x)) =
      j d • evalVector ν hν (B.val.map j * x.map j) := by
    rw [← Matrix.map_mul, evalVector_map]
    funext A
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  -- The determinant factor is the image of the determinant of `(c ^ k)⁻¹ Z`.
  have hpow : GeneralLinearGroup.det
      (GeneralLinearGroup.map ext (c⁻¹ : finiteAdelicUnitaryGroup E (Fin n)).val) ^ k =
        GeneralLinearGroup.det (GeneralLinearGroup.map ext
          ((c ^ k)⁻¹ : finiteAdelicUnitaryGroup E (Fin n)).val) := by
    rw [← map_zpow, ← map_zpow, ← SubgroupClass.coe_zpow, _root_.inv_zpow]
  have h1 : ((GeneralLinearGroup.det (GeneralLinearGroup.map ext
      ((c ^ k)⁻¹ : finiteAdelicUnitaryGroup E (Fin n)).val) : ℂ_[p]ˣ) : ℂ_[p]) =
        ext (↑((c ^ k : finiteAdelicUnitaryGroup E (Fin n)) : GL (Fin n) 𝔸ᶠ[E])⁻¹ :
          Matrix (Fin n) (Fin n) 𝔸ᶠ[E]).det := by
    simp only [GeneralLinearGroup.map_det, Units.coe_map, MonoidHom.coe_ofClass,
      GeneralLinearGroup.val_det_apply, Subgroup.coe_inv]
  have h2 : j d = ext ((Z : Matrix (Fin n) (Fin n) E).map (algebraMap E 𝔸ᶠ[E])).det := by
    have h : algebraMap E 𝔸ᶠ[E] Z.val.det = (Z.val.map (algebraMap E 𝔸ᶠ[E])).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rw [hd, ← hext, h]
  rw [hjv, coe_schurRep_apply, smul_mulVec, mulVec_smul, smul_smul, ← mulVec_smul]
  refine schurMatrix_mulVec_smul_evalVector_mul_apply_mem ν hν (Subring.unitClosedBall ℂ_[p])
    _ _ _ (fun a i ↦ ?_) (fun a i ↦ ?_) ?_ A
  · convert hball (hY a i) using 1
    simp only [hB, Matrix.mul_apply, Matrix.map_apply, GeneralLinearGroup.map_apply,
      Subgroup.coe_inv, map_sum, map_mul, hext]
  · exact Subring.mem_unitClosedBall.2 (j.toMonoidHom.isOfFinOrder (hx a i)).norm_eq_one.le
  · rw [hpow, h1, h2, ← map_mul, ← Matrix.det_mul]
    exact hball (Subalgebra.det_mem (Subalgebra.mem_matrix.mpr hZ))

variable [DecidableEq (InfinitePlace E)] (Φ : CMType E) (μ : InfinitePlace E → YoungDiagram)
  (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "ρ" => Φ.schurWeightRep n μ e

/-- **Short integral coordinate vectors span**, for diagrams with at most `n` rows: in raw
tensor coordinates, the vectors whose translate by `c⁻¹` is integral at every `p`-adic embedding
of `ℂ` and whose conjugates have squared Gram norm at most `B` span. -/
private theorem span_short_integral_tensor_eq_top (hμ : ∀ τ, (μ τ).colLen 0 ≤ n) {N : ℕ}
    (hN : N ≠ 0) (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {B : ℝ}
    (hB : ∏ τ, (((n ! : ℝ) * (finrank ℚ E * n * N / 2 : ℝ) ^ n) ^ 2 *
      ((n : ℝ) * ((n : ℝ) * (finrank ℚ E * n * N / 2)) ^ 2) ^ (μ τ).card) ≤ B)
    (c : finiteAdelicUnitaryGroup E (Fin n)) :
    Submodule.span ℂ {w : (∀ τ, BoundedSSYT n (μ τ)) → ℂ |
      (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]) A,
        ((prodSchurRep (N := fun _ ↦ n) μ e (padicComponents p
          (fun τ ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) c⁻¹)).val *ᵥ
            (j ∘ w)) A ∈ Subring.unitClosedBall ℂ_[p]) ∧
      ∀ σ : ℂ →+* ℂ, ‖star (σ ∘ w) ⬝ᵥ (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ (σ ∘ w))‖ ≤ B} = ⊤ := by
  classical
  -- Short frames at `c` and at the powers `c ^ e τ`.
  obtain ⟨Y, hYint, hYle⟩ := exists_inv_mul_mem_integralAdeles_norm_le hN hNd c
  choose Z hZint hZle using fun τ ↦ exists_inv_mul_mem_integralAdeles_norm_le hN hNd (c ^ e τ)
  simp only [Fintype.card_fin] at hYle hZle
  set ψ : InfinitePlace E → E →+* ℂ := fun τ ↦ ComplexEmbedding.conjugate (Φ.embedding τ)
  let F : InfinitePlace E → GL (Fin n) ℂ := fun τ ↦ GeneralLinearGroup.map (ψ τ) Y
  have hF (τ) : (F τ).val = Y.val.map (ψ τ) := by simp [F]
  let d : InfinitePlace E → ℂˣ := fun τ ↦
    Units.map (ψ τ).toMonoidHom (GeneralLinearGroup.det (Z τ))
  have hd (τ) : (d τ : ℂ) = ψ τ (Z τ).val.det := by simp [d]
  have hd' (τ) : (d τ : ℂ) = ((Z τ).val.map (ψ τ)).det := by
    rw [hd, RingHom.map_det, RingHom.mapMatrix_apply]
  have : ∀ p : Nat.Primes, Fact p.val.Prime := fun p ↦ ⟨p.property⟩
  -- The local tests are indexed by a prime `p` and an embedding `ℂ → ℂ_p`; in each factor
  -- they are passed by the scaled Weyl evaluations of `Y` on arrays of roots of unity.
  have key := span_integral_short_kroneckerPi_eq_top
    (Rₗ := fun l : (Σ p : Nat.Primes, ℂ →+* ℂ_[p.val]) ↦ ℂ_[l.1.val]) (fun l ↦ l.2)
    (fun _ ↦ Subring.unitClosedBall _)
    (fun l τ ↦ (schurRep (μ τ) (e τ) (GeneralLinearGroup.map
      ((l.2.comp (ψ τ)).finiteAdeleRingExtension l.1.val)
        (c⁻¹ : finiteAdelicUnitaryGroup E (Fin n)).val) : Matrix _ _ ℂ_[l.1.val]))
    (fun τ ↦ gramMatrix ℂ n (μ τ)) (fun s : ℂ →+* ℂ ↦ s)
    (fun τ ↦ ((n ! : ℝ) * (finrank ℚ E * n * N / 2 : ℝ) ^ n) ^ 2 *
      ((n : ℝ) * ((n : ℝ) * (finrank ℚ E * n * N / 2)) ^ 2) ^ (μ τ).card)
    (fun τ (x : {x : Matrix (Fin n) (Fin n) ℂ // ∀ a i, IsOfFinOrder (x a i)}) ↦
      (d τ : ℂ) • evalVector (μ τ) (hμ τ) ((F τ).val * x.val))
    (fun τ ↦ span_range_smul_evalVector_mul_eq_top (μ τ) (hμ τ) (F τ) (d τ))
    (fun τ x l k ↦ schurRep_mulVec_smul_evalVector_mem_unitClosedBall l.2 (ψ τ) hYint
      (hZint τ) (μ τ) (hμ τ) (hF τ) (hd τ) x.property k)
    (fun τ x s ↦ by
      have h := norm_star_det_smul_evalVector_mul_dotProduct_gramMatrix_mulVec_le (μ τ) (hμ τ)
        (Y.val.map (ψ τ)) ((Z τ).val.map (ψ τ)) x.val s
        (fun a i ↦ by simpa using hYle (s.comp (ψ τ)) a i)
        (fun a i ↦ by simpa using hZle τ (s.comp (ψ τ)) a i)
        (fun a i ↦ (s.toMonoidHom.isOfFinOrder (x.property a i)).norm_eq_one.le)
      dsimp only at h ⊢
      rw [hd', hF]
      exact h)
  rw [eq_top_iff, ← key]
  refine Submodule.span_mono fun w ⟨hint, hsize⟩ ↦ ⟨fun p _ j A ↦ ?_, fun σ ↦ ?_⟩
  · rw [coe_prodSchurRep_eq_kroneckerPi]
    simp only [padicComponents_apply]
    exact hint ⟨⟨p, Fact.out⟩, j⟩ A
  · rw [prodGramMatrix_def]
    exact (hsize σ).trans hB

/-- **Short integral values span at a point.** Let `N ≠ 0` lie in the different of `E` and put
`C = [E : ℚ] n N / 2`. At every finite adelic point `c`, the coordinate vectors of weight `(μ, e)`
with gauge at most `1` at `c` for every `p`-adic embedding of `ℂ`, and with every conjugate of
squared Gram norm at most `B`, span the weight once `B ≥ ∏_τ (n! Cⁿ)² (n (n C)²)^{|μ_τ|}`. -/
theorem span_short_integral_coords_eq_top {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {B : ℝ}
    (hB : ∏ τ, (((n ! : ℝ) * (finrank ℚ E * n * N / 2 : ℝ) ^ n) ^ 2 *
      ((n : ℝ) * ((n : ℝ) * (finrank ℚ E * n * N / 2)) ^ 2) ^ (μ τ).card) ≤ B)
    (c : finiteAdelicUnitaryGroup E (Fin n)) :
    Submodule.span ℂ {w : WeylCoord (fun _ : InfinitePlace E ↦ n) μ |
      (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]),
        weylGauge (N := fun _ ↦ n) j μ e
          (padicComponents p fun τ ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) c
          w.coords ≤ 1) ∧
      ∀ σ : ℂ →+* ℂ, ‖star (σ ∘ w.coords) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ (σ ∘ w.coords))‖ ≤ B} = ⊤ := by
  classical
  by_cases hμ : ∀ τ, (μ τ).colLen 0 ≤ n
  swap
  · -- A diagram with more than `n` rows has no tableaux, so the weight is zero.
    have := BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le hμ
    have : Subsingleton (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
      (WeylCoord.toCoords _ μ).toEquiv.subsingleton
    exact eq_top_iff.2 fun w _ ↦ Subsingleton.elim (0 : WeylCoord _ μ) w ▸ zero_mem _
  -- Transport the spanning family of coordinate vectors to `WeylCoord`.
  rw [eq_top_iff, ← LinearEquiv.range (WeylCoord.toCoords _ μ).symm, LinearMap.range_eq_map,
    ← span_short_integral_tensor_eq_top Φ μ e hμ hN hNd hB c, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, ⟨hint, hsize⟩, rfl⟩
  have hc : ((WeylCoord.toCoords _ μ).symm w).coords = w := by
    rw [← WeylCoord.toCoords_apply]
    exact LinearEquiv.apply_symm_apply _ _
  refine ⟨fun p _ j ↦ ?_, fun σ ↦ ?_⟩
  · rw [LinearEquiv.coe_toLinearMap, hc, weylGauge_apply]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun A ↦
      Subring.mem_unitClosedBall.1 (hint p j A)
  · rw [LinearEquiv.coe_toLinearMap, hc]
    exact hsize σ

variable {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}

/-- **Short integral forms span.** Let the level `K` have class stabilizers that act trivially on
the weight, let `N ≠ 0` lie in the different of `E` and put `C = [E : ℚ] n N / 2`. The forms of
weight `(μ, e)` that are integral at every `p`-adic embedding of `ℂ` and whose values have every
conjugate of squared Gram norm at most `B` span all forms once
`B ≥ ∏_τ (n! Cⁿ)² (n (n C)²)^{|μ_τ|}`. -/
theorem span_short_integralFormsOfLevel_eq_top_of_stabilizer_fixes (hK : IsUnitaryLevel K)
    (hstab : ∀ g (γ : unitaryGroupOf (X).gram) (k : K),
      (X).finiteRationalEmbedding γ * g * k = g →
        ∀ w, ρ ((X).infiniteRationalEmbedding γ) w = w) {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {B : ℝ}
    (hB : ∏ τ, (((n ! : ℝ) * (finrank ℚ E * n * N / 2 : ℝ) ^ n) ^ 2 *
      ((n : ℝ) * ((n : ℝ) * (finrank ℚ E * n * N / 2)) ^ 2) ^ (μ τ).card) ≤ B) :
    Submodule.span ℂ {f : (X).algebraicModularFormsOfLevel ρ K 1 |
      (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), f ∈ Φ.integralFormsOfLevel μ e p j K 1) ∧
      ∀ (σ : ℂ →+* ℂ) g, ‖star (σ ∘ (f.val.val g).coords) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ (σ ∘ (f.val.val g).coords))‖ ≤ B} = ⊤ := by
  classical
  have hfin : Finite (DoubleCoset.Quotient ((X).finiteRationalEmbedding.range :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
      (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) := by
    rw [← FramedHermitianSpace.finiteRationalPoints_def]
    exact (hK.hasFiniteType_finiteRationalPoints X).finite_doubleCoset
  have hB₀ : 0 ≤ B := (Finset.prod_nonneg fun τ _ ↦ by positivity).trans hB
  let A : finiteAdelicUnitaryGroup E (Fin n) → Set (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
    fun g ↦ {w | (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]),
        weylGauge (N := fun _ ↦ n) j μ e
          (padicComponents p fun τ ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) g
          w.coords ≤ 1) ∧
      ∀ σ : ℂ →+* ℂ, ‖star (σ ∘ w.coords) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ (σ ∘ w.coords))‖ ≤ B}
  have key := (X).span_algebraicModularFormsOfLevel_eq_top_of_span_values ρ hK.isOpen
    (c := fun q ↦ q.out) (fun q ↦ q.out_eq') (fun q ↦ hstab q.out) A ?hzero ?hcov
    (fun q ↦ Φ.span_short_integral_coords_eq_top μ e hN hNd hB q.out)
  · refine eq_top_iff.2 (key ▸ Submodule.span_mono ?_)
    intro f hf
    exact ⟨fun p _ j ↦ (Φ.mem_integralFormsOfLevel μ e p j).2 fun g ↦ (hf g).1 p j,
      fun σ g ↦ (hf g).2 σ⟩
  case hzero =>
    intro q
    refine ⟨fun p _ j ↦ ?_, fun σ ↦ ?_⟩ <;> simp [hB₀]
  case hcov =>
    -- Both conditions are invariant under rational points and under the level.
    intro q γ k w hw
    have hco : (ρ ((X).infiniteRationalEmbedding γ) w).coords =
        (prodSchurRep (N := fun _ ↦ n) μ e fun τ ↦
          GeneralLinearGroup.map (ComplexEmbedding.conjugate (Φ.embedding τ))
            (γ : GL (Fin n) E)).val *ᵥ w.coords := by
      rw [← FramedHermitianSpace.coefficientRep_apply]
      exact Φ.coords_coefficientRep_schurWeightRep_standard μ e γ w
    refine ⟨fun p _ j ↦ ?_, fun σ ↦ ?_⟩
    · rw [hco, weylGauge_padicComponents_mul p _ _ (integralAdelicUnitaryGroup_le_integralOn _
        (hK.le_integralAdelicUnitaryGroup k.property)),
        weylGauge_padicComponents_finiteRationalEmbedding_mul]
      exact hw.1 p j
    · rw [hco, coe_prodSchurRep_eq_kroneckerPi,
        star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField e _
          (by simpa only [FramedHermitianSpace.gram_standard, Matrix.one_mul] using
            Matrix.unitaryGroupOf.conjTranspose_mul_mul_cancel γ) σ]
      exact hw.2 σ

/-- **Short integral forms span at a free level.** Let the level `K` have trivial class
stabilizers, let `N ≠ 0` lie in the different of `E` and put `C = [E : ℚ] n N / 2`. The forms of
weight `(μ, e)` that are integral at every `p`-adic embedding of `ℂ` and whose values have every
conjugate of squared Gram norm at most `B` span all forms once
`B ≥ ∏_τ (n! Cⁿ)² (n (n C)²)^{|μ_τ|}`. -/
theorem span_short_integralFormsOfLevel_eq_top (hK : IsUnitaryLevel K)
    (hfree : ∀ g, mackeySubgroup g K (X).finiteRationalPoints = ⊥) {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {B : ℝ}
    (hB : ∏ τ, (((n ! : ℝ) * (finrank ℚ E * n * N / 2 : ℝ) ^ n) ^ 2 *
      ((n : ℝ) * ((n : ℝ) * (finrank ℚ E * n * N / 2)) ^ 2) ^ (μ τ).card) ≤ B) :
    Submodule.span ℂ {f : (X).algebraicModularFormsOfLevel ρ K 1 |
      (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), f ∈ Φ.integralFormsOfLevel μ e p j K 1) ∧
      ∀ (σ : ℂ →+* ℂ) g, ‖star (σ ∘ (f.val.val g).coords) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ (σ ∘ (f.val.val g).coords))‖ ≤ B} = ⊤ := by
  refine Φ.span_short_integralFormsOfLevel_eq_top_of_stabilizer_fixes μ e hK
    (fun g γ k h w ↦ ?_) hN hNd hB
  have hfree' := hfree g
  rw [FramedHermitianSpace.finiteRationalPoints_def] at hfree'
  rw [((X).finiteRationalEmbedding_injective.eq_one_of_mackeySubgroup_eq_bot_of_map_mul_mul_eq
    hfree' h).1, map_one, map_one, one_apply_eq_self]

end TauCeti.CMType
