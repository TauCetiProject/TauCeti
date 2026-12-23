/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Kronecker.TensorCoordinates
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Spanning
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PadicComponents
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Standard
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.CMField
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.ShortEvaluation

/-!
# Short integral forms span at a free level

Let `E` be a CM field of degree `2f` with a CM type `Φ`, let `N` be a positive integer in the
different of `E`, and put `C = f n N`. Consider the algebraic modular forms of a weight `(μ, e)`
and trivial character on the standard definite hermitian space of rank `n`, at an open level `K`
that has integral entries and trivial class stabilizers. The forms `φ` with

* `φ` integral for every prime `p` and every embedding `ℂ → ℂ_p`, and
* `‖σ(φ(g))‖² ≤ B` in the Gram norm, for every finite adelic point `g` and every ring
  endomorphism `σ` of `ℂ`,

span all forms once `B ≥ ∏_τ (n! Cⁿ)² (n (n C)²)^{|μ_τ|}`.

At each point `c` the values with these two properties already span the weight. A short frame
`Y ∈ GL_n(E)` with `c⁻¹ Y` integral and entries of size at most `C` exists
(`TauCeti.finiteAdelicUnitaryGroup.exists_inv_mul_mem_integralAdeles_norm_le`), and so does one
`Z` at `c^{e_τ}`. The tensor products over `τ` of the Weyl evaluations of `Y` on arrays of roots
of unity, scaled by `det Z`, span (`TauCeti.DualWeylModule.span_range_smul_evalVector_mul_eq_top`)
and satisfy both bounds (`TauCeti.DualWeylModule.schurMatrix_mulVec_smul_evalVector_mul_apply_mem`,
`TauCeti.DualWeylModule.norm_star_smul_evalVector_mul_dotProduct_gramMatrix_mulVec_le`). Both
properties are preserved by rational points and by the level, so
`TauCeti.FramedHermitianSpace.span_algebraicModularFormsOfLevel_eq_top_of_span_values` applies.

## Main results

* `TauCeti.CMType.span_short_integral_coords_eq_top`: at one point the short integral values span.
* `TauCeti.CMType.span_short_integralFormsOfLevel_eq_top`: the short integral forms span.

## Provenance

This is `New.Short.span_isShort_eq_top` in `src/New/UpperBound/Size/ShortColumns.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6)
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC, descended from lsernau/grh-lean).
There the bound is `(6 N (f n)²)^{6M}`, `M` the total number of boxes.
-/

public section

open IsDedekindDomain Matrix Module NumberField TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup
open scoped Nat NumberField.AdeleRing

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] {n : ℕ}


/-- A finite adele matrix with integral entries has integral determinant. -/
private theorem det_mem_integralAdeles {M : Matrix (Fin n) (Fin n) 𝔸ᶠ[E]}
    (hM : ∀ a b, M a b ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    M.det ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ ↦ by
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun i _ ↦ hM _ _) _

/-- The squared Gram norm of a conjugate of a tensor product of coordinate vectors is the
product of the squared Gram norms of the conjugates of the factors. -/
private theorem norm_star_comp_prod_dotProduct_prodGramMatrix_mulVec {T : Type*} [Fintype T]
    [DecidableEq T] {ν : T → YoungDiagram} (σ : ℂ →+* ℂ) (u : ∀ τ, BoundedSSYT n (ν τ) → ℂ) :
    ‖star (σ ∘ fun A : (∀ τ, BoundedSSYT n (ν τ)) ↦ ∏ τ, u τ (A τ)) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ n) ν *ᵥ
          (σ ∘ fun A : (∀ τ, BoundedSSYT n (ν τ)) ↦ ∏ τ, u τ (A τ)))‖ =
      ∏ τ, ‖star (σ ∘ u τ) ⬝ᵥ (gramMatrix ℂ n (ν τ) *ᵥ (σ ∘ u τ))‖ := by
  have hσ : σ ∘ (fun A : (∀ τ, BoundedSSYT n (ν τ)) ↦ ∏ τ, u τ (A τ)) =
      fun A ↦ ∏ τ, (σ ∘ u τ) (A τ) := by
    funext A
    simp only [Function.comp_apply, map_prod]
  have hstar : star (fun A : (∀ τ, BoundedSSYT n (ν τ)) ↦ ∏ τ, (σ ∘ u τ) (A τ)) =
      fun A ↦ ∏ τ, star (σ ∘ u τ) (A τ) := by
    funext A
    simp only [Pi.star_apply, star_prod]
  rw [hσ, hstar, prodGramMatrix_def, prod_dotProduct_kroneckerPi_mulVec_prod, norm_prod]

variable [IsCMField E]

local notation "X" => FramedHermitianSpace.standard E (Fin n)

/-- A rational point of the standard space is a unitary matrix. -/
private theorem conjTranspose_mul_self_eq_one (γ : unitaryGroupOf (X).gram) :
    (γ : GL (Fin n) E).valᴴ * (γ : GL (Fin n) E).val = 1 := by
  have h := mem_unitaryGroupOf_iff.1 γ.property
  generalize ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = M at h ⊢
  rw [FramedHermitianSpace.gram_standard, mul_one] at h
  simpa [Matrix.star_eq_conjTranspose] using h

/-- At a level `K` with trivial stabilizer at `c`, a rational point `γ` with `γ c k = c` for some
`k ∈ K` is trivial. -/
private theorem eq_one_of_finiteRationalEmbedding_mul_mul_eq
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {c : finiteAdelicUnitaryGroup E (Fin n)}
    (hfree : mackeySubgroup c K (X).finiteRationalPoints = ⊥) {γ : unitaryGroupOf (X).gram}
    {k : K} (h : (X).finiteRationalEmbedding γ * c * k = c) : γ = 1 := by
  have hmem : (X).finiteRationalEmbedding γ ∈ mackeySubgroup c K (X).finiteRationalPoints := by
    rw [mem_mackeySubgroup_iff, FramedHermitianSpace.finiteRationalPoints_def]
    refine ⟨⟨γ, rfl⟩, ?_⟩
    have h' : (X).finiteRationalEmbedding γ * c = c * k⁻¹ := eq_mul_inv_of_mul_eq h
    rw [mul_assoc, h', ← mul_assoc, inv_mul_cancel, one_mul]
    exact inv_mem k.property
  rw [hfree, Subgroup.mem_bot, ← map_one (X).finiteRationalEmbedding] at hmem
  exact (X).finiteRationalEmbedding_injective hmem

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
    exact hball (det_mem_integralAdeles hZ)

omit [NumberField E] [IsCMField E] in
/-- **One tensor factor is short.** If all conjugates of the entries of `Y` and `Z` are at most
`C`, the Weyl evaluation in the frame `ψ(Y)` of an array of roots of unity, scaled by
`ψ(det Z)`, has every conjugate of squared Gram norm at most `(n! Cⁿ)² (n (n C)²)^{|ν|}`. -/
private theorem norm_star_smul_evalVector_dotProduct_gramMatrix_le (ψ : E →+* ℂ)
    (σ : ℂ →+* ℂ) {C : ℝ} {Y Z : GL (Fin n) E} (hY : ∀ (f : E →+* ℂ) a b, ‖f (Y a b)‖ ≤ C)
    (hZ : ∀ (f : E →+* ℂ) a b, ‖f (Z a b)‖ ≤ C) (ν : YoungDiagram) (hν : ν.colLen 0 ≤ n)
    {B : GL (Fin n) ℂ} (hB : B.val = Y.val.map ψ) {d : ℂ} (hd : d = ψ Z.val.det)
    {x : Matrix (Fin n) (Fin n) ℂ} (hx : ∀ a i, IsOfFinOrder (x a i)) :
    ‖star (σ ∘ (d • evalVector ν hν (B.val * x))) ⬝ᵥ
        (gramMatrix ℂ n ν *ᵥ (σ ∘ (d • evalVector ν hν (B.val * x))))‖ ≤
      ((n ! : ℝ) * C ^ n) ^ 2 * ((n : ℝ) * ((n : ℝ) * C) ^ 2) ^ ν.card := by
  refine (norm_star_smul_evalVector_mul_dotProduct_gramMatrix_mulVec_le ν hν B.val x d σ
    (C := C) (fun a i ↦ by simpa [hB] using hY (σ.comp ψ) a i)
    (fun a i ↦ (σ.toMonoidHom.isOfFinOrder (hx a i)).norm_eq_one.le)).trans ?_
  have hd' : ‖σ d‖ ≤ n ! * C ^ n := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)
      (A := Z.val.map (σ.comp ψ)) (x := C) fun a b ↦ hZ (σ.comp ψ) a b
    simpa [hd, RingHom.map_det] using this
  gcongr

variable [DecidableEq (InfinitePlace E)] (Φ : CMType E) (μ : InfinitePlace E → YoungDiagram)
  (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "ρ" => Φ.schurWeightRep n μ e

/-- **Short integral values span at a point.** Let `N ≠ 0` lie in the different of `E` and put
`C = [E : ℚ] n N / 2`. At every finite adelic point `c`, the coordinate vectors of weight `(μ, e)`
with gauge at most `1` at `c` for every `p`-adic embedding of `ℂ`, and with every conjugate of
squared Gram norm at most `B`, span the weight once `B ≥ ∏_τ (n! Cⁿ)² (n (n C)²)^{|μ_τ|}`. -/
theorem span_short_integral_coords_eq_top {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n) {B : ℝ}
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
  let R := {x : Matrix (Fin n) (Fin n) ℂ // ∀ a i, IsOfFinOrder (x a i)}
  let v : ∀ τ, R → BoundedSSYT n (μ τ) → ℂ :=
    fun τ x ↦ (d τ : ℂ) • evalVector (μ τ) (hμ τ) ((F τ).val * x.val)
  -- The tensor products of the vectors `v τ x` span.
  let w : (InfinitePlace E → R) → WeylCoord (fun _ : InfinitePlace E ↦ n) μ :=
    fun t ↦ (WeylCoord.toCoords _ μ).symm fun A ↦ ∏ τ, v τ (t τ) (A τ)
  have hwc (t : InfinitePlace E → R) : (w t).coords = fun A ↦ ∏ τ, v τ (t τ) (A τ) := by
    rw [← WeylCoord.toCoords_apply]
    exact LinearEquiv.apply_symm_apply _ _
  have hw : Submodule.span ℂ (Set.range w) = ⊤ := by
    have hr : Set.range w = (WeylCoord.toCoords _ μ).symm.toLinearMap ''
        Set.range fun t : (InfinitePlace E → R) ↦ fun A : (∀ τ, BoundedSSYT n (μ τ)) ↦
          ∏ τ, v τ (t τ) (A τ) :=
      Set.range_comp _ _
    rw [hr, Submodule.span_image, span_range_prod_coordinates_eq_top v fun τ ↦
      span_range_smul_evalVector_mul_eq_top (μ τ) (hμ τ) (F τ) (d τ), Submodule.map_top,
      LinearEquiv.range]
  refine eq_top_iff.2 (hw ▸ Submodule.span_mono ?_)
  rintro _ ⟨t, rfl⟩
  refine ⟨fun p _ j ↦ ?_, fun σ ↦ ?_⟩
  · -- Each tensor factor of the translate by `c⁻¹` is integral.
    rw [hwc, weylGauge_apply, coe_prodSchurRep_eq_kroneckerPi]
    have hj : j ∘ (fun A : (∀ τ, BoundedSSYT n (μ τ)) ↦ ∏ τ, v τ (t τ) (A τ)) =
        fun A ↦ ∏ τ, (j ∘ v τ (t τ)) (A τ) := by
      funext A
      simp only [Function.comp_apply, map_prod]
    rw [hj, kroneckerPi_mulVec_prod]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun A ↦ ?_
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ ?_
    rw [padicComponents_apply]
    exact Subring.mem_unitClosedBall.1 (schurRep_mulVec_smul_evalVector_mem_unitClosedBall j
      (ψ τ) hYint (hZint τ) (μ τ) (hμ τ) (hF τ) (hd τ) (t τ).property (A τ))
  · -- Each tensor factor has a bounded Gram norm.
    rw [hwc, norm_star_comp_prod_dotProduct_prodGramMatrix_mulVec]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦
      norm_star_smul_evalVector_dotProduct_gramMatrix_le (ψ τ) σ hYle (hZle τ) (μ τ) (hμ τ)
        (hF τ) (hd τ) (t τ).property).trans hB

/-- **Short integral forms span at a free level.** Let the open level `K` have
integral entries and trivial class stabilizers, let `N ≠ 0` lie in the different of `E` and put
`C = [E : ℚ] n N / 2`. The forms of weight `(μ, e)` that are integral at every `p`-adic embedding
of `ℂ` and whose values have every conjugate of squared Gram norm at most `B` span all forms once
`B ≥ ∏_τ (n! Cⁿ)² (n (n C)²)^{|μ_τ|}`. -/
theorem span_short_integralFormsOfLevel_eq_top {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n))))
    [Finite (DoubleCoset.Quotient ((X).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n))) (K : Set (finiteAdelicUnitaryGroup E (Fin n))))]
    (hKint : K ≤ integralOn E (Fin n) Set.univ)
    (hfree : ∀ g, mackeySubgroup g K (X).finiteRationalPoints = ⊥) {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n) {B : ℝ}
    (hB : ∏ τ, (((n ! : ℝ) * (finrank ℚ E * n * N / 2 : ℝ) ^ n) ^ 2 *
      ((n : ℝ) * ((n : ℝ) * (finrank ℚ E * n * N / 2)) ^ 2) ^ (μ τ).card) ≤ B) :
    Submodule.span ℂ {f : (X).algebraicModularFormsOfLevel ρ K 1 |
      (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), f ∈ Φ.integralFormsOfLevel μ e p j K) ∧
      ∀ (σ : ℂ →+* ℂ) g, ‖star (σ ∘ (f.val.val g).coords) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ (σ ∘ (f.val.val g).coords))‖ ≤ B} = ⊤ := by
  classical
  have hfin : Finite (DoubleCoset.Quotient ((X).finiteRationalEmbedding.range :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
      (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) := by
    rwa [← FramedHermitianSpace.finiteRationalPoints_def]
  have hB₀ : 0 ≤ B := (Finset.prod_nonneg fun τ _ ↦ by positivity).trans hB
  let A : finiteAdelicUnitaryGroup E (Fin n) → Set (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
    fun g ↦ {w | (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]),
        weylGauge (N := fun _ ↦ n) j μ e
          (padicComponents p fun τ ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) g
          w.coords ≤ 1) ∧
      ∀ σ : ℂ →+* ℂ, ‖star (σ ∘ w.coords) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ (σ ∘ w.coords))‖ ≤ B}
  have key := (X).span_algebraicModularFormsOfLevel_eq_top_of_span_values ρ hK
    (c := fun q ↦ q.out) (fun q ↦ q.out_eq') ?hstab A ?hzero ?hcov
    (fun q ↦ Φ.span_short_integral_coords_eq_top μ e hN hNd hμ hB q.out)
  · refine eq_top_iff.2 (key ▸ Submodule.span_mono ?_)
    intro f hf
    exact ⟨fun p _ j ↦ (Φ.mem_integralFormsOfLevel μ e p j).2 fun g ↦ (hf g).1 p j,
      fun σ g ↦ (hf g).2 σ⟩
  case hstab =>
    intro q γ k h w
    rw [eq_one_of_finiteRationalEmbedding_mul_mul_eq (hfree _) h, map_one, map_one]
    rfl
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
    · rw [hco, weylGauge_padicComponents_mul p _ _
        (integralOn_antitone (Set.subset_univ _) (hKint k.property)),
        weylGauge_padicComponents_finiteRationalEmbedding_mul]
      exact hw.1 p j
    · rw [hco, coe_prodSchurRep_eq_kroneckerPi,
        star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField e _
          (conjTranspose_mul_self_eq_one γ) σ]
      exact hw.2 σ

end TauCeti.CMType
