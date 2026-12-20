/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.MaxCompact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Product
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Bounds for the kernel sums on adelic unitary groups

Let `V = (J, x)` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`,
with `f` infinite places, and let `φ` be a bounded compactly supported function on the finite
adelic unitary group `G_f`. Write `‖y_∞‖` for the size `∏_w ‖y_w‖` of the archimedean part of
`y ∈ G(s)` (`TauCeti.infiniteAdelicUnitaryGroup.size`), `ht_V` for the height
(`TauCeti.FramedHermitianSpace.height`), and `TauCeti.adelicUnitaryGroup.majorant φ A y` for
`|φ(y_f)| / ‖y_∞‖ ^ A`.

* `TauCeti.FramedHermitianSpace.exists_tsum_majorant_le`: for `A > 4 n²` there is `C` with
  `∑_{γ ∈ U(J)(E)} |φ((g⁻¹ γ x)_f)| / ‖(g⁻¹ γ x)_∞‖ ^ A ≤ C ht_V(x) ^ (4 f n²)` for all
  `g, x ∈ G(s)`, the sum being convergent.
* `TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_le`: if `|k(z)| ‖z‖ ^ B` is bounded
  on `G_∞(s)` with `B > 4 n²`, there is `C'` with
  `∑_{γ ∈ Z} |(k ⊗ φ)(g⁻¹ γ x)| ≤ C' ht_V(x) ^ (4 f n²)` for all `g, x` and every set `Z` of
  rational points, the sum being convergent.

In particular these hold for the exponents `A = 8 n² + 1` and `B > 8 n²`.

The proof compares the sum with an integral. The box `levelBox s δ J` of the points within `δ` of
the identity at every infinite place with finite part in an open subgroup `J` of
`K₀ = G_f ∩ GL_n(Ô)` has disjoint translates `g⁻¹ γ x · levelBox s δ J` for
`δ = (c ht_V(x)²)⁻¹` (`TauCeti.FramedHermitianSpace.exists_levelBox_disjoint`): a rational point
`γ` with `x⁻¹ γ x` integral at the finite places and that close to the identity at infinity fixes a
basis of short vectors of the lattice of `V · x`, so `γ = 1`
(`TauCeti.FramedHermitianSpace.exists_eq_one_of_norm_archMatrixAt_sub_one_le`). The volume of the
box is at least a constant times `δ ^ (4 f n²)`, the majorant of a locally constant `φ` changes by
a bounded factor on it, and it is integrable (`Matrix.unitaryGroupOf.integrable_norm_rpow_neg`, at
each place, for `A > 4 n²`). A bounded compactly supported `φ` is dominated by a multiple of the
indicator of a finite union of cosets of `K₀`.

## Attribution

Ported from `src/Lib/Adelic/TraceFormula/KernelBound.lean` (`New.levelBox`,
`New.Space.exists_eq_one_of_norm_sub_one_le`, `New.Space.exists_levelBox_disjoint`,
`New.Space.majorant`, `New.integrable_majorant`, `New.Space.exists_tsum_majorant_le`) and
`src/Lib/Adelic/TraceFormula/Convergence.lean` (`New.Space.exists_tsum_enorm_kernelTerm_le_height`,
`New.Space.summable_kernelTerm`) of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(Apache 2.0, descended from https://github.com/lsernau/grh-lean). There `G_∞(s)` is a product of
complex unitary groups with its product Haar measure; here the measure is the product Haar measure
transported along `TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`, and the integrality of
`x⁻¹ γ x` enters through a common denominator for `K₀`
(`TauCeti.FramedHermitianSpace.exists_nsmul_mem_lattice_of_mem_lattice_smul`).
-/

public section

noncomputable section

open MeasureTheory Matrix NumberField
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

namespace adelicUnitaryGroup

variable (s) in
/-- The box of the points of `G(s)` whose complex matrix at every infinite place is within `δ` of
the identity, in the operator norm, and whose finite component lies in `J`. -/
def levelBox (δ : ℝ) (J : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    Set (adelicUnitaryGroup E s) :=
  {z | (∀ w : InfinitePlace E, ‖archMatrixAt w z - 1‖ ≤ δ) ∧ finitePart E s z ∈ J}

/-- Membership in `levelBox s δ J`: every complex matrix at an infinite place is within `δ` of the
identity and the finite component lies in `J`. -/
@[simp]
theorem mem_levelBox {δ : ℝ} {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {z : adelicUnitaryGroup E s} :
    z ∈ levelBox s δ J ↔ (∀ w : InfinitePlace E, ‖archMatrixAt w z - 1‖ ≤ δ) ∧
      finitePart E s z ∈ J :=
  Iff.rfl

/-- The majorant `|φ(y_f)| / ‖y_∞‖ ^ A` of a function `φ` on `G_f`, where `‖y_∞‖` is the size of the
archimedean component, the product of its operator norms at the infinite places. -/
def majorant (φ : finiteAdelicUnitaryGroup E ι → ℂ) (A : ℕ) (y : adelicUnitaryGroup E s) : ℝ :=
  ‖φ (finitePart E s y)‖ / infiniteAdelicUnitaryGroup.size (infinitePart E s y) ^ A

/-- Unfolding lemma for `TauCeti.adelicUnitaryGroup.majorant`. -/
theorem majorant_def (φ : finiteAdelicUnitaryGroup E ι → ℂ) (A : ℕ) (y : adelicUnitaryGroup E s) :
    majorant φ A y =
      ‖φ (finitePart E s y)‖ / infiniteAdelicUnitaryGroup.size (infinitePart E s y) ^ A :=
  (rfl)

/-- The majorant is nonnegative. -/
theorem majorant_nonneg (φ : finiteAdelicUnitaryGroup E ι → ℂ) (A : ℕ)
    (y : adelicUnitaryGroup E s) : 0 ≤ majorant φ A y :=
  div_nonneg (norm_nonneg _) (pow_nonneg (infiniteAdelicUnitaryGroup.size_nonneg _) _)

end adelicUnitaryGroup

open adelicUnitaryGroup infiniteAdelicUnitaryGroup

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s)

/-- At an infinite place `w`, the local archimedean coordinates of `γ y` are those of `y` multiplied
by the complex matrix of `V.rationalEmbedding γ` at `w`. -/
theorem archCoordsAt_mulVec (γ : unitaryGroupOf V.gram) (w : InfinitePlace E) (y : ι → E) :
    V.archCoordsAt w (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      WithLp.toLp 2 (archMatrixAt w (V.rationalEmbedding γ) *ᵥ (V.archCoordsAt w y).ofLp) := by
  rw [V.archCoordsAt_eq_archMatrixAt_mulVec (V.rationalEmbedding γ)]
  congr 3
  ext i
  simp only [archCoordsAt_apply, archCoords_smul_rationalEmbedding_mulVec]

/-- If the complex matrix of `V.rationalEmbedding γ` is within `r` of the identity at every infinite
place, then `γ` moves every vector by at most `r` times its length: `‖γ y - y‖ ≤ r ‖y‖`. -/
theorem vectorLength_mulVec_sub_le (γ : unitaryGroupOf V.gram) {r : ℝ}
    (hr : ∀ w : InfinitePlace E, ‖archMatrixAt w (V.rationalEmbedding γ) - 1‖ ≤ r) (y : ι → E) :
    V.vectorLength (((γ : GL ι E) : Matrix ι ι E) *ᵥ y - y) ≤ r * V.vectorLength y := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr (Classical.arbitrary _))
  have h_place (w : InfinitePlace E) :
      ‖V.archCoordsAt w (((γ : GL ι E) : Matrix ι ι E) *ᵥ y - y)‖ ≤ r * ‖V.archCoordsAt w y‖ := by
    have h_eq : V.archCoordsAt w (((γ : GL ι E) : Matrix ι ι E) *ᵥ y - y) =
        WithLp.toLp 2 ((archMatrixAt w (V.rationalEmbedding γ) - 1) *ᵥ
          (V.archCoordsAt w y).ofLp) := by
      rw [archCoordsAt_sub, archCoordsAt_mulVec, sub_mulVec, one_mulVec, WithLp.toLp_sub,
        WithLp.toLp_ofLp]
    rw [h_eq]
    exact (Matrix.l2_opNorm_mulVec _ _).trans (by gcongr; exact hr w)
  refine (pow_le_pow_iff_left₀ (V.vectorLength_nonneg _)
    (mul_nonneg hr0 (V.vectorLength_nonneg y)) two_ne_zero).1 ?_
  rw [mul_pow, vectorLength_sq_eq_sum_norm_archCoordsAt_sq,
    vectorLength_sq_eq_sum_norm_archCoordsAt_sq, Finset.mul_sum]
  gcongr with w
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h_place w) 2

/-- **Rational points close to the identity are trivial.** There is `c ≥ 1` such that a rational
point `γ` is the identity if `x⁻¹ γ x` lies in `K₀ = G_f ∩ GL_n(Ô)` at the finite places and its
complex matrix is within `(c ht_V(x)²)⁻¹` of the identity at every infinite place. -/
theorem exists_eq_one_of_norm_archMatrixAt_sub_one_le :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (x : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram),
      finitePart E s (x⁻¹ * V.rationalEmbedding γ * x) ∈ integralAdelicUnitaryGroup E ι →
      (∀ w : InfinitePlace E,
        ‖archMatrixAt w (x⁻¹ * V.rationalEmbedding γ * x) - 1‖ ≤ (c * V.height x ^ 2)⁻¹) →
      γ = 1 := by
  -- a common denominator `N` for `K₀` and a bound `K ht_V(x)` for a short basis at `x`
  obtain ⟨N, hN0, hN⟩ := exists_nsmul_mem_lattice_of_mem_lattice_smul
    ((isCompact_integralAdelicUnitaryGroup E ι).image (continuous_ofFinite s))
  obtain ⟨K, hK, h_basis⟩ := V.exists_basis_mem_lattice_vectorLength_le_mul_height
  refine ⟨N * K + 1, by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)],
    fun x γ h_int h_close ↦ ?_⟩
  set V' := MulOpposite.op x • V
  set t := x⁻¹ * V.rationalEmbedding γ * x
  have ht : V'.rationalEmbedding γ = t := by
    simpa only [V', t, MulOpposite.unop_op, MulAut.conj_apply, inv_inv] using
      V.rationalEmbedding_smul (MulOpposite.op x) γ
  have h_ht := V.height_pos x
  obtain ⟨b, hb⟩ := h_basis x
  -- `γ` fixes each short basis vector `b j`
  have h_fix (j : ι) : ((γ : GL ι E) : Matrix ι ι E) *ᵥ b j = b j := by
    set z := ((γ : GL ι E) : Matrix ι ι E) *ᵥ b j - b j
    have h_γb : N • (((γ : GL ι E) : Matrix ι ι E) *ᵥ b j) ∈ V'.lattice := by
      refine hN _ ⟨finitePart E s t, h_int, rfl⟩ V' _ ?_
      simpa only [ht, mem_lattice_iff, frame_smul, MulOpposite.unop_op, Prod.snd_mul,
        coe_ofFinite, coe_finitePart] using
        (V'.mulVec_mem_lattice_smul_rationalEmbedding_iff γ).2 (hb j).1
    have h_mem : N • z ∈ V'.lattice := by
      simpa only [z, smul_sub] using V'.lattice.sub_mem h_γb (V'.lattice.toAddSubmonoid.nsmul_mem
        (hb j).1 N)
    have h_len : V'.vectorLength (N • z) < V'.firstMinimum := by
      rw [vectorLength_nsmul, ← inv_height]
      have h_z : V'.vectorLength z ≤ (((N * K + 1) * V.height x ^ 2)⁻¹) * (K * V.height x) :=
        (V'.vectorLength_mulVec_sub_le γ (fun w ↦ ht ▸ h_close w) (b j)).trans
          (by gcongr; exact (hb j).2)
      calc (N : ℝ) * V'.vectorLength z
          ≤ N * ((((N * K + 1) * V.height x ^ 2)⁻¹) * (K * V.height x)) := by gcongr
        _ = N * K / (N * K + 1) * (V.height x)⁻¹ := by field_simp
        _ < (V.height x)⁻¹ := by
          refine mul_lt_of_lt_one_left (inv_pos.2 h_ht) ?_
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
    have h_zero : N • z = 0 := (V'.vectorLength_lt_firstMinimum_iff h_mem).1 h_len
    exact sub_eq_zero.1 ((smul_eq_zero.1 h_zero).resolve_left hN0)
  -- so the matrix of `γ` is the identity
  have h_lin : mulVecLin ((γ : GL ι E) : Matrix ι ι E) = mulVecLin 1 :=
    b.ext fun j ↦ by rw [mulVecLin_apply, h_fix, mulVecLin_one, LinearMap.id_apply]
  exact Subtype.ext (Units.ext (mulVecLin_injective h_lin))

/-- **The translates of a level box are disjoint.** For a subgroup `J` of `K₀ = G_f ∩ GL_n(Ô)`
there is `c ≥ 1` such that, for all `g, x ∈ G(s)`, the translates `g⁻¹ γ x · levelBox s δ J` by
the rational points `γ` are pairwise disjoint, where `δ = (c ht_V(x)²)⁻¹`. -/
theorem exists_levelBox_disjoint {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ integralAdelicUnitaryGroup E ι) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (g x : adelicUnitaryGroup E s) (γ γ' : unitaryGroupOf V.gram),
      ∀ z ∈ levelBox s (c * V.height x ^ 2)⁻¹ J, ∀ z' ∈ levelBox s (c * V.height x ^ 2)⁻¹ J,
      g⁻¹ * V.rationalEmbedding γ * x * z = g⁻¹ * V.rationalEmbedding γ' * x * z' → γ = γ' := by
  -- `γ'⁻¹ γ` is conjugate to `z' z⁻¹`, which is integral and close to the identity
  obtain ⟨c, hc, h_one⟩ := V.exists_eq_one_of_norm_archMatrixAt_sub_one_le
  refine ⟨4 * c, by linarith, fun g x γ γ' z hz z' hz' h_eq ↦ ?_⟩
  rw [mem_levelBox] at hz hz'
  have h_quot : x⁻¹ * V.rationalEmbedding (γ'⁻¹ * γ) * x = z' * z⁻¹ := eq_mul_inv_iff_mul_eq.2 <| by
    simpa [mul_assoc] using congrArg ((g⁻¹ * V.rationalEmbedding γ' * x)⁻¹ * ·) h_eq
  have hδ : (4 * c * V.height x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (V.one_le_height x)))
  refine (inv_mul_eq_one.1 (h_one x (γ'⁻¹ * γ) ?_ fun w ↦ ?_)).symm
  · rw [h_quot, map_mul, map_inv]
    exact hJ (J.mul_mem hz'.2 (J.inv_mem hz.2))
  · -- `z' z⁻¹ - 1 = (z' - z) z⁻¹`, and `‖z⁻¹‖ = ‖z‖ ≤ 1 + δ ≤ 2`
    set δ := (4 * c * V.height x ^ 2)⁻¹
    have h_inv : ‖archMatrixAt w z⁻¹‖ ≤ 2 := by
      rw [archMatrixAt_eq_coe_proj_infinitePart, map_inv, map_inv, Subgroup.coe_inv,
        norm_val_inv_of_mem_unitaryGroupOf (diagonal_intCast_units_mem_unitary s)
          (proj s w (infinitePart E s z)).property, ← archMatrixAt_eq_coe_proj_infinitePart]
      calc ‖archMatrixAt w z‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖archMatrixAt w z - 1‖ :=
            norm_le_norm_add_norm_sub' _ _
        _ ≤ 1 + 1 := add_le_add (Matrix.l2_opNorm_one_le) ((hz.1 w).trans hδ)
        _ = 2 := one_add_one_eq_two
    have h_factor : archMatrixAt w (z' * z⁻¹) - 1 =
        ((archMatrixAt w z' - 1) - (archMatrixAt w z - 1)) * archMatrixAt w z⁻¹ := by
      rw [sub_sub_sub_cancel_right, sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one,
        map_mul]
    rw [h_quot, h_factor]
    calc _ ≤ (δ + δ) * 2 := norm_mul_le_of_le (norm_sub_le_of_le (hz'.1 w) (hz.1 w)) h_inv
      _ = (c * V.height x ^ 2)⁻¹ := by simp only [δ]; field_simp; ring

/-! ### Counting rational points against an integral -/

section Measure

/-- `U(diag s)(ℂ)` is locally compact, as a closed subgroup of `GL_n(ℂ)`. -/
instance instLocallyCompactSpaceUnitaryGroupOfDiagonal :
    LocallyCompactSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
  (unitaryGroupOf.isClosedEmbedding_val (isUnit_diagonal_intCast_units s)).locallyCompactSpace

variable (E s) in
/-- The Haar measure on `G_∞(s)` that is the product of Haar measures of `U(diag s)(ℂ)` over the
infinite places, transported along `placeEquiv`. -/
private def placeHaar : Measure (infiniteAdelicUnitaryGroup E s) :=
  (Measure.pi fun _ : InfinitePlace E ↦
    (Measure.haar : Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))))).map
    (placeEquiv E s).symm

private instance : (placeHaar E s).IsHaarMeasure :=
  have := Measure.pi.isHaarMeasure fun _ : InfinitePlace E ↦
    (Measure.haar : Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))))
  (placeEquiv E s).symm.isHaarMeasure_map _

omit [DecidableEq ι] in
/-- The real dimension of `M_n(ℂ)` is `2 n²`. -/
private theorem finrank_matrix_complex :
    Module.finrank ℝ (Matrix ι ι ℂ) = 2 * Fintype.card ι ^ 2 := by
  rw [Module.finrank_matrix, Complex.finrank_real_complex]
  ring

/-- The inverse powers `‖z‖ ^ (-A)` of the size are integrable on `G_∞(s)` for `A > 4 n²`. -/
private theorem integrable_inv_size_pow {A : ℕ}
    (hA : 4 * Fintype.card ι ^ 2 < A) :
    Integrable (fun z ↦ (size z ^ A)⁻¹) (placeHaar E s) := by
  -- `placeHaar` is the image of the product measure under the measurable equivalence underlying
  -- `(placeEquiv E s).symm`, whose coercion is that of `(placeEquiv E s).symm`
  refine (integrable_map_equiv (placeEquiv E s).symm.toHomeomorph.toMeasurableEquiv _).2 ?_
  have h_place : Integrable (fun u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) ↦
      (‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ A)⁻¹) Measure.haar := by
    have h := unitaryGroupOf.integrable_norm_rpow_neg (Measure.haar)
      (diagonal_intCast_units_mem_unitary s) (A := A)
      (by rw [finrank_matrix_complex]; exact_mod_cast (by omega : 2 * (2 * _) < A))
    simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] using h
  refine (Integrable.fintype_prod
    (f := fun _ (u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) ↦
      (‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ A)⁻¹)
    fun _ ↦ h_place).congr (.of_forall fun p ↦ ?_)
  simp [size_def, Finset.prod_pow, Finset.prod_inv_distrib]

/-- For `D ≥ 1`, the ball of radius `D⁻¹` about `1` in `U(diag s)(ℂ)` has Haar measure at least a
fixed positive constant times `(9 D) ^ (-2 n²)`. -/
private theorem exists_le_mul_haar_ball :
    ∃ v : ℝ≥0∞, v ≠ 0 ∧ ∀ D : ℝ, 1 ≤ D →
      v ≤ ENNReal.ofReal ((9 * D) ^ (2 * Fintype.card ι ^ 2)) *
        (Measure.haar : Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))))
          {u | ‖((u : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ D⁻¹} := by
  set U := unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))
  set j : U →* GL ι ℂ := U.subtype
  set T : Set U := {u | ‖(((1 * j u : GL ι ℂ)) : Matrix ι ι ℂ)‖ ≤ 2 ∧
    ‖(((1 * j u)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤ 2}
  refine ⟨Measure.haar T, ?_, fun D hD ↦ ?_⟩
  · -- `T` contains the open neighbourhood of `1` where both norms are less than `2`
    have h_cont : Continuous fun u : U ↦ ((u : GL ι ℂ) : Matrix ι ι ℂ) :=
      Units.continuous_val.comp continuous_subtypeVal
    have h_cont' : Continuous fun u : U ↦ (((u : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) :=
      Units.continuous_val.comp (continuous_subtypeVal.comp continuous_inv)
    have h_open : IsOpen {u : U | ‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ < 2 ∧
        ‖(((u : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)‖ < 2} :=
      (isOpen_lt h_cont.norm continuous_const).inter (isOpen_lt h_cont'.norm continuous_const)
    have h_one : (1 : U) ∈ {u : U | ‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ < 2 ∧
        ‖(((u : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)‖ < 2} := by
      simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, inv_one, Units.val_one]
      exact ⟨l2_opNorm_one_le.trans_lt one_lt_two, l2_opNorm_one_le.trans_lt one_lt_two⟩
    refine fun h ↦ h_open.measure_ne_zero Measure.haar ⟨1, h_one⟩ (measure_mono_null ?_ h)
    exact fun u hu ↦ by simpa [T, j] using And.imp le_of_lt le_of_lt hu
  · have h := measure_setOf_norm_le_and_norm_inv_le_le (Measure.haar : Measure U) j 1
      (R := 2) (R' := 2) (inv_pos.2 (zero_lt_one.trans_le hD))
    rw [finrank_matrix_complex] at h
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) ?_ _)) _)
    rw [div_inv_eq_mul]
    linarith

/-- The box `levelBox s δ J` is measurable for an open subgroup `J`. -/
private theorem measurableSet_levelBox (δ : ℝ) {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : IsOpen (J : Set (finiteAdelicUnitaryGroup E ι))) :
    MeasurableSet (levelBox s δ J) := by
  have h_cont (w : InfinitePlace E) :
      Continuous fun z : adelicUnitaryGroup E s ↦ ‖archMatrixAt w z - 1‖ := by
    simp_rw [archMatrixAt_eq_coe_proj_infinitePart]
    exact ((Units.continuous_val.comp (continuous_subtypeVal.comp
      ((continuous_proj w).comp (continuous_infinitePart s)))).sub continuous_const).norm
  exact (isClosed_le (continuous_pi h_cont) continuous_const).measurableSet.inter
    (hJ.measurableSet.preimage (continuous_finitePart s).measurable)

/-- For an open subgroup `J` of `G_f` there is `v ≠ 0` such that, for `D ≥ 1`, the box
`levelBox s D⁻¹ J` has measure at least `v (9 D) ^ (-2 n² f)`. -/
private theorem exists_le_mul_measure_levelBox
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : IsOpen (J : Set (finiteAdelicUnitaryGroup E ι))) :
    ∃ v : ℝ≥0∞, v ≠ 0 ∧ ∀ D : ℝ, 1 ≤ D →
      v ≤ ENNReal.ofReal ((9 * D) ^ (2 * Fintype.card ι ^ 2 * Fintype.card (InfinitePlace E))) *
        prodHaar E s (placeHaar E s) (levelBox s D⁻¹ J) := by
  obtain ⟨v, hv, h_ball⟩ := exists_le_mul_haar_ball (s := s)
  refine ⟨v ^ Fintype.card (InfinitePlace E) * finiteAdelicUnitaryGroup.haar E ι J,
    mul_ne_zero (pow_ne_zero _ hv) (hJ.measure_ne_zero _ ⟨1, J.one_mem⟩), fun D hD ↦ ?_⟩
  set B := {u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) |
    ‖((u : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ D⁻¹}
  -- the box is `(∏_w B) × J` in `G_∞(s) × G_f`
  have h_box : prodHaar E s (placeHaar E s) (levelBox s D⁻¹ J) =
      Measure.haar B ^ Fintype.card (InfinitePlace E) * finiteAdelicUnitaryGroup.haar E ι J := by
    have h_pre : (prodEquiv E s).symm ⁻¹' levelBox s D⁻¹ J =
        (placeEquiv E s ⁻¹' Set.univ.pi fun _ ↦ B) ×ˢ (J : Set (finiteAdelicUnitaryGroup E ι)) := by
      ext ⟨z, u⟩
      simp [levelBox, archMatrixAt_eq_coe_proj_infinitePart, B]
    have h_pi : placeHaar E s (placeEquiv E s ⁻¹' Set.univ.pi fun _ ↦ B) =
        Measure.haar B ^ Fintype.card (InfinitePlace E) := by
      have hB : MeasurableSet B :=
        (isClosed_le ((Units.continuous_val.comp continuous_subtypeVal).sub
          continuous_const).norm continuous_const).measurableSet
      rw [placeHaar, Measure.map_apply (map_continuous (placeEquiv E s).symm).measurable
        ((MeasurableSet.univ_pi fun _ ↦ hB).preimage (map_continuous (placeEquiv E s)).measurable)]
      simp only [Set.preimage_preimage, ContinuousMulEquiv.apply_symm_apply, Set.preimage_id']
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
    rw [prodHaar_def, Measure.map_apply (map_continuous (prodEquiv E s).symm).measurable
      (measurableSet_levelBox _ hJ), h_pre]
    rw [Measure.prod_prod, h_pi]
  rw [h_box, ENNReal.ofReal_pow (by positivity), pow_mul, ← mul_assoc, ← mul_pow]
  gcongr
  rw [← ENNReal.ofReal_pow (by positivity)]
  exact h_ball D hD

/-- If `φ` is invariant on the right under `J`, then the majorant at `y` is at most `(2 ^ f) ^ A`
times the majorant at `y z`, for `z` in the box `levelBox s δ J` with `δ ≤ 1`. -/
private theorem majorant_le_mul_majorant_mul [Nonempty ι] {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} (hJ : J ≤ rightTranslationStabilizer φ) (A : ℕ)
    {δ : ℝ} (hδ : δ ≤ 1) (y : adelicUnitaryGroup E s) {z : adelicUnitaryGroup E s}
    (hz : z ∈ levelBox s δ J) :
    majorant φ A y ≤ (2 ^ Fintype.card (InfinitePlace E)) ^ A * majorant φ A (y * z) := by
  have hφ : φ (finitePart E s (y * z)) = φ (finitePart E s y) := by
    rw [map_mul]
    exact mem_rightTranslationStabilizer.1 (hJ hz.2) _
  -- the size of `z_∞` is at most `2 ^ f`, as each factor is at most `‖1‖ + δ ≤ 2`
  have h_size_z : size (infinitePart E s z) ≤ 2 ^ Fintype.card (InfinitePlace E) := by
    rw [size_def, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_
    rw [← archMatrixAt_eq_coe_proj_infinitePart]
    calc ‖archMatrixAt w z‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖archMatrixAt w z - 1‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ 1 + 1 := add_le_add l2_opNorm_one_le ((hz.1 w).trans hδ)
      _ = 2 := one_add_one_eq_two
  have h_size : size (infinitePart E s (y * z)) ≤
      2 ^ Fintype.card (InfinitePlace E) * size (infinitePart E s y) := by
    rw [map_mul, mul_comm (2 ^ _)]
    exact (size_mul_le _ _).trans (mul_le_mul_of_nonneg_left h_size_z (size_nonneg _))
  -- the size is at least one, so its powers are positive
  have := zero_lt_one.trans_le (one_le_size (infinitePart E s (y * z)))
  rw [majorant_def, majorant_def, hφ]
  calc ‖φ (finitePart E s y)‖ / size (infinitePart E s y) ^ A
      = (2 ^ Fintype.card (InfinitePlace E)) ^ A * ‖φ (finitePart E s y)‖ /
          ((2 ^ Fintype.card (InfinitePlace E)) ^ A * size (infinitePart E s y) ^ A) :=
        (mul_div_mul_left _ _ (by positivity)).symm
    _ ≤ (2 ^ Fintype.card (InfinitePlace E)) ^ A * ‖φ (finitePart E s y)‖ /
          size (infinitePart E s (y * z)) ^ A := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (size_nonneg _) h_size A
    _ = _ := mul_div_assoc _ _ _

/-- The bound for the sum of the majorant, as an extended real, when `ι` is nonempty. -/
private theorem exists_tsum_ofReal_le [Nonempty ι] {A : ℕ} (hA : 4 * Fintype.card ι ^ 2 < A)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : IsLocallyConstant φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g x : adelicUnitaryGroup E s,
      ∑' γ : unitaryGroupOf V.gram,
        ENNReal.ofReal (majorant φ A (g⁻¹ * V.rationalEmbedding γ * x)) ≤
        ENNReal.ofReal
          (C * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2)) := by
  set d := 2 * Fintype.card ι ^ 2 * Fintype.card (InfinitePlace E)
  -- an open subgroup of `K₀` fixing `φ` on the right
  set J := rightTranslationStabilizer φ ⊓ integralAdelicUnitaryGroup E ι
  have hJ_open : IsOpen (J : Set (finiteAdelicUnitaryGroup E ι)) :=
    (isOpen_rightTranslationStabilizer_of_hasCompactSupport hφ hφc).inter
      (isOpen_integralAdelicUnitaryGroup E ι)
  obtain ⟨c, hc, h_disjoint⟩ := V.exists_levelBox_disjoint (J := J) inf_le_right
  obtain ⟨v, hv, h_volume⟩ := exists_le_mul_measure_levelBox (s := s) hJ_open
  set μ := prodHaar E s (placeHaar E s)
  set F : adelicUnitaryGroup E s → ℝ := majorant φ A
  have h_int : Integrable F μ := by
    rw [integrable_prodHaar_iff]
    have hφ_int : Integrable φ (finiteAdelicUnitaryGroup.haar E ι) :=
      hφ.continuous.integrable_of_hasCompactSupport hφc
    refine ((integrable_inv_size_pow (E := E) (s := s) (A := A) hA).mul_prod
      hφ_int.norm).congr (.of_forall fun p ↦ ?_)
    simp [F, majorant_def, div_eq_inv_mul]
  set bound := ENNReal.ofReal ((2 ^ Fintype.card (InfinitePlace E)) ^ A) *
    ∫⁻ y, ENNReal.ofReal (F y) ∂μ
  have h_bound : bound ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_int.lintegral_lt_top.ne
  refine ⟨(9 * c) ^ d * (bound / v).toReal, by positivity, fun g x ↦ ?_⟩
  have hD : 1 ≤ c * V.height x ^ 2 :=
    one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (V.one_le_height x))
  set S := ∑' γ : unitaryGroupOf V.gram, ENNReal.ofReal (F (g⁻¹ * V.rationalEmbedding γ * x))
  set cover := (9 * (c * V.height x ^ 2)) ^ d
  -- compare the sum, times the volume of the box of radius `(c ht_V(x)²)⁻¹`, with the integral
  have h_sum : S * μ (levelBox s (c * V.height x ^ 2)⁻¹ J) ≤ bound :=
    tsum_mul_measure_le_lintegral μ (measurableSet_levelBox _ hJ_open) (h_disjoint g x)
      (f := fun y ↦ ENNReal.ofReal (F y)) ENNReal.ofReal_ne_top fun y z hz ↦ by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (majorant_le_mul_majorant_mul inf_le_left A (inv_le_one_of_one_le₀ hD) y hz)
  have h_le : S * v ≤ ENNReal.ofReal cover * bound :=
    calc S * v ≤ S * (ENNReal.ofReal cover * μ (levelBox s (c * V.height x ^ 2)⁻¹ J)) := by
          gcongr
          exact h_volume _ hD
      _ = ENNReal.ofReal cover * (S * μ (levelBox s (c * V.height x ^ 2)⁻¹ J)) :=
          mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal cover * bound := by gcongr
  calc S ≤ ENNReal.ofReal cover * bound / v :=
        (ENNReal.le_div_iff_mul_le (.inl hv) (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          h_bound))).2 h_le
    _ = ENNReal.ofReal (cover * (bound / v).toReal) := by
        rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal (ENNReal.div_ne_top h_bound hv)]
    _ = _ := by
        congr 1
        simp only [cover, d]
        ring

/-- In dimension zero the rational points form a single point. -/
private theorem subsingleton_unitaryGroupOf [IsEmpty ι] :
    Subsingleton (unitaryGroupOf V.gram) :=
  ⟨fun _ _ ↦ Subtype.ext (Units.ext (Matrix.ext fun i ↦ isEmptyElim i))⟩

/-- In dimension zero the adelic unitary group is trivial. -/
private theorem subsingleton_adelicUnitaryGroup [IsEmpty ι] :
    Subsingleton (adelicUnitaryGroup E s) :=
  ⟨fun _ _ ↦ Subtype.ext (Prod.ext (Units.ext (Matrix.ext fun i ↦ isEmptyElim i))
    (Units.ext (Matrix.ext fun i ↦ isEmptyElim i)))⟩

/-- In dimension zero a family indexed by the rational points has the single term of `γ = 1`, so
it is summable with sum at most that term times any power of the height. -/
private theorem summable_and_tsum_le_of_isEmpty [IsEmpty ι] {F : unitaryGroupOf V.gram → ℝ}
    (hF : 0 ≤ F 1) (x : adelicUnitaryGroup E s) (m : ℕ) :
    Summable F ∧ ∑' γ, F γ ≤ F 1 * V.height x ^ m := by
  have := V.subsingleton_unitaryGroupOf
  refine ⟨.of_finite, ?_⟩
  rw [tsum_eq_single 1 fun γ hγ ↦ (hγ (Subsingleton.elim γ 1)).elim]
  exact le_mul_of_one_le_right hF (one_le_pow₀ (V.one_le_height x))

/-- A bounded compactly supported function `φ` on `G_f` is dominated by a multiple of a locally
constant compactly supported function `ψ`, the indicator of a finite union of cosets of `K₀`: the
majorants satisfy `majorant φ A y ≤ M * majorant ψ A y`. -/
private theorem exists_majorant_le_mul_majorant {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφc : HasCompactSupport φ) (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ ψ : finiteAdelicUnitaryGroup E ι → ℂ, IsLocallyConstant ψ ∧ HasCompactSupport ψ ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (A : ℕ) (y : adelicUnitaryGroup E s),
        majorant φ A y ≤ M * majorant ψ A y := by
  obtain ⟨M, hM⟩ := hφb
  -- a compact open set `K`, a finite union of cosets of `K₀`, containing the support of `φ`
  have hK₀ := isOpen_integralAdelicUnitaryGroup E ι
  obtain ⟨t, ht⟩ := hφc.isCompact.elim_finite_subcover
    (fun u : finiteAdelicUnitaryGroup E ι ↦ u • (integralAdelicUnitaryGroup E ι : Set _))
    (fun u ↦ hK₀.smul u) fun u _ ↦
      Set.mem_iUnion.2 ⟨u, Set.mem_smul_set.2 ⟨1, one_mem _, mul_one u⟩⟩
  set K := ⋃ u ∈ t, u • (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι))
  have hK_compact : IsCompact K :=
    t.isCompact_biUnion fun u _ ↦ (isCompact_integralAdelicUnitaryGroup E ι).smul u
  have hK : IsClopen K := ⟨hK_compact.isClosed, isOpen_biUnion fun u _ ↦ hK₀.smul u⟩
  set ψ :=
    LocallyConstant.indicator (LocallyConstant.const (finiteAdelicUnitaryGroup E ι) (1 : ℂ)) hK
  refine ⟨ψ, ψ.isLocallyConstant, HasCompactSupport.intro hK_compact fun u hu ↦ by simp [ψ, hu],
    max M 0, le_max_right _ _, fun A y ↦ ?_⟩
  rw [majorant_def, majorant_def, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (size_nonneg _) _)
  by_cases hy : finitePart E s y ∈ K
  · rw [show ψ (finitePart E s y) = 1 by simp [ψ, hy], norm_one, mul_one]
    exact (hM _).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ht h), norm_zero]
    positivity

/-- The bound for the sum of the majorant of a locally constant compactly supported function,
when `ι` is nonempty. -/
private theorem exists_tsum_majorant_le_of_isLocallyConstant [Nonempty ι] {A : ℕ}
    (hA : 4 * Fintype.card ι ^ 2 < A) {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (hφ : IsLocallyConstant φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g x : adelicUnitaryGroup E s,
      Summable (fun γ : unitaryGroupOf V.gram ↦
        majorant φ A (g⁻¹ * V.rationalEmbedding γ * x)) ∧
      ∑' γ : unitaryGroupOf V.gram,
          majorant φ A (g⁻¹ * V.rationalEmbedding γ * x) ≤
        C * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  obtain ⟨C, hC, h_le⟩ := V.exists_tsum_ofReal_le hA hφ hφc
  refine ⟨C, hC, fun g x ↦ ?_⟩
  have h_nonneg (γ : unitaryGroupOf V.gram) :
      0 ≤ majorant φ A (g⁻¹ * V.rationalEmbedding γ * x) :=
    majorant_nonneg _ _ _
  have h_summable : Summable fun γ : unitaryGroupOf V.gram ↦
      majorant φ A (g⁻¹ * V.rationalEmbedding γ * x) := by
    simpa only [ENNReal.toReal_ofReal (h_nonneg _)] using
      ENNReal.summable_toReal ((h_le g x).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨h_summable, (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC (pow_nonneg (V.height_pos x).le _))).1 ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg h_nonneg h_summable]
  exact h_le g x

/-- **The kernel sum of a majorant is bounded by a power of the height.** Let `φ` be a bounded
compactly supported function on `G_f` and `A > 4 n²`. There is `C ≥ 0` such that for all
`g, x ∈ G(s)` the sum over the rational points `γ` of the majorant
`|φ((g⁻¹ γ x)_f)| / ‖(g⁻¹ γ x)_∞‖ ^ A`, with `‖y_∞‖` the product of the operator norms at the
infinite places, converges and is at most `C ht_V(x) ^ (4 f n²)`, where `f` is the number of
infinite places. -/
theorem exists_tsum_majorant_le {A : ℕ} (hA : 4 * Fintype.card ι ^ 2 < A)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g x : adelicUnitaryGroup E s,
      Summable (fun γ : unitaryGroupOf V.gram ↦
        majorant φ A (g⁻¹ * V.rationalEmbedding γ * x)) ∧
      ∑' γ : unitaryGroupOf V.gram,
          majorant φ A (g⁻¹ * V.rationalEmbedding γ * x) ≤
        C * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- the only term is that of `γ = 1` at the identity
    have := subsingleton_adelicUnitaryGroup (E := E) (s := s)
    refine ⟨majorant φ A (1 : adelicUnitaryGroup E s), majorant_nonneg _ _ _, fun g x ↦ ?_⟩
    simpa only [Subsingleton.elim (g⁻¹ * V.rationalEmbedding 1 * x) 1] using
      V.summable_and_tsum_le_of_isEmpty
        (F := fun γ ↦ majorant φ A (g⁻¹ * V.rationalEmbedding γ * x)) (majorant_nonneg _ _ _) x _
  obtain ⟨ψ, hψ, hψc, M, hM, h_maj⟩ := exists_majorant_le_mul_majorant (s := s) hφc hφb
  obtain ⟨C, hC, h_sum⟩ := V.exists_tsum_majorant_le_of_isLocallyConstant hA hψ hψc
  refine ⟨M * C, mul_nonneg hM hC, fun g x ↦ ?_⟩
  obtain ⟨h_summable, h_le⟩ := h_sum g x
  have h_summable' := h_summable.mul_left M
  refine ⟨.of_nonneg_of_le (fun _ ↦ majorant_nonneg _ _ _) (fun γ ↦ h_maj A _) h_summable', ?_⟩
  calc _ ≤ ∑' γ : unitaryGroupOf V.gram, M * majorant ψ A (g⁻¹ * V.rationalEmbedding γ * x) :=
        (Summable.of_nonneg_of_le (fun _ ↦ majorant_nonneg _ _ _) (fun γ ↦ h_maj A _)
          h_summable').tsum_le_tsum (fun γ ↦ h_maj A _) h_summable'
    _ = M * ∑' γ : unitaryGroupOf V.gram, majorant ψ A (g⁻¹ * V.rationalEmbedding γ * x) :=
        tsum_mul_left
    _ ≤ M * (C * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2)) :=
        mul_le_mul_of_nonneg_left h_le hM
    _ = _ := (mul_assoc _ _ _).symm

/-- **The kernel sums are bounded by a power of the height.** Let `k` be a function on `G_∞(s)`
with `|k(z)| ‖z‖ ^ B` bounded, where `‖z‖` is the product of the operator norms at the infinite
places and `B > 4 n²`, and let `φ` be a bounded compactly supported function on `G_f`.
There is `C' ≥ 0` such that for every set `Z` of rational points and all `g, x ∈ G(s)` the sum of
`|(k ⊗ φ)(g⁻¹ γ x)|` over `γ ∈ Z` converges and is at most `C' ht_V(x) ^ (4 f n²)`, where `f` is
the number of infinite places. -/
theorem exists_tsum_norm_kernelTerm_le {B : ℕ} (hB : 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s),
      Summable (fun γ ↦ ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖) ∧
      ∑' γ, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ ≤
        C' * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  have h_ind (Z : Set (unitaryGroupOf V.gram)) (γ : unitaryGroupOf V.gram) :
      ‖(Z.indicator 1 γ : ℂ)‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ γ).trans_eq (by simp)
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- the only term is that of `γ = 1` at the identity
    have := subsingleton_adelicUnitaryGroup (E := E) (s := s)
    refine ⟨‖k (infinitePart E s 1)‖ * ‖φ (finitePart E s 1)‖, by positivity, fun Z g x ↦ ?_⟩
    obtain ⟨h_summable, h_le⟩ := V.summable_and_tsum_le_of_isEmpty
      (F := fun γ ↦ ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖) (norm_nonneg _) x
      (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2)
    refine ⟨h_summable, h_le.trans (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (V.height_pos x).le _))⟩
    rw [kernelTerm_def, Subsingleton.elim (g⁻¹ * V.rationalEmbedding 1 * x) 1, norm_mul, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (h_ind Z 1)
  obtain ⟨C, hC⟩ := hk
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg (size_nonneg _) _)).trans (hC 1)
  obtain ⟨D, hD, h_sum⟩ := V.exists_tsum_majorant_le hB hφc hφb
  refine ⟨C * D, mul_nonneg hC0 hD, fun Z g x ↦ ?_⟩
  set y : unitaryGroupOf V.gram → adelicUnitaryGroup E s := fun γ ↦
    g⁻¹ * V.rationalEmbedding γ * x
  -- each term is at most `C` times the majorant of exponent `B`
  have h_term (γ : unitaryGroupOf V.gram) : ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ ≤
      C * majorant φ B (y γ) := by
    -- the size is at least one, so its powers are positive
    have := one_le_size (infinitePart E s (y γ))
    have h_k : ‖k (infinitePart E s (y γ))‖ ≤ C / size (infinitePart E s (y γ)) ^ B :=
      (le_div_iff₀ (by positivity)).2 (hC _)
    rw [kernelTerm_def, norm_mul, norm_mul]
    calc _ ≤ ‖k (infinitePart E s (y γ))‖ * ‖φ (finitePart E s (y γ))‖ :=
          mul_le_of_le_one_left (by positivity) (h_ind Z γ)
      _ ≤ C / size (infinitePart E s (y γ)) ^ B *
            ‖φ (finitePart E s (y γ))‖ :=
          mul_le_mul_of_nonneg_right h_k (norm_nonneg _)
      _ = _ := by rw [majorant_def]; ring
  obtain ⟨h_summable, h_le⟩ := h_sum g x
  have h_summable' := h_summable.mul_left C
  refine ⟨.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term h_summable', ?_⟩
  calc ∑' γ, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖
      ≤ ∑' γ, C * majorant φ B (y γ) :=
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term h_summable').tsum_le_tsum
          h_term h_summable'
    _ = C * ∑' γ, majorant φ B (y γ) := tsum_mul_left
    _ ≤ C * (D * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2)) :=
        mul_le_mul_of_nonneg_left h_le hC0
    _ = _ := (mul_assoc _ _ _).symm

end Measure

end FramedHermitianSpace

end TauCeti
