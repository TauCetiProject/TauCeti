/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.MaxCompact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Product
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Bounds for the kernel sums on adelic unitary groups

Let `V = (J, x)` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`,
with `f` infinite places, and let `φ` be a bounded compactly supported function on the finite
adelic unitary group `G_f`. Write `‖y_∞‖` for the size `∏_w ‖y_w‖` of the archimedean part of
`y ∈ G(s)` (`TauCeti.infiniteAdelicUnitaryGroup.size`), `ht_V` for the height
(`TauCeti.FramedHermitianSpace.height`), and `TauCeti.adelicUnitaryGroup.majorant φ A y` for
`|φ(y_f)| / ‖y_∞‖ ^ A`.

* `TauCeti.adelicUnitaryGroup.isCompact_levelBox`: the box `levelBox s δ J` is compact for compact
  `J`.

* `TauCeti.FramedHermitianSpace.exists_tsum_majorant_le`: for `A > 4 n²` there is `C` with
  `∑_{γ ∈ U(J)(E)} |φ((g⁻¹ γ x)_f)| / ‖(g⁻¹ γ x)_∞‖ ^ A ≤ C ht_V(x) ^ (4 f n²)` for all
  `g, x ∈ G(s)`, the sum being convergent.
* `TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_le`: if `|k(z)| ‖z‖ ^ B` is bounded
  on `G_∞(s)` with `B > 4 n²`, there is `C'` with
  `∑_{γ ∈ Z} |(k ⊗ φ)(g⁻¹ γ x)| ≤ C' ht_V(x) ^ (4 f n²)` for all `g, x` and every set `Z` of
  rational points, the sum being convergent.
* `TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_le_mul_pow`: if `|k(z)| ‖z‖ ^ B` is
  bounded on `G_∞(s)` with `B ≥ A + j` and `A > 4 n²`, there is `C` such that, for `ρ ≥ 0`, if
  `ρ ‖(g⁻¹ γ x)_∞‖ ≥ 1` for all `γ ∈ Z` with `φ((g⁻¹ γ x)_f) ≠ 0`, then
  `∑_{γ ∈ Z} |(k ⊗ φ)(g⁻¹ γ x)| ≤ C ρ ^ j ht_V(x) ^ (4 f n²)`, the sum being convergent.

In particular the first two bounds hold for the exponents `A = 8 n² + 1` and `B > 8 n²`.

The proof compares the sum with an integral. The box `levelBox s δ J` of the points within `δ` of
the identity at every infinite place with finite part in an open subgroup `J` of
`K₀ = G_f ∩ GL_n(Ô)` has disjoint translates `g⁻¹ γ x · levelBox s δ J` for
`δ = (c ht_V(x)²)⁻¹` (`TauCeti.FramedHermitianSpace.exists_levelBox_disjoint`): a rational point
`γ` with `x⁻¹ γ x` integral at the finite places and that close to the identity at infinity fixes a
basis of short vectors of the lattice of `V · x`, so `γ = 1`
(`TauCeti.FramedHermitianSpace.exists_eq_one_of_norm_archMatrixAt_sub_one_le`). The volume of the
box is at least a constant times `δ ^ (2 f n²)`, that is `ht_V(x) ^ (-4 f n²)`
(`Matrix.unitaryGroupOf.exists_le_mul_measure_setOf_norm_sub_one_le`, at each place). The
majorant of a locally constant `φ` changes by a bounded factor on the box, and it is integrable
(`TauCeti.infiniteAdelicUnitaryGroup.integrable_inv_size_pow`, for `A > 4 n²`). A bounded
compactly supported `φ` is dominated by a multiple of the indicator of a finite union of cosets of
`K₀`.

## Attribution

Ported from `src/Lib/Adelic/TraceFormula/KernelBound.lean` (`New.levelBox`,
`New.Space.exists_eq_one_of_norm_sub_one_le`, `New.Space.exists_levelBox_disjoint`,
`New.Space.majorant`, `New.integrable_majorant`, `New.Space.exists_tsum_majorant_le`) and
`src/Lib/Adelic/TraceFormula/Convergence.lean` (`New.Space.exists_tsum_enorm_kernelTerm_le_height`,
`New.Space.exists_tsum_enorm_kernelTerm_le`, `New.Space.summable_kernelTerm`) of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There `G_∞(s)` is a product of
complex unitary groups with its product Haar measure; here the measure on `G_∞(s)` is that product
Haar measure transported along `TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`
(`TauCeti.infiniteAdelicUnitaryGroup.placeHaar`), and the integrality of
`x⁻¹ γ x` enters through a common denominator for `K₀`
(`TauCeti.FramedHermitianSpace.exists_nsmul_mulVec_mem_lattice_smul`).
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

variable (s) in
/-- The box `levelBox s δ J` is measurable for an open subgroup `J`, for any σ-algebra on `G(s)`
containing the open sets. -/
theorem measurableSet_levelBox [MeasurableSpace (adelicUnitaryGroup E s)]
    [OpensMeasurableSpace (adelicUnitaryGroup E s)] (δ : ℝ)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : IsOpen (J : Set (finiteAdelicUnitaryGroup E ι))) :
    MeasurableSet (levelBox s δ J) := by
  have h_cont (w : InfinitePlace E) :
      Continuous fun z : adelicUnitaryGroup E s ↦ ‖archMatrixAt w z - 1‖ := by
    simp_rw [archMatrixAt_eq_coe_proj_infinitePart]
    exact ((Units.continuous_val.comp (continuous_subtypeVal.comp
      ((infiniteAdelicUnitaryGroup.continuous_proj w).comp (continuous_infinitePart s)))).sub
      continuous_const).norm
  exact (isClosed_le (continuous_pi h_cont) continuous_const).measurableSet.inter
    (hJ.preimage (continuous_finitePart s)).measurableSet

/-- For a compact subgroup `J` of `G_f`, the box `levelBox s δ J` is compact. -/
theorem isCompact_levelBox (δ : ℝ) {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : IsCompact (J : Set (finiteAdelicUnitaryGroup E ι))) : IsCompact (levelBox s δ J) := by
  let e := (adelicUnitaryGroup.prodEquiv E s).toHomeomorph.trans
    ((infiniteAdelicUnitaryGroup.placeEquiv E s).toHomeomorph.prodCongr (Homeomorph.refl _))
  have hset : levelBox s δ J = e ⁻¹' ((Set.univ.pi fun _ ↦
      {u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) |
        ‖((u : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ δ}) ×ˢ (J : Set (finiteAdelicUnitaryGroup E ι))) := by
    ext k
    simp [e, mem_levelBox, archMatrixAt_eq_coe_proj_infinitePart]
  rw [hset, e.isCompact_preimage]
  refine (isCompact_univ_pi fun _ ↦ ?_).prod hJ
  refine (unitaryGroupOf.isCompact_setOf_norm_le (isUnit_diagonal_intCast_units s)
    (‖(1 : Matrix ι ι ℂ)‖ + δ)).of_isClosed_subset
    (isClosed_le (((Units.continuous_val.comp continuous_subtypeVal).sub continuous_const).norm)
      continuous_const) fun u (hu : _ ≤ δ) ↦ ?_
  calc ‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ = ‖((u : GL ι ℂ) : Matrix ι ι ℂ) - 1 + 1‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + δ := (norm_add_le _ _).trans (by linarith)

/-- On a box `levelBox s δ J` with `δ ≤ 1`, every complex matrix at an infinite place has operator
norm at most `‖1‖ + δ ≤ 2`. -/
private theorem norm_archMatrixAt_le_two_of_mem_levelBox {δ : ℝ} (hδ : δ ≤ 1)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)} {z : adelicUnitaryGroup E s}
    (hz : z ∈ levelBox s δ J) (w : InfinitePlace E) : ‖archMatrixAt w z‖ ≤ 2 :=
  calc ‖archMatrixAt w z‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖archMatrixAt w z - 1‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ 1 + 1 := add_le_add l2_opNorm_one_le ((hz.1 w).trans hδ)
    _ = 2 := one_add_one_eq_two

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
  obtain ⟨N, hN0, hN⟩ :=
    exists_nsmul_mulVec_mem_lattice_smul (isCompact_integralAdelicUnitaryGroup E ι)
  obtain ⟨K, hK, h_basis⟩ := V.exists_basis_mem_lattice_vectorLength_le_mul_height
  refine ⟨N * K + 1, by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)],
    fun x γ h_int h_close ↦ ?_⟩
  set V' := MulOpposite.op x • V
  have ht := V.rationalEmbedding_op_smul x γ
  have h_ht := V.height_pos x
  obtain ⟨b, hb⟩ := h_basis x
  -- `γ` fixes each short basis vector `b j`
  have h_fix (j : ι) : ((γ : GL ι E) : Matrix ι ι E) *ᵥ b j = b j := by
    set z := ((γ : GL ι E) : Matrix ι ι E) *ᵥ b j - b j
    have h_γb : N • (((γ : GL ι E) : Matrix ι ι E) *ᵥ b j) ∈ V'.lattice :=
      hN V x γ (b j) h_int (hb j).1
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
      exact norm_archMatrixAt_le_two_of_mem_levelBox hδ hz w
    have h_factor : archMatrixAt w (z' * z⁻¹) - 1 =
        ((archMatrixAt w z' - 1) - (archMatrixAt w z - 1)) * archMatrixAt w z⁻¹ := by
      rw [sub_sub_sub_cancel_right, sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one,
        map_mul]
    rw [h_quot, h_factor]
    calc _ ≤ (δ + δ) * 2 := norm_mul_le_of_le (norm_sub_le_of_le (hz'.1 w) (hz.1 w)) h_inv
      _ = (c * V.height x ^ 2)⁻¹ := by simp only [δ]; field_simp; ring

/-! ### Counting rational points against an integral -/

section Measure

/-- For an open subgroup `J` of `G_f` there is `v ≠ 0` such that, for `D ≥ 1`, the box
`levelBox s D⁻¹ J` has measure at least `v (9 D) ^ (-2 n² f)`. -/
private theorem exists_le_mul_measure_levelBox
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : IsOpen (J : Set (finiteAdelicUnitaryGroup E ι))) :
    ∃ v : ℝ≥0∞, v ≠ 0 ∧ ∀ D : ℝ, 1 ≤ D →
      v ≤ ENNReal.ofReal ((9 * D) ^ (2 * Fintype.card ι ^ 2 * Fintype.card (InfinitePlace E))) *
        prodHaar E s (placeHaar E s) (levelBox s D⁻¹ J) := by
  obtain ⟨v, hv, h_ball⟩ := unitaryGroupOf.exists_le_mul_measure_setOf_norm_sub_one_le
    (Measure.haar : Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))))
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
      rw [placeHaar_def, Measure.map_apply (map_continuous (placeEquiv E s).symm).measurable
        ((MeasurableSet.univ_pi fun _ ↦ hB).preimage (map_continuous (placeEquiv E s)).measurable)]
      simp only [Set.preimage_preimage, ContinuousMulEquiv.apply_symm_apply, Set.preimage_id']
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
    rw [prodHaar_def, Measure.map_apply (map_continuous (prodEquiv E s).symm).measurable
      (measurableSet_levelBox s _ hJ), h_pre]
    rw [Measure.prod_prod, h_pi]
  rw [h_box, ENNReal.ofReal_pow (by positivity), pow_mul, ← mul_assoc, ← mul_pow]
  gcongr
  rw [← ENNReal.ofReal_pow (by positivity), ← finrank_real_matrix_complex]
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
    exact norm_archMatrixAt_le_two_of_mem_levelBox hδ hz w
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
    tsum_mul_measure_le_lintegral μ (measurableSet_levelBox s _ hJ_open) (h_disjoint g x)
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

/-- In dimension zero a family indexed by the rational points has the single term of `γ = 1`, so
it is summable with sum at most that term times any power of the height. -/
private theorem summable_and_tsum_le_of_isEmpty [IsEmpty ι] {F : unitaryGroupOf V.gram → ℝ}
    (hF : 0 ≤ F 1) (x : adelicUnitaryGroup E s) (m : ℕ) :
    Summable F ∧ ∑' γ, F γ ≤ F 1 * V.height x ^ m := by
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
  exact ⟨C, hC, fun g x ↦ ENNReal.summable_and_tsum_le_of_tsum_ofReal_le
    (fun _ ↦ majorant_nonneg _ _ _) (mul_nonneg hC (pow_nonneg (V.height_pos x).le _)) (h_le g x)⟩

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
    refine ⟨majorant φ A (1 : adelicUnitaryGroup E s), majorant_nonneg _ _ _, fun g x ↦ ?_⟩
    simpa only [Subsingleton.elim (g⁻¹ * V.rationalEmbedding 1 * x) 1] using
      V.summable_and_tsum_le_of_isEmpty
        (F := fun γ ↦ majorant φ A (g⁻¹ * V.rationalEmbedding γ * x)) (majorant_nonneg _ _ _) x _
  obtain ⟨ψ, hψ, hψc, M, hM, h_maj⟩ := exists_majorant_le_mul_majorant (s := s) hφc hφb
  obtain ⟨C, hC, h_sum⟩ := V.exists_tsum_majorant_le_of_isLocallyConstant hA hψ hψc
  refine ⟨M * C, mul_nonneg hM hC, fun g x ↦ ?_⟩
  obtain ⟨h_summable, h_le⟩ := h_sum g x
  have h := summable_and_tsum_le_of_le_mul (fun _ ↦ majorant_nonneg _ _ _) (fun γ ↦ h_maj A _) hM
    h_summable h_le
  exact ⟨h.1, h.2.trans_eq (mul_assoc _ _ _).symm⟩

/-- **The kernel sum over points that are large at infinity.** Let `|k(z)| ‖z‖ ^ B` be bounded on
`G_∞(s)`, where `B ≥ A + j` and `A > 4 n²`, and let `φ` be a bounded compactly supported function
on `G_f`. There is `C ≥ 0` such that, for `ρ ≥ 0`, if `ρ ‖(g⁻¹ γ x)_∞‖ ≥ 1` for all `γ ∈ Z`
with `φ((g⁻¹ γ x)_f) ≠ 0`, the sum of `|(k ⊗ φ)(g⁻¹ γ x)|` over `γ ∈ Z` converges and is at most
`C ρ ^ j ht_V(x) ^ (4 f n²)`. -/
theorem exists_tsum_norm_kernelTerm_le_mul_pow {A B j : ℕ}
    (hA : 4 * Fintype.card ι ^ 2 < A) (hB : A + j ≤ B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s) (ρ : ℝ),
      0 ≤ ρ → (∀ γ ∈ Z, φ (finitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) ≠ 0 →
        1 ≤ ρ * size (infinitePart E s (g⁻¹ * V.rationalEmbedding γ * x))) →
      Summable (fun γ ↦ ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖) ∧
      ∑' γ, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ ≤
        C * ρ ^ j * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- all sizes are `0`, so all terms are zero
    have h_size (z : infiniteAdelicUnitaryGroup E s) : size z = 0 := by
      rw [size_def]
      refine Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary (InfinitePlace E))) ?_
      rw [Subsingleton.elim (Units.val _) 0, norm_zero]
    refine ⟨0, le_rfl, fun Z g x ρ _ h_large ↦ ?_⟩
    have h_term (γ : unitaryGroupOf V.gram) : ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ = 0 := by
      by_cases hγ : γ ∈ Z
      · have hφ : φ (finitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) = 0 := by
          by_contra h
          have h_le := h_large γ hγ h
          rw [h_size, mul_zero] at h_le
          exact zero_lt_one.not_ge h_le
        rw [kernelTerm_def, hφ, mul_zero, mul_zero, norm_zero]
      · simp [kernelTerm_def, hγ]
    simp [h_term, summable_zero]
  obtain ⟨C, hC⟩ := hk
  have hC₀ : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg (size_nonneg _) _)).trans (hC 1)
  obtain ⟨D, hD, h_sum⟩ := V.exists_tsum_majorant_le hA hφc hφb
  refine ⟨C * D, mul_nonneg hC₀ hD, fun Z g x ρ hρ h_large ↦ ?_⟩
  -- each term is at most `C ρ ^ j` times the majorant of exponent `A`
  have h_term (γ : unitaryGroupOf V.gram) : ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ ≤
      C * ρ ^ j * majorant φ A (g⁻¹ * V.rationalEmbedding γ * x) := by
    set y := g⁻¹ * V.rationalEmbedding γ * x
    have h_nonneg : 0 ≤ C * ρ ^ j * majorant φ A y :=
      mul_nonneg (by positivity) (majorant_nonneg _ _ _)
    by_cases hγ : γ ∈ Z
    swap
    · simpa [kernelTerm_def, hγ] using h_nonneg
    by_cases hφ : φ (finitePart E s y) = 0
    · rw [kernelTerm_def, hφ, mul_zero, mul_zero, norm_zero]
      exact h_nonneg
    have h_one := one_le_size (infinitePart E s y)
    have h_k : ‖k (infinitePart E s y)‖ ≤ C * ρ ^ j / size (infinitePart E s y) ^ A := by
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ ‖k (infinitePart E s y)‖ * size (infinitePart E s y) ^ A *
              (ρ * size (infinitePart E s y)) ^ j :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (h_large γ hγ hφ))
        _ = ‖k (infinitePart E s y)‖ * size (infinitePart E s y) ^ (A + j) * ρ ^ j := by ring
        _ ≤ ‖k (infinitePart E s y)‖ * size (infinitePart E s y) ^ B * ρ ^ j := by gcongr
        _ ≤ C * ρ ^ j := by gcongr; exact hC _
    rw [kernelTerm_def, Set.indicator_of_mem hγ, Pi.one_apply, one_mul, norm_mul, majorant_def]
    calc _ ≤ C * ρ ^ j / size (infinitePart E s y) ^ A * ‖φ (finitePart E s y)‖ := by gcongr
      _ = _ := by ring
  obtain ⟨h_summable, h_le⟩ := h_sum g x
  have h := summable_and_tsum_le_of_le_mul (fun _ ↦ norm_nonneg _) h_term (by positivity)
    h_summable h_le
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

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
    refine ⟨‖k (infinitePart E s 1)‖ * ‖φ (finitePart E s 1)‖, by positivity, fun Z g x ↦ ?_⟩
    obtain ⟨h_summable, h_le⟩ := V.summable_and_tsum_le_of_isEmpty
      (F := fun γ ↦ ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖) (norm_nonneg _) x
      (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2)
    refine ⟨h_summable, h_le.trans (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (V.height_pos x).le _))⟩
    rw [kernelTerm_def, Subsingleton.elim (g⁻¹ * V.rationalEmbedding 1 * x) 1, norm_mul, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (h_ind Z 1)
  -- the previous bound with `j = 0` and `ρ = 1`
  obtain ⟨C, hC, h⟩ := V.exists_tsum_norm_kernelTerm_le_mul_pow (j := 0) hB le_rfl hk hφc hφb
  exact ⟨C, hC, fun Z g x ↦ by
    simpa using h Z g x 1 zero_le_one fun γ _ _ ↦ by simpa using one_le_size _⟩

end Measure

end FramedHermitianSpace

end TauCeti
