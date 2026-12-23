/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix

/-!
# Rational frame periods

The rational frames with a given invertible Gram matrix form one orbit of the rational unitary
group. For an equivariant family of summands on the adelic group, the sum of the integrals over
this Gram fibre is the integral of one summand modulo its rational stabilizer. It suffices that the
distinguished summand is measurable and that either the sum of the norms of the summands on the
fibre has finite integral against the rational-points cutoff measure, or the distinguished summand
is integrable against the cutoff measure of its rational stabilizer; the measurability of the other
summands follows by translation.

The unfolding holds over the rational orbit of any frame, whether or not its Gram matrix is
invertible (`tsum_integral_orbit_eq_integral_rationalFrameStabilizer`). Hence the sum over the
fibre of any Gram matrix is zero as soon as each summand has integral zero modulo its rational
stabilizer (`tsum_integral_gramFiber_eq_zero`).

The frame stabilizer follows `New.Space.ratStabilizer` in `Lib/Weil/Periods/DescentVanishing.lean`
of lsernau/grh-lean at `72fead1`; the Gram-orbit argument is credited at
`Matrix.unitaryGroupOf.orbit_eq_gramFiber_of_isUnit`. The period calculation uses the orbit cutoff
measure.

The mathematical source of the unfolding is the calculation of the Fourier coefficient of a theta
lift as a period over a stabilizer: the sum over the rational frames with a nondegenerate Gram
matrix is one orbit, which unfolds into an integral over the quotient by the stabilizer. It is in
P. Walls, *The theta correspondence, periods of automorphic forms and special values of standard
automorphic L-functions*, arXiv:1501.01565 (2015), Section 2.1 and Proposition 2.1.1. The same
unfolding of a theta series over the orbits of a rational group, with the stabilizers of the orbit
points, computes the constant terms of theta series in S. Rallis, *On the Howe duality
conjecture*, Compositio Math. 51 (1984), 333-399, Section 1.1.
-/

public section

open Matrix MeasureTheory MulAction NumberField
open scoped MatrixGroups ENNReal

namespace TauCeti.FramedHermitianSpace

variable {E ι b : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The rational stabilizer of a matrix of columns, as a subgroup of the adelic unitary group. -/
noncomputable def rationalFrameStabilizer (X : Matrix ι b E) : Subgroup (adelicUnitaryGroup E s) :=
  (stabilizer (unitaryGroupOf V.gram) X).map V.rationalEmbedding

/-- The rational frame stabilizer is the image under the rational embedding of the stabilizer of
the frame in the unitary group of the Gram matrix. -/
theorem rationalFrameStabilizer_def (X : Matrix ι b E) :
    V.rationalFrameStabilizer X =
      (stabilizer (unitaryGroupOf V.gram) X).map V.rationalEmbedding := by
  unfold rationalFrameStabilizer
  rfl

/-- An adelic unitary matrix is in the rational frame stabilizer exactly when it is the rational
embedding of a unitary matrix of the Gram matrix that fixes the frame. -/
theorem mem_rationalFrameStabilizer_iff (X : Matrix ι b E) (h : adelicUnitaryGroup E s) :
    h ∈ V.rationalFrameStabilizer X ↔
      ∃ γ : unitaryGroupOf V.gram, γ • X = X ∧ V.rationalEmbedding γ = h := by
  rw [rationalFrameStabilizer_def, Subgroup.mem_map]
  exact exists_congr fun γ ↦ and_congr_left' MulAction.mem_stabilizer_iff

/-- The rational embedding of a unitary matrix of the Gram matrix lies in the rational frame
stabilizer exactly when the matrix fixes the frame. -/
@[simp]
theorem rationalEmbedding_mem_rationalFrameStabilizer (X : Matrix ι b E)
    (γ : unitaryGroupOf V.gram) :
    V.rationalEmbedding γ ∈ V.rationalFrameStabilizer X ↔ γ • X = X := by
  rw [rationalFrameStabilizer_def,
    Subgroup.mem_map_iff_mem V.rationalEmbedding_injective, MulAction.mem_stabilizer_iff]

/-- The rational frame stabilizer lies in the group of rational points. -/
theorem rationalFrameStabilizer_le_rationalPoints (X : Matrix ι b E) :
    V.rationalFrameStabilizer X ≤ V.rationalPoints := by
  rw [rationalFrameStabilizer_def, V.rationalPoints_def]
  exact Subgroup.map_le_range _ _

/-- The rational stabilizer of a matrix with a right inverse is trivial. -/
theorem rationalFrameStabilizer_eq_bot_of_mul_eq_one [Fintype b] {X : Matrix ι b E}
    {Y : Matrix b ι E} (h : X * Y = 1) : V.rationalFrameStabilizer X = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨γ, hγ, rfl⟩ := (V.mem_rationalFrameStabilizer_iff X g).1 hg
  rw [MulAction.subgroup_smul_def, GeneralLinearGroup.smul_def] at hγ
  have h_one : γ = 1 := Subtype.ext (Units.ext (by
    simpa [Matrix.mul_assoc, h] using congrArg (· * Y) hγ))
  rw [h_one, map_one]
  exact one_mem _

/-- The rational frame stabilizer is discrete, as a subgroup of the discrete group of rational
points. -/
instance discreteTopology_rationalFrameStabilizer (X : Matrix ι b E) :
    DiscreteTopology (V.rationalFrameStabilizer X) :=
  DiscreteTopology.of_subset (s := (V.rationalPoints : Set (adelicUnitaryGroup E s)))
    (V.discreteTopology_rationalPoints) (V.rationalFrameStabilizer_le_rationalPoints X)

/-- If the summands on the orbit of a frame `X` are the translates of the summand at `X`, that is
`k (γ X) (γ h) = k X h` for the rational unitary group, then the summand at `X` is invariant under
left translation by the rational frame stabilizer of `X`. -/
theorem apply_mul_of_mem_rationalFrameStabilizer {F : Type*} (X : Matrix ι b E)
    (k : Matrix ι b E → adelicUnitaryGroup E s → F)
    (heq : ∀ (γ : unitaryGroupOf V.gram) h, k (γ • X) (V.rationalEmbedding γ * h) = k X h)
    {g : adelicUnitaryGroup E s} (hg : g ∈ V.rationalFrameStabilizer X)
    (h : adelicUnitaryGroup E s) :
    k X (g * h) = k X h := by
  obtain ⟨γ, hγ, rfl⟩ := (V.mem_rationalFrameStabilizer_iff X g).1 hg
  have := heq γ h
  rwa [hγ] at this

/-- **Unfolding over the rational orbit of a frame.** Let the summand `k X` at the frame `X` be
measurable, and let `k (γ X) (γ h) = k X h` for `γ` in the rational unitary group. If the sum of the
norms of the summands on the orbit of `X` has finite integral against the rational-points cutoff
measure, or `k X` is integrable against the cutoff measure of its rational stabilizer, then `k X` is
integrable against the latter, and the sum over the orbit of the integrals against the former is the
integral of `k X` against the latter. The Gram matrix of `X` need not be invertible. -/
theorem tsum_integral_orbit_eq_integral_rationalFrameStabilizer [Finite b]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure (adelicUnitaryGroup E s)} [μ.IsHaarMeasure] (X : Matrix ι b E)
    (k : Matrix ι b E → adelicUnitaryGroup E s → F) (hk : Measurable (k X))
    (heq : ∀ (γ : unitaryGroupOf V.gram) h, k (γ • X) (V.rationalEmbedding γ * h) = k X h)
    (hfin : ∫⁻ h, ∑' Z : orbit (unitaryGroupOf V.gram) X,
      ‖k Z h‖ₑ ∂V.rationalPoints.cutoffMeasure μ < ∞ ∨
      Integrable (k X) ((V.rationalFrameStabilizer X).cutoffMeasure μ)) :
    Integrable (k X) ((V.rationalFrameStabilizer X).cutoffMeasure μ) ∧
    (∑' Z : orbit (unitaryGroupOf V.gram) X, ∫ h, k Z h ∂V.rationalPoints.cutoffMeasure μ) =
      ∫ h, k X h ∂(V.rationalFrameStabilizer X).cutoffMeasure μ := by
  have : Countable (Matrix ι b E) := inferInstanceAs (Countable (ι → b → E))
  have : LocallyCompactSpace (adelicUnitaryGroup E s) :=
    (adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (E := E) s).locallyCompactSpace
  have : DiscreteTopology V.rationalEmbedding.range := by
    rw [← V.rationalPoints_def]
    infer_instance
  -- The summands on the orbit are left translates of `k X`.
  have hm (Z : orbit (unitaryGroupOf V.gram) X) : Measurable (k Z) := by
    obtain ⟨_, γ, rfl⟩ := Z
    have hkZ : k (γ • X) = fun h ↦ k X ((V.rationalEmbedding γ)⁻¹ * h) :=
      funext fun h ↦ by rw [← heq γ, mul_inv_cancel_left]
    exact hkZ ▸ hk.comp (measurable_const_mul _)
  rw [V.rationalPoints_def, V.rationalFrameStabilizer_def] at hfin ⊢
  obtain ⟨hnorm, _, hi, heq'⟩ :=
    V.rationalEmbedding.integral_tsum_orbit_eq_integral_map_stabilizer
      V.rationalEmbedding_injective (μ := μ) hk heq hfin
  refine ⟨hi, Eq.trans ?_ heq'⟩
  symm
  refine integral_tsum (fun Z ↦ (hm Z).aestronglyMeasurable) ?_
  rw [lintegral_tsum (f := fun (Z : orbit (unitaryGroupOf V.gram) X) h ↦ ‖k Z h‖ₑ)
    fun Z ↦ (hm Z).eNorm.aemeasurable] at hnorm
  exact hnorm.ne

/-- A Gram-fibre sum of equivariant summands is zero if every stabilizer period is. Let the
summands at the frames with Gram matrix `β` be measurable and equivariant under the rational unitary
group, and let the sum of their norms have finite integral against the rational-points cutoff
measure. If the integral of every such summand `k X` against the cutoff measure of the rational
stabilizer of `X` is zero, then so is the sum over the fibre of the integrals of the summands
against the rational-points cutoff measure. The matrix `β` need not be invertible, so the fibre may
consist of several orbits. -/
theorem tsum_integral_gramFiber_eq_zero [Finite b]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure (adelicUnitaryGroup E s)} [μ.IsHaarMeasure] (β : Matrix b b E)
    (k : Matrix ι b E → adelicUnitaryGroup E s → F)
    (hk : ∀ Z, Zᴴ * V.gram * Z = β → Measurable (k Z))
    (heq : ∀ (γ : unitaryGroupOf V.gram) Z, Zᴴ * V.gram * Z = β →
      ∀ h, k (γ • Z) (V.rationalEmbedding γ * h) = k Z h)
    (hfin : ∫⁻ h, ∑' Z : {Z : Matrix ι b E | Zᴴ * V.gram * Z = β}, ‖k Z h‖ₑ
      ∂V.rationalPoints.cutoffMeasure μ < ∞)
    (h_zero : ∀ X, Xᴴ * V.gram * X = β →
      ∫ h, k X h ∂(V.rationalFrameStabilizer X).cutoffMeasure μ = 0) :
    ∑' Z : {Z : Matrix ι b E | Zᴴ * V.gram * Z = β},
      ∫ h, k Z h ∂V.rationalPoints.cutoffMeasure μ = 0 := by
  let B := {Z : Matrix ι b E | Zᴴ * V.gram * Z = β}
  let I (Z : Matrix ι b E) : F := ∫ h, k Z h ∂V.rationalPoints.cutoffMeasure μ
  -- The fibre is stable under the rational unitary group.
  have h_orbit {X Z : Matrix ι b E} (hZ : Z ∈ orbit (unitaryGroupOf V.gram) X) :
      Zᴴ * V.gram * Z = Xᴴ * V.gram * X :=
    unitaryGroupOf.orbit_subset_gramFiber X hZ
  change ∑' Z : B, I Z = 0
  rw [tsum_subtype B I]
  by_cases h_sum : Summable (B.indicator I)
  swap
  · exact tsum_eq_zero_of_not_summable h_sum
  -- Sum over each orbit separately.
  rw [← (h_sum.hasSum.tsum_fiberwise
    (Quotient.mk (orbitRel (unitaryGroupOf V.gram) (Matrix ι b E)))).tsum_eq]
  refine (tsum_congr fun c ↦ ?_).trans tsum_zero
  obtain ⟨X, rfl⟩ := Quotient.exists_rep c
  have h_fiber : Quotient.mk (orbitRel (unitaryGroupOf V.gram) (Matrix ι b E)) ⁻¹' {⟦X⟧} =
      orbit (unitaryGroupOf V.gram) X :=
    Set.ext fun Z ↦ Quotient.eq.trans orbitRel_apply
  rw [h_fiber]
  by_cases hX : Xᴴ * V.gram * X = β
  · have h_sub : orbit (unitaryGroupOf V.gram) X ⊆ B := fun Z hZ ↦ (h_orbit hZ).trans hX
    rw [tsum_congr fun Z : orbit (unitaryGroupOf V.gram) X ↦
      Set.indicator_of_mem (h_sub Z.property) I]
    refine (V.tsum_integral_orbit_eq_integral_rationalFrameStabilizer X k (hk X hX)
      (heq · X hX) (.inl (lt_of_le_of_lt ?_ hfin))).2.trans (h_zero X hX)
    exact lintegral_mono fun h ↦ tsum_mono_subtype (fun Z ↦ ‖k Z h‖ₑ) h_sub
  · exact (tsum_congr fun Z : orbit (unitaryGroupOf V.gram) X ↦ Set.indicator_of_notMem
      (fun hZ ↦ hX ((h_orbit Z.property).symm.trans hZ)) I).trans tsum_zero

variable [Fintype b] [DecidableEq b]

/-- A Gram-fibre sum of equivariant summands unfolds to a single stabilizer period. Let the summand
`k X` at the frame `X` be measurable, and let `k (γ X) (γ h) = k X h` for `γ` in the rational
unitary group. If the sum of the norms of the summands on the Gram fibre has finite integral against
the rational-points cutoff measure, or `k X` is integrable against the cutoff measure of its
rational stabilizer, then `k X` is integrable against the latter, and the sum over the fibre of the
integrals against the former is the integral of `k X` against the latter. The measurability of the
other summands on the fibre follows from that of `k X` by translation. The summands may take values
in a separable real Banach space. -/
theorem tsum_integral_gramFiber_eq_integral_rationalFrameStabilizer
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure (adelicUnitaryGroup E s)} [μ.IsHaarMeasure] (X : Matrix ι b E)
    (hX : IsUnit (Xᴴ * V.gram * X)) (k : Matrix ι b E → adelicUnitaryGroup E s → F)
    (hk : Measurable (k X))
    (heq : ∀ (γ : unitaryGroupOf V.gram) h, k (γ • X) (V.rationalEmbedding γ * h) = k X h)
    (hfin : ∫⁻ h, ∑' Z : {Z : Matrix ι b E | Zᴴ * V.gram * Z = Xᴴ * V.gram * X},
      ‖k Z h‖ₑ ∂V.rationalPoints.cutoffMeasure μ < ∞ ∨
      Integrable (k X) ((V.rationalFrameStabilizer X).cutoffMeasure μ)) :
    Integrable (k X) ((V.rationalFrameStabilizer X).cutoffMeasure μ) ∧
    (∑' Z : {Z : Matrix ι b E | Zᴴ * V.gram * Z = Xᴴ * V.gram * X},
      ∫ h, k Z h ∂V.rationalPoints.cutoffMeasure μ) =
      ∫ h, k X h ∂(V.rationalFrameStabilizer X).cutoffMeasure μ := by
  have horb := unitaryGroupOf.orbit_eq_gramFiber_of_isUnit
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) V.isHermitian_gram
    (Nondegenerate.of_det_ne_zero
      ((isUnit_iff_isUnit_det _).mp V.isUnit_gram).ne_zero).separatingLeft X hX
  rw [← horb] at hfin ⊢
  exact V.tsum_integral_orbit_eq_integral_rationalFrameStabilizer X k hk heq hfin

end TauCeti.FramedHermitianSpace
