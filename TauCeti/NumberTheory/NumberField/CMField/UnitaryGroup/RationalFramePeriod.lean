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

/-- The rational frame stabilizer is discrete, as a subgroup of the discrete group of rational
points. -/
instance discreteTopology_rationalFrameStabilizer (X : Matrix ι b E) :
    DiscreteTopology (V.rationalFrameStabilizer X) :=
  DiscreteTopology.of_subset (s := (V.rationalPoints : Set (adelicUnitaryGroup E s)))
    (V.discreteTopology_rationalPoints) (V.rationalFrameStabilizer_le_rationalPoints X)

/-- A family covariant under the rational unitary group, which is the case at the frame `X`, has
the summand at `X` invariant under left translation by the rational frame stabilizer of `X`. -/
theorem apply_mul_of_mem_rationalFrameStabilizer {F : Type*} (X : Matrix ι b E)
    (k : Matrix ι b E → adelicUnitaryGroup E s → F)
    (heq : ∀ (γ : unitaryGroupOf V.gram) Z, Zᴴ * V.gram * Z = Xᴴ * V.gram * X →
      ∀ h, k (γ • Z) (V.rationalEmbedding γ * h) = k Z h)
    {g : adelicUnitaryGroup E s} (hg : g ∈ V.rationalFrameStabilizer X)
    (h : adelicUnitaryGroup E s) :
    k X (g * h) = k X h := by
  obtain ⟨γ, hγ, rfl⟩ := (V.mem_rationalFrameStabilizer_iff X g).1 hg
  have := heq γ X rfl h
  rwa [hγ] at this

private noncomputable def rationalFrameEquiv : unitaryGroupOf V.gram ≃* V.rationalPoints :=
  (MonoidHom.ofInjective V.rationalEmbedding_injective).trans
    (MulEquiv.subgroupCongr V.rationalPoints_def.symm)

private noncomputable abbrev frameAction : MulAction V.rationalPoints (Matrix ι b E) :=
  MulAction.compHom _ (rationalFrameEquiv V).symm.toMonoidHom

attribute [local instance] frameAction

private theorem rationalEmbedding_frameEquiv_symm (γ : V.rationalPoints) :
    V.rationalEmbedding (V.rationalFrameEquiv.symm γ) = γ := by
  rw [rationalFrameEquiv, MulEquiv.symm_trans_apply, MonoidHom.apply_ofInjective_symm,
    MulEquiv.subgroupCongr_symm_apply]

/-- The transported action of a rational point is the action of the unitary matrix it comes from. -/
private theorem frameAction_smul (γ : V.rationalPoints) (Z : Matrix ι b E) :
    γ • Z = (V.rationalFrameEquiv.symm γ) • Z :=
  MulAction.compHom_smul_def _ γ Z

private theorem map_frameAction_stabilizer (X : Matrix ι b E) :
    (stabilizer V.rationalPoints X).map V.rationalPoints.subtype = V.rationalFrameStabilizer X := by
  let e := V.rationalFrameEquiv
  ext h
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hγ' := MulAction.mem_stabilizer_iff.1 hγ
    rw [V.frameAction_smul] at hγ'
    exact ⟨e.symm γ, MulAction.mem_stabilizer_iff.2 hγ', V.rationalEmbedding_frameEquiv_symm γ⟩
  · rintro ⟨g, hg, rfl⟩
    have hg' := MulAction.mem_stabilizer_iff.1 hg
    refine ⟨e g, MulAction.mem_stabilizer_iff.2 ?_,
      (V.rationalEmbedding_frameEquiv_symm (e g)).symm.trans
        (congrArg V.rationalEmbedding (e.symm_apply_apply g))⟩
    rw [V.frameAction_smul, e.symm_apply_apply]
    exact hg'

variable [Fintype b] [DecidableEq b]

/-- The frames with the Gram matrix of an invertible-Gram frame `X` form the orbit of `X` under the
rational points acting through the unitary group of the Gram matrix. -/
private theorem orbit_rationalPoints_eq_gramFiber (X : Matrix ι b E)
    (hX : IsUnit (Xᴴ * V.gram * X)) :
    orbit V.rationalPoints X = {Y | Yᴴ * V.gram * Y = Xᴴ * V.gram * X} := by
  rw [← unitaryGroupOf.orbit_eq_gramFiber_of_isUnit
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) V.isHermitian_gram
    (Nondegenerate.of_det_ne_zero
      ((isUnit_iff_isUnit_det _).mp V.isUnit_gram).ne_zero).separatingLeft X hX]
  ext Z
  simp only [MulAction.mem_orbit_iff, V.frameAction_smul]
  exact ⟨fun ⟨γ, h⟩ ↦ ⟨V.rationalFrameEquiv.symm γ, h⟩,
    fun ⟨g, h⟩ ↦ ⟨V.rationalFrameEquiv g, by rwa [V.rationalFrameEquiv.symm_apply_apply]⟩⟩

/-- A Gram-fibre sum of equivariant summands unfolds to a single stabilizer period. Let the
summand `k X` at the frame `X` be measurable, and let the family be equivariant under the rational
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
    (heq : ∀ (γ : unitaryGroupOf V.gram) Z, Zᴴ * V.gram * Z = Xᴴ * V.gram * X →
      ∀ h, k (γ • Z) (V.rationalEmbedding γ * h) = k Z h)
    (hfin : ∫⁻ h, ∑' Z : {Z : Matrix ι b E | Zᴴ * V.gram * Z = Xᴴ * V.gram * X},
      ‖k Z h‖ₑ ∂V.rationalPoints.cutoffMeasure μ < ∞ ∨
      Integrable (k X) ((V.rationalFrameStabilizer X).cutoffMeasure μ)) :
    Integrable (k X) ((V.rationalFrameStabilizer X).cutoffMeasure μ) ∧
    (∑' Z : {Z : Matrix ι b E | Zᴴ * V.gram * Z = Xᴴ * V.gram * X},
      ∫ h, k Z h ∂V.rationalPoints.cutoffMeasure μ) =
      ∫ h, k X h ∂(V.rationalFrameStabilizer X).cutoffMeasure μ := by
  classical
  let : Countable (Matrix ι b E) := inferInstanceAs (Countable (ι → b → E))
  let : LocallyCompactSpace (adelicUnitaryGroup E s) :=
    (adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (E := E) s).locallyCompactSpace
  let e := V.rationalFrameEquiv
  have horb := V.orbit_rationalPoints_eq_gramFiber X hX
  have hstab := V.map_frameAction_stabilizer X
  rw [← horb] at hfin ⊢
  let O := orbit V.rationalPoints X
  let K := O.indicator k
  have hkO (Z : O) : K Z = k Z := Set.indicator_of_mem Z.property k
  have hgram {Z} (hZ : Z ∈ O) : Zᴴ * V.gram * Z = Xᴴ * V.gram * X :=
    (Set.ext_iff.mp horb Z).mp hZ
  -- The summands on the orbit are left translates of `k X`.
  have hm (Z) (hZ : Z ∈ O) : Measurable (k Z) := by
    obtain ⟨γ, rfl⟩ := hZ
    have hγ := heq (e.symm γ) X rfl
    rw [← V.frameAction_smul] at hγ
    have hkZ : k (γ • X) = k X ∘ fun h ↦ (V.rationalEmbedding (e.symm γ))⁻¹ * h := by
      ext h
      simpa [mul_assoc] using hγ ((V.rationalEmbedding (e.symm γ))⁻¹ * h)
    rw [hkZ]
    exact hk.comp (measurable_const_mul _)
  have hmeas (Z) : Measurable (K Z) := by
    by_cases hZ : Z ∈ O
    · exact (hkO ⟨Z, hZ⟩) ▸ hm Z hZ
    · simp only [K, Set.indicator_of_notMem hZ]
      exact measurable_const
  have htrans (γ : V.rationalPoints) (Z : Matrix ι b E) (h : adelicUnitaryGroup E s) :
      K (γ • Z) (γ * h) = K Z h := by
    have hiff : γ • Z ∈ O ↔ Z ∈ O := by simp only [O, ← orbit_eq_iff, orbit_smul]
    by_cases hZ : Z ∈ O
    · rw [hkO ⟨_, hiff.2 hZ⟩, hkO ⟨_, hZ⟩, ← V.rationalEmbedding_frameEquiv_symm γ]
      exact (congrArg (fun Y ↦ k Y (V.rationalEmbedding (e.symm γ) * h))
        (V.frameAction_smul γ Z)).trans (heq (e.symm γ) Z (hgram hZ) h)
    · simp only [K, Set.indicator_of_notMem hZ, Set.indicator_of_notMem (hZ ∘ hiff.mp),
      Pi.zero_apply]
  have hX' : K X = k X := hkO ⟨X, mem_orbit_self X⟩
  obtain ⟨hnorm, _, hi, heq'⟩ := Subgroup.integral_tsum_orbit_eq_integral_stabilizer
    (μ := μ) hmeas htrans (y := X)
    (hfin.imp (fun h ↦ by simpa only [hkO] using h) (fun h ↦ by simpa only [hstab, hX'] using h))
  simp only [hstab, hX', hkO] at hnorm hi heq'
  refine ⟨hi, Eq.trans ?_ heq'⟩
  symm
  refine integral_tsum (fun Z : O ↦ (hm Z Z.property).aestronglyMeasurable) ?_
  rw [lintegral_tsum (f := fun (Z : O) h ↦ ‖k Z h‖ₑ)
    (fun Z ↦ (hm Z Z.property).eNorm.aemeasurable)] at hnorm
  exact hnorm.ne

end TauCeti.FramedHermitianSpace
