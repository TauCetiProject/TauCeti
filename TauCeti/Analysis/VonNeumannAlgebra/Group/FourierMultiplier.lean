/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.SchurMultiplier
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
public import TauCeti.Analysis.VonNeumannAlgebra.Group.GNS
public import TauCeti.Analysis.VonNeumannAlgebra.HaagerupProperty
public import TauCeti.GroupTheory.PositiveDefinite.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

/-!
# Fourier multipliers on group von Neumann algebras

A positive-definite function `φ` on a discrete group `Γ` defines a **Fourier multiplier** on the
group von Neumann algebra `L(Γ)`: the normal completely positive map multiplying Fourier
coefficients by `φ`, so that `u_g ↦ φ(g) u_g` on the left regular unitaries. On `B(ℓ²(Γ))` it is
the Schur multiplier by the kernel `(g, h) ↦ φ (g * h⁻¹)`. This is the Gram kernel of the vectors
`ξ_{h⁻¹}`, where `ξ_g = π(g) ξ` are the GNS vectors of `φ`. Hence it is completely positive and
normal, and it preserves `L(Γ)` because it preserves the Toeplitz form
`⟪δ_g, x δ_h⟫ = x̂(g * h⁻¹)` of the matrix entries of elements of `L(Γ)`.

On the GNS space `L²(L(Γ), τ)` of the canonical trace, a Fourier multiplier acts diagonally in the
canonical Hilbert basis `[u_g]`, with entries `φ(g)`. In particular, its `L²` implementer is
compact exactly when `φ` vanishes at infinity. This is the bridge from the Haagerup property of
the group to that of its von Neumann algebra.

## Main declarations

* `TauCeti.groupVonNeumannFourierMultiplier`: the Fourier multiplier of a positive-definite
  function, as a completely positive map on `L(Γ)`.
* `TauCeti.groupVonNeumannCoeff_groupVonNeumannFourierMultiplier`: it multiplies the Fourier
  coefficients by `φ`.
* `TauCeti.isNormalFunctional_comp_groupVonNeumannFourierMultiplier`: it is normal.
* `TauCeti.gnsMap_groupVonNeumannFourierMultiplier`: its `L²` implementer is the diagonal operator
  with entries `φ`, so it is compact exactly when `φ` vanishes at infinity.
* `TauCeti.tendsto_toGNS_groupVonNeumannFourierMultiplier`: multipliers of positive-definite
  functions converging pointwise to `1` converge to the identity pointwise on `L(Γ)` in the `L²`
  norm of the trace.
* `TauCeti.isHaagerupApproximant_groupVonNeumannFourierMultiplier`: for `φ(1) ≤ 1` and `φ`
  vanishing at infinity, it is a Haagerup approximant.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Proposition 16.2.2.
* N. P. Brown and N. Ozawa, *C⋆-algebras and finite-dimensional approximations*, Graduate Studies
  in Mathematics 88, 2008, Theorem 2.5.11 and Proposition 12.2.5.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexOrder lp CStarAlgebra ENNReal

namespace TauCeti

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ} (hφ : (Matrix.of fun g h : Γ ↦ φ (g⁻¹ * h)).PosSemidef)

/-- The norms of the GNS vectors `ξ_{g⁻¹}` of a positive-definite function are bounded above. -/
private theorem bddAbove_norm_gnsVector_inv :
    BddAbove (Set.range fun g : Γ ↦ ‖hφ.gnsVector g⁻¹‖) := by
  refine ⟨‖hφ.gnsVector 1‖, ?_⟩
  rintro _ ⟨g, rfl⟩
  refine ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_).le
  rw [hφ.norm_gnsVector_sq, hφ.norm_gnsVector_sq]

variable [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]

/-- The Schur multiplier on `B(ℓ²(Γ))` with kernel `(g, h) ↦ φ (g * h⁻¹)`, the Gram kernel of the
vectors `ξ_{h⁻¹}` of the GNS space of `φ`. -/
private abbrev fourierSchurMultiplier :
    (Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) →CP
      (Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) :=
  (L2.countHilbertBasis ℂ Γ).schurMultiplier (fun g ↦ hφ.gnsVector g⁻¹)
    (bddAbove_norm_gnsVector_inv hφ)

omit [MeasurableMul Γ] in
private theorem inner_fourierSchurMultiplier_apply
    (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) (g h : Γ) :
    ⟪L2.countHilbertBasis ℂ Γ g, fourierSchurMultiplier hφ x (L2.countHilbertBasis ℂ Γ h)⟫_ℂ =
      φ (g * h⁻¹) * ⟪L2.countHilbertBasis ℂ Γ g, x (L2.countHilbertBasis ℂ Γ h)⟫_ℂ := by
  rw [HilbertBasis.inner_schurMultiplier_apply, hφ.inner_gnsVector, inv_inv]

/-- The Schur multiplier with kernel `φ (g * h⁻¹)` maps `L(Γ)` into itself, multiplying the Fourier
coefficients by `φ`. -/
private theorem fourierSchurMultiplier_mem (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    fourierSchurMultiplier hφ x ∈ groupVonNeumannAlgebra Γ :=
  mem_groupVonNeumannAlgebra_of_inner_countHilbertBasis_apply
    (f := fun k ↦ φ k * groupVonNeumannCoeff
      (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) k)
    fun g h ↦ by
      rw [inner_fourierSchurMultiplier_apply,
        inner_countHilbertBasis_apply_eq_groupVonNeumannCoeff x.property]

/-- The **Fourier multiplier** of a positive-definite function `φ` on `Γ`: the completely positive
map on the group von Neumann algebra `L(Γ)` multiplying Fourier coefficients by `φ`
(`TauCeti.groupVonNeumannCoeff_groupVonNeumannFourierMultiplier`), so that `u_g ↦ φ(g) u_g`. It is
the restriction to `L(Γ)` of the Schur multiplier on `B(ℓ²(Γ))` with kernel `φ (g * h⁻¹)`. -/
def groupVonNeumannFourierMultiplier :
    (groupVonNeumannAlgebra Γ).toStarSubalgebra →CP (groupVonNeumannAlgebra Γ).toStarSubalgebra :=
  ((fourierSchurMultiplier hφ).comp
      (CompletelyPositiveMap.ofClass
        (groupVonNeumannAlgebra Γ).toStarSubalgebra.subtype)).codRestrictOfInjective
    (groupVonNeumannAlgebra Γ).toStarSubalgebra.subtype.toNonUnitalStarAlgHom
    (fun _ _ ↦ Subtype.ext) fun x ↦ ⟨⟨_, fourierSchurMultiplier_mem hφ x⟩, by simp⟩

private theorem coe_groupVonNeumannFourierMultiplier_apply
    (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    (groupVonNeumannFourierMultiplier hφ x :
        Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) =
      fourierSchurMultiplier hφ x := by
  rw [groupVonNeumannFourierMultiplier]
  refine (CompletelyPositiveMap.codRestrictOfInjective_comp_apply _
    (groupVonNeumannAlgebra Γ).toStarSubalgebra.subtype.toNonUnitalStarAlgHom _ _ x).trans ?_
  simp

/-- The Fourier multiplier of `φ` multiplies the Fourier coefficients by `φ`. -/
@[simp]
theorem groupVonNeumannCoeff_groupVonNeumannFourierMultiplier
    (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) (g : Γ) :
    groupVonNeumannCoeff (groupVonNeumannFourierMultiplier hφ x :
        Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g =
      φ g * groupVonNeumannCoeff
        (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g := by
  have h := inner_fourierSchurMultiplier_apply hφ x g 1
  rw [inner_countHilbertBasis_apply_eq_groupVonNeumannCoeff x.property,
    inner_countHilbertBasis_apply_eq_groupVonNeumannCoeff (fourierSchurMultiplier_mem hφ x),
    inv_one, mul_one] at h
  rw [coe_groupVonNeumannFourierMultiplier_apply]
  exact h

/-- An element of `L(Γ)` is the Fourier multiplier of `x` exactly when its Fourier coefficients are
those of `x` multiplied by `φ`. -/
theorem eq_groupVonNeumannFourierMultiplier_iff
    {x y : (groupVonNeumannAlgebra Γ).toStarSubalgebra} :
    y = groupVonNeumannFourierMultiplier hφ x ↔
      ∀ g, groupVonNeumannCoeff
          (y : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g =
        φ g * groupVonNeumannCoeff
          (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g := by
  refine ⟨fun h g ↦ h ▸ groupVonNeumannCoeff_groupVonNeumannFourierMultiplier hφ x g,
    fun h ↦ Subtype.ext (eq_of_groupVonNeumannCoeff_eq y.property
      (groupVonNeumannFourierMultiplier hφ x).property fun g ↦ ?_)⟩
  rw [h, groupVonNeumannCoeff_groupVonNeumannFourierMultiplier]

/-- The Fourier multiplier of `φ` sends the left regular unitary `u_g` to `φ(g) u_g`. -/
@[simp]
theorem groupVonNeumannFourierMultiplier_leftRegular (g : Γ) :
    groupVonNeumannFourierMultiplier hφ ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩ =
      φ g • (⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩ :
        (groupVonNeumannAlgebra Γ).toStarSubalgebra) := by
  refine ((eq_groupVonNeumannFourierMultiplier_iff hφ).2 fun k ↦ ?_).symm
  rcases eq_or_ne k g with rfl | hkg
  · simp [groupVonNeumannCoeff_smul, groupVonNeumannCoeff_leftRegular_self]
  · simp [groupVonNeumannCoeff_smul, groupVonNeumannCoeff_leftRegular_of_ne hkg]

/-- The Fourier multiplier of `φ` sends the unit to `φ(1) • 1`. -/
@[simp]
theorem groupVonNeumannFourierMultiplier_one :
    groupVonNeumannFourierMultiplier hφ 1 = φ 1 • 1 := by
  have h1 : (⟨_, leftRegular_mem_groupVonNeumannAlgebra 1⟩ :
      (groupVonNeumannAlgebra Γ).toStarSubalgebra) = 1 := Subtype.ext (map_one _)
  simpa only [h1] using groupVonNeumannFourierMultiplier_leftRegular hφ 1

/-- The canonical trace of a Fourier multiplier is scaled by `φ(1)`: `τ(m_φ x) = φ(1) τ(x)`. -/
@[simp]
theorem groupVonNeumannTrace_groupVonNeumannFourierMultiplier
    (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    groupVonNeumannTrace Γ (groupVonNeumannFourierMultiplier hφ x) =
      φ 1 * groupVonNeumannTrace Γ x := by
  rw [groupVonNeumannTrace_apply, groupVonNeumannTrace_apply,
    groupVonNeumannCoeff_groupVonNeumannFourierMultiplier]

/-- Fourier multipliers carry strongly convergent increasing nets in `L(Γ)` to strongly convergent
nets. -/
theorem tendsto_groupVonNeumannFourierMultiplier_of_monotone {ι : Type*} [Preorder ι]
    {x : ι → (groupVonNeumannAlgebra Γ).toStarSubalgebra}
    {y : (groupVonNeumannAlgebra Γ).toStarSubalgebra}
    (hmono : Monotone fun i ↦
      (x i : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)))
    (hlim : ∀ v, Tendsto (fun i ↦
      (x i : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) v)
        atTop (𝓝 ((y : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ]
          Lp ℂ 2 (Measure.count : Measure Γ)) v))) (v : Lp ℂ 2 (Measure.count : Measure Γ)) :
    Tendsto (fun i ↦ (groupVonNeumannFourierMultiplier hφ (x i) :
        Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) v)
      atTop (𝓝 ((groupVonNeumannFourierMultiplier hφ y :
        Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) v)) := by
  simp_rw [coe_groupVonNeumannFourierMultiplier_apply]
  exact (L2.countHilbertBasis ℂ Γ).tendsto_schurMultiplier_apply_of_monotone _ _ hmono hlim v

/-- **Normality of Fourier multipliers.** Composing a normal functional on `L(Γ)` with a Fourier
multiplier gives a normal functional. -/
theorem isNormalFunctional_comp_groupVonNeumannFourierMultiplier
    {ω : (groupVonNeumannAlgebra Γ).toStarSubalgebra →ₗ[ℂ] ℂ}
    (hω : (groupVonNeumannAlgebra Γ).IsNormalFunctional ω) :
    (groupVonNeumannAlgebra Γ).IsNormalFunctional
      (ω ∘ₗ (groupVonNeumannFourierMultiplier hφ).toLinearMap) := by
  rw [VonNeumannAlgebra.isNormalFunctional_def]
  intro ι _ _ _ x y hmono hlim
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto] at hlim
  refine hω.tendsto (x := fun i ↦ groupVonNeumannFourierMultiplier hφ (x i))
    (y := groupVonNeumannFourierMultiplier hφ y) ?_ ?_
  · simp_rw [coe_groupVonNeumannFourierMultiplier_apply]
    exact (OrderHomClass.mono (fourierSchurMultiplier hφ)).comp hmono
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  exact tendsto_groupVonNeumannFourierMultiplier_of_monotone hφ hmono hlim

/-- On the GNS space of the canonical trace, a Fourier multiplier acts diagonally in the canonical
Hilbert basis `[u_g]`, with entries `φ`. -/
theorem coe_toPreGNS_groupVonNeumannFourierMultiplier
    (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toPreGNS
        (groupVonNeumannFourierMultiplier hφ x) :
          (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS) =
      (groupVonNeumannGNSHilbertBasis Γ).diagonal ⟨φ, hφ.memℓp_infty⟩
        ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toPreGNS x :
          (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS) := by
  refine (groupVonNeumannGNSHilbertBasis Γ).repr.injective (lp.ext (funext fun g ↦ ?_))
  rw [HilbertBasis.repr_diagonal, groupVonNeumannGNSHilbertBasis_repr_coe,
    groupVonNeumannGNSHilbertBasis_repr_coe,
    groupVonNeumannCoeff_groupVonNeumannFourierMultiplier, lp.coe_mk]

/-- The `L²` implementer of the Fourier multiplier of `φ` is the diagonal operator with entries `φ`
in the canonical Hilbert basis of `L²(L(Γ), τ)`. -/
@[simp]
theorem gnsMap_groupVonNeumannFourierMultiplier :
    (groupVonNeumannFourierMultiplier hφ).gnsMap
        (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap
        (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap =
      (groupVonNeumannGNSHilbertBasis Γ).diagonal ⟨φ, hφ.memℓp_infty⟩ :=
  (CompletelyPositiveMap.eq_gnsMap_of_apply_toGNS _ _ _
    fun x ↦ by simpa using (coe_toPreGNS_groupVonNeumannFourierMultiplier hφ x).symm).symm

/-- The `L²` implementer of the Fourier multiplier of `φ` is compact exactly when `φ` vanishes at
infinity. -/
theorem isCompactOperator_gnsMap_groupVonNeumannFourierMultiplier_iff :
    IsCompactOperator ((groupVonNeumannFourierMultiplier hφ).gnsMap
        (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap
        (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap) ↔
      Tendsto φ cofinite (𝓝 0) := by
  rw [gnsMap_groupVonNeumannFourierMultiplier, HilbertBasis.isCompactOperator_diagonal_iff,
    lp.coe_mk]

/-- **Fourier multipliers approximating the identity.** If positive-definite functions `φᵢ`
converge pointwise to `1`, then for every `a ∈ L(Γ)` the classes of `m_{φᵢ} a` converge to the
class of `a` in the GNS space `L²(L(Γ), τ)` of the canonical trace. -/
theorem tendsto_toGNS_groupVonNeumannFourierMultiplier {ι : Type*} {l : Filter ι}
    {φ : ι → Γ → ℂ} (hφ : ∀ i, (Matrix.of fun g h : Γ ↦ φ i (g⁻¹ * h)).PosSemidef)
    (hlim : ∀ g, Tendsto (fun i ↦ φ i g) l (𝓝 1))
    (a : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    Tendsto (fun i ↦ (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS
        (groupVonNeumannFourierMultiplier (hφ i) a)) l
      (𝓝 ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS a)) := by
  simp_rw [PositiveLinearMap.toGNS_apply, coe_toPreGNS_groupVonNeumannFourierMultiplier]
  -- The symbols are bounded by their values at `1`, which converge to `1`.
  have hbdd : ∀ᶠ i in l, ‖(⟨φ i, (hφ i).memℓp_infty⟩ : ℓ^∞(Γ, ℂ))‖ ≤ 2 := by
    filter_upwards [((Complex.continuous_re.tendsto _).comp (hlim 1)).eventually
      (gt_mem_nhds (show (1 : ℂ).re < 2 by norm_num))] with i hi
    refine lp.norm_le_of_forall_le zero_le_two fun g ↦ ?_
    rw [lp.coe_mk]
    refine ((hφ i).norm_apply_le_re_apply_one g).trans ?_
    rw [RCLike.re_to_complex]
    exact hi.le
  simpa using (groupVonNeumannGNSHilbertBasis Γ).tendsto_diagonal_apply (m₀ := 1) hbdd
    (fun g ↦ by simpa using hlim g)
    ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toPreGNS a :
      (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS)

variable {hφ}

/-- A Fourier multiplier with `φ(1) ≤ 1` is subunital. -/
theorem groupVonNeumannFourierMultiplier_one_le (hφ1 : φ 1 ≤ 1) :
    groupVonNeumannFourierMultiplier hφ 1 ≤ 1 := by
  rw [groupVonNeumannFourierMultiplier_one, ← Subtype.coe_le_coe, ContinuousLinearMap.le_def]
  convert ContinuousLinearMap.isPositive_one.smul_of_nonneg (sub_nonneg.2 hφ1) using 1
  simp [sub_smul]

/-- A Fourier multiplier with `φ(1) ≤ 1` is subtracial for the canonical trace. -/
theorem groupVonNeumannTrace_groupVonNeumannFourierMultiplier_le (hφ1 : φ 1 ≤ 1)
    {a : (groupVonNeumannAlgebra Γ).toStarSubalgebra} (ha : 0 ≤ a) :
    groupVonNeumannTrace Γ (groupVonNeumannFourierMultiplier hφ a) ≤ groupVonNeumannTrace Γ a := by
  rw [groupVonNeumannTrace_groupVonNeumannFourierMultiplier]
  exact mul_le_of_le_one_left (by
    simpa using (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.map_nonneg ha) hφ1

/-- The Fourier multiplier of a positive-definite function with `φ(1) ≤ 1` that vanishes at
infinity is a Haagerup approximant for the canonical trace of `L(Γ)`. -/
theorem isHaagerupApproximant_groupVonNeumannFourierMultiplier (hφ1 : φ 1 ≤ 1)
    (hφ0 : Tendsto φ cofinite (𝓝 0)) :
    (groupVonNeumannAlgebra Γ).IsHaagerupApproximant
      (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap
      (groupVonNeumannFourierMultiplier hφ) where
  normal _ hω := isNormalFunctional_comp_groupVonNeumannFourierMultiplier hφ hω
  map_one_le := groupVonNeumannFourierMultiplier_one_le hφ1
  apply_le _ ha := by
    simpa only [PositiveTracialFunctional.toPositiveLinearMap_apply,
      groupVonNeumannPositiveTracialFunctional_apply]
      using groupVonNeumannTrace_groupVonNeumannFourierMultiplier_le hφ1 ha
  compact := (isCompactOperator_gnsMap_groupVonNeumannFourierMultiplier_iff hφ).2 hφ0

end TauCeti
