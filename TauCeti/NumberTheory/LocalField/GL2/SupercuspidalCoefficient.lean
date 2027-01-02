/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.GL2.AveragedConstantTerm
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.StronglyCuspidal.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.TestFunction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Block
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.GeneralLinear
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# Supercuspidal matrix coefficients on `GL₂` of a local field

Let `F` be a nonarchimedean local field, `G = GL₂(F)` with centre `Z`, and `N` the group of upper
unitriangular matrices. In this file a matrix coefficient of a smooth representation `ρ` of `G` is a
function `g ↦ l(ρ(g) v)` with `v` a vector and `l` a smooth linear form. Let `ρ` be such that its
matrix coefficients are compactly supported modulo `Z` and its coinvariants under `N` vanish; an
irreducible smooth representation with one of these two properties has both, and is then called
supercuspidal. This file computes the terms of the trace formula for `GL₂` at a matrix coefficient
`f` of `ρ` that involve only the averaged constant term of `f`. They all vanish:

* `f` is strongly cuspidal: `∫_N f(x n y) dn = 0` for all `x` and `y`;
* the orbital integrals of `f` at `diag(t₀, t₁)` with `t₀ ≠ t₁` are zero;
* the unipotent integral `θ(0, f)` is zero.

Since `f` is strongly cuspidal, `TauCeti.GL2.integral_quotient_center_eq_zero_of_det` applies to it:
if `χ` is a function on `Fˣ` such that `g ↦ f(g) χ(det g)` is invariant under `Z`, then the integral
of this function over `G ⧸ Z` is zero. For a quasicharacter `χ`, this integral is the trace of `f`,
acting by convolution modulo the centre, on the one-dimensional representation `χ ∘ det`.

## Main results

* `TauCeti.GL2.isStronglyCuspidal_matrixCoefficient`: the matrix coefficients are strongly cuspidal.
* `TauCeti.GL2.integral_orbitalMeasure_diagonal_matrixCoefficient_eq_zero`: their orbital integrals
  at regular diagonal elements vanish, and
  `TauCeti.GL2.integral_orbitalMeasure_diagonal_matrixCoefficientMod_eq_zero`: the same for the
  test functions `g ↦ l(ρ(g⁻¹) v)`.
* `TauCeti.GL2.unipotentIntegral_matrixCoefficient_apply_zero_eq_zero`: their unipotent integral
  vanishes at `s = 0`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
-/

public section

open HeckeRing.GLn MeasureTheory Measure Set Matrix Module Representation ValuativeRel

namespace TauCeti

namespace GL2

open UpperUnitriangularGroup

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
  (μ : Measure F) [μ.IsAddHaarMeasure]

section MatrixCoefficient

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 (GL (Fin 2) F) V} [HasCompactMatrixCoefficientsModCenter ρ]

/-- **Supercuspidal matrix coefficients are strongly cuspidal.** If the matrix coefficients of a
smooth representation of `GL₂(F)` are compactly supported modulo the centre and its coinvariants
under the group `N` of upper unitriangular matrices vanish, then `∫_N l(ρ(x n y) v) dn = 0` for
every smooth linear form `l`, every vector `v` and all `x` and `y`. -/
theorem isStronglyCuspidal_matrixCoefficient
    (hρ : Coinvariants.ker (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype) = ⊤)
    {l : Dual 𝕜 V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) :
    (finTwoMeasure μ).IsStronglyCuspidal (ρ.matrixCoefficient l v) := by
  have := (modularCharacter_eq_one_iff_isMulRightInvariant (finTwoMeasure μ)).1
    UpperUnitriangularGroup.modularCharacter_eq_one
  exact HasCompactMatrixCoefficientsModCenter.isStronglyCuspidal_matrixCoefficient
    (isClosedEmbedding_mk_upperUnitriangularGroup (Fin 2)).isProperMap hρ hl v

/-- **The split orbital integrals of a supercuspidal matrix coefficient vanish.** Let `ρ` be compact
modulo the centre and without coinvariants under `N`, let `l` be a smooth linear form and `v` a
vector. For `γ = diag(t₀, t₁)` with `t₀ ≠ t₁`, the integral of `l(ρ(g⁻¹ γ g) v)` over `T \ GL₂(F)`
is zero. -/
theorem integral_orbitalMeasure_diagonal_matrixCoefficient_eq_zero
    (ν : Measure (diagonalTorus F 2)) [ν.IsHaarMeasure] (η : Measure (GL (Fin 2) F))
    [η.IsHaarMeasure]
    (hρ : Coinvariants.ker (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype) = ⊤)
    {l : Dual 𝕜 V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) {t : Fin 2 → Fˣ}
    (ht : Function.Injective t) :
    ∫ g, ρ.matrixCoefficient l v g
      ∂η.orbitalMeasure ν (centralizer_diagGL_of_injective ht).ge = 0 := by
  have := compactSpace_integralGL_integer F (Fin 2)
  obtain ⟨C, hC, h⟩ :=
    HasCompactMatrixCoefficientsModCenter.exists_isCompact_support_matrixCoefficient_subset hl v
  exact integral_orbitalMeasure_diagonal_eq_zero (addHaar : Measure F) haar ν η
    (ρ.isLocallyConstant_matrixCoefficient l v).continuous hC h ht
    (congrFun ((isStronglyCuspidal_matrixCoefficient _ hρ hl v).averagedConstantTerm_eq_zero _) _)

/-- **The split orbital integrals of a supercuspidal test function vanish.** Let `ρ` be compact
modulo the centre, with central character `ω`. For `γ = diag(t₀, t₁)` with `t₀ ≠ t₁`, the orbital
integral at `γ` of the test function `f(g) = l(ρ(g⁻¹) v)` with central character `ω⁻¹` is zero. The
coinvariants of `ρ` under `N` vanish because `ρ` is compact modulo the centre. -/
theorem integral_orbitalMeasure_diagonal_matrixCoefficientMod_eq_zero
    (ν : Measure (diagonalTorus F 2)) [ν.IsHaarMeasure] (η : Measure (GL (Fin 2) F))
    [η.IsHaarMeasure] {ω : Subgroup.center (GL (Fin 2) F) →* 𝕜ˣ}
    (hω : ∀ (z : Subgroup.center (GL (Fin 2) F)) v, ρ z v = ω z • v)
    (l : ρ.dual.smoothVectors.toSubmodule) (v : V) {t : Fin 2 → Fˣ} (ht : Function.Injective t) :
    ∫ g, (ρ.matrixCoefficientMod hω l v : LocallyConstant (GL (Fin 2) F) 𝕜) g
      ∂η.orbitalMeasure ν (centralizer_diagGL_of_injective ht).ge = 0 := by
  have hρ : Coinvariants.ker (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype) = ⊤ := by
    rw [upperUnitriangularGroup_eq_unitriangularSubgroup_id]
    exact HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unitriangularSubgroup_eq_top
      (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit
      (unitriangularSubgroup_ne_bot_iff.2 ⟨0, 1, Fin.zero_lt_one⟩)
  have ht' : Function.Injective t⁻¹ := inv_injective.comp ht
  have h := integral_orbitalMeasure_diagonal_matrixCoefficient_eq_zero ν η hρ l.property v ht'
  rw [integral_orbitalMeasure _ _ _
    (ρ.isLocallyConstant_matrixCoefficient l v).continuous.aestronglyMeasurable] at h
  rw [integral_orbitalMeasure _ _ _ (LocallyConstant.continuous _).aestronglyMeasurable, ← h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [matrixCoefficientMod_apply, matrixCoefficient_apply, map_inv]
  congr 3
  group

end MatrixCoefficient

/-- **The unipotent integral of a supercuspidal matrix coefficient vanishes** at `s = 0`. Here `ρ`
is compact modulo the centre and without coinvariants under `N`, and the coefficient is
`g ↦ l(ρ(g) v)` for a smooth linear form `l` and a vector `v`. -/
theorem unipotentIntegral_matrixCoefficient_apply_zero_eq_zero
    (κ : Measure (integralGL 𝒪[F] F (Fin 2))) [IsFiniteMeasure κ] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (GL (Fin 2) F) V} [HasCompactMatrixCoefficientsModCenter ρ]
    (hρ : Coinvariants.ker (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype) = ⊤)
    {l : Dual ℂ V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) :
    unipotentIntegral κ (ρ.matrixCoefficient l v) 0 = 0 := by
  obtain ⟨C, hC, h⟩ :=
    HasCompactMatrixCoefficientsModCenter.exists_isCompact_support_matrixCoefficient_subset hl v
  exact unipotentIntegral_apply_zero_eq_zero κ (addHaar : Measure F)
    (ρ.isLocallyConstant_matrixCoefficient l v).continuous hC h
    (congrFun ((isStronglyCuspidal_matrixCoefficient _ hρ hl v).averagedConstantTerm_eq_zero _) _)

end GL2

end TauCeti
