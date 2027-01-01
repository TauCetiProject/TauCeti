/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.GL2.AveragedConstantTerm
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.StronglyCuspidal.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# Supercuspidal matrix coefficients on `GL₂` of a local field

Let `F` be a nonarchimedean local field, `G = GL₂(F)` with centre `Z`, and `N` the group of upper
unitriangular matrices. Let `ρ` be a smooth representation of `G` whose matrix coefficients are
compactly supported modulo `Z` and whose coinvariants under `N` vanish; an irreducible smooth
representation with one of these two properties has both, and is then called supercuspidal. This
file computes the terms of the trace formula for `GL₂` at a matrix coefficient `f` of `ρ` that
involve only the averaged constant term of `f`. They all vanish:

* `f` is strongly cuspidal: `∫_N f(x n y) dn = 0` for all `x` and `y`;
* the orbital integrals of `f` at `diag(t₀, t₁)` with `t₀ ≠ t₁` are zero;
* the unipotent integral `θ(0, f)` is zero.

Finally a strongly cuspidal function is orthogonal modulo the centre to every function of the
determinant. For the convolution operator of `f` this says that its trace on a one-dimensional
representation `χ ∘ det` is zero.

## Main results

* `TauCeti.GL2.isStronglyCuspidal_matrixCoefficient`: the matrix coefficients are strongly cuspidal.
* `TauCeti.GL2.integral_orbitalMeasure_diagonal_matrixCoefficient_eq_zero`: their orbital integrals
  at regular diagonal elements vanish.
* `TauCeti.GL2.unipotentIntegral_matrixCoefficient_apply_zero`: their unipotent integral vanishes at
  `s = 0`.
* `TauCeti.GL2.integral_quotient_center_eq_zero_of_det`: orthogonality to functions of the
  determinant.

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

/-- The group `N` maps properly to `GL₂(F)` modulo the centre. -/
private theorem isProperMap_mk_upperUnitriangularGroup :
    IsProperMap fun n : upperUnitriangularGroup (Fin 2) F ↦
      ((n : GL (Fin 2) F) : GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) := by
  have h : unitriangularSubgroup id F = upperUnitriangularGroup (Fin 2) F := by
    ext g
    simp [blockUnitriangular_iff_forall_le, UpperUnitriangularGroup.mem_iff,
      isUpperUnitriangular_iff, Fin.forall_fin_two, and_comm, and_left_comm]
  exact h ▸ (isClosedEmbedding_mk_unitriangularSubgroup (R := F) (id : Fin 2 → Fin 2)).isProperMap

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin 2) F)]
  [BorelSpace (GL (Fin 2) F)] (μ : Measure F) [μ.IsAddHaarMeasure]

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
    isProperMap_mk_upperUnitriangularGroup hρ hl v

/-- **The split orbital integrals of a supercuspidal matrix coefficient vanish**: for
`γ = diag(t₀, t₁)` with `t₀ ≠ t₁`, the integral of `l(ρ(g⁻¹ γ g) v)` over `T \ GL₂(F)` is zero. -/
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

end MatrixCoefficient

/-- **The unipotent integral of a supercuspidal matrix coefficient vanishes** at `s = 0`. -/
theorem unipotentIntegral_matrixCoefficient_apply_zero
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

/-- **Strongly cuspidal functions are orthogonal to functions of the determinant.** Let `f` be
strongly cuspidal on `GL₂(F)` and let `χ` be a function on `Fˣ` such that `g ↦ f(g) χ(det g)` is the
pullback of a function `Φ` on `GL₂(F) ⧸ Z`. Then `∫ Φ = 0`. If `f` and the quasicharacter `χ`
satisfy `f(z g) χ(z)² = f(g)` for scalar `z`, this integral is the trace on `χ ∘ det` of the
convolution operator of `f` modulo the centre. -/
theorem integral_quotient_center_eq_zero_of_det {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] {f : GL (Fin 2) F → 𝕜}
    (hf : (finTwoMeasure μ).IsStronglyCuspidal f)
    [MeasurableSpace (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))]
    [BorelSpace (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))]
    (η : Measure (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))) [η.IsHaarMeasure]
    (χ : Fˣ → E) {Φ : GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F) → E}
    (hΦ : ∀ g : GL (Fin 2) F, Φ g = f g • χ (GeneralLinearGroup.det g)) :
    ∫ x, Φ x ∂η = 0 :=
  hf.integral_quotient_eq_zero isProperMap_mk_upperUnitriangularGroup η (by simp) hΦ

end GL2

end TauCeti
