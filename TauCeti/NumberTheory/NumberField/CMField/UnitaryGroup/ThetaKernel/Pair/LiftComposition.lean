/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Arrow
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Reduction

/-!
# Composites of theta lifts for data modulo an ideal

Let `E` be a CM field with Weil data `W`, `𝔪` a conjugation-free modulus with residues
`R_𝔪 = Ô / 𝔪 Ô`, and `U₁`, `T`, `U₂` hermitian spaces with index sets `n₁`, `m`, `n₂`. There are two
ways to go from forms on `U₁` to forms on `U₂` through `T` with theta kernels of pairs and data
modulo `𝔪` (`TauCeti.WeilData.modDatum`):

* up and down: the lift from `U₁` to `T` for the pair `(U₁, T)`, with characters `(a₁, b₁)` and a
  function `Ψ₁` of `m × n₁` matrices over `R_𝔪`, followed by the transposed lift from `T` to `U₂`
  for the pair `(U₂, T)`, with characters `(a₂, b₂)` and a function `Ψ₂` of `m × n₂` matrices;
* down and up: the transposed lift from `U₁` to `T` for the pair `(T, U₁)`, with characters
  `(a₁, b₁)` and a function `Ψ₁` of `n₁ × m` matrices, followed by the lift from `T` to `U₂` for the
  pair `(T, U₂)`, with characters `(a₂, b₂)` and a function `Ψ₂` of `n₂ × m` matrices.

An integral point `k` of the finite adelic unitary group of `T` can be moved through either
composite. It moves both functions by its reduction `[k]` modulo `𝔪`, and multiplies the composite
by the value at `det k` of `a₁ a₂`, respectively of `(b₁ b₂)⁻¹`. Let `ν` be an automorphic character
of `U(1)` tame for `𝔪`, with character `χ` of `(𝒪_E / 𝔪)ˣ`. If `a₁ a₂ = ν⁻¹`, respectively
`b₁ b₂ = ν⁻¹`, then moving both functions by `g ∈ GL_m(R_𝔪)` multiplies the composite by `χ(det g)`.

Matrices are functions on the product of the index sets, and `x ↦ g⁻¹ x`, `x ↦ x g⁻¹` are written
with Kronecker products, as in `TauCeti.WeilData.pairWeilRep_ofFinite_modDatum`.

## Main results

* `TauCeti.WeilData.swap_formLift_comp_formLift_modDatum`,
  `TauCeti.WeilData.formLift_comp_swap_formLift_modDatum`: integral points move through the two
  composites.
* `TauCeti.WeilData.swap_formLift_comp_formLift_modDatum_of_isTameFor`,
  `TauCeti.WeilData.formLift_comp_swap_formLift_modDatum_of_isTameFor`: the two composites
  transform by `χ ∘ det` under `GL_m(R_𝔪)`.

## Attribution

Ported from `New.Exchange.pairTransposedLift_comp_pairLift_mul` and
`New.Exchange.pairLift_comp_pairTransposedLift_mul` in
`src/New/Determinant/Exchange/OneSquare.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the functions are point masses at the
blocks of one matrix, the archimedean data are polynomials and the pairs are edges of a family; here
the functions and the Fock vectors are arbitrary, and the data are assumed to be arrows.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ)
  {n₁ m n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype m] [DecidableEq m] [Fintype n₂]
  [DecidableEq n₂] {s₁ : n₁ → ℤˣ} {t : m → ℤˣ} {s₂ : n₂ → ℤˣ}
  {U₁ : FramedHermitianSpace E s₁} {T : FramedHermitianSpace E t} {U₂ : FramedHermitianSpace E s₂}
  {a₁ b₁ a₂ b₂ : normOneAutomorphicCharacters E} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  [MeasurableSpace (adelicUnitaryGroup E s₁)] [OpensMeasurableSpace (adelicUnitaryGroup E s₁)]
  [MeasurableMul₂ (adelicUnitaryGroup E s₁)] [Countable U₁.rationalPoints]
  {μ₁ : Measure (adelicUnitaryGroup E s₁)} [SFinite μ₁] [μ₁.IsMulRightInvariant]
  [SMulInvariantMeasure U₁.rationalPoints (adelicUnitaryGroup E s₁) μ₁]
  [HasOrbitCutoff (Measure.count : Measure U₁.rationalPoints) (adelicUnitaryGroup E s₁)]
  [IsFiniteMeasure (U₁.rationalPoints.cutoffMeasure μ₁)]
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  [MeasurableMul₂ (adelicUnitaryGroup E t)] [Countable T.rationalPoints]
  {μ : Measure (adelicUnitaryGroup E t)} [SFinite μ] [μ.IsMulRightInvariant]
  [SMulInvariantMeasure T.rationalPoints (adelicUnitaryGroup E t) μ]
  [HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E t)]
  [IsFiniteMeasure (T.rationalPoints.cutoffMeasure μ)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s₁)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s₁)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s₂)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s₂)]
  {ρ₁ : Measure (infiniteAdelicUnitaryGroup E s₁)} {ρ : Measure (infiniteAdelicUnitaryGroup E t)}
  {ρ₂ : Measure (infiniteAdelicUnitaryGroup E s₂)} {e₁ : infiniteAdelicUnitaryGroup E s₁ → ℂ}
  {e : infiniteAdelicUnitaryGroup E t → ℂ} {e₂ : infiniteAdelicUnitaryGroup E s₂ → ℂ}

/-! ### Up and down: a lift followed by a transposed lift -/

section UpDown

variable {θ₁ : W.spaceOfData (pairSigns t s₁) →L[ℂ] ℂ}
  (hθ₁ : IsLatticeInvariant (U₁.hom T).rationalVectors θ₁)
  {θ₂ : W.spaceOfData (pairSigns t s₂) →L[ℂ] ℂ}
  (hθ₂ : IsLatticeInvariant (U₂.hom T).rationalVectors θ₂)
  {Ψ₁ : (m × n₁ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
  {Ψ₂ : (m × n₂ → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
  {v₁ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s₁))}
  {v₂ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s₂))}

/-- **Integral points move through a lift followed by a transposed lift.** For `k ∈ K₀(m)`, the lift
from `U₁` to `T` by the datum of `Ψ₁` followed by the transposed lift from `T` to `U₂` by the datum
of `Ψ₂` is `(a₁ a₂)(det k)` times the same composite for `x ↦ Ψ₁([k]⁻¹ x)` and `x ↦ Ψ₂([k]⁻¹ x)`. -/
theorem swap_formLift_comp_formLift_modDatum {k : finiteAdelicUnitaryGroup E m}
    (hk : k ∈ integralAdelicUnitaryGroup E m)
    (h₁ : (W.pairThetaKernel a₁ b₁ h₄ h₇ hθ₁).IsArrow (U₁.rationalPoints.cutoffMeasure μ₁) ρ₁ ρ
      e₁ e (W.modDatum h𝔪 Ψ₁ v₁))
    (h₁' : (W.pairThetaKernel a₁ b₁ h₄ h₇ hθ₁).IsArrow (U₁.rationalPoints.cutoffMeasure μ₁) ρ₁ ρ
      e₁ e (W.modDatum h𝔪 (fun r ↦ Ψ₁
        ((((integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩)⁻¹ : GL m _) :
          Matrix m m _) ⊗ₖ (1 : Matrix n₁ n₁ _) *ᵥ r)) v₁))
    (h₂ : (W.pairThetaKernel a₂ b₂ h₄ h₇ hθ₂).swap.IsArrow (T.rationalPoints.cutoffMeasure μ) ρ ρ₂
      e e₂ (W.modDatum h𝔪 Ψ₂ v₂))
    (h₂' : (W.pairThetaKernel a₂ b₂ h₄ h₇ hθ₂).swap.IsArrow (T.rationalPoints.cutoffMeasure μ) ρ ρ₂
      e e₂ (W.modDatum h𝔪 (fun r ↦ Ψ₂
        ((((integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩)⁻¹ : GL m _) :
          Matrix m m _) ⊗ₖ (1 : Matrix n₂ n₂ _) *ᵥ r)) v₂)) :
    h₂.formLift ∘ₗ h₁.formLift =
      ((a₁ * a₂).val (det E t (ofFinite E t k)) : ℂ) • (h₂'.formLift ∘ₗ h₁'.formLift) := by
  rw [h₁.formLift_comp_formLift_of_eq_smul h₁' h₂ h₂' k
    (by rw [pairThetaKernel_omega, W.pairWeilRep_ofFinite_right_modDatum a₁ b₁ h₄ h₇ h𝔪 hk])
    (by rw [FramedHermitianSpace.ThetaKernel.swap_omega_apply, pairThetaKernel_omega,
      W.pairWeilRep_ofFinite_right_modDatum a₂ b₂ h₄ h₇ h𝔪 hk]),
    Subgroup.coe_mul, _root_.mul_apply, Units.val_mul, mul_comm]

/-- **A lift followed by a transposed lift transforms by a tame character.** Let `ν` be an
automorphic character of `U(1)` tame for `𝔪`, with character `χ` of `(𝒪_E / 𝔪)ˣ`, and suppose
`a₁ a₂ = ν⁻¹`. For `g ∈ GL_m(R_𝔪)`, the lift from `U₁` to `T` followed by the transposed lift from
`T` to `U₂`, by the data of `x ↦ Ψ₁(g⁻¹ x)` and `x ↦ Ψ₂(g⁻¹ x)`, is `χ(det g)` times the composite
for `Ψ₁` and `Ψ₂`. -/
theorem swap_formLift_comp_formLift_modDatum_of_isTameFor
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} {d : InfinitePlace E → ℤ}
    {χ : (𝓞 E ⧸ 𝔪.finitePart)ˣ →* Circle} (hχ : Φ.IsTameFor 𝔪.finitePart ν d χ)
    {hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1}
    (ha : a₁ * a₂ = (circleNormOneAutomorphicCharacter ν hν)⁻¹)
    (g : GL m (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
    (h₁ : (W.pairThetaKernel a₁ b₁ h₄ h₇ hθ₁).IsArrow (U₁.rationalPoints.cutoffMeasure μ₁) ρ₁ ρ
      e₁ e (W.modDatum h𝔪 Ψ₁ v₁))
    (h₁' : (W.pairThetaKernel a₁ b₁ h₄ h₇ hθ₁).IsArrow (U₁.rationalPoints.cutoffMeasure μ₁) ρ₁ ρ
      e₁ e (W.modDatum h𝔪 (fun r ↦ Ψ₁
        (((g⁻¹ : GL m _) : Matrix m m _) ⊗ₖ (1 : Matrix n₁ n₁ _) *ᵥ r)) v₁))
    (h₂ : (W.pairThetaKernel a₂ b₂ h₄ h₇ hθ₂).swap.IsArrow (T.rationalPoints.cutoffMeasure μ) ρ ρ₂
      e e₂ (W.modDatum h𝔪 Ψ₂ v₂))
    (h₂' : (W.pairThetaKernel a₂ b₂ h₄ h₇ hθ₂).swap.IsArrow (T.rationalPoints.cutoffMeasure μ) ρ ρ₂
      e e₂ (W.modDatum h𝔪 (fun r ↦ Ψ₂
        (((g⁻¹ : GL m _) : Matrix m m _) ⊗ₖ (1 : Matrix n₂ n₂ _) *ᵥ r)) v₂)) :
    h₂'.formLift ∘ₗ h₁'.formLift =
      (χ (Units.map (quotientEquivQuotientCompletedIdeal E hχ.ne_bot).symm.toMonoidHom
        (GeneralLinearGroup.det g)) : ℂ) • (h₂.formLift ∘ₗ h₁.formLift) := by
  -- Every `g` is the reduction of an integral point `k`, and `ν(det k) = χ(det g)`.
  obtain ⟨k, rfl⟩ := integralAdelicUnitaryReduction_surjective (Modulus.isConjFree_iff.1 h𝔪) g
  rw [W.swap_formLift_comp_formLift_modDatum h₄ h₇ h𝔪 hθ₁ hθ₂ k.property h₁ h₁' h₂ h₂', ha,
    ← hχ.apply_det_ofFinite t k, InvMemClass.coe_inv, _root_.inv_apply,
    Units.val_inv_eq_inv_val, coe_circleNormOneAutomorphicCharacter_apply,
    smul_inv_smul₀ (Circle.coe_ne_zero _)]

end UpDown

/-! ### Down and up: a transposed lift followed by a lift -/

section DownUp

variable {θ₁ : W.spaceOfData (pairSigns s₁ t) →L[ℂ] ℂ}
  (hθ₁ : IsLatticeInvariant (T.hom U₁).rationalVectors θ₁)
  {θ₂ : W.spaceOfData (pairSigns s₂ t) →L[ℂ] ℂ}
  (hθ₂ : IsLatticeInvariant (T.hom U₂).rationalVectors θ₂)
  {Ψ₁ : (n₁ × m → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
  {Ψ₂ : (n₂ × m → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
  {v₁ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s₁ t))}
  {v₂ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s₂ t))}

/-- **Integral points move through a transposed lift followed by a lift.** For `k ∈ K₀(m)`, the
transposed lift from `U₁` to `T` by the datum of `Ψ₁` followed by the lift from `T` to `U₂` by the
datum of `Ψ₂` is `(b₁ b₂)(det k)⁻¹` times the same composite for `x ↦ Ψ₁(x [k])` and
`x ↦ Ψ₂(x [k])`. -/
theorem formLift_comp_swap_formLift_modDatum {k : finiteAdelicUnitaryGroup E m}
    (hk : k ∈ integralAdelicUnitaryGroup E m)
    (h₁ : (W.pairThetaKernel a₁ b₁ h₄ h₇ hθ₁).swap.IsArrow (U₁.rationalPoints.cutoffMeasure μ₁) ρ₁
      ρ e₁ e (W.modDatum h𝔪 Ψ₁ v₁))
    (h₁' : (W.pairThetaKernel a₁ b₁ h₄ h₇ hθ₁).swap.IsArrow (U₁.rationalPoints.cutoffMeasure μ₁) ρ₁
      ρ e₁ e (W.modDatum h𝔪 (fun r ↦ Ψ₁
        ((1 : Matrix n₁ n₁ _) ⊗ₖ ((integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩ :
          GL m _) : Matrix m m _)ᵀ *ᵥ r)) v₁))
    (h₂ : (W.pairThetaKernel a₂ b₂ h₄ h₇ hθ₂).IsArrow (T.rationalPoints.cutoffMeasure μ) ρ ρ₂
      e e₂ (W.modDatum h𝔪 Ψ₂ v₂))
    (h₂' : (W.pairThetaKernel a₂ b₂ h₄ h₇ hθ₂).IsArrow (T.rationalPoints.cutoffMeasure μ) ρ ρ₂
      e e₂ (W.modDatum h𝔪 (fun r ↦ Ψ₂
        ((1 : Matrix n₂ n₂ _) ⊗ₖ ((integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩ :
          GL m _) : Matrix m m _)ᵀ *ᵥ r)) v₂)) :
    h₂.formLift ∘ₗ h₁.formLift =
      ((b₁ * b₂).val (det E t (ofFinite E t k)) : ℂ)⁻¹ • (h₂'.formLift ∘ₗ h₁'.formLift) := by
  rw [h₁.formLift_comp_formLift_of_eq_smul h₁' h₂ h₂' k
    (by rw [FramedHermitianSpace.ThetaKernel.swap_omega_apply, pairThetaKernel_omega,
      W.pairWeilRep_ofFinite_left_modDatum a₁ b₁ h₄ h₇ h𝔪 hk])
    (by rw [pairThetaKernel_omega, W.pairWeilRep_ofFinite_left_modDatum a₂ b₂ h₄ h₇ h𝔪 hk]),
    Subgroup.coe_mul, _root_.mul_apply, Units.val_mul, mul_inv, mul_comm]

/-- **A transposed lift followed by a lift transforms by a tame character.** Let `ν` be an
automorphic character of `U(1)` tame for `𝔪`, with character `χ` of `(𝒪_E / 𝔪)ˣ`, and suppose
`b₁ b₂ = ν⁻¹`. For `g ∈ GL_m(R_𝔪)`, the transposed lift from `U₁` to `T` followed by the lift from
`T` to `U₂`, by the data of `x ↦ Ψ₁(x g⁻¹)` and `x ↦ Ψ₂(x g⁻¹)`, is `χ(det g)` times the composite
for `Ψ₁` and `Ψ₂`. -/
theorem formLift_comp_swap_formLift_modDatum_of_isTameFor
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} {d : InfinitePlace E → ℤ}
    {χ : (𝓞 E ⧸ 𝔪.finitePart)ˣ →* Circle} (hχ : Φ.IsTameFor 𝔪.finitePart ν d χ)
    {hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1}
    (hb : b₁ * b₂ = (circleNormOneAutomorphicCharacter ν hν)⁻¹)
    (g : GL m (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
    (h₁ : (W.pairThetaKernel a₁ b₁ h₄ h₇ hθ₁).swap.IsArrow (U₁.rationalPoints.cutoffMeasure μ₁) ρ₁
      ρ e₁ e (W.modDatum h𝔪 Ψ₁ v₁))
    (h₁' : (W.pairThetaKernel a₁ b₁ h₄ h₇ hθ₁).swap.IsArrow (U₁.rationalPoints.cutoffMeasure μ₁) ρ₁
      ρ e₁ e (W.modDatum h𝔪 (fun r ↦ Ψ₁
        ((1 : Matrix n₁ n₁ _) ⊗ₖ ((g⁻¹ : GL m _) : Matrix m m _)ᵀ *ᵥ r)) v₁))
    (h₂ : (W.pairThetaKernel a₂ b₂ h₄ h₇ hθ₂).IsArrow (T.rationalPoints.cutoffMeasure μ) ρ ρ₂
      e e₂ (W.modDatum h𝔪 Ψ₂ v₂))
    (h₂' : (W.pairThetaKernel a₂ b₂ h₄ h₇ hθ₂).IsArrow (T.rationalPoints.cutoffMeasure μ) ρ ρ₂
      e e₂ (W.modDatum h𝔪 (fun r ↦ Ψ₂
        ((1 : Matrix n₂ n₂ _) ⊗ₖ ((g⁻¹ : GL m _) : Matrix m m _)ᵀ *ᵥ r)) v₂)) :
    h₂'.formLift ∘ₗ h₁'.formLift =
      (χ (Units.map (quotientEquivQuotientCompletedIdeal E hχ.ne_bot).symm.toMonoidHom
        (GeneralLinearGroup.det g)) : ℂ) • (h₂.formLift ∘ₗ h₁.formLift) := by
  -- `g⁻¹` is the reduction of an integral point `k`, and `ν(det k) = χ(det g⁻¹)`.
  have h_det : GeneralLinearGroup.det g = (GeneralLinearGroup.det g⁻¹)⁻¹ := by
    rw [map_inv, inv_inv]
  rw [h_det]
  clear h_det
  revert h₁' h₂'
  generalize g⁻¹ = g'
  intro h₁' h₂'
  obtain ⟨k, rfl⟩ := integralAdelicUnitaryReduction_surjective (Modulus.isConjFree_iff.1 h𝔪) g'
  rw [W.formLift_comp_swap_formLift_modDatum h₄ h₇ h𝔪 hθ₁ hθ₂ k.property h₁ h₁' h₂ h₂', hb,
    map_inv, map_inv, ← hχ.apply_det_ofFinite t k, InvMemClass.coe_inv, _root_.inv_apply,
    Units.val_inv_eq_inv_val, coe_circleNormOneAutomorphicCharacter_apply, Circle.coe_inv,
    smul_inv_smul₀ (inv_ne_zero (Circle.coe_ne_zero _))]

end DownUp

end TauCeti.WeilData
