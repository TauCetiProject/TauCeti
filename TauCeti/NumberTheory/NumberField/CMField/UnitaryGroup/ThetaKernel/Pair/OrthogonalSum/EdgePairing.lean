/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Edge.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Pairing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Seesaw
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.RankOne
import TauCeti.Analysis.HeisenbergModel.Fock.Moment.Line
import TauCeti.Algebra.MvPolynomial.Supported
import TauCeti.Algebra.GroupWithZero.Pi

/-!
# Pairing along the two sides of a square of theta lifts

For framed hermitian spaces `U₁`, `U₂`, and two possible intermediate spaces, the four edges
of the square give two paths from `U₁` to `U₂`. Each path composes a lift and a transposed lift,
in either order. The theta integrals of `U₁ ⊕ U₂` against forms compute pairings with the
composite lifts.

* `exists_integral_mul_mul_thetaIntegral_sum_left_eq_mul_integral_mul_formLift_comp_formLift`
  handles the lift followed by the transposed lift. For a fixed Fock vector with finite moments,
  the multiplier is uniform
  over the character family, conjugation-free moduli of nonempty support, and point data whose
  transposed matrices have left inverses.
* `exists_norm_eq_one_integral_thetaIntegral_sum_right_eq_mul_integral_mul_formLift_comp_formLift`
  handles the transposed lift followed by the lift, with a uniform multiplier of modulus one.

## Attribution

Adapted from `New.Exchange.integral_upIntegrand`, `New.Exchange.integral_downIntegrand`,
`New.Exchange.exists_integral_upIntegrand_polyVector_eq_mul`,
`New.Exchange.exists_integral_upIntegrand_eq_mul_integral_lift` and
`New.Exchange.integral_transposedLift_mul_transposedLift` in
`src/New/Determinant/Exchange/OneSquare.lean` of leanprover-community/riemann-hypothesis
(commit `bc0e48a9c6`, Apache 2.0, descended from lsernau/grh-lean).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

open ReproducingModel FramedHermitianSpace adelicUnitaryGroup

namespace WeilData

open FramedHermitianSpace.ThetaKernel

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

private theorem continuous_detCharacter {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (δ : normOneAutomorphicCharacters E) :
    Continuous (fun g : adelicUnitaryGroup E s ↦ (δ.val (det E s g) : ℂ)) :=
  Units.continuous_val.comp
    (δ.val.continuous.comp (adelicUnitaryGroup.continuous_det (E := E) (s := s)))

private theorem hasRapidDecay_mul_detCharacter {n : Type*} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {U : FramedHermitianSpace E s} {f : adelicUnitaryGroup E s → ℂ}
    (hf : U.HasRapidDecay f) (δ : normOneAutomorphicCharacters E) :
    U.HasRapidDecay (f * fun g ↦ (δ.val (det E s g) : ℂ)) :=
  hf.mul (hasModerateGrowth_of_norm_le 1 fun g ↦ by simp)

variable [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

local notation "Residue[" 𝔪 "]" => integralAdeles (𝓞 E) E ⧸ completedIdeal E (Modulus.finitePart 𝔪)

section Up

variable {n₁ n₂ m : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m]
  [DecidableEq m] {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {t : m → ℤˣ}
  {U₁ : FramedHermitianSpace E s₁} {U₂ : FramedHermitianSpace E s₂} {T : FramedHermitianSpace E t}
  {θ : W.spaceOfData (pairSigns t (Sum.elim s₁ s₂)) →L[ℂ] ℂ}
  {θ₁ : W.spaceOfData (pairSigns t s₁) →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns t s₂) →L[ℂ] ℂ}
  {η : Measure (((m × (n₁ ⊕ n₂) → InfiniteAdeleRing E) ×
    (m × (n₁ ⊕ n₂) → 𝔸ᶠ[E])) ⧸ ((U₁.sum U₂).hom T).rationalVectors.range)}
  {η₁ : Measure (((m × n₁ → InfiniteAdeleRing E) × (m × n₁ → 𝔸ᶠ[E])) ⧸
    (U₁.hom T).rationalVectors.range)}
  {η₂ : Measure (((m × n₂ → InfiniteAdeleRing E) × (m × n₂ → 𝔸ᶠ[E])) ⧸
    (U₂.hom T).rationalVectors.range)}
  [IsProbabilityMeasure η] [η.IsAddRightInvariant]
  [IsProbabilityMeasure η₁] [η₁.IsAddRightInvariant]
  [IsProbabilityMeasure η₂] [η₂.IsAddRightInvariant]
  (hθ : IsThetaFunctional ((U₁.sum U₂).hom T).rationalVectors η θ)
  (hθ₁ : IsThetaFunctional (U₁.hom T).rationalVectors η₁ θ₁)
  (hθ₂ : IsThetaFunctional (U₂.hom T).rationalVectors η₂ θ₂)

include hθ hθ₁ hθ₂ in
open Classical in
private theorem exists_modKernel_sum_left_point_factor :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a₁ a₂ b₁ b₂ δ : normOneAutomorphicCharacters E),
      b₂ * δ = b₁ → ∀ (𝔪 : Modulus E) (h𝔪 : 𝔪.IsConjFree)
        (x : m × (n₁ ⊕ n₂) → Residue[𝔪])
        (Q₁ : MvPolynomial (InfinitePlace E × m × n₁) ℂ)
        (Q₂ : MvPolynomial (InfinitePlace E × m × n₂) ℂ) g₁ g₂ h,
        (δ.val (det E s₂ g₂) : ℂ) * W.modKernel (a₁ * a₂) b₁ h₄ h₇ θ h𝔪 (Pi.single x 1)
            (MvPolynomial.rename (Prod.map id (Prod.map id Sum.inl)) Q₁ *
              MvPolynomial.rename (Prod.map id (Prod.map id Sum.inr)) Q₂)
            (sumHom E s₁ s₂ (g₁, g₂), h) =
          c * (W.modKernel a₁ b₁ h₄ h₇ θ₁ h𝔪 (Pi.single (x ∘ Prod.map id Sum.inl) 1) Q₁ (g₁, h) *
            W.modKernel a₂ b₂ h₄ h₇ θ₂ h𝔪 (Pi.single (x ∘ Prod.map id Sum.inr) 1) Q₂ (g₂, h)) := by
  obtain ⟨c, hc, h_product⟩ := W.exists_norm_eq_one_modKernel_sum_left h₄ h₇ hθ hθ₁ hθ₂
  refine ⟨c, hc, fun a₁ a₂ b₁ b₂ δ hb 𝔪 h𝔪 x Q₁ Q₂ g₁ g₂ h ↦ ?_⟩
  let ψ₁ : (m × n₁ → Residue[𝔪]) → ℂ := Pi.single (x ∘ Prod.map id Sum.inl) 1
  let ψ₂ : (m × n₂ → Residue[𝔪]) → ℂ := Pi.single (x ∘ Prod.map id Sum.inr) 1
  have hp := h_product a₁ a₂ b₁ 𝔪 h𝔪 ψ₁ ψ₂ Q₁ Q₂ g₁ g₂ h
  have h_point : (fun y ↦ ψ₁ (y ∘ Prod.map id Sum.inl) * ψ₂ (y ∘ Prod.map id Sum.inr)) =
      Pi.single x 1 :=
    Pi.single_mul_single_comp (l := Prod.map id Sum.inl) (r := Prod.map id Sum.inr)
      (fun ⟨j, k⟩ ↦ match k with
        | .inl k => Or.inl ⟨(j, k), rfl⟩
        | .inr k => Or.inr ⟨(j, k), rfl⟩) x
  rw [h_point] at hp
  have ht : (δ.val (det E s₂ g₂) : ℂ) * W.modKernel a₂ b₁ h₄ h₇ θ₂ h𝔪 ψ₂ Q₂ (g₂, h) =
      W.modKernel a₂ b₂ h₄ h₇ θ₂ h𝔪 ψ₂ Q₂ (g₂, h) := by
    rw [← hb, ← mul_one a₂, W.modKernel_twist, ← mul_assoc]
    simp
  rw [hp, ← ht]
  ring

variable
  [MeasurableSpace (adelicUnitaryGroup E s₁)] [OpensMeasurableSpace (adelicUnitaryGroup E s₁)]
  [MeasurableSpace (adelicUnitaryGroup E s₂)] [OpensMeasurableSpace (adelicUnitaryGroup E s₂)]
  [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s₁)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s₁)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s₂)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s₂)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)] [BorelSpace (infiniteAdelicUnitaryGroup E t)]
  {μ₁ : Measure (adelicUnitaryGroup E s₁)} [IsFiniteMeasure μ₁]
  {μ₂ : Measure (adelicUnitaryGroup E s₂)} [IsFiniteMeasure μ₂]
  [Countable T.rationalPoints] {μ : Measure (adelicUnitaryGroup E t)} [SFinite μ]
  [μ.IsMulRightInvariant] [SMulInvariantMeasure T.rationalPoints (adelicUnitaryGroup E t) μ]
  [HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E t)]
  [IsFiniteMeasure (T.rationalPoints.cutoffMeasure μ)]
  {ρ₁ : Measure (infiniteAdelicUnitaryGroup E s₁)} {ρ₂ : Measure (infiniteAdelicUnitaryGroup E s₂)}
  {ρ : Measure (infiniteAdelicUnitaryGroup E t)} [SFinite ρ]
  [ρ.IsMulLeftInvariant] [ρ.IsInvInvariant]
  {e₁ : infiniteAdelicUnitaryGroup E s₁ → ℂ} {e₂ : infiniteAdelicUnitaryGroup E s₂ → ℂ}
  {e : infiniteAdelicUnitaryGroup E t → ℂ}
  {P₁ : MvPolynomial (InfinitePlace E × m × n₁) ℂ} {P₂ : MvPolynomial (InfinitePlace E × m × n₂) ℂ}

private theorem mem_rename_column_blocks_mul {v m n₁ n₂ : Type*}
    (P : MvPolynomial (v × m × (n₁ ⊕ n₂)) ℂ) :
    P ∈ (MvPolynomial.rename (R := ℂ)
        (Prod.map id (Prod.map id (Sum.inl : n₁ → n₁ ⊕ n₂)) : v × m × n₁ → _)).range.toSubmodule *
      (MvPolynomial.rename (R := ℂ)
        (Prod.map id (Prod.map id (Sum.inr : n₂ → n₁ ⊕ n₂)) :
          v × m × n₂ → _)).range.toSubmodule := by
  have hvars : Set.range (Prod.map id (Prod.map id (Sum.inl : n₁ → n₁ ⊕ n₂)) : v × m × n₁ → _) ∪
      Set.range (Prod.map id (Prod.map id (Sum.inr : n₂ → n₁ ⊕ n₂)) : v × m × n₂ → _) =
      Set.univ := by
    ext ⟨a, l, k⟩
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    cases k with
    | inl k => exact Or.inl ⟨(a, l, k), rfl⟩
    | inr k => exact Or.inr ⟨(a, l, k), rfl⟩
  rw [MvPolynomial.toSubmodule_range_rename_mul_range_rename hvars]
  exact Submodule.mem_top

omit [IsProbabilityMeasure η] [η.IsAddRightInvariant] [IsProbabilityMeasure η₁]
  [η₁.IsAddRightInvariant] [IsProbabilityMeasure η₂] [η₂.IsAddRightInvariant] in
open Classical in
private theorem integral_thetaIntegral_sum_left_column_product {I : Type*}
    {δ a₁ b₁ a₂ b₂ : I → normOneAutomorphicCharacters E}
    (hE₁ : W.IsPairEdge h₄ h₇ a₁ b₁ hθ₁.isLatticeInvariant μ₁ (T.rationalPoints.cutoffMeasure μ)
      ρ₁ ρ e₁ e P₁)
    (hE₂ : W.IsPairEdge h₄ h₇ a₂ b₂ hθ₂.isLatticeInvariant μ₂ (T.rationalPoints.cutoffMeasure μ)
      ρ₂ ρ (star e₂) (star e) P₂)
    (i : I) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    (x : m × (n₁ ⊕ n₂) → Residue[𝔪])
    (hx : ∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪], L * (of (Function.curry x))ᵀ = 1)
    (y₁ : (U₁.formsOfType ρ₁ e₁).toSubmodule) (y₂ : (U₂.formsOfType ρ₂ (star e₂)).toSubmodule)
    (Q₁ : MvPolynomial (InfinitePlace E × m × n₁) ℂ)
    (Q₂ : MvPolynomial (InfinitePlace E × m × n₂) ℂ)
    (phase : ℂ) {α β : infiniteAdelicUnitaryGroup E t → ℂ}
    (hα : Integrable α ρ) (hβ : Integrable β ρ)
    (ψ₁ : (m × n₁ → Residue[𝔪]) → ℂ) (ψ₂ : (m × n₂ → Residue[𝔪]) → ℂ)
    (h_lift₁ : (W.pairThetaKernel (a₁ i) (b₁ i) h₄ h₇ hθ₁.isLatticeInvariant).lift μ₁
        (W.modDatum h𝔪 ψ₁ (Fock.polyVector _ Q₁)) y₁.val =
      infiniteConv ρ α ((hE₁.isArrow i h𝔪 ψ₁).formLift y₁).val)
    (h_lift₂ : (W.pairThetaKernel (a₂ i) (b₂ i) h₄ h₇ hθ₂.isLatticeInvariant).lift μ₂
        (W.modDatum h𝔪 ψ₂ (Fock.polyVector _ Q₂)) y₂.val =
      infiniteConv ρ β ((hE₂.isArrow i h𝔪 ψ₂).formLift y₂).val)
    (h_factor : ∀ g₁ g₂ h,
      ((δ i).val (det E s₂ g₂) : ℂ) * W.modKernel (a₁ i * a₂ i) (b₁ i) h₄ h₇ θ h𝔪 (Pi.single x 1)
          (MvPolynomial.rename (Prod.map id (Prod.map id Sum.inl)) Q₁ *
            MvPolynomial.rename (Prod.map id (Prod.map id Sum.inr)) Q₂)
          (sumHom E s₁ s₂ (g₁, g₂), h) =
        phase * (W.modKernel (a₁ i) (b₁ i) h₄ h₇ θ₁ h𝔪 ψ₁ Q₁ (g₁, h) *
          W.modKernel (a₂ i) (b₂ i) h₄ h₇ θ₂ h𝔪 ψ₂ Q₂ (g₂, h))) :
    ∫ g, y₁.val g.1 * (y₂.val g.2 * ((δ i).val (det E s₂ g.2) : ℂ)) *
        (W.pairThetaKernel (a₁ i * a₂ i) (b₁ i) h₄ h₇ hθ.isLatticeInvariant).thetaIntegral
          (T.rationalPoints.cutoffMeasure μ)
          (W.modDatum h𝔪 (Pi.single x 1) (Fock.polyVector _
            (MvPolynomial.rename (Prod.map id (Prod.map id Sum.inl)) Q₁ *
              MvPolynomial.rename (Prod.map id (Prod.map id Sum.inr)) Q₂)))
          (sumHom E s₁ s₂ g) ∂μ₁.prod μ₂ =
      (phase * ∫ x, ∫ y, β x * α y * (conj (e (x⁻¹ * y)) / e 1) ∂ρ ∂ρ) *
        ∫ h, ((hE₂.isArrow i h𝔪 ψ₂).formLift y₂).val h *
          ((hE₁.isArrow i h𝔪 ψ₁).formLift y₁).val h ∂T.rationalPoints.cutoffMeasure μ := by
  let Q := MvPolynomial.rename (Prod.map id (Prod.map id Sum.inl)) Q₁ *
    MvPolynomial.rename (Prod.map id (Prod.map id Sum.inr)) Q₂
  have hsupp (y : m × (n₁ ⊕ n₂) → Residue[𝔪])
      (hy : (Pi.single x 1 : (m × (n₁ ⊕ n₂) → Residue[𝔪]) → ℂ) y ≠ 0) :
      ∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪], L * (of (Function.curry y))ᵀ = 1 := by
    have heq : y = x := of_not_not fun h ↦ hy (Pi.single_eq_of_ne h 1)
    simpa only [heq] using hx
  have h_bound := W.isTargetBounded_modDatum_of_transpose h₄ h₇ (a₁ i * a₂ i) (b₁ i)
    hθ.isLatticeInvariant h𝔪 h𝔪_ne hsupp
    (Fock.hasFiniteMoments_polyVector Q)
  have hf₁ := (hE₁.isArrow i h𝔪 ψ₁).hasRapidDecay y₁
  have hf₂ := hasRapidDecay_mul_detCharacter ((hE₂.isArrow i h𝔪 ψ₂).hasRapidDecay y₂) (δ i)
  have hm₂ := (y₂.val.continuous.mul (continuous_detCharacter (s := s₂) (δ i))).aestronglyMeasurable
    (μ := μ₂)
  have h_seesaw := h_bound.integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_lift_mul_lift
    (ν := T.rationalPoints.cutoffMeasure μ) (μ₁ := μ₁) (μ₂ := μ₂)
    (Θ₁ := W.pairThetaKernel (a₁ i) (b₁ i) h₄ h₇ hθ₁.isLatticeInvariant)
    (Θ₂ := W.pairThetaKernel (a₂ i) (b₂ i) h₄ h₇ hθ₂.isLatticeInvariant)
    (φ₁ := W.modDatum h𝔪 ψ₁ (Fock.polyVector _ Q₁))
    (φ₂ := W.modDatum h𝔪 ψ₂ (Fock.polyVector _ Q₂))
    phase (fun g₁ g₂ h ↦ by simpa only [modKernel_apply, pairTheta_apply, pairThetaKernel_theta,
      pairThetaKernel_omega] using h_factor g₁ g₂ h)
    hf₁ y₁.val.continuous.aestronglyMeasurable hf₂ hm₂
  rw [h_seesaw, h_lift₁, h_lift₂, mul_assoc]
  congr 1
  calc
    _ = ∫ h, infiniteConv ρ β ((hE₂.isArrow i h𝔪 ψ₂).formLift y₂).val h *
        infiniteConv ρ α ((hE₁.isArrow i h𝔪 ψ₁).formLift y₁).val h
          ∂T.rationalPoints.cutoffMeasure μ :=
      integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    _ = _ := integral_infiniteConv_mul_infiniteConv (μ := μ)
      hE₂.isCuspKernel_target_of_star.toIsIdempotentKernel
      ((hE₂.isArrow i h𝔪 ψ₂).formLift y₂).prop ((hE₁.isArrow i h𝔪 ψ₁).formLift y₁).prop hβ hα

open Classical in
/-- For two edges with conjugate target types, pairing the theta integral of the orthogonal sum
against two forms gives a scalar times their pairing along the two lifts. For a Fock vector with
finite moments, the scalar is uniform over the character family, conjugation-free moduli of
nonempty support, and point data whose transposed matrices have left inverses. -/
theorem exists_integral_mul_mul_thetaIntegral_sum_left_eq_mul_integral_mul_formLift_comp_formLift
    {I : Type*}
    {δ a₁ b₁ a₂ b₂ : I → normOneAutomorphicCharacters E}
    (hb : ∀ i, b₂ i * δ i = b₁ i)
    (hE₁ : W.IsPairEdge h₄ h₇ a₁ b₁ hθ₁.isLatticeInvariant μ₁ (T.rationalPoints.cutoffMeasure μ)
      ρ₁ ρ e₁ e P₁)
    (hE₂ : W.IsPairEdge h₄ h₇ a₂ b₂ hθ₂.isLatticeInvariant μ₂ (T.rationalPoints.cutoffMeasure μ)
      ρ₂ ρ (star e₂) (star e) P₂)
    {w : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t (Sum.elim s₁ s₂)))}
    (hw : Fock.HasFiniteMoments w) :
    ∃ κ : ℂ, ∀ (i : I) (𝔪 : Modulus E) (h𝔪 : 𝔪.IsConjFree), 𝔪.support.Nonempty →
      ∀ (x : m × (n₁ ⊕ n₂) → Residue[𝔪]),
      (∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪], L * (of (Function.curry x))ᵀ = 1) →
      ∀ (y₁ : (U₁.formsOfType ρ₁ e₁).toSubmodule)
        (y₂ : (U₂.formsOfType ρ₂ (star e₂)).toSubmodule),
        ∫ g, y₁.val g.1 * (y₂.val g.2 * ((δ i).val (det E s₂ g.2) : ℂ)) *
            (W.pairThetaKernel (a₁ i * a₂ i) (b₁ i) h₄ h₇ hθ.isLatticeInvariant).thetaIntegral
              (T.rationalPoints.cutoffMeasure μ) (W.modDatum h𝔪 (Pi.single x 1) w)
              (sumHom E s₁ s₂ g) ∂μ₁.prod μ₂ =
          κ * ∫ g, y₂.val g *
            (((hE₂.isArrow_swap i h𝔪 (Pi.single (x ∘ Prod.map id Sum.inr) 1)).formLift ∘ₗ
              (hE₁.isArrow i h𝔪 (Pi.single (x ∘ Prod.map id Sum.inl) 1)).formLift) y₁).val g
            ∂μ₂ := by
  have : SFinite (μ₁.prod μ₂) := Measure.prod.instSFinite (μ := μ₁) (ν := μ₂)
  let ν := T.rationalPoints.cutoffMeasure μ
  let χ (i : I) (g : adelicUnitaryGroup E s₂) : ℂ := (δ i).val (det E s₂ g)
  let Θ (i : I) := W.pairThetaKernel (a₁ i * a₂ i) (b₁ i) h₄ h₇ hθ.isLatticeInvariant
  -- Moment approximation uses one index for the character, modulus, point datum and forms.
  let Moduli := {𝔪 : Modulus E // 𝔪.IsConjFree ∧ 𝔪.support.Nonempty}
  let Case := Σ a : I × Moduli,
    {x : m × (n₁ ⊕ n₂) → Residue[a.2.val] //
      ∃ L : Matrix m (n₁ ⊕ n₂) Residue[a.2.val], L * (of (Function.curry x))ᵀ = 1} ×
    (U₁.formsOfType ρ₁ e₁).toSubmodule × (U₂.formsOfType ρ₂ (star e₂)).toSubmodule
  let left (j : Case) :=
    (hE₁.isArrow j.1.1 j.1.2.prop.1
      (Pi.single (j.2.1.val ∘ Prod.map id Sum.inl) 1)).formLift j.2.2.1
  let right (j : Case) :=
    (hE₂.isArrow j.1.1 j.1.2.prop.1
      (Pi.single (j.2.1.val ∘ Prod.map id Sum.inr) 1)).formLift j.2.2.2
  let path (j : Case) : ℂ := ∫ h, (right j).val h * (left j).val h ∂ν
  let F (j : Case) (v : Fock.FockSpace
      (Fock.blockSign (InfinitePlace E) (pairSigns t (Sum.elim s₁ s₂))))
      (q : (adelicUnitaryGroup E s₁ × adelicUnitaryGroup E s₂) × adelicUnitaryGroup E t) : ℂ :=
    j.2.2.1.val q.1.1 * (j.2.2.2.val q.1.2 * χ j.1.1 q.1.2) *
      W.pairTheta (a₁ j.1.1 * a₂ j.1.1) (b₁ j.1.1) h₄ h₇ θ
        (W.modDatum j.1.2.prop.1 (Pi.single j.2.1.val 1) v) (sumHom E s₁ s₂ q.1, q.2)
  have h₁ (j : Case) : U₁.HasRapidDecay (j.2.2.1.val : adelicUnitaryGroup E s₁ → ℂ) :=
    (hE₁.isArrow j.1.1 j.1.2.prop.1 0).hasRapidDecay j.2.2.1
  have h₂ (j : Case) : U₂.HasRapidDecay (j.2.2.2.val * χ j.1.1 : adelicUnitaryGroup E s₂ → ℂ) :=
    hasRapidDecay_mul_detCharacter ((hE₂.isArrow j.1.1 j.1.2.prop.1 0).hasRapidDecay j.2.2.2)
      (δ j.1.1)
  have h₁m (j : Case) : AEStronglyMeasurable (⇑j.2.2.1.val) μ₁ :=
    j.2.2.1.val.continuous.aestronglyMeasurable
  have h₂m (j : Case) :
      AEStronglyMeasurable ((j.2.2.2.val : adelicUnitaryGroup E s₂ → ℂ) * χ j.1.1) μ₂ :=
    (j.2.2.2.val.continuous.mul (continuous_detCharacter (δ j.1.1))).aestronglyMeasurable
  have hsupp (j : Case) (x : m × (n₁ ⊕ n₂) → Residue[j.1.2.val])
      (hx : (Pi.single j.2.1.val 1 : (m × (n₁ ⊕ n₂) → Residue[j.1.2.val]) → ℂ) x ≠ 0) :
      ∃ L : Matrix m (n₁ ⊕ n₂) Residue[j.1.2.val], L * (of (Function.curry x))ᵀ = 1 :=
    (of_not_not fun h ↦ hx (Pi.single_eq_of_ne h 1) : x = j.2.1.val).symm ▸ j.2.1.prop
  have h_bound (j : Case) {v} (hv : Fock.HasFiniteMoments v) :=
    W.isTargetBounded_modDatum_of_transpose h₄ h₇ (a₁ j.1.1 * a₂ j.1.1) (b₁ j.1.1)
      hθ.isLatticeInvariant j.1.2.prop.1 j.1.2.prop.2 (hsupp j) hv
  have h_int (j : Case) {v} (hv : Fock.HasFiniteMoments v) :
      Integrable (F j v) ((μ₁.prod μ₂).prod ν) := by
    simpa only [F, Pi.mul_apply, pairThetaKernel_omega, pairThetaKernel_theta, pairTheta_apply]
      using (h_bound j hv).integrable_mul_mul_sumHom ν (h₁ j) (h₁m j) (h₂ j) (h₂m j)
  have h_fubini (j : Case) {v} (hv : Fock.HasFiniteMoments v) :
      ∫ q, F j v q ∂(μ₁.prod μ₂).prod ν =
        ∫ g, j.2.2.1.val g.1 * (j.2.2.2.val g.2 * χ j.1.1 g.2) *
          (Θ j.1.1).thetaIntegral ν (W.modDatum j.1.2.prop.1 (Pi.single j.2.1.val 1) v)
            (sumHom E s₁ s₂ g) ∂μ₁.prod μ₂ := by
    rw [integral_prod _ (h_int j hv)]
    simp only [F, Θ, thetaIntegral_def, pairThetaKernel_omega, pairThetaKernel_theta,
      pairTheta_apply, integral_const_mul]
  obtain ⟨phase, -, h_factor⟩ := W.exists_modKernel_sum_left_point_factor h₄ h₇ hθ hθ₁ hθ₂
  -- Products of polynomials in the separate column blocks span all polynomials.
  have h_poly (P : MvPolynomial (InfinitePlace E × m × (n₁ ⊕ n₂)) ℂ) :
      ∃ r : ℂ, ∀ j : Case, ∫ q, F j (Fock.polyVector _ P) q ∂(μ₁.prod μ₂).prod ν = r * path j := by
    refine Submodule.mul_induction_on (mem_rename_column_blocks_mul P) ?_ ?_
    · rintro _ ⟨Q₁, rfl⟩ _ ⟨Q₂, rfl⟩
      obtain ⟨α, hα, h_lift₁⟩ := hE₁.exists_lift_eq_infiniteConv Q₁
      obtain ⟨β, hβ, h_lift₂⟩ := hE₂.exists_lift_eq_infiniteConv Q₂
      let r := ∫ x, ∫ y, β x * α y * (conj (e (x⁻¹ * y)) / e 1) ∂ρ ∂ρ
      refine ⟨phase * r, fun j ↦ ?_⟩
      let x := j.2.1.val
      let ψ₁ : (m × n₁ → Residue[j.1.2.val]) → ℂ :=
        Pi.single (x ∘ Prod.map id Sum.inl) 1
      let ψ₂ : (m × n₂ → Residue[j.1.2.val]) → ℂ :=
        Pi.single (x ∘ Prod.map id Sum.inr) 1
      have h₁conv := h_lift₁ j.1.1 j.1.2.prop.1 ψ₁ j.2.2.1
      have h₂conv := h_lift₂ j.1.1 j.1.2.prop.1 ψ₂ j.2.2.2
      rw [← (hE₁.isArrow j.1.1 j.1.2.prop.1 ψ₁).coe_formLift] at h₁conv
      rw [← (hE₂.isArrow j.1.1 j.1.2.prop.1 ψ₂).coe_formLift] at h₂conv
      rw [h_fubini j (Fock.hasFiniteMoments_polyVector _)]
      exact W.integral_thetaIntegral_sum_left_column_product h₄ h₇ hθ hθ₁ hθ₂ hE₁ hE₂ j.1.1
        j.1.2.prop.1 j.1.2.prop.2 x j.2.1.prop j.2.2.1 j.2.2.2 Q₁ Q₂ phase hα hβ ψ₁ ψ₂
        h₁conv h₂conv (h_factor _ _ _ _ _ (hb j.1.1) _ j.1.2.prop.1 x Q₁ Q₂)
    · rintro Q Q' ⟨r, hr⟩ ⟨r', hr'⟩
      refine ⟨r + r', fun j ↦ ?_⟩
      rw [add_mul, ← hr j, ← hr' j, ← integral_add
        (h_int j (Fock.hasFiniteMoments_polyVector Q))
        (h_int j (Fock.hasFiniteMoments_polyVector Q'))]
      simp only [F, map_add, modDatum_add_right, pairTheta_add, mul_add]
  -- The moment bound passes the common scalar relation from polynomial vectors to w.
  obtain ⟨κ, hκ⟩ := Fock.exists_eq_mul_of_forall_polyVector (ρ := path)
    (Λ := fun j v ↦ ∫ q, F j v q ∂(μ₁.prod μ₂).prod ν)
    (fun j ↦ W.exists_norm_integral_mul_mul_pairTheta_modDatum_sub_le
      (a₁ j.1.1 * a₂ j.1.1) (b₁ j.1.1) h₄ h₇ j.1.2.prop.1 j.1.2.prop.2 hθ.isLatticeInvariant
      (hsupp j) (h₁ j) (h₂ j) μ₁ μ₂ ν (h₁m j) (h₂m j)) h_poly hw
  refine ⟨κ, fun i 𝔪 h𝔪 h𝔪_ne x hx y₁ y₂ ↦ ?_⟩
  let j : Case := ⟨⟨i, ⟨𝔪, h𝔪, h𝔪_ne⟩⟩, ⟨x, hx⟩, y₁, y₂⟩
  rw [← h_fubini j hw, hκ j]
  congr 1
  have h_adj := (hE₂.isArrow i h𝔪 (Pi.single (x ∘ Prod.map id Sum.inr) 1))
    |>.integral_mul_formLift_swap (hE₂.isArrow_swap i h𝔪 _) y₂ (left j)
  calc
    path j = ∫ h, (left j).val h * (right j).val h ∂ν :=
      integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    _ = _ := h_adj

end Up

section Down

variable {n₁ n₂ m : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m]
  [DecidableEq m] {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {t : m → ℤˣ}
  {U₁ : FramedHermitianSpace E s₁} {U₂ : FramedHermitianSpace E s₂} {T : FramedHermitianSpace E t}
  {θ : W.spaceOfData (pairSigns (Sum.elim s₁ s₂) t) →L[ℂ] ℂ}
  {θ₁ : W.spaceOfData (pairSigns s₁ t) →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns s₂ t) →L[ℂ] ℂ}
  {η : Measure ((((n₁ ⊕ n₂) × m → InfiniteAdeleRing E) ×
    ((n₁ ⊕ n₂) × m → 𝔸ᶠ[E])) ⧸ (T.hom (U₁.sum U₂)).rationalVectors.range)}
  {η₁ : Measure (((n₁ × m → InfiniteAdeleRing E) × (n₁ × m → 𝔸ᶠ[E])) ⧸
    (T.hom U₁).rationalVectors.range)}
  {η₂ : Measure (((n₂ × m → InfiniteAdeleRing E) × (n₂ × m → 𝔸ᶠ[E])) ⧸
    (T.hom U₂).rationalVectors.range)}
  [IsProbabilityMeasure η] [η.IsAddRightInvariant]
  [IsProbabilityMeasure η₁] [η₁.IsAddRightInvariant]
  [IsProbabilityMeasure η₂] [η₂.IsAddRightInvariant]
  (hθ : IsThetaFunctional (T.hom (U₁.sum U₂)).rationalVectors η θ)
  (hθ₁ : IsThetaFunctional (T.hom U₁).rationalVectors η₁ θ₁)
  (hθ₂ : IsThetaFunctional (T.hom U₂).rationalVectors η₂ θ₂)

include hθ hθ₁ hθ₂ in
open Classical in
private theorem exists_modKernel_sum_right_point_factor :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (b₁ b₂ a₁ a₂ δ : normOneAutomorphicCharacters E),
      b₁ * δ = b₂ → ∀ (𝔪 : Modulus E) (h𝔪 : 𝔪.IsConjFree)
        (x : (n₁ ⊕ n₂) × m → Residue[𝔪])
        (Q₁ : MvPolynomial (InfinitePlace E × n₁ × m) ℂ)
        (Q₂ : MvPolynomial (InfinitePlace E × n₂ × m) ℂ) g₁ g₂ h,
        (δ.val (det E s₂ g₂) : ℂ) * W.modKernel b₁ (a₁ * a₂) h₄ h₇ θ h𝔪 (Pi.single x 1)
            (MvPolynomial.rename (Prod.map id (Prod.map Sum.inl id)) Q₁ *
              MvPolynomial.rename (Prod.map id (Prod.map Sum.inr id)) Q₂)
            (h, sumHom E s₁ s₂ (g₁, g₂)) =
          c * (W.modKernel b₁ a₁ h₄ h₇ θ₁ h𝔪 (Pi.single (x ∘ Prod.map Sum.inl id) 1) Q₁ (h, g₁) *
            W.modKernel b₂ a₂ h₄ h₇ θ₂ h𝔪 (Pi.single (x ∘ Prod.map Sum.inr id) 1) Q₂ (h, g₂)) := by
  obtain ⟨c, hc, h_product⟩ := W.exists_norm_eq_one_modKernel_sum_right h₄ h₇ hθ hθ₁ hθ₂
  refine ⟨c, hc, fun b₁ b₂ a₁ a₂ δ hb 𝔪 h𝔪 x Q₁ Q₂ g₁ g₂ h ↦ ?_⟩
  let ψ₁ : (n₁ × m → Residue[𝔪]) → ℂ := Pi.single (x ∘ Prod.map Sum.inl id) 1
  let ψ₂ : (n₂ × m → Residue[𝔪]) → ℂ := Pi.single (x ∘ Prod.map Sum.inr id) 1
  have hp := h_product b₁ a₁ a₂ 𝔪 h𝔪 ψ₁ ψ₂ Q₁ Q₂ h g₁ g₂
  have h_point : (fun y ↦ ψ₁ (y ∘ Prod.map Sum.inl id) * ψ₂ (y ∘ Prod.map Sum.inr id)) =
      Pi.single x 1 :=
    Pi.single_mul_single_comp (l := Prod.map Sum.inl id) (r := Prod.map Sum.inr id)
      (fun ⟨j, k⟩ ↦ match j with
        | .inl j => Or.inl ⟨(j, k), rfl⟩
        | .inr j => Or.inr ⟨(j, k), rfl⟩) x
  rw [h_point] at hp
  have ht : W.modKernel b₂ a₂ h₄ h₇ θ₂ h𝔪 ψ₂ Q₂ (h, g₂) =
      (δ.val (det E s₂ g₂) : ℂ) * W.modKernel b₁ a₂ h₄ h₇ θ₂ h𝔪 ψ₂ Q₂ (h, g₂) := by
    rw [← hb, ← mul_one a₂, W.modKernel_twist]
    simp
  rw [hp, ht]
  ring

variable
  [MeasurableSpace (adelicUnitaryGroup E s₁)] [OpensMeasurableSpace (adelicUnitaryGroup E s₁)]
  [MeasurableSpace (adelicUnitaryGroup E s₂)] [OpensMeasurableSpace (adelicUnitaryGroup E s₂)]
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s₁)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s₁)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s₂)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s₂)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  {μ₁ : Measure (adelicUnitaryGroup E s₁)} [IsFiniteMeasure μ₁]
  {μ₂ : Measure (adelicUnitaryGroup E s₂)} [IsFiniteMeasure μ₂]
  {ν : Measure (adelicUnitaryGroup E t)} [IsFiniteMeasure ν]
  {ρ₁ : Measure (infiniteAdelicUnitaryGroup E s₁)} {ρ₂ : Measure (infiniteAdelicUnitaryGroup E s₂)}
  {ρ : Measure (infiniteAdelicUnitaryGroup E t)}
  {e₁ : infiniteAdelicUnitaryGroup E s₁ → ℂ} {e₂ : infiniteAdelicUnitaryGroup E s₂ → ℂ}
  {e : infiniteAdelicUnitaryGroup E t → ℂ}
  {P₁ : MvPolynomial (InfinitePlace E × n₁ × m) ℂ} {P₂ : MvPolynomial (InfinitePlace E × n₂ × m) ℂ}

open Classical in
/-- For two edges with conjugate source types, pairing the transposed theta integral of the
orthogonal sum against two forms gives the pairing along the composed lifts, up to a factor of
modulus one independent of the characters, modulus and point data. The datum is the point function
at `x` with the Fock vector of the product of `P₁` and `P₂` renamed to the two row blocks.
The matrix of `x` has a left inverse modulo the conjugation-free modulus `𝔪` of nonempty support. -/
theorem
    exists_norm_eq_one_integral_thetaIntegral_sum_right_eq_mul_integral_mul_formLift_comp_formLift
    {I : Type*}
    {δ a₁ b₁ a₂ b₂ : I → normOneAutomorphicCharacters E}
    (hb : ∀ i, b₁ i * δ i = b₂ i)
    (hE₁ : W.IsPairEdge h₄ h₇ b₁ a₁ hθ₁.isLatticeInvariant ν μ₁ ρ ρ₁ (star e) (star e₁) P₁)
    (hE₂ : W.IsPairEdge h₄ h₇ b₂ a₂ hθ₂.isLatticeInvariant ν μ₂ ρ ρ₂ e e₂ P₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (i : I) (𝔪 : Modulus E) (h𝔪 : 𝔪.IsConjFree), 𝔪.support.Nonempty →
      ∀ (x : (n₁ ⊕ n₂) × m → Residue[𝔪]),
        (∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪], L * of (Function.curry x) = 1) →
        ∀ (y₁ : (U₁.formsOfType ρ₁ e₁).toSubmodule)
          (y₂ : (U₂.formsOfType ρ₂ (star e₂)).toSubmodule),
          ∫ g, y₁.val g.1 * (y₂.val g.2 * ((δ i).val (det E s₂ g.2) : ℂ)) *
              ((W.pairThetaKernel (b₁ i) (a₁ i * a₂ i) h₄ h₇ hθ.isLatticeInvariant).swap
                |>.thetaIntegral ν (W.modDatum h𝔪 (Pi.single x 1) (Fock.polyVector _
                  (MvPolynomial.rename (Prod.map id (Prod.map Sum.inl id)) P₁ *
                    MvPolynomial.rename (Prod.map id (Prod.map Sum.inr id)) P₂)))
                (sumHom E s₁ s₂ g)) ∂μ₁.prod μ₂ =
            c * ∫ g, y₂.val g *
              (((hE₂.isArrow i h𝔪 (Pi.single (x ∘ Prod.map Sum.inr id) 1)).formLift ∘ₗ
                (hE₁.isArrow_swap i h𝔪 (Pi.single (x ∘ Prod.map Sum.inl id) 1)).formLift) y₁).val g
              ∂μ₂ := by
  obtain ⟨c, hc, h_factor⟩ := W.exists_modKernel_sum_right_point_factor h₄ h₇ hθ hθ₁ hθ₂
  refine ⟨c, hc, fun i 𝔪 h𝔪 h𝔪_ne x hx y₁ y₂ ↦ ?_⟩
  let ψ₁ : (n₁ × m → Residue[𝔪]) → ℂ := Pi.single (x ∘ Prod.map Sum.inl id) 1
  let ψ₂ : (n₂ × m → Residue[𝔪]) → ℂ := Pi.single (x ∘ Prod.map Sum.inr id) 1
  let P := MvPolynomial.rename (Prod.map id (Prod.map Sum.inl id)) P₁ *
    MvPolynomial.rename (Prod.map id (Prod.map Sum.inr id)) P₂
  have hsupp (y : (n₁ ⊕ n₂) × m → Residue[𝔪])
      (hy : (Pi.single x 1 : ((n₁ ⊕ n₂) × m → Residue[𝔪]) → ℂ) y ≠ 0) :
      ∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪], L * of (Function.curry y) = 1 := by
    have heq : y = x := of_not_not fun h ↦ hy (Pi.single_eq_of_ne h 1)
    simpa only [heq] using hx
  have h_bound := W.isTargetBounded_swap_modDatum h₄ h₇ (b₁ i) (a₁ i * a₂ i)
    hθ.isLatticeInvariant h𝔪 h𝔪_ne hsupp
    (Fock.hasFiniteMoments_polyVector P)
  have h₁ := hE₁.isArrow_swap i h𝔪 ψ₁
  have h₂ := hE₂.isArrow i h𝔪 ψ₂
  have hy₂ := (hE₂.isArrow_swap_star i h𝔪 ψ₂).hasRapidDecay y₂
  have h_seesaw := h_bound
    |>.integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_mul_formLift_comp_formLift
    (ν := ν) (μ₁ := μ₁) (μ₂ := μ₂)
    (Θ₁ := (W.pairThetaKernel (b₁ i) (a₁ i) h₄ h₇ hθ₁.isLatticeInvariant).swap)
    (Θ₂ := (W.pairThetaKernel (b₂ i) (a₂ i) h₄ h₇ hθ₂.isLatticeInvariant).swap)
    c (fun g₁ g₂ h ↦ by
      simpa only [modKernel_apply, pairTheta_apply, pairThetaKernel_theta,
        pairThetaKernel_omega, swap_theta, swap_omega_apply] using
        h_factor (b₁ i) (b₂ i) (a₁ i) (a₂ i) (δ i) (hb i) 𝔪 h𝔪 x P₁ P₂ g₁ g₂ h)
    h₁ (by simpa only [ThetaKernel.swap_swap] using h₂) y₁ y₂ hy₂
    (hasRapidDecay_mul_detCharacter hy₂ (δ i))
    (continuous_detCharacter (δ i)).aestronglyMeasurable
  simpa only [LinearMap.comp_apply, IsArrow.coe_formLift, ThetaKernel.swap_swap] using h_seesaw

end Down

end WeilData

end TauCeti
