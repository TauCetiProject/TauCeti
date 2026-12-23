/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Edge
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Pairing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Seesaw
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.RankOne
import TauCeti.Analysis.HeisenbergModel.Fock.Moment.Line
import TauCeti.Algebra.MvPolynomial.Supported

/-!
# Pairing along the two sides of a square of theta lifts

* `exists_integral_pairTheta_sum_left_eq_mul_integral_formLift_comp` gives a scalar uniform in the
  character family and point data for the path consisting of a lift followed by a transposed lift.
* `exists_norm_eq_one_integral_pairTheta_sum_right_eq_mul_integral_formLift_comp` gives a uniform
  scalar of modulus one for the path consisting of a transposed lift followed by a lift.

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

namespace FramedHermitianSpace.ThetaKernel

variable {E ι₁ ι₂ κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
  {s₁ : ι₁ → ℤˣ} {s₂ : ι₂ → ℤˣ} {t : κ → ℤˣ} {V₁ : FramedHermitianSpace E s₁}
  {V₂ : FramedHermitianSpace E s₂} {T : FramedHermitianSpace E t} {X X₁ X₂ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] {Θ : ThetaKernel (V₁.sum V₂) T X}
  {Θ₁ : ThetaKernel V₁ T X₁} {Θ₂ : ThetaKernel V₂ T X₂} {φ : X} {φ₁ : X₁} {φ₂ : X₂}
  {χ : adelicUnitaryGroup E s₂ → ℂ}
  [MeasurableSpace (adelicUnitaryGroup E s₁)] [OpensMeasurableSpace (adelicUnitaryGroup E s₁)]
  [MeasurableSpace (adelicUnitaryGroup E s₂)] [OpensMeasurableSpace (adelicUnitaryGroup E s₂)]
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  {μ₁ : Measure (adelicUnitaryGroup E s₁)} [IsFiniteMeasure μ₁]
  {μ₂ : Measure (adelicUnitaryGroup E s₂)} [IsFiniteMeasure μ₂]
  {ν : Measure (adelicUnitaryGroup E t)} [IsFiniteMeasure ν]

/-- The seesaw identity when the factorization of the kernel has a constant factor `c`. -/
theorem IsTargetBounded.integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_lift_mul_lift
    (hφ : Θ.IsTargetBounded φ) (c : ℂ)
    (hχ : ∀ g₁ g₂ h, χ g₂ * Θ.θ (Θ.ω (sumHom E s₁ s₂ (g₁, g₂), h) φ) =
      c * (Θ₁.θ (Θ₁.ω (g₁, h) φ₁) * Θ₂.θ (Θ₂.ω (g₂, h) φ₂)))
    {f₁ : adelicUnitaryGroup E s₁ → ℂ} {f₂ : adelicUnitaryGroup E s₂ → ℂ}
    (hf₁ : V₁.HasRapidDecay f₁) (hf₁m : AEStronglyMeasurable f₁ μ₁)
    (hf₂ : V₂.HasRapidDecay (f₂ * χ)) (hf₂m : AEStronglyMeasurable (f₂ * χ) μ₂) :
    ∫ g, f₁ g.1 * (f₂ g.2 * χ g.2) * Θ.thetaIntegral ν φ (sumHom E s₁ s₂ g) ∂μ₁.prod μ₂ =
      c * ∫ h, Θ₁.lift μ₁ φ₁ f₁ h * Θ₂.lift μ₂ φ₂ f₂ h ∂ν := by
  have h := hφ.integral_mul_mul_thetaIntegral_sumHom_eq_integral_lift_mul_lift
    (ν := ν) (μ₁ := μ₁) (μ₂ := μ₂) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (φ₁ := φ₁) (φ₂ := c • φ₂) (fun g₁ g₂ h ↦ by
      rw [hχ, map_smul, map_smul, smul_eq_mul, mul_left_comm]) hf₁ hf₁m hf₂ hf₂m
  rw [h, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun h ↦ by
    dsimp only
    rw [lift_smul_datum, mul_left_comm])

end FramedHermitianSpace.ThetaKernel

namespace WeilData

open FramedHermitianSpace.ThetaKernel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

local notation "Residue[" 𝔪 "]" => integralAdeles (𝓞 E) E ⧸ completedIdeal E (Modulus.finitePart 𝔪)

private theorem single_mul_single_comp {R : Type*} {j : Type*} {j₁ : Type*} {j₂ : Type*}
    [DecidableEq (j → R)] [DecidableEq (j₁ → R)] [DecidableEq (j₂ → R)] {l : j₁ → j} {r : j₂ → j}
    (hcover : ∀ k, (∃ a, l a = k) ∨ (∃ b, r b = k)) (x : j → R) :
    (fun y ↦ (Pi.single (x ∘ l) 1 : (j₁ → R) → ℂ) (y ∘ l) *
      (Pi.single (x ∘ r) 1 : (j₂ → R) → ℂ) (y ∘ r)) =
      Pi.single x 1 := by
  funext y
  have hy : y = x ↔ y ∘ l = x ∘ l ∧ y ∘ r = x ∘ r := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · intro ⟨hl, hr⟩
      funext k
      rcases hcover k with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact congrFun hl k
      · exact congrFun hr k
  by_cases hl : y ∘ l = x ∘ l <;> by_cases hr : y ∘ r = x ∘ r <;>
    simp [Pi.single_apply, hy, hl, hr]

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

set_option maxHeartbeats 1000000 in
-- The polynomial induction elaborates the dependent family of residue points and forms.
open Classical in
/-- For two edges with conjugate target types, pairing the theta integral of the orthogonal sum
against two forms gives a scalar times their pairing along the two lifts. The scalar is uniform
over the family and all point data whose transposes have left inverses. -/
theorem exists_integral_pairTheta_sum_left_eq_mul_integral_formLift_comp {I : Type*}
    {δ a₁ b₁ a₂ b₂ : I → normOneAutomorphicCharacters E} {𝔪 : I → Modulus E}
    (h𝔪 : ∀ i, (𝔪 i).IsConjFree) (h𝔪_ne : ∀ i, (𝔪 i).support.Nonempty)
    (hb : ∀ i, b₂ i * δ i = b₁ i)
    (hE₁ : W.IsPairEdge h₄ h₇ a₁ b₁ hθ₁.isLatticeInvariant μ₁ (T.rationalPoints.cutoffMeasure μ)
      ρ₁ ρ e₁ e P₁)
    (hE₂ : W.IsPairEdge h₄ h₇ a₂ b₂ hθ₂.isLatticeInvariant μ₂ (T.rationalPoints.cutoffMeasure μ)
      ρ₂ ρ (star e₂) (star e) P₂)
    {w : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t (Sum.elim s₁ s₂)))}
    (hw : Fock.HasFiniteMoments w) :
    ∃ κ : ℂ, ∀ (i : I) (x : m × (n₁ ⊕ n₂) → Residue[𝔪 i]),
      (∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪 i], L * (of (Function.curry x))ᵀ = 1) →
      ∀ (y₁ : (U₁.formsOfType ρ₁ e₁).toSubmodule)
        (y₂ : (U₂.formsOfType ρ₂ (star e₂)).toSubmodule),
        ∫ g, y₁.val g.1 * (y₂.val g.2 * ((δ i).val (det E s₂ g.2) : ℂ)) *
            (W.pairThetaKernel (a₁ i * a₂ i) (b₁ i) h₄ h₇ hθ.isLatticeInvariant).thetaIntegral
              (T.rationalPoints.cutoffMeasure μ) (W.modDatum (h𝔪 i) (Pi.single x 1) w)
              (sumHom E s₁ s₂ g) ∂μ₁.prod μ₂ =
          κ * ∫ g, y₂.val g *
            (((hE₂.isArrow_swap i (h𝔪 i) (Pi.single (x ∘ Prod.map id Sum.inr) 1)).formLift ∘ₗ
              (hE₁.isArrow i (h𝔪 i) (Pi.single (x ∘ Prod.map id Sum.inl) 1)).formLift) y₁).val g
            ∂μ₂ := by
  have : SFinite (μ₁.prod μ₂) := Measure.prod.instSFinite (μ := μ₁) (ν := μ₂)
  let ν := T.rationalPoints.cutoffMeasure μ
  let χ (i : I) (g : adelicUnitaryGroup E s₂) : ℂ := (δ i).val (det E s₂ g)
  let Θ (i : I) := W.pairThetaKernel (a₁ i * a₂ i) (b₁ i) h₄ h₇ hθ.isLatticeInvariant
  -- One index records a character, a supported point datum and the two input forms.
  let Case := Σ i : I,
    {x : m × (n₁ ⊕ n₂) → Residue[𝔪 i] //
      ∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪 i], L * (of (Function.curry x))ᵀ = 1} ×
    (U₁.formsOfType ρ₁ e₁).toSubmodule × (U₂.formsOfType ρ₂ (star e₂)).toSubmodule
  let left (j : Case) :=
    (hE₁.isArrow j.1 (h𝔪 j.1) (Pi.single (j.2.1.val ∘ Prod.map id Sum.inl) 1)).formLift j.2.2.1
  let right (j : Case) :=
    (hE₂.isArrow j.1 (h𝔪 j.1) (Pi.single (j.2.1.val ∘ Prod.map id Sum.inr) 1)).formLift j.2.2.2
  let path (j : Case) : ℂ := ∫ h, (right j).val h * (left j).val h ∂ν
  let F (j : Case) (v : Fock.FockSpace
      (Fock.blockSign (InfinitePlace E) (pairSigns t (Sum.elim s₁ s₂))))
      (q : (adelicUnitaryGroup E s₁ × adelicUnitaryGroup E s₂) × adelicUnitaryGroup E t) : ℂ :=
    j.2.2.1.val q.1.1 * (j.2.2.2.val q.1.2 * χ j.1 q.1.2) *
      W.pairTheta (a₁ j.1 * a₂ j.1) (b₁ j.1) h₄ h₇ θ
        (W.modDatum (h𝔪 j.1) (Pi.single j.2.1.val 1) v) (sumHom E s₁ s₂ q.1, q.2)
  have hχm (i : I) : Continuous (χ i) :=
    Units.continuous_val.comp ((δ i).val.continuous.comp
      (adelicUnitaryGroup.continuous_det (E := E) (s := s₂)))
  have h₁ (j : Case) : U₁.HasRapidDecay (j.2.2.1.val : adelicUnitaryGroup E s₁ → ℂ) :=
    (hE₁.isArrow j.1 (h𝔪 j.1) 0).hasRapidDecay j.2.2.1
  have h₂ (j : Case) : U₂.HasRapidDecay (j.2.2.2.val * χ j.1 : adelicUnitaryGroup E s₂ → ℂ) := by
    refine ((hE₂.isArrow j.1 (h𝔪 j.1) 0).hasRapidDecay j.2.2.2).mul ?_
    exact hasModerateGrowth_of_norm_le 1 fun g ↦ by simp [χ]
  have h₁m (j : Case) : AEStronglyMeasurable (⇑j.2.2.1.val) μ₁ :=
    j.2.2.1.val.continuous.aestronglyMeasurable
  have h₂m (j : Case) :
      AEStronglyMeasurable ((j.2.2.2.val : adelicUnitaryGroup E s₂ → ℂ) * χ j.1) μ₂ :=
    (j.2.2.2.val.continuous.mul (hχm j.1)).aestronglyMeasurable
  have hsupp (j : Case) (x : m × (n₁ ⊕ n₂) → Residue[𝔪 j.1])
      (hx : (Pi.single j.2.1.val 1 : (m × (n₁ ⊕ n₂) → Residue[𝔪 j.1]) → ℂ) x ≠ 0) :
      ∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪 j.1], L * (of (Function.curry x))ᵀ = 1 := by
    have hx' : x = j.2.1.val := by by_contra h; exact hx (by simp [h])
    simpa only [hx'] using j.2.1.prop
  have h_bound (j : Case) {v} (hv : Fock.HasFiniteMoments v) :=
    W.isTargetBounded_modDatum_of_transpose h₄ h₇ (a₁ j.1 * a₂ j.1) (b₁ j.1)
      hθ.isLatticeInvariant (h𝔪 j.1) (h𝔪_ne j.1) (hsupp j) hv
  have h_int (j : Case) {v} (hv : Fock.HasFiniteMoments v) :
      Integrable (F j v) ((μ₁.prod μ₂).prod ν) := by
    simpa only [F, Pi.mul_apply, pairThetaKernel_omega, pairThetaKernel_theta, pairTheta_apply]
      using (h_bound j hv).integrable_mul_mul_sumHom ν (h₁ j) (h₁m j) (h₂ j) (h₂m j)
  have h_fubini (j : Case) {v} (hv : Fock.HasFiniteMoments v) :
      ∫ q, F j v q ∂(μ₁.prod μ₂).prod ν =
        ∫ g, j.2.2.1.val g.1 * (j.2.2.2.val g.2 * χ j.1 g.2) *
          (Θ j.1).thetaIntegral ν (W.modDatum (h𝔪 j.1) (Pi.single j.2.1.val 1) v)
            (sumHom E s₁ s₂ g) ∂μ₁.prod μ₂ := by
    rw [integral_prod _ (h_int j hv)]
    simp only [F, Θ, thetaIntegral_def, pairThetaKernel_omega, pairThetaKernel_theta,
      pairTheta_apply, integral_const_mul]
  obtain ⟨phase, -, h_product⟩ := W.exists_norm_eq_one_modKernel_sum_left h₄ h₇ hθ hθ₁ hθ₂
  -- Products of polynomials in the separate column blocks span all polynomials.
  have h_poly (P : MvPolynomial (InfinitePlace E × m × (n₁ ⊕ n₂)) ℂ) :
      ∃ r : ℂ, ∀ j : Case, ∫ q, F j (Fock.polyVector _ P) q ∂(μ₁.prod μ₂).prod ν = r * path j := by
    have hvars : Set.range (Prod.map id (Prod.map id (Sum.inl : n₁ → n₁ ⊕ n₂)) :
        InfinitePlace E × m × n₁ → _) ∪
        Set.range (Prod.map id (Prod.map id (Sum.inr : n₂ → n₁ ⊕ n₂)) :
          InfinitePlace E × m × n₂ → _) = Set.univ := by
      ext ⟨v, l, k⟩
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      cases k with
      | inl k => exact Or.inl ⟨(v, l, k), rfl⟩
      | inr k => exact Or.inr ⟨(v, l, k), rfl⟩
    have hmem : P ∈ (MvPolynomial.rename (R := ℂ)
          (Prod.map id (Prod.map id (Sum.inl : n₁ → n₁ ⊕ n₂)) :
            InfinitePlace E × m × n₁ → _)).range.toSubmodule *
        (MvPolynomial.rename (R := ℂ)
          (Prod.map id (Prod.map id (Sum.inr : n₂ → n₁ ⊕ n₂)) :
            InfinitePlace E × m × n₂ → _)).range.toSubmodule := by
      rw [MvPolynomial.toSubmodule_range_rename_mul_range_rename hvars]
      exact Submodule.mem_top
    refine Submodule.mul_induction_on hmem ?_ ?_
    · rintro _ ⟨Q₁, rfl⟩ _ ⟨Q₂, rfl⟩
      obtain ⟨α, hα, h_lift₁⟩ := hE₁.exists_lift_eq_infiniteConv Q₁
      obtain ⟨β, hβ, h_lift₂⟩ := hE₂.exists_lift_eq_infiniteConv Q₂
      let r := ∫ x, ∫ y, β x * α y * (conj (e (x⁻¹ * y)) / e 1) ∂ρ ∂ρ
      refine ⟨phase * r, fun j ↦ ?_⟩
      let x := j.2.1.val
      let ψ₁ : (m × n₁ → Residue[𝔪 j.1]) → ℂ :=
        Pi.single (x ∘ Prod.map id Sum.inl) 1
      let ψ₂ : (m × n₂ → Residue[𝔪 j.1]) → ℂ :=
        Pi.single (x ∘ Prod.map id Sum.inr) 1
      have h_factor (g₁ g₂ h) :
          χ j.1 g₂ * W.modKernel (a₁ j.1 * a₂ j.1) (b₁ j.1) h₄ h₇ θ (h𝔪 j.1)
              (Pi.single x 1)
              (MvPolynomial.rename (Prod.map id (Prod.map id Sum.inl)) Q₁ *
                MvPolynomial.rename (Prod.map id (Prod.map id Sum.inr)) Q₂)
              (sumHom E s₁ s₂ (g₁, g₂), h) =
            phase * (W.modKernel (a₁ j.1) (b₁ j.1) h₄ h₇ θ₁ (h𝔪 j.1) ψ₁ Q₁ (g₁, h) *
              W.modKernel (a₂ j.1) (b₂ j.1) h₄ h₇ θ₂ (h𝔪 j.1) ψ₂ Q₂ (g₂, h)) := by
        have hp := h_product (a₁ j.1) (a₂ j.1) (b₁ j.1) _ (h𝔪 j.1) ψ₁ ψ₂ Q₁ Q₂ g₁ g₂ h
        rw [show (fun y ↦ ψ₁ (y ∘ Prod.map id Sum.inl) *
          ψ₂ (y ∘ Prod.map id Sum.inr)) = Pi.single x 1 from by
          dsimp only [ψ₁, ψ₂]
          exact single_mul_single_comp (l := Prod.map id Sum.inl)
            (r := Prod.map id Sum.inr) (fun ⟨j, k⟩ ↦
              match k with
              | .inl k => Or.inl ⟨(j, k), rfl⟩
              | .inr k => Or.inr ⟨(j, k), rfl⟩) x] at hp
        have ht : χ j.1 g₂ * W.modKernel (a₂ j.1) (b₁ j.1) h₄ h₇ θ₂ (h𝔪 j.1) ψ₂ Q₂ (g₂, h) =
            W.modKernel (a₂ j.1) (b₂ j.1) h₄ h₇ θ₂ (h𝔪 j.1) ψ₂ Q₂ (g₂, h) := by
          simp only [modKernel_apply]
          rw [← hb j.1]
          have ht' := W.pairTheta_twist (a₂ j.1) (b₂ j.1) h₄ h₇ (θ := θ₂) 1 (δ j.1)
            (W.modDatum (h𝔪 j.1) ψ₂ (Fock.polyVector _ Q₂)) (g₂, h)
          simp only [mul_one] at ht'
          rw [ht', ← mul_assoc]
          simp [χ]
        rw [hp, ← ht]
        ring
      let Q := MvPolynomial.rename (Prod.map id (Prod.map id Sum.inl)) Q₁ *
        MvPolynomial.rename (Prod.map id (Prod.map id Sum.inr)) Q₂
      have h_seesaw := (h_bound j (Fock.hasFiniteMoments_polyVector Q))
        |>.integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_lift_mul_lift
          (ν := ν) (μ₁ := μ₁) (μ₂ := μ₂)
          (Θ₁ := W.pairThetaKernel (a₁ j.1) (b₁ j.1) h₄ h₇ hθ₁.isLatticeInvariant)
          (Θ₂ := W.pairThetaKernel (a₂ j.1) (b₂ j.1) h₄ h₇ hθ₂.isLatticeInvariant)
          (φ₁ := W.modDatum (h𝔪 j.1) ψ₁ (Fock.polyVector _ Q₁))
          (φ₂ := W.modDatum (h𝔪 j.1) ψ₂ (Fock.polyVector _ Q₂))
          phase (fun g₁ g₂ h ↦ by
            simpa only [modKernel_apply, pairTheta_apply, pairThetaKernel_theta,
              pairThetaKernel_omega] using h_factor g₁ g₂ h)
          (h₁ j) (h₁m j) (h₂ j) (h₂m j)
      -- Fold the polynomial product into Q so the same datum occurs in Fubini and the seesaw.
      change ∫ q, F j (Fock.polyVector _ Q) q ∂(μ₁.prod μ₂).prod ν = phase * r * path j
      rw [h_fubini j (Fock.hasFiniteMoments_polyVector Q), h_seesaw]
      have h₁conv := h_lift₁ j.1 (h𝔪 j.1) ψ₁ j.2.2.1
      have h₂conv := h_lift₂ j.1 (h𝔪 j.1) ψ₂ j.2.2.2
      rw [← (hE₁.isArrow j.1 (h𝔪 j.1) ψ₁).coe_formLift] at h₁conv
      rw [← (hE₂.isArrow j.1 (h𝔪 j.1) ψ₂).coe_formLift] at h₂conv
      rw [h₁conv, h₂conv, mul_assoc]
      congr 1
      calc
        _ = ∫ h, infiniteConv ρ β (right j).val h * infiniteConv ρ α (left j).val h ∂ν := by
          exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
        _ = r * path j := integral_infiniteConv_mul_infiniteConv (μ := μ)
          hE₂.isCuspKernel_of_star.toIsIdempotentKernel (right j).prop (left j).prop hβ hα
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
      (a₁ j.1 * a₂ j.1) (b₁ j.1) h₄ h₇ (h𝔪 j.1) (h𝔪_ne j.1) hθ.isLatticeInvariant
      (hsupp j) (h₁ j) (h₂ j) μ₁ μ₂ ν (h₁m j) (h₂m j)) h_poly hw
  refine ⟨κ, fun i x hx y₁ y₂ ↦ ?_⟩
  let j : Case := ⟨i, ⟨x, hx⟩, y₁, y₂⟩
  rw [← h_fubini j hw, hκ j]
  congr 1
  have h_adj := (hE₂.isArrow i (h𝔪 i) (Pi.single (x ∘ Prod.map id Sum.inr) 1))
    |>.integral_mul_formLift_swap (hE₂.isArrow_swap i (h𝔪 i) _) y₂ (left j)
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
/-- For edges with conjugate source types, pairing the transposed theta integral of the
orthogonal sum against two forms gives the pairing along the composed lifts, up to a factor of
modulus one independent of the characters, the modulus and the point data. -/
theorem exists_norm_eq_one_integral_pairTheta_sum_right_eq_mul_integral_formLift_comp {I : Type*}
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
  obtain ⟨c, hc, h_product⟩ := W.exists_norm_eq_one_modKernel_sum_right h₄ h₇ hθ hθ₁ hθ₂
  refine ⟨c, hc, fun i 𝔪 h𝔪 h𝔪_ne x hx y₁ y₂ ↦ ?_⟩
  let χ (g : adelicUnitaryGroup E s₂) : ℂ := (δ i).val (det E s₂ g)
  let ψ₁ : (n₁ × m → Residue[𝔪]) → ℂ :=
    Pi.single (x ∘ Prod.map Sum.inl id) 1
  let ψ₂ : (n₂ × m → Residue[𝔪]) → ℂ :=
    Pi.single (x ∘ Prod.map Sum.inr id) 1
  let P := MvPolynomial.rename (Prod.map id (Prod.map Sum.inl id)) P₁ *
    MvPolynomial.rename (Prod.map id (Prod.map Sum.inr id)) P₂
  have hsupp (y : (n₁ ⊕ n₂) × m → Residue[𝔪])
      (hy : (Pi.single x 1 : ((n₁ ⊕ n₂) × m → Residue[𝔪]) → ℂ) y ≠ 0) :
      ∃ L : Matrix m (n₁ ⊕ n₂) Residue[𝔪], L * of (Function.curry y) = 1 := by
    have hy' : y = x := by by_contra h; exact hy (by simp [h])
    simpa only [hy'] using hx
  have h_bound := W.isTargetBounded_swap_modDatum h₄ h₇ (b₁ i) (a₁ i * a₂ i)
    hθ.isLatticeInvariant h𝔪 h𝔪_ne hsupp (Fock.hasFiniteMoments_polyVector P)
  have h_factor (g₁ g₂ h) :
      χ g₂ * W.modKernel (b₁ i) (a₁ i * a₂ i) h₄ h₇ θ h𝔪 (Pi.single x 1) P
          (h, sumHom E s₁ s₂ (g₁, g₂)) =
        c * (W.modKernel (b₁ i) (a₁ i) h₄ h₇ θ₁ h𝔪 ψ₁ P₁ (h, g₁) *
          W.modKernel (b₂ i) (a₂ i) h₄ h₇ θ₂ h𝔪 ψ₂ P₂ (h, g₂)) := by
    have hp := h_product (b₁ i) (a₁ i) (a₂ i) 𝔪 h𝔪 ψ₁ ψ₂ P₁ P₂ h g₁ g₂
    rw [show (fun y ↦ ψ₁ (y ∘ Prod.map Sum.inl id) *
      ψ₂ (y ∘ Prod.map Sum.inr id)) = Pi.single x 1 from by
        dsimp only [ψ₁, ψ₂]
        exact single_mul_single_comp (l := Prod.map Sum.inl id) (r := Prod.map Sum.inr id)
          (fun ⟨j, k⟩ ↦ match j with
            | .inl j => Or.inl ⟨(j, k), rfl⟩
            | .inr j => Or.inr ⟨(j, k), rfl⟩) x] at hp
    have ht : W.modKernel (b₂ i) (a₂ i) h₄ h₇ θ₂ h𝔪 ψ₂ P₂ (h, g₂) =
        χ g₂ * W.modKernel (b₁ i) (a₂ i) h₄ h₇ θ₂ h𝔪 ψ₂ P₂ (h, g₂) := by
      simp only [modKernel_apply]
      rw [← hb i]
      simpa [χ] using W.pairTheta_twist (b₁ i) (a₂ i) h₄ h₇ (θ := θ₂) (δ i) 1
        (W.modDatum h𝔪 ψ₂ (Fock.polyVector _ P₂)) (h, g₂)
    rw [show P = _ from rfl, hp, ht]
    ring
  have h₁ := hE₁.isArrow_swap i h𝔪 ψ₁
  have h₂ := hE₂.isArrow_swap_star i h𝔪 ψ₂
  have hχm : Continuous χ :=
    Units.continuous_val.comp ((δ i).val.continuous.comp
      (adelicUnitaryGroup.continuous_det (E := E) (s := s₂)))
  have hy₂ : U₂.HasRapidDecay (y₂.val * χ : adelicUnitaryGroup E s₂ → ℂ) :=
    (h₂.hasRapidDecay y₂).mul (hasModerateGrowth_of_norm_le 1 fun g ↦ by simp [χ])
  have h_seesaw := h_bound.integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_lift_mul_lift
    (ν := ν) (μ₁ := μ₁) (μ₂ := μ₂)
    (Θ₁ := (W.pairThetaKernel (b₁ i) (a₁ i) h₄ h₇ hθ₁.isLatticeInvariant).swap)
    (Θ₂ := (W.pairThetaKernel (b₂ i) (a₂ i) h₄ h₇ hθ₂.isLatticeInvariant).swap)
    (φ₁ := W.modDatum h𝔪 ψ₁ (Fock.polyVector _ P₁))
    (φ₂ := W.modDatum h𝔪 ψ₂ (Fock.polyVector _ P₂))
    c (fun g₁ g₂ h ↦ by
      simpa only [modKernel_apply, pairTheta_apply, pairThetaKernel_theta,
        pairThetaKernel_omega, swap_theta, swap_omega_apply] using h_factor g₁ g₂ h)
    (h₁.hasRapidDecay y₁) y₁.val.continuous.aestronglyMeasurable hy₂
    (y₂.val.continuous.mul hχm).aestronglyMeasurable
  rw [h_seesaw]
  congr 1
  simp only [LinearMap.comp_apply, ← h₁.coe_formLift, ← h₂.coe_formLift]
  exact ((hE₂.isArrow i h𝔪 ψ₂).integral_mul_formLift_swap h₂ (h₁.formLift y₁) y₂).symm

end Down

end WeilData

end TauCeti
