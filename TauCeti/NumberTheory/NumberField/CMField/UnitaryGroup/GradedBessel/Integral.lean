/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Eichler
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Unimodular
import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Mean
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# Integrals over the rational quotient of the adelic Bessel group

Let `Y` be a grading of the hermitian space `V = (J, x)` over a CM field `E`, with constant
`N ≠ 0`, and let `v` embed a finite type `q` into the string indices of grade `1` (there is at most
one, so `q` has at most one element). For `u` in the unipotent subgroup `U` of the adelic Bessel
group `R(𝔸)`, the row of `u` collects the entries of its graded coordinates in the rows `v j` and
the columns of `X`. Integrals over `[R] = R(E) \ R(𝔸)` of functions of the row reduce to integrals
over the definite quotient `[U(X)]`: there is one constant `κ` with `∫_{[R]} φ = κ ∫_{[U(X)]} M`
whenever `φ (u σ(a)) = f_a (row u)` and `M a` is the mean of the periodic function `f_a`.

## Main results

* `TauCeti.FramedHermitianSpace.isClosed_comap_besselLevi`: the preimage of the rational points of
  `U(X)` under the Levi projection `p` is closed.
* `TauCeti.FramedHermitianSpace.isMulRightInvariant_comap_besselLevi`: the preimage of the rational
  points of `U(X)` under the Levi projection `p` is unimodular.
* `TauCeti.FramedHermitianSpace.integral_cutoffMeasure_besselRationalPoints_eq_integral_besselLevi`:
  `∫_{[R]} φ = ∫_{[R]} M ∘ p`.
* `TauCeti.FramedHermitianSpace.exists_integral_cutoffMeasure_besselRationalPoints_eq_smul`:
  the reduction `∫_{[R]} φ = κ ∫_{[U(X)]} M`.

## Attribution

Adapted from `New.Grading.integral_besselMeasure_eq_of_mean` and the lemmas before it in
`src/Lib/Weil/Periods/BesselIntegral.lean` of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean. There the row carries a factor `genericConst`, the quotient
measures are cutoff measures of `src/Lib/Adelic/QuotientMeasure/Basic.lean`, and the Eichler
elements are chosen by a continuous embedding of the group into rational coordinates; here the row
has no factor, the quotient measures are `Subgroup.cutoffMeasure`, the Eichler elements are the
explicit row transvections `TauCeti.FramedHermitianSpace.besselRowTransvection`, and the average
over the rows is taken against a probability measure on `𝔸^{q × X}` supported on a fundamental
domain of the rational vectors.
-/

public section
noncomputable section

open MeasureTheory Measure Set NumberField TauCeti
open scoped NumberField.AdeleRing Pointwise NNReal

namespace TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)
  [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]

omit [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)] in
/-- The preimage `p⁻¹(U(X)(E))` of the rational points of `U(X)` under the Levi projection is
closed in `R(𝔸)`. -/
theorem isClosed_comap_besselLevi :
    IsClosed ((standard E X).rationalPoints.comap (V.besselLevi Y) : Set (V.besselGroup Y)) :=
  (standard E X).rationalPoints.isClosed_of_discreteTopology.preimage (V.continuous_besselLevi Y)

/-- For `N ≠ 0`, the preimage `H = p⁻¹(U(X)(E))` of the rational points of `U(X)` under the Levi
projection is unimodular: every left Haar measure on `H` is right invariant. -/
theorem isMulRightInvariant_comap_besselLevi (hN : N ≠ 0)
    (ν : Measure ((standard E X).rationalPoints.comap (V.besselLevi Y))) [ν.IsHaarMeasure] :
    ν.IsMulRightInvariant := by
  let H := (standard E X).rationalPoints.comap (V.besselLevi Y)
  let Γ := (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)
  have hΓH : Γ ≤ H := fun _ hr ↦ V.besselLevi_mem_rationalPoints Y hr
  have hH : IsClosed (H : Set (V.besselGroup Y)) := V.isClosed_comap_besselLevi Y
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  -- A compact `C` with `R(E) C = R(𝔸)` gives the compact `C ∩ H` with `R(E) (C ∩ H) = H`.
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_besselRationalPoints_mul_eq_univ Y hN
  have hΓHC : ((Γ.subgroupOf H : Set H)) * (Subtype.val ⁻¹' C) = univ := by
    refine eq_univ_of_forall fun h ↦ ?_
    obtain ⟨γ, hγ, c, hc, hγc⟩ := hΓC.ge (mem_univ (h : V.besselGroup Y))
    replace hγc : γ * c = h := hγc
    have hc' : c ∈ H := by
      rw [← inv_mul_cancel_left γ c, hγc]
      exact H.mul_mem (H.inv_mem (hΓH hγ)) h.property
    exact ⟨⟨γ, hΓH hγ⟩, hγ, ⟨c, hc'⟩, hc, Subtype.ext hγc⟩
  have := (Γ.subgroupOf H).isFiniteMeasure_cutoffMeasure_of_isCompact (μ := ν)
    (hH.isClosedEmbedding_subtypeVal.isCompact_preimage hC) hΓHC
  exact Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (Γ.subgroupOf H)

variable (μ : Measure (V.besselGroup Y)) [μ.IsHaarMeasure]
  {q : Type*} [Fintype q] [DecidableEq q] (v : q ↪ Fin m)
  (hv : ∀ j, gradedGrade X m (.inr (v j)) = 1)
  (μQ : Measure (((q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) ⧸
    (standard E (q × X)).rationalVectors.range))
  [IsProbabilityMeasure μQ] [μQ.IsAddRightInvariant]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

omit [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)] [DecidableEq q]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] in
include hv in
/-- **Translating a row transvection by `H`.** Let `N ≠ 0` and let `φ` be left invariant under
`R(E)` with `φ (u σ(a)) = f_a (row u)` for `u ∈ U`. For `h ∈ R(𝔸)` with `p h` rational, `a`, and
the row transvection `u_b` of `b`, `φ (h u_b σ(a)) = f_a (b + row (σ(p h)⁻¹ h))`. -/
private theorem apply_mul_besselRowTransvection_mul (hN : N ≠ 0) {φ : V.besselGroup Y → W}
    {f : adelicUnitaryGroup E (1 : X → ℤˣ) → (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E]) → W}
    (hφ_inv : ∀ γ ∈ (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y), ∀ r, φ (γ * r) = φ r)
    (hφ_eq : ∀ u (hu : u ∈ V.besselUnipotent Y) a, φ ⟨u * V.besselLeviSection Y a,
      mul_mem (V.besselUnipotent_le_besselGroup Y hu) (V.besselLeviSection_mem_besselGroup Y a)⟩ =
        f a (V.besselRow Y v u))
    {h : V.besselGroup Y} (hh : V.besselLevi Y h ∈ (standard E X).rationalPoints)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) (b : (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) :
    φ (h * ⟨V.besselRowTransvection Y v hv b, V.besselUnipotent_le_besselGroup Y
        (V.besselRowTransvection_mem_besselUnipotent Y v hv b)⟩ *
        ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩) =
      f a (b + V.besselRow Y v ↑((⟨V.besselLeviSection Y (V.besselLevi Y h),
        V.besselLeviSection_mem_besselGroup Y _⟩ : V.besselGroup Y)⁻¹ * h)) := by
  -- `h = σ(p h) n` with `σ(p h) ∈ R(E)` and `n ∈ U`, so `h u_b σ(a) = σ(p h) (n u_b) σ(a)`.
  set n : V.besselGroup Y := (⟨V.besselLeviSection Y (V.besselLevi Y h),
    V.besselLeviSection_mem_besselGroup Y _⟩ : V.besselGroup Y)⁻¹ * h
  have hn : (n : adelicUnitaryGroup E s) ∈ V.besselUnipotent Y := by
    have hn : n ∈ (V.besselLevi Y).ker := by
      simp [n, MonoidHom.mem_ker, V.besselLevi_besselLeviSection]
    rw [V.ker_besselLevi Y hN] at hn
    exact Subgroup.mem_subgroupOf.1 hn
  have hnu : (n : adelicUnitaryGroup E s) * V.besselRowTransvection Y v hv b ∈
      V.besselUnipotent Y :=
    mul_mem hn (V.besselRowTransvection_mem_besselUnipotent Y v hv b)
  have e : h * ⟨V.besselRowTransvection Y v hv b, V.besselUnipotent_le_besselGroup Y
      (V.besselRowTransvection_mem_besselUnipotent Y v hv b)⟩ *
      ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ =
      ⟨V.besselLeviSection Y (V.besselLevi Y h), V.besselLeviSection_mem_besselGroup Y _⟩ *
        ⟨(n : adelicUnitaryGroup E s) * V.besselRowTransvection Y v hv b *
          V.besselLeviSection Y a, mul_mem (V.besselUnipotent_le_besselGroup Y hnu)
            (V.besselLeviSection_mem_besselGroup Y a)⟩ := by
    refine Subtype.ext ?_
    simp only [n, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [e, hφ_inv _ (V.besselLeviSection_mem_besselRationalPoints Y hh), hφ_eq _ hnu,
    V.besselRow_mul Y hv hn (V.besselRowTransvection_mem_besselUnipotent Y v hv b),
    V.besselRow_besselRowTransvection Y v hv, add_comm]

include hv in
/-- **Integrals over `[R]` of functions of the row reduce to the Levi factor.** Let `N ≠ 0`, let
`v` embed `q` into the string indices of grade `1`, let `μ` be a left Haar measure on `R(𝔸)` and
`μ_Q` an invariant probability measure on `𝔸^{q × X} / E^{q × X}`. Then
`∫_{[R]} φ = ∫_{[R]} M ∘ p`, for the Levi projection `p`, whenever:
* `φ` is continuous on `R(𝔸)` and left invariant under `R(E)`;
* `φ (u σ(a)) = f_a (row u)` for `u ∈ U` and `a ∈ U(X)(𝔸)`, `σ` the Levi section;
* each `f_a` is continuous and periodic under the rational vectors, with mean `M a`;
* `M` is continuous and left invariant under the rational points of `U(X)`. -/
theorem integral_cutoffMeasure_besselRationalPoints_eq_integral_besselLevi (hN : N ≠ 0)
    {φ : V.besselGroup Y → W}
    {f : adelicUnitaryGroup E (1 : X → ℤˣ) → (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E]) → W}
    {M : adelicUnitaryGroup E (1 : X → ℤˣ) → W} (hφ : Continuous φ)
    (hφ_inv : ∀ γ ∈ (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y), ∀ r, φ (γ * r) = φ r)
    (hφ_eq : ∀ u (hu : u ∈ V.besselUnipotent Y) a, φ ⟨u * V.besselLeviSection Y a,
      mul_mem (V.besselUnipotent_le_besselGroup Y hu) (V.besselLeviSection_mem_besselGroup Y a)⟩ =
        f a (V.besselRow Y v u))
    (hf : ∀ a, Continuous (f a))
    (hf_per : ∀ a b, ∀ γ ∈ (standard E (q × X)).rationalVectors.range, f a (b + γ) = f a b)
    (hf_mean : ∀ a, ∫ r, f a (Quotient.out r) ∂μQ = M a) (hM : Continuous M)
    (hM_inv : ∀ γ ∈ (standard E X).rationalPoints, ∀ a, M (γ * a) = M a) :
    ∫ r, φ r ∂((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μ =
      ∫ r, M (V.besselLevi Y r)
        ∂((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μ := by
  -- `φ - M ∘ p` is integrable over `[R]`, and averaging it over the rows in the unimodular group
  -- `H = p⁻¹(U(X)(E))` gives `0` (`Subgroup.integral_cutoffMeasure_eq_zero_of_mean`).
  set Γ := (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)
  set p := V.besselLevi Y
  let H : Subgroup (V.besselGroup Y) := (standard E X).rationalPoints.comap p
  have hpΓ : Γ ≤ H := fun _ hr ↦ V.besselLevi_mem_rationalPoints Y hr
  have hMp_inv : ∀ γ ∈ Γ, ∀ r, M (p (γ * r)) = M (p r) := fun γ hγ r ↦ by
    rw [map_mul, hM_inv _ (hpΓ hγ)]
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_besselRationalPoints_mul_eq_univ Y hN
  rw [← sub_eq_zero, ← integral_sub (Γ.integrable_cutoffMeasure_of_isCompact hC hΓC hφ hφ_inv)
    (Γ.integrable_cutoffMeasure_of_isCompact hC hΓC (f := fun r ↦ M (p r))
      (hM.comp (V.continuous_besselLevi Y)) hMp_inv)]
  have hH : IsClosed (H : Set (V.besselGroup Y)) := V.isClosed_comap_besselLevi Y
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have := V.isMulRightInvariant_comap_besselLevi Y hN haar
  -- `σ` is the Levi section in `R(𝔸)`.
  let σ (a : adelicUnitaryGroup E (1 : X → ℤˣ)) : V.besselGroup Y :=
    ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩
  have hpσ (a : adelicUnitaryGroup E (1 : X → ℤˣ)) : p (σ a) = a :=
    V.besselLevi_besselLeviSection Y a
  -- The row transvection `u b` has row `b`, and `t x b = u b (x σ(p x)⁻¹)⁻¹` lies in `H`.
  let u (b : (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) : V.besselGroup Y :=
    ⟨V.besselRowTransvection Y v hv b, V.besselUnipotent_le_besselGroup Y
      (V.besselRowTransvection_mem_besselUnipotent Y v hv b)⟩
  have hpt (x : V.besselGroup Y) (b : (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) :
      p (u b * (x * (σ (p x))⁻¹)⁻¹) = 1 := by
    have hpu : p (u b) = 1 := V.besselLevi_eq_one_of_mem_besselUnipotent Y
      (V.besselRowTransvection_mem_besselUnipotent Y v hv b)
    simp [map_mul, hpu, hpσ]
  let t (x : V.besselGroup Y) (b : (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) : H :=
    ⟨u b * (x * (σ (p x))⁻¹)⁻¹, Subgroup.mem_comap.2 (hpt x b ▸ one_mem _)⟩
  obtain ⟨κ, _, hκ⟩ := exists_isProbabilityMeasure_integral_add_eq_integral_out μQ (F := W)
  refine Subgroup.integral_cutoffMeasure_eq_zero_of_mean μ
    (hφ.sub (hM.comp (V.continuous_besselLevi Y))) (fun γ hγ r ↦ by rw [hφ_inv γ hγ, hMp_inv γ hγ])
    hH hpΓ haar κ t (fun x ↦ ?_) 1 (fun x b ↦ ?_) (a := 0) (by simp) fun h x ↦ ?_
  · exact Continuous.measurable (f := t x) <|
      (((V.continuous_besselRowTransvection Y v hv).subtype_mk _).mul continuous_const).subtype_mk _
  · rw [one_smul]
    exact map_mul_right_eq_self _ _
  -- For `h ∈ H`, `h (t x b) x = h u_b σ(p x)`, and the integrand at `b` is
  -- `f_{p x} (b + row (σ(p h)⁻¹ h)) - M (p x)`, of mean `0`.
  have hph : p h ∈ (standard E X).rationalPoints := h.property
  let n : V.besselGroup Y := (σ (p h))⁻¹ * h
  have hval (b : (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E])) :
      φ (↑(h * t x b) * x) - M (p (↑(h * t x b) * x)) =
        f (p x) (b + V.besselRow Y v n) - M (p x) := by
    have e : (↑(h * t x b) * x : V.besselGroup Y) = h * u b * σ (p x) := by
      simp only [t, Subgroup.coe_mul]
      group
    have hpM : M (p (↑(h * t x b) * x)) = M (p x) := by
      rw [map_mul, Subgroup.coe_mul, map_mul, hpt, mul_one, hM_inv _ hph]
    rw [hpM, e, V.apply_mul_besselRowTransvection_mul Y v hv hN hφ_inv hφ_eq hph]
  simp_rw [hval]
  obtain ⟨h_int, h_eq⟩ := hκ (hf (p x)) (hf_per (p x)) (V.besselRow Y v n)
  rw [integral_sub h_int (integrable_const _), h_eq, hf_mean, integral_const, probReal_univ,
    one_smul, sub_self, zero_smul]

variable [MeasurableSpace (adelicUnitaryGroup E (1 : X → ℤˣ))]
  [BorelSpace (adelicUnitaryGroup E (1 : X → ℤˣ))]
  (μX : Measure (adelicUnitaryGroup E (1 : X → ℤˣ))) [μX.IsHaarMeasure]

include hv in
/-- **Integrals over `[R]` of functions of the row.** Let `N ≠ 0`, let `v` embed `q` into the
string indices of grade `1`, let `μ` and `μ_X` be left Haar measures on `R(𝔸)` and `U(X)(𝔸)`, and
`μ_Q` an invariant probability measure on `𝔸^{q × X} / E^{q × X}`. There is a real `κ` such that
`∫_{[R]} φ = κ ∫_{[U(X)]} M` whenever:
* `φ` is continuous on `R(𝔸)` and left invariant under `R(E)`;
* `φ (u σ(a)) = f_a (row u)` for `u ∈ U` and `a ∈ U(X)(𝔸)`, `σ` the Levi section;
* each `f_a` is continuous and periodic under the rational vectors, with mean `M a`;
* `M` is continuous and left invariant under the rational points of `U(X)`. -/
theorem exists_integral_cutoffMeasure_besselRationalPoints_eq_smul (hN : N ≠ 0) :
    ∃ κ : ℝ, ∀ (φ : V.besselGroup Y → W)
      (f : adelicUnitaryGroup E (1 : X → ℤˣ) →
        (q × X → InfiniteAdeleRing E) × (q × X → 𝔸ᶠ[E]) → W)
      (M : adelicUnitaryGroup E (1 : X → ℤˣ) → W), Continuous φ →
      (∀ γ ∈ (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y), ∀ r, φ (γ * r) = φ r) →
      (∀ u (hu : u ∈ V.besselUnipotent Y) a, φ ⟨u * V.besselLeviSection Y a,
        mul_mem (V.besselUnipotent_le_besselGroup Y hu) (V.besselLeviSection_mem_besselGroup Y a)⟩ =
          f a (V.besselRow Y v u)) →
      (∀ a, Continuous (f a)) →
      (∀ a b, ∀ γ ∈ (standard E (q × X)).rationalVectors.range, f a (b + γ) = f a b) →
      (∀ a, ∫ r, f a (Quotient.out r) ∂μQ = M a) → Continuous M →
      (∀ γ ∈ (standard E X).rationalPoints, ∀ a, M (γ * a) = M a) →
      ∫ r, φ r ∂((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μ =
        κ • ∫ a, M a ∂(standard E X).rationalPoints.cutoffMeasure μX := by
  borelize W
  -- `U(X)(𝔸)` and `R(𝔸)` are unimodular, so `∫_{[R]} M ∘ p = κ ∫_{[U(X)]} M` for one `κ`, as `p`
  -- is onto, with section `σ`, and carries `R(E)` into the rational points.
  obtain ⟨CX, hCX, hΓCX⟩ := (standard E X).exists_isCompact_rationalPoints_mul_eq_univ
  have := (standard E X).rationalPoints.isFiniteMeasure_cutoffMeasure_of_isCompact (μ := μX) hCX
    hΓCX
  have : μX.IsMulRightInvariant :=
    Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (standard E X).rationalPoints
  have := V.isMulRightInvariant_besselGroup Y μ hN
  obtain ⟨κ, hκ⟩ := Subgroup.exists_integral_comp_cutoffMeasure_eq_smul (V := W)
    ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)) μX μ (V.continuous_besselLevi Y)
    (fun a ↦ ⟨⟨_, V.besselLeviSection_mem_besselGroup Y a⟩, V.besselLevi_besselLeviSection Y a⟩)
    fun _ hr ↦ V.besselLevi_mem_rationalPoints Y hr
  exact ⟨κ, fun φ f M hφ hφ_inv hφ_eq hf hf_per hf_mean hM hM_inv ↦
    (V.integral_cutoffMeasure_besselRationalPoints_eq_integral_besselLevi Y μ v hv μQ hN hφ hφ_inv
      hφ_eq hf hf_per hf_mean hM hM_inv).trans (hκ M hM.measurable hM_inv)⟩

end TauCeti.FramedHermitianSpace
