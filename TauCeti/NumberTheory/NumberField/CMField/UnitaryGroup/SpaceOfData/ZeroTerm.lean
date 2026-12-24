/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.IsotropicMean
public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.CoreVec
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Analysis.HeisenbergModel.ThetaFunctional.OrthogonalSum
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData

/-!
# Zero terms and slices along an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over a framed
hermitian space `V₀` of signs `s₀`, with isotropic frames `k, l` of rank `p` and core `ι`. Let `θ`
be a bounded form on the space of data `𝒮(V)` invariant under the rational vectors of `V`, `μ` a
measure on `𝔸^p / E^p`, and `θ₀` a theta functional of `V₀` for a measure `ν₀` on the core
quotient `𝔸^{n₀} / E^{n₀}`. The **zero term** `ev_D : 𝒮(V) → 𝒮(V₀)` is the bounded map determined
by its theta values `θ₀(ϱ(y) ev_D f) = ∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`, the integral running
over `b ∈ 𝔸^p / E^p`. Its translates `f[ξ] = ev_D(ϱ(x⁻¹ l ξ) f)`, `ξ ∈ 𝔸^p`, along the frame `l`
are the **slices** of `f`.

The zero term exists when `θ` is invariant under the rational vectors of `V`, `μ` is finite, `ν₀`
is a right-invariant probability measure and `E` contains primitive fourth and seventh roots of
unity. Its uniqueness, its equivariance along the core and, for a right-invariant `μ` and `θ`
invariant under the rational vectors of `V`, its invariance along `k` hold whenever `ν₀` is finite
and right-invariant, without the roots of unity and without `μ` finite.

The adelic vectors `x⁻¹ l a`, `x⁻¹ k b` and `x⁻¹ ι x₀ w` of the splitting
(`TauCeti.IsotropicSplitting.lVec`, `TauCeti.IsotropicSplitting.kVec`,
`TauCeti.IsotropicSplitting.coreVec`) and the Heisenberg datum of `V` on them come from
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors`.

## Main definitions

* `TauCeti.IsotropicSplitting.kMean`: the mean `ℓ_D` of `θ` along the frame `k`.
* `TauCeti.IsotropicSplitting.HasZeroTermValues`: a bounded map `𝒮(V) → 𝒮(V₀)` has the theta
  values of the zero term.
* `TauCeti.IsotropicSplitting.zeroTerm`: the zero term `ev_D`.
* `TauCeti.IsotropicSplitting.slice`: the slices `f ↦ f[ξ]`.
* `TauCeti.IsotropicSplitting.IsMixedLaw`: the transformation law of a family of slices under the
  Heisenberg operators of `l`, the core and `k`.

## Main results

* `TauCeti.IsotropicSplitting.exists_hasZeroTermValues`,
  `TauCeti.IsotropicSplitting.apply_dataHeisenbergRep_zeroTerm`,
  `TauCeti.IsotropicSplitting.existsUnique_hasZeroTermValues`: for `E` containing primitive
  fourth and seventh roots of unity, `θ` invariant under the rational vectors of `V`, a finite `μ`
  and a right-invariant probability measure `ν₀`, the zero term exists, is unique, and has the
  stated theta values.
* `TauCeti.IsotropicSplitting.apply_zeroTerm_eq_kMean`: under these assumptions,
  `θ₀(ev_D f) = ℓ_D(f)`.
* `TauCeti.IsotropicSplitting.apply_zeroTerm_eq_quotientMean`: if moreover `μ` is a right-invariant
  probability measure, `θ₀(ev_D f)` is the mean of the theta values of `f` along the frame `k`.
* `TauCeti.IsotropicSplitting.norm_sub_apply_zeroTerm_le`: `‖θ(f) - θ₀(ev_D f)‖` is at most a bound
  for the differences `‖θ(f) - θ(ϱ(x⁻¹ k b) f)‖`, for a probability measure `μ`.
* `TauCeti.IsotropicSplitting.apply_dataHeisenbergRep_zeroTerm_of_exists`,
  `TauCeti.IsotropicSplitting.zeroTerm_eq_zero_of_not_exists`: for any `θ`, `θ₀` and `μ`, `ev_D`
  has the stated theta values whenever some bounded map has them, and is `0` otherwise.
* `TauCeti.IsotropicSplitting.zeroTerm_of_isEmpty`,
  `TauCeti.IsotropicSplitting.zeroTerm_evalCLM_zero`: over the zero space, for a finite `μ` and a
  nonzero `θ₀`, the zero term is `f ↦ θ₀(vac)⁻¹ ℓ_D(f) · vac`; for evaluation at the point it is
  `f ↦ ℓ_D(f) · vac`.
* `TauCeti.IsotropicSplitting.apply_zeroTerm_dataHeisenbergRep_kVec_add_coreVec`: for any
  `μ` and `θ₀` and lattice-invariant `θ`, the value `θ₀(ev_D f)` is invariant under rational
  translations in the span of `k` and the core.
* `TauCeti.IsotropicSplitting.zeroTerm_dataHeisenbergRep_coreVec`,
  `TauCeti.IsotropicSplitting.zeroTerm_dataHeisenbergRep_kVec`: for a finite right-invariant
  `ν₀`, `ev_D` is equivariant along the core and, for a right-invariant `μ` and `θ` invariant
  under the rational vectors of `V`, invariant along `k`.
* `TauCeti.IsotropicSplitting.isMixedLaw_slice`: for a right-invariant `μ`, `θ` invariant under
  the rational vectors of `V` and a finite right-invariant `ν₀`, the slices satisfy the mixed law.
* `TauCeti.IsotropicSplitting.IsMixedLaw.apply_zero_dataHeisenbergRep_lVec`: a family with the
  mixed law is determined by its value at `0`, `T_ξ f = T_0(ϱ(x⁻¹ l ξ) f)`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.apply_dataHeisenbergRep_kVec`: in a family with the mixed
  law, the operators along `k` act by characters, `T_ξ(ϱ(x⁻¹ k b) f) = β_1(2ξ, b) T_ξ f`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.apply_add`,
  `TauCeti.IsotropicSplitting.IsMixedLaw.continuous_apply`,
  `TauCeti.IsotropicSplitting.IsMixedLaw.norm_apply_le`: a family with the mixed law moves along
  `l`, `T_{ξ+a} f = T_ξ(ϱ(x⁻¹ l a) f)`, so `ξ ↦ T_ξ f` is continuous and `‖T_ξ f‖ ≤ ‖T_0‖ ‖f‖`.
* `TauCeti.IsotropicSplitting.isMixedLaw_comp_dataHeisenbergRep_lVec`: the translates along `l`
  of a bounded map invariant along `k` and equivariant along the core have the mixed law.

## References

Ported from `src/Lib/Weil/MixedModel/ZeroTerm.lean` (the zero term and the slices) and
`IsMixedLaw` in `src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source fixes `θ` to be the theta
functional of `V` and the measure to be the Haar probability measure; here `θ` is any lattice
invariant form and `μ` any measure, finite or right-invariant where needed. The bound
`TauCeti.IsotropicSplitting.norm_sub_apply_zeroTerm_le` is adapted from
`New.SiegelWeil.norm_theta_sub_zeroTerm_le` in `src/New/OneLift/FalseLifts/HyperbolicPlaneStep.lean`
of the same repository and commit, where the splitting is that of `Hom(W′, V)` along one plane.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}

/-! ### The mean along the frame `k` -/

/-- A form invariant under the rational vectors of `V` is invariant under the rational vectors
`x⁻¹ k γ`, `γ ∈ E^p`, of the frame `k`. -/
theorem apply_dataHeisenbergRep_kVec_of_mem
    (hθ : IsLatticeInvariant V.rationalVectors θ) :
    ∀ γ ∈ (FramedHermitianSpace.standard E p).rationalVectors.range, ∀ f,
      θ (W.dataHeisenbergRep s (D.kVec γ) f) = θ f := by
  rintro _ ⟨γ, rfl⟩ f
  rw [kVec_rationalVectors, dataHeisenbergRep_eq]
  exact hθ.apply_heisenbergRep _ f

/-! ### The zero term -/

variable (θ θ₀) in
/-- A bounded map `L : 𝒮(V) → 𝒮(V₀)` **has the theta values of the zero term** if its theta values
`θ₀(ϱ(y) L f)` are the means `∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` of the theta values of `f`
along the frame `k`, the integral running over `b ∈ 𝔸^p / E^p`. -/
def HasZeroTermValues (L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀) : Prop :=
  ∀ f y, θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
    ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ

/-- A bounded map `L` has the theta values of the zero term iff
`θ₀(ϱ(y) L f) = ∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` for all `f` and `y`. -/
theorem hasZeroTermValues_iff {L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀} :
    D.HasZeroTermValues W μ θ θ₀ L ↔ ∀ f y, θ₀ (W.dataHeisenbergRep s₀ y (L f)) =
      ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ :=
  Iff.rfl

variable (θ θ₀) in
open scoped Classical in
/-- The **zero term** `ev_D : 𝒮(V) → 𝒮(V₀)` of a splitting `D`, for forms `θ` on `𝒮(V)` and `θ₀`
on `𝒮(V₀)` and a measure `μ` on `𝔸^p / E^p`: the bounded map whose theta values
`θ₀(ϱ(y) ev_D f)` are the means `∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` of the theta values of `f`
along the frame `k` (`TauCeti.IsotropicSplitting.HasZeroTermValues`). It is a map with these theta
values if one exists, and `0` otherwise
(`TauCeti.IsotropicSplitting.apply_dataHeisenbergRep_zeroTerm_of_exists`,
`TauCeti.IsotropicSplitting.zeroTerm_eq_zero_of_not_exists`). Such a map exists and is unique
when `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational
vectors of `V`, `μ` is finite, and `θ₀` is a theta functional of `V₀` for a right-invariant
probability measure `ν₀` on the core quotient `𝔸^{n₀} / E^{n₀}`
(`TauCeti.IsotropicSplitting.existsUnique_hasZeroTermValues`). Uniqueness alone needs only `ν₀`
finite and right-invariant (`TauCeti.IsotropicSplitting.eq_zeroTerm`). -/
def zeroTerm : W.spaceOfData s →L[ℂ] W.spaceOfData s₀ :=
  if h : ∃ L, D.HasZeroTermValues W μ θ θ₀ L then h.choose else 0

/-- If some bounded map has the theta values of the zero term, so does the zero term:
`θ₀(ϱ(y) ev_D f) = ∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`. -/
theorem apply_dataHeisenbergRep_zeroTerm_of_exists (h : ∃ L, D.HasZeroTermValues W μ θ θ₀ L)
    (f : W.spaceOfData s) (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    θ₀ (W.dataHeisenbergRep s₀ y (D.zeroTerm W μ θ θ₀ f)) =
      ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ := by
  simp only [zeroTerm, h, ↓reduceDIte]
  exact h.choose_spec f y

/-- If no bounded map has the theta values of the zero term, the zero term is `0`. -/
theorem zeroTerm_eq_zero_of_not_exists (h : ¬∃ L, D.HasZeroTermValues W μ θ θ₀ L) :
    D.zeroTerm W μ θ θ₀ = 0 := by
  rw [zeroTerm, dite_eq_right h]

variable (θ₀) in
/-- If `θ` is lattice-invariant, translating by `x⁻¹ (k a + ι b)` for rational vectors `a` and
`b` preserves `θ₀(ev_D f)` for any measure `μ` and any bounded form `θ₀` on the core. -/
theorem apply_zeroTerm_dataHeisenbergRep_kVec_add_coreVec
    (hθ : IsLatticeInvariant V.rationalVectors θ) (a : p → E) (b : n₀ → E) (f : W.spaceOfData s) :
    θ₀ (D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s
      (D.kVec ((FramedHermitianSpace.standard E p).rationalVectors a) +
        D.coreVec (V₀.rationalVectors b)) f)) = θ₀ (D.zeroTerm W μ θ θ₀ f) := by
  by_cases h : ∃ L, D.HasZeroTermValues W μ θ θ₀ L
  · have he (v : W.spaceOfData s) := D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ h v 0
    simp only [HeisenbergDatum.Representation.zero_apply, map_zero, zero_add] at he
    rw [he, he]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    -- Both components are orthogonal to k, so the translation commutes with the integrand's
    -- Heisenberg operator. The lattice-invariant form θ then absorbs the rational translation.
    have hphase : adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
        (D.kVec (Quotient.out q)) (D.kVec ((FramedHermitianSpace.standard E p).rationalVectors a) +
          D.coreVec (V₀.rationalVectors b)) = 1 := by
      simp only [HeisenbergDatum.map_add_right, adelicHeisenbergDatum_kVec_kVec,
        adelicHeisenbergDatum_kVec_coreVec, one_mul]
    rw [HeisenbergDatum.Representation.apply_apply_comm]
    simp only [hphase, one_pow, one_smul]
    rw [kVec_rationalVectors, coreVec_rationalVectors, ← map_add, dataHeisenbergRep_eq]
    exact hθ.apply_heisenbergRep _ _
  · simp [D.zeroTerm_eq_zero_of_not_exists W μ h]

/-- The core and the frame `k` are orthogonal, so their operators compose without a phase:
`ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) = ϱ(x⁻¹ k b) ϱ(x⁻¹ ι x₀ y)`. -/
theorem dataHeisenbergRep_coreVec_add_kVec
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (D.coreVec y + D.kVec b) f =
      W.dataHeisenbergRep s (D.kVec b) (W.dataHeisenbergRep s (D.coreVec y) f) := by
  rw [add_comm, HeisenbergDatum.Representation.apply_add_of_apply_eq_one _
    (D.adelicHeisenbergDatum_kVec_coreVec _ _ b y)]

/-! ### Slices and the mixed law -/

variable (θ θ₀) in
/-- The **slice** `f ↦ f[ξ] = ev_D(ϱ(x⁻¹ l ξ) f)` at `ξ ∈ 𝔸^p`, a bounded map `𝒮(V) → 𝒮(V₀)`. -/
def slice (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    W.spaceOfData s →L[ℂ] W.spaceOfData s₀ :=
  D.zeroTerm W μ θ θ₀ ∘L W.dataHeisenbergRep s (D.lVec ξ)

/-- The slice at `ξ` is the zero term of the translate by `x⁻¹ l ξ`. -/
theorem slice_apply (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.slice W μ θ θ₀ ξ f = D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.lVec ξ) f) :=
  (rfl)

/-- The slice at `0` is the zero term. -/
@[simp]
theorem slice_zero : D.slice W μ θ θ₀ 0 = D.zeroTerm W μ θ θ₀ := by
  ext1 f
  rw [slice_apply, map_zero, HeisenbergDatum.Representation.zero_apply]

/-- A family `T_ξ : 𝒮(V) → 𝒮(V₀)`, `ξ ∈ 𝔸^p`, of bounded maps has the **mixed law** of the
splitting `D` if `T_ξ(ϱ(x⁻¹(l a + ι x₀ w + k b)) f) = ψ(½ j · b*(2ξ + a)) · ϱ(w) T_{ξ+a} f` for
all `a, b ∈ 𝔸^p`, adelic vectors `w` of `V₀` and `f`. The phase is the datum
`β_1(2ξ + a, b)` of the standard signs on `𝔸^p`, written with `2ξ + a = ξ + (ξ + a)`. -/
def IsMixedLaw (T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →
    W.spaceOfData s →L[ℂ] W.spaceOfData s₀) : Prop :=
  ∀ ξ a w b f, T ξ (W.dataHeisenbergRep s (D.lVec a + D.coreVec w + D.kVec b) f) =
    adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (ξ + (ξ + a)) b •
      W.dataHeisenbergRep s₀ w (T (ξ + a) f)

/-- A family `T_ξ` has the mixed law of `D` iff
`T_ξ(ϱ(x⁻¹(l a + ι x₀ w + k b)) f) = β_1(ξ + (ξ + a), b) · ϱ(w) T_{ξ+a} f` for all
`ξ, a, w, b` and `f`. -/
theorem isMixedLaw_iff {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →
    W.spaceOfData s →L[ℂ] W.spaceOfData s₀} :
    D.IsMixedLaw W T ↔ ∀ ξ a w b f,
      T ξ (W.dataHeisenbergRep s (D.lVec a + D.coreVec w + D.kVec b) f) =
        adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (ξ + (ξ + a)) b •
          W.dataHeisenbergRep s₀ w (T (ξ + a) f) :=
  Iff.rfl

variable {D W} in
/-- A family with the mixed law is the translate of its value at `0`: `T_ξ f = T_0(ϱ(x⁻¹ l ξ) f)`.
-/
@[simp]
theorem IsMixedLaw.apply_zero_dataHeisenbergRep_lVec
    {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T) (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    T 0 (W.dataHeisenbergRep s (D.lVec ξ) f) = T ξ f := by
  simpa using (isMixedLaw_iff D W).1 hT 0 ξ 0 0 f

variable {D W} in
/-- In a family with the mixed law, the Heisenberg operator of a vector `x⁻¹ k b` acts at the index
`ξ` as the scalar `β_1(2ξ, b)`. -/
theorem IsMixedLaw.apply_dataHeisenbergRep_kVec
    {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T) (ξ b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) :
    T ξ (W.dataHeisenbergRep s (D.kVec b) f) =
      adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (ξ + ξ) b • T ξ f := by
  simpa using (isMixedLaw_iff D W).1 hT ξ 0 0 b f

variable {D W} in
/-- A family with the mixed law moves along `l`: `T_{ξ+a} f = T_ξ(ϱ(x⁻¹ l a) f)`. -/
theorem IsMixedLaw.apply_add
    {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T) (ξ a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) : T (ξ + a) f = T ξ (W.dataHeisenbergRep s (D.lVec a) f) := by
  simpa using ((isMixedLaw_iff D W).1 hT ξ a 0 0 f).symm

variable {D W} in
/-- For a family with the mixed law, `ξ ↦ T_ξ f` is continuous. -/
theorem IsMixedLaw.continuous_apply
    {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    Continuous fun ξ ↦ T ξ f := by
  simp only [← hT.apply_zero_dataHeisenbergRep_lVec _ f]
  exact (T 0).continuous.comp ((W.dataHeisenbergRep s).continuous_apply_apply
    (map_continuous D.lVec) continuous_const)

variable {D W} in
/-- For a family with the mixed law, `‖T_ξ f‖ ≤ ‖T_0‖ ‖f‖`. -/
theorem IsMixedLaw.norm_apply_le
    {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T)
    (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    ‖T ξ f‖ ≤ ‖T 0‖ * ‖f‖ := by
  rw [← hT.apply_zero_dataHeisenbergRep_lVec]
  exact ((T 0).le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply])

variable {D W} in
/-- A bounded map `L : 𝒮(V) → 𝒮(V₀)` invariant along the frame `k`,
`L(ϱ(x⁻¹ k b) f) = L f`, and equivariant along the core, `L(ϱ(x⁻¹ ι x₀ w) f) = ϱ(w) L f`, has
translates `ξ ↦ L ∘ ϱ(x⁻¹ l ξ)` with the mixed law. -/
theorem isMixedLaw_comp_dataHeisenbergRep_lVec {L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hk : ∀ b f, L (W.dataHeisenbergRep s (D.kVec b) f) = L f)
    (hcore : ∀ w f, L (W.dataHeisenbergRep s (D.coreVec w) f) = W.dataHeisenbergRep s₀ w (L f)) :
    D.IsMixedLaw W fun ξ ↦ L ∘L W.dataHeisenbergRep s (D.lVec ξ) := by
  intro ξ a w b f
  set ϱ := W.dataHeisenbergRep s
  set β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
  set β₁ := adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint (1 : p → ℤˣ)
  have h_phase : β (D.lVec ξ) (D.lVec a + D.coreVec w + D.kVec b) = β₁ ξ b := by
    simp only [β, β₁, HeisenbergDatum.map_add_right, adelicHeisenbergDatum_lVec_lVec,
      adelicHeisenbergDatum_lVec_coreVec, adelicHeisenbergDatum_lVec_kVec, one_mul]
  have h_swap : β₁ (ξ + a) b * β (D.kVec b) (D.lVec (ξ + a)) = 1 := by
    rw [← D.adelicHeisenbergDatum_lVec_kVec (W.j / 2) W.half_j_mem_skewAdjoint (ξ + a) b,
      HeisenbergDatum.apply_mul_apply_swap]
  have h_vec : D.kVec b + (D.coreVec w + D.lVec (ξ + a)) =
      D.lVec ξ + (D.lVec a + D.coreVec w + D.kVec b) := by
    rw [map_add]
    abel
  -- `ϱ(l ξ + (l a + ι w + k b)) = β₁(ξ + a, b) ϱ(k b) ϱ(ι w) ϱ(l (ξ + a))`.
  have h_op : β₁ (ξ + a) b • ϱ (D.kVec b) (ϱ (D.coreVec w) (ϱ (D.lVec (ξ + a)) f)) =
      ϱ (D.lVec ξ + (D.lVec a + D.coreVec w + D.kVec b)) f :=
    calc β₁ (ξ + a) b • ϱ (D.kVec b) (ϱ (D.coreVec w) (ϱ (D.lVec (ξ + a)) f))
        = β₁ (ξ + a) b • ϱ (D.kVec b) (ϱ (D.coreVec w + D.lVec (ξ + a)) f) := by
          rw [ϱ.apply_add_of_apply_eq_one (adelicHeisenbergDatum_coreVec_lVec ..)]
      _ = (β₁ (ξ + a) b * β (D.kVec b) (D.lVec (ξ + a))) •
            ϱ (D.kVec b + (D.coreVec w + D.lVec (ξ + a))) f := by
          rw [ϱ.apply_apply, HeisenbergDatum.map_add_right, adelicHeisenbergDatum_kVec_coreVec,
            one_mul, smul_smul]
      _ = ϱ (D.lVec ξ + (D.lVec a + D.coreVec w + D.kVec b)) f := by
          rw [h_swap, one_smul, h_vec]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    HeisenbergDatum.Representation.apply_apply, h_phase, ← h_op, map_smul, map_smul, hk, hcore,
    smul_smul, ← HeisenbergDatum.map_add_left]

variable [IsFiniteMeasure μ]

/-- The **mean along the frame `k`** of a form `θ` invariant under the rational vectors of `V`,
for a finite measure `μ`: the bounded form `ℓ_D(f) = ∫ θ(ϱ(x⁻¹ k b) f) dμ(b)` over
`b ∈ 𝔸^p / E^p`, the integrand being evaluated at a representative `b` of each class. -/
def kMean (hθ : IsLatticeInvariant V.rationalVectors θ) : W.spaceOfData s →L[ℂ] ℂ :=
  (W.dataHeisenbergRep s).isotropicMean μ (D.adelicHeisenbergDatum_kVec_kVec _ _)
    (D.apply_dataHeisenbergRep_kVec_of_mem W hθ)

variable (hθ : IsLatticeInvariant V.rationalVectors θ)

/-- The mean along the frame `k` is `ℓ_D(f) = ∫ θ(ϱ(x⁻¹ k b) f) dμ(b)`. -/
theorem kMean_apply (f : W.spaceOfData s) :
    D.kMean W μ hθ f = ∫ q, θ (W.dataHeisenbergRep s (D.kVec (Quotient.out q)) f) ∂μ :=
  HeisenbergDatum.Representation.isotropicMean_apply _ _ _ _ f

/-- The mean of the theta values of `f` along the frame `k`, read at `x⁻¹ ι x₀ y`, is the mean
along `k` of `ϱ(x⁻¹ ι x₀ y) f`. -/
theorem integral_apply_dataHeisenbergRep_coreVec_add_kVec (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ =
      D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec y) f) := by
  simp only [kMean_apply, dataHeisenbergRep_coreVec_add_kVec]

/-- The mean along the frame `k` is invariant under the rational vectors of the core:
`ℓ_D(ϱ(x⁻¹ ι γ) f) = ℓ_D(f)` for `γ ∈ E^{n₀}`. -/
theorem kMean_dataHeisenbergRep_coreVec_rationalVectors (γ : n₀ → E) (f : W.spaceOfData s) :
    D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec (V₀.rationalVectors γ)) f) =
      D.kMean W μ hθ f := by
  rw [kMean_apply, kMean_apply]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [HeisenbergDatum.Representation.apply_apply_comm, adelicHeisenbergDatum_kVec_coreVec,
    one_pow, one_smul, coreVec_rationalVectors, dataHeisenbergRep_eq]
  exact hθ.apply_heisenbergRep _ _

/-- For a finite right-invariant measure `μ`, the mean along the frame `k` is invariant along `k`:
`ℓ_D(ϱ(x⁻¹ k b) f) = ℓ_D(f)`. -/
theorem kMean_dataHeisenbergRep_kVec [μ.IsAddRightInvariant]
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.kMean W μ hθ (W.dataHeisenbergRep s (D.kVec b) f) = D.kMean W μ hθ f :=
  HeisenbergDatum.Representation.isotropicMean_apply_map _ _ _ _ b f

/-- **Over the zero space the zero term is a multiple of the mean along `k`**: when the core `V₀`
is the zero space (`n₀` empty), for a finite measure `μ`, a form `θ` invariant under the rational
vectors of `V` and a nonzero form `θ₀` on `𝒮(V₀)`, the zero term is
`ev_D f = θ₀(vac)⁻¹ ℓ_D(f) · vac`. -/
theorem zeroTerm_of_isEmpty [IsEmpty n₀] (hθ₀ : θ₀ ≠ 0) :
    D.zeroTerm W μ θ θ₀ =
      ((θ₀ (W.dataVacuum s₀))⁻¹ • D.kMean W μ hθ).smulRight (W.dataVacuum s₀) := by
  -- On the zero space every vector is `v 0 • vac`, so `θ₀ v = v 0 · θ₀(vac)` with `θ₀(vac) ≠ 0`.
  have hv (v : W.spaceOfData s₀) : v = v 0 • W.dataVacuum s₀ := by
    rw [dataVacuum_eq, ← eq_apply_zero_smul_vacuum]
  have hθv (v : W.spaceOfData s₀) : θ₀ v = v 0 * θ₀ (W.dataVacuum s₀) := by
    conv_lhs => rw [hv v]
    rw [map_smul, smul_eq_mul]
  have hc : θ₀ (W.dataVacuum s₀) ≠ 0 := fun hc ↦ hθ₀ (ContinuousLinearMap.ext fun v ↦ by
    rw [hθv, hc, mul_zero]
    rfl)
  have hL : D.HasZeroTermValues W μ θ θ₀
      (((θ₀ (W.dataVacuum s₀))⁻¹ • D.kMean W μ hθ).smulRight (W.dataVacuum s₀)) :=
    (hasZeroTermValues_iff _ _ _).2 fun f y ↦ by
      simp only [Subsingleton.elim y 0, map_zero, zero_add,
        HeisenbergDatum.Representation.zero_apply, ContinuousLinearMap.smulRight_apply, map_smul,
        _root_.smul_apply, smul_eq_mul]
      rw [mul_right_comm, inv_mul_cancel₀ hc, one_mul, kMean_apply]
  ext1 f
  have h := (D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ ⟨_, hL⟩ f 0).trans (hL f 0).symm
  rw [HeisenbergDatum.Representation.zero_apply, HeisenbergDatum.Representation.zero_apply] at h
  rw [hv (D.zeroTerm W μ θ θ₀ f), mul_right_cancel₀ hc ((hθv _).symm.trans (h.trans (hθv _)))]
  exact (hv _).symm

/-- **Over the zero space the zero term is the mean along `k`**: when the core `V₀` is the zero
space (`n₀` empty), for a finite measure `μ`, a form `θ` invariant under the rational vectors of
`V`, and evaluation at the point as the form on `𝒮(V₀)`, the zero term is
`ev_D f = ℓ_D(f) · vac`. -/
theorem zeroTerm_evalCLM_zero [IsEmpty n₀] :
    D.zeroTerm W μ θ (evalCLM 0) = (D.kMean W μ hθ).smulRight (W.dataVacuum s₀) := by
  have h : evalCLM 0 (W.dataVacuum s₀) = 1 := by
    rw [evalCLM_apply, dataVacuum_eq, vacuum_apply_zero]
  rw [D.zeroTerm_of_isEmpty W μ hθ fun h0 ↦ by simp [h0] at h, h, inv_one, one_smul]

/-! ### Uniqueness of the zero term and its transformation laws -/

variable {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

omit [IsFiniteMeasure μ] in
include hθ₀ in
/-- **The zero term is unique**: for `θ₀` a theta functional of `V₀` for a finite right-invariant
measure `ν₀` on the core quotient, a bounded map whose theta values `θ₀(ϱ(y) L f)` are the means
`∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` is the zero term. -/
theorem eq_zeroTerm [IsFiniteMeasure ν₀] {L : W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hL : D.HasZeroTermValues W μ θ θ₀ L) : L = D.zeroTerm W μ θ θ₀ := by
  ext1 f
  refine hθ₀.injective_apply_heisenbergRep (funext fun y ↦ ?_)
  rw [← dataHeisenbergRep_eq]
  exact (hL f y).trans (D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ ⟨L, hL⟩ f y).symm

omit [IsFiniteMeasure μ] in
include hθ₀ in
/-- The zero term is equivariant along the core: `ev_D(ϱ(x⁻¹ ι x₀ w) f) = ϱ(w) ev_D f`, for `θ₀`
a theta functional of `V₀` for a finite right-invariant measure `ν₀` on the core quotient. -/
theorem zeroTerm_dataHeisenbergRep_coreVec [IsFiniteMeasure ν₀]
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.coreVec w) f) =
      W.dataHeisenbergRep s₀ w (D.zeroTerm W μ θ θ₀ f) := by
  by_cases h : ∃ L, D.HasZeroTermValues W μ θ θ₀ L
  · refine hθ₀.injective_apply_heisenbergRep (funext fun y ↦ ?_)
    beta_reduce
    rw [← dataHeisenbergRep_eq, HeisenbergDatum.Representation.apply_apply, map_smul,
      D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ h,
      D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ h, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    beta_reduce
    -- `ϱ(ι y + k b) ϱ(ι w) = β₀(y, w) ϱ(ι (y + w) + k b)`, as `k` is orthogonal to the core.
    rw [HeisenbergDatum.Representation.apply_apply, map_smul, HeisenbergDatum.map_add_left,
      adelicHeisenbergDatum_coreVec_coreVec, adelicHeisenbergDatum_kVec_coreVec, mul_one,
      smul_eq_mul, map_add, add_right_comm]
  · simp [D.zeroTerm_eq_zero_of_not_exists W μ h]

omit [IsFiniteMeasure μ] in
include hθ hθ₀ in
/-- The zero term is invariant along the frame `k`: `ev_D(ϱ(x⁻¹ k b) f) = ev_D f`, for a
right-invariant measure `μ`, `θ` invariant under the rational vectors of `V` and `θ₀` a theta
functional of `V₀` for a finite right-invariant measure `ν₀` on the core quotient. -/
theorem zeroTerm_dataHeisenbergRep_kVec [μ.IsAddRightInvariant] [IsFiniteMeasure ν₀]
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (D.kVec b) f) = D.zeroTerm W μ θ θ₀ f := by
  by_cases h : ∃ L, D.HasZeroTermValues W μ θ θ₀ L
  · refine hθ₀.injective_apply_heisenbergRep (funext fun y ↦ ?_)
    beta_reduce
    rw [← dataHeisenbergRep_eq, D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ h,
      D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ h]
    simp only [D.dataHeisenbergRep_coreVec_add_kVec W]
    rw [HeisenbergDatum.Representation.apply_apply_comm, adelicHeisenbergDatum_coreVec_kVec,
      one_pow, one_smul]
    exact (W.dataHeisenbergRep s).integral_apply_map_out_apply_map μ
      (D.adelicHeisenbergDatum_kVec_kVec _ _) (D.apply_dataHeisenbergRep_kVec_of_mem W hθ) b _
  · simp [D.zeroTerm_eq_zero_of_not_exists W μ h]

omit [IsFiniteMeasure μ] in
include hθ hθ₀ in
/-- **The slices have the mixed law**: for a right-invariant measure `μ`, `θ` invariant under the
rational vectors of `V` and `θ₀` a theta functional of `V₀` for a finite right-invariant measure
`ν₀` on the core quotient,
`(ϱ(x⁻¹(l a + ι x₀ w + k b)) f)[ξ] = ψ(½ j · b*(2ξ + a)) · ϱ(w) f[ξ + a]`. -/
theorem isMixedLaw_slice [μ.IsAddRightInvariant] [IsFiniteMeasure ν₀] :
    D.IsMixedLaw W (D.slice W μ θ θ₀) :=
  isMixedLaw_comp_dataHeisenbergRep_lVec (D.zeroTerm_dataHeisenbergRep_kVec W μ hθ hθ₀)
    (D.zeroTerm_dataHeisenbergRep_coreVec W μ hθ₀)

/-! ### Existence of the zero term -/

variable [IsProbabilityMeasure ν₀]

include hθ₀ in
/-- **The mean along `k` factors over products.** Let `E` contain primitive fourth and seventh
roots of unity, let `θ` be invariant under the rational vectors of `V` and `μ` be finite, let `θ₀`
be a theta functional of `V₀` for a right-invariant probability measure `ν₀` on the core quotient,
let `e : n₁ ⊕ n₀ ≃ n` split the signs `s` into `s₁` and `s₀`, and let `g ∈ G(s)` carry the core
coordinates `(0, y)` of `e` to `x⁻¹ ι x₀ y`, that is `g • (0, y) = x⁻¹ ι x₀ y`. Then there is a
bounded form `c` on the space of data of `s₁` with `ℓ_D(ω(g)(w ⊠ v)) = c(w) · θ₀(v)` for
`w ∈ 𝒮(s₁)` and `v ∈ 𝒮(V₀)`. -/
theorem exists_kMean_dataWeilRep_boxProd_eq_mul {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    {s₁ : n₁ → ℤˣ} {e : n₁ ⊕ n₀ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₀) {g : adelicUnitaryGroup E s}
    (hg : ∀ y, g • adelicSplitEquiv E e (0, y) = D.coreVec y) :
    ∃ c : W.spaceOfData s₁ →L[ℂ] ℂ, ∀ w v,
      D.kMean W μ hθ (W.dataWeilRep s h₄ h₇ g (W.boxProd hs w v)) = c w * θ₀ v := by
  set ℓ := D.kMean W μ hθ
  set ω := W.dataWeilRep s h₄ h₇
  -- `ℓ ∘ ω(g)` is invariant under the core lattice, embedded as `(0, γ)`.
  have hφ (γ : n₀ → E) : ((W.splitOrthogonalSum hs).equiv.toAddEquiv.toAddMonoidHom.comp
      ((AddMonoidHom.inr _ _).comp V₀.rationalVectors)) γ =
        (W.splitOrthogonalSum hs).equiv (0, V₀.rationalVectors γ) := by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, AddEquiv.coe_toAddMonoidHom,
      ContinuousAddEquiv.toAddEquiv_eq_coe, AddEquiv.coe_toAddEquiv]
  have h_core : IsLatticeInvariant ((W.splitOrthogonalSum hs).equiv.toAddEquiv.toAddMonoidHom.comp
      ((AddMonoidHom.inr _ _).comp V₀.rationalVectors)) (ℓ ∘L ω g) := by
    refine isLatticeInvariant_iff.2 fun γ v ↦ ?_
    rw [hφ, W.splitOrthogonalSum_equiv hs, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← dataHeisenbergRep_eq, dataWeilRep_dataHeisenbergRep, hg,
      kMean_dataHeisenbergRep_coreVec_rationalVectors]
  -- For fixed `w`, `v ↦ ℓ (ω(g) (w ⊠ v))` is invariant, so it is a multiple of `θ₀`.
  have h_inv (w) : IsLatticeInvariant V₀.rationalVectors (ℓ ∘L ω g ∘L W.boxProd hs w) := by
    rw [boxProd_eq]
    exact h_core.comp_tmul (W.splitOrthogonalSum hs) (fun γ ↦ ⟨γ, hφ γ⟩) w
  obtain ⟨v₀, hv₀⟩ := (LinearMap.surjective_iff_ne_zero (f := θ₀.toLinearMap)).mpr
    (fun h ↦ hθ₀.ne_zero (ContinuousLinearMap.coe_injective h)) 1
  rw [ContinuousLinearMap.coe_coe] at hv₀
  refine ⟨ℓ ∘L ω g ∘L (W.boxProd hs).flip v₀, fun w v ↦ ?_⟩
  have h := hθ₀.eq_smul (W.isSelfDualLattice_rationalVectors V₀) (h_inv w)
  have h₁ := DFunLike.congr_fun h v
  have h₂ := DFunLike.congr_fun h v₀
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at h₁ h₂
  rw [hv₀, mul_one] at h₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [h₁, h₂]

include h₄ h₇ hθ hθ₀ in
/-- The zero term exists: if `E` contains primitive fourth and seventh roots of unity, `θ` is
invariant under the rational vectors of `V`, `μ` is finite and `θ₀` is a theta functional of `V₀`
for a right-invariant probability measure `ν₀` on the core quotient, there is a bounded map
`L : 𝒮(V) → 𝒮(V₀)` whose theta values `θ₀(ϱ(y) L f)` are the means
`∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`. -/
theorem exists_hasZeroTermValues : ∃ L, D.HasZeroTermValues W μ θ θ₀ L := by
  simp_rw [hasZeroTermValues_iff, D.integral_apply_dataHeisenbergRep_coreVec_add_kVec W μ hθ]
  -- A point `g` adapted to `1` carries the coordinates of `H_p ⊕ V₀` to the adelic frames.
  obtain ⟨_, _, _, _, -, -, g, -, e, hs, hg₁, hg₂⟩ :=
    D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  rw [adelicFramesAt_one_one] at hg₁ hg₂
  have hg := D.smul_adelicSplitEquiv_zero (X := (_, _)) hg₁ hg₂
  obtain ⟨c, hc⟩ := D.exists_kMean_dataWeilRep_boxProd_eq_mul W μ hθ h₄ h₇ hθ₀ hs hg
  set ω := W.dataWeilRep s h₄ h₇
  -- `T` acts as if it sent `ϱ(z) vac = ϱ(z₁) vac ⊠ ϱ(z₂) vac` to `c (ϱ(z₁) vac) · ϱ(z₂) vac`.
  let K (z : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) : W.spaceOfData s₀ :=
    c (W.dataHeisenbergRep _ ((adelicSplitEquiv E e).symm z).1 (W.dataVacuum _)) •
      W.dataHeisenbergRep s₀ ((adelicSplitEquiv E e).symm z).2 (W.dataVacuum s₀)
  have hK : Continuous K :=
    (c.continuous.comp ((W.dataHeisenbergRep _).continuous_apply_apply
      (continuous_fst.comp (adelicSplitEquiv E e).symm.continuous) continuous_const)).smul
      ((W.dataHeisenbergRep s₀).continuous_apply_apply
        (continuous_snd.comp (adelicSplitEquiv E e).symm.continuous) continuous_const)
  have hK_bdd (z) : ‖K z‖ ≤ ‖c‖ * ‖W.dataVacuum (Sum.elim (1 : p → ℤˣ) (-1 : p → ℤˣ))‖ *
      ‖W.dataVacuum s₀‖ := by
    grw [norm_smul, c.le_opNorm]
    simp [HeisenbergDatum.Representation.norm_apply]
  obtain ⟨T, hT⟩ := ReproducingModel.exists_lift
    (β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s) (μ := W.vacuumMeasure n)
    (e := W.adelicVacuum n) (X := W.spaceOfData s₀) (Y := ℂ) hK hK_bdd
  refine ⟨T ∘L ω g⁻¹, fun f y ↦ ?_⟩
  have h := hT ((θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ) ∘L W.dataHeisenbergRep s₀ y)
    (D.kMean W μ hθ ∘L W.dataHeisenbergRep s (D.coreVec y) ∘L ω g) (fun z ↦ ?_) (ω g⁻¹ f)
  · have hω : ω g (ω g⁻¹ f) = f := by
      rw [← mul_apply_eq_comp, map_mul_eq_one ω (mul_inv_cancel g), one_apply_eq_self]
    simpa only [ContinuousLinearMap.comp_apply, hω] using h
  obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (adelicSplitEquiv E e).surjective z
  rw [← dataHeisenbergRep_eq, ← dataVacuum_eq]
  simp only [ContinuousLinearMap.comp_apply, K, ContinuousAddEquiv.symm_apply_apply, map_smul,
    smul_eq_mul]
  rw [← W.boxProd_dataVacuum hs, ← W.boxProd_dataHeisenbergRep hs z₁ z₂, ← hg,
    ← dataWeilRep_dataHeisenbergRep, ← boxProd_dataHeisenbergRep,
    HeisenbergDatum.Representation.zero_apply, hc]

include h₄ h₇ hθ hθ₀

/-- The theta values of the zero term are the means of the theta values along the frame `k`:
`θ₀(ϱ(y) ev_D f) = ∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)`, if `E` contains primitive fourth and
seventh roots of unity, `θ` is invariant under the rational vectors of `V`, `μ` is finite and `θ₀`
is a theta functional of `V₀` for a right-invariant probability measure `ν₀` on the core
quotient. -/
theorem apply_dataHeisenbergRep_zeroTerm (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    θ₀ (W.dataHeisenbergRep s₀ y (D.zeroTerm W μ θ θ₀ f)) =
      ∫ q, θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (Quotient.out q)) f) ∂μ :=
  D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ
    (D.exists_hasZeroTermValues W μ hθ h₄ h₇ hθ₀) f y

/-- **Existence and uniqueness of the zero term**: if `E` contains primitive fourth and seventh
roots of unity, `θ` is invariant under the rational vectors of `V`, `μ` is finite and `θ₀` is a
theta functional of `V₀` for a right-invariant probability measure `ν₀` on the core quotient, there
is exactly one bounded linear map `ev_D : 𝒮(V) → 𝒮(V₀)` whose theta values `θ₀(ϱ(y) ev_D f)` are
the means `∫ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f) dμ(b)` over `b ∈ 𝔸^p / E^p`. -/
theorem existsUnique_hasZeroTermValues : ∃! L, D.HasZeroTermValues W μ θ θ₀ L :=
  ⟨_, D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀,
    fun _ hL ↦ D.eq_zeroTerm W μ hθ₀ hL⟩

/-- The theta values of the zero term are the mean `ℓ_D` of `θ` along the frame `k` at
`ϱ(x⁻¹ ι x₀ y) f`, if `E` contains primitive fourth and seventh roots of unity, `θ` is invariant
under the rational vectors of `V`, `μ` is finite and `θ₀` is a theta functional of `V₀` for a
right-invariant probability measure `ν₀` on the core quotient. -/
theorem apply_dataHeisenbergRep_zeroTerm_eq_kMean (f : W.spaceOfData s)
    (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    θ₀ (W.dataHeisenbergRep s₀ y (D.zeroTerm W μ θ θ₀ f)) =
      D.kMean W μ hθ (W.dataHeisenbergRep s (D.coreVec y) f) := by
  rw [D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀,
    D.integral_apply_dataHeisenbergRep_coreVec_add_kVec W μ hθ]

/-- **The value of `θ₀` at the zero term is the mean along the frame `k`**: `θ₀(ev_D f) = ℓ_D(f)`,
if `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational
vectors of `V`, `μ` is finite and `θ₀` is a theta functional of `V₀` for a right-invariant
probability measure `ν₀` on the core quotient. -/
theorem apply_zeroTerm_eq_kMean (f : W.spaceOfData s) :
    θ₀ (D.zeroTerm W μ θ θ₀ f) = D.kMean W μ hθ f := by
  simpa only [HeisenbergDatum.Representation.zero_apply, map_zero] using
    D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀ f 0

omit [IsFiniteMeasure μ] in
/-- The value of `θ₀` at the zero term is the mean of the theta values along the frame `k`:
`θ₀(ev_D f)` is the mean over `b ∈ 𝔸^p / E^p` of `θ(ϱ(x⁻¹ k b) f)`, if `E` contains primitive fourth
and seventh roots of unity, `θ` is invariant under the rational vectors of `V`, `μ` is a
right-invariant probability measure and `θ₀` is a theta functional of `V₀` for a right-invariant
probability measure `ν₀` on the core quotient. -/
theorem apply_zeroTerm_eq_quotientMean [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (f : W.spaceOfData s) :
    θ₀ (D.zeroTerm W μ θ θ₀ f) =
      (FramedHermitianSpace.standard E p).rationalVectors.range.quotientMean fun b ↦
        θ (W.dataHeisenbergRep s (D.kVec b) f) := by
  have : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isAddRightInvariant_of_compactSpace μ
  have h := D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀ f 0
  simp only [HeisenbergDatum.Representation.zero_apply, map_zero, zero_add] at h
  rw [AddSubgroup.quotientMean_eq_integral_out _ μ]
  exact h

omit [IsFiniteMeasure μ] in
/-- **`θ` minus `θ₀` at the zero term is bounded by the differences along `k`**: for a probability
measure `μ`, if `‖θ(f) - θ(ϱ(x⁻¹ k b) f)‖ ≤ B` for every `b ∈ 𝔸^p`, then
`‖θ(f) - θ₀(ev_D f)‖ ≤ B`. -/
theorem norm_sub_apply_zeroTerm_le [IsProbabilityMeasure μ] (f : W.spaceOfData s) {B : ℝ}
    (hB : ∀ b, ‖θ f - θ (W.dataHeisenbergRep s (D.kVec b) f)‖ ≤ B) :
    ‖θ f - θ₀ (D.zeroTerm W μ θ θ₀ f)‖ ≤ B := by
  have h_mean : D.kMean W μ hθ f = (W.dataHeisenbergRep s).isotropicMean μ
      (D.adelicHeisenbergDatum_kVec_kVec _ _) (D.apply_dataHeisenbergRep_kVec_of_mem W hθ) f := by
    rw [kMean_apply, HeisenbergDatum.Representation.isotropicMean_apply]
  rw [D.apply_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀, h_mean, ← _root_.sub_apply]
  exact (W.dataHeisenbergRep s).norm_sub_isotropicMean_apply_le μ
    (D.adelicHeisenbergDatum_kVec_kVec _ _) (D.apply_dataHeisenbergRep_kVec_of_mem W hθ) f hB

end IsotropicSplitting

end TauCeti
