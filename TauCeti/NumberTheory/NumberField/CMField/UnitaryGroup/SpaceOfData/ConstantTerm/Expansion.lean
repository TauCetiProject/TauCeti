/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm.ZeroTerm
import TauCeti.LinearAlgebra.Matrix.CoordinateSubspace
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Existence
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum

/-!
# The expansion of a theta value in constant terms

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame, and let `deg` be a
degree on the coordinates such that `J r r' = 0` unless `deg r + deg r' = 0`. Let `θ` be a bounded
form on `𝒮(V)` invariant under the rational vectors of `V`. The constant term of `f` along positive
degree at a rational vector `γ` depends only on the class of `γ` modulo the vectors of degree `≥ 0`.
This file proves `θ(f) = Σ_γ constantTerm(f, γ)` over these classes, with
`Σ_γ |constantTerm(f, γ)| ≤ M ‖f‖` for a constant `M` independent of `f`.

The inclusion `k` of the coordinates of positive degree is an isotropic frame, so it extends to a
splitting `D` of `V`. The coordinates `k* J γ` along the dual frame vanish exactly when `γ` has
degree `≥ 0`, so they identify the classes with `E^p`, `p` the coordinates of positive degree. The
constant term at `γ` is then the theta value of the slice of `f` at `k* J γ`, and the expansion is
that of `θ` in the rational slices of `D`.

## Main definitions

* `TauCeti.nonnegDegreeSubspace`: the vectors of `E^ι` vanishing on the coordinates of negative
  degree.

## Main results

* `TauCeti.range_submatrix_one_mulVecLin`: the inclusion of the coordinates of positive degree spans
  the vectors of positive degree.
* `TauCeti.FramedHermitianSpace.forall_gramForm_eq_zero_iff_of_support`: orthogonality to the
  vectors supported on a set of coordinates.
* `TauCeti.IsotropicSplitting.lCoord_mulVec_eq_zero_iff`: `k* J γ = 0` iff `γ` has degree `≥ 0`.
* `TauCeti.FramedHermitianSpace.gramForm_eq_zero_of_mem_nonnegDegreeSubspace`: the vectors of
  degree `≥ 0` are orthogonal to those of positive degree.
* `TauCeti.FramedHermitianSpace.exists_isotropicSplitting_k_eq_submatrix_one`: a splitting of `V`
  whose frame consists of the coordinate vectors of positive degree, for `E` with primitive fourth
  and seventh roots of unity.
* `TauCeti.FramedHermitianSpace.hasSum_constantTerm_out`: the expansion of `θ(f)`, for such `E`.
* `TauCeti.FramedHermitianSpace.exists_tsum_enorm_constantTerm_out_le`: its uniform absolute
  convergence.

## References

Adapted from `New.Grading.nonnegMaps` in `src/Lib/Weil/Periods/Grading.lean` and from
`New.Grading.exists_equiv_constTerm_eq_theta_slice`, `New.Grading.hasSum_constTerm_out` and
`New.Grading.exists_tsum_enorm_constTerm_le` in `src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the space is a space of graded
homomorphisms with weights odd under a string reversal and `θ` is evaluation at `0`; here the space,
the degree and `θ` are arbitrary.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData

/-! ### The vectors of positive and of nonnegative degree -/

section Degree

variable {E ι : Type*} [Field E] {deg : ι → ℤ}

/-- `Z₊` is spanned by the coordinate vectors of positive degree. -/
theorem range_submatrix_one_mulVecLin [Fintype ι] [DecidableEq ι] :
    LinearMap.range ((1 : Matrix ι ι E).submatrix id
      (Subtype.val : {r // 0 < deg r} → ι)).mulVecLin = posDegreeSubspace E deg := by
  ext γ
  rw [mem_posDegreeSubspace]
  constructor
  · rintro ⟨b, rfl⟩ r hr
    rw [mulVecLin_apply, submatrix_one_subtype_mulVec_apply, dite_eq_right hr.not_gt]
  · refine fun h ↦ ⟨fun x ↦ γ x, funext fun r ↦ ?_⟩
    rw [mulVecLin_apply, submatrix_one_subtype_mulVec_apply]
    split_ifs with hr
    · rfl
    · exact (h r (not_lt.1 hr)).symm

variable (E) in
/-- The subspace of `E^ι` of the vectors vanishing on the coordinates of negative degree. -/
def nonnegDegreeSubspace (deg : ι → ℤ) : Submodule E (ι → E) :=
  Submodule.pi {r | deg r < 0} fun _ ↦ ⊥

/-- A vector lies in `nonnegDegreeSubspace E deg` iff it vanishes on the coordinates of negative
degree. -/
@[simp] theorem mem_nonnegDegreeSubspace {γ : ι → E} :
    γ ∈ nonnegDegreeSubspace E deg ↔ ∀ r, deg r < 0 → γ r = 0 := by
  simp [nonnegDegreeSubspace, Submodule.mem_pi]

end Degree

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s)

/-- **Orthogonality to the vectors supported on a set of coordinates.** Suppose `J` pairs the
coordinates in `P` only with those in `Q`, and those outside `P` only with those outside `Q`. Then a
vector is orthogonal to all vectors supported on `Q` exactly when it vanishes on `P`. -/
theorem forall_gramForm_eq_zero_iff_of_support {P Q : Set n}
    (hPQ : ∀ r r', V.gram r r' ≠ 0 → (r ∈ P ↔ r' ∈ Q)) {γ : n → E} :
    (∀ z : n → E, (∀ r ∉ Q, z r = 0) → V.gramForm γ z = 0) ↔ ∀ r ∈ P, γ r = 0 := by
  classical
  have hsum (x z : n → E) :
      V.gramForm x z = ∑ r, ∑ r', star (x r) * (V.gram r r' * z r') := by
    rw [gramForm_apply, dotProduct]
    simp only [mulVec, dotProduct, Finset.mul_sum, Pi.star_apply]
  constructor
  · intro h
    -- The part `γ'` of `γ` on `P` is orthogonal to every vector, so it vanishes.
    have hγ' : star (P.indicator γ) ᵥ* V.gram = 0 := dotProduct_eq_zero _ fun z ↦ by
      rw [← dotProduct_mulVec, ← gramForm_apply, hsum, ← h (Q.indicator z) (by simp +contextual),
        hsum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
      by_cases h0 : V.gram r r' = 0
      · simp [h0]
      · by_cases hr : r ∈ P
        · simp [hr, (hPQ r r' h0).1 hr]
        · simp [hr, mt (hPQ r r' h0).2 hr]
    have h0 : star (P.indicator γ) = 0 :=
      vecMul_injective_of_isUnit V.isUnit_gram (hγ'.trans (zero_vecMul _).symm)
    intro r hr
    simpa [hr] using congrFun (star_eq_zero.1 h0) r
  · refine fun h z hz ↦ ?_
    rw [hsum]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
    by_cases h0 : V.gram r r' = 0
    · simp [h0]
    · by_cases hr : r ∈ P
      · simp [h r hr]
      · simp [hz r' (mt (hPQ r r' h0).2 hr)]

end FramedHermitianSpace

namespace IsotropicSplitting

/-! ### The coordinates along the dual frame -/

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {deg : n → ℤ}

/-- Let `J r r' = 0` unless `deg r + deg r' = 0`, and let `k` span the vectors of positive degree.
Then the coordinates along `l` of a vector `γ` vanish exactly when `γ` vanishes in negative
degree. -/
theorem lCoord_mulVec_eq_zero_iff (hdeg : ∀ r r', deg r + deg r' ≠ 0 → V.gram r r' = 0)
    (hD : LinearMap.range D.k.mulVecLin = posDegreeSubspace E deg) {γ : n → E} :
    D.lCoord *ᵥ γ = 0 ↔ γ ∈ nonnegDegreeSubspace E deg := by
  -- `kᴴ J γ = 0` says that `γ` is orthogonal to `Z₊`.
  have h₁ : D.lCoord *ᵥ γ = 0 ↔ ∀ z ∈ posDegreeSubspace E deg, V.gramForm γ z = 0 := by
    have hz (b : p → E) : V.gramForm γ (D.k *ᵥ b) = star (star b ⬝ᵥ D.lCoord *ᵥ γ) := by
      rw [← V.star_gramForm, FramedHermitianSpace.gramForm_apply, star_mulVec, ← dotProduct_mulVec,
        mulVec_mulVec, lCoord_def]
    rw [← hD]
    constructor
    · rintro h _ ⟨b, rfl⟩
      rw [mulVecLin_apply, hz, h, dotProduct_zero, star_zero]
    · refine fun h ↦ dotProduct_eq_zero _ fun b ↦ ?_
      have := h _ ⟨star b, rfl⟩
      rwa [mulVecLin_apply, hz, star_star, star_eq_zero, dotProduct_comm] at this
  have h₂ := V.forall_gramForm_eq_zero_iff_of_support (γ := γ) (P := {r | deg r < 0})
    (Q := {r | 0 < deg r}) fun r r' h ↦ by
      have := not_imp_comm.1 (hdeg r r') h
      simp only [Set.mem_ofPred_eq]
      omega
  rw [h₁, mem_nonnegDegreeSubspace]
  simpa only [mem_posDegreeSubspace, Set.mem_ofPred_eq, not_lt] using h₂

end IsotropicSplitting

namespace FramedHermitianSpace

section Orthogonal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s)

/-- If `J r r' = 0` whenever `deg r + deg r' > 0`, the vectors of degree `≥ 0` are orthogonal to the
vectors of positive degree. -/
theorem gramForm_eq_zero_of_mem_nonnegDegreeSubspace {deg : n → ℤ}
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) {δ z : n → E}
    (hδ : δ ∈ nonnegDegreeSubspace E deg) (hz : z ∈ posDegreeSubspace E deg) :
    V.gramForm δ z = 0 := by
  simp only [gramForm_apply, dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_eq_zero fun r _ ↦ (lt_or_ge (deg r) 0).elim
    (fun hr ↦ by simp [mem_nonnegDegreeSubspace.1 hδ r hr]) fun hr ↦ mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun r' _ ↦ (le_or_gt (deg r') 0).elim
    (fun hr' ↦ by simp [mem_posDegreeSubspace.1 hz r' hr']) fun hr' ↦ by simp [hdeg r r' (by omega)]

end Orthogonal

/-- If `J r r' = 0` whenever `deg r + deg r' > 0` and `E` contains primitive fourth and seventh
roots of unity, `V` has an isotropic splitting whose frame consists of the coordinate vectors of
positive degree. -/
theorem exists_isotropicSplitting_k_eq_submatrix_one {E : Type} [Field E] [NumberField E]
    [IsCMField E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : FramedHermitianSpace E s) {deg : n → ℤ} {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (V₀ : FramedHermitianSpace E s₀)
      (D : IsotropicSplitting V.gram V₀.gram {r // 0 < deg r}),
      D.k = (1 : Matrix n n E).submatrix id Subtype.val := by
  let k : Matrix n {r // 0 < deg r} E := (1 : Matrix n n E).submatrix id Subtype.val
  have hiso : kᴴ * V.gram * k = 0 := by
    ext i j
    simp [k, Matrix.mul_apply, Matrix.one_apply, hdeg i j (add_pos i.property j.property)]
  exact V.exists_isotropicSplitting_k_eq h₄ h₇
    ⟨_, submatrix_one_mul_submatrix_one (.subtype _)⟩ hiso

/-! ### The expansion of a theta value in constant terms -/

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s) {deg : n → ℤ}
  {Φ : CMType E} (W : WeilData Φ) (hdeg : ∀ r r', deg r + deg r' ≠ 0 → V.gram r r' = 0)
  {θ : W.spaceOfData s →L[ℂ] ℂ}
  (hθ : ∀ γ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E deg).adelicPoints ⧸ (posDegreeSubspace E deg).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)) [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇ in
/-- The constant terms at the rational classes are the theta values of the rational slices of a
splitting along the coordinates of positive degree, whose rational slices have the mixed law. -/
private theorem exists_equiv_constantTerm_eq :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (V₀ : FramedHermitianSpace E s₀)
      (D : IsotropicSplitting V.gram V₀.gram {r // 0 < deg r})
      (T : (({r // 0 < deg r} → InfiniteAdeleRing E) × ({r // 0 < deg r} → 𝔸ᶠ[E])) →
        W.spaceOfData s →L[ℂ] W.spaceOfData s₀) (θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ)
      (e : ((n → E) ⧸ nonnegDegreeSubspace E deg) ≃ ({r // 0 < deg r} → E)),
      D.IsMixedLaw W T ∧
      (∀ f, HasSum (fun ξ ↦ θ₀ (T ((standard E _).rationalVectors ξ) f)) (θ f)) ∧
      ∀ q f, V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν
        (algebraMap E 𝔸[E] ∘ Quotient.out q) f =
          θ₀ (T ((standard E _).rationalVectors (e q)) f) := by
  have hpos (r r') (h : 0 < deg r + deg r') : V.gram r r' = 0 := hdeg r r' h.ne'
  obtain ⟨m, s₀, V₀, D, hDk⟩ := V.exists_isotropicSplitting_k_eq_submatrix_one h₄ h₇ hpos
  have hD : LinearMap.range D.k.mulVecLin = posDegreeSubspace E deg := by
    rw [hDk, range_submatrix_one_mulVecLin]
  obtain ⟨μ, -, _, _, -⟩ :=
    W.exists_isProbabilityMeasure_isThetaFunctional (standard E {r // 0 < deg r})
  obtain ⟨ν₀, θ₀, _, _, hθ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V₀
  have hθ' := (W.isLatticeInvariant_rationalVectors_iff V).2 hθ
  have hker : nonnegDegreeSubspace E deg = LinearMap.ker D.lCoord.mulVecLin := by
    ext γ
    rw [LinearMap.mem_ker, mulVecLin_apply, D.lCoord_mulVec_eq_zero_iff hdeg hD]
  have hsurj : Function.Surjective D.lCoord.mulVecLin := fun ξ ↦
    ⟨D.l *ᵥ ξ, by rw [mulVecLin_apply, mulVec_mulVec, D.lCoord_mul_l, one_mulVec]⟩
  refine ⟨m, s₀, V₀, D, D.slice W μ θ θ₀, θ₀, ((Submodule.quotEquivOfEq _ _ hker).trans
    (D.lCoord.mulVecLin.quotKerEquivOfSurjective hsurj)).toEquiv, D.isMixedLaw_slice W μ hθ' hθ₀,
    D.hasSum_apply_slice_rationalVectors W μ hθ' h₄ h₇ hθ₀, fun q f ↦ ?_⟩
  -- The bijection sends the class of `γ` to `k* J γ`.
  have he : ((Submodule.quotEquivOfEq _ _ hker).trans
      (D.lCoord.mulVecLin.quotKerEquivOfSurjective hsurj)) q = D.lCoord *ᵥ Quotient.out q := by
    conv_lhs => rw [← Submodule.Quotient.mk_out q]
    rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk, mulVecLin_apply]
  rw [D.constantTerm_algebraMap_comp_eq_apply_slice W hpos hθ ν μ h₄ h₇ hθ₀ hD,
    LinearEquiv.coe_toEquiv, he]

include h₄ h₇ in
/-- **The constant terms at the rational classes sum to the theta value.** Let `J r r' = 0` unless
`deg r + deg r' = 0`, let `E` contain primitive fourth and seventh roots of unity, let `θ` be
invariant under the rational vectors of `V` and `ν` be a right-invariant probability measure. Then
`θ(f)` is the sum of the constant terms of `f` at the rational vectors modulo those of degree
`≥ 0`. By `TauCeti.FramedHermitianSpace.constantTerm_algebraMap_comp_congr` the terms do not depend
on the representatives. -/
theorem hasSum_constantTerm_out (f : W.spaceOfData s) :
    HasSum (fun q : (n → E) ⧸ nonnegDegreeSubspace E deg ↦
      V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν (algebraMap E 𝔸[E] ∘ Quotient.out q) f)
      (θ f) := by
  obtain ⟨m, s₀, V₀, D, T, θ₀, e, -, hsum, he⟩ :=
    V.exists_equiv_constantTerm_eq W hdeg hθ ν h₄ h₇
  simp only [he]
  exact e.hasSum_iff.2 (hsum f)

include h₄ h₇ in
/-- **Uniform absolute convergence of the sum of the constant terms**: under the assumptions of
`TauCeti.FramedHermitianSpace.hasSum_constantTerm_out` there is a constant `M` such that, for every
`f`, the norms of the constant terms at the rational classes have sum at most `M ‖f‖`. -/
theorem exists_tsum_enorm_constantTerm_out_le :
    ∃ M : NNReal, ∀ f : W.spaceOfData s,
      ∑' q : (n → E) ⧸ nonnegDegreeSubspace E deg,
        ‖V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν
          (algebraMap E 𝔸[E] ∘ Quotient.out q) f‖ₑ ≤ M * ‖f‖ₑ := by
  obtain ⟨m, s₀, V₀, D, T, θ₀, e, hT, -, he⟩ :=
    V.exists_equiv_constantTerm_eq W hdeg hθ ν h₄ h₇
  obtain ⟨M, hM⟩ := hT.exists_tsum_enorm_rationalVectors_le W h₄ h₇
  refine ⟨‖θ₀‖₊ * M, fun f ↦ ?_⟩
  simp only [he]
  rw [e.tsum_eq fun ξ ↦ ‖θ₀ (T ((standard E _).rationalVectors ξ) f)‖ₑ]
  calc _ ≤ ∑' ξ, ‖θ₀‖ₑ * ‖T ((standard E _).rationalVectors ξ) f‖ₑ :=
        tsum_le_tsum fun ξ ↦ θ₀.le_opENorm _
    _ ≤ ‖θ₀‖ₑ * (M * ‖f‖ₑ) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact hM f
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc, eNorm_eq_nnNorm]

end FramedHermitianSpace

end TauCeti

