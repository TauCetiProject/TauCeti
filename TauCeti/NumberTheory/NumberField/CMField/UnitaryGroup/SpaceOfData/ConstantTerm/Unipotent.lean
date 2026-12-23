/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm.Expansion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Existence
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.CoordinateFrame

/-!
# Constant terms under adelic unipotent elements

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E` containing primitive
fourth and seventh roots of unity, `deg` a degree on the coordinates with `J r r' = 0` unless
`deg r + deg r' = 0`, and `θ` a bounded form on `𝒮(V)` invariant under the rational vectors. Let
`g` be an adelic isometry such that `x g x⁻¹ - 1` raises the degree by at least `1`, at the infinite
and at the finite places. Then the constant term of `ω(g) f` along positive degree at an adelic
vector is that of `f` at its image under `g⁻¹`.

Unlike for rational isometries, `θ` itself is not invariant under `ω(g)`. The constant term is the
value of a theta functional at the zero term of a splitting along the coordinates of positive
degree, and `g` fixes the zero term.

## Main results

* `TauCeti.FramedHermitianSpace.constantTerm_dataWeilRep_of_raisesDegree`: the statement above.
* `TauCeti.FramedHermitianSpace.constantTerm_dataWeilRep_eq_adelicHeisenbergDatum_mul`: if `g`
  moves the vector only in positive degree, the constant terms of `ω(g) f` and `f` at the same
  vector differ by an explicit phase.

## References

Adapted from `New.Grading.constTerm_mul_of_mem_unipotent` and the second half of
`New.Grading.IsEquivariant.unipotent_mul_constTerm` in
`src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the space
is a space of maps between graded spaces; here it is any space with a degree.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

open ReproducingModel WeilData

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

/-- **Constant terms under adelic unipotent elements.** Let `J r r' = 0` unless
`deg r + deg r' = 0`, and let `x g x⁻¹ - 1` raise the degree by at least `1`, at the infinite and at
the finite places. Then the constant term of `ω(g) f` along positive degree at `g u` is the constant
term of `f` at `u`, for every adelic vector `u`. -/
theorem constantTerm_dataWeilRep_of_raisesDegree {g : adelicUnitaryGroup E s}
    (h₁ : RaisesDegree deg 1 ((V.rationalCoords g).1 - 1))
    (h₂ : RaisesDegree deg 1 ((V.rationalCoords g).2 - 1))
    (u : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν (V.frameCoords (g • u))
        (W.dataWeilRep s h₄ h₇ g f) =
      V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν (V.frameCoords u) f := by
  obtain ⟨m, s₀, V₀, D, hDk⟩ :=
    V.exists_isotropicSplitting_k_eq_submatrix_one h₄ h₇
      fun r r' hr hr' ↦ hdeg r r' (add_pos hr hr').ne'
  have hD : LinearMap.range D.k.mulVecLin = posDegreeSubspace E deg := by
    rw [hDk, range_mulVecLin_submatrix_one_eq_posDegreeSubspace]
  obtain ⟨μ, -, _, _, -⟩ :=
    W.exists_isProbabilityMeasure_isThetaFunctional (standard E {r // 0 < deg r})
  obtain ⟨ν₀, θ₀, _, _, hθ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V₀
  have hθ' := (W.isLatticeInvariant_rationalVectors_iff V).2 hθ
  -- The core lies in degree `≥ 0`, as it is orthogonal to the coordinates of positive degree.
  have hι (l : n) (j : Fin m) (hl : deg l < 0) : D.ι l j = 0 := by
    have h : D.lCoord *ᵥ D.ι.col j = 0 := by
      rw [← mulVec_single_one, mulVec_mulVec, D.lCoord_mul_ι, zero_mulVec]
    exact mem_nonnegDegreeSubspace.1 ((D.lCoord_mulVec_eq_zero_iff hdeg hD).1 h) l hl
  -- So `g` fixes the core modulo positive degree.
  have hcore {R : Type} [CommRing R] (φ : E →+* R) {M : Matrix n n R}
      (hM : RaisesDegree deg 1 (M - 1)) (i : n) (j : Fin m) (hi : deg i ≤ 0) :
      (M * D.ι.map φ - D.ι.map φ * (1 : Matrix (Fin m) (Fin m) R)) i j = 0 := by
    have h : M * D.ι.map φ - D.ι.map φ * (1 : Matrix (Fin m) (Fin m) R) =
        (M - 1) * D.ι.map φ := by
      rw [Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
    rw [h, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases lt_or_ge (deg l) 0 with hl | hl
    · rw [map_apply, hι l j hl, map_zero, mul_zero]
    · rw [hM.apply_eq_zero (by omega), zero_mul]
  have hzero (Ψ : W.spaceOfData s) :
      D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ g Ψ) = D.zeroTerm W μ θ θ₀ Ψ := by
    -- `C` is `x g x⁻¹` itself, so the two conditions comparing `C` with `g` hold by `rfl`.
    have h := D.zeroTerm_dataWeilRep_of_posWeight_of_eq_one_of_wt_le_min W hθ' h₄ h₇ hθ₀ μ hDk
      (g := g) (g₀ := 1) (C := V.rationalCoords g) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
      (fun i l _ hil ↦ ⟨h₁.apply_eq_one_apply_of_sub_one (by omega),
        h₂.apply_eq_one_apply_of_sub_one (by omega)⟩) (u := 1)
      ⟨h₁.det_eq_one_of_sub_one one_pos, h₂.det_eq_one_of_sub_one one_pos⟩
      (fun i j hi ↦ by
        rw [map_one]
        exact ⟨hcore _ h₁ i j hi, hcore _ h₂ i j hi⟩) Ψ
    simpa using h
  rw [D.constantTerm_eq_apply_zeroTerm W _ hθ ν μ h₄ h₇ hθ₀ hD,
    D.constantTerm_eq_apply_zeroTerm W _ hθ ν μ h₄ h₇ hθ₀ hD,
    ContinuousAddEquiv.symm_apply_apply, ContinuousAddEquiv.symm_apply_apply,
    ← W.dataWeilRep_dataHeisenbergRep, hzero]

/-- **The phase of a constant term under an adelic unipotent element.** Let `J` and `g` be as in
`TauCeti.FramedHermitianSpace.constantTerm_dataWeilRep_of_raisesDegree`. If `u` and `g u` agree in
degree `≤ 0`, the constant term of `ω(g) f` at `g u` is `β_s (g u, u)` times the constant term of
`f` at the same vector `g u`. -/
theorem constantTerm_dataWeilRep_eq_adelicHeisenbergDatum_mul {g : adelicUnitaryGroup E s}
    (h₁ : RaisesDegree deg 1 ((V.rationalCoords g).1 - 1))
    (h₂ : RaisesDegree deg 1 ((V.rationalCoords g).2 - 1))
    {u : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])}
    (hu : ∀ r, deg r ≤ 0 → V.frameCoords (g • u) r = V.frameCoords u r) (f : W.spaceOfData s) :
    V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν (V.frameCoords (g • u))
        (W.dataWeilRep s h₄ h₇ g f) =
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (g • u) u *
        V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν (V.frameCoords (g • u)) f := by
  rw [V.constantTerm_dataWeilRep_of_raisesDegree W hdeg hθ ν h₄ h₇ h₁ h₂,
    V.constantTerm_eq_adelicHeisenbergDatum_mul W _ hθ ν hu,
    ContinuousAddEquiv.symm_apply_apply, ContinuousAddEquiv.symm_apply_apply]

end TauCeti.FramedHermitianSpace
