/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm.Expansion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.Degree
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Rational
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
* `TauCeti.FramedHermitianSpace.constantTerm_pairWeilRep_mul_mul_of_raisesDegree`: for the space of
  maps between hermitian spaces `S` and `T` with degrees `e` and `d`, and adelic isometries `g₀`
  of `S` and `h₀` of `T` with `x g₀ x⁻¹ - 1` and `x h₀ x⁻¹ - 1` raising the degrees by at least
  `1`, the constant term of `ω_{a,b}(g₀ g, h₀ h) f` at `h₀ w g₀⁻¹` is that of `ω_{a,b}(g, h) f`
  at `w`.
* `TauCeti.FramedHermitianSpace.constantTerm_pairWeilRep_mul_mul_eq_adelicHeisenbergDatum_mul`: the
  phase law: if moreover `h₀⁻¹ w g₀` agrees with `w` in degree `≤ 0`, the constant terms of
  `ω_{a,b}(g₀ g, h₀ h) f` and `ω_{a,b}(g, h) f` at `w` differ by `β(w, h₀⁻¹ w g₀)`.

## References

Adapted from `New.Grading.constTerm_mul_of_mem_unipotent` (the pair form) and the second half of
`New.Grading.IsEquivariant.unipotent_mul_constTerm` in
`src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the space
is a space of maps between graded spaces; here it is any space with a degree.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

open ReproducingModel WeilData

section Space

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

end Space

section Hom

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {d : n' → ℤ} {e : n → ℤ}
  (hdeg : ∀ r r' : n' × n, d r.1 - e r.2 + (d r'.1 - e r'.2) ≠ 0 → (S.hom T).gram r r' = 0)
  (hθ : ∀ z f, θ (W.dataHeisenbergRep _ ((S.hom T).rationalVectors z) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).rationalPoints))
  [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]

/-- **Constant terms of the Weil representation of a pair under unipotent elements.** Let `e` and
`d` be degrees on the coordinates of `S` and `T`, with `J r r' = 0` on `Hom(S, T)` unless the
degrees `d(i) - e(j)` of the two entries add up to `0`. Let `g₀` and `h₀` be adelic isometries of
`S` and `T` whose rational coordinates differ from the identity by matrices raising `e` and `d` by
at least `1`, at the infinite and at the finite places. Then the constant term of
`ω_{a,b}(g₀ g, h₀ h) f` along the entries of positive degree, at the image `h₀ w g₀⁻¹` of an adelic
map `w`, is the constant term of `ω_{a,b}(g, h) f` at `w`. -/
theorem constantTerm_pairWeilRep_mul_mul_of_raisesDegree {g₀ : adelicUnitaryGroup E s}
    {h₀ : adelicUnitaryGroup E s'} (hg₁ : RaisesDegree e 1 ((S.rationalCoords g₀).1 - 1))
    (hg₂ : RaisesDegree e 1 ((S.rationalCoords g₀).2 - 1))
    (hh₁ : RaisesDegree d 1 ((T.rationalCoords h₀).1 - 1))
    (hh₂ : RaisesDegree d 1 ((T.rationalCoords h₀).2 - 1)) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') (w : (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E]))
    (f : W.spaceOfData (pairSigns s' s)) :
    (S.hom T).constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν
        ((S.hom T).frameCoords (adelicUnitaryGroup.onHom E s s' (g₀, h₀) • w))
        (W.pairWeilRep s s' a b h₄ h₇ (g₀ * g, h₀ * h) f) =
      (S.hom T).constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν ((S.hom T).frameCoords w)
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  -- `g₀` and `h₀` have determinant `1`, so the character of the pair is trivial at `(g₀, h₀)`.
  have hχ : pairCharacter s s' a b (g₀, h₀) = 1 := by
    rw [pairCharacter_apply, S.det_eq_one_of_raisesDegree hg₁ one_pos hg₂ one_pos,
      T.det_eq_one_of_raisesDegree hh₁ one_pos hh₂ one_pos, map_one, map_one, inv_one, mul_one]
  rw [← Prod.mk_mul_mk, map_mul, mul_apply_eq_comp, pairWeilRep_apply, hχ, Units.val_one,
    one_smul]
  exact (S.hom T).constantTerm_dataWeilRep_of_raisesDegree W hdeg hθ ν h₄ h₇
    (S.raisesDegree_rationalCoords_hom_onHom_fst_sub_one T hg₁ hh₁ zero_le_one)
    (S.raisesDegree_rationalCoords_hom_onHom_snd_sub_one T hg₂ hh₂ zero_le_one) w _

/-- **The phase law of constant terms of the Weil representation of a pair.** Let `e` and `d` be
degrees on the coordinates of `S` and `T`, with `J r r' = 0` on `Hom(S, T)` unless the degrees
`d(i) - e(j)` of the two entries add up to `0`, and let `g₀` and `h₀` be adelic isometries of `S`
and `T` whose rational coordinates differ from `1` by matrices raising `e` and `d` by at least `1`.
If the image `h₀⁻¹ w g₀` of an adelic map `w` agrees with `w` in degree `≤ 0`, then the constant
term of `ω_{a,b}(g₀ g, h₀ h) f` at `w` is `β(w, h₀⁻¹ w g₀)` times that of `ω_{a,b}(g, h) f`, for the
adelic Heisenberg datum `β` of `Hom(S, T)`. -/
theorem constantTerm_pairWeilRep_mul_mul_eq_adelicHeisenbergDatum_mul {g₀ : adelicUnitaryGroup E s}
    {h₀ : adelicUnitaryGroup E s'} (hg₁ : RaisesDegree e 1 ((S.rationalCoords g₀).1 - 1))
    (hg₂ : RaisesDegree e 1 ((S.rationalCoords g₀).2 - 1))
    (hh₁ : RaisesDegree d 1 ((T.rationalCoords h₀).1 - 1))
    (hh₂ : RaisesDegree d 1 ((T.rationalCoords h₀).2 - 1))
    {w : (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])}
    (hw : ∀ r, d r.1 - e r.2 ≤ 0 → (S.hom T).frameCoords
      (adelicUnitaryGroup.onHom E s s' (g₀⁻¹, h₀⁻¹) • w) r = (S.hom T).frameCoords w r)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    (S.hom T).constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν ((S.hom T).frameCoords w)
        (W.pairWeilRep s s' a b h₄ h₇ (g₀ * g, h₀ * h) f) =
      adelicHeisenbergDatum (n' × n) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' s) w
          (adelicUnitaryGroup.onHom E s s' (g₀⁻¹, h₀⁻¹) • w) *
        (S.hom T).constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν ((S.hom T).frameCoords w)
          (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  -- Move `w` to `v = h₀⁻¹ w g₀` by the unipotent law, and back at the cost of a phase.
  set v := adelicUnitaryGroup.onHom E s s' (g₀⁻¹, h₀⁻¹) • w
  have hv : adelicUnitaryGroup.onHom E s s' (g₀, h₀) • v = w := by
    rw [smul_smul, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel, mul_inv_cancel, Prod.mk_one_one,
      map_one, one_smul]
  have hlaw := S.constantTerm_pairWeilRep_mul_mul_of_raisesDegree T W a b h₄ h₇ hdeg hθ ν hg₁ hg₂
    hh₁ hh₂ g h v f
  rw [hv] at hlaw
  rw [hlaw, (S.hom T).constantTerm_eq_adelicHeisenbergDatum_mul W _ hθ ν
      (w := (S.hom T).frameCoords w) (w' := (S.hom T).frameCoords v) fun r hr ↦ (hw r hr).symm,
    ContinuousAddEquiv.symm_apply_apply, ContinuousAddEquiv.symm_apply_apply]

end Hom

end TauCeti.FramedHermitianSpace
