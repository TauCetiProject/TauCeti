/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.StringMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Unimodular
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm.Rational
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm.Unipotent
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.StringMap

/-!
# Constant terms at the string map and one step of the unfolding

Let `S` and `T` be hermitian spaces with adelic frames over a CM field `E`, and `ω_{a,b}` the Weil
representation of the pair `G(S) × G(T)` on the space of data of `Hom(S, T)`. For gradings `Y` of
`S` and `Y'` of `T`, the entry `(i, j)` of a map `S → T` has the degree `grade'(i) - grade(j)`, and
the form of `Hom(S, T)` pairs only opposite degrees, so constant terms along the maps of positive
degree are defined (`TauCeti.FramedHermitianSpace.constantTerm`).

This file proves the laws of these constant terms that the unfolding of Bessel periods uses, and
defines the function that one step of the unfolding leaves. It rests on the phase law of
`TauCeti.FramedHermitianSpace.constantTerm_pairWeilRep_mul_mul_eq_adelicHeisenbergDatum_mul`: for
`g₀` and `h₀` unipotent for the degrees and `h₀⁻¹ w g₀` equal to `w` in degree `≤ 0`, the constant
terms of `ω_{a,b}(g₀ g, h₀ h) f` and `ω_{a,b}(g, h) f` at `w` differ by `β(w, h₀⁻¹ w g₀)`.

* **Rational invariance.** When `Y'` has a string one shorter than `Y`, the constant term at the
  string map `T₀` of `ω_{a,b}(γ g, δ h) f`, for rational points `γ` and `δ` of the Bessel groups,
  is that of `ω_{a,b}(g, h) f`: the map `δ⁻¹ T₀ γ` is `T₀` modulo maps of degree `≥ 0`.
* **Equivariant functions.** For a function `φ` on the Bessel group of `Y` that transforms by the
  unipotent character `ψ_U`, and `u` raising the grade by at least `2` with `w u - w` of positive
  degree, the products `φ(u r) · constTerm(ω_{a,b}(u r, h) f, w)` and
  `φ(r) · constTerm(ω_{a,b}(r, h) f, w)` differ by `ψ_U(u) β(w, w u)`. For the character
  `ψ(½ j ·)` of the Weil representation, `ψ_U(u) = β(T₀ u, T₀)`
  (`TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_stringMap_eq_besselUnipotentChar_source`),
  and `β(w, w u) = β(w u, w)⁻¹`.
* **One step of the unfolding.** For a function `φ` on the Bessel group `R_Y(𝔸)`, the function
  `h ↦ ∫_{[R_Y]} φ(r) constTerm(ω_{a,b}(r, h) f, T₀) dr` on `G(T)`
  (`TauCeti.FramedHermitianSpace.unfoldStep`) is continuous and left invariant under the rational
  points of the Bessel group of `Y'` when `φ` is continuous and left invariant under `R_Y(E)`;
  under an element `u` of the Bessel group of `Y'` raising the grade by at least `2` it is
  multiplied by `ψ'_U(u)`; so `γ ↦ unfoldStep(γ h)` is equivariant on `R_{Y'}(𝔸)` when the two
  gradings have the same constants.

## Main definitions

* `TauCeti.FramedHermitianSpace.unfoldStep`: the function left by one step of the unfolding.

## Main results

* `TauCeti.FramedHermitianSpace.gram_hom_eq_zero_of_grade_add_ne_zero`: the form of `Hom(S, T)`
  pairs only opposite degrees.
* `TauCeti.FramedHermitianSpace.constantTerm_stringMap_pairWeilRep_mul_mul`: rational invariance at
  the string map.
* `TauCeti.FramedHermitianSpace.constantTerm_stringMap_pairWeilRep_mul_besselUnipotent`: an
  element `u` of the Bessel group of `Y'` raising the grade by at least `2` multiplies the constant
  term at the string map by `ψ'_U(u)`.
* `TauCeti.FramedHermitianSpace.IsBesselEquivariant.mul_constantTerm_pairWeilRep_mul`: the law of
  the products with an equivariant function.
* `TauCeti.FramedHermitianSpace.continuous_unfoldStep`,
  `TauCeti.FramedHermitianSpace.unfoldStep_besselRationalPoints_mul`,
  `TauCeti.FramedHermitianSpace.unfoldStep_besselUnipotent_mul`,
  `TauCeti.FramedHermitianSpace.isBesselEquivariant_unfoldStep`: the laws of `unfoldStep`.

## References

Adapted from `New.Grading.constTermAtStringMap`, `New.Grading.unfoldStep`,
`New.Grading.constTerm_mul` (its unipotent case, in the form of the phase law),
`New.Grading.IsEquivariant.unipotent_mul_constTerm`, `New.Grading.constTermAtStringMap_rat_mul`,
`New.Grading.continuous_unfoldStep`, `New.Grading.unfoldStep_rat_mul` and
`New.Grading.isEquivariant_unfoldStep` in `grh/src/Lib/Weil/Periods/ConstantTerm.lean` of grh-lean
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/ConstantTerm.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the constant term is the mean of the evaluation at
`0` and the function `W` on the Bessel group, here `φ`, is equivariant; here the constant term is
the one of a bounded form `θ` invariant under the rational vectors, and the continuity and
invariance of `unfoldStep` ask of `φ` only continuity and invariance under the rational points.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

open WeilData

/-! ### The form of the space of maps between graded spaces -/

section Gram

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') {X : Type*} [DecidableEq X]
  {k : ℕ} {N c : E} (Y : S.gram.Grading X k N c)

/-- **The form of `Hom(S, T)` pairs only opposite degrees.** Let `Y` grade `S` and let `d` be a
degree on the coordinates of `T` such that `J_T i i' = 0` unless `d(i) + d(i') = 0`, as the grade
of a grading of `T` is (`Matrix.Grading.gram_apply_eq_zero_of_grade_add_ne_zero`). With the degree
`d(i) - grade(j)` on the entry `(i, j)` of a map `S → T`, the form of `Hom(S, T)` vanishes at two
entries whose degrees do not add up to `0`. -/
theorem gram_hom_eq_zero_of_grade_add_ne_zero {d : n' → ℤ}
    (hd : ∀ i i', d i + d i' ≠ 0 → T.gram i i' = 0) {r r' : n' × n}
    (h : d r.1 - Y.grade r.2 + (d r'.1 - Y.grade r'.2) ≠ 0) :
    (S.hom T).gram r r' = 0 := by
  rw [gram_hom, kroneckerMap_apply, transpose_apply]
  by_cases h' : d r.1 + d r'.1 = 0
  · rw [Y.inv_gram_apply_eq_zero_of_grade_add_ne_zero (by omega), mul_zero]
  · rw [hd _ _ h', zero_mul]

end Gram

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ : ∀ z f, θ (W.dataHeisenbergRep _ ((S.hom T).rationalVectors z) f) = θ f)

/-! ### Equivariant functions on the Bessel group of the source -/

section Equivariant

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} {N c : E} {Y : S.gram.Grading X k N c}
  {d : n' → ℤ}
  (hdeg : ∀ r r' : n' × n, d r.1 - Y.grade r.2 + (d r'.1 - Y.grade r'.2) ≠ 0 →
    (S.hom T).gram r r' = 0)
  [MeasurableSpace ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - Y.grade r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - Y.grade r.2).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - Y.grade r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - Y.grade r.2).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - Y.grade r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - Y.grade r.2).rationalPoints))
  [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]

variable {S T} in
/-- **Equivariant functions times constant terms.** Let `φ` be an equivariant function on the
Bessel group of a grading `Y` of `S`, for a character `ψ` of the adeles, and give the entry `(i, j)`
of a map `S → T` the degree `d(i) - grade(j)`, with `J r r' = 0` on `Hom(S, T)` unless the degrees
of the two entries add up to `0`. Let `u` be an element of the Bessel group raising the grade by at
least `2`, and `w` an adelic map with `w u` equal to `w` in degree `≤ 0`. Then
`φ(u r) · constTerm(ω_{a,b}(u r, h) f, w)` is `ψ_U(u) β(w, w u)` times
`φ(r) · constTerm(ω_{a,b}(r, h) f, w)`.

For the character `ψ(½ j ·)` of the Weil representation, `ψ_U(u)` is `β(T₀ u, T₀)` for the string
map `T₀` to a grading with a string one shorter and the same constants
(`TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_stringMap_eq_besselUnipotentChar_source`), and
`β(w, w u) = β(w u, w)⁻¹`, so the two products differ by `β(T₀ u, T₀) / β(w u, w)`. -/
theorem IsBesselEquivariant.mul_constantTerm_pairWeilRep_mul {ψ : AddChar 𝔸[E] ℂ}
    {φ : S.besselGroup Y → ℂ} (hφ : S.IsBesselEquivariant Y ψ φ) {u : S.besselGroup Y}
    (hu : (u : adelicUnitaryGroup E s) ∈ S.besselUnipotentFiltration Y 2)
    {w : (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])}
    (hw : ∀ r, d r.1 - Y.grade r.2 ≤ 0 → (S.hom T).frameCoords
      (adelicUnitaryGroup.onHom E s s' ((u : adelicUnitaryGroup E s)⁻¹, 1) • w) r =
        (S.hom T).frameCoords w r)
    (r : S.besselGroup Y) (h : adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)) :
    φ (u * r) * (S.hom T).constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν
        ((S.hom T).frameCoords w) (W.pairWeilRep s s' a b h₄ h₇ ((u * r : S.besselGroup Y), h) f) =
      S.besselUnipotentChar Y ψ u *
        adelicHeisenbergDatum (n' × n) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' s) w
          (adelicUnitaryGroup.onHom E s s' ((u : adelicUnitaryGroup E s)⁻¹, 1) • w) *
        (φ r * (S.hom T).constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν
          ((S.hom T).frameCoords w) (W.pairWeilRep s s' a b h₄ h₇ (r, h) f)) := by
  -- `1` raises every degree.
  have h₁ : RaisesDegree d 1 ((T.rationalCoords 1).1 - 1) := by simp
  have h₂ : RaisesDegree d 1 ((T.rationalCoords 1).2 - 1) := by simp
  have hu₁ := (S.raisesDegree_rationalCoords_fst_sub_one_of_mem_besselUnipotentFiltration Y
    hu).mono (le_max_right 2 1)
  have hu₂ := (S.raisesDegree_rationalCoords_snd_sub_one_of_mem_besselUnipotentFiltration Y
    hu).mono (le_max_right 2 1)
  have hlaw := S.constantTerm_pairWeilRep_mul_mul_eq_adelicHeisenbergDatum_mul T W a b h₄ h₇ hdeg
    hθ ν hu₁ hu₂ h₁ h₂ (w := w) (by simpa using hw) r h f
  rw [inv_one, one_mul] at hlaw
  rw [hφ.unipotent_mul u r hu, Subgroup.coe_mul, hlaw]
  ring

end Equivariant

/-! ### The constant term at the string map -/

section StringMap

variable {X X' : Type*} [DecidableEq X] [DecidableEq X'] {m : ℕ} {N c : E}
  (Y : S.gram.Grading X (m + 1) N c) (Y' : T.gram.Grading X' m N c)

/-- The string map `T₀` lowers the grade by exactly one, so an `M` with `M - 1` raising the grade
by at least `2` fixes the entries of `T₀` of degree `≤ 0`. -/
private theorem mul_map_stringMap_apply {R : Type*} [CommRing R] [Algebra E R]
    {M : Matrix n' n' R} (hM : RaisesDegree Y'.grade 2 (M - 1)) {i : n'} {j : n}
    (hij : Y'.grade i - Y.grade j ≤ 0) :
    (M * (Y.stringMap Y').map (algebraMap E R)) i j = algebraMap E R (Y.stringMap Y' i j) := by
  have hT (l : n') (hl : Y'.grade l ≠ Y.grade j - 1) : Y.stringMap Y' l j = 0 := by
    rw [Matrix.Grading.stringMap_def, submatrix_apply]
    exact stringMap_apply_eq_zero_of_ne N c (by simpa [Matrix.Grading.grade_def] using hl)
  have hsub : ((M - 1) * (Y.stringMap Y').map (algebraMap E R) : Matrix n' n R) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : Y'.grade l = Y.grade j - 1
    · rw [hM.apply_eq_zero (by omega), zero_mul]
    · rw [map_apply, hT l hl, map_zero, mul_zero]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero] at hsub
  rw [hsub, map_apply]

/-- An isometry `h₀` of `T` whose rational coordinates differ from `1` by matrices raising the
grade by at least `2` fixes the entries of degree `≤ 0` of the string map. -/
private theorem frameCoords_onHom_one_smul_stringMap {h₀ : adelicUnitaryGroup E s'}
    (hh₁ : RaisesDegree Y'.grade 2 ((T.rationalCoords h₀).1 - 1))
    (hh₂ : RaisesDegree Y'.grade 2 ((T.rationalCoords h₀).2 - 1)) {r : n' × n}
    (hr : Y'.grade r.1 - Y.grade r.2 ≤ 0) :
    (S.hom T).frameCoords (adelicUnitaryGroup.onHom E s s' (1, h₀) •
        (S.hom T).rationalVectors (vec (Y.stringMap Y')ᵀ)) r =
      (S.hom T).frameCoords ((S.hom T).rationalVectors (vec (Y.stringMap Y')ᵀ)) r := by
  rw [frameCoords_onHom_smul_rationalVectors, frameCoords_rationalVectors, inv_one, map_one,
    Prod.fst_one, Prod.snd_one, Matrix.mul_one, Matrix.mul_one,
    mul_map_stringMap_apply S T Y Y' hh₁ hr, mul_map_stringMap_apply S T Y Y' hh₂ hr]
  rfl

variable [Fintype X] [Fintype X']
  [MeasurableSpace
    ((posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).adelicPoints ⧸
      (posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).rationalPoints)]
  (ν : Measure
    ((posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).adelicPoints ⧸
      (posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).rationalPoints))
  [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]

variable {S T} in
/-- **The constant term at the string map is invariant under the rational Bessel points.** Let `Y`
and `Y'` grade `S` and `T` with strings of lengths `m + 1` and `m` and the same constants, and `T₀`
be the string map. For rational points `γ` and `δ` of the Bessel groups of `Y` and `Y'`, the
constant term along the maps of positive degree at `T₀` of `ω_{a,b}(γ g, δ h) f` is that of
`ω_{a,b}(g, h) f`: it is the constant term at `δ⁻¹ T₀ γ`, which agrees with `T₀` in negative
degree. -/
theorem constantTerm_stringMap_pairWeilRep_mul_mul {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ S.besselRationalPoints Y) {δ : adelicUnitaryGroup E s'}
    (hδ : δ ∈ T.besselRationalPoints Y') (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)) :
    (S.hom T).constantTerm W (fun _ _ h ↦ S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
        (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h.ne')
        hθ ν (algebraMap E 𝔸[E] ∘ vec (Y.stringMap Y')ᵀ)
        (W.pairWeilRep s s' a b h₄ h₇ (γ * g, δ * h) f) =
      (S.hom T).constantTerm W (fun _ _ h ↦ S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
        (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h.ne')
        hθ ν (algebraMap E 𝔸[E] ∘ vec (Y.stringMap Y')ᵀ)
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  obtain ⟨γ₀, hγ₀, rfl⟩ := (S.mem_besselRationalPoints_iff Y).1 hγ
  obtain ⟨δ₀, hδ₀, rfl⟩ := (T.mem_besselRationalPoints_iff Y').1 hδ
  have hT : algebraMap E 𝔸[E] ∘ vec (Y.stringMap Y')ᵀ =
      fun r : n' × n ↦ ((Y.stringMap Y').map (algebraMap E 𝔸[E])) r.1 r.2 := by
    ext1 r
    simp [vec]
  -- Substitution moves `T₀` to the rational map `δ⁻¹ T₀ γ`.
  have hmove : (fun r : n' × n ↦ (δ₀⁻¹.val.val.map (algebraMap E 𝔸[E]) *
      (Y.stringMap Y').map (algebraMap E 𝔸[E]) * γ₀.val.val.map (algebraMap E 𝔸[E])) r.1 r.2) =
        algebraMap E 𝔸[E] ∘
          fun r : n' × n ↦ (δ₀⁻¹.val.val * Y.stringMap Y' * γ₀.val.val) r.1 r.2 := by
    ext1 r
    rw [← Matrix.map_mul, ← Matrix.map_mul, map_apply, Function.comp_apply]
  rw [hT, S.constantTerm_pairWeilRep_rationalEmbedding_mul T W a b h₄ h₇ _ hθ ν
    (Y.raisesDegree_grade_of_mem_gradedBesselGroup hγ₀)
    (Y'.raisesDegree_grade_of_mem_gradedBesselGroup hδ₀), hmove, ← hT]
  -- `δ⁻¹ T₀ γ` agrees with `T₀` in negative degree.
  have hδ₀' : Y'.unitaryGroupEquiv δ₀⁻¹ ∈ gradedBesselGroup X' m N := by
    rw [map_inv]
    exact inv_mem hδ₀
  refine (S.hom T).constantTerm_algebraMap_comp_congr W _ hθ ν (fun r hr ↦ ?_) _
  have h0 := Y.mul_stringMap_mul_sub_stringMap_apply_eq_zero Y' hγ₀ hδ₀' (i := r.1) (j := r.2)
    (by omega)
  rw [Matrix.sub_apply, sub_eq_zero] at h0
  simpa [vec] using h0

omit [Fintype X] in
variable {S T} in
/-- **Unipotent elements of the target multiply the constant term at the string map by a
character.** Let `Y` and `Y'` be as in
`TauCeti.FramedHermitianSpace.constantTerm_stringMap_pairWeilRep_mul_mul`, with `N ≠ 0` and `N`, `c`
self-adjoint. For an element `u` of the Bessel group of `Y'` raising the grade by at least `2`, the
constant term at the string map `T₀` of `ω_{a,b}(g, u h) f` is `ψ'_U(u)` times that of
`ω_{a,b}(g, h) f`, for the unipotent character `ψ'_U` of `Y'` and the character `ψ(½ j ·)` of the
Weil representation. -/
theorem constantTerm_stringMap_pairWeilRep_mul_besselUnipotent (hN : N ≠ 0) (hN' : star N = N)
    (hc : star c = c) {u : adelicUnitaryGroup E s'}
    (hu : u ∈ T.besselUnipotentFiltration Y' 2) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)) :
    (S.hom T).constantTerm W (fun _ _ h ↦ S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
        (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h.ne')
        hθ ν (algebraMap E 𝔸[E] ∘ vec (Y.stringMap Y')ᵀ)
        (W.pairWeilRep s s' a b h₄ h₇ (g, u * h) f) =
      T.besselUnipotentChar Y' ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] (W.j / 2))) u *
        (S.hom T).constantTerm W
          (fun _ _ h ↦ S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
        (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h.ne') hθ ν
          (algebraMap E 𝔸[E] ∘ vec (Y.stringMap Y')ᵀ) (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  set T₀ := (S.hom T).rationalVectors (vec (Y.stringMap Y')ᵀ)
  have hu₁ := T.raisesDegree_rationalCoords_fst_sub_one_of_mem_besselUnipotentFiltration Y' hu
  have hu₂ := T.raisesDegree_rationalCoords_snd_sub_one_of_mem_besselUnipotentFiltration Y' hu
  have hi := inv_mem hu
  have hi₁ := T.raisesDegree_rationalCoords_fst_sub_one_of_mem_besselUnipotentFiltration Y' hi
  have hi₂ := T.raisesDegree_rationalCoords_snd_sub_one_of_mem_besselUnipotentFiltration Y' hi
  -- `1` raises every degree.
  have h₁ : RaisesDegree Y.grade 1 ((S.rationalCoords 1).1 - 1) := by simp
  have h₂ : RaisesDegree Y.grade 1 ((S.rationalCoords 1).2 - 1) := by simp
  have hlaw := S.constantTerm_pairWeilRep_mul_mul_eq_adelicHeisenbergDatum_mul T W a b h₄ h₇
    (fun _ _ h ↦ S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
      (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h) hθ ν h₁ h₂
    (hu₁.mono (le_max_right 2 1)) (hu₂.mono (le_max_right 2 1)) (w := T₀)
    (fun r hr ↦ by
      rw [inv_one]
      exact frameCoords_onHom_one_smul_stringMap S T Y Y' (hi₁.mono (le_max_left 2 1))
        (hi₂.mono (le_max_left 2 1)) hr) g h f
  rw [one_mul, frameCoords_rationalVectors] at hlaw
  rw [hlaw]
  congr 1
  -- The phase is `β(T₀, u⁻¹ T₀) = β(u T₀, T₀) = ψ'_U(u)`.
  rw [← adelicHeisenbergDatum_stringMap_eq_besselUnipotentChar_target S T (W.j / 2)
      W.half_j_mem_skewAdjoint Y Y' hN hN' hc u,
    ← adelicHeisenbergDatum_smul_smul _ _ (adelicUnitaryGroup.onHom E s s' (1, u)), smul_smul,
    ← map_mul, inv_one, Prod.mk_mul_mk, mul_one, mul_inv_cancel, Prod.mk_one_one, map_one, one_smul]

end StringMap

/-! ### One step of the unfolding -/

section Unfold

variable {X X' : Type*} [Fintype X] [DecidableEq X] [DecidableEq X'] {m : ℕ}
  {N c : E} (Y : S.gram.Grading X (m + 1) N c) (Y' : T.gram.Grading X' m N c)
  [MeasurableSpace
    ((posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).adelicPoints ⧸
      (posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).rationalPoints)]
  (ν : Measure
    ((posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).adelicPoints ⧸
      (posDegreeSubspace E fun r : n' × n ↦ Y'.grade r.1 - Y.grade r.2).rationalPoints))
  [IsProbabilityMeasure ν] [MeasurableSpace (S.besselGroup Y)] (μ : Measure (S.besselGroup Y))

/-- **The function left by one step of the unfolding**: for a function `φ` on the Bessel group
`R_Y(𝔸)` of the grading `Y` of `S` and a datum `f` on `Hom(S, T)`, the function
`h ↦ ∫_{[R_Y]} φ(r) constTerm(ω_{a,b}(r, h) f, T₀) dr` on `G(T)`, for the constant term along the
maps of positive degree at the string map `T₀` and the cutoff measure of `μ` on `R_Y(E) \ R_Y(𝔸)`.
-/
def unfoldStep (φ : S.besselGroup Y → ℂ) (f : W.spaceOfData (pairSigns s' s))
    (h : adelicUnitaryGroup E s') : ℂ :=
  ∫ r, φ r * (S.hom T).constantTerm W
      (fun _ _ h ↦ S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
        (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h.ne') hθ ν
      (algebraMap E 𝔸[E] ∘ vec (Y.stringMap Y')ᵀ) (W.pairWeilRep s s' a b h₄ h₇ (r, h) f)
    ∂((S.besselRationalPoints Y).subgroupOf (S.besselGroup Y)).cutoffMeasure μ

/-- `unfoldStep` is the integral of `φ(r) constTerm(ω_{a,b}(r, h) f, T₀)` over `[R_Y]`. -/
theorem unfoldStep_eq_integral (φ : S.besselGroup Y → ℂ) (f : W.spaceOfData (pairSigns s' s))
    (h : adelicUnitaryGroup E s') :
    S.unfoldStep T W a b h₄ h₇ hθ Y Y' ν μ φ f h =
      ∫ r, φ r * (S.hom T).constantTerm W
          (fun _ _ h ↦ S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
        (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h.ne') hθ ν
          (algebraMap E 𝔸[E] ∘ vec (Y.stringMap Y')ᵀ) (W.pairWeilRep s s' a b h₄ h₇ (r, h) f)
        ∂((S.besselRationalPoints Y).subgroupOf (S.besselGroup Y)).cutoffMeasure μ :=
  -- This is the definition.
  (rfl)

/-- **`unfoldStep` is left invariant under the rational points of the Bessel group of `Y'`.** -/
theorem unfoldStep_besselRationalPoints_mul [Fintype X'] [ν.IsAddRightInvariant]
    (φ : S.besselGroup Y → ℂ)
    (f : W.spaceOfData (pairSigns s' s)) {δ : adelicUnitaryGroup E s'}
    (hδ : δ ∈ T.besselRationalPoints Y') (h : adelicUnitaryGroup E s') :
    S.unfoldStep T W a b h₄ h₇ hθ Y Y' ν μ φ f (δ * h) =
      S.unfoldStep T W a b h₄ h₇ hθ Y Y' ν μ φ f h := by
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  have hlaw := constantTerm_stringMap_pairWeilRep_mul_mul W a b h₄ h₇ hθ Y Y' ν
    (one_mem (S.besselRationalPoints Y)) hδ r h f
  rw [one_mul] at hlaw
  simp only [hlaw]

variable {S T W a b h₄ h₇ hθ Y Y' ν} in
/-- **`unfoldStep` is continuous** when `φ` is continuous and left invariant under `R_Y(E)`, as an
equivariant function is, and `μ` is a Haar measure. -/
theorem continuous_unfoldStep [ν.IsAddRightInvariant] [BorelSpace (S.besselGroup Y)]
    [μ.IsHaarMeasure]
    {φ : S.besselGroup Y → ℂ} (hφ : Continuous φ)
    (hφR : ∀ γ r : S.besselGroup Y, (γ : adelicUnitaryGroup E s) ∈ S.besselRationalPoints Y →
      φ (γ * r) = φ r)
    (f : W.spaceOfData (pairSigns s' s)) :
    Continuous (S.unfoldStep T W a b h₄ h₇ hθ Y Y' ν μ φ f) := by
  obtain ⟨C, hC, hΓC⟩ := S.exists_isCompact_besselRationalPoints_mul_eq_univ Y
  refine Subgroup.continuous_integral_cutoffMeasure_of_isCompact _ hC hΓC
    (f := fun h r ↦ φ r * (S.hom T).constantTerm W
      (fun _ _ h ↦ S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
        (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h.ne') hθ ν
      (algebraMap E 𝔸[E] ∘ vec (Y.stringMap Y')ᵀ) (W.pairWeilRep s s' a b h₄ h₇ (r, h) f))
    ?_ fun h γ hγ r ↦ ?_
  · exact (hφ.comp continuous_snd).mul ((ContinuousLinearMap.continuous _).comp
      (Continuous.continuousRep_apply _
        ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst) continuous_const))
  · -- `X'` is finite, as it embeds in the coordinates of `T`.
    let : Fintype X' := @Fintype.sumLeft X' (Fin m) (Fintype.ofEquiv n' Y'.indexEquiv)
    have hγ' : (γ : adelicUnitaryGroup E s) ∈ S.besselRationalPoints Y :=
      Subgroup.mem_subgroupOf.1 hγ
    have hlaw := constantTerm_stringMap_pairWeilRep_mul_mul W a b h₄ h₇ hθ Y Y' ν hγ'
      (one_mem (T.besselRationalPoints Y')) r h f
    rw [one_mul] at hlaw
    simp only [hφR γ r hγ', Subgroup.coe_mul, hlaw]

variable {S T} in
/-- **`unfoldStep` transforms by the unipotent character of `Y'`**: for `N ≠ 0`, `N` and `c`
self-adjoint, and an element `u` of the Bessel group of `Y'` raising the grade by at least `2`,
`unfoldStep(u h) = ψ'_U(u) unfoldStep(h)`, for the character `ψ(½ j ·)` of the Weil
representation. -/
theorem unfoldStep_besselUnipotent_mul [Fintype X'] [ν.IsAddRightInvariant] (hN : N ≠ 0)
    (hN' : star N = N) (hc : star c = c)
    (φ : S.besselGroup Y → ℂ) (f : W.spaceOfData (pairSigns s' s)) {u : adelicUnitaryGroup E s'}
    (hu : u ∈ T.besselUnipotentFiltration Y' 2) (h : adelicUnitaryGroup E s') :
    S.unfoldStep T W a b h₄ h₇ hθ Y Y' ν μ φ f (u * h) =
      T.besselUnipotentChar Y' ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] (W.j / 2))) u *
        S.unfoldStep T W a b h₄ h₇ hθ Y Y' ν μ φ f h := by
  simp only [unfoldStep_eq_integral,
    constantTerm_stringMap_pairWeilRep_mul_besselUnipotent W a b h₄ h₇ hθ Y Y' ν hN hN' hc hu,
    mul_left_comm (φ _), integral_const_mul]

variable {S T W a b h₄ h₇ hθ Y Y' ν} in
/-- **One step of the unfolding leaves an equivariant function.** Let `Y` and `Y'` grade `S` and
`T` with strings of lengths `m + 1` and `m` and the same constants, with `N ≠ 0` and `N`, `c`
self-adjoint. If `φ` on `R_Y(𝔸)` is continuous and left invariant under `R_Y(E)`, as an equivariant
function is, then for every `h ∈ G(T)` the function `γ ↦ unfoldStep(γ h)` on the Bessel group of
`Y'` is equivariant for the character `ψ(½ j ·)` of the Weil representation. -/
theorem isBesselEquivariant_unfoldStep [Fintype X'] [ν.IsAddRightInvariant]
    [BorelSpace (S.besselGroup Y)] [μ.IsHaarMeasure]
    (hN : N ≠ 0) (hN' : star N = N) (hc : star c = c) {φ : S.besselGroup Y → ℂ}
    (hφ : Continuous φ)
    (hφR : ∀ γ r : S.besselGroup Y, (γ : adelicUnitaryGroup E s) ∈ S.besselRationalPoints Y →
      φ (γ * r) = φ r)
    (f : W.spaceOfData (pairSigns s' s)) (h : adelicUnitaryGroup E s') :
    T.IsBesselEquivariant Y'
      (Circle.coeHom.compAddChar ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] (W.j / 2))))
      fun γ : T.besselGroup Y' ↦ S.unfoldStep T W a b h₄ h₇ hθ Y Y' ν μ φ f (γ * h) where
  continuous := (continuous_unfoldStep μ hφ hφR f).comp
    (continuous_subtypeVal.mul continuous_const)
  rational_mul γ r hγ := by
    simp only [Subgroup.coe_mul, mul_assoc]
    exact S.unfoldStep_besselRationalPoints_mul T W a b h₄ h₇ hθ Y Y' ν μ φ f hγ _
  unipotent_mul u r hu := by
    simp only [Subgroup.coe_mul, mul_assoc, besselUnipotentChar_compAddChar]
    exact unfoldStep_besselUnipotent_mul W a b h₄ h₇ hθ Y Y' ν μ hN hN' hc φ f hu _

end Unfold

end TauCeti.FramedHermitianSpace
