/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.UnipotentChar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices

/-!
# The unipotent character and equivariant functions on the adelic Bessel group

Let `Y` be a grading of the hermitian space `V = (J, x)` over a CM field `E`, with shift `𝔢`, and
let `ψ` be an additive character of the adeles `𝔸 = E_∞ × 𝔸_f` of `E`. The **unipotent character**
of `G(s)` is `ψ_U(g) = ψ(tr(𝔢 g))`, where `g` is read in rational coordinates and in the grading at
the infinite and at the finite places (`TauCeti.FramedHermitianSpace.besselUnipotentChar`). For the
standard character twisted by `j / 2`, for a fixed purely imaginary unit `j`, this is
the character `u ↦ ψ(½ j tr(𝔢 u))`.

Write `U^{≥d}` for the `g` whose graded coordinates `g` have `g - 1` raising the grade by at least
`d` at every place (`TauCeti.FramedHermitianSpace.besselUnipotentFiltration`). Then `ψ_U` is
multiplicative on `U^{≥2}`, trivial on the rational points when `ψ` is trivial on `E`, and
invariant under conjugation by the image `σ(a)` of `a ∈ U(X)(𝔸)`.

A function `W` on the adelic Bessel group `R(𝔸)` is **equivariant**
(`TauCeti.FramedHermitianSpace.IsBesselEquivariant`) if it is continuous, left invariant under
`R(E)`, and `W(u r) = ψ_U(u) W(r)` for `u ∈ R(𝔸) ∩ U^{≥2}`. For a function `F` on
`U(X)(𝔸)`, put `𝒲_F(r) = ψ_U(r σ(p(r))⁻¹) F(p(r))`, with `p` the Levi projection
(`TauCeti.FramedHermitianSpace.besselSourceFn`); for `F = φ_t` the function
`a ↦ t(ρ(a_∞)⁻¹ φ(a_f))` of an algebraic modular form `φ` (`Representation.adelicFunction`) this is
the function `𝒲_φ` attached to `φ`. Then `𝒲_F(u σ(a)) = ψ_U(u) F(a)` for `u ∈ U`. When `N ≠ 0`
and the string has odd length, `𝒲_F` is equivariant when `ψ` is continuous and trivial on `E` and
`F` is continuous and invariant under the rational points of `U(X)`; in particular for `F = φ_t`
with `φ` locally constant and `z ↦ t(ρ(z) w)` continuous for every `w`. Every equivariant `W` with
`W(σ(a)) = F(a)` is `𝒲_F`.

## Main definitions

* `TauCeti.FramedHermitianSpace.besselUnipotentFiltration`: the subgroups `U^{≥d}` of `G(s)`.
* `TauCeti.FramedHermitianSpace.besselUnipotentChar`: the unipotent character `ψ_U`.
* `TauCeti.FramedHermitianSpace.IsBesselEquivariant`: equivariant functions on `R(𝔸)`.
* `TauCeti.FramedHermitianSpace.besselSourceFn`: the function `𝒲_F`.
* `TauCeti.FramedHermitianSpace.besselSourceFnLinear`: `F ↦ 𝒲_F` as a linear map.

## Main results

* `TauCeti.FramedHermitianSpace.besselUnipotentChar_eq_matrixProdTracePairing_shift`:
  `ψ_U(g) = ψ(tr(𝔢 g))` in the rational coordinates of `V`.
* `TauCeti.FramedHermitianSpace.besselUnipotentChar_compAddChar`: `ψ_U` is natural in the values
  of `ψ`.
* `raisesDegree_rationalCoords_fst_sub_one_of_mem_besselUnipotentFiltration` and its `snd`
  analogue, in the namespace `TauCeti.FramedHermitianSpace`: the rational coordinates of
  `g ∈ U^{≥d}` differ from `1` by matrices raising the grade by `max d 1`.
* `TauCeti.FramedHermitianSpace.besselUnipotentChar_mul`,
  `TauCeti.FramedHermitianSpace.besselUnipotentChar_eq_one_of_mem_rationalPoints`,
  `TauCeti.FramedHermitianSpace.besselUnipotentChar_besselLeviSection_mul_mul_inv`: the laws of
  `ψ_U`.
* `TauCeti.FramedHermitianSpace.besselSourceFn_mul_besselLeviSection`:
  `𝒲_F(u σ(a)) = ψ_U(u) F(a)`, in particular `𝒲_F(σ(a)) = F(a)`
  (`TauCeti.FramedHermitianSpace.besselSourceFn_besselLeviSection`).
* `TauCeti.FramedHermitianSpace.besselUnipotentChar_mul_mul_inv_besselLeviSection_besselLevi`: for
  `N ≠ 0`, `r ↦ ψ_U(r σ(p(r))⁻¹)` is multiplicative at `r, k` when `k σ(p(k))⁻¹ ∈ U^{≥2}`.
* `TauCeti.FramedHermitianSpace.besselSourceFn_mul_of_eq_mul_besselLeviSection`,
  `TauCeti.FramedHermitianSpace.besselSourceFn_mul_eq_of_eq_mul_besselLeviSection`: for `N ≠ 0`,
  right translation by `u σ(a)`, `u ∈ U^{≥2}`, multiplies `𝒲_F(r)` by `ψ_U(u)` and moves the
  argument of `F` from `p(r)` to `p(r) a`; so `𝒲_F` is right invariant under `u σ(a)` when
  `ψ_U(u) = 1` and `F` is right invariant under `a`.
* `TauCeti.FramedHermitianSpace.isBesselEquivariant_besselSourceFn`,
  `TauCeti.FramedHermitianSpace.IsBesselEquivariant.eq_besselSourceFn`: existence and uniqueness of
  the equivariant function with given values on `U(X)(𝔸)`, for odd string length and `N ≠ 0`.
* `TauCeti.FramedHermitianSpace.isBesselEquivariant_besselSourceFn_adelicFunction`: `𝒲_φ` is
  equivariant for an algebraic modular form `φ` on `U(X)`.

## Attribution

Adapted from `New.Grading.unipotentChar`, `New.Grading.unipotentChar_mul`,
`New.Grading.unipotentChar_of_mem_Gamma`, `New.Grading.unipotentChar_conj`,
`New.Grading.IsEquivariant`, `New.Grading.sourceFn`, `New.Grading.sourceFn_mul`,
`New.Grading.sourceFn_mul_inclX`, `New.Grading.isEquivariant_sourceFn` and
`New.Grading.IsEquivariant.eq_sourceFn` in
`src/Lib/Weil/Periods/Equivariant.lean` of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean. There `ψ` is the standard character twisted by `j / 2` and `F`
the coefficient of an algebraic form; here both are parameters. The right translation results are
adapted from `New.Filling.Fits.sourceFn_mul_of_mem_stdPrincipalLevel` in
`src/New/Spanning/Unfolding/SeriesPeriod.lean` of the same repository and commit, where the
computation is made for the filling data.
-/

public section
noncomputable section

open Matrix NumberField TauCeti adelicUnitaryGroup TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-! ### The degree filtration of the unipotent subgroup -/

/-- The `d`-th term `U^{≥d}` of the degree filtration of the unipotent subgroup of `G(s)`: the `g`
whose graded coordinates `g` have `g - 1` raising the grade by at least `d`, at the infinite and at
the finite places. -/
def besselUnipotentFiltration (d : ℤ) : Subgroup (adelicUnitaryGroup E s) :=
  (gradedUnipotentFiltration X m _ d).comap (V.infiniteGradedCoords Y) ⊓
    (gradedUnipotentFiltration X m _ d).comap (V.finiteGradedCoords Y)

/-- `g ∈ U^{≥d}` exactly when its graded coordinates lie in the `d`-th term of the degree
filtration at the infinite and at the finite places. -/
@[simp] theorem mem_besselUnipotentFiltration_iff {d : ℤ} {g : adelicUnitaryGroup E s} :
    g ∈ V.besselUnipotentFiltration Y d ↔
      V.infiniteGradedCoords Y g ∈ gradedUnipotentFiltration X m _ d ∧
        V.finiteGradedCoords Y g ∈ gradedUnipotentFiltration X m _ d :=
  -- `besselUnipotentFiltration` is by definition the intersection of the two preimages.
  Iff.rfl

/-- The rational coordinates of `g ∈ U^{≥d}` at the infinite places differ from the identity by a
matrix raising the grade by at least `max d 1`. -/
theorem raisesDegree_rationalCoords_fst_sub_one_of_mem_besselUnipotentFiltration {d : ℤ}
    {g : adelicUnitaryGroup E s} (hg : g ∈ V.besselUnipotentFiltration Y d) :
    RaisesDegree Y.grade (max d 1) ((V.rationalCoords g).1 - 1) := by
  have h := (mem_gradedUnipotentFiltration_iff_raisesDegree.1
    ((V.mem_besselUnipotentFiltration_iff Y).1 hg).1).submatrix Y.indexEquiv
  have he : (V.rationalCoords g).1 - 1 = (((V.infiniteGradedCoords Y g :
      GL (X ⊕ Fin m) (InfiniteAdeleRing E)) :
        Matrix (X ⊕ Fin m) (X ⊕ Fin m) (InfiniteAdeleRing E)) - 1).submatrix
        Y.indexEquiv Y.indexEquiv := by
    ext i j
    simp [rationalCoords_fst, Matrix.one_apply, coe_units_inv]
  rwa [he, Matrix.Grading.grade_def]

/-- The rational coordinates of `g ∈ U^{≥d}` at the finite places differ from the identity by a
matrix raising the grade by at least `max d 1`. -/
theorem raisesDegree_rationalCoords_snd_sub_one_of_mem_besselUnipotentFiltration {d : ℤ}
    {g : adelicUnitaryGroup E s} (hg : g ∈ V.besselUnipotentFiltration Y d) :
    RaisesDegree Y.grade (max d 1) ((V.rationalCoords g).2 - 1) := by
  have h := (mem_gradedUnipotentFiltration_iff_raisesDegree.1
    ((V.mem_besselUnipotentFiltration_iff Y).1 hg).2).submatrix Y.indexEquiv
  have he : (V.rationalCoords g).2 - 1 = (((V.finiteGradedCoords Y g :
      GL (X ⊕ Fin m) 𝔸ᶠ[E]) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) 𝔸ᶠ[E]) - 1).submatrix
        Y.indexEquiv Y.indexEquiv := by
    ext i j
    simp [rationalCoords_snd, Matrix.one_apply, coe_units_inv]
  rwa [he, Matrix.Grading.grade_def]

/-- `U^{≥d}` lies in the unipotent subgroup `U`. -/
theorem besselUnipotentFiltration_le_besselUnipotent (d : ℤ) :
    V.besselUnipotentFiltration Y d ≤ V.besselUnipotent Y := fun _ hg ↦
  have hg := (V.mem_besselUnipotentFiltration_iff Y).1 hg
  (V.mem_besselUnipotent_iff Y).2 ⟨gradedUnipotentFiltration_le_gradedUnipotent d hg.1,
    gradedUnipotentFiltration_le_gradedUnipotent d hg.2⟩

/-- For `d ≤ 1`, `U^{≥d}` is the whole unipotent subgroup `U`. -/
theorem besselUnipotentFiltration_eq_besselUnipotent {d : ℤ} (hd : d ≤ 1) :
    V.besselUnipotentFiltration Y d = V.besselUnipotent Y := by
  ext g
  simp [gradedUnipotentFiltration_eq_gradedUnipotent hd]

/-- The degree filtration `d ↦ U^{≥d}` is decreasing. -/
theorem besselUnipotentFiltration_antitone : Antitone (V.besselUnipotentFiltration Y) :=
  fun _ _ hd _ hg ↦ (V.mem_besselUnipotentFiltration_iff Y).2
    ⟨gradedUnipotentFiltration_antitone hd ((V.mem_besselUnipotentFiltration_iff Y).1 hg).1,
      gradedUnipotentFiltration_antitone hd ((V.mem_besselUnipotentFiltration_iff Y).1 hg).2⟩

/-- For a string of odd length, `U^{≥2}` is the whole unipotent subgroup `U`. -/
theorem besselUnipotentFiltration_two (hm : Odd m) :
    V.besselUnipotentFiltration Y 2 = V.besselUnipotent Y := by
  ext g
  simp [gradedUnipotentFiltration_two hm]

/-- Conjugation by the image `σ(a)` of `a ∈ U(X)(𝔸)` preserves `U^{≥d}`. -/
theorem besselLeviSection_mul_mul_inv_mem_besselUnipotentFiltration {d : ℤ}
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) {u : adelicUnitaryGroup E s}
    (hu : u ∈ V.besselUnipotentFiltration Y d) :
    V.besselLeviSection Y a * u * (V.besselLeviSection Y a)⁻¹ ∈
      V.besselUnipotentFiltration Y d := by
  rw [mem_besselUnipotentFiltration_iff] at hu ⊢
  simp only [map_mul, map_inv, infiniteGradedCoords_besselLeviSection,
    finiteGradedCoords_besselLeviSection]
  exact ⟨gradedInclusion_mul_mul_inv_mem_gradedUnipotentFiltration _ hu.1,
    gradedInclusion_mul_mul_inv_mem_gradedUnipotentFiltration _ hu.2⟩

/-! ### The unipotent character -/

variable {M : Type*} [CommMonoid M] (ψ : AddChar 𝔸[E] M)

/-- The **unipotent character** `ψ_U(g) = ψ(tr(𝔢 g))` of `G(s)`, for the shift `𝔢` of the grading
and `g` read in rational coordinates and in the grading at the infinite and at the finite places:
the product of the unipotent characters of the graded coordinates for the restrictions of `ψ` to
`E_∞` and to `𝔸_f` (`besselUnipotentChar_apply`). -/
def besselUnipotentChar (g : adelicUnitaryGroup E s) : M :=
  gradedUnipotentChar X m _ (algebraMap E (InfiniteAdeleRing E) c)
      (ψ.compAddMonoidHom (AddMonoidHom.inl _ _)) (V.infiniteGradedCoords Y g) *
    gradedUnipotentChar X m _ (algebraMap E 𝔸ᶠ[E] c)
      (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) (V.finiteGradedCoords Y g)

/-- `ψ_U(g)` is the product of the unipotent characters of the graded coordinates `g_∞` and `g_f`
for the restrictions of `ψ` to `E_∞` and to `𝔸_f`. -/
theorem besselUnipotentChar_def (g : adelicUnitaryGroup E s) :
    V.besselUnipotentChar Y ψ g =
      gradedUnipotentChar X m _ (algebraMap E (InfiniteAdeleRing E) c)
          (ψ.compAddMonoidHom (AddMonoidHom.inl _ _)) (V.infiniteGradedCoords Y g) *
        gradedUnipotentChar X m _ (algebraMap E 𝔸ᶠ[E] c)
          (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) (V.finiteGradedCoords Y g) :=
  (rfl)

/-- `ψ_U(g) = ψ(tr(𝔢 g_∞), tr(𝔢 g_f))`, with `g_∞` and `g_f` the graded coordinates of `g`. -/
theorem besselUnipotentChar_apply (g : adelicUnitaryGroup E s) :
    V.besselUnipotentChar Y ψ g =
      ψ ((gradedShift X m (algebraMap E (InfiniteAdeleRing E) N)
          (algebraMap E (InfiniteAdeleRing E) c) *
          ((V.infiniteGradedCoords Y g : GL (X ⊕ Fin m) (InfiniteAdeleRing E)) :
            Matrix (X ⊕ Fin m) (X ⊕ Fin m) (InfiniteAdeleRing E))).trace,
        (gradedShift X m (algebraMap E 𝔸ᶠ[E] N) (algebraMap E 𝔸ᶠ[E] c) *
          ((V.finiteGradedCoords Y g : GL (X ⊕ Fin m) 𝔸ᶠ[E]) :
            Matrix (X ⊕ Fin m) (X ⊕ Fin m) 𝔸ᶠ[E])).trace) := by
  simp only [besselUnipotentChar_def, gradedUnipotentChar_apply, AddChar.compAddMonoidHom_apply,
    ← AddChar.map_add_eq_mul]
  -- `simp` does not see through the coercion of `AddMonoidHom.inl` and `AddMonoidHom.inr` here.
  rw [AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, Prod.mk_add_mk, add_zero, zero_add]

/-- `ψ_U(g) = ψ(tr(𝔢 g))`, with `𝔢` the shift of the grading and `g` read in the rational
coordinates of `V`, without reindexing along the grading. -/
theorem besselUnipotentChar_eq_matrixProdTracePairing_shift (g : adelicUnitaryGroup E s) :
    V.besselUnipotentChar Y ψ g = ψ (matrixProdTracePairing Y.shift (V.rationalCoords g)) := by
  -- the traces are read in the coordinates of the images of the grading over the adeles
  have hInf := (Y.map (algebraMap E (InfiniteAdeleRing E))).trace_gradedShift_mul_submatrix
  have hFin := (Y.map (algebraMap E 𝔸ᶠ[E])).trace_gradedShift_mul_submatrix
  simp only [Matrix.Grading.map_indexEquiv, Matrix.Grading.shift_map] at hInf hFin
  rw [besselUnipotentChar_apply, coe_infiniteGradedCoords, coe_finiteGradedCoords, hInf, hFin,
    matrixProdTracePairing_apply, rationalCoords_fst, rationalCoords_snd]
  simp only [Units.val_mul, coe_units_inv]

/-- The unipotent character of `f ∘ ψ`, for a homomorphism `f`, is `f` of that of `ψ`. -/
@[simp] theorem besselUnipotentChar_compAddChar {M' : Type*} [CommMonoid M'] (f : M →* M')
    (g : adelicUnitaryGroup E s) :
    V.besselUnipotentChar Y (f.compAddChar ψ) g = f (V.besselUnipotentChar Y ψ g) := by
  rw [besselUnipotentChar_eq_matrixProdTracePairing_shift,
    besselUnipotentChar_eq_matrixProdTracePairing_shift, MonoidHom.coe_compAddChar,
    Function.comp_apply]

/-- `ψ_U(1) = 1`. -/
@[simp] theorem besselUnipotentChar_one : V.besselUnipotentChar Y ψ 1 = 1 := by
  simp [besselUnipotentChar_def]

/-- `ψ_U(u u') = ψ_U(u) ψ_U(u')` for `u ∈ U^{≥d}` and `u' ∈ U^{≥d'}` with `2 < d + d'`; in
particular `ψ_U` is multiplicative on `U^{≥2}`. -/
theorem besselUnipotentChar_mul {d d' : ℤ} (hdd' : 2 < d + d') {u u' : adelicUnitaryGroup E s}
    (hu : u ∈ V.besselUnipotentFiltration Y d) (hu' : u' ∈ V.besselUnipotentFiltration Y d') :
    V.besselUnipotentChar Y ψ (u * u') =
      V.besselUnipotentChar Y ψ u * V.besselUnipotentChar Y ψ u' := by
  simp only [mem_besselUnipotentFiltration_iff, mem_gradedUnipotentFiltration_iff_raisesDegree]
    at hu hu'
  rw [besselUnipotentChar_def, map_mul, map_mul, gradedUnipotentChar_mul (by omega) hu.1 hu'.1,
    gradedUnipotentChar_mul (by omega) hu.2 hu'.2, besselUnipotentChar_def,
    besselUnipotentChar_def, mul_mul_mul_comm]

/-- At a rational point `γ`, `ψ_U(γ) = ψ(tr(𝔢 γ))` with `γ` read in the grading over `E`. -/
theorem besselUnipotentChar_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    V.besselUnipotentChar Y ψ (V.rationalEmbedding γ) =
      ψ (algebraMap E 𝔸[E] (gradedShift X m N c * ((Y.unitaryGroupEquiv γ : GL (X ⊕ Fin m) E) :
        Matrix (X ⊕ Fin m) (X ⊕ Fin m) E)).trace) := by
  rw [besselUnipotentChar_apply, coe_infiniteGradedCoords_rationalEmbedding,
    coe_finiteGradedCoords_rationalEmbedding]
  congr 1
  refine Prod.ext ?_ ?_
  · rw [AdeleRing.algebraMap_fst_def, AddMonoidHom.map_trace, Matrix.map_mul, gradedShift_map]
  · rw [AdeleRing.algebraMap_snd_def, AddMonoidHom.map_trace, Matrix.map_mul, gradedShift_map]

/-- `ψ_U` is trivial on the rational points `Γ_V` when `ψ` is trivial on `E`. -/
theorem besselUnipotentChar_eq_one_of_mem_rationalPoints
    (hψ : ∀ x : E, ψ (algebraMap E 𝔸[E] x) = 1) {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) : V.besselUnipotentChar Y ψ γ = 1 := by
  rw [rationalPoints_def, MonoidHom.mem_range] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  rw [besselUnipotentChar_rationalEmbedding, hψ]

/-- `ψ_U` is invariant under conjugation by the image `σ(a)` of `a ∈ U(X)(𝔸)`. -/
@[simp] theorem besselUnipotentChar_besselLeviSection_mul_mul_inv
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) (u : adelicUnitaryGroup E s) :
    V.besselUnipotentChar Y ψ (V.besselLeviSection Y a * u * (V.besselLeviSection Y a)⁻¹) =
      V.besselUnipotentChar Y ψ u := by
  simp only [besselUnipotentChar_def, map_mul, map_inv, infiniteGradedCoords_besselLeviSection,
    finiteGradedCoords_besselLeviSection, gradedUnipotentChar_gradedInclusion_mul_mul_inv]

/-- `ψ_U` is continuous when `ψ` is. -/
theorem continuous_besselUnipotentChar [TopologicalSpace M] [ContinuousMul M]
    (hψ : Continuous ψ) : Continuous (V.besselUnipotentChar Y ψ) :=
  ((continuous_gradedUnipotentChar (R := InfiniteAdeleRing E)
      (ψ := ψ.compAddMonoidHom (AddMonoidHom.inl _ _)) (hψ.comp (.prodMk_left 0))).comp
      (V.continuous_infiniteGradedCoords Y)).mul
    ((continuous_gradedUnipotentChar (R := 𝔸ᶠ[E])
      (ψ := ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) (hψ.comp (.prodMk_right 0))).comp
      (V.continuous_finiteGradedCoords Y))

/-! ### Equivariant functions -/

/-- A function `W` on the adelic Bessel group `R(𝔸)` is **equivariant** for the character `ψ` if it
is continuous, left invariant under the rational points `R(E)`, and transforms by the unipotent
character: `W(u r) = ψ_U(u) W(r)` for `u ∈ U^{≥2}`. -/
structure IsBesselEquivariant [TopologicalSpace M] (W : V.besselGroup Y → M) : Prop where
  /-- `W` is continuous. -/
  continuous : Continuous W
  /-- `W` is left invariant under `R(E)`. -/
  rational_mul : ∀ γ r : V.besselGroup Y, (γ : adelicUnitaryGroup E s) ∈ V.besselRationalPoints Y →
    W (γ * r) = W r
  /-- `W` transforms under `U^{≥2}` by the unipotent character. -/
  unipotent_mul : ∀ u r : V.besselGroup Y,
    (u : adelicUnitaryGroup E s) ∈ V.besselUnipotentFiltration Y 2 →
    W (u * r) = V.besselUnipotentChar Y ψ u * W r

/-- The function `𝒲_F(r) = ψ_U(r σ(p(r))⁻¹) F(p(r))` on `R(𝔸)` attached to a function `F` on
`U(X)(𝔸)`, with `p` the Levi projection and `σ` its section. -/
def besselSourceFn (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M) (r : V.besselGroup Y) : M :=
  V.besselUnipotentChar Y ψ (r * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) *
    F (V.besselLevi Y r)

/-- `𝒲_F(r) = ψ_U(r σ(p(r))⁻¹) F(p(r))`. -/
theorem besselSourceFn_apply (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M) (r : V.besselGroup Y) :
    V.besselSourceFn Y ψ F r =
      V.besselUnipotentChar Y ψ (r * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) *
        F (V.besselLevi Y r) :=
  (rfl)

/-- `𝒲_F(u σ(a)) = ψ_U(u) F(a)` for `u ∈ U` and `a ∈ U(X)(𝔸)`. -/
theorem besselSourceFn_mul_besselLeviSection (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M)
    {u : adelicUnitaryGroup E s} (hu : u ∈ V.besselUnipotent Y)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ))
    {r : V.besselGroup Y} (hr : (r : adelicUnitaryGroup E s) = u * V.besselLeviSection Y a) :
    V.besselSourceFn Y ψ F r = V.besselUnipotentChar Y ψ u * F a := by
  rw [besselSourceFn_apply, V.besselLevi_eq_of_eq_mul_besselLeviSection Y hu hr, hr,
    mul_inv_cancel_right]

/-- `𝒲_F(σ(a)) = F(a)` for `a ∈ U(X)(𝔸)`. -/
@[simp] theorem besselSourceFn_besselLeviSection (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselSourceFn Y ψ F ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ =
      F a := by
  rw [V.besselSourceFn_mul_besselLeviSection Y ψ F (one_mem _) a
    (r := ⟨_, V.besselLeviSection_mem_besselGroup Y a⟩) (one_mul _).symm,
    besselUnipotentChar_one, one_mul]

/-- For `N ≠ 0`, `r ↦ ψ_U(r σ(p(r))⁻¹)` is multiplicative at `r, k ∈ R(𝔸)` when `k σ(p(k))⁻¹` lies
in `U^{≥2}`. -/
theorem besselUnipotentChar_mul_mul_inv_besselLeviSection_besselLevi (hN : N ≠ 0)
    (r : V.besselGroup Y) {k : V.besselGroup Y}
    (hk : (k : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y k))⁻¹ ∈
      V.besselUnipotentFiltration Y 2) :
    V.besselUnipotentChar Y ψ ((r : adelicUnitaryGroup E s) * k *
        (V.besselLeviSection Y (V.besselLevi Y (r * k)))⁻¹) =
      V.besselUnipotentChar Y ψ ((r : adelicUnitaryGroup E s) *
          (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) *
        V.besselUnipotentChar Y ψ ((k : adelicUnitaryGroup E s) *
          (V.besselLeviSection Y (V.besselLevi Y k))⁻¹) := by
  -- `r k σ(p(r k))⁻¹ = (r σ(p(r))⁻¹) (σ(p(r)) n σ(p(r))⁻¹)` for `n = k σ(p(k))⁻¹`, with the first
  -- factor in `U = U^{≥1}` and the second in `U^{≥2}`.
  have key : (r : adelicUnitaryGroup E s) * k *
      (V.besselLeviSection Y (V.besselLevi Y (r * k)))⁻¹ =
        ((r : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) *
          (V.besselLeviSection Y (V.besselLevi Y r) *
            ((k : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y k))⁻¹) *
            (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) := by
    simp only [map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [key, V.besselUnipotentChar_mul Y ψ (d := 1) (by norm_num)
    ((V.besselUnipotentFiltration_eq_besselUnipotent Y le_rfl).ge
      (V.mul_inv_besselLeviSection_besselLevi_mem_besselUnipotent Y hN r))
    (V.besselLeviSection_mul_mul_inv_mem_besselUnipotentFiltration Y _ hk),
    besselUnipotentChar_besselLeviSection_mul_mul_inv]

/-- For `N ≠ 0`, right translation of `𝒲_F` by `k = u σ(a)` with `u ∈ U^{≥2}` multiplies it by
`ψ_U(u)` and moves the argument of `F` from `p(r)` to `p(r) a`:
`𝒲_F(r k) = ψ_U(u) ψ_U(r σ(p(r))⁻¹) F(p(r) a)`. For a string of odd length `U^{≥2} = U`
(`besselUnipotentFiltration_two`). -/
theorem besselSourceFn_mul_of_eq_mul_besselLeviSection (hN : N ≠ 0)
    (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M) {u : adelicUnitaryGroup E s}
    (hu : u ∈ V.besselUnipotentFiltration Y 2) (a : adelicUnitaryGroup E (1 : X → ℤˣ))
    (r k : V.besselGroup Y) (hk : (k : adelicUnitaryGroup E s) = u * V.besselLeviSection Y a) :
    V.besselSourceFn Y ψ F (r * k) =
      V.besselUnipotentChar Y ψ u *
        (V.besselUnipotentChar Y ψ ((r : adelicUnitaryGroup E s) *
          (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) * F (V.besselLevi Y r * a)) := by
  have hpk : V.besselLevi Y k = a := V.besselLevi_eq_of_eq_mul_besselLeviSection Y
    (V.besselUnipotentFiltration_le_besselUnipotent Y 2 hu) hk
  have hku : (k : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y k))⁻¹ = u := by
    rw [hpk, hk, mul_inv_cancel_right]
  rw [besselSourceFn_apply, Subgroup.coe_mul,
    V.besselUnipotentChar_mul_mul_inv_besselLeviSection_besselLevi Y ψ hN r (hku ▸ hu), hku,
    map_mul, hpk]
  ac_rfl

/-- For `N ≠ 0`, `𝒲_F` is right invariant under `k = u σ(a)` when `u ∈ U^{≥2}` has `ψ_U(u) = 1` and
`F` is right invariant under `a`. -/
theorem besselSourceFn_mul_eq_of_eq_mul_besselLeviSection (hN : N ≠ 0)
    (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M) {u : adelicUnitaryGroup E s}
    (hu : u ∈ V.besselUnipotentFiltration Y 2) (hψu : V.besselUnipotentChar Y ψ u = 1)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) (hFa : ∀ b, F (b * a) = F b)
    (r k : V.besselGroup Y) (hk : (k : adelicUnitaryGroup E s) = u * V.besselLeviSection Y a) :
    V.besselSourceFn Y ψ F (r * k) = V.besselSourceFn Y ψ F r := by
  rw [V.besselSourceFn_mul_of_eq_mul_besselLeviSection Y ψ hN F hu a r k hk, hψu, one_mul,
    hFa, besselSourceFn_apply]

variable {ψ} in
/-- For a string of odd length and `N ≠ 0`, every equivariant function `W` with `W(σ(a)) = F(a)`
for all `a ∈ U(X)(𝔸)` is `𝒲_F`. -/
theorem IsBesselEquivariant.eq_besselSourceFn [TopologicalSpace M] (hm : Odd m) (hN : N ≠ 0)
    {W : V.besselGroup Y → M} (hW : V.IsBesselEquivariant Y ψ W)
    {F : adelicUnitaryGroup E (1 : X → ℤˣ) → M}
    (hWF : ∀ a, W ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ = F a) :
    W = V.besselSourceFn Y ψ F := by
  funext r
  have hn := V.mul_inv_besselLeviSection_besselLevi_mem_besselUnipotent Y hN r
  have hr : r = ⟨_, V.besselUnipotent_le_besselGroup Y hn⟩ *
      ⟨V.besselLeviSection Y (V.besselLevi Y r),
        V.besselLeviSection_mem_besselGroup Y (V.besselLevi Y r)⟩ :=
    Subtype.ext (inv_mul_cancel_right _ _).symm
  conv_lhs => rw [hr]
  rw [hW.unipotent_mul _ _ ((V.besselUnipotentFiltration_two Y hm).ge hn), hWF,
    besselSourceFn_apply]

/-- For a string of odd length and `N ≠ 0`, `𝒲_F` is equivariant when `ψ` is continuous and trivial
on `E`, and `F` is continuous and left invariant under the rational points of `U(X)`. -/
theorem isBesselEquivariant_besselSourceFn [TopologicalSpace M] [ContinuousMul M] (hm : Odd m)
    (hN : N ≠ 0) (hψc : Continuous ψ) (hψ : ∀ x : E, ψ (algebraMap E 𝔸[E] x) = 1)
    {F : adelicUnitaryGroup E (1 : X → ℤˣ) → M} (hFc : Continuous F)
    (hFΓ : ∀ γ ∈ (standard E X).rationalPoints, ∀ a, F (γ * a) = F a) :
    V.IsBesselEquivariant Y ψ (V.besselSourceFn Y ψ F) := by
  have hn (r : V.besselGroup Y) :
      (r : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹ ∈
        V.besselUnipotentFiltration Y 2 :=
    (V.besselUnipotentFiltration_two Y hm).ge
      (V.mul_inv_besselLeviSection_besselLevi_mem_besselUnipotent Y hN r)
  refine ⟨?_, fun γ r hγ ↦ ?_, fun u r hu ↦ ?_⟩
  · exact ((V.continuous_besselUnipotentChar Y ψ hψc).comp (continuous_subtypeVal.mul
      ((V.continuous_besselLeviSection Y).comp (V.continuous_besselLevi Y)).inv)).mul
      (hFc.comp (V.continuous_besselLevi Y))
  · -- `γ σ(p(γ))⁻¹` is a rational point, so `ψ_U` is trivial on it.
    have hpγ := V.besselLevi_mem_rationalPoints Y hγ
    have hγσ : (γ : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y γ))⁻¹ ∈
        V.rationalPoints := V.besselRationalPoints_le_rationalPoints Y <|
      mul_mem hγ (inv_mem (V.besselLeviSection_mem_besselRationalPoints Y hpγ))
    rw [besselSourceFn_apply, besselSourceFn_apply, Subgroup.coe_mul,
      V.besselUnipotentChar_mul_mul_inv_besselLeviSection_besselLevi Y ψ hN γ (hn r), map_mul,
      hFΓ _ hpγ, V.besselUnipotentChar_eq_one_of_mem_rationalPoints Y ψ hψ hγσ, one_mul]
  · -- `p(u r) = p(r)` since `u ∈ ker p`.
    have hpu : V.besselLevi Y u = 1 := V.besselLevi_eq_one_of_mem_besselUnipotent Y
      (V.besselUnipotentFiltration_le_besselUnipotent Y 2 hu)
    rw [besselSourceFn_apply, besselSourceFn_apply, map_mul, hpu, one_mul, Subgroup.coe_mul,
      mul_assoc, V.besselUnipotentChar_mul Y ψ (by norm_num) hu (hn r), mul_assoc]

/-- For a string of odd length and `N ≠ 0`, the function `𝒲_φ` attached to an algebraic modular form
`φ` on `U(X)`, a linear form `L` on its values and an additive character `ψ` of the adeles,
continuous and trivial on `E`, is equivariant: `F` is here `a ↦ L(ρ(a_∞)⁻¹ φ(a_f))`. -/
theorem isBesselEquivariant_besselSourceFn_adelicFunction {A W : Type*} [CommSemiring A]
    [TopologicalSpace A] [ContinuousMul A] [AddCommMonoid W] [Module A W]
    (ρ : Representation A (infiniteAdelicUnitaryGroup E (1 : X → ℤˣ)) W) (L : W →ₗ[A] A)
    (hL : ∀ w, Continuous fun z ↦ L (ρ z w)) {φ : finiteAdelicUnitaryGroup E X → W}
    (hφ : φ ∈ Representation.coindV (standard E X).finiteRationalEmbedding
      ((standard E X).coefficientRep ρ))
    (hφc : IsLocallyConstant φ) (hm : Odd m) (hN : N ≠ 0) (ψ : AddChar 𝔸[E] A)
    (hψc : Continuous ψ) (hψ : ∀ x : E, ψ (algebraMap E 𝔸[E] x) = 1) :
    V.IsBesselEquivariant Y ψ (V.besselSourceFn Y ψ (Representation.adelicFunction ρ L φ)) :=
  V.isBesselEquivariant_besselSourceFn Y ψ hm hN hψc hψ
    (Representation.continuous_adelicFunction ρ L hL hφc)
    fun _ hγ a ↦ Representation.adelicFunction_rationalPoint_mul ρ L hφ hγ a

/-! ### Linearity in the source function -/

/-- `F ↦ 𝒲_F` as a linear map on the functions on `U(X)(𝔸)` with values in a commutative semiring
`A`: composition with `p`, followed by multiplication by `r ↦ ψ_U(r σ(p(r))⁻¹)`. -/
def besselSourceFnLinear {A : Type*} [CommSemiring A] (ψ : AddChar 𝔸[E] A) :
    (adelicUnitaryGroup E (1 : X → ℤˣ) → A) →ₗ[A] (V.besselGroup Y → A) :=
  LinearMap.mulLeft A (fun r : V.besselGroup Y ↦
      V.besselUnipotentChar Y ψ (r * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹)) ∘ₗ
    LinearMap.funLeft A A (V.besselLevi Y)

/-- The linear map `besselSourceFnLinear` sends `F` to `𝒲_F`. -/
@[simp]
theorem besselSourceFnLinear_apply {A : Type*} [CommSemiring A] (ψ : AddChar 𝔸[E] A)
    (F : adelicUnitaryGroup E (1 : X → ℤˣ) → A) :
    V.besselSourceFnLinear Y ψ F = V.besselSourceFn Y ψ F :=
  (rfl)

end TauCeti.FramedHermitianSpace
