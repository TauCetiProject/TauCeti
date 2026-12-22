/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.AlgebraicGeometry.EllipticCurve.InfinitePlace
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Integral
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Conjugation
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Local periods of an elliptic curve at the infinite places

Let `W` be an elliptic Weierstrass equation over a field `K` and `v` an infinite place of `K`,
with `Λ_v` the period lattice of the complex equation `W.map v.embedding`. The **local period**
`WeierstrassCurve.localPeriod W v` is

* at a real place, the number of real components of the real equation `W_v` times the least
  positive real period of `Λ_v`; this is the real period `2 ∫ dx / √Ψ₂Sq(x)` of `W_v`
  (`WeierstrassCurve.localPeriod_eq_realPeriod`, through
  `WeierstrassCurve.realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod`);
* at a complex place, twice the covolume of `Λ_v`; classically this is `|∫ ω ∧ conj ω|` over
  `ℂ / Λ_v`, an identification not made here. It does not depend on which of the two conjugate
  embeddings represents `v`
  (`WeierstrassCurve.localPeriod_mk_of_isComplex`, through
  `WeierstrassCurve.covolume_periodLattice_map_eq_of_mk_eq`).

Over `ℚ` the local period at the unique infinite place is the real period of the equation over
`ℝ` (`WeierstrassCurve.localPeriod_rat`); for a global minimal equation this real period is the
real period `WeierstrassCurve.minimalRealPeriod` of the curve
(`WeierstrassCurve.IsGlobalMinimal.minimalRealPeriod_eq`).

A change of variables with scaling factor `u` multiplies the local period at `v` by `|σ_v u|` at a
real place (`WeierstrassCurve.realPeriod_variableChange`) and by `|σ_v u|²` at a complex place
(`WeierstrassCurve.covolume_periodLattice_map_variableChange`), that is by `v(u) ^ mult v`. The
individual local periods therefore depend on the equation, but over a number field their product
scales by the absolute norm `|N_{K/ℚ} u|` (`WeierstrassCurve.prod_localPeriod_smul`, from Mathlib's
product formula `NumberField.InfinitePlace.prod_eq_abs_norm`). This is what makes the global
period, which corrects the product by the minimal discriminant, independent of the equation.

Under a field embedding `f : K →+* L`, a place `w` of `L` restricts to the place `w.comap f` of
`K`. When `w` and its restriction are both real, or both complex, the local period of `W.map f` at
`w` is that of `W` at `w.comap f`; when `w` is a complex place over a real one, it is twice the
covolume of the real place's lattice, not the local period there.

## Main definitions

* `WeierstrassCurve.localPeriod`: the local period of `W` at an infinite place.

## Main results

* `WeierstrassCurve.localPeriod_eq_realPeriod`, `WeierstrassCurve.localPeriod_of_isComplex`: the
  local period at a real and at a complex place.
* `WeierstrassCurve.localPeriod_eq_two_mul_im_of_lattice_eq_of_im_div_pos`: at a complex place it
  is `2 Im (conj ω₁ * ω₂)` for a positively oriented basis of the period lattice.
* `WeierstrassCurve.localPeriod_eq_two_mul_abs_im`: for any basis it is `2 |Im (conj ω₁ * ω₂)|`.
* `WeierstrassCurve.covolume_periodLattice_map_eq_of_mk_eq`: the covolume of the period lattice
  depends only on the infinite place, not on the embedding representing it.
* `WeierstrassCurve.localPeriod_pos`: local periods are positive.
* `WeierstrassCurve.localPeriod_smul`: a change of variables multiplies the local period at `v` by
  `v(u) ^ mult v`.
* `WeierstrassCurve.prod_localPeriod_smul`: over a number field the product of the local periods
  scales by `|N_{K/ℚ} u|`.
* `WeierstrassCurve.localPeriod_map_of_isReal`,
  `WeierstrassCurve.localPeriod_map_of_isComplex_comap`,
  `WeierstrassCurve.localPeriod_map_of_isComplex_of_isReal_comap`: local periods under base change.

## References

* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997: the real period of a curve over `ℚ` as the number of real components times the least
  positive real period.
* The LMFDB Collaboration, *The L-functions and modular forms database*, https://www.lmfdb.org:
  the real and complex periods of an elliptic curve over a number field, with the factor `2` at
  complex places.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
-/

public section

open NumberField
open scoped ComplexConjugate

namespace WeierstrassCurve

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- **The covolume of the period lattice depends only on the infinite place**: two complex
embeddings inducing the same infinite place give period lattices with the same covolume. -/
theorem covolume_periodLattice_map_eq_of_mk_eq {φ ψ : K →+* ℂ}
    (h : InfinitePlace.mk φ = InfinitePlace.mk ψ) :
    ZLattice.covolume (W.map φ).periodLattice = ZLattice.covolume (W.map ψ).periodLattice := by
  rcases InfinitePlace.mk_eq_iff.mp h with rfl | rfl
  · rfl
  -- The conjugate embedding gives the conjugate equation, whose lattice has the same covolume.
  have hconj : W.map (ComplexEmbedding.conjugate φ) = (W.map φ).map (starRingEnd ℂ) := by
    rw [map_map, ComplexEmbedding.conjugate, RingHom.star_def]
  rw [← covolume_periodLattice_map_conj (E := W.map φ)]
  simp only [hconj]

open scoped Classical in
/-- The **local period** of an elliptic equation `W` at an infinite place `v`: the number of real
components times the least positive real period of the period lattice when `v` is real, and twice
the covolume of the period lattice when `v` is complex. -/
noncomputable def localPeriod (v : InfinitePlace K) : ℝ :=
  if hv : v.IsReal then
    (W.map (v.embedding_of_isReal hv)).realComponentCount *
      (W.map v.embedding).periodLattice.leastPositiveRealPeriod
  else 2 * ZLattice.covolume (W.map v.embedding).periodLattice

open scoped Classical in
/-- The defining case split of the local period. -/
theorem localPeriod_def (v : InfinitePlace K) :
    W.localPeriod v =
      if hv : v.IsReal then
        (W.map (v.embedding_of_isReal hv)).realComponentCount *
          (W.map v.embedding).periodLattice.leastPositiveRealPeriod
      else 2 * ZLattice.covolume (W.map v.embedding).periodLattice := by
  rw [localPeriod]

/-- At a real place the local period is the number of real components times the least positive
real period of the period lattice. -/
theorem localPeriod_of_isReal {v : InfinitePlace K} (hv : v.IsReal) :
    W.localPeriod v = (W.map (v.embedding_of_isReal hv)).realComponentCount *
      (W.map v.embedding).periodLattice.leastPositiveRealPeriod := by
  rw [localPeriod_def, dite_eq_left hv]

/-- At a complex place the local period is twice the covolume of the period lattice. -/
@[simp]
theorem localPeriod_of_isComplex {v : InfinitePlace K} (hv : v.IsComplex) :
    W.localPeriod v = 2 * ZLattice.covolume (W.map v.embedding).periodLattice := by
  rw [localPeriod_def, dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hv)]

/-- At a real place the local period is the real period `2 ∫ dx / √Ψ₂Sq(x)` of the real
equation. -/
@[simp]
theorem localPeriod_eq_realPeriod {v : InfinitePlace K} (hv : v.IsReal) :
    W.localPeriod v = (W.map (v.embedding_of_isReal hv)).realPeriod := by
  rw [W.localPeriod_of_isReal hv, realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod]
  simp only [W.map_embedding_of_isReal hv]

/-- At a complex place either of the two conjugate embeddings representing it computes the local
period. -/
theorem localPeriod_mk_of_isComplex {σ : K →+* ℂ} (hσ : (InfinitePlace.mk σ).IsComplex) :
    W.localPeriod (InfinitePlace.mk σ) = 2 * ZLattice.covolume (W.map σ).periodLattice := by
  rw [W.localPeriod_of_isComplex hσ,
    W.covolume_periodLattice_map_eq_of_mk_eq (InfinitePlace.mk_embedding _)]

/-- At a complex place the local period is `2 Im (conj ω₁ * ω₂)` for a positively oriented basis
`ω₁, ω₂` (that is, `0 < Im (ω₂ / ω₁)`) of the period lattice at the chosen embedding. -/
theorem localPeriod_eq_two_mul_im_of_lattice_eq_of_im_div_pos {v : InfinitePlace K}
    (hv : v.IsComplex) {L : PeriodPair} (hL : (W.map v.embedding).periodLattice = L.lattice)
    (h : 0 < (L.ω₂ / L.ω₁).im) :
    W.localPeriod v = 2 * (conj L.ω₁ * L.ω₂).im := by
  rw [W.localPeriod_of_isComplex hv, hL, L.covolume_lattice_of_im_div_pos h]

/-- At a complex place the local period is `2 |Im (conj ω₁ * ω₂)|` for any basis `ω₁, ω₂` of the
period lattice at the chosen embedding, whatever its orientation. -/
theorem localPeriod_eq_two_mul_abs_im {v : InfinitePlace K} (hv : v.IsComplex) {L : PeriodPair}
    (hL : (W.map v.embedding).periodLattice = L.lattice) :
    W.localPeriod v = 2 * |(conj L.ω₁ * L.ω₂).im| := by
  rw [W.localPeriod_of_isComplex hv, hL, L.covolume_lattice]

/-- The local period of an elliptic equation is positive at every infinite place. -/
theorem localPeriod_pos (v : InfinitePlace K) : 0 < W.localPeriod v := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [W.localPeriod_eq_realPeriod hv]
    exact realPeriod_pos _
  · rw [W.localPeriod_of_isComplex hv]
    exact mul_pos two_pos (ZLattice.covolume_pos (W.map v.embedding).periodLattice)

/-- Over `ℚ` the local period at the infinite place is the real period of the equation over
`ℝ`. -/
@[simp]
theorem localPeriod_rat (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : InfinitePlace ℚ) :
    W.localPeriod v = (W.baseChange ℝ).realPeriod := by
  have hv : v.IsReal := IsTotallyReal.isReal v
  rw [W.localPeriod_eq_realPeriod hv, baseChange,
    Subsingleton.elim (v.embedding_of_isReal hv) (algebraMap ℚ ℝ)]

/-! ### Changes of variables -/

/-- At a real place a change of variables with scaling factor `u` multiplies the local period by
`|σ_v u|`, for the real embedding `σ_v`. -/
theorem localPeriod_smul_of_isReal (C : VariableChange K) {v : InfinitePlace K}
    (hv : v.IsReal) :
    (C • W).localPeriod v = |v.embedding_of_isReal hv C.u| * W.localPeriod v := by
  rw [localPeriod_eq_realPeriod _ hv, W.localPeriod_eq_realPeriod hv, ← map_variableChange,
    realPeriod_variableChange, VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass]

/-- At a complex place a change of variables with scaling factor `u` multiplies the local period
by `‖σ_v u‖²`, for the embedding `σ_v` of the place. -/
theorem localPeriod_smul_of_isComplex (C : VariableChange K) {v : InfinitePlace K}
    (hv : v.IsComplex) :
    (C • W).localPeriod v = ‖v.embedding C.u‖ ^ 2 * W.localPeriod v := by
  rw [localPeriod_of_isComplex _ hv, W.localPeriod_of_isComplex hv,
    covolume_periodLattice_map_variableChange, mul_left_comm]

/-- A change of variables with scaling factor `u` multiplies the local period at `v` by
`v(u) ^ mult v`: by `|σ_v u|` at a real place and by `|σ_v u|²` at a complex one. -/
theorem localPeriod_smul (C : VariableChange K) (v : InfinitePlace K) :
    (C • W).localPeriod v = v (C.u : K) ^ v.mult * W.localPeriod v := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [W.localPeriod_smul_of_isReal C hv, hv.mult_eq_one, pow_one,
      ← v.norm_embedding_of_isReal hv, Real.norm_eq_abs]
  · rw [W.localPeriod_smul_of_isComplex C hv, hv.mult_eq_two, v.norm_embedding_eq]

/-- **The product of the local periods under a change of variables**: over a number field, a
change of variables with scaling factor `u` multiplies the product of the local periods over all
infinite places by the absolute norm `|N_{K/ℚ} u|`. The individual local periods are not
invariant even when `u` is a unit of `𝓞 K` (so that `|N_{K/ℚ} u| = 1`); only the product transforms
by the norm. -/
theorem prod_localPeriod_smul [NumberField K] (C : VariableChange K) :
    ∏ v : InfinitePlace K, (C • W).localPeriod v =
      |(Algebra.norm ℚ (C.u : K) : ℝ)| * ∏ v : InfinitePlace K, W.localPeriod v := by
  simp_rw [W.localPeriod_smul C, Finset.prod_mul_distrib, InfinitePlace.prod_eq_abs_norm,
    Rat.cast_abs]

/-! ### Base change -/

variable {L : Type*} [Field L] (f : K →+* L)

/-- **Base change at a real place**: if `w` is a real place of `L`, the local period of `W.map f`
at `w` is the local period of `W` at the restricted place `w.comap f`. -/
theorem localPeriod_map_of_isReal {w : InfinitePlace L} (hw : w.IsReal) :
    (W.map f).localPeriod w = W.localPeriod (w.comap f) := by
  rw [localPeriod_eq_realPeriod _ hw, W.localPeriod_eq_realPeriod (hw.comap f), map_map,
    InfinitePlace.embedding_of_isReal_comap]

/-- **Base change at a complex place over a complex place**: if the restriction `w.comap f` of a
place `w` of `L` is complex, the local period of `W.map f` at `w` is the local period of `W` at
`w.comap f`. -/
theorem localPeriod_map_of_isComplex_comap {w : InfinitePlace L} (hw : (w.comap f).IsComplex) :
    (W.map f).localPeriod w = W.localPeriod (w.comap f) := by
  have hmk : w.comap f = InfinitePlace.mk (w.embedding.comp f) := by
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  rw [localPeriod_of_isComplex _ (hw.of_comap f), hmk,
    W.localPeriod_mk_of_isComplex (hmk ▸ hw)]
  simp only [map_map]

/-- **Base change at a complex place over a real place**: if `w` is a complex place of `L` whose
restriction `w.comap f` is real, the local period of `W.map f` at `w` is twice the covolume of the
period lattice at the real place, not the local period of `W` there. -/
theorem localPeriod_map_of_isComplex_of_isReal_comap {w : InfinitePlace L} (hw : w.IsComplex)
    (hwf : (w.comap f).IsReal) :
    (W.map f).localPeriod w =
      2 * ZLattice.covolume (W.map (w.comap f).embedding).periodLattice := by
  rw [localPeriod_of_isComplex _ hw, InfinitePlace.comap_embedding_of_isReal f hwf]
  simp only [map_map]

end WeierstrassCurve
