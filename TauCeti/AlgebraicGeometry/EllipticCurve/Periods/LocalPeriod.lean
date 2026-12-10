/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.Algebra.Module.ZLattice.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.ComponentCount
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
-- Proof-only: the real equation at a real place, conjugation of period lattices, the integral form
-- of the real period and the covolume of the lattice of a period pair.
import TauCeti.AlgebraicGeometry.EllipticCurve.InfinitePlace
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Conjugation
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Integral
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# The local period of an elliptic curve at an infinite place

Let `W` be an elliptic curve over a field `K` and `v` an infinite place of `K`, with chosen
complex embedding `σ_v = v.embedding`. The **local period** `Ω_v(W)` is read off the period lattice
`Λ_v` of the complex equation `W.map σ_v`, the lattice of periods of the invariant differential
`ω = dx / (2y + a₁x + a₃)`:

* at a real place, `Ω_v(W) = n · x₀`, where `n` is the number of real components of the real
  equation `W.map (v.embedding_of_isReal hv)` (`2` if its discriminant is positive, `1` otherwise)
  and `x₀` is the least positive real element of `Λ_v`;
* at a complex place, `Ω_v(W) = 2 · covol(Λ_v)`, twice the Lebesgue covolume of `Λ_v` in `ℂ = ℝ²`.

At a real place this is the real period `2 ∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)` of the real equation
(`WeierstrassCurve.localPeriod_eq_realPeriod`), that is `∫_{E_v(ℝ)} |ω|`; over `ℚ` it is the real
period of `W` over `ℝ` (`WeierstrassCurve.localPeriod_eq_realPeriod_baseChange`). At a complex
place `2 · covol(Λ_v) = |∫_{E_v(ℂ)} ω ∧ conj ω|`; it is computed from any complex embedding inducing
`v` (`WeierstrassCurve.localPeriod_mk_of_isComplex`), since the two such embeddings give conjugate
equations whose period lattices are conjugate and so have the same covolume
(`WeierstrassCurve.covolume_periodLattice_map_eq_of_mk_eq`).

The local period depends on the equation, not only on the curve: a change of variables
`C = (u, r, s, t)` turns `ω` into `u ω` and multiplies `Ω_v` by `v(u) = |σ_v(u)|` at a real place
and by `v(u)²` at a complex place (`WeierstrassCurve.localPeriod_variableChange`). Over a number
field the product of these factors over all infinite places is `|N_{K/ℚ}(u)|`, so the product of
the local periods transforms by the norm of `u`
(`WeierstrassCurve.prod_localPeriod_variableChange`), although a unit `u` with `v(u) ≠ 1` changes
individual local periods. This product formula is what makes the global period
`|N_{K/ℚ}(Δ) / N(𝔇)|^{1/12} ∏_v Ω_v` of the Birch–Swinnerton-Dyer formula independent of the
equation.

## Main definitions

* `WeierstrassCurve.localPeriod W v`: the local period of `W` at the infinite place `v`.

## Main results

* `WeierstrassCurve.localPeriod_of_isReal`, `WeierstrassCurve.localPeriod_of_isComplex`: the
  local period at a real and at a complex place.
* `WeierstrassCurve.localPeriod_pos`: the local period is positive.
* `WeierstrassCurve.localPeriod_eq_realPeriod`: at a real place, the local period is the real
  period `2 ∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)` of the real equation.
* `WeierstrassCurve.localPeriod_mk_of_isComplex`: at a complex place, the local period is
  `2 covol Λ(W.map φ)` for every complex embedding `φ` inducing the place.
* `WeierstrassCurve.localPeriod_eq_two_mul_abs_im`: at a complex place, the local period is
  `2 |Im(conj ω₁ · ω₂)|` for any `ℤ`-basis `ω₁, ω₂` of `Λ_v`.
* `WeierstrassCurve.localPeriod_variableChange`: `Ω_v(C • W) = v(u) ^ mult(v) · Ω_v(W)`.
* `WeierstrassCurve.prod_localPeriod_variableChange`: over a number field,
  `∏_v Ω_v(C • W) = |N_{K/ℚ}(u)| ∏_v Ω_v(W)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Appendix C, §16.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997: the real period and the covolume of the period lattice.
-/

public section

open NumberField InfinitePlace Complex
open scoped ComplexConjugate

namespace WeierstrassCurve

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-! ### Embedding independence of the covolume -/

/-- **The covolume of the period lattice depends only on the infinite place**: two complex
embeddings inducing the same infinite place give period lattices with the same covolume. -/
theorem covolume_periodLattice_map_eq_of_mk_eq {φ ψ : K →+* ℂ}
    (h : InfinitePlace.mk φ = InfinitePlace.mk ψ) :
    ZLattice.covolume (W.map φ).periodLattice = ZLattice.covolume (W.map ψ).periodLattice := by
  rcases mk_eq_iff.mp h with rfl | rfl
  · rfl
  -- The conjugate embedding gives the conjugate equation.
  have hconj : (W.map φ).map (starRingEnd ℂ) = W.map (ComplexEmbedding.conjugate φ) := by
    rw [map_map]
    exact congrArg W.map (RingHom.ext fun x ↦ (ComplexEmbedding.conjugate_coe_eq φ x).symm)
  rw [← covolume_periodLattice_map_conj (E := W.map φ)]
  -- The instance arguments of `ZLattice.covolume` and `periodLattice` are propositions, so the two
  -- sides agree by `hconj`.
  congr 2

/-! ### The local period -/

variable (v : InfinitePlace K)

open scoped Classical in
/-- The **local period** of an elliptic curve `W` at an infinite place `v`, read off the period
lattice `Λ_v` of `W.map v.embedding`:

* at a real place it is `n · x₀`, where `n = (W.map (v.embedding_of_isReal hv)).realComponentCount`
  is the number of real components and `x₀` is the least positive real element of `Λ_v`; it is the
  real period `∫_{E_v(ℝ)} |ω|` (`WeierstrassCurve.localPeriod_eq_realPeriod`);
* at a complex place it is `2 · covol(Λ_v)`, which is `|∫_{E_v(ℂ)} ω ∧ conj ω|`.

It scales under a change of variables (`WeierstrassCurve.localPeriod_variableChange`), so it is an
invariant of the equation and not of the curve. -/
noncomputable def localPeriod : ℝ :=
  if hv : v.IsReal then
    (W.map (v.embedding_of_isReal hv)).realComponentCount *
      (W.map v.embedding).periodLattice.leastPositiveRealPeriod
  else 2 * ZLattice.covolume (W.map v.embedding).periodLattice

variable {W v}

/-- At a real place, the local period is the number of real components times the least positive
real period of the period lattice. -/
theorem localPeriod_of_isReal (hv : v.IsReal) :
    W.localPeriod v = (W.map (v.embedding_of_isReal hv)).realComponentCount *
      (W.map v.embedding).periodLattice.leastPositiveRealPeriod := by
  simp [localPeriod, hv]

/-- At a complex place, the local period is twice the covolume of the period lattice. -/
theorem localPeriod_of_isComplex (hv : v.IsComplex) :
    W.localPeriod v = 2 * ZLattice.covolume (W.map v.embedding).periodLattice := by
  simp [localPeriod, not_isReal_iff_isComplex.mpr hv]

/-- **The local period at a real place is the real period** `2 ∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)` of
the real equation `W.map (v.embedding_of_isReal hv)`. -/
theorem localPeriod_eq_realPeriod (hv : v.IsReal) :
    W.localPeriod v = (W.map (v.embedding_of_isReal hv)).realPeriod := by
  rw [realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod, localPeriod_of_isReal hv]
  congr 3
  exact map_embedding_of_isReal W hv

/-- **The local period is positive.** -/
theorem localPeriod_pos : 0 < W.localPeriod v := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [localPeriod_eq_realPeriod hv]
    exact realPeriod_pos _
  · rw [localPeriod_of_isComplex hv]
    exact mul_pos two_pos (ZLattice.covolume_pos (W.map v.embedding).periodLattice)

/-- **The local period at a complex place does not depend on the representing embedding**: it is
twice the covolume of the period lattice of `W.map φ` for every complex embedding `φ` inducing the
place. -/
theorem localPeriod_mk_of_isComplex {φ : K →+* ℂ} (hφ : (InfinitePlace.mk φ).IsComplex) :
    W.localPeriod (InfinitePlace.mk φ) = 2 * ZLattice.covolume (W.map φ).periodLattice := by
  rw [localPeriod_of_isComplex hφ, covolume_periodLattice_map_eq_of_mk_eq W (mk_embedding _)]

/-- **The local period at a complex place from a basis**: if `ω₁, ω₂` is a `ℤ`-basis of the period
lattice of `W.map v.embedding`, the local period is `2 |Im(conj ω₁ · ω₂)|`. -/
theorem localPeriod_eq_two_mul_abs_im (hv : v.IsComplex) {L : PeriodPair}
    (hL : L.lattice = (W.map v.embedding).periodLattice) :
    W.localPeriod v = 2 * |(conj L.ω₁ * L.ω₂).im| := by
  rw [localPeriod_of_isComplex hv, ← L.covolume_lattice]
  congr 2
  exact hL.symm

/-- **The local period of an equation over `ℚ` is its real period over `ℝ`.** -/
theorem localPeriod_eq_realPeriod_baseChange {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (v : InfinitePlace ℚ) : W.localPeriod v = (W.baseChange ℝ).realPeriod := by
  rw [localPeriod_eq_realPeriod (Subsingleton.elim Rat.infinitePlace v ▸ Rat.isReal_infinitePlace)]
  congr 2
  exact Subsingleton.elim _ _

/-! ### Changes of variables -/

/-- **The scaling law of the local period**: a change of variables `C = (u, r, s, t)` multiplies
the local period at `v` by `v(u)` at a real place and by `v(u)²` at a complex place, that is, by
`v(u) ^ mult(v)`. -/
@[simp]
theorem localPeriod_variableChange (C : VariableChange K) :
    (C • W).localPeriod v = v C.u ^ v.mult * W.localPeriod v := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [localPeriod_eq_realPeriod hv, localPeriod_eq_realPeriod hv, hv.mult_eq_one, pow_one,
      ← map_variableChange, realPeriod_variableChange, VariableChange.map_u, Units.coe_map,
      MonoidHom.coe_ofClass, ← Real.norm_eq_abs, norm_embedding_of_isReal]
  · have h := covolume_variableChange_periodLattice (E := W.map v.embedding)
      (C.map v.embedding)
    simp only [map_variableChange, VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass,
      norm_embedding_eq] at h
    rw [localPeriod_of_isComplex hv, localPeriod_of_isComplex hv, hv.mult_eq_two, h]
    ring

/-- **The scaling law at a real place**: a change of variables `C = (u, r, s, t)` multiplies the
local period at a real place `v` by `|σ_v(u)|`. -/
theorem localPeriod_variableChange_of_isReal (hv : v.IsReal) (C : VariableChange K) :
    (C • W).localPeriod v = |v.embedding_of_isReal hv C.u| * W.localPeriod v := by
  rw [localPeriod_variableChange, hv.mult_eq_one, pow_one, ← Real.norm_eq_abs,
    norm_embedding_of_isReal]

/-- **The scaling law at a complex place**: a change of variables `C = (u, r, s, t)` multiplies
the local period at a complex place `v` by `‖σ_v(u)‖²`. -/
theorem localPeriod_variableChange_of_isComplex (hv : v.IsComplex) (C : VariableChange K) :
    (C • W).localPeriod v = ‖v.embedding C.u‖ ^ 2 * W.localPeriod v := by
  rw [localPeriod_variableChange, hv.mult_eq_two, norm_embedding_eq]

variable (W) in
/-- **The product of the local periods under a change of variables**: over a number field, a
change of variables `C = (u, r, s, t)` multiplies the product of the local periods over all
infinite places by `|N_{K/ℚ}(u)|`. -/
theorem prod_localPeriod_variableChange [NumberField K] (C : VariableChange K) :
    ∏ v, (C • W).localPeriod v = |(Algebra.norm ℚ (C.u : K) : ℝ)| * ∏ v, W.localPeriod v := by
  simp_rw [localPeriod_variableChange, Finset.prod_mul_distrib, prod_eq_abs_norm, Rat.cast_abs]

end WeierstrassCurve
