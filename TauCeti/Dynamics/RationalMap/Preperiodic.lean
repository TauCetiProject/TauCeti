/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.AbsoluteCanonicalHeight
import TauCeti.Data.Fin.VecNotation
import TauCeti.NumberTheory.Height.Northcott

/-!
# Preperiodic points of rational maps and canonical heights

Let `f` be a rational self-map of `ℙ¹` of degree at least two. Its preperiodic points are the points
of canonical height zero:

`h_f P = 0 ↔ P is preperiodic for f`.

The canonical height vanishes at every preperiodic point because it is multiplied by `deg f` along
`f`. Conversely, along the orbit of a point of canonical height zero the Weil height is bounded. If
`P` and `f` are defined over a number field, then so is the whole orbit of `P`, which is therefore
finite by Northcott's theorem.

The statement is proved for the relative canonical height over any field whose height has the
Northcott property, and for the absolute canonical height over any field algebraic over `ℚ`. The
latter field need not have the Northcott property itself: an algebraic closure of `ℚ` does not.

Preperiodic points have bounded height, so Northcott's theorem also bounds their number: a map over
a number field has finitely many preperiodic points in `ℙ¹(K)`, and over an algebraic closure of
`ℚ` there are finitely many of each degree.

## Main results

* `TauCeti.RationalMap.canonicalHeight_eq_zero_iff`: over a field algebraic over `ℚ`, `h_f P = 0`
  if and only if `P` is preperiodic.
* `TauCeti.RationalMap.relCanonicalHeight_eq_zero_iff`: the same for the relative canonical height,
  over a field with the Northcott property.
* `TauCeti.RationalMap.exists_normalizedHeight_le_of_isPreperiodicPt`: preperiodic points have
  bounded normalized height, over any generalized global field.
* `TauCeti.RationalMap.finite_preperiodicPts`: over a field with the Northcott property, such as a
  number field, `f` has finitely many preperiodic points in `ℙ¹(K)`.
* `TauCeti.RationalMap.finite_setOf_isPreperiodicPt`: over a field algebraic over `ℚ`, `f` has
  finitely many preperiodic points of bounded degree;
  `TauCeti.RationalMap.finite_setOf_isPreperiodicPt_mk_one` is the case of the points `[x : 1]`.

## References

* J. H. Silverman, *The Arithmetic of Dynamical Systems* (2007), §3.4, Theorem 3.22.
* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §5.1,
  Theorem 15, and §5.2, Theorem 17.
* G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*, Compositio
  Math. 89 (1993), Corollary 1.1.1.
* D. G. Northcott, *Periodic points on an algebraic variety*, Ann. of Math. 51 (1950).
-/

public section

open Function Height
open scoped LinearAlgebra.Projectivization

namespace TauCeti.RationalMap

section Relative

variable {K : Type*} [Field K] [AdmissibleAbsValues K] [Northcott (mulHeight₁ (K := K))]
  {f : RationalMap K}

/-- **The relative canonical height vanishes exactly at the preperiodic points**, for a rational map
of degree at least two over a field with the Northcott property, such as a number field. -/
theorem relCanonicalHeight_eq_zero_iff (hf : 2 ≤ f.degree) {P : ℙ K (Fin 2 → K)} :
    f.relCanonicalHeight P = 0 ↔ IsPreperiodicPt (toEnd f) P := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_logHeight_toEnd_sub_le
  rw [relCanonicalHeight_eq_tateLimit]
  exact tateLimit_eq_zero_iff_isPreperiodicPt (Nat.one_lt_cast.mpr hf) hC

/-- **Northcott's theorem on preperiodic points**: a rational map of degree at least two over a
field with the Northcott property, such as a number field `K`, has only finitely many preperiodic
points in `ℙ¹(K)`. -/
theorem finite_preperiodicPts (hf : 2 ≤ f.degree) : (preperiodicPts (toEnd f)).Finite := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_logHeight_toEnd_sub_le
  exact (Northcott.finite_le (h := Projectivization.logHeight (K := K) (ι := Fin 2)) _).subset
    fun _ hP ↦ le_div_sub_one_of_isPreperiodicPt (Nat.one_lt_cast.mpr hf) hC
      (mem_preperiodicPts.mp hP)

end Relative

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {f : RationalMap F}

/-- **The canonical height vanishes exactly at the preperiodic points**: for a rational map `f` of
degree at least two over a field `F` algebraic over `ℚ`, such as an algebraic closure of `ℚ`, and
`P ∈ ℙ¹(F)`, `h_f P = 0` if and only if `P` is preperiodic for `f`. -/
theorem canonicalHeight_eq_zero_iff (hf : 2 ≤ f.degree) {P : ℙ F (Fin 2 → F)} :
    f.canonicalHeight P = 0 ↔ IsPreperiodicPt (toEnd f) P := by
  -- Descend `f` to a number field `E`, and `P` to a number field `L` containing `E`.
  obtain ⟨E, _, g, rfl⟩ := exists_finiteDimensional_map_eq (K := ℚ) f
  have : NumberField E := {}
  obtain ⟨L, _, Q, rfl⟩ := P.exists_finiteDimensional_mapProjective_eq (K := E)
  have : NumberField L := { to_finiteDimensional := Module.Finite.trans E L }
  -- The inclusion of `E` is by definition the algebra map of `F` over `E`.
  have hE : E.subtype = algebraMap E F := rfl
  have hg : map E.subtype g = map (algebraMap L F) (map (algebraMap E L) g) := by
    rw [map_map, hE, IsScalarTower.algebraMap_eq E L F]
  rw [hg, degree_map] at hf
  rw [hg, canonicalHeight_map_mapProjective, isPreperiodicPt_map_mapProjective_iff,
    canonicalHeight_eq_relCanonicalHeight_div, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), relCanonicalHeight_eq_zero_iff hf]

/-- The canonical height is positive exactly at the wandering points, those that are not
preperiodic. -/
theorem canonicalHeight_pos_iff (hf : 2 ≤ f.degree) {P : ℙ F (Fin 2 → F)} :
    0 < f.canonicalHeight P ↔ ¬IsPreperiodicPt (toEnd f) P := by
  rw [← canonicalHeight_eq_zero_iff hf, (f.canonicalHeight_nonneg P).lt_iff_ne']

/-- **Preperiodic points have bounded height**: for a rational map `f` of degree at least two over
an algebraic extension `Ω` of a generalized global field `K`, the normalized heights over `K` of all
preperiodic points of `f` in `ℙ¹(Ω)` are bounded by one constant. For `K = ℚ` these are the absolute
logarithmic heights. -/
theorem exists_normalizedHeight_le_of_isPreperiodicPt (K : Type*) [Field K]
    [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    {f : RationalMap Ω} (hf : 2 ≤ f.degree) :
    ∃ C : ℝ, ∀ P : ℙ Ω (Fin 2 → Ω), IsPreperiodicPt (toEnd f) P → P.normalizedHeight K ≤ C := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_normalizedHeight_toEnd_sub_le K
  exact ⟨_, fun P hP ↦ le_div_sub_one_of_isPreperiodicPt (Nat.one_lt_cast.mpr hf) hC hP⟩

/-- **Preperiodic points of bounded degree are finite in number**: for a rational map `f` of degree
at least two over a field `F` algebraic over `ℚ` and every `D`, there are only finitely many
preperiodic points of `f` in `ℙ¹(F)` of degree at most `D`. A point has degree at most `D` when it
has a representative whose coordinates generate a field of degree at most `D` over `ℚ`. -/
theorem finite_setOf_isPreperiodicPt (hf : 2 ≤ f.degree) (D : ℕ) :
    {P : ℙ F (Fin 2 → F) | (∃ (x : Fin 2 → F) (hx : x ≠ 0), Projectivization.mk F x hx = P ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ D) ∧
      IsPreperiodicPt (toEnd f) P}.Finite := by
  obtain ⟨C, hC⟩ := exists_normalizedHeight_le_of_isPreperiodicPt ℚ hf
  refine (finite_setOf_absoluteProjectiveTupleHeight_le D (Real.exp C)).subset ?_
  rintro _ ⟨⟨x, hx, rfl, hD⟩, hP⟩
  refine ⟨x, hx, rfl, fun i ↦ Algebra.IsAlgebraic.isAlgebraic (x i), hD, Real.le_exp_of_log_le ?_⟩
  rw [← GeneralizedGlobalField.normalizedHeight_rat_eq_log_absoluteProjectiveTupleHeight,
    ← Projectivization.normalizedHeight_mk ℚ hx]
  exact hC _ hP

/-- For a rational map `f` of degree at least two over a field `F` algebraic over `ℚ` and every `D`,
there are only finitely many `x ∈ F` of degree at most `D` over `ℚ` such that `[x : 1]` is
preperiodic for `f`. This is `TauCeti.RationalMap.finite_setOf_isPreperiodicPt` at the finite
points of `ℙ¹(F)`. -/
theorem finite_setOf_isPreperiodicPt_mk_one (hf : 2 ≤ f.degree) (D : ℕ) :
    {x : F | (minpoly ℚ x).natDegree ≤ D ∧
      IsPreperiodicPt (toEnd f) (Projectivization.mk F ![x, 1] (by simp))}.Finite := by
  have hinj : Injective fun x : F ↦ Projectivization.mk F ![x, 1] (by simp) := fun x y h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ..).mp h
    exact (eq_of_smul_vecCons_one_eq hc).symm
  refine ((finite_setOf_isPreperiodicPt hf D).preimage hinj.injOn).subset fun x hx ↦
    ⟨⟨_, _, rfl, ?_⟩, hx.2⟩
  -- The coordinates of `(x, 1)` generate `ℚ(x)`, whose degree is that of `x`.
  have hrange : IntermediateField.adjoin ℚ (Set.range ![x, 1]) =
      IntermediateField.adjoin ℚ {x} := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin.mono _ _ _ (by simp))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact IntermediateField.mem_adjoin_simple_self ℚ x
    · exact one_mem _
  rw [hrange, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
  exact hx.1

end TauCeti.RationalMap
