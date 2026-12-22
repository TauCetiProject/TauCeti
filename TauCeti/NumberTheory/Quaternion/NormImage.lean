/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Units
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.Quaternion.Definite
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.NumberTheory.LocalField.QuadraticForm.Representation
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The image of the reduced norm of a quaternion algebra over a number field

Let `F` be a number field and `a, b ∈ Fˣ`. This file determines which elements of `Fˣ` are reduced
norms of units of the quaternion algebra `ℍ[F,a,b]`, and does the same over each completion of `F`.

The reduced norm is the norm form `QuaternionAlgebra.normForm`, and its image on units is the range
of `Units.map (QuaternionAlgebra.normFormMonoidHom a 0 b)`. At a finite place and at a complex place
every nonzero element is a norm. At a real place every nonzero element is a norm when the algebra is
unramified, and exactly the positive ones are norms when it is ramified. By the theorem of
Hasse, Schilling and Maass, an element of `Fˣ` is a norm if and only if it is positive at every real
place at which the algebra is ramified.

The norm form is a nondegenerate quadratic form in four variables, so over a nonarchimedean local
field it represents every nonzero element. The Hasse–Minkowski theorem for the representation of a
scalar then leaves only the conditions at the real places.

## Main results

* `TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff_forall_isRamifiedAtReal`:
  `c ∈ Fˣ` is the norm of a unit of `ℍ[F,a,b]` if and only if it is positive at every real place at
  which `ℍ[F,a,b]` is ramified.
* `TauCeti.QuaternionNorms.nrd_image`: the same in terms of the real embeddings of `F` and the signs
  of `a` and `b`.
* `TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_atFinitePlace_eq_top`,
  `TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_atRealPlace_eq_top`,
  `TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_atRealPlace_eq_posSubgroup`: the
  image at a finite place, at an unramified real place and at a ramified real place.
* `TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_eq_top_of_isAlgClosed`: the image
  over an algebraically closed field, which covers the complex places.

## References

* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic Groups and Number Theory*, Volume 1, second
  edition, Cambridge University Press (2023), Theorem 1.34.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 63:18 and 66:3.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

section Local

/-- Over an algebraically closed field every nonzero element is the norm of a unit of a quaternion
algebra. This is the case of a complex place. -/
theorem range_units_map_normFormMonoidHom_eq_top_of_isAlgClosed {K : Type*} [Field K]
    [IsAlgClosed K] (c₁ c₂ c₃ : K) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom c₁ c₂ c₃)).range = ⊤ := by
  have h0 : _root_.QuaternionAlgebra.normForm c₁ c₂ c₃ ≠ 0 := fun h ↦ one_ne_zero <|
    (_root_.QuaternionAlgebra.normForm_one c₁ c₂ c₃).symm.trans (DFunLike.congr_fun h 1)
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [_root_.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff,
    ← QuadraticMap.represents_iff]
  exact _root_.QuadraticForm.represents_of_ne_zero_of_isAlgClosed h0 _

/-- Over a nonarchimedean local field in which `2` is invertible, every nonzero element is the norm
of a unit of `ℍ[K,a,b]`, whether the algebra is split or not. -/
theorem range_units_map_normFormMonoidHom_eq_top_of_isNonarchimedeanLocalField {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Invertible (2 : K)]
    (a b : Kˣ) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom (a : K) 0 (b : K))).range = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [_root_.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff,
    ← QuadraticMap.represents_iff, ← QuadraticMap.mem_unitValueSet]
  exact _root_.QuadraticForm.mem_unitValueSet_of_four_le_finrank _
    ((_root_.QuaternionAlgebra.nondegenerate_normForm_iff _ _).mpr
      ⟨a.isUnit.isRegular, b.isUnit.isRegular⟩)
    (_root_.QuaternionAlgebra.finrank_eq_four _ _ _).ge u

/-- If `a` or `b` is positive, then every nonzero real number is the norm of a unit of
`ℍ[ℝ,a,b]`. -/
theorem range_units_map_normFormMonoidHom_real_eq_top {a b : ℝ} (h : 0 < a ∨ 0 < b) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom a 0 b)).range = ⊤ := by
  obtain ⟨x, hx⟩ := exists_map_normForm_neg_of_pos (RingHom.id ℝ) h
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [_root_.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff,
    ← QuadraticMap.represents_iff]
  exact _root_.QuadraticForm.represents_of_apply_pos_of_apply_neg _ (u := 1) (by simp) hx _

/-- If `a` and `b` are negative, then the norms of the units of `ℍ[ℝ,a,b]` are exactly the positive
real numbers. -/
theorem range_units_map_normFormMonoidHom_real_eq_posSubgroup {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom a 0 b)).range =
      Units.posSubgroup ℝ := by
  ext u
  rw [_root_.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff, Units.mem_posSubgroup]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hu ↦ ⟨((√(u : ℝ) : ℝ) : ℍ[ℝ,a,b]), ?_⟩⟩
  · rw [← hx]
    refine _root_.QuaternionAlgebra.posDef_normForm_of_neg ha hb x ?_
    rintro rfl
    exact u.ne_zero (by simpa using hx.symm)
  · rw [_root_.QuaternionAlgebra.normForm_coe, Real.sq_sqrt hu.le]

end Local

variable {F : Type*} [Field F] {a b : Fˣ}

/-- At a real place at which `ℍ[F,a,b]` is unramified, every nonzero real number is the norm of a
unit of the localized algebra. -/
theorem range_units_map_normFormMonoidHom_atRealPlace_eq_top
    {w : {w : InfinitePlace F // w.IsReal}} (hw : ¬IsRamifiedAtReal a b w) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom
      (embedding_of_isReal w.property (a : F)) 0
      (embedding_of_isReal w.property (b : F)))).range = ⊤ :=
  range_units_map_normFormMonoidHom_real_eq_top (not_isRamifiedAtReal_iff_pos_or_pos.mp hw)

/-- At a real place at which `ℍ[F,a,b]` is ramified, the norms of the units of the localized algebra
are exactly the positive real numbers. -/
theorem range_units_map_normFormMonoidHom_atRealPlace_eq_posSubgroup
    {w : {w : InfinitePlace F // w.IsReal}} (hw : IsRamifiedAtReal a b w) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom
      (embedding_of_isReal w.property (a : F)) 0
      (embedding_of_isReal w.property (b : F)))).range = Units.posSubgroup ℝ :=
  range_units_map_normFormMonoidHom_real_eq_posSubgroup (isRamifiedAtReal_iff.mp hw).1
    (isRamifiedAtReal_iff.mp hw).2

variable [NumberField F]

/-- At every finite place `v`, ramified or not, every nonzero element of the completion `F_v` is the
norm of a unit of `ℍ[F_v,a,b]`. -/
theorem range_units_map_normFormMonoidHom_atFinitePlace_eq_top (a b : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom
      (algebraMap F (v.adicCompletion F) (a : F)) 0
      (algebraMap F (v.adicCompletion F) (b : F)))).range = ⊤ := by
  let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
  let : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply b]
  exact range_units_map_normFormMonoidHom_eq_top_of_isNonarchimedeanLocalField _ _

/-- **The norm theorem of Hasse, Schilling and Maass** for quaternion algebras. A nonzero element
`c` of a number field `F` is the reduced norm of a unit of `ℍ[F,a,b]` if and only if `c` is positive
at every real place at which `ℍ[F,a,b]` is ramified. -/
theorem mem_range_units_map_normFormMonoidHom_iff_forall_isRamifiedAtReal {c : Fˣ} :
    c ∈ (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom (a : F) 0 (b : F))).range ↔
      ∀ w : {w : InfinitePlace F // w.IsReal},
        IsRamifiedAtReal a b w → 0 < embedding_of_isReal w.property (c : F) := by
  rw [_root_.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff]
  refine ⟨fun ⟨x, hx⟩ w hw ↦ ?_, fun h ↦ ?_⟩
  · rw [← hx]
    obtain ⟨ha, hb⟩ := isRamifiedAtReal_iff.mp hw
    refine map_normForm_pos_of_neg _ ha hb ?_
    rintro rfl
    exact c.ne_zero (by simpa using hx.symm)
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  have hrep (x : ℍ[F,(a : F),(b : F)]) :=
    (QuadraticMap.represents_iff (_root_.QuaternionAlgebra.normForm (a : F) 0 (b : F)) _).mpr
      (Set.mem_range_self x)
  -- By the Hasse–Minkowski theorem it is enough to represent `c` at the finite and real places.
  rw [← QuadraticMap.represents_iff, _root_.QuadraticForm.represents_iff_locallyRepresentsScalar,
    _root_.QuadraticForm.locallyRepresentsScalar_iff]
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · -- A nondegenerate form in four variables represents every unit of a local field.
    let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
    let : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    rw [← v.unitAtFinitePlace_apply c, ← QuadraticMap.mem_unitValueSet]
    refine _root_.QuadraticForm.mem_unitValueSet_of_four_le_finrank _
      (_root_.QuadraticForm.Nondegenerate.atFinitePlace
        ((_root_.QuaternionAlgebra.nondegenerate_normForm_iff _ _).mpr
          ⟨a.isUnit.isRegular, b.isUnit.isRegular⟩) v) ?_ _
    rw [Module.finrank_baseChange, _root_.QuaternionAlgebra.finrank_eq_four]
  · -- At a real place the norm form represents `1`, and also a negative number if unramified.
    obtain ⟨u, hu⟩ := (QuadraticMap.represents_iff _ _).mp ((hrep 1).atRealPlace w)
    rw [_root_.QuaternionAlgebra.normForm_one, map_one] at hu
    by_cases hw : IsRamifiedAtReal a b w
    · refine ((QuadraticMap.represents_iff _ _).mpr ⟨u, hu⟩).of_isSquare_div one_ne_zero ?_
      rw [div_one, Real.isSquare_iff]
      exact (h w hw).le
    · obtain ⟨x, hx⟩ := exists_map_normForm_neg_of_pos (embedding_of_isReal w.property)
        (not_isRamifiedAtReal_iff_pos_or_pos.mp hw)
      obtain ⟨y, hy⟩ := (QuadraticMap.represents_iff _ _).mp ((hrep x).atRealPlace w)
      exact _root_.QuadraticForm.represents_of_apply_pos_of_apply_neg _
        (hu ▸ one_pos) (hy ▸ hx) _

end TauCeti.QuaternionAlgebra

namespace TauCeti.QuaternionNorms

/-- **The norm theorem of Hasse, Schilling and Maass** for quaternion algebras, in terms of real
embeddings. For nonzero `a` and `b` in a number field `F`, a nonzero element `c` is the reduced norm
of a unit of `ℍ[F,a,b]` if and only if `τ c` is positive for every real embedding `τ` for which
`τ a` and `τ b` are negative. These are the real embeddings at which `ℍ[F,a,b]` is ramified. -/
theorem nrd_image {F : Type*} [Field F] [NumberField F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {c : F} (hc : c ≠ 0) :
    (∃ x : ℍ[F,a,b]ˣ, _root_.QuaternionAlgebra.normForm a 0 b (x : ℍ[F,a,b]) = c) ↔
      ∀ τ : F →+* ℝ, τ a < 0 → τ b < 0 → 0 < τ c := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩ τ hτa hτb
    exact QuaternionAlgebra.map_normForm_pos_of_neg τ hτa hτb x.ne_zero
  · lift a to Fˣ using ha.isUnit
    lift b to Fˣ using hb.isUnit
    lift c to Fˣ using hc.isUnit
    obtain ⟨x, hx⟩ :=
      QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff_forall_isRamifiedAtReal.mpr
        fun w hw ↦ h _ (QuaternionAlgebra.isRamifiedAtReal_iff.mp hw).1
          (QuaternionAlgebra.isRamifiedAtReal_iff.mp hw).2
    exact ⟨x, by simpa using congrArg Units.val hx⟩

end TauCeti.QuaternionNorms
