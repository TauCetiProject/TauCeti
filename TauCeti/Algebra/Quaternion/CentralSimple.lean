/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import TauCeti.Algebra.Quaternion.NormForm
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.RingTheory.Trace.Regular
import Mathlib.Algebra.Ring.Regular
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.Quaternion.Basic
import TauCeti.Algebra.Quaternion.QuadraticSubalgebra
import TauCeti.RingTheory.Semisimple.Trace.Form

/-!
# Central simple quaternion symbol algebras

This file proves centrality and simplicity for the general quaternion algebra `ℍ[K,a,b,c]`. Over a
field `K` of any characteristic, simplicity holds when `c * QuadraticAlgebra.discr a b ≠ 0`. Write
`ℍ[K,a,b,c] = E ⊕ j E` with `E = QuadraticAlgebra K a b`, and let `σ` be the conjugation of `E`. The
square of `ω - σ(ω)` is the discriminant, so `ω - σ(ω)` is a unit. Taking commutators with `ω`, one
finds a nonzero `w ∈ E` in any nonzero two-sided ideal. The ideal then contains `σ(w)` too, and
hence a unit: `w` itself if `w ∈ K`, and otherwise `w - σ(w)`, a nonzero multiple of `ω - σ(ω)`. The
two-parameter symbol `ℍ[K,a,b]` is the specialization used by the Brauer-valued invariants.

Centrality only requires two to be regular: commuting with `i` and `j` forces the imaginary
coordinates to vanish when either the `j`-square or the discriminant is regular. In particular,
this applies over integral domains of characteristic different from two.

## Main results

* `TauCeti.QuaternionAlgebra.isSimpleRing_of_j_sq_mul_discr_ne_zero`: a quaternion algebra with
  nonzero `j`-square and nonzero discriminant is simple.
* `TauCeti.QuaternionAlgebra.instIsSimpleRing`: quaternion symbol algebras with both parameters
  units are simple.
* `TauCeti.QuaternionAlgebra.nondegenerate_regularTraceForm_of_j_sq_mul_discr_ne_zero`: in
  characteristic zero, such a simple quaternion algebra has nondegenerate regular trace form.
* `TauCeti.QuaternionAlgebra.mem_center_iff` and
  `TauCeti.QuaternionAlgebra.isCentral_of_isLeftRegular_j_sq_or_isLeftRegular_discr`: centrality
  when two is regular and either the `j`-square or the discriminant is regular.
* `TauCeti.QuaternionAlgebra.star_eq_self_of_mem_center`: a central element is equal to its
  conjugate when the `j`-square is regular, whether or not two is.
* `TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero`: centrality over a
  domain of characteristic different from two, without requiring two to be invertible.
* `TauCeti.QuaternionAlgebra.isSimpleRing_of_isDomain`,
  `TauCeti.QuaternionAlgebra.isCentral_of_isDomain`: a quaternion algebra without zero divisors is
  simple over a field, and central over a commutative ring in which `2 ≠ 0`.
* `TauCeti.QuaternionAlgebra.center_units_eq_range_unitsMap_algebraMap`: the center of a
  quaternion unit group with unit symbols consists exactly of scalar units, over a base ring
  in which two is left-regular, including the split case.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter III, §2.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §1.1.
-/

public section

open scoped Quaternion QuadraticAlgebra

namespace TauCeti

namespace QuaternionAlgebra

variable {K : Type*}

section Field

variable [Field K]

/-- A quaternion algebra without zero divisors over a field is simple, because it is a division
ring. This holds in every characteristic. -/
theorem isSimpleRing_of_isDomain {a b c : K} [IsDomain ℍ[K,a,b,c]] : IsSimpleRing ℍ[K,a,b,c] :=
  let := divisionRingOfFiniteDimensional K ℍ[K,a,b,c]
  inferInstance

/-- A quaternion algebra with nonzero `j`-square and nonzero discriminant is simple. This holds in
every characteristic, and whether or not `QuadraticAlgebra K a b` is a field. -/
theorem isSimpleRing_of_j_sq_mul_discr_ne_zero {a b c : K}
    (h : c * QuadraticAlgebra.discr a b ≠ 0) : IsSimpleRing ℍ[K,a,b,c] := by
  have ⟨hc, hd⟩ := mul_ne_zero_iff.mp h
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.2 fun hI ↦ ?_
  obtain ⟨x, hxI, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.2 hI)
  rw [TwoSidedIdeal.mem_bot] at hx0
  rw [← I.one_mem_iff]
  -- `ω - σ(ω)` is a unit of `E = QuadraticAlgebra K a b`, since its square is the discriminant.
  have hδ : IsUnit (ω - star ω : QuadraticAlgebra K a b) := by
    rw [← isUnit_pow_iff two_ne_zero, ← QuadraticAlgebra.algebraMap_discr]
    exact (IsUnit.mk0 _ hd).map _
  -- Unit factors in `E` can be cancelled inside `I`.
  have hcancel {u w : QuadraticAlgebra K a b} (hu : IsUnit u)
      (huw : ofQuadraticAlgebra c (u * w) ∈ I) : ofQuadraticAlgebra c w ∈ I := by
    obtain ⟨u, rfl⟩ := hu
    simpa [← map_mul] using I.mul_mem_left (ofQuadraticAlgebra c ↑u⁻¹) _ huw
  -- If `j w ∈ I` then `σ(w) ∈ I`, since `j w j = c σ(w)`.
  have hstar {w : QuadraticAlgebra K a b} (hw : ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c w ∈ I) :
      ofQuadraticAlgebra c (star w) ∈ I := by
    have := I.mul_mem_right _ ⟨0, 0, 1, 0⟩ hw
    rw [j_mul_ofQuadraticAlgebra_mul_j, ← map_smul, Algebra.smul_def] at this
    exact hcancel ((IsUnit.mk0 c hc).map _) this
  -- `I` contains `1` once it contains a nonzero `w ∈ E`: either `w ∈ K`, or `I` contains
  -- `w - σ(w)`, a nonzero multiple of `ω - σ(ω)`.
  have hone {w : QuadraticAlgebra K a b} (hw0 : w ≠ 0) (hw : ofQuadraticAlgebra c w ∈ I) :
      1 ∈ I := by
    suffices ∃ u : QuadraticAlgebra K a b, IsUnit u ∧ ofQuadraticAlgebra c u ∈ I by
      obtain ⟨u, hu, huI⟩ := this
      simpa using hcancel (w := 1) hu (by simpa using huI)
    by_cases him : w.im = 0
    · have hwK : w = algebraMap K _ w.re := by ext <;> simp [him]
      exact ⟨w, hwK ▸ (IsUnit.mk0 _ fun hre ↦ hw0 (QuadraticAlgebra.ext hre him)).map _, hw⟩
    · refine ⟨w - star w, ?_, map_sub (ofQuadraticAlgebra c) _ _ ▸
        I.sub_mem hw (hstar (I.mul_mem_left _ _ hw))⟩
      rw [QuadraticAlgebra.sub_star, Algebra.smul_def]
      exact ((IsUnit.mk0 _ him).map _).mul hδ
  -- Write `x = p + j q`. If `q ≠ 0`, the commutator `ω x - x ω = j (σ(ω) - ω) q` gives `σ(q) ∈ I`.
  rw [eq_ofQuadraticAlgebra_add_j_mul c x] at hxI hx0
  generalize (⟨x.re, x.imI⟩ : QuadraticAlgebra K a b) = p,
    (⟨x.imJ + b * x.imK, -x.imK⟩ : QuadraticAlgebra K a b) = q at hxI hx0
  by_cases hq : q = 0
  · exact hone (w := p) (by rintro rfl; simp [hq] at hx0) (by simpa [hq] using hxI)
  · have hjq := I.sub_mem (I.mul_mem_left (ofQuadraticAlgebra c ω) _ hxI)
      (I.mul_mem_right _ (ofQuadraticAlgebra c ω) hxI)
    rw [ofQuadraticAlgebra_mul_sub_mul_ofQuadraticAlgebra] at hjq
    have hq' := hstar hjq
    rw [star_mul', star_sub, star_star] at hq'
    exact hone (star_ne_zero.2 hq) (hcancel hδ hq')

/-- A quaternion symbol with both parameters units is a simple ring. -/
instance instIsSimpleRing [Invertible (2 : K)] (a b : Kˣ) : IsSimpleRing ℍ[K,(a : K),(b : K)] :=
  isSimpleRing_of_j_sq_mul_discr_ne_zero <| by
    have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
    have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2; norm_num
    simp [QuadraticAlgebra.discr_def, h4]

/-- In characteristic zero, a quaternion algebra with nonzero `j`-square and nonzero discriminant
has nondegenerate regular trace form `(x, y) ↦ Tr_K (x * y)`, since it is simple. -/
theorem nondegenerate_regularTraceForm_of_j_sq_mul_discr_ne_zero [CharZero K] {a b c : K}
    (h : c * QuadraticAlgebra.discr a b ≠ 0) :
    (Algebra.regularTraceForm K ℍ[K,a,b,c]).Nondegenerate := by
  have := isSimpleRing_of_j_sq_mul_discr_ne_zero h
  have : IsArtinianRing ℍ[K,a,b,c] := .of_finite K _
  exact TauCeti.nondegenerate_regularTraceForm

end Field

section Centrality

variable [CommRing K]

private theorem center_coordinates_eq_zero (a b c : K) (h2 : IsLeftRegular (2 : K))
    (h : IsLeftRegular c ∨ IsLeftRegular (QuadraticAlgebra.discr a b)) {x : ℍ[K,a,b,c]}
    (hi : (⟨0, 1, 0, 0⟩ : ℍ[K,a,b,c]) * x = x * (⟨0, 1, 0, 0⟩ : ℍ[K,a,b,c]))
    (hj : (⟨0, 0, 1, 0⟩ : ℍ[K,a,b,c]) * x = x * (⟨0, 0, 1, 0⟩ : ℍ[K,a,b,c])) :
    x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  have hiJ := congrArg _root_.QuaternionAlgebra.imJ hi
  have hiK := congrArg _root_.QuaternionAlgebra.imK hi
  have hjI := congrArg _root_.QuaternionAlgebra.imI hj
  have hjK := congrArg _root_.QuaternionAlgebra.imK hj
  simp only [_root_.QuaternionAlgebra.imI_mul, _root_.QuaternionAlgebra.imJ_mul,
    _root_.QuaternionAlgebra.imK_mul] at hiJ hiK hjI hjK
  have hI : (2 : K) * x.imI = 0 := by
    linear_combination -hjK
  have hK : x.imK = 0 := by
    rcases h with hc | hd
    · apply hc.mul_left_eq_zero_iff.mp
      apply h2.mul_left_eq_zero_iff.mp
      linear_combination -hjI
    · apply hd.mul_left_eq_zero_iff.mp
      rw [QuadraticAlgebra.discr_def]
      -- Eliminate `x.imJ` from the two coordinates of the commutator with `i`.
      linear_combination 2 * hiJ + b * hiK
  have hJ : (2 : K) * x.imJ = 0 := by
    rw [hK] at hiK
    linear_combination hiK
  exact ⟨h2.mul_left_eq_zero_iff.mp hI, h2.mul_left_eq_zero_iff.mp hJ, hK⟩

/-- When two is regular and either the `j`-square or the discriminant is regular,
an element of `ℍ[K,a,b,c]` is central iff its three imaginary coordinates vanish. -/
@[simp]
theorem mem_center_iff (a b c : K) (h2 : IsRegular (2 : K))
    (h : IsRegular c ∨ IsRegular (QuadraticAlgebra.discr a b)) {x : ℍ[K,a,b,c]} :
    x ∈ Subalgebra.center K ℍ[K,a,b,c] ↔
      x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  constructor
  · intro hx
    exact center_coordinates_eq_zero a b c h2.left (h.imp (·.left) (·.left))
      (Subalgebra.mem_center_iff.mp hx _) (Subalgebra.mem_center_iff.mp hx _)
  · intro hx
    have hx' : x = algebraMap K ℍ[K,a,b,c] x.re := by
      ext <;> simp [hx.1, hx.2.1, hx.2.2]
    rw [hx']
    exact Subalgebra.algebraMap_mem _ _

/-- A central element of a quaternion algebra with left-regular `j`-square is equal to its
conjugate. When two is not regular it need not be a scalar. -/
theorem star_eq_self_of_mem_center {a b c : K} (hc : IsLeftRegular c) {x : ℍ[K,a,b,c]}
    (hx : x ∈ Subalgebra.center K ℍ[K,a,b,c]) : star x = x := by
  have h := Subalgebra.mem_center_iff.1 hx
  have hi := congrArg _root_.QuaternionAlgebra.imK (h ⟨0, 1, 0, 0⟩)
  have hj₀ := congrArg _root_.QuaternionAlgebra.re (h ⟨0, 0, 1, 0⟩)
  have hj₁ := congrArg _root_.QuaternionAlgebra.imI (h ⟨0, 0, 1, 0⟩)
  have hj₂ := congrArg _root_.QuaternionAlgebra.imJ (h ⟨0, 0, 1, 0⟩)
  have hj₃ := congrArg _root_.QuaternionAlgebra.imK (h ⟨0, 0, 1, 0⟩)
  simp only [_root_.QuaternionAlgebra.re_mul, _root_.QuaternionAlgebra.imI_mul,
    _root_.QuaternionAlgebra.imJ_mul, _root_.QuaternionAlgebra.imK_mul] at hi hj₀ hj₁ hj₂ hj₃
  have hK₂ : b * x.imK = 0 := hc (by linear_combination hj₀)
  have hK : 2 * x.imK = 0 := hc (by linear_combination -hj₁)
  ext
  · rw [_root_.QuaternionAlgebra.re_star]
    linear_combination hj₂
  · rw [_root_.QuaternionAlgebra.imI_star]
    linear_combination hj₃
  · rw [_root_.QuaternionAlgebra.imJ_star]
    linear_combination -hi + hK₂
  · rw [_root_.QuaternionAlgebra.imK_star]
    linear_combination -hK

/-- A quaternion algebra with left-regular `j`-square or left-regular discriminant is central
when two is left-regular. -/
theorem isCentral_of_isLeftRegular_j_sq_or_isLeftRegular_discr {a b c : K}
    (h2 : IsLeftRegular (2 : K))
    (h : IsLeftRegular c ∨ IsLeftRegular (QuadraticAlgebra.discr a b)) :
    Algebra.IsCentral K ℍ[K,a,b,c] :=
  ⟨fun x hx ↦ Algebra.mem_bot.mpr ⟨x.re, by
    obtain ⟨hI, hJ, hK⟩ := (mem_center_iff a b c (isLeftRegular_iff_isRegular.mp h2)
      (h.imp isLeftRegular_iff_isRegular.mp isLeftRegular_iff_isRegular.mp)).mp hx
    ext <;> simp [hI, hJ, hK]⟩⟩

/-- A quaternion symbol whose second parameter `b` is a unit is central over its base ring. -/
instance instIsCentral (a : K) (b : Kˣ) [Invertible (2 : K)] :
    Algebra.IsCentral K ℍ[K,a,(b : K)] :=
  let h2 : IsLeftRegular (2 : K) := (isUnit_of_invertible (2 : K)).isRegular.left
  let hb : IsLeftRegular (b : K) := b.isUnit.isRegular.left
  isCentral_of_isLeftRegular_j_sq_or_isLeftRegular_discr h2 (Or.inl hb)

/-- Over a base ring in which two is left-regular, the center of the unit group of a quaternion
symbol with unit parameters is exactly the scalar units. This includes split quaternion algebras. -/
theorem center_units_eq_range_unitsMap_algebraMap (a b : Kˣ) (h2 : IsLeftRegular (2 : K)) :
    Subgroup.center ℍ[K,(a : K),(b : K)]ˣ =
      (Units.map (algebraMap K ℍ[K,(a : K),(b : K)]).toMonoidHom).range := by
  ext x
  constructor
  · intro hx
    have hi : IsUnit (⟨0, 1, 0, 0⟩ : ℍ[K,(a : K),(b : K)]) :=
      _root_.QuaternionAlgebra.isUnit_iff_normForm_isUnit _ _ _ _ |>.mpr (by
        simp [_root_.QuaternionAlgebra.normForm_apply_coordinates])
    have hj : IsUnit (⟨0, 0, 1, 0⟩ : ℍ[K,(a : K),(b : K)]) :=
      _root_.QuaternionAlgebra.isUnit_iff_normForm_isUnit _ _ _ _ |>.mpr (by
        simp [_root_.QuaternionAlgebra.normForm_apply_coordinates])
    have hxi := congrArg Units.val (Subgroup.mem_center_iff.mp hx hi.unit)
    have hxj := congrArg Units.val (Subgroup.mem_center_iff.mp hx hj.unit)
    have hc := center_coordinates_eq_zero (a : K) 0 (b : K)
      h2 (Or.inl b.isUnit.isRegular.left)
      (by simpa only [Units.val_mul, hi.unit_spec] using hxi)
      (by simpa only [Units.val_mul, hj.unit_spec] using hxj)
    have hs : (x : ℍ[K,(a : K),(b : K)]) = algebraMap K _ x.val.re := by
      ext <;> simp [hc.1, hc.2.1, hc.2.2]
    have hu : IsUnit x.val.re := by
      have hn := (_root_.QuaternionAlgebra.isUnit_iff_normForm_isUnit _ _ _ _).mp x.isUnit
      rw [hs] at hn
      simpa only [_root_.QuaternionAlgebra.coe_algebraMap,
        _root_.QuaternionAlgebra.normForm_coe,
        isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)] using hn
    exact ⟨hu.unit, Units.ext (by simpa using hs.symm)⟩
  · rintro ⟨r, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun y => Units.ext ?_
    exact (Algebra.commutes (r : K) (y : ℍ[K,(a : K),(b : K)])).symm

end Centrality

section DomainCentrality

variable [CommRing K] [NoZeroDivisors K] [NeZero (2 : K)]

/-- Over a domain of characteristic different from two, a quaternion algebra with nonzero
`j`-square or discriminant is central, even when two is not invertible. -/
theorem isCentral_of_j_sq_ne_zero_or_discr_ne_zero {a b c : K}
    (h : c ≠ 0 ∨ QuadraticAlgebra.discr a b ≠ 0) :
    Algebra.IsCentral K ℍ[K,a,b,c] := by
  apply isCentral_of_isLeftRegular_j_sq_or_isLeftRegular_discr
    (IsRegular.of_ne_zero' (NeZero.ne (2 : K))).left
  exact h.imp (fun hc ↦ (IsRegular.of_ne_zero' hc).left)
    (fun hd ↦ (IsRegular.of_ne_zero' hd).left)

end DomainCentrality

/-- A quaternion algebra without zero divisors over a commutative ring in which `2 ≠ 0` is central.
-/
theorem isCentral_of_isDomain [CommRing K] [NeZero (2 : K)] {a b c : K} [IsDomain ℍ[K,a,b,c]] :
    Algebra.IsCentral K ℍ[K,a,b,c] :=
  have : NoZeroDivisors K := (FaithfulSMul.algebraMap_injective K ℍ[K,a,b,c]).noZeroDivisors _
    (map_zero _) (map_mul _)
  isCentral_of_j_sq_ne_zero_or_discr_ne_zero (.inl (j_sq_ne_zero_of_isDomain a b c))

end QuaternionAlgebra

end TauCeti
