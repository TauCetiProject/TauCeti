/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.RingTheory.FractionalIdeal.Section
import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The index of one fractional ideal in another, and clearing denominators

An invertible fractional ideal of a number field `K` is a full `ℤ`-lattice in `K`.  If `J ≤ I` are
two such ideals, the index of `J` in `I` is the ratio of their absolute norms.  The index is
computed from the determinant formula `NumberField.det_basisOfFractionalIdeal_eq_absNorm` and
`AddSubgroup.relIndex_eq_abs_det`. For `J = 𝓞 K • s` this computes the index of a principal
sublattice through the norm of its generator.

Every invertible fractional ideal `I` has a positive integer multiple `n I` that is a nonzero
integral ideal; this clears the denominator of `I` by an integer rather than by an element of
`𝓞 K`. Every nonzero `𝓞 K`-submodule of `K` also contains a positive integer.

## Main results

* `NumberField.isFullLattice_fractionalIdeal`: an invertible fractional ideal is a full
  `ℤ`-lattice in `K`.
* `NumberField.relIndex_fractionalIdeal_eq_absNorm_div_absNorm`: the index of `J` in `I`, as
  additive subgroups of `K`, is `absNorm J / absNorm I`.
* `NumberField.cardQuot_span_singleton_fractionalIdeal`: for a nonzero element `s` of a fractional
  ideal `I`, the index of `𝓞 K • s` in `I` is `|N_{K/ℚ}(s)| / absNorm I`.
* `NumberField.cardQuot_span_singleton_eq_inv_absNorm_ofSection`: the index of a nonzero
  section in a rank-one lattice is the reciprocal norm of its coefficient ideal.
* `NumberField.exists_mk0_eq_toPrincipalIdeal_natCast_mul`: some positive integer multiple `n I`
  of an invertible fractional ideal `I` is a nonzero integral ideal.
* `NumberField.exists_pos_natCast_mem_of_ne_bot`: a nonzero `𝓞 K`-submodule of `K`, such as a
  nonzero fractional ideal, contains a positive integer.
-/

public section

open NumberField
open scoped TensorProduct nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- An invertible fractional ideal of a number field `K` is a full `ℤ`-lattice in `K`. -/
instance isFullLattice_fractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars ℤ).IsFullLattice ℚ := by
  have h : ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (basisOfFractionalIdeal K I)) := by
    ext x
    exact (mem_span_basisOfFractionalIdeal K).symm
  rw [h]
  infer_instance

/-- **The index of a fractional ideal in a larger one is the ratio of the norms.**  For invertible
fractional ideals `J ≤ I` of a number field, the index of `J` in `I`, as additive subgroups of the
field, is `absNorm J / absNorm I`. -/
theorem relIndex_fractionalIdeal_eq_absNorm_div_absNorm {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ I) :
    ((J : Submodule (𝓞 K) K).toAddSubgroup.relIndex (I : Submodule (𝓞 K) K).toAddSubgroup : ℚ) =
      FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) /
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
  -- Reindex the `ℚ`-bases of `K` coming from `ℤ`-bases of `I` and `J` by the index type of the
  -- integral basis, so that all three bases share one index type.
  let e (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
    (integralBasis K).indexEquiv (basisOfFractionalIdeal K L)
  let b (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := (basisOfFractionalIdeal K L).reindex (e L).symm
  have closure_eq (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      (L : Submodule (𝓞 K) K).toAddSubgroup = AddSubgroup.closure (Set.range (b L)) := by
    ext x
    simp [b, ← Submodule.span_int_eq_addSubgroupClosure, mem_span_basisOfFractionalIdeal]
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hJI (b J) (b I) (closure_eq J) (closure_eq I),
    ← det_basisOfFractionalIdeal_eq_absNorm K I (e I),
    ← det_basisOfFractionalIdeal_eq_absNorm K J (e J), ← (integralBasis K).det_mul_det (b I) (b J),
    abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr ((integralBasis K).isUnit_det _).ne_zero)]

/-- For a nonzero element `s` of a fractional ideal `I`, the index of `𝓞 K • s` in `I` is
`|N_{K/ℚ}(s)| / absNorm I`. -/
theorem cardQuot_span_singleton_fractionalIdeal {I : FractionalIdeal (𝓞 K)⁰ K}
    {s : (I : Submodule (𝓞 K) K)} (hs : s ≠ 0) :
    ((Submodule.span (𝓞 K) {s}).cardQuot : ℚ) =
      |Algebra.norm ℚ (s : K)| / FractionalIdeal.absNorm I := by
  have hs' : (s : K) ≠ 0 := fun h => hs (Subtype.ext h)
  have hJ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (s : K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hs'
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ (s : K) ≤ I :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr s.property
  have hI : I ≠ 0 := fun h => hJ (le_bot_iff.mp (h ▸ hle))
  have h := relIndex_fractionalIdeal_eq_absNorm_div_absNorm
    (I := Units.mk0 I hI) (J := Units.mk0 _ hJ) hle
  rw [Units.val_mk0, Units.val_mk0, FractionalIdeal.absNorm_span_singleton] at h
  rw [← h, Submodule.cardQuot_eq_relIndex_map_subtype, Submodule.map_span, Set.image_singleton,
    Submodule.subtype_apply, FractionalIdeal.coeToSubmodule_spanSingleton]

variable {E : Type*} [AddCommGroup E] [Module (𝓞 K) E]
  [Module.Finite (𝓞 K) E] [Module.IsTorsionFree (𝓞 K) E] in
/-- For a nonzero integral section `s` of a rank-one lattice, the reciprocal norm of its coefficient
ideal is the index of the cyclic submodule generated by `s`. -/
theorem cardQuot_span_singleton_eq_inv_absNorm_ofSection
    (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {s : E} (ht : (1 : K) ⊗ₜ[𝓞 K] s ≠ 0) :
    ((Submodule.span (𝓞 K) {s}).cardQuot : ℚ) =
      (FractionalIdeal.absNorm (TauCeti.FractionalIdeal.ofSection hE ht))⁻¹ := by
  have hs : s ≠ 0 := fun hs ↦ ht (by simp [hs])
  let e := TauCeti.FractionalIdeal.linearEquivOfSection hE ht
  rw [← Submodule.cardQuot_span_singleton_map_equiv e s,
    cardQuot_span_singleton_fractionalIdeal (e.map_ne_zero_iff.mpr hs)]
  simp [e, one_div]

/-- **Clearing the denominator of a fractional ideal.**  Every invertible fractional ideal `I` has
a positive integer multiple `n I` that is a nonzero integral ideal. -/
theorem exists_mk0_eq_toPrincipalIdeal_natCast_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (n : ℕ) (hn : (n : K) ≠ 0) (J : (Ideal (𝓞 K))⁰),
      FractionalIdeal.mk0 K J = toPrincipalIdeal (𝓞 K) K (Units.mk0 (n : K) hn) * I := by
  -- `n = N((d))` for the denominator `d` of `I` is a multiple `b d` of `d`, and `d I` is integral
  set d : 𝓞 K := ((I : FractionalIdeal (𝓞 K)⁰ K).den : 𝓞 K)
  have hd : d ≠ 0 := nonZeroDivisors.coe_ne_zero _
  set n := Ideal.absNorm (Ideal.span {d})
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.absNorm_mem (Ideal.span {d}))
  have hn : (n : K) ≠ 0 := by
    simpa [n, Ideal.absNorm_span_singleton, Algebra.norm_eq_zero_iff] using hd
  have hJ : ((Ideal.span {b} * (I : FractionalIdeal (𝓞 K)⁰ K).num : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton _ (n : K) * (I : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      ← FractionalIdeal.den_mul_self_eq_num', ← mul_assoc, ← map_mul, ← map_mul, hb,
      map_natCast]
  have hJ0 : Ideal.span {b} * (I : FractionalIdeal (𝓞 K)⁰ K).num ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot,
      ← FractionalIdeal.coeIdeal_ne_zero (K := K), hJ]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hn) I.ne_zero
  exact ⟨n, hn, ⟨_, hJ0⟩, Units.ext (by
    rw [FractionalIdeal.coe_mk0, Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, hJ])⟩

/-- A nonzero `𝓞 K`-submodule `I` of a number field `K`, such as a nonzero fractional ideal,
contains a positive integer: the absolute norm of a nonzero principal ideal inside it. -/
theorem exists_pos_natCast_mem_of_ne_bot {I : Submodule (𝓞 K) K} (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ (n : K) ∈ I := by
  obtain ⟨x, hxI, hx₀⟩ := I.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb₀ : (algebraMap (𝓞 K) K b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hb)
  -- `a = b • (a / b)` is a nonzero element of `I ∩ 𝓞 K`.
  have haI : algebraMap (𝓞 K) K a ∈ I := by
    simpa [Algebra.smul_def, mul_div_cancel₀ _ hb₀] using I.smul_mem b hxI
  have ha₀ : a ≠ 0 := by rintro rfl; simp at hx₀
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.absNorm_mem (Ideal.span {a}))
  refine ⟨Ideal.absNorm (Ideal.span {a}), Nat.pos_of_ne_zero ?_, ?_⟩
  · rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  · have := I.smul_mem c haI
    rwa [Algebra.smul_def, ← map_mul, hc, map_natCast] at this

end NumberField
