/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.DirectSum.DegreeTail
public import TauCeti.Algebra.Lie.Free.Grading
public import TauCeti.Algebra.Lie.LowerCentralSeries

/-!
# Word length and the lower central series of a free Lie algebra

Mathlib numbers the lower central series from zero. Its `k`-th term in a
free Lie algebra is precisely the span of bracketed words with at least `k + 1`
leaves. This description holds over every commutative ring.

This identifies lower central quotients with word-length truncations, so their
elements can be studied through the homogeneous pieces of the free Lie algebra. In the language
of degree tails, `TauCeti.FreeLieAlgebra.degreeTail_eq_lowerCentralSeries` states that the degree
tail of word length at least `c + 1` is the `c`-th term of the lower central series.
Thus two representatives give the same class exactly when their components agree through
degree `c` (`TauCeti.FreeLieAlgebra.mk_eq_mk_iff_forall_decompose_eq`).

On the free Lie algebra on two generators, evaluation at a pair `(x, y)` whose bracket `⁅x, y⁆`
commutes with `x` and `y` kills the second term of the lower central series
(`TauCeti.FreeLieAlgebra.lowerCentralSeries_two_le_ker_lift`). This is what reduces the BCH
product of such a pair to its terms of degree at most two.

Adapted from `Mei/Algebra/Lie/Free/LowerCentral.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`68536122a97fed8e87bc6870b9427151971b9ab2` (Apache 2.0). The degree-tail form
`TauCeti.FreeLieAlgebra.degreeTail_eq_lowerCentralSeries` is adapted from
`Mei/Algebra/Lie/Free/Enveloping.lean` in the same repository, commit
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).

## References

* `TauCeti.lie_lowerCentralSeries_le`: bracket estimate for lower central terms.
-/

public section

namespace TauCeti.FreeLieAlgebra

variable (R : Type*) [CommRing R] {S : Type*}

local notation "F" => _root_.FreeLieAlgebra R S

-- Supply the endomorphism Lie ring required by `LieAlgebra.ad`.
attribute [local instance] LieRing.ofAssociativeRing

/-- A bracketed word of length `n` belongs to lower-central order `n - 1`. -/
theorem word_mem_lowerCentralSeries (w : FreeMagma S) :
    word R w ∈ LieModule.lowerCentralSeries R F F (w.length - 1) := by
  induction w with
  | ih1 s => simp only [FreeMagma.length, Nat.sub_self, LieModule.lowerCentralSeries_zero]; trivial
  | ih2 u v hu hv =>
    have h := TauCeti.lie_lowerCentralSeries_le F (u.length - 1) (v.length - 1)
      (LieSubmodule.lie_mem_lie hu hv)
    have hp := u.length_pos
    have hq := v.length_pos
    have he : u.length - 1 + (v.length - 1) + 1 = (u.length + v.length) - 1 := by omega
    simpa only [word_mul, FreeMagma.length, he] using h

private theorem lie_mem_span_words_above {k l : ℕ} {x y : F}
    (hx : x ∈ Submodule.span R (word R '' {w : FreeMagma S | k < w.length}))
    (hy : y ∈ Submodule.span R (word R '' {w : FreeMagma S | l < w.length})) :
    ⁅x, y⁆ ∈ Submodule.span R (word R '' {w : FreeMagma S | k + l + 1 < w.length}) := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (Submodule.span R (word R '' {w : FreeMagma S | k + l + 1 < w.length})) _ _
    (LieAlgebra.ad R F).toLinearMap ?_ x y hx hy
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, ← word_mul]
  exact Submodule.subset_span ⟨u * v, by
    simp only [Set.mem_ofPred_eq, FreeMagma.length] at hu hv ⊢
    omega, rfl⟩

/-- The zero-based lower central series is exactly the span of sufficiently
long bracketed words. -/
theorem lowerCentralSeries_toSubmodule_eq_span_words (k : ℕ) :
    (LieModule.lowerCentralSeries R F F k).toSubmodule =
      Submodule.span R (word R '' {w : FreeMagma S | k < w.length}) := by
  apply le_antisymm
  · induction k with
    | zero =>
      simp only [FreeMagma.length_pos, Set.ofPred_true, Set.image_univ, span_range_word, le_top]
    | succ k ih =>
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨x, _, y, hy, rfl⟩
      have hx : x ∈ Submodule.span R (word R '' {w : FreeMagma S | 0 < w.length}) := by
        simp only [FreeMagma.length_pos, Set.ofPred_true, Set.image_univ,
          span_range_word, Submodule.mem_top]
      simpa only [zero_add, SetLike.mem_coe] using lie_mem_span_words_above R hx (ih hy)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_ofPred_eq] at hw
    exact LieModule.antitone_lowerCentralSeries R F F (by omega : k ≤ w.length - 1)
      (word_mem_lowerCentralSeries R w)

/-- Lower-central order `k` is the sum of the homogeneous pieces of lengths
strictly greater than `k`. Thus quotienting by that order truncates word length at `k`. -/
theorem lowerCentralSeries_toSubmodule_eq_iSup (k : ℕ) :
    (LieModule.lowerCentralSeries R F F k).toSubmodule =
      ⨆ n : ℕ, ⨆ (_ : k < n), homogeneousSubmodule R S n := by
  rw [lowerCentralSeries_toSubmodule_eq_span_words]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.mem_iSup_of_mem w.length
      (Submodule.mem_iSup_of_mem hw (word_mem_homogeneousSubmodule R w))
  · refine iSup_le fun n => iSup_le fun hn => ?_
    rw [homogeneousSubmodule_def]
    apply Submodule.span_mono
    apply Set.image_mono
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    omega

/-- The span of the homogeneous pieces of word length at least `c + 1` is the `c`-th term of the
lower central series. -/
theorem degreeTail_eq_lowerCentralSeries (c : ℕ) :
    DirectSum.degreeTail (homogeneousSubmodule R S) (Nat.castAddMonoidHom ℤ) (c + 1) =
      (LieModule.lowerCentralSeries R F F c).toSubmodule := by
  rw [lowerCentralSeries_toSubmodule_eq_iSup, DirectSum.degreeTail_def]
  refine iSup_congr fun n => iSup_congr_Prop ?_ fun _ => rfl
  simp only [Nat.coe_castAddMonoidHom]
  omega

/-- Two elements have the same image in the free nilpotent quotient of class at most `c`
exactly when their homogeneous components agree in every degree at most `c`. -/
theorem mk_eq_mk_iff_forall_decompose_eq {c : ℕ} {z w : F} :
    (LieSubmodule.Quotient.mk z : F ⧸ LieModule.lowerCentralSeries R F F c) =
      LieSubmodule.Quotient.mk w ↔
    ∀ n ≤ c, DirectSum.decompose (homogeneousSubmodule R S) z n =
      DirectSum.decompose (homogeneousSubmodule R S) w n := by
  refine (Submodule.Quotient.eq _).trans ?_
  rw [← degreeTail_eq_lowerCentralSeries, DirectSum.mem_degreeTail_iff]
  simp only [Nat.coe_castAddMonoidHom, Int.ofNat_lt, Nat.lt_succ_iff, DirectSum.decompose_sub,
    DirectSum.sub_apply, Submodule.coe_sub, sub_eq_zero, Subtype.val_inj]

section ClassTwo

variable {R} {L : Type*} [LieRing L] [LieAlgebra R L]

/-- If `⁅x, y⁆` commutes with `x` and `y`, then evaluation at `(x, y)` kills the second term of
the lower central series of the free Lie algebra on two generators. -/
theorem lowerCentralSeries_two_le_ker_lift {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) :
    LieModule.lowerCentralSeries R (_root_.FreeLieAlgebra R (Fin 2))
      (_root_.FreeLieAlgebra R (Fin 2)) 2 ≤ (_root_.FreeLieAlgebra.lift R ![x, y]).ker := by
  set f := _root_.FreeLieAlgebra.lift R ![x, y]
  -- The evaluation factors through the Lie subalgebra spanned by `x`, `y` and `⁅x, y⁆`.
  let K : LieSubalgebra R L :=
    { Submodule.span R {x, y, ⁅x, y⁆} with
      lie_mem' := fun {u v} hu hv =>
        Submodule.span_mono (by simp) (lie_mem_span_singleton_of_mem_span hx hy hu hv) }
  have hK (a : _root_.FreeLieAlgebra R (Fin 2)) : f a ∈ Submodule.span R {x, y, ⁅x, y⁆} := by
    have hφ : f = K.incl.comp (_root_.FreeLieAlgebra.lift R
        ![⟨x, Submodule.subset_span (by simp)⟩, ⟨y, Submodule.subset_span (by simp)⟩]) := by
      rw [comp_lift_pair]
      simp only [f, LieSubalgebra.coe_incl]
    rw [hφ]
    exact SetLike.coe_mem _
  -- The first term of the lower central series maps into `R ∙ ⁅x, y⁆`, the second to zero.
  have h₁ := toSubmodule_lowerCentralSeries_succ_le (k := 0)
    (N := (R ∙ ⁅x, y⁆).comap f.toLinearMap) fun a b _ => by
      rw [Submodule.mem_comap, LieHom.coe_toLinearMap, LieHom.map_lie]
      exact lie_mem_span_singleton_of_mem_span hx hy (hK a) (hK b)
  have h₂ := toSubmodule_lowerCentralSeries_succ_le (k := 1) (N := f.ker.toSubmodule)
    fun a b hb => by
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (h₁ hb)
      rw [LieSubmodule.mem_toSubmodule, LieHom.mem_ker, LieHom.map_lie]
      rw [LieHom.coe_toLinearMap] at hq
      rw [← hq, lie_smul, lie_lie_eq_zero_of_mem_span hx hy (hK a), smul_zero]
  exact (LieSubmodule.toSubmodule_le_toSubmodule _ _).mp h₂

end ClassTwo

end TauCeti.FreeLieAlgebra
