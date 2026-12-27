/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Group.Hom
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Group.PowIterate
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The ring of bounded additive endomorphisms

The bounded additive endomorphisms `NormedAddGroupHom V V` of a seminormed group `V` form a ring
under composition, and the operator norm is submultiplicative, so they form a seminormed ring
(a normed ring when `V` is normed). This makes the general theory of seminormed rings available
for maps that are additive but not linear over any normed field. For instance, Mathlib's
`gelfandRadius f`, the limit of `‖fˢ‖ ^ (1 / s)`, is then defined for a bounded additive
endomorphism `f`; this is how the spectral norm of a differential operator, which is linear only
over the constants, is defined.

## Main definitions

* `NormedAddGroupHom.instSeminormedRing`: `NormedAddGroupHom V V` is a seminormed ring, with
  multiplication given by composition.
* `NormedAddGroupHom.instNormedRing`: it is a normed ring when `V` is a normed group.

## Main results

* `NormedAddGroupHom.gelfandRadius_le_of_semiconj`: if a map `e : V → W`, bounded above and below,
  intertwines `f` with `g`, then `gelfandRadius f ≤ gelfandRadius g`. In particular conjugate
  endomorphisms have the same Gelfand radius, and the Gelfand radius does not change when the norm
  of `V` is replaced by an equivalent one.
* `NormedAddGroupHom.gelfandRadius_eq_of_conj`: endomorphisms conjugate by a continuous linear
  equivalence have the same Gelfand radius.
* `NormedAddGroupHom.gelfandRadius_eq_of_forall_norm_apply_eq`: if `‖f v‖ = r * ‖v‖` for every
  `v` in a nontrivial normed group, then `gelfandRadius f = r`.
-/

@[expose] public noncomputable section

namespace NormedAddGroupHom

variable {V : Type*} [SeminormedAddCommGroup V]

instance instOne : One (NormedAddGroupHom V V) := ⟨NormedAddGroupHom.id V⟩

instance instMul : Mul (NormedAddGroupHom V V) := ⟨NormedAddGroupHom.comp⟩

instance instPow : Pow (NormedAddGroupHom V V) ℕ := ⟨fun f n ↦ npowRec n f⟩

instance instNatCast : NatCast (NormedAddGroupHom V V) :=
  ⟨fun n ↦ n • (1 : NormedAddGroupHom V V)⟩

instance instIntCast : IntCast (NormedAddGroupHom V V) :=
  ⟨fun n ↦ n • (1 : NormedAddGroupHom V V)⟩

instance : IsOneApplyEqSelf (NormedAddGroupHom V V) where

instance : IsMulApplyEqComp (NormedAddGroupHom V V) where

instance : IsNatCastApplyEqSMul (NormedAddGroupHom V V) where

instance : IsIntCastApplyEqSMul (NormedAddGroupHom V V) where

theorem mul_def (f g : NormedAddGroupHom V V) : f * g = f.comp g := rfl

/-- The bounded additive endomorphisms of `V` form a ring under composition. -/
instance instRing : Ring (NormedAddGroupHom V V) :=
  Function.Injective.ring (R := AddMonoid.End V)
    (fun f : NormedAddGroupHom V V ↦ (f.toAddMonoidHom : AddMonoid.End V))
    toAddMonoidHom_injective rfl rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun f n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        -- `f ^ (n + 1)` unfolds to `f ^ n * f`, and multiplication is composition on both sides
        exact (congrArg (fun g : AddMonoid.End V ↦ g * (show AddMonoid.End V from f.toAddMonoidHom))
          ih).trans (pow_succ _ n).symm)
    (fun n ↦ by ext v; exact natCast_apply_eq_smul (F := NormedAddGroupHom V V) n v)
    fun n ↦ by ext v; exact intCast_apply_eq_smul (F := NormedAddGroupHom V V) n v

/-- The bounded additive endomorphisms of `V` form a seminormed ring for the operator norm. -/
instance instSeminormedRing : SeminormedRing (NormedAddGroupHom V V) where
  toRing := instRing
  dist_eq x y := SeminormedAddCommGroup.dist_eq x y
  norm_mul_le f g := norm_comp_le f g

/-- The bounded additive endomorphisms of a normed group form a normed ring. -/
instance instNormedRing {V : Type*} [NormedAddCommGroup V] :
    NormedRing (NormedAddGroupHom V V) where
  dist_eq x y := SeminormedAddCommGroup.dist_eq x y
  norm_mul_le f g := norm_comp_le f g

section GelfandRadius

open Filter

/-- If a map `e : V → W` is bounded above and below, `‖e v‖ ≤ C * ‖v‖` and `‖v‖ ≤ c * ‖e v‖`, and
intertwines `f` with `g`, then the Gelfand radius of `f` is at most that of `g`. The map `e` need
not be additive. Applied to an isomorphism in both directions, this shows that conjugate
endomorphisms have the same Gelfand radius; applied to the identity of `V` between two equivalent
norms, that the Gelfand radius only depends on the norm up to equivalence. -/
theorem gelfandRadius_le_of_semiconj {W : Type*} [SeminormedAddCommGroup W]
    {f : NormedAddGroupHom V V} {g : NormedAddGroupHom W W} {e : V → W} {c C : ℝ}
    (hc : ∀ v, ‖v‖ ≤ c * ‖e v‖) (hC : ∀ v, ‖e v‖ ≤ C * ‖v‖) (h : Function.Semiconj e f g) :
    gelfandRadius f ≤ gelfandRadius g := by
  refine gelfandRadius_le_of_norm_pow_le (max c 0 * max C 0) fun n ↦
    opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖(f ^ n) v‖ ≤ max c 0 * ‖e ((f ^ n) v)‖ := (hc _).trans (by gcongr; exact le_max_left _ _)
    _ = max c 0 * ‖(g ^ n) (e v)‖ := by
      rw [pow_apply_eq_iterate, pow_apply_eq_iterate, (h.iterate_right n) v]
    _ ≤ max c 0 * (‖g ^ n‖ * (max C 0 * ‖v‖)) := by
      gcongr
      exact (le_opNorm _ _).trans (by gcongr; exact (hC v).trans (by gcongr; exact le_max_left _ _))
    _ = max c 0 * max C 0 * ‖g ^ n‖ * ‖v‖ := by ring

/-- Conjugate bounded additive endomorphisms have the same Gelfand radius: if a continuous linear
equivalence `e : V ≃L[𝕜] W` intertwines `f` with `g`, then `gelfandRadius f = gelfandRadius g`.
Taking `W` to be `V` with an equivalent norm, and `e` the identity, shows that the Gelfand radius
only depends on the norm up to equivalence. -/
theorem gelfandRadius_eq_of_conj {𝕜 W : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]
    [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] {f : NormedAddGroupHom V V}
    {g : NormedAddGroupHom W W} (e : V ≃L[𝕜] W) (h : ∀ v, e (f v) = g (e v)) :
    gelfandRadius f = gelfandRadius g := by
  refine le_antisymm (gelfandRadius_le_of_semiconj (e := e) (c := ‖(e.symm : W →L[𝕜] V)‖)
      (C := ‖(e : V →L[𝕜] W)‖) (fun v ↦ ?_) (fun v ↦ (e : V →L[𝕜] W).le_opNorm v) h)
    (gelfandRadius_le_of_semiconj (e := e.symm) (c := ‖(e : V →L[𝕜] W)‖)
      (C := ‖(e.symm : W →L[𝕜] V)‖) (fun w ↦ ?_) (fun w ↦ (e.symm : W →L[𝕜] V).le_opNorm w)
      fun w ↦ ?_)
  · simpa using (e.symm : W →L[𝕜] V).le_opNorm (e v)
  · simpa using (e : V →L[𝕜] W).le_opNorm (e.symm w)
  · apply e.injective
    simp [h]

/-- An endomorphism that scales every norm by the same factor, `‖f v‖ = r * ‖v‖`, has Gelfand
radius `r`, provided some vector has nonzero norm. -/
theorem gelfandRadius_eq_of_forall_norm_apply_eq {f : NormedAddGroupHom V V} {r : ℝ}
    (hV : ∃ v : V, ‖v‖ ≠ 0) (h : ∀ v, ‖f v‖ = r * ‖v‖) : gelfandRadius f = r := by
  obtain ⟨v, hv⟩ := hV
  have hv0 : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne' hv
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left ((h v) ▸ norm_nonneg _) hv0
  have hpow (n : ℕ) (w : V) : ‖(f ^ n) w‖ = r ^ n * ‖w‖ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, h, ih, pow_succ', mul_assoc]
  refine le_antisymm (gelfandRadius_le_of_bound (C := 1) hr fun n ↦
    opNorm_le_bound _ (by positivity) fun w ↦ by rw [hpow, one_mul]) ?_
  refine ge_of_tendsto (tendsto_gelfandRadius f) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hle : r ^ n ≤ ‖f ^ n‖ :=
    le_of_mul_le_mul_right ((hpow n v).symm.le.trans (le_opNorm _ _)) hv0
  calc r = (r ^ n) ^ (n : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hr hn).symm
    _ ≤ ‖f ^ n‖ ^ (n : ℝ)⁻¹ := by gcongr

end GelfandRadius

end NormedAddGroupHom
