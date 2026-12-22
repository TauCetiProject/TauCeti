/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Period
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralWitt
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.AdeleMatrix

/-!
# Periods over a summand of functions with a level

Let `V` be a hermitian space with an adelic frame of signs `s`, and `Y` a function on the adelic
unitary group `G(Sum.elim s s′)` of an orthogonal sum `V ⊕ V′`, left invariant under the rational
points of `V`. The period of `Y` over `V` at `h` depends only on the right block of columns of
`h⁻¹`.

Suppose that `Y` is also right invariant under the integral points supported on a set `B` of finite
places that is stable under conjugation. At points with integral finite part, the period then
depends only on the components of these columns outside `B`. Every point whose right columns are
integral can be moved to one with integral finite part by some `diag(u, 1)`, which does not change
the period.

## Main results

* `TauCeti.FramedHermitianSpace.sumPeriod_eq_of_forall_notMem`: at points with integral finite part,
  the period depends only on the right columns of `h⁻¹` at the places outside `B`.
* `TauCeti.adelicUnitaryGroup.exists_finitePart_sumHom_mul_mem`: if the right columns of `h⁻¹` are
  integral, `diag(u, 1) h` has integral finite part for some `u`.

## Attribution

Adapted from `New.SiegelWeil.blockPeriod_eq_of_frameChar_eq` and
`New.SiegelWeil.exists_movedFrame_eq` in `src/Lib/Weil/Periods/DescentVanishing.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the
spaces are definite standard spaces and the period is compared through the values of the characters
of the frame; here the signs are arbitrary, and the columns are compared directly.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory NumberField
open NumberField.IsCMField IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

open finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {s' : κ → ℤˣ}

/-- **Integral right columns.** Let `E` contain a primitive fourth and a primitive seventh root of
unity. If the finite parts of the right columns of `h⁻¹` are integral, then `diag(u, 1) h` has
integral finite part for some `u ∈ G(s)`. -/
theorem adelicUnitaryGroup.exists_finitePart_sumHom_mul_mem {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (h : adelicUnitaryGroup E (Sum.elim s s'))
    (hh : ∀ i j, (toAdeleMatrix E _ h⁻¹ i (Sum.inr j)).2 ∈ integralAdeles (𝓞 E) E) :
    ∃ u : adelicUnitaryGroup E s,
      finitePart E _ (sumHom E s s' (u, 1) * h) ∈ integralAdelicUnitaryGroup E (ι ⊕ κ) := by
  let g := finitePart E _ h⁻¹
  let Z : Matrix (ι ⊕ κ) κ 𝔸ᶠ[E] := ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₂
  have hZ (i : ι ⊕ κ) (j : κ) : Z i j ∈ integralAdeles (𝓞 E) E := by
    simpa [Z, g] using hh i j
  have hZZ : Zᴴ * Z = 1 := by
    have hg : ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E])ᴴ *
        ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) = 1 :=
      mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property)
    refine Matrix.ext fun i j ↦ ?_
    simpa [Z, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hg (Sum.inr i) (Sum.inr j)
  -- By Witt's theorem over `Ô`, `Z` is the right block of columns of an integral `k`.
  obtain ⟨k, hk, hkZ⟩ := exists_mem_integralAdelicUnitaryGroup_toCols₂_eq h₄ h₇ hZ hZZ
  -- `a` has the real part of `h⁻¹` and the finite part `k`, hence the same right columns.
  let a := h⁻¹ * ofFinite E _ (g⁻¹ * k)
  have ha : finitePart E _ a = k := by simp [a, g]
  have h_cols : (toAdeleMatrix E _ h⁻¹).toCols₂ = (toAdeleMatrix E _ a).toCols₂ := by
    refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
    · have h_inf : infinitePart E _ a = infinitePart E _ h⁻¹ := by simp [a]
      rw [toCols₂_apply, toCols₂_apply, fst_toAdeleMatrix_apply, fst_toAdeleMatrix_apply,
        ← coe_infinitePart, ← coe_infinitePart, h_inf]
    · have := congrFun₂ hkZ i j
      rw [← ha] at this
      simpa [Z, g] using this.symm
  obtain ⟨u, hu⟩ := (toCols₂_toAdeleMatrix_eq_iff_exists_inv_mul_eq_sumHom _ _).1 h_cols
  refine ⟨u⁻¹, ?_⟩
  have : sumHom E s s' (u⁻¹, 1) * h = a⁻¹ := by
    rw [show ((u⁻¹, 1) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') = (u, 1)⁻¹ by simp,
      map_inv, ← hu]
    group
  rw [this, map_inv, ha]
  exact inv_mem hk

namespace FramedHermitianSpace

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [MeasurableSpace (adelicUnitaryGroup E (Sum.elim s s'))]
  [BorelSpace (adelicUnitaryGroup E (Sum.elim s s'))] (V : FramedHermitianSpace E s)
  {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {Y : adelicUnitaryGroup E (Sum.elim s s') → F}

/-- **The period only sees the frame away from the level.** Let `Y` be right invariant under the
integral points supported on a conjugation-stable set `B` of finite places. At points with integral
finite part, the period at `h` depends only on the components of the right columns of `h⁻¹` at the
places outside `B`. -/
theorem sumPeriod_eq_of_forall_notMem (hY : Measurable Y)
    (hY_inv : ∀ γ ∈ V.rationalPoints, ∀ h, Y (adelicUnitaryGroup.sumHom E s s' (γ, 1) * h) = Y h)
    {B : Set (HeightOneSpectrum (𝓞 E))} (hB : conjPlace ⁻¹' B = B)
    (hY_level : ∀ k ∈ integralAdelicUnitaryGroup E (ι ⊕ κ) ⊓ supportedOn E (ι ⊕ κ) B, ∀ h,
      Y (h * adelicUnitaryGroup.ofFinite E _ k) = Y h)
    {a b : adelicUnitaryGroup E (Sum.elim s s')}
    (ha : adelicUnitaryGroup.finitePart E _ a ∈ integralAdelicUnitaryGroup E (ι ⊕ κ))
    (hb : adelicUnitaryGroup.finitePart E _ b ∈ integralAdelicUnitaryGroup E (ι ⊕ κ))
    (h_inf : ∀ i j, (adelicUnitaryGroup.toAdeleMatrix E _ a⁻¹ i (Sum.inr j)).1 =
      (adelicUnitaryGroup.toAdeleMatrix E _ b⁻¹ i (Sum.inr j)).1)
    (h_fin : ∀ i j, ∀ w ∉ B, (adelicUnitaryGroup.toAdeleMatrix E _ a⁻¹ i (Sum.inr j)).2 w =
      (adelicUnitaryGroup.toAdeleMatrix E _ b⁻¹ i (Sum.inr j)).2 w) :
    V.sumPeriod μ Y a = V.sumPeriod μ Y b := by
  -- The part `k` of `a⁻¹ b` at `B` fixes `Y`, and `a k` has the frame of `b`.
  let c := adelicUnitaryGroup.finitePart E _ (a⁻¹ * b)
  let k := cut E (ι ⊕ κ) B hB c
  have hk : k ∈ integralAdelicUnitaryGroup E (ι ⊕ κ) ⊓ supportedOn E (ι ⊕ κ) B :=
    ⟨cut_mem_integralAdelicUnitaryGroup hB (by
      simpa only [c, map_mul, map_inv] using mul_mem (inv_mem ha) hb), cut_mem_supportedOn hB c⟩
  have h_period : V.sumPeriod μ Y (a * adelicUnitaryGroup.ofFinite E _ k) =
      V.sumPeriod μ Y a := by
    simp only [sumPeriod_apply, ← mul_assoc, hY_level k hk]
  rw [← h_period]
  refine V.sumPeriod_eq_of_toCols₂_eq hY hY_inv (Matrix.ext fun i j ↦ Prod.ext ?_ ?_)
  · have h_eq : adelicUnitaryGroup.infinitePart E _ (a * adelicUnitaryGroup.ofFinite E _ k)⁻¹ =
        adelicUnitaryGroup.infinitePart E _ a⁻¹ := by simp
    have h_ij := h_inf i j
    rw [adelicUnitaryGroup.fst_toAdeleMatrix_apply] at h_ij
    rw [toCols₂_apply, toCols₂_apply, adelicUnitaryGroup.fst_toAdeleMatrix_apply,
      ← adelicUnitaryGroup.coe_infinitePart, h_eq, adelicUnitaryGroup.coe_infinitePart, h_ij]
  · refine FiniteAdeleRing.ext E fun w ↦ ?_
    have hw (d : adelicUnitaryGroup E (Sum.elim s s')) :
        (adelicUnitaryGroup.toAdeleMatrix E _ d i (Sum.inr j)).2 w =
          (proj E (ι ⊕ κ) w (adelicUnitaryGroup.finitePart E _ d) :
            Matrix (ι ⊕ κ) (ι ⊕ κ) (w.adicCompletion E)) i (Sum.inr j) := by
      simp [finiteAdelicUnitaryGroup.proj_apply]
    rw [toCols₂_apply, toCols₂_apply]
    by_cases hwB : w ∈ B
    · have hkw : proj E (ι ⊕ κ) w k = proj E (ι ⊕ κ) w c := proj_cut_of_mem hB c hwB
      rw [hw, hw]
      simp only [_root_.mul_inv_rev, map_mul, map_inv, adelicUnitaryGroup.finitePart_ofFinite, hkw,
        c, inv_inv, mul_inv_cancel_right]
    · have hkw : proj E (ι ⊕ κ) w k = 1 := proj_cut_of_notMem hB c hwB
      rw [← h_fin i j w hwB, hw, hw]
      simp only [_root_.mul_inv_rev, map_mul, map_inv, adelicUnitaryGroup.finitePart_ofFinite, hkw,
        inv_one, one_mul]

end FramedHermitianSpace

end TauCeti
