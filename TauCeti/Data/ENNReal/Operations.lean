/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.NNReal.Basic

/-!
# Suprema and infima in `ℝ≥0∞`

For kernels `f : α → β → ℝ≥0∞` and `g : β → γ → ℝ≥0∞`, `ENNReal.max_iSup_iInf_comp_le`
bounds the maximum of the two directed sup-inf quantities `⨆ x, ⨅ z, h x z` and
`⨆ z, ⨅ x, h x z` of their infimal composition `h x z = ⨅ y, f x y + g y z` by the sum of the
same maxima for `f` and for `g`.

A finite supremum is `ENNReal.ofReal T` for a real `T ≥ 0`, and this `T` bounds every member of the
family (`ENNReal.exists_iSup_eq_ofReal`).

A scale-invariant quantity is often the supremum or the infimum of the radii `r > 0` satisfying a
condition. If the condition on `r` is another condition on `c * r`, then the two extrema differ by
the factor `c⁻¹` (`ENNReal.iSup_ofReal_eq_ofReal_inv_mul`, `ENNReal.iInf_ofReal_eq_ofReal_inv_mul`).

An optimal constant is often the infimum of the constants `B` satisfying estimates `u ≤ B * v`. A
finite infimum satisfies the same estimates when the quantities `v` are finite, so the optimal
constant is attained (`ENNReal.le_mul_of_iInf_le`). The least admissible constant is the supremum
of the corresponding ratios (`ENNReal.eq_iSup_div_of_le_iff`).

A random time with values in `ℝ≥0∞` can be a stopping time, whose finite value is read by
`WithTop.untopA`. For a finite value this is `ENNReal.toNNReal` (`ENNReal.untopA_eq_toNNReal`).

The positive real numbers are the points of the interval `(0, ∞)` (`ENNReal.image_ofReal_Ioi_zero`).

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1, Lemma 4.2 and the Hausdorff part of its proof, p. 7.
-/

public section

namespace ENNReal

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- The maximum of the two directed sup-inf quantities of the infimal composition
`x, z ↦ ⨅ y, f x y + g y z` is at most the sum of the same maxima for `f` and for `g`.
It generalizes, to arbitrary kernels, the Hausdorff part of the proof of
Abraham–Delmas–Hoscheit, Lemma 4.2 (arXiv:1202.5464v1, p. 7). -/
theorem max_iSup_iInf_comp_le {f : α → β → ℝ≥0∞} {g : β → γ → ℝ≥0∞} :
    max (⨆ x, ⨅ z, ⨅ y, f x y + g y z) (⨆ z, ⨅ x, ⨅ y, f x y + g y z) ≤
      max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) +
        max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) := by
  refine max_le (iSup_le fun x ↦ ?_) (iSup_le fun z ↦ ?_)
  · calc
      ⨅ z, ⨅ y, f x y + g y z = ⨅ y, ⨅ z, f x y + g y z := iInf_comm
      _ = ⨅ y, f x y + ⨅ z, g y z := by simp only [ENNReal.add_iInf]
      _ ≤ ⨅ y, f x y + max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) := by
        gcongr with y
        exact (le_iSup (fun y ↦ ⨅ z, g y z) y).trans (le_max_left _ _)
      _ = (⨅ y, f x y) + max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) :=
        ENNReal.iInf_add.symm
      _ ≤ _ := add_le_add_left ((le_iSup (fun x ↦ ⨅ y, f x y) x).trans (le_max_left _ _)) _
  · calc
      ⨅ x, ⨅ y, f x y + g y z = ⨅ y, ⨅ x, f x y + g y z := iInf_comm
      _ = ⨅ y, (⨅ x, f x y) + g y z := by simp only [ENNReal.iInf_add]
      _ ≤ ⨅ y, max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) + g y z := by
        gcongr with y
        exact (le_iSup (fun y ↦ ⨅ x, f x y) y).trans (le_max_right _ _)
      _ = max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) + ⨅ y, g y z :=
        ENNReal.add_iInf.symm
      _ ≤ _ := add_le_add_right ((le_iSup (fun z ↦ ⨅ y, g y z) z).trans (le_max_right _ _)) _

/-- A supremum in `ℝ≥0∞` that is not `∞` is `ENNReal.ofReal T` for a real number `T ≥ 0`, and every
member of the family is at most `ENNReal.ofReal T`. For a finite family of finite values the
hypothesis is `_root_.iSup_ne_top`. -/
theorem exists_iSup_eq_ofReal {ι : Sort*} {g : ι → ℝ≥0∞} (hg : (⨆ i, g i) ≠ ∞) :
    ∃ T : ℝ, 0 ≤ T ∧ ⨆ i, g i = ENNReal.ofReal T ∧ ∀ i, g i ≤ ENNReal.ofReal T := by
  have hT := (ofReal_toReal hg).symm
  exact ⟨_, toReal_nonneg, hT, fun i ↦ (le_iSup g i).trans_eq hT⟩

/-- **Rescaling a supremum of radii.** If the condition `P r` on a radius `r > 0` is the condition
`Q (c * r)`, for a fixed `c > 0`, then the supremum of the radii satisfying `P` is `c⁻¹` times the
supremum of those satisfying `Q`. -/
theorem iSup_ofReal_eq_ofReal_inv_mul {P Q : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ r, 0 < r → (P r ↔ Q (c * r))) :
    ⨆ (r : ℝ) (_ : 0 < r) (_ : P r), ENNReal.ofReal r =
      ENNReal.ofReal c⁻¹ * ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : Q ρ), ENNReal.ofReal ρ := by
  simp_rw [mul_iSup, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  refine (Equiv.mulLeft₀ c hc.ne').iSup_congr fun r ↦
    iSup_congr_Prop (mul_pos_iff_of_pos_left hc) fun hr ↦ iSup_congr_Prop (h r hr).symm fun _ ↦ ?_
  simp [hc.ne']

/-- **Rescaling an infimum of radii.** If the condition `P r` on a radius `r > 0` is the condition
`Q (c * r)`, for a fixed `c > 0`, then the infimum of the radii satisfying `P` is `c⁻¹` times the
infimum of those satisfying `Q`. -/
theorem iInf_ofReal_eq_ofReal_inv_mul {P Q : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ r, 0 < r → (P r ↔ Q (c * r))) :
    ⨅ (r : ℝ) (_ : 0 < r) (_ : P r), ENNReal.ofReal r =
      ENNReal.ofReal c⁻¹ * ⨅ (ρ : ℝ) (_ : 0 < ρ) (_ : Q ρ), ENNReal.ofReal ρ := by
  have h0 : ENNReal.ofReal c⁻¹ ≠ 0 := by simpa using hc
  simp_rw [mul_iInf_of_ne h0 ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  refine (Equiv.mulLeft₀ c hc.ne').iInf_congr fun r ↦
    iInf_congr_Prop (mul_pos_iff_of_pos_left hc) fun hr ↦ iInf_congr_Prop (h r hr).symm fun _ ↦ ?_
  simp [hc.ne']

/-- **Attainment of an optimal constant.** If `u ≤ f i * v` for every member of a family of
constants `f i`, and `v` is finite, then `u ≤ a * v` for every finite `a` that is at least the
infimum of the family. In particular a finite infimum of such constants is again such a
constant. -/
theorem le_mul_of_iInf_le {ι : Sort*} {f : ι → ℝ≥0∞} {a u v : ℝ≥0∞} (h : ⨅ i, f i ≤ a)
    (ha : a ≠ ∞) (hv : v ≠ ∞) (hf : ∀ i, u ≤ f i * v) : u ≤ a * v := by
  have : Nonempty ι := (iInf_lt_iff.1 (h.trans_lt ha.lt_top)).nonempty
  calc u ≤ ⨅ i, f i * v := le_iInf hf
    _ = (⨅ i, f i) * v := (iInf_mul fun hv' ↦ absurd hv' hv).symm
    _ ≤ a * v := by gcongr

/-- The least constant in a family of multiplicative bounds is the supremum of the ratios. A zero
denominator forces a zero numerator and contributes zero. The denominators may be infinite. -/
theorem eq_iSup_div_of_le_iff {ι : Sort*} {f g : ι → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ K, C ≤ K ↔ ∀ i, f i ≤ K * g i) :
    C = ⨆ i, f i / g i := by
  have hC := (h C).1 le_rfl
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun K hK ↦ (h K).2 fun i ↦ ?_)
    (iSup_le fun i ↦ ENNReal.div_le_of_le_mul (hC i))
  rcases eq_or_ne (g i) 0 with h0 | h0
  · simpa [h0] using hC i
  · exact (ENNReal.div_le_iff_le_mul (.inl h0) (.inr hK.ne_bot)).1
      ((le_iSup (fun j ↦ f j / g j) i).trans hK.le)

/-- The finite value of `x ≠ ∞`, read in `WithTop ℝ≥0`, is `x.toNNReal`. At `∞` the left side is an
arbitrary element of `ℝ≥0`. -/
theorem untopA_eq_toNNReal {x : ℝ≥0∞} (hx : x ≠ ∞) : WithTop.untopA x = x.toNNReal := by
  lift x to NNReal using hx
  -- The coercion to `ℝ≥0∞` is by definition the one to `WithTop ℝ≥0`.
  exact (WithTop.untopD_coe _ x).trans (ENNReal.toNNReal_coe x).symm

/-- The positive real numbers in `[0, ∞]` are the points of the interval `(0, ∞)`. -/
theorem image_ofReal_Ioi_zero : ENNReal.ofReal '' Set.Ioi 0 = Set.Ioo 0 ∞ := by
  rw [← NNReal.coe_zero, ← NNReal.image_coe_Ioi, Set.image_image]
  simp only [ofReal_coe_nnreal, image_coe_Ioi, coe_zero]

end ENNReal
