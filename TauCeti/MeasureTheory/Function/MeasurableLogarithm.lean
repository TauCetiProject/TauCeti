/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Measurable logarithms on `(0, 1]` and `(0, ∞)`

A measurable function `f` on `(0, 1]` with `f (x * y) = f x + f y` for all `x, y ∈ (0, 1]` is a
multiple of the natural logarithm there, and likewise on `(0, ∞)`. A measurable multiplicative
function on `(0, ∞)` that does not vanish at `1` is a real power. Together these give the measurable
solutions of `ψ (k * t) = A k * ψ t + ψ k` on `(0, ∞)`.

* `TauCeti.exists_addMonoidHom_eq_of_map_add_Ici`: a function `g : ℝ → M` to an additive
  commutative group that is additive on `[0, ∞)` agrees there with an additive map `ℝ →+ M`.
* `TauCeti.apply_eq_smul_of_map_add_Ici`: a function `g : ℝ → E` to a real normed space that is
  measurable on `[0, ∞)` and additive there satisfies `g x = x • g 1` for `x ≥ 0`.
* `TauCeti.exists_eq_log_smul_of_map_mul_Ioc`: a function `f : ℝ → E` that is measurable on
  `(0, 1]` and satisfies `f (x * y) = f x + f y` there is `x ↦ Real.log x • c` on `(0, 1]`.
* `TauCeti.exists_eq_mul_log_of_map_mul_Ioc`: the real-valued form, `f x = c * Real.log x`.
* `TauCeti.exists_eq_log_smul_of_map_mul_Ioi`: a function `f : ℝ → E` that is measurable on
  `(0, ∞)` and satisfies `f (x * y) = f x + f y` there is `x ↦ Real.log x • c` on `(0, ∞)`.
* `TauCeti.exists_eq_rpow_of_map_mul_Ioi`: a function `f : ℝ → ℝ` that is measurable on `(0, ∞)`
  and satisfies `f (x * y) = f x * f y` there, with `f 1 ≠ 0`, is `x ↦ x ^ r` on `(0, ∞)`.
* `TauCeti.exists_eq_mul_log_or_rpow_of_map_mul_Ioi`: a function `ψ : ℝ → ℝ` that is measurable on
  `(0, ∞)` and satisfies `ψ (k * t) = A k * ψ t + ψ k` there, with `ψ 1 = 0`, is
  `t ↦ a * Real.log t` or `t ↦ a * (t ^ r - 1)` on `(0, ∞)`.

The first statement extends `g` to an additive map `G` on `ℝ` with
`G x = g (max x 0) - g (max (-x) 0)`. The second statement shows that this map is measurable,
so it is continuous by `MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable` and
`ℝ`-linear by `map_real_smul`. The third statement applies the second one to
`u ↦ f (Real.exp (-u))`.

## References

* Tom Leinster, *Entropy and Diversity: The Axiomatic Approach*, Cambridge University Press, 2021;
  arXiv:2012.02113v4, Corollaries 1.1.13 and 1.1.14. https://arxiv.org/abs/2012.02113v4
-/

public section

open Set

namespace TauCeti

/-- If `g : ℝ → M` satisfies `g (x + y) = g x + g y` for all `x, y ≥ 0`, then the odd extension
`x ↦ g (max x 0) - g (max (-x) 0)` of `g` is an additive map `ℝ →+ M` that agrees with `g` on
`[0, ∞)`. -/
theorem exists_addMonoidHom_eq_of_map_add_Ici {M : Type*} [AddCommGroup M] {g : ℝ → M}
    (hadd : ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), g (x + y) = g x + g y) :
    ∃ G : ℝ →+ M, (∀ x, G x = g (max x 0) - g (max (-x) 0)) ∧ ∀ x ∈ Ici (0 : ℝ), G x = g x := by
  have hg0 : g 0 = 0 :=
    left_eq_add.mp (by simpa only [add_zero] using hadd 0 self_mem_Ici 0 self_mem_Ici)
  have hp : ∀ z : ℝ, max z 0 ∈ Ici (0 : ℝ) := fun z ↦ le_max_right z 0
  let G : ℝ → M := fun x ↦ g (max x 0) - g (max (-x) 0)
  have hkey : ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), G (a - b) = g a - g b := by
    intro a ha b hb
    have h₁ := hadd a ha _ (hp (-(a - b)))
    have hab : a + max (-(a - b)) 0 = b + max (a - b) 0 := by
      linarith [max_zero_sub_max_neg_zero_eq_self (a - b)]
    rw [hab, hadd b hb _ (hp (a - b))] at h₁
    dsimp only [G]
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h₁]
  have hGadd : ∀ x y, G (x + y) = G x + G y := by
    intro x y
    have hxy : x + y = (max x 0 + max y 0) - (max (-x) 0 + max (-y) 0) := by
      linarith [max_zero_sub_max_neg_zero_eq_self x, max_zero_sub_max_neg_zero_eq_self y]
    rw [hxy, hkey _ (add_nonneg (hp x) (hp y)) _ (add_nonneg (hp (-x)) (hp (-y))),
      hadd _ (hp x) _ (hp y), hadd _ (hp (-x)) _ (hp (-y))]
    dsimp only [G]
    abel
  refine ⟨AddMonoidHom.mk' G hGadd, fun x ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [AddMonoidHom.mk'_apply, G]
  · simpa only [AddMonoidHom.mk'_apply, sub_zero, hg0] using hkey y hy 0 self_mem_Ici

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- Let `g : ℝ → E` take values in a real normed space with a measurable space structure that
contains the open sets. If the restriction of `g` to `[0, ∞)` is measurable and
`g (x + y) = g x + g y` for all `x, y ≥ 0`, then `g x = x • g 1` for all `x ≥ 0`. -/
theorem apply_eq_smul_of_map_add_Ici {g : ℝ → E}
    (hg : Measurable ((Ici (0 : ℝ)).domRestrict g))
    (hadd : ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), g (x + y) = g x + g y) :
    ∀ x ∈ Ici (0 : ℝ), g x = x • g 1 := by
  obtain ⟨G, hGdef, hGg⟩ := exists_addMonoidHom_eq_of_map_add_Ici hadd
  -- pass to the Borel σ-algebra of `E`, which is smaller than the given one
  have hgB : @Measurable _ _ _ (borel E) ((Ici (0 : ℝ)).domRestrict g) :=
    hg.mono le_rfl OpensMeasurableSpace.borel_le
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hg0 : g 0 = 0 := by rw [← hGg 0 self_mem_Ici, map_zero]
  -- `x ↦ g (max x 0)` is measurable on `ℝ`
  have hm : Measurable fun x : ℝ ↦ (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) :=
    (measurable_id.max measurable_const).subtype_mk
  have hφm : Measurable fun x : ℝ ↦ g (max x 0) := hgB.comp hm
  have hGm : Measurable G := by
    have hGite : ⇑G = fun x ↦ if 0 ≤ x then g (max x 0) else -g (max (-x) 0) := by
      ext x
      rw [hGdef]
      split_ifs with hx
      · rw [max_eq_right (neg_nonpos.mpr hx), hg0, sub_zero]
      · rw [max_eq_right (le_of_not_ge hx), hg0, zero_sub]
    rw [hGite]
    exact Measurable.ite measurableSet_Ici hφm (hφm.comp measurable_neg).neg
  have hcont := MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable G hGm
  intro x hx
  have hsmul := map_real_smul G hcont x 1
  rw [smul_eq_mul, mul_one] at hsmul
  rw [← hGg x hx, ← hGg 1 zero_le_one, hsmul]

/-- Let `f : ℝ → E` take values in a real normed space with a measurable space structure that
contains the open sets. If the restriction of `f` to `(0, 1]` is measurable and
`f (x * y) = f x + f y` for all `x, y ∈ (0, 1]`, then there is `c : E` with
`f x = Real.log x • c` for all `x ∈ (0, 1]`. -/
theorem exists_eq_log_smul_of_map_mul_Ioc {f : ℝ → E}
    (hf : Measurable ((Ioc (0 : ℝ) 1).domRestrict f))
    (hmul : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, f (x * y) = f x + f y) :
    ∃ c : E, ∀ x ∈ Ioc (0 : ℝ) 1, f x = Real.log x • c := by
  have hmem : ∀ u ∈ Ici (0 : ℝ), Real.exp (-u) ∈ Ioc (0 : ℝ) 1 := fun u hu ↦
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
  have hm : Measurable fun u : Ici (0 : ℝ) ↦ (⟨Real.exp (-u), hmem u u.property⟩ : Ioc (0 : ℝ) 1) :=
    (Real.measurable_exp.comp measurable_subtypeVal.neg).subtype_mk
  have hlin := apply_eq_smul_of_map_add_Ici (g := fun u ↦ f (Real.exp (-u))) (hf.comp hm)
    fun u hu v hv ↦ by
      rw [neg_add, Real.exp_add]
      exact hmul _ (hmem u hu) _ (hmem v hv)
  refine ⟨-f (Real.exp (-1)), fun x hx ↦ ?_⟩
  have h := hlin (-Real.log x) (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2))
  simp only [neg_neg, Real.exp_log hx.1] at h
  rw [h, neg_smul, smul_neg]

/-- If the restriction of `f : ℝ → ℝ` to `(0, 1]` is measurable and `f (x * y) = f x + f y` for
all `x, y ∈ (0, 1]`, then there is a real `c` with `f x = c * Real.log x` for all
`x ∈ (0, 1]`. -/
theorem exists_eq_mul_log_of_map_mul_Ioc {f : ℝ → ℝ}
    (hf : Measurable ((Ioc (0 : ℝ) 1).domRestrict f))
    (hmul : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, f (x * y) = f x + f y) :
    ∃ c : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, f x = c * Real.log x := by
  obtain ⟨c, hc⟩ := exists_eq_log_smul_of_map_mul_Ioc hf hmul
  exact ⟨c, fun x hx ↦ by rw [hc x hx, smul_eq_mul, mul_comm]⟩

/-- A function as in `exists_eq_mul_log_of_map_mul_Ioc` vanishes at `1`. -/
example {f : ℝ → ℝ} (hf : Measurable ((Ioc (0 : ℝ) 1).domRestrict f))
    (hmul : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, f (x * y) = f x + f y) : f 1 = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_mul_log_of_map_mul_Ioc hf hmul
  rw [hc 1 ⟨one_pos, le_rfl⟩, Real.log_one, mul_zero]

/-- Let `f : ℝ → E` take values in a real normed space with a measurable space structure that
contains the open sets. If the restriction of `f` to `(0, ∞)` is measurable and
`f (x * y) = f x + f y` for all `x, y > 0`, then there is `c : E` with `f x = Real.log x • c` for
all `x > 0`. -/
theorem exists_eq_log_smul_of_map_mul_Ioi {f : ℝ → E}
    (hf : Measurable ((Ioi (0 : ℝ)).domRestrict f))
    (hmul : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), f (x * y) = f x + f y) :
    ∃ c : E, ∀ x ∈ Ioi (0 : ℝ), f x = Real.log x • c := by
  obtain ⟨c, hc⟩ := exists_eq_log_smul_of_map_mul_Ioc
    (hf.comp (measurable_inclusion Ioc_subset_Ioi_self))
    fun x hx y hy ↦ hmul x hx.1 y hy.1
  refine ⟨c, fun x hx ↦ ?_⟩
  rcases le_total x 1 with h | h
  · exact hc x ⟨hx, h⟩
  · -- `f x + f x⁻¹ = f 1 = 0`, and `x⁻¹` lies in `(0, 1]`.
    have h1 := hmul x hx x⁻¹ (inv_pos.2 hx)
    rw [mul_inv_cancel₀ (ne_of_gt hx), hc 1 ⟨one_pos, le_rfl⟩,
      hc x⁻¹ ⟨inv_pos.2 hx, inv_le_one_of_one_le₀ h⟩, Real.log_one, zero_smul, Real.log_inv,
      neg_smul] at h1
    exact add_neg_eq_zero.1 h1.symm

/-- If the restriction of `f : ℝ → ℝ` to `(0, ∞)` is measurable, `f (x * y) = f x * f y` for all
`x, y > 0`, and `f 1 ≠ 0`, then `f` is a real power on `(0, ∞)`. The condition `f 1 ≠ 0` excludes
only the zero function. -/
theorem exists_eq_rpow_of_map_mul_Ioi {f : ℝ → ℝ}
    (hf : Measurable ((Ioi (0 : ℝ)).domRestrict f))
    (hmul : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), f (x * y) = f x * f y) (h1 : f 1 ≠ 0) :
    ∃ r : ℝ, ∀ x ∈ Ioi (0 : ℝ), f x = x ^ r := by
  have hne : ∀ x ∈ Ioi (0 : ℝ), f x ≠ 0 := fun x hx h0 ↦ h1 <| by
    rw [← mul_inv_cancel₀ (ne_of_gt hx), hmul x hx x⁻¹ (inv_pos.2 hx), h0, zero_mul]
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x := fun x hx ↦ by
    have hs : √x ∈ Ioi (0 : ℝ) := Real.sqrt_pos.2 hx
    rw [← Real.mul_self_sqrt (le_of_lt hx), hmul _ hs _ hs]
    exact mul_self_pos.2 (hne _ hs)
  obtain ⟨r, hr⟩ := exists_eq_log_smul_of_map_mul_Ioi (f := fun x ↦ Real.log (f x))
    (Real.measurable_log.comp hf)
    fun x hx y hy ↦ by rw [hmul x hx y hy, Real.log_mul (hne x hx) (hne y hy)]
  refine ⟨r, fun x hx ↦ ?_⟩
  rw [Real.rpow_def_of_pos hx, ← smul_eq_mul, ← hr x hx, Real.exp_log (hpos x hx)]

/-- If `ψ` is measurable on `(0, ∞)`, vanishes at `1` but not at some `s > 0`, and satisfies
`ψ (k * t) = A k * ψ t + ψ k`, then the factor `A` is a real power, since it is measurable and
multiplicative. -/
private theorem exists_eq_rpow_of_map_mul_eq {ψ A : ℝ → ℝ}
    (hψ : Measurable ((Ioi (0 : ℝ)).domRestrict ψ)) (hψ1 : ψ 1 = 0) {s : ℝ}
    (hs : s ∈ Ioi (0 : ℝ)) (hψs : ψ s ≠ 0)
    (hA : ∀ k ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), ψ (k * t) = A k * ψ t + ψ k) :
    ∃ r : ℝ, ∀ k ∈ Ioi (0 : ℝ), A k = k ^ r := by
  have hAeq : ∀ k ∈ Ioi (0 : ℝ), A k = (ψ (k * s) - ψ k) / ψ s := fun k hk ↦ by
    rw [eq_div_iff hψs, hA k hk s hs, add_sub_cancel_right]
  have hm : Measurable fun k : Ioi (0 : ℝ) ↦ (⟨k * s, mul_pos k.property hs⟩ : Ioi (0 : ℝ)) :=
    (measurable_subtypeVal.mul_const s).subtype_mk
  have hAm : Measurable ((Ioi (0 : ℝ)).domRestrict A) := by
    rw [show (Ioi (0 : ℝ)).domRestrict A = fun k : Ioi (0 : ℝ) ↦ (ψ (k * s) - ψ k) / ψ s from
      funext fun k ↦ hAeq k k.property]
    exact ((hψ.comp hm).sub hψ).div_const _
  refine exists_eq_rpow_of_map_mul_Ioi hAm (fun k hk l hl ↦ ?_) ?_
  · have e := hA (k * l) (mul_pos hk hl) s hs
    rw [mul_assoc, hA k hk (l * s) (mul_pos hl hs), hA l hl s hs, hA k hk l hl] at e
    exact mul_right_cancel₀ hψs (by linarith)
  · rw [hAeq 1 one_pos, one_mul, hψ1, sub_zero, div_self hψs]
    exact one_ne_zero

/-- Let `ψ, A : ℝ → ℝ` satisfy `ψ (k * t) = A k * ψ t + ψ k` for all `k, t > 0`, where the
restriction of `ψ` to `(0, ∞)` is measurable and `ψ 1 = 0`. Then on `(0, ∞)` the function `ψ` is
`t ↦ a * Real.log t` or `t ↦ a * (t ^ r - 1)`. The condition `ψ 1 = 0` excludes only the nonzero
constant functions, and `ψ = 0` is the case `a = 0`. -/
theorem exists_eq_mul_log_or_rpow_of_map_mul_Ioi {ψ A : ℝ → ℝ}
    (hψ : Measurable ((Ioi (0 : ℝ)).domRestrict ψ)) (hψ1 : ψ 1 = 0)
    (hA : ∀ k ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), ψ (k * t) = A k * ψ t + ψ k) :
    (∃ a : ℝ, ∀ t ∈ Ioi (0 : ℝ), ψ t = a * Real.log t) ∨
      ∃ r a : ℝ, ∀ t ∈ Ioi (0 : ℝ), ψ t = a * (t ^ r - 1) := by
  by_cases h0 : ∀ t ∈ Ioi (0 : ℝ), ψ t = 0
  · exact .inl ⟨0, fun t ht ↦ by rw [h0 t ht, zero_mul]⟩
  push Not at h0
  obtain ⟨s, hs, hψs⟩ := h0
  obtain ⟨r, hr⟩ := exists_eq_rpow_of_map_mul_eq hψ hψ1 hs hψs hA
  rcases eq_or_ne r 0 with rfl | hr0
  · -- For exponent `0` the function `ψ` turns products into sums, so it is a logarithm.
    obtain ⟨a, ha⟩ := exists_eq_log_smul_of_map_mul_Ioi hψ
      fun k hk t ht ↦ by rw [hA k hk t ht, hr k hk, Real.rpow_zero, one_mul, add_comm]
    exact .inl ⟨a, fun t ht ↦ by rw [ha t ht, smul_eq_mul, mul_comm]⟩
  · -- Otherwise the symmetry of `ψ (t * s)` in the factors gives `ψ` in terms of `t ^ r`.
    have hs1 : s ≠ 1 := fun h ↦ hψs (h ▸ hψ1)
    have hsr : s ^ r - 1 ≠ 0 := sub_ne_zero.2 fun h ↦
      hr0 ((Real.rpow_right_inj hs hs1).1 (h.trans (Real.rpow_zero s).symm))
    refine .inr ⟨r, ψ s / (s ^ r - 1), fun t ht ↦ ?_⟩
    have e := hA t ht s hs
    rw [mul_comm t s, hA s hs t ht, hr t ht, hr s hs] at e
    rw [div_mul_eq_mul_div, eq_div_iff hsr]
    linarith

end TauCeti
