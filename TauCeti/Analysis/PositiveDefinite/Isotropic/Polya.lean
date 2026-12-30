/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Isotropic.Basic
import TauCeti.Analysis.Convex.Monotone
import TauCeti.Analysis.PositiveDefinite.Isotropic.Triangular

/-!
# Pólya's criterion

A function `f` that is convex, nonincreasing and nonnegative on `[0, ∞)` gives the positive definite
function `x ↦ f |x|` on the line (`ConvexOn.isPositiveDefiniteSub_comp_abs`). In particular a
continuous convex `φ` on `[0, ∞)` with `φ 0 = 1` and a nonnegative limit at infinity is an isotropic
correlation function on the line, `φ ∈ Φ_1 = TauCeti.isotropicClass 1`
(`TauCeti.mem_isotropicClass_one_of_convexOn`). This is **Pólya's criterion**, usually stated for
the limit `0`. It is sufficient and not necessary: `t ↦ exp (-t) * cos t` lies in `Φ_1` and is not
convex.

Such a function is a mixture of the triangular functions `t ↦ (1 - t / a)₊`. Positive definiteness
only concerns the values of `f` at finitely many points `0 ≤ t₁ < ⋯ < tₘ`, and there no integral is
needed: `f` agrees at these points with the sum of a nonnegative constant and nonnegative multiples
of the triangular functions with ranges `t₂, …, tₘ`. The multiples are found from the largest point
downwards. By convexity, `f` lies above the line through its values at two consecutive points to the
left of them, so that each multiple is nonnegative.

## Main statements

* `ConvexOn.isPositiveDefiniteSub_comp_abs`: `x ↦ f |x|` is positive definite on `ℝ` for `f` convex,
  nonincreasing and nonnegative on `[0, ∞)`.
* `TauCeti.mem_isotropicClass_one_of_convexOn`: Pólya's criterion.

## References

* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, (2.20), p. 69.
* N. A. C. Cressie, *Statistics for Spatial Data*, revised ed., Wiley, 1993, p. 86.
-/

public section

open Filter Set
open scoped ComplexOrder NNReal Topology

namespace TauCeti

/-- A function `f` that is convex, nonincreasing and nonnegative on `[0, ∞)` agrees on a finite set
`S` of nonnegative numbers with a function `g` for which `x ↦ g |x|` is positive definite. On the
part of `[0, ∞)` to the left of `S`, the function `g` is affine and at most `f`. -/
private theorem exists_isPositiveDefiniteSub_eqOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    (hanti : AntitoneOn f (Ici 0)) (h0 : ∀ t, 0 ≤ t → 0 ≤ f t) (S : Finset ℝ≥0) :
    ∃ g : ℝ → ℝ, IsPositiveDefiniteSub (fun x : ℝ ↦ (g |x| : ℂ)) ∧ (∀ s ∈ S, g s = f s) ∧
      ∃ a b : ℝ, ∀ u : ℝ≥0, (∀ s ∈ S, u ≤ s) → g u = a + b * u ∧ a + b * u ≤ f u := by
  induction S using Finset.induction_on_min with
  | empty =>
    exact ⟨0, by simpa using isPositiveDefiniteSub_zero (G := ℝ), by simp, 0, 0,
      fun u _ ↦ by simpa using h0 u u.coe_nonneg⟩
  | insert s S hsS ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · -- The largest point: a constant.
      refine ⟨fun _ ↦ f s, isPositiveDefiniteSub_const (by exact_mod_cast h0 s s.coe_nonneg),
        by simp, f s, 0, fun u hus ↦ ?_⟩
      simpa using hanti u.coe_nonneg s.coe_nonneg (NNReal.coe_le_coe.2 (hus s (by simp)))
    obtain ⟨g, hg, hgS, a, b, hab⟩ := ih
    -- `t` is the point next to `s`; the new triangular function has range `t`.
    set t := S.min' hne
    have hst : (s : ℝ) < t := hsS t (S.min'_mem hne)
    have ht : (0 : ℝ) < t := s.coe_nonneg.trans_lt hst
    have hle (u : ℝ≥0) (hu : (u : ℝ) ≤ t) : ∀ r ∈ S, u ≤ r := fun r hr ↦ hu.trans (S.min'_le r hr)
    have hgt : a + b * t = f t := by rw [← (hab t (hle t le_rfl)).1, hgS t (S.min'_mem hne)]
    set w := (f s - (a + b * s)) / (1 - s / t)
    have hst' : 0 < 1 - (s : ℝ) / t := sub_pos.2 ((div_lt_one ht).2 hst)
    have hw : 0 ≤ w := div_nonneg (sub_nonneg.2 (hab s (hle s hst.le)).2) hst'.le
    have hws : w * (1 - s / t) = f s - (a + b * s) := div_mul_cancel₀ _ hst'.ne'
    have htri {u : ℝ≥0} (hut : (u : ℝ) ≤ t) : max (1 - |(u : ℝ)| / t) 0 = 1 - u / t := by
      rw [abs_of_nonneg u.coe_nonneg, max_eq_left (sub_nonneg.2 ((div_le_one ht).2 hut))]
    refine ⟨fun u ↦ g u + w * max (1 - |u| / t) 0, ?_, ?_, a + w, b - w / t, fun u hus ↦ ?_⟩
    · simpa using hg.add ((isPositiveDefiniteSub_triangular ht.le).real_smul hw)
    · intro r hr
      beta_reduce
      rcases Finset.mem_insert.1 hr with rfl | hr
      · rw [(hab r (hle r hst.le)).1, htri hst.le, hws]
        ring
      · have h1 : 1 ≤ |(r : ℝ)| / t := (one_le_div ht).2 <|
          (NNReal.coe_le_coe.2 (S.min'_le r hr)).trans (le_abs_self _)
        rw [max_eq_right (sub_nonpos.2 h1), mul_zero, add_zero, hgS r hr]
    · have hus' : (u : ℝ) ≤ s := hus s (Finset.mem_insert_self s S)
      have hut : (u : ℝ) < t := hus'.trans_lt hst
      refine ⟨?_, ?_⟩
      · beta_reduce
        rw [(hab u (hle u hut.le)).1, htri hut.le]
        ring
      · -- The line through the values at `s` and `t` is below `f` to the left of `s`.
        rcases hus'.eq_or_lt with h | hus'
        · rw [h]
          linear_combination hws
        have hc := hf.slope_mono_adjacent (mem_Ici.2 u.coe_nonneg) (mem_Ici.2 ht.le) hus' hst
        rw [div_le_div_iff₀ (sub_pos.2 hus') (sub_pos.2 hst)] at hc
        have hL : f s * (t - u) = (t - s) * (a + w + (b - w / t) * u) + (s - u) * f t := by
          rw [← hgt, eq_add_of_sub_eq hws.symm]
          field_simp
          ring
        exact le_of_mul_le_mul_left (by linear_combination hc - hL) (sub_pos.2 hst)

/-- **Pólya's criterion, for functions on the line.** If `f` is convex, nonincreasing and
nonnegative on `[0, ∞)`, then `x ↦ f |x|` is positive definite on `ℝ`. Continuity at `0` is not
assumed. -/
theorem _root_.ConvexOn.isPositiveDefiniteSub_comp_abs {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    (hanti : AntitoneOn f (Ici 0)) (h0 : ∀ t, 0 ≤ t → 0 ≤ f t) :
    IsPositiveDefiniteSub fun x : ℝ ↦ (f |x| : ℂ) := by
  refine isPositiveDefiniteSub_iff_forall_sum_nonneg.2 fun n c v ↦ ?_
  obtain ⟨g, hg, hgf, -⟩ := exists_isPositiveDefiniteSub_eqOn hf hanti h0
    (Finset.univ.image fun p : Fin n × Fin n ↦ Real.nnabs (v p.1 - v p.2))
  have h (i j : Fin n) : g |v i - v j| = f |v i - v j| := by
    simpa using hgf _ (Finset.mem_image_of_mem (fun p : Fin n × Fin n ↦
      Real.nnabs (v p.1 - v p.2)) (Finset.mem_univ (i, j)))
  simpa only [h] using hg.sum_nonneg c v

/-- **Pólya's criterion.** Let `φ` be continuous and convex on `[0, ∞)` with `φ 0 = 1` and a limit
`c ≥ 0` at infinity, for instance `c = 0`. Then `φ` is an isotropic correlation function on the
line, `φ ∈ Φ_1`. -/
theorem mem_isotropicClass_one_of_convexOn {φ : ℝ → ℝ} {c : ℝ} (hcont : ContinuousOn φ (Ici 0))
    (hconv : ConvexOn ℝ (Ici 0) φ) (h0 : φ 0 = 1) (hc : 0 ≤ c) (hlim : Tendsto φ atTop (𝓝 c)) :
    φ ∈ isotropicClass 1 := by
  have hanti : AntitoneOn φ (Ici 0) :=
    hconv.antitoneOn_of_isBoundedUnder (IsUpperSet.Ici 0) hlim.isBoundedUnder_le
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ φ t := hc.trans <| le_of_tendsto hlim <| by
    filter_upwards [eventually_ge_atTop t] with u hu using hanti ht (ht.trans hu) hu
  refine mem_isotropicClass.2 ⟨hcont, h0, ?_⟩
  convert (hconv.isPositiveDefiniteSub_comp_abs hanti hnonneg).comp_addMonoidHom
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.toAddMonoidHom using 3 with x
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

end TauCeti
