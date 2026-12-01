/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Complex
public import TauCeti.Analysis.Complex.AppellHumbert.ComplexLattice
public import TauCeti.Analysis.Complex.AppellHumbert.Pullback
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice

/-!
# Theta sections under isogenies of CM lattices

Multiplication by a scalar taking one lattice into another pulls back the normalized
Hermitian form by the degree of the isogeny. At a CM point of order two for a discriminant
`-d` with `d ≡ 7 (mod 8)`, the multiplier of the translated sigma function is the parity
of the integral norm form on the lattice. It therefore pulls back by the same degree,
so a section of degree `k` pulls back to a section of degree `kN`.

The multiplier calculation and section pullback are those of
`New.CMLattice.multiplier_eq_canonicalMultiplier` and `New.CMLattice.comp_mul_mem_sections`
in `Lib/CM/Sigma/ThetaSections.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`.
-/

public section

open Complex TauCeti TauCeti.AppellHumbertData
open scoped Real ComplexConjugate

namespace ZLattice

variable {L M : Submodule ℤ ℂ}

/-- Pulling back the normalized Hermitian form by a scalar multiplies it by the ratio of the
rescaled source covolume to the target covolume. For an isogeny this ratio is its degree. -/
theorem hermitianForm_mul_of_covolume_eq {a : ℂ} {r : ℝ}
    (hL : covolume L ≠ 0) (hM : covolume M ≠ 0)
    (hvol : ‖a‖ ^ 2 * covolume L = r * covolume M) (u v : ℂ) :
    hermitianForm M (a * u) (a * v) = (r : ℂ) * hermitianForm L u v := by
  have hdiv : ‖a‖ ^ 2 / covolume M = r / covolume L := (div_eq_div_iff hM hL).mpr hvol
  have h₁ : a * u * conj (a * v) = (‖a‖ ^ 2 : ℂ) * (u * conj v) := by
    rw [map_mul, ← mul_conj']
    ring
  have h₂ : (‖a‖ ^ 2 : ℂ) / (covolume M : ℂ) = (r : ℂ) / (covolume L : ℂ) := by
    exact_mod_cast hdiv
  calc
    hermitianForm M (a * u) (a * v) = ((‖a‖ ^ 2 : ℂ) / covolume M) * (u * conj v) := by
      rw [hermitianForm_apply, h₁, mul_div_right_comm]
    _ = (r : ℂ) * hermitianForm L u v := by rw [h₂, hermitianForm_apply]; ring

/-- In the translated sigma datum at a half-period `t`, the semicharacter at `l` is the
product of the sigma signs at `2t` and `2t+l`. -/
theorem semichar_sigmaSignData_add_ofAddChar_riemannChar {t : ℂ} (ht : 2 * t ∈ L)
    [DiscreteTopology L] [IsZLattice ℝ L] (l : L) :
    (sigmaSignData L + ofAddChar ((sigmaSignData L).riemannChar t)).semichar l =
      sigmaSign L ⟨2 * t, ht⟩ * sigmaSign L (⟨2 * t, ht⟩ + l) := by
  let D := sigmaSignData L
  let w : L := ⟨2 * t, ht⟩
  have he : π * D.riemannForm w l = 2 * π * D.riemannForm t l := by
    simp only [w, two_mul, map_add, LinearMap.add_apply]
    ring
  have hsq : sigmaSign L w * sigmaSign L w = 1 := by
    by_cases hw : (w : ℂ) / 2 ∈ L
    · simp [sigmaSign_of_div_two_mem hw]
    · simp [sigmaSign_of_div_two_notMem hw]
  have hadd : sigmaSign L (w + l) =
      Circle.exp (2 * π * D.riemannForm t l) * sigmaSign L w * sigmaSign L l := by
    simpa only [he, D, semichar_sigmaSignData] using D.semichar_add_eq_circleExp_mul w l
  simp only [semichar_add, Pi.mul_apply, semichar_ofAddChar, semichar_sigmaSignData,
    riemannChar_apply]
  calc
    _ = (sigmaSign L w * sigmaSign L w) *
        (sigmaSign L l * Circle.exp (2 * π * D.riemannForm t l)) := by rw [hsq, one_mul]
    _ = sigmaSign L w * sigmaSign L (w + l) := by rw [hadd]; ac_rfl

end ZLattice

namespace PeriodPair.IsCMPoint

open ZLattice

variable {L L' : PeriodPair} {d : ℕ} {t t' : ℂ}

-- To test the multiplier at `αl`, apply `β` to the putative period `t + αl/2`.
private theorem semichar_mul_eq_one {α β l : ℂ} {j : ℕ} (ht : 2 * t ∈ L.lattice)
    (hl : l ∈ L.lattice) (hα : α * l ∈ L.lattice)
    (hβ : ∀ {w}, w ∈ L.lattice → β * w ∈ L.lattice) (hβt : β * t ∉ L.lattice)
    (hprod : β * α = 2 * j) :
    (sigmaSignData L.lattice + ofAddChar ((sigmaSignData L.lattice).riemannChar t)).semichar
      ⟨α * l, hα⟩ = 1 := by
  have hnot : (2 * t + α * l) / 2 ∉ L.lattice := by
    intro hmem
    apply hβt
    have h := sub_mem (hβ hmem) (L.lattice.nsmul_mem hl j)
    convert h using 1
    linear_combination -(l / 2) * hprod
  have ht₀ : t ∉ L.lattice := fun hmem ↦ hβt (hβ hmem)
  rw [semichar_sigmaSignData_add_ofAddChar_riemannChar ht,
    sigmaSign_of_div_two_notMem (by simpa using ht₀),
    sigmaSign_of_div_two_notMem hnot, neg_mul_neg, one_mul]

/-- The multiplier of the translated sigma function at a CM point is `(-1)^n`, where the
integer `n` is `‖l‖² √d / (2 covolume Λ)`. No normalization of the lattice is needed. -/
theorem exists_semichar_eq_neg_one_zpow (ht : L.IsCMPoint d t) (hd : d % 8 = 7) (l : L.lattice) :
    ∃ n : ℤ, ‖(l : ℂ)‖ ^ 2 * √(d : ℝ) / (2 * covolume L.lattice) = n ∧
      (sigmaSignData L.lattice + ofAddChar ((sigmaSignData L.lattice).riemannChar t)).semichar l =
        (-1 : Circle) ^ n := by
  let D := sigmaSignData L.lattice
  let χ := D + ofAddChar (D.riemannChar t)
  let u : L.lattice := ⟨cmOmega d * l, ht.cmOmega_mul_mem l.property⟩
  let v : L.lattice := ⟨conj (cmOmega d) * l, ht.conj_cmOmega_mul_mem l.property⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, d + 1 = 8 * j := ⟨(d + 1) / 8, by omega⟩
  have hprod : cmOmega d * conj (cmOmega d) = 2 * (j : ℂ) := by
    have hj' : (d : ℂ) + 1 = 8 * (j : ℂ) := by exact_mod_cast hj
    rw [cmOmega_mul_conj, hj']
    ring
  have hu : χ.semichar u = 1 :=
    semichar_mul_eq_one ht.two_mul_mem l.property u.property ht.conj_cmOmega_mul_mem
      ht.conj_cmOmega_mul_notMem (by rw [mul_comm]; exact hprod)
  have hv : χ.semichar v = 1 :=
    semichar_mul_eq_one ht.two_mul_mem l.property v.property ht.cmOmega_mul_mem
      ht.cmOmega_mul_notMem hprod
  have huv : u + v = l := by
    apply Subtype.ext
    simp only [Submodule.coe_add, u, v, ← add_mul, cmOmega_add_conj, one_mul]
  obtain ⟨n, hn⟩ := χ.exists_riemannForm_eq_intCast u v
  have he : χ.riemannForm u l = χ.riemannForm u v := by
    rw [← huv, Submodule.coe_add, map_add, riemannForm_self, zero_add]
  have hnorm : χ.riemannForm u l = ‖(l : ℂ)‖ ^ 2 * √(d : ℝ) / (2 * covolume L.lattice) := by
    simp only [χ, riemannForm_add, riemannForm_ofAddChar, add_zero, D,
      riemannForm_sigmaSignData_apply, u]
    rw [mul_assoc, mul_conj', ← ofReal_pow, mul_comm (cmOmega d), im_ofReal_mul, im_cmOmega]
    ring
  refine ⟨n, hnorm.symm.trans (he.trans hn), Circle.coe_injective ?_⟩
  simpa only [huv, hu, hv, Circle.coe_zpow, Circle.coe_neg, Circle.coe_one, mul_one] using
    χ.semichar_add_eq_neg_one_zpow_mul u v hn

/-- An isogeny between lattices with CM by the same quadratic order pulls back the
translated sigma datum to its degree multiple. In particular this applies even when the
isogeny degree is even and the isogeny kills the marked point. -/
theorem comap_sigmaSignData_add_ofAddChar_eq_nsmul
    (ht : L.IsCMPoint d t) (ht' : L'.IsCMPoint d t') (hd : d % 8 = 7) {a : ℂ} {N : ℕ}
    (h : IsIsogeny L.lattice L'.lattice a N) :
    (sigmaSignData L'.lattice + ofAddChar ((sigmaSignData L'.lattice).riemannChar t')).comap
        (ContinuousLinearMap.mul ℂ ℂ a) h.mapsTo_mul =
      N • (sigmaSignData L.lattice + ofAddChar ((sigmaSignData L.lattice).riemannChar t)) := by
  have hH := fun u v ↦ hermitianForm_mul_of_covolume_eq
    (covolume_ne_zero L.lattice) (covolume_ne_zero L'.lattice) h.norm_sq_mul_covolume u v
  apply AppellHumbertData.ext
  · refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simp only [form_comap_apply, form_add_ofAddChar, form_nsmul, _root_.smul_apply,
      ContinuousLinearMap.mul_apply', form_sigmaSignData_apply]
    rw [nsmul_eq_mul]
    have he := hH v u
    simp only [hermitianForm_apply, ofReal_natCast] at he
    linear_combination (π : ℂ) * he
  · funext l
    let l' : L'.lattice := ⟨ContinuousLinearMap.mul ℂ ℂ a l, h.mapsTo_mul l.property⟩
    obtain ⟨n, hn, hχ⟩ := ht.exists_semichar_eq_neg_one_zpow hd l
    obtain ⟨n', hn', hχ'⟩ := ht'.exists_semichar_eq_neg_one_zpow hd l'
    have hscale : ‖(l' : ℂ)‖ ^ 2 / covolume L'.lattice =
        N * (‖(l : ℂ)‖ ^ 2 / covolume L.lattice) := by
      apply Complex.ofReal_injective
      simpa only [l', Submodule.coe_mk, ContinuousLinearMap.mul_apply', hermitianForm_self,
        ← ofReal_mul] using hH (l : ℂ) l
    have hnn : (n' : ℝ) = N * (n : ℝ) := by
      rw [← hn', ← hn]
      linear_combination (√(d : ℝ) / 2) * hscale
    have hnn' : n' = (N : ℤ) * n := by exact_mod_cast hnn
    simp only [semichar_comap_apply, semichar_nsmul, Pi.pow_apply]
    rw [hχ', hχ, hnn', mul_comm (N : ℤ), zpow_mul, zpow_natCast]

/-- Pulling a section of degree `k` back along a degree-`N` isogeny of CM lattices gives a
section of degree `kN`. The sections are for the sigma data translated by the CM points. -/
theorem comp_mul_mem_thetaSpace (ht : L.IsCMPoint d t) (ht' : L'.IsCMPoint d t')
    (hd : d % 8 = 7) {a : ℂ} {N k : ℕ} (h : IsIsogeny L.lattice L'.lattice a N)
    {f : ℂ → ℂ}
    (hf : f ∈ (k • (sigmaSignData L'.lattice +
      ofAddChar ((sigmaSignData L'.lattice).riemannChar t'))).thetaSpace) :
    (fun z ↦ f (a * z)) ∈ ((k * N) • (sigmaSignData L.lattice +
      ofAddChar ((sigmaSignData L.lattice).riemannChar t))).thetaSpace := by
  simpa only [Function.comp_def, ContinuousLinearMap.mul_apply', comap_nsmul,
    ht.comap_sigmaSignData_add_ofAddChar_eq_nsmul ht' hd h, smul_smul] using
      AppellHumbertData.comp_mem_thetaSpace _ (ContinuousLinearMap.mul ℂ ℂ a) h.mapsTo_mul hf

end PeriodPair.IsCMPoint
