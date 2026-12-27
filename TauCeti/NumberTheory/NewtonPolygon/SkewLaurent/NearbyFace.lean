/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.DenselyOrdered
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic

/-!
# Newton faces at nearby geometric slopes

Let `P` be a skew Laurent operator with a coefficient of finite valuation. Tilting the lower
supporting line at a geometric slope `σ` slightly about one of its contact points leaves that
point as the only contact point. At every geometric slope slightly above `σ`, the Newton face of
`P` is therefore the last contact index of its face at `σ`, and at every geometric slope slightly
below `σ` it is the first. In particular a slope with a face of positive length is isolated, and
its multiplicity can be read off from the faces just above and just below it.

## Main results

* `SkewMonoidAlgebra.eventually_nhdsGT_newtonFace_eq_singleton_csSup` and
  `SkewMonoidAlgebra.eventually_nhdsLT_newtonFace_eq_singleton_csInf`: at geometric slopes just
  above (below) `σ`, the Newton face is the last (first) contact index of the face at `σ`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1.
-/

public section

open Filter Multiplicative TauCeti Topology

namespace SkewMonoidAlgebra

variable {K : Type*} [Ring K] {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
  {v : AddValuation K (WithTop ℝ)} {σ : ℝ}

/-- Tilting the supporting line at `σ` about the contact point `a` to the slope `γ` leaves `a` as
the only contact point, provided the tilt moves the other contact points of the face at `σ`
strictly upwards and does not reach any other coefficient point. -/
private theorem newtonFace_eq_singleton_of_tilt {γ c : ℝ} {a : ℤ}
    (hc : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = c)
    (ha : a ∈ P.newtonFace v σ)
    (hface : ∀ i ∈ P.newtonFace v σ, i ≠ a → (γ - σ) * ((i : ℝ) - a) < 0)
    (hout : ∀ i ∉ P.newtonFace v σ, v (P.coeff (ofAdd i)) ≠ ⊤ →
      ((c + σ * i + (γ - σ) * ((i : ℝ) - a) : ℝ) : WithTop ℝ) < v (P.coeff (ofAdd i))) :
    P.newtonFace v γ = {a} := by
  have hline (i : ℤ) : c + (σ - γ) * a + γ * i = c + σ * i + (γ - σ) * ((i : ℝ) - a) := by ring
  have hmem (i : ℤ) := mem_newtonFace_iff_of_intSupportingValue_eq (i := i) hc
  have ha' : v (P.coeff (ofAdd a)) = ((c + (σ - γ) * a + γ * a : ℝ) : WithTop ℝ) := by
    rw [(hmem a).mp ha, hline, sub_self, mul_zero, add_zero]
  have hle (i : ℤ) : ((c + (σ - γ) * a + γ * i : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd i)) := by
    rw [hline]
    by_cases hi : i ∈ P.newtonFace v σ
    · rw [(hmem i).mp hi, WithTop.coe_le_coe]
      rcases eq_or_ne i a with rfl | hia
      · simp
      · linarith [hface i hi hia]
    by_cases htop : v (P.coeff (ofAdd i)) = ⊤
    · simp [htop]
    exact (hout i hi htop).le
  have hc' := intSupportingValue_eq_of_forall_le_of_eq hle ha'
  ext i
  rw [mem_newtonFace_iff_of_intSupportingValue_eq hc', Set.mem_singleton_iff, hline]
  refine ⟨fun hi ↦ by_contra fun hia ↦ ?_, fun hia ↦ by rw [hia, ← hline, ha']⟩
  by_cases hiF : i ∈ P.newtonFace v σ
  · rw [(hmem i).mp hiF, WithTop.coe_eq_coe] at hi
    linarith [hface i hiF hia]
  · exact (hout i hiF (by rw [hi]; exact WithTop.coe_ne_top)).ne hi.symm

/-- Near `σ`, the tilted supporting line through a fixed point `a` stays strictly below every
coefficient point of finite height off the face at `σ`. -/
private theorem eventually_forall_lt_of_notMem_newtonFace {c : ℝ}
    (hc : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = c) (a : ℤ) :
    ∀ᶠ γ in 𝓝 σ, ∀ i ∉ P.newtonFace v σ, v (P.coeff (ofAdd i)) ≠ ⊤ →
      ((c + σ * i + (γ - σ) * ((i : ℝ) - a) : ℝ) : WithTop ℝ) < v (P.coeff (ofAdd i)) := by
  set I := {i : ℤ | v (P.coeff (ofAdd i)) ≠ ⊤ ∧ i ∉ P.newtonFace v σ}
  have hI : I.Finite := (P.support.finite_toSet.image toAdd).subset fun i hi ↦
    ⟨ofAdd i, mem_support_iff.mpr fun h ↦ hi.1 (by simp [h]), rfl⟩
  have hev : ∀ᶠ γ in 𝓝 σ, ∀ i ∈ I,
      ((c + σ * i + (γ - σ) * ((i : ℝ) - a) : ℝ) : WithTop ℝ) < v (P.coeff (ofAdd i)) := by
    refine hI.eventually_all.mpr fun i ⟨htop, hiF⟩ ↦ ?_
    rw [← WithTop.coe_untop₀_of_ne_top htop]
    have hlt : c + σ * i < (v (P.coeff (ofAdd i))).untop₀ := by
      have hle := coe_le_intSupportingValue_iff.mp hc.ge i
      rw [← WithTop.coe_untop₀_of_ne_top htop, WithTop.coe_le_coe] at hle
      refine lt_of_le_of_ne hle fun h ↦ hiF ?_
      rw [mem_newtonFace_iff_of_intSupportingValue_eq hc, ← WithTop.coe_untop₀_of_ne_top htop, h]
    have ht : Tendsto (fun γ : ℝ ↦ c + σ * i + (γ - σ) * ((i : ℝ) - a)) (𝓝 σ)
        (𝓝 (c + σ * i)) := by
      have hcont : Continuous fun γ : ℝ ↦ c + σ * i + (γ - σ) * ((i : ℝ) - a) := by fun_prop
      simpa using hcont.tendsto σ
    filter_upwards [ht.eventually_lt_const hlt] with γ hγ
    exact WithTop.coe_lt_coe.mpr hγ
  filter_upwards [hev] with γ hγ i hiF htop
  exact hγ i ⟨htop, hiF⟩

/-- At every geometric slope slightly above `σ`, the Newton face of an operator with a coefficient
of finite valuation is the last contact index of its face at `σ`. -/
theorem eventually_nhdsGT_newtonFace_eq_singleton_csSup (hP : ∃ i, v (P.coeff i) ≠ ⊤)
    (σ : ℝ) : ∀ᶠ γ in 𝓝[>] σ, P.newtonFace v γ = {sSup (P.newtonFace v σ)} := by
  obtain ⟨-, hu⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top hP σ
  obtain ⟨c, hc, -⟩ := mem_newtonFace.mp hu.1
  filter_upwards [(eventually_forall_lt_of_notMem_newtonFace hc _).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with γ hγ hσγ
  refine newtonFace_eq_singleton_of_tilt hc hu.1 (fun i hi hne ↦ ?_) hγ
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hσγ)
    (sub_neg.mpr (Int.cast_lt.mpr (lt_of_le_of_ne (hu.2 hi) hne)))

/-- At every geometric slope slightly below `σ`, the Newton face of an operator with a coefficient
of finite valuation is the first contact index of its face at `σ`. -/
theorem eventually_nhdsLT_newtonFace_eq_singleton_csInf (hP : ∃ i, v (P.coeff i) ≠ ⊤)
    (σ : ℝ) : ∀ᶠ γ in 𝓝[<] σ, P.newtonFace v γ = {sInf (P.newtonFace v σ)} := by
  obtain ⟨hl, -⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top hP σ
  obtain ⟨c, hc, -⟩ := mem_newtonFace.mp hl.1
  filter_upwards [(eventually_forall_lt_of_notMem_newtonFace hc _).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with γ hγ hγσ
  refine newtonFace_eq_singleton_of_tilt hc hl.1 (fun i hi hne ↦ ?_) hγ
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hγσ)
    (sub_pos.mpr (Int.cast_lt.mpr (lt_of_le_of_ne (hl.2 hi) hne.symm)))

end SkewMonoidAlgebra
