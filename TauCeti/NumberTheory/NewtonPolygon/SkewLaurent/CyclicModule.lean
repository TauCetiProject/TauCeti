/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.DenselyOrdered
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Factorization
public import TauCeti.RingTheory.LaurentSeries.Valuation.Rescale
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Division
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Quotient
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# Newton slopes of cyclic difference modules

A difference module with a cyclic vector is a cyclic left module `D ⧸ D P` over the skew Laurent
operator ring `D = K[Φ, Φ⁻¹; σ]`. This file shows that the Newton slope multiplicities of `P`
depend only on the module and not on the chosen presentation: if `D ⧸ D P` and `D ⧸ D Q` are
isomorphic left `D`-modules, then `P` and `Q` have the same multiplicity at every geometric
slope. Here `K` is a division ring with a sequentially complete valuation preserved by the action
of `ℤ`, as for formal Laurent series with the `q`-rescaling. The slopes of a difference module
can therefore be read off from any cyclic presentation.

The proof compares the two presentations at a geometric slope `γ` that is not a slope of either
operator. There the threshold factorization `P = A * R` separates the slopes of `P` above `γ`,
carried by `A`, from those below `γ`, carried by `R`. The submodule `D R ⧸ D P ≅ D ⧸ D A` is
preserved by every isomorphism, because no nonzero element of `D ⧸ D R'` is killed by `A` when
the slopes of `A` lie above `γ` and those of `R'` lie below it. So `D ⧸ D R ≅ D ⧸ D R'`, and the
support widths of `R` and `R'` agree. This width counts the slopes of `P` below `γ` with
multiplicity. Taking `γ` just above and just below a given slope recovers its multiplicity.

## Main results

* `SkewMonoidAlgebra.eventually_nhdsGT_newtonFace_eq_singleton_csSup` and
  `SkewMonoidAlgebra.eventually_nhdsLT_newtonFace_eq_singleton_csInf`: at geometric slopes just
  above (below) `σ`, the Newton face is the last (first) contact index of the face at `σ`.
* `SkewMonoidAlgebra.mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace`: if every slope of
  `A` lies above `γ` and every slope of `R` lies below `γ`, then `A * U ∈ D R` forces
  `U ∈ D R`, that is, `A` kills no nonzero element of `D ⧸ D R`.
* `SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_of_linearEquiv`: isomorphic cyclic modules
  `D ⧸ D P ≅ D ⧸ D Q` give `P` and `Q` the same Newton slope multiplicities.
* `SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_of_linearEquiv_laurentSeries`: the same over
  formal Laurent series `k⸨X⸩` with the `q`-rescaling.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2.1–2.2.2.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public section

open Filter Multiplicative TauCeti Topology

namespace SkewMonoidAlgebra

section NearbyFace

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

end NearbyFace

section DivisionRing

variable {L : Type*} [DivisionRing L] [MulSemiringAction (Multiplicative ℤ) L]
  {v : AddValuation L (WithTop ℝ)}

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

/-- An operator with no terms above `d` and Newton face `{d}` at `γ` generates the same left ideal
as a monic operator supported in `[0, n]` with nonzero constant coefficient and Newton face
`{n}` at `γ`. -/
private theorem exists_monic_span_singleton_eq
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {R : D} {γ : ℝ} {d : ℤ}
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRf : R.newtonFace v γ = {d}) :
    ∃ (n : ℕ) (R' : D), Ideal.span {R'} = Ideal.span {R} ∧ R'.coeff (ofAdd (n : ℤ)) = 1 ∧
      (∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → R'.coeff (ofAdd i) = 0) ∧ R'.coeff (ofAdd 0) ≠ 0 ∧
      R'.newtonFace v γ = {(n : ℤ)} := by
  have hR0 := ne_zero_of_newtonFace_eq_singleton hRf
  obtain ⟨u, hmonic, hwin, h₀⟩ := exists_unit_mul_monic hR0
  obtain ⟨a, c, hc, hu⟩ := (degWidth_eq_zero_iff_exists_single u.ne_zero).mp
    (degWidth_eq_zero_of_isUnit u.isUnit)
  have hface : ((u : D) * R).newtonFace v γ = {d + a.toAdd} := by
    rw [hu, newtonFace_single_mul hv R γ a (v.ne_top_iff.mpr hc), hRf, Set.image_singleton]
  have hd : d + a.toAdd = R.degWidth := by
    have hle : d + a.toAdd ≤ R.degWidth := by
      by_contra! hlt
      exact coeff_ne_zero_of_mem_newtonFace (hface ▸ Set.mem_singleton _) (hwin _ (.inr hlt))
    have hge : (R.degWidth : ℤ) - a.toAdd ≤ d := by
      by_contra! hlt
      have hn := hmonic
      rw [hu, coeff_single_mul_ofAdd, hRs _ hlt, smul_zero, mul_zero] at hn
      exact zero_ne_one hn
    omega
  exact ⟨R.degWidth, u * R, Ideal.span_singleton_mul_left_unit u.isUnit R, hmonic, hwin, h₀,
    hd ▸ hface⟩

/-- If `Y * R = A * U`, where `A` and `U` are nonzero without negative terms and `R` has no
negative terms, a nonzero constant coefficient and Newton face `{n}` at `γ`, then the Newton face
of `A * U` at `γ` contains an index at least `n`: the last contact index of `Y` is at least the
least exponent of `Y`, which is nonnegative. -/
private theorem exists_le_mem_newtonFace_of_mul_eq
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {A R U Y : D} {γ : ℝ} {n : ℕ}
    (hAs : ∀ i : ℤ, i < 0 → A.coeff (ofAdd i) = 0) (hA0 : A ≠ 0)
    (hRs : ∀ i : ℤ, i < 0 → R.coeff (ofAdd i) = 0) (hR₀ : R.coeff (ofAdd 0) ≠ 0)
    (hRf : R.newtonFace v γ = {(n : ℤ)})
    (hUs : ∀ i : ℤ, i < 0 → U.coeff (ofAdd i) = 0) (hU0 : U ≠ 0) (hY : Y * R = A * U) :
    ∃ k : ℤ, (n : ℤ) ≤ k ∧ k ∈ (A * U).newtonFace v γ := by
  have hR0 : R ≠ 0 := ne_zero_of_newtonFace_eq_singleton hRf
  have hY0 : Y ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hA0 hU0 (by rw [← hY, zero_mul])
  have hinf (P : D) (hP : P ≠ 0) (hPs : ∀ i : ℤ, i < 0 → P.coeff (ofAdd i) = 0) :
      0 ≤ P.laurentInfDegree := by
    by_contra! hlt
    exact coeff_laurentInfDegree_ne_zero hP (hPs _ hlt)
  have hRinf : R.laurentInfDegree = 0 := le_antisymm
    (laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero hR₀).1 (hinf R hR0 hRs)
  have hYinf : 0 ≤ Y.laurentInfDegree := by
    have h := congrArg laurentInfDegree hY
    rw [laurentInfDegree_mul hY0 hR0, laurentInfDegree_mul hA0 hU0, hRinf] at h
    linarith [hinf A hA0 hAs, hinf U hU0 hUs]
  obtain ⟨hlY, huY⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hY0 v γ
  have hk := (isLeast_add_and_isGreatest_add_newtonFace_mul hv hlY huY
    (hRf ▸ isLeast_singleton) (hRf ▸ isGreatest_singleton)).2.1
  rw [hY] at hk
  refine ⟨_, ?_, hk⟩
  have := (laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero
    (coeff_ne_zero_of_mem_newtonFace huY.1)).1
  omega

/-- The core of `mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace`, for `A` with constant
coefficient one and `R` monic supported in `[0, n]` with nonzero constant coefficient: an operator
`U` supported in `[0, n)` with `A * U ∈ D R` vanishes. Write `A * U = U + α * U`. The term `α * U`
lies strictly above the supporting line of `U` at `γ`, so the supporting line of `A * U` is no
higher than that of `U`. At a contact index `k ≥ n` of `A * U` only `α * U` contributes, which is
impossible. -/
private theorem eq_zero_of_mul_mem_span_singleton_of_window
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {A R U : D} {γ : ℝ} {n : ℕ}
    (hAs : ∀ i : ℤ, i < 0 → A.coeff (ofAdd i) = 0) (hA₁ : A.coeff (ofAdd 0) = 1)
    (hAf : A.newtonFace v γ = {0})
    (hRs : ∀ i : ℤ, i < 0 → R.coeff (ofAdd i) = 0) (hR₀ : R.coeff (ofAdd 0) ≠ 0)
    (hRf : R.newtonFace v γ = {(n : ℤ)})
    (hU : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → U.coeff (ofAdd i) = 0) (h : A * U ∈ Ideal.span {R}) :
    U = 0 := by
  by_contra hU0
  obtain ⟨ε, hε, hα⟩ := exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton hAf hA₁
  obtain ⟨i₀, hi₀⟩ := newtonFace_nonempty hU0 v γ
  obtain ⟨c, hc, hci₀⟩ := mem_newtonFace.mp hi₀
  have hαU := isTiltedBound_mul hv hα (isTiltedBound_iff_coe_le_intSupportingValue.mpr hc.ge)
  have hsplit (i : ℤ) : (A * U).coeff (ofAdd i) =
      U.coeff (ofAdd i) + ((A - single (ofAdd 0) 1) * U).coeff (ofAdd i) := by
    rw [sub_mul, ofAdd_zero, ← one_def, one_mul, coeff_sub, sub_apply, add_sub_cancel]
  have hαle (i : ℤ) : ((-γ * (0 : ℤ) + ε + c + γ * i : ℝ) : WithTop ℝ) ≤
      v (((A - single (ofAdd 0) 1) * U).coeff (ofAdd i)) := hαU.le i
  have hi₀v : v ((A * U).coeff (ofAdd i₀)) = ((c + γ * i₀ : ℝ) : WithTop ℝ) := by
    rw [hsplit, v.map_add_eq_of_lt_left, hci₀]
    exact hci₀ ▸ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by push_cast; linarith)) (hαle i₀)
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨k, hkn, hk⟩ := exists_le_mem_newtonFace_of_mul_eq hv hAs (by rintro rfl; simp at hA₁)
    hRs hR₀ hRf (fun i hi ↦ hU i (.inl hi)) hU0 hY
  obtain ⟨c', hc', hck⟩ := mem_newtonFace.mp hk
  have hc'c : c' ≤ c := by
    have := coe_le_intSupportingValue_iff.mp hc'.ge i₀
    rw [hi₀v, WithTop.coe_le_coe] at this
    linarith
  have hgk : (A * U).coeff (ofAdd k) = ((A - single (ofAdd 0) 1) * U).coeff (ofAdd k) := by
    rw [hsplit, hU k (.inr hkn), zero_add]
  have hαk := hαle k
  rw [← hgk, hck, WithTop.coe_le_coe] at hαk
  push_cast at hαk
  linarith

/-- **No solutions across a slope threshold.** Let every slope of `A` lie above the geometric
slope `γ` and every slope of `R` below it, in the normalized form produced by threshold
factorization: `A` has no terms below `0` and Newton face `{0}` at `γ`, and `R` has no terms
above `d` and Newton face `{d}` at `γ`. If `A * U` lies in the left ideal `D R`, so does `U`.
Equivalently, `A` kills no nonzero element of `D ⧸ D R`. No completeness of the valuation is
needed. -/
theorem mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {A R U : D} {γ : ℝ} {d : ℤ}
    (hAs : ∀ i : ℤ, i < 0 → A.coeff (ofAdd i) = 0) (hAf : A.newtonFace v γ = {0})
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRf : R.newtonFace v γ = {d})
    (h : A * U ∈ Ideal.span {R}) : U ∈ Ideal.span {R} := by
  obtain ⟨n, R', hspan, hmonic, hwin, h₀, hR'f⟩ := exists_monic_span_singleton_eq hv hRs hRf
  rw [← hspan] at h ⊢
  -- Normalize the constant coefficient of `A` to one.
  have hA₀ : A.coeff 1 ≠ 0 := by
    have h0 := coeff_ne_zero_of_mem_newtonFace (hAf ▸ Set.mem_singleton (0 : ℤ))
    rwa [ofAdd_zero] at h0
  set A' : D := single 1 (A.coeff 1)⁻¹ * A
  have hA's (i : ℤ) (hi : i < 0) : A'.coeff (ofAdd i) = 0 := by
    simp [A', hAs i hi]
  have hA'₁ : A'.coeff (ofAdd 0) = 1 := by
    simp [A', inv_mul_cancel₀ hA₀]
  have hA'f : A'.newtonFace v γ = {0} := by
    rw [newtonFace_single_mul hv A γ 1 (v.ne_top_iff.mpr (inv_ne_zero hA₀)), hAf]
    simp
  -- Divide `U` by `R'` and show that the remainder vanishes.
  obtain ⟨X, U₀, hXU, hU₀⟩ := exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hmonic hwin
    h₀.isUnit U
  have hmem : A' * U₀ ∈ Ideal.span {R'} := by
    have h₁ : A' * U ∈ Ideal.span {R'} := by
      simpa only [A', mul_assoc] using Ideal.mul_mem_left _ (single 1 (A.coeff 1)⁻¹) h
    have h₂ : A' * X * R' ∈ Ideal.span {R'} :=
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self R')
    have hsub : A' * U₀ = A' * U - A' * X * R' := by
      rw [hXU, mul_add, ← mul_assoc, add_sub_cancel_left]
    exact hsub ▸ Ideal.sub_mem _ h₁ h₂
  rw [eq_zero_of_mul_mem_span_singleton_of_window hv hA's hA'₁ hA'f
    (fun i hi ↦ hwin i (.inl hi)) h₀ hR'f hU₀ hmem, add_zero] at hXU
  exact hXU ▸ Ideal.mul_mem_left _ X (Ideal.mem_span_singleton_self R')

/-- For a threshold factorization `A * R = P` with `A` of constant coefficient nonzero and no
negative terms, and `R` with top coefficient at `d`, the support width of `R` is `d` minus the
least exponent of `P`. -/
private theorem natCast_degWidth_eq_sub_laurentInfDegree {A R P : D} {d : ℤ} (hAR : A * R = P)
    (hAs : ∀ i : ℤ, i < 0 → A.coeff (ofAdd i) = 0) (hA₀ : A.coeff (ofAdd 0) ≠ 0)
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRd : R.coeff (ofAdd d) = 1) :
    (R.degWidth : ℤ) = d - P.laurentInfDegree := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA₀
  have hR0 : R ≠ 0 := by rintro rfl; simp at hRd
  have hsup : R.laurentSupDegree = d := (laurentSupDegree_eq_iff hR0).mpr ⟨by simp [hRd], hRs⟩
  have hinf : A.laurentInfDegree = 0 := (laurentInfDegree_eq_iff hA0).mpr ⟨hA₀, hAs⟩
  rw [← hAR, laurentInfDegree_mul hA0 hR0, hinf, zero_add, degWidth_eq_toNat_sub, hsup,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hsup ▸ R.laurentInfDegree_le_laurentSupDegree))]

/-- At a geometric slope `γ` that is not a slope of `P` or `Q`, isomorphic cyclic modules
`D ⧸ D P ≅ D ⧸ D Q` have the same number of slopes below `γ`, counted with multiplicity: the
contact index at `γ` minus the least exponent. -/
private theorem sub_laurentInfDegree_eq_of_linearEquiv (hcomplete : v.IsSeqComplete)
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) {γ : ℝ} {d d' : ℤ}
    (hP : P.newtonFace v γ = {d}) (hQ : Q.newtonFace v γ = {d'}) :
    d - P.laurentInfDegree = d' - Q.laurentInfDegree := by
  obtain ⟨⟨A, R⟩, ⟨hAR, hAs, hAf, hRs, hRd, hRf⟩, -⟩ :=
    existsUnique_mul_of_newtonFace_eq_singleton hcomplete hv P γ d hP
  obtain ⟨⟨A', R'⟩, ⟨hAR', hA's, hA'f, hR's, hR'd, hR'f⟩, -⟩ :=
    existsUnique_mul_of_newtonFace_eq_singleton hcomplete hv Q γ d' hQ
  dsimp only at hAR hAs hAf hRs hRd hRf hAR' hA's hA'f hR's hR'd hR'f
  obtain ⟨U, U', hU, hU', hUU', hU'U⟩ := Submodule.nonempty_quotSpanSingleton_linearEquiv_iff.mp ⟨e⟩
  have hPR : Ideal.span {P} ≤ Ideal.span {R} := hAR ▸ Submodule.span_singleton_mul_le A R
  have hQR' : Ideal.span {Q} ≤ Ideal.span {R'} := hAR' ▸ Submodule.span_singleton_mul_le A' R'
  -- The submodule `D R ⧸ D P` is carried into `D R' ⧸ D Q`, and conversely.
  have hRU : R * U ∈ Ideal.span {R'} :=
    mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace hv hAs hAf hR's hR'f
      (by rw [← mul_assoc, hAR]; exact hQR' hU)
  have hR'U' : R' * U' ∈ Ideal.span {R} :=
    mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace hv hA's hA'f hRs hRf
      (by rw [← mul_assoc, hAR']; exact hPR hU')
  have hw := degWidth_eq_of_linearEquiv
    (Submodule.quotSpanSingletonEquivOfMulMem hRU hR'U' (hPR hUU') (hQR' hU'U))
  have hA₀ : A.coeff (ofAdd 0) ≠ 0 :=
    coeff_ne_zero_of_mem_newtonFace (hAf ▸ Set.mem_singleton (0 : ℤ))
  have hA'₀ : A'.coeff (ofAdd 0) ≠ 0 :=
    coeff_ne_zero_of_mem_newtonFace (hA'f ▸ Set.mem_singleton (0 : ℤ))
  rw [← natCast_degWidth_eq_sub_laurentInfDegree hAR hAs hA₀ hRs hRd,
    ← natCast_degWidth_eq_sub_laurentInfDegree hAR' hA's hA'₀ hR's hR'd, hw]

/-- An operator of support width zero has no Newton slopes. -/
private theorem newtonSlopeMultiplicity_eq_zero_of_degWidth_eq_zero
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {P : D} (hP : P.degWidth = 0)
    (σ : ℝ) : P.newtonSlopeMultiplicity v σ = 0 := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact newtonSlopeMultiplicity_zero v σ
  · exact newtonSlopeMultiplicity_eq_zero_of_isUnit hv
      (isUnit_iff_ne_zero_and_degWidth_eq_zero.mpr ⟨hP0, hP⟩)

/-- **Slopes of a cyclic module do not depend on its presentation.** Over a division ring with a
sequentially complete valuation preserved by the action of `ℤ`, if the cyclic left modules
`D ⧸ D P` and `D ⧸ D Q` over the skew Laurent operator ring are isomorphic, then `P` and `Q` have
the same multiplicity at every geometric slope. -/
theorem newtonSlopeMultiplicity_eq_of_linearEquiv (hcomplete : v.IsSeqComplete)
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  have hw := degWidth_eq_of_linearEquiv e
  by_cases h0 : P = 0 ∨ Q = 0
  · have hPw : P.degWidth = 0 := by
      rcases h0 with rfl | rfl
      exacts [degWidth_zero, hw.trans degWidth_zero]
    rw [newtonSlopeMultiplicity_eq_zero_of_degWidth_eq_zero hv hPw,
      newtonSlopeMultiplicity_eq_zero_of_degWidth_eq_zero hv (hw ▸ hPw)]
  push Not at h0
  obtain ⟨hP, hQ⟩ := h0
  have hP' := exists_valuation_coeff_ne_top hP v
  have hQ' := exists_valuation_coeff_ne_top hQ v
  obtain ⟨γ₂, hP₂, hQ₂⟩ := ((eventually_nhdsGT_newtonFace_eq_singleton_csSup hP' σ).and
    (eventually_nhdsGT_newtonFace_eq_singleton_csSup hQ' σ)).exists
  obtain ⟨γ₁, hP₁, hQ₁⟩ := ((eventually_nhdsLT_newtonFace_eq_singleton_csInf hP' σ).and
    (eventually_nhdsLT_newtonFace_eq_singleton_csInf hQ' σ)).exists
  have h₂ := sub_laurentInfDegree_eq_of_linearEquiv hcomplete hv e hP₂ hQ₂
  have h₁ := sub_laurentInfDegree_eq_of_linearEquiv hcomplete hv e hP₁ hQ₁
  rw [newtonSlopeMultiplicity_def, newtonSlopeMultiplicity_def]
  congr 1
  omega

end DivisionRing

open LaurentSeries in
open scoped LaurentSeries in
/-- Over `k⸨X⸩` with the valuation `LaurentSeries.realAddVal k` and the rescaling action
`TauCeti.LaurentSeries.zpowersRescaleAction q`, isomorphic cyclic modules `D ⧸ D P ≅ D ⧸ D Q`
give `P` and `Q` the same Newton slope multiplicities. -/
theorem newtonSlopeMultiplicity_eq_of_linearEquiv_laurentSeries {k : Type*} [Field k] (q : kˣ)
    {P Q : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ)} :
    letI := TauCeti.LaurentSeries.zpowersRescaleAction q
    ((SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ) ⧸ Ideal.span {P}) ≃ₗ[SkewMonoidAlgebra k⸨X⸩
      (Multiplicative ℤ)] (SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ) ⧸ Ideal.span {Q})) →
      ∀ σ : ℝ, P.newtonSlopeMultiplicity (realAddVal k) σ =
        Q.newtonSlopeMultiplicity (realAddVal k) σ := by
  let _ := TauCeti.LaurentSeries.zpowersRescaleAction q
  exact newtonSlopeMultiplicity_eq_of_linearEquiv (isSeqComplete_realAddVal k)
    (realAddVal_zpowersRescaleAction_smul q)

end SkewMonoidAlgebra
