/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.MeasureTheory.Integral.Kernel.Volterra.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smoothness of the Volterra resolvent kernel in its second variable

Let `K` be a kernel of class `Cⁿ` on the triangle `D = {(t, s) | 0 ≤ s ≤ t ≤ T}` and let `R` be
its resolvent kernel, the continuous solution on `D` of
`R(t, s) = K(t, s) + ∫ₛᵗ K(t, v) R(v, s) dv`. For every `t ∈ (0, T]` the function `s ↦ R(t, s)`
is of class `Cⁿ` on `[0, t]`, and its derivatives of order at most `n` are continuous on the
whole triangle, so they are bounded uniformly in `t`.

This uniform bound is what the error analysis of collocation methods for Volterra equations
needs. The error of the iterated collocation solution at a mesh point `t` is
`∫₀ᵗ R(t, s) δ(s) ds`, where the defect `δ` vanishes at the collocation points. Each cell of the
mesh then contributes a small integral, provided `s ↦ R(t, s)` has bounded derivatives of high
order on the cell, with a bound that does not depend on the mesh point `t`.

The proof differentiates the second resolvent equation `R(t, s) = K(t, s) + ∫ₛᵗ R(t, v) K(v, s) dv`
in `s`. Differentiating in the lower limit gives
`∂ₛ ∫ₛᵗ R(t, v) B(v, s) dv = ∫ₛᵗ R(t, v) ∂₂B(v, s) dv - R(t, s) B(s, s)`
(`TauCeti.hasDerivWithinAt_integral_mul_volterra_lower`). The right side involves `R` itself and
no derivative of `R`, while `∂₂B` has one derivative less than `B`. An induction on the number of
derivatives, with the kernel `B` varying, shows that `R` has `n` derivatives in `s` that are
continuous on the triangle.

## Main results

* `TauCeti.exists_continuousOn_iteratedDerivWithin_volterra_resolvent`: the derivatives of order
  at most `n` of `s ↦ R(t, s)` on `[0, t]` are the restrictions of functions continuous on the
  triangle.
* `TauCeti.contDiffOn_volterra_resolvent`: `s ↦ R(t, s)` is of class `Cⁿ` on `[0, t]`.
* `TauCeti.exists_abs_iteratedDerivWithin_volterra_resolvent_le`: these derivatives are bounded
  uniformly in `t ∈ (0, T]`.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Definition 2.1.1 and Theorem 2.1.2, p. 56, the
  resolvent equations (2.1.9), p. 55, and the proof of Theorem 2.2.6, p. 98, which uses the
  smoothness of the resolvent kernel.
-/

public section

open Set

namespace TauCeti

variable {T : ℝ}

/-- `HasContSndDeriv T j F`: the function `F` has `j` successive derivatives in its second
variable on the triangle `volterraTriangle T`. The derivative at `(t, s)` is taken within
`[0, t]`, and each derivative is continuous on the triangle. -/
private def HasContSndDeriv (T : ℝ) : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, F => ContinuousOn (Function.uncurry F) (volterraTriangle T)
  | j + 1, F => ContinuousOn (Function.uncurry F) (volterraTriangle T) ∧
      ∃ F' : ℝ → ℝ → ℝ, HasContSndDeriv T j F' ∧
        ∀ p ∈ volterraTriangle T, HasDerivWithinAt (F p.1) (F' p.1 p.2) (Icc 0 p.1) p.2

private theorem hasContSndDeriv_zero_iff {F : ℝ → ℝ → ℝ} :
    HasContSndDeriv T 0 F ↔ ContinuousOn (Function.uncurry F) (volterraTriangle T) := by
  rw [HasContSndDeriv]

private theorem hasContSndDeriv_succ_iff {j : ℕ} {F : ℝ → ℝ → ℝ} :
    HasContSndDeriv T (j + 1) F ↔ ContinuousOn (Function.uncurry F) (volterraTriangle T) ∧
      ∃ F' : ℝ → ℝ → ℝ, HasContSndDeriv T j F' ∧
        ∀ p ∈ volterraTriangle T, HasDerivWithinAt (F p.1) (F' p.1 p.2) (Icc 0 p.1) p.2 := by
  rw [HasContSndDeriv]

namespace HasContSndDeriv

private theorem continuousOn {j : ℕ} {F : ℝ → ℝ → ℝ} (h : HasContSndDeriv T j F) :
    ContinuousOn (Function.uncurry F) (volterraTriangle T) := by
  cases j with
  | zero => exact hasContSndDeriv_zero_iff.1 h
  | succ j => exact (hasContSndDeriv_succ_iff.1 h).1

private theorem of_succ : ∀ {j : ℕ} {F : ℝ → ℝ → ℝ},
    HasContSndDeriv T (j + 1) F → HasContSndDeriv T j F
  | 0, _, h => hasContSndDeriv_zero_iff.2 h.continuousOn
  | j + 1, _, h => by
    obtain ⟨hc, F', hF', hd⟩ := hasContSndDeriv_succ_iff.1 h
    exact hasContSndDeriv_succ_iff.2 ⟨hc, F', of_succ hF', hd⟩

private theorem add : ∀ {j : ℕ} {F G : ℝ → ℝ → ℝ}, HasContSndDeriv T j F →
    HasContSndDeriv T j G → HasContSndDeriv T j fun t s ↦ F t s + G t s
  | 0, _, _, hF, hG => hasContSndDeriv_zero_iff.2 (hF.continuousOn.add hG.continuousOn)
  | j + 1, _, _, hF, hG => by
    obtain ⟨hFc, F', hF', hFd⟩ := hasContSndDeriv_succ_iff.1 hF
    obtain ⟨hGc, G', hG', hGd⟩ := hasContSndDeriv_succ_iff.1 hG
    exact hasContSndDeriv_succ_iff.2 ⟨hFc.add hGc, fun t s ↦ F' t s + G' t s, add hF' hG',
      fun p hp ↦ HasDerivWithinAt.add (hFd p hp) (hGd p hp)⟩

private theorem sub : ∀ {j : ℕ} {F G : ℝ → ℝ → ℝ}, HasContSndDeriv T j F →
    HasContSndDeriv T j G → HasContSndDeriv T j fun t s ↦ F t s - G t s
  | 0, _, _, hF, hG => hasContSndDeriv_zero_iff.2 (hF.continuousOn.sub hG.continuousOn)
  | j + 1, _, _, hF, hG => by
    obtain ⟨hFc, F', hF', hFd⟩ := hasContSndDeriv_succ_iff.1 hF
    obtain ⟨hGc, G', hG', hGd⟩ := hasContSndDeriv_succ_iff.1 hG
    exact hasContSndDeriv_succ_iff.2 ⟨hFc.sub hGc, fun t s ↦ F' t s - G' t s, sub hF' hG',
      fun p hp ↦ HasDerivWithinAt.sub (hFd p hp) (hGd p hp)⟩

/-- The Leibniz rule: products keep the number of derivatives. -/
private theorem mul : ∀ {j : ℕ} {F G : ℝ → ℝ → ℝ}, HasContSndDeriv T j F →
    HasContSndDeriv T j G → HasContSndDeriv T j fun t s ↦ F t s * G t s
  | 0, _, _, hF, hG => hasContSndDeriv_zero_iff.2 (hF.continuousOn.mul hG.continuousOn)
  | j + 1, F, G, hF, hG => by
    obtain ⟨hFc, F', hF', hFd⟩ := hasContSndDeriv_succ_iff.1 hF
    obtain ⟨hGc, G', hG', hGd⟩ := hasContSndDeriv_succ_iff.1 hG
    exact hasContSndDeriv_succ_iff.2 ⟨hFc.mul hGc, fun t s ↦ F' t s * G t s + F t s * G' t s,
      (mul hF' hG.of_succ).add (mul hF.of_succ hG'),
      fun p hp ↦ HasDerivWithinAt.mul (hFd p hp) (hGd p hp)⟩

/-- Only the values on the triangle matter. -/
private theorem congr {j : ℕ} {F G : ℝ → ℝ → ℝ} (hG : HasContSndDeriv T j G)
    (hFG : ∀ p ∈ volterraTriangle T, F p.1 p.2 = G p.1 p.2) : HasContSndDeriv T j F := by
  have hc : ContinuousOn (Function.uncurry F) (volterraTriangle T) :=
    hG.continuousOn.congr fun p hp ↦ hFG p hp
  cases j with
  | zero => exact hasContSndDeriv_zero_iff.2 hc
  | succ j =>
    obtain ⟨-, G', hG', hd⟩ := hasContSndDeriv_succ_iff.1 hG
    refine hasContSndDeriv_succ_iff.2 ⟨hc, G', hG', fun p hp ↦ ?_⟩
    obtain ⟨hp₀, hp₁, hp₂⟩ := mem_volterraTriangle.1 hp
    exact HasDerivWithinAt.congr_of_mem (hd p hp)
      (fun s hs ↦ hFG (p.1, s) (mem_volterraTriangle.2 ⟨hs.1, hs.2, hp₂⟩)) ⟨hp₀, hp₁⟩

end HasContSndDeriv

/-- On the triangle of side `T > 0`, a function of class `C^(j + 1)` has, at each point, the
partial derivative in its second variable given by its derivative in the direction `(0, 1)`,
taken within `[0, t]`. -/
private theorem hasDerivWithinAt_snd_of_hasFDerivWithinAt {K : ℝ → ℝ → ℝ}
    {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hD : ∀ p ∈ volterraTriangle T, HasFDerivWithinAt (Function.uncurry K) (D p)
      (volterraTriangle T) p) {p : ℝ × ℝ} (hp : p ∈ volterraTriangle T) :
    HasDerivWithinAt (K p.1) (D p (0, 1)) (Icc 0 p.1) p.2 := by
  obtain ⟨t, s⟩ := p
  have hmaps : MapsTo (fun r ↦ (t, r)) (Icc 0 t) (volterraTriangle T) :=
    fun r hr ↦ mem_volterraTriangle.2 ⟨hr.1, hr.2, (mem_volterraTriangle.1 hp).2.2⟩
  exact HasFDerivWithinAt.comp_hasDerivWithinAt s (hD _ hp)
    ((hasDerivWithinAt_const s _ t).prodMk (hasDerivWithinAt_id s _)) hmaps

/-- A function of class `Cʲ` on the triangle has `j` continuous derivatives in its second
variable. -/
private theorem HasContSndDeriv.of_contDiffOn (hT : 0 < T) : ∀ {j : ℕ} {K : ℝ → ℝ → ℝ},
    ContDiffOn ℝ j (Function.uncurry K) (volterraTriangle T) → HasContSndDeriv T j K
  | 0, _, hK => hasContSndDeriv_zero_iff.2 hK.continuousOn
  | j + 1, _, hK => by
    rw [Nat.cast_succ] at hK
    obtain ⟨D, hd, hD⟩ := ((contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (uniqueDiffOn_volterraTriangle hT.ne')).mp hK).2
    exact hasContSndDeriv_succ_iff.2 ⟨hK.continuousOn, fun t s ↦ D (t, s) (0, 1),
      of_contDiffOn hT (hd.clm_apply contDiffOn_const),
      fun p hp ↦ hasDerivWithinAt_snd_of_hasFDerivWithinAt hD hp⟩

/-- One step of the induction for `∫ₛᵗ R(t, v) B(v, s) dv`: its derivative in `s` is
`∫ₛᵗ R(t, v) ∂₂B(v, s) dv - R(t, s) B(s, s)`, where `∂₂B` has one derivative less than `B`. -/
private theorem HasContSndDeriv.integral_mul_of_forall (hT : 0 < T) {j : ℕ} {R B : ℝ → ℝ → ℝ}
    (hB : ContDiffOn ℝ (j + 1 : ℕ) (Function.uncurry B) (volterraTriangle T))
    (hR : HasContSndDeriv T j R)
    (ih : ∀ B' : ℝ → ℝ → ℝ, ContDiffOn ℝ j (Function.uncurry B') (volterraTriangle T) →
      HasContSndDeriv T j fun t s ↦ ∫ v in s..t, R t v * B' v s) :
    HasContSndDeriv T (j + 1) fun t s ↦ ∫ v in s..t, R t v * B v s := by
  rw [Nat.cast_succ] at hB
  obtain ⟨D, hd, hD⟩ := ((contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (uniqueDiffOn_volterraTriangle hT.ne')).mp hB).2
  have hB' : ContDiffOn ℝ j (Function.uncurry fun v r ↦ D (v, r) (0, 1)) (volterraTriangle T) :=
    hd.clm_apply contDiffOn_const
  have hdiag : ContDiffOn ℝ j (Function.uncurry fun (_ : ℝ) s ↦ B s s) (volterraTriangle T) :=
    (hB.of_le (by exact_mod_cast le_self_add)).comp
      (contDiff_snd.prodMk contDiff_snd).contDiffOn fun p hp ↦
        mem_volterraTriangle.2 ⟨(mem_volterraTriangle.1 hp).1, le_rfl,
          (mem_volterraTriangle.1 hp).2.1.trans (mem_volterraTriangle.1 hp).2.2⟩
  refine hasContSndDeriv_succ_iff.2 ⟨continuousOn_integral_mul_volterra hR.continuousOn
    hB.continuousOn, fun t s ↦ (∫ v in s..t, R t v * D (v, s) (0, 1)) - R t s * B s s,
    (ih _ hB').sub (hR.mul (.of_contDiffOn hT hdiag)), fun p hp ↦ ?_⟩
  obtain ⟨hp₀, hp₁, hp₂⟩ := mem_volterraTriangle.1 hp
  have hsub := volterraTriangle_mono hp₂
  refine hasDerivWithinAt_integral_mul_volterra_lower
    (hR.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ mem_volterraTriangle.2 ⟨hs.1, hs.2, hp₂⟩)
    (hB.continuousOn.mono hsub) (hB'.continuousOn.mono hsub) (fun v hv r hr ↦ ?_) ⟨hp₀, hp₁⟩
  have hvr : (v, r) ∈ volterraTriangle T := mem_volterraTriangle.2 ⟨hr.1.le, hr.2.le, hv.trans hp₂⟩
  exact HasDerivWithinAt.hasDerivAt (hasDerivWithinAt_snd_of_hasFDerivWithinAt hD hvr)
    (Icc_mem_nhds hr.1 hr.2)

/-- If `B` is of class `C^(j + 1)` on the triangle and `R` has `j` continuous derivatives in its
second variable, then `(t, s) ↦ ∫ₛᵗ R(t, v) B(v, s) dv` has `j + 1` of them. -/
private theorem HasContSndDeriv.integral_mul (hT : 0 < T) {R : ℝ → ℝ → ℝ} :
    ∀ {j : ℕ} {B : ℝ → ℝ → ℝ},
      ContDiffOn ℝ (j + 1 : ℕ) (Function.uncurry B) (volterraTriangle T) →
      HasContSndDeriv T j R → HasContSndDeriv T (j + 1) fun t s ↦ ∫ v in s..t, R t v * B v s
  | 0, _, hB, hR => .integral_mul_of_forall hT hB hR fun _ hB' ↦
      hasContSndDeriv_zero_iff.2 (continuousOn_integral_mul_volterra hR.continuousOn
        hB'.continuousOn)
  | _ + 1, _, hB, hR => .integral_mul_of_forall hT hB hR fun _ hB' ↦ integral_mul hT hB' hR.of_succ

/-- The resolvent kernel of a kernel of class `Cⁿ` has `n` continuous derivatives in its second
variable. -/
private theorem hasContSndDeriv_volterra_resolvent (hT : 0 < T) {n : ℕ} {K R : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, R p.1 v * K v p.2) :
    ∀ j ≤ n, HasContSndDeriv T j R
  | 0, _ => hasContSndDeriv_zero_iff.2 hR
  | j + 1, hj => by
    have hKj : ContDiffOn ℝ (j + 1 : ℕ) (Function.uncurry K) (volterraTriangle T) :=
      hK.of_le (by exact_mod_cast hj)
    exact ((HasContSndDeriv.of_contDiffOn hT hKj).add (.integral_mul hT hKj
      (hasContSndDeriv_volterra_resolvent hT hK hR hRK j (by omega)))).congr hRK

/-- A function with `n` continuous derivatives in its second variable is of class `Cⁿ` in that
variable on `[0, t]`, and its iterated derivatives there are the restrictions of functions
continuous on the triangle. -/
private theorem HasContSndDeriv.exists_iteratedDerivWithin : ∀ {n : ℕ} {F : ℝ → ℝ → ℝ},
    HasContSndDeriv T n F → ∃ G : ℕ → ℝ → ℝ → ℝ,
      (∀ j ≤ n, ContinuousOn (Function.uncurry (G j)) (volterraTriangle T)) ∧
      ∀ t ∈ Ioc 0 T, ContDiffOn ℝ n (F t) (Icc 0 t) ∧
        ∀ s ∈ Icc 0 t, ∀ j ≤ n, iteratedDerivWithin j (F t) (Icc 0 t) s = G j t s
  | 0, F, h => by
    refine ⟨fun _ ↦ F, fun _ _ ↦ h.continuousOn, fun t ht ↦ ⟨?_, fun s _ j hj ↦ ?_⟩⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ mem_volterraTriangle.2 ⟨hs.1, hs.2, ht.2⟩
    · obtain rfl : j = 0 := by omega
      rw [iteratedDerivWithin_zero]
  | n + 1, F, h => by
    obtain ⟨hc, F', hF', hd⟩ := hasContSndDeriv_succ_iff.1 h
    obtain ⟨G, hGc, hG⟩ := hF'.exists_iteratedDerivWithin
    refine ⟨fun j ↦ Nat.casesOn j F G, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
    · cases j with
      | zero => exact hc
      | succ j => exact hGc j (by omega)
    have hu := uniqueDiffOn_Icc ht.1
    have hmem {s : ℝ} (hs : s ∈ Icc 0 t) : (t, s) ∈ volterraTriangle T :=
      mem_volterraTriangle.2 ⟨hs.1, hs.2, ht.2⟩
    have hderiv : EqOn (derivWithin (F t) (Icc 0 t)) (F' t) (Icc 0 t) := fun s hs ↦
      HasDerivWithinAt.derivWithin (hd (t, s) (hmem hs)) (hu s hs)
    refine ⟨?_, fun s hs j hj ↦ ?_⟩
    · rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
      refine ⟨fun s hs ↦ HasDerivWithinAt.differentiableWithinAt (hd (t, s) (hmem hs)), by simp,
        (hG t ht).1.congr hderiv⟩
    · cases j with
      | zero => rw [iteratedDerivWithin_zero]; rfl
      | succ j =>
        rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv hs]
        exact (hG t ht).2 s hs j (by omega)

/-- **The derivatives of the resolvent kernel in its second variable.** Let `K` be of class `Cⁿ`
on the triangle `0 ≤ s ≤ t ≤ T` and let `R` be continuous there and satisfy the first resolvent
equation `R(t, s) = K(t, s) + ∫ₛᵗ K(t, v) R(v, s) dv`. There are functions `R' j`, continuous on
the triangle for `j ≤ n`, such that for every `t ∈ (0, T]` the function `s ↦ R(t, s)` is of
class `Cⁿ` on `[0, t]` and its `j`-th derivative there is `R' j t`. -/
theorem exists_continuousOn_iteratedDerivWithin_volterra_resolvent {n : ℕ} {K R : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2) :
    ∃ R' : ℕ → ℝ → ℝ → ℝ,
      (∀ j ≤ n, ContinuousOn (Function.uncurry (R' j)) (volterraTriangle T)) ∧
      ∀ t ∈ Ioc 0 T, ContDiffOn ℝ n (R t) (Icc 0 t) ∧
        ∀ s ∈ Icc 0 t, ∀ j ≤ n, iteratedDerivWithin j (R t) (Icc 0 t) s = R' j t s := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨fun _ _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
      fun t ht ↦ absurd (ht.1.trans_le ht.2) hT.not_gt⟩
  exact (hasContSndDeriv_volterra_resolvent hT hK hR
    (fun p hp ↦ volterra_resolvent_eq_integral_mul hK.continuousOn hR hRK hp) n le_rfl)
    |>.exists_iteratedDerivWithin

/-- **Smoothness of the resolvent kernel in its second variable.** If `K` is of class `Cⁿ` on
the triangle `0 ≤ s ≤ t ≤ T` and `R` is continuous there and satisfies the first resolvent
equation, then `s ↦ R(t, s)` is of class `Cⁿ` on `[0, t]` for every `t ≤ T`. -/
theorem contDiffOn_volterra_resolvent {n : ℕ} {K R : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2)
    {t : ℝ} (ht : t ≤ T) : ContDiffOn ℝ n (R t) (Icc 0 t) := by
  rcases le_or_gt t 0 with h0 | h0
  · intro s hs
    exact contDiffWithinAt_singleton.mono fun r hr ↦ mem_singleton_iff.mpr (by grind)
  obtain ⟨R', -, hR'⟩ := exists_continuousOn_iteratedDerivWithin_volterra_resolvent hK hR hRK
  exact (hR' t ⟨h0, ht⟩).1

/-- **Uniform bounds for the derivatives of the resolvent kernel.** If `K` is of class `Cⁿ` on
the triangle `0 ≤ s ≤ t ≤ T` and `R` is continuous there and satisfies the first resolvent
equation, then the derivatives of order at most `n` of `s ↦ R(t, s)` on `[0, t]` are bounded
uniformly in `t ∈ (0, T]` and `s ∈ [0, t]`. -/
theorem exists_abs_iteratedDerivWithin_volterra_resolvent_le {n : ℕ} {K R : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2) :
    ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ s ∈ Icc 0 t, ∀ j ≤ n,
      |iteratedDerivWithin j (R t) (Icc 0 t) s| ≤ M := by
  obtain ⟨R', hR'c, hR'⟩ := exists_continuousOn_iteratedDerivWithin_volterra_resolvent hK hR hRK
  have hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ ∑ j ∈ Finset.range (n + 1), |R' j p.1 p.2|)
      (volterraTriangle T) :=
    continuousOn_finsetSum _ fun j hj ↦ (hR'c j (by simpa [Nat.lt_succ_iff] using hj)).abs
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hΦ
  refine ⟨M, fun t ht s hs j hj ↦ ?_⟩
  rw [(hR' t ht).2 s hs j hj]
  refine (Finset.single_le_sum (f := fun j ↦ |R' j t s|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans ((le_abs_self _).trans ?_)
  simpa only [Real.norm_eq_abs] using hM (t, s) (mem_volterraTriangle.2 ⟨hs.1, hs.2, ht.2⟩)

end TauCeti
