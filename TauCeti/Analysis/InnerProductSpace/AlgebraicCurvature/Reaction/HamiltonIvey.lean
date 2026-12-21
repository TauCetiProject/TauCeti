/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ThreeDimensional
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Topology.Order.IntermediateValue

/-!
# The Hamilton–Ivey estimate for the three-dimensional reaction system

For ordered curvature eigenvalues `-x ≤ y ≤ z`, the reaction system is
`x' = -2 (x² + yz)`, `y' = 2 (y² - xz)`, and `z' = 2 (z² - xy)`.
If the initial least eigenvalue is at least `-1` and its value `ν` at time `t`
is negative, the scalar contraction satisfies
`R ≥ 2(-ν) (log(-ν) + log(1 + 2t) - 3)`.

## Main results

* `TauCeti.hamiltonIvey_of_orderedReaction` bounds `-x b + y b + z b` at time `b`
  when `x 0 ≤ 1` and `0 < x b`.
* `TauCeti.FourTensor.isReactionInvariant_ricci_diagonal_finThree` shows that
  Ricci diagonality persists in a fixed three-dimensional orthonormal basis.
* `TauCeti.FourTensor.hamiltonIvey_of_reactionTensor_diagonal` applies the
  estimate to a tensor trajectory with initially ordered eigenvalues.
* `TauCeti.FourTensor.scalar_ge_hamiltonIvey_of_reactionTensor` gives the
  resulting scalar curvature bound.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 4.32.
* The formalizations in `frenzymath/lean-eval-submissions` and `frenzymath/PoincareConjecture`.
-/

public section

open Set

namespace TauCeti

private theorem hamiltonIveyNumerator_nonneg {x y z : ℝ}
    (hx : 0 ≤ x) (hxy : -x ≤ y) (hyz : y ≤ z) :
    0 ≤ x * (y ^ 2 + z ^ 2) + y * z * (x + y + z) := by
  rcases le_total 0 y with hy | hy
  · have hz := hy.trans hyz
    positivity
  rcases le_total 0 z with _hz | hz
  · have hfactor : x * (y ^ 2 + z ^ 2) + y * z * (x + y + z) =
        (-y) * y ^ 2 + (x + y) * (y ^ 2 + y * z + z ^ 2) := by ring
    rw [hfactor]
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr hy) (sq_nonneg _))
      (mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y + z), sq_nonneg y, sq_nonneg z]))
  have hyz₀ := mul_nonneg_of_nonpos_of_nonpos hy hz
  have hsum : -x ≤ x + y + z := by linarith
  have hsq : 0 ≤ y ^ 2 + z ^ 2 - y * z := by
    nlinarith [sq_nonneg (y - z), sq_nonneg y, sq_nonneg z]
  nlinarith [mul_le_mul_of_nonneg_left hsum hyz₀, mul_nonneg hx hsq]

private noncomputable def hamiltonIveyBarrier (x y z t : ℝ) : ℝ :=
  (y + z) / x - 1 - Real.log x - Real.log (1 + 2 * t) + 3

private theorem hasDerivWithinAt_hamiltonIveyBarrier
    {x y z : ℝ → ℝ} {t : ℝ} {s : Set ℝ}
    (hx : HasDerivWithinAt x (-2 * (x t ^ 2 + y t * z t)) s t)
    (hy : HasDerivWithinAt y (2 * (y t ^ 2 - x t * z t)) s t)
    (hz : HasDerivWithinAt z (2 * (z t ^ 2 - x t * y t)) s t)
    (hxt : x t ≠ 0) (ht : 1 + 2 * t ≠ 0) :
    HasDerivWithinAt (fun r ↦ hamiltonIveyBarrier (x r) (y r) (z r) r)
      (2 * x t + 2 * (x t * (y t ^ 2 + z t ^ 2) + y t * z t * (x t + y t + z t)) /
        x t ^ 2 - 2 / (1 + 2 * t)) s t := by
  have htime : HasDerivAt (fun r : ℝ ↦ 1 + 2 * r) 2 t := by
    simpa using (((hasDerivAt_id t).const_mul 2).const_add 1)
  have hratio := (hy.add hz).div hx hxt
  unfold hamiltonIveyBarrier
  convert (((hratio.sub_const 1).sub (hx.log hxt)).sub
    (htime.hasDerivWithinAt.log ht)).add_const 3 using 1
  rw [Pi.add_apply]
  field_simp [hxt]
  ring

private theorem continuousOn_hamiltonIveyBarrier {x y z : ℝ → ℝ} {s : Set ℝ}
    (hxc : ContinuousOn x s) (hyc : ContinuousOn y s) (hzc : ContinuousOn z s)
    (hx : ∀ t ∈ s, 0 < x t) (ht : ∀ t ∈ s, 0 < 1 + 2 * t) :
    ContinuousOn (fun t ↦ hamiltonIveyBarrier (x t) (y t) (z t) t) s := by
  have htime : ContinuousOn (fun t : ℝ ↦ 1 + 2 * t) s := by fun_prop
  have hratio := (hyc.add hzc).div hxc fun t ht' ↦ (hx t ht').ne'
  unfold hamiltonIveyBarrier
  exact (((hratio.sub continuousOn_const).sub (hxc.log fun t ht' ↦ (hx t ht').ne')).sub
    (htime.log fun t ht' ↦ (ht t ht').ne')).add continuousOn_const

private theorem hamiltonIveyBarrier_derivative_nonneg {x y z t : ℝ}
    (hx : 0 < x) (ht : 0 < 1 + 2 * t) (hxy : -x ≤ y) (hyz : y ≤ z)
    (hthreshold : 1 ≤ x * (1 + 2 * t)) :
    0 ≤ 2 * x + 2 * (x * (y ^ 2 + z ^ 2) + y * z * (x + y + z)) / x ^ 2 -
      2 / (1 + 2 * t) := by
  have hcoeff : 2 / (1 + 2 * t) ≤ 2 * x := (div_le_iff₀ ht).2 (by nlinarith)
  have hterm := div_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hamiltonIveyNumerator_nonneg hx.le hxy hyz))
    (sq_nonneg x)
  linarith

private theorem hamiltonIveyBarrier_nonneg_at_threshold {x y z t : ℝ}
    (hxt : 0 < x) (ht : 0 < 1 + 2 * t) (hxy : -x ≤ y) (hyz : y ≤ z)
    (hthreshold : x * (1 + 2 * t) ≤ 1) : 0 ≤ hamiltonIveyBarrier x y z t := by
  have hlog := Real.log_nonpos (mul_nonneg hxt.le ht.le) hthreshold
  rw [Real.log_mul hxt.ne' ht.ne'] at hlog
  have hratio : -2 ≤ (y + z) / x := (le_div_iff₀ hxt).2 (by linarith)
  unfold hamiltonIveyBarrier
  linarith

/-- For an ordered real reaction system `-x ≤ y ≤ z`, if `x 0 ≤ 1` and `0 < x b`,
then the sum `-x b + y b + z b` at time `b` is at least
`x b * (log (x b) + log (1 + 2 * b) - 3)`. -/
theorem hamiltonIvey_of_orderedReaction {x y z : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hxc : ContinuousOn x (Icc 0 b)) (hyc : ContinuousOn y (Icc 0 b))
    (hzc : ContinuousOn z (Icc 0 b))
    (hx : ∀ t ∈ Ico 0 b, HasDerivWithinAt x (-2 * (x t ^ 2 + y t * z t)) (Ici t) t)
    (hy : ∀ t ∈ Ico 0 b, HasDerivWithinAt y (2 * (y t ^ 2 - x t * z t)) (Ici t) t)
    (hz : ∀ t ∈ Ico 0 b, HasDerivWithinAt z (2 * (z t ^ 2 - x t * y t)) (Ici t) t)
    (hord : ∀ t ∈ Icc 0 b, -x t ≤ y t ∧ y t ≤ z t)
    (h₀ : x 0 ≤ 1) (hxb : 0 < x b) :
    x b * (Real.log (x b) + Real.log (1 + 2 * b) - 3) ≤ -x b + y b + z b := by
  let p : ℝ → ℝ := fun t ↦ x t * (1 + 2 * t)
  let F : ℝ → ℝ := fun t ↦ hamiltonIveyBarrier (x t) (y t) (z t) t
  have htime (t : ℝ) (ht : 0 ≤ t) : 0 < 1 + 2 * t := by linarith
  have hF : 0 ≤ F b := by
    by_cases hp : p b ≤ 1
    · exact hamiltonIveyBarrier_nonneg_at_threshold hxb (htime b hb)
        (hord b (right_mem_Icc.2 hb)).1 (hord b (right_mem_Icc.2 hb)).2 hp
    have hpc : ContinuousOn p (Icc 0 b) := hxc.mul (by fun_prop)
    obtain ⟨a, ha, hpa, htail⟩ := hpc.exists_last_eq_of_le_of_le hb (by simpa [p] using h₀)
      (lt_of_not_ge hp).le
    have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.1
    have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < x t := by
      have hpt : 0 < p t := zero_lt_one.trans_le (htail t ht)
      exact pos_of_mul_pos_left hpt (htime t (hsub ht).1).le
    have hFc : ContinuousOn F (Icc a b) :=
      continuousOn_hamiltonIveyBarrier (hxc.mono hsub) (hyc.mono hsub) (hzc.mono hsub)
        hpos (fun t ht ↦ htime t (hsub ht).1)
    have hFa : 0 ≤ F a := hamiltonIveyBarrier_nonneg_at_threshold
      (hpos a (left_mem_Icc.2 ha.2)) (htime a ha.1) (hord a ha).1 (hord a ha).2 hpa.le
    have hFa' : -F a ≤ (0 : ℝ) := neg_nonpos.mpr hFa
    have hbound := image_le_of_deriv_right_le_deriv_boundary hFc.neg
      (fun t ht ↦ (hasDerivWithinAt_hamiltonIveyBarrier
        (hx t ⟨ha.1.trans ht.1, ht.2⟩) (hy t ⟨ha.1.trans ht.1, ht.2⟩)
        (hz t ⟨ha.1.trans ht.1, ht.2⟩) (hpos t (Ico_subset_Icc_self ht)).ne'
        (htime t (ha.1.trans ht.1)).ne').neg)
      hFa' continuousOn_const
      (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht' := Ico_subset_Icc_self ht
        exact neg_nonpos.mpr (hamiltonIveyBarrier_derivative_nonneg (hpos t ht')
          (htime t (hsub ht').1) (hord t (hsub ht')).1 (hord t (hsub ht')).2 (htail t ht')))
      (right_mem_Icc.2 ha.2)
    simpa only [Pi.neg_apply, neg_nonpos] using hbound
  have hratio : Real.log (x b) + Real.log (1 + 2 * b) - 2 ≤
      (y b + z b) / x b := by
    unfold F hamiltonIveyBarrier at hF
    linarith
  have hmul := (le_div_iff₀ hxb).1 hratio
  linarith [hmul]

end TauCeti

namespace TauCeti.FourTensor

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Algebraic curvature tensors with diagonal Ricci contraction in a fixed
three-dimensional orthonormal basis form an invariant set for the reaction ODE. -/
theorem isReactionInvariant_ricci_diagonal_finThree (e : OrthonormalBasis (Fin 3) ℝ V) :
    IsReactionInvariant {r | IsAlgebraicCurvature r ∧
      ∀ i j : Fin 3, i ≠ j → ricci r (e i) (e j) = 0} := by
  let D := algebraicCurvatureSubmodule V ⊓ ⨅ i : Fin 3, ⨅ j : Fin 3, ⨅ _ : i ≠ j,
    LinearMap.ker (LinearMap.applyₗ (e j) ∘ₗ LinearMap.applyₗ (e i) ∘ₗ ricci)
  have hmem (r : FourTensor V) : r ∈ D ↔ IsAlgebraicCurvature r ∧
      ∀ i j : Fin 3, i ≠ j → ricci r (e i) (e j) = 0 := by
    simp only [D, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      mem_algebraicCurvatureSubmodule, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
  have hset : (D : Set (FourTensor V)) = {r | IsAlgebraicCurvature r ∧
      ∀ i j : Fin 3, i ≠ j → ricci r (e i) (e j) = 0} := Set.ext hmem
  rw [← hset]
  refine (isReactionInvariant_iff_forall_mem_posTangentConeAt D.convex
    D.isClosed_of_finiteDimensional).2 fun r hr ↦ mem_posTangentConeAt_of_segment_subset ?_
  obtain ⟨halg, hdiag⟩ := (hmem r).mp hr
  have hr' : reactionTensor r ∈ D := (hmem _).mpr
    ⟨halg.reactionTensor,
      halg.ricci_reactionTensor_apply_eq_zero_of_ricci_diagonal_finThree e hdiag⟩
  exact D.convex.segment_subset hr (D.add_mem hr hr')

/-- The logarithmic Hamilton–Ivey estimate for an algebraic curvature reaction trajectory
with an initially ordered Ricci-diagonal orthonormal basis. -/
theorem hamiltonIvey_of_reactionTensor_diagonal {R : ℝ → FourTensor V} {b : ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ V) (hb : 0 ≤ b)
    (hR : ContinuousOn R (Icc 0 b))
    (hR' : ∀ t ∈ Ico 0 b, HasDerivWithinAt R (reactionTensor (R t)) (Ici t) t)
    (hAlg : IsAlgebraicCurvature (R 0))
    (hdiag : ∀ i j : Fin 3, i ≠ j → ricci (R 0) (e i) (e j) = 0)
    (h₀₁ : (R 0).sectionalFinThree e 0 ≤ (R 0).sectionalFinThree e 1)
    (h₁₂ : (R 0).sectionalFinThree e 1 ≤ (R 0).sectionalFinThree e 2)
    (hinit : -1 ≤ (R 0).sectionalFinThree e 0) (hneg : (R b).sectionalFinThree e 0 < 0) :
    (-(R b).sectionalFinThree e 0) *
        (Real.log (-(R b).sectionalFinThree e 0) + Real.log (1 + 2 * b) - 3) ≤
      (R b).sectionalFinThree e 0 + (R b).sectionalFinThree e 1 + (R b).sectionalFinThree e 2 := by
  let k := fun i t ↦ (R t).sectionalFinThree e i
  have hpres := (isReactionInvariant_ricci_diagonal_finThree e).mapsTo hR hR' ⟨hAlg, hdiag⟩
  have hkc (i : Fin 3) : ContinuousOn (k i) (Icc 0 b) :=
    continuousOn_sectionalFinThree hR e i
  have hkd (i : Fin 3) (t : ℝ) (ht : t ∈ Ico 0 b) :
      HasDerivWithinAt (k i) (2 * (k i t ^ 2 + k (i + 1) t * k (i + 2) t)) (Ici t) t := by
    have ht' := Ico_subset_Icc_self ht
    have hd := hasDerivWithinAt_sectionalFinThree (hR' t ht) e i
    rwa [(hpres ht').1.sectionalFinThree_reactionTensor_of_ricci_diagonal e (hpres ht').2 i] at hd
  have hgap (i : Fin 3) (hi : k i 0 ≤ k (i + 1) 0) (t : ℝ) (ht : t ∈ Icc 0 b) :
      k i t ≤ k (i + 1) t := by
    have hs : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    refine sub_nonneg.mp (nonneg_of_hasDerivWithinAt_mul
      (d := k (i + 1) - k i) (b := t) ht.1
      ((hkc (i + 1)).sub (hkc i) |>.mono hs)
      (((hkc (i + 1)).add (hkc i)).sub (hkc (i + 2)) |>.const_mul 2 |>.mono hs)
      (fun s hst ↦ ?_) (sub_nonneg.mpr hi))
    have hst' : s ∈ Ico 0 b := ⟨hst.1, hst.2.trans_le ht.2⟩
    have hi₁ : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have hi₂ : i + 1 + 2 = i := by fin_cases i <;> decide
    convert (hkd (i + 1) s hst').sub (hkd i s hst') using 1
    simp only [Pi.sub_apply, Pi.add_apply, hi₁, hi₂]
    ring
  have hord (t : ℝ) (ht : t ∈ Icc 0 b) : k 0 t ≤ k 1 t ∧ k 1 t ≤ k 2 t :=
    ⟨hgap 0 h₀₁ t ht, hgap 1 h₁₂ t ht⟩
  have hpinch := TauCeti.hamiltonIvey_of_orderedReaction hb (hkc 0).neg (hkc 1) (hkc 2)
    (fun t ht ↦ by simpa [neg_mul] using (hkd 0 t ht).neg)
    (fun t ht ↦ by simpa [mul_comm] using hkd 1 t ht)
    (fun t ht ↦ by simpa [mul_comm] using hkd 2 t ht)
    (fun t ht ↦ by simpa only [Pi.neg_apply, neg_neg] using hord t ht)
    (by simpa only [Pi.neg_apply, neg_le, k] using hinit)
    (by simpa only [Pi.neg_apply, Right.neg_pos_iff, k] using hneg)
  simpa only [Pi.neg_apply, neg_neg, k] using hpinch

/-- Along a trajectory of the reaction ODE `R' = Q(R)` on `[0, b]`, the scalar
contraction `scalar (R b)` satisfies the Hamilton–Ivey bound in terms of the least
eigenvalue `ν b`. Write `ν t`, `μ t`, and `λ t` for `(R t).sectionalFinThree e i` at
indices `0`, `1`, and `2`, respectively. The basis `e` is initially Ricci-diagonal, with
`ν 0 ≤ μ 0 ≤ λ 0`, `ν 0 ≥ -1`, and `ν b < 0`. -/
theorem scalar_ge_hamiltonIvey_of_reactionTensor {R : ℝ → FourTensor V} {b : ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ V) (hb : 0 ≤ b)
    (hR : ContinuousOn R (Icc 0 b))
    (hR' : ∀ t ∈ Ico 0 b, HasDerivWithinAt R (reactionTensor (R t)) (Ici t) t)
    (hAlg : IsAlgebraicCurvature (R 0))
    (hdiag : ∀ i j : Fin 3, i ≠ j → ricci (R 0) (e i) (e j) = 0)
    (h₀₁ : (R 0).sectionalFinThree e 0 ≤ (R 0).sectionalFinThree e 1)
    (h₁₂ : (R 0).sectionalFinThree e 1 ≤ (R 0).sectionalFinThree e 2)
    (hinit : -1 ≤ (R 0).sectionalFinThree e 0) (hneg : (R b).sectionalFinThree e 0 < 0) :
    2 * (-(R b).sectionalFinThree e 0) *
        (Real.log (-(R b).sectionalFinThree e 0) + Real.log (1 + 2 * b) - 3) ≤ scalar (R b) := by
  have h := hamiltonIvey_of_reactionTensor_diagonal e hb hR hR' hAlg hdiag h₀₁ h₁₂ hinit hneg
  have hAlgB := mem_algebraicCurvatureSubmodule.mp
    (isReactionInvariant_algebraicCurvatureSubmodule.mapsTo hR hR'
      (mem_algebraicCurvatureSubmodule.mpr hAlg) (right_mem_Icc.2 hb))
  rw [hAlgB.scalar_eq_sectionalFinThree e, mul_assoc]
  exact mul_le_mul_of_nonneg_left h zero_le_two

end TauCeti.FourTensor
