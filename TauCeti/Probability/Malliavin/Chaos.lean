/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.MeasureTheory.Function.L2Space.ToL2
public import TauCeti.Probability.Malliavin.WickPower
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Function.L2Space.MeanZero

/-!
# Wiener chaos and the chaos projections

For a family `W : H → Ω → ℝ` of random variables on `(Ω, P)`, the **Wiener chaos of order `n`**
is the closed linear span in `L²(P)` of the classes of the Wick powers `:W(h)ⁿ:`, `h : H`, and
`Jₙ` is the orthogonal projection of `L²(P)` onto it. For an isonormal Gaussian process the
chaoses of different orders are orthogonal, because
`E[:W(h)ⁿ: :W(g)ᵐ:] = δₙₘ n! ⟪h, g⟫ⁿ`.

The chaos of order `0` is the space of constants, for every family `W` on a finite measure space
with a nonempty index type, since every Wick power of order `0` is the constant `1`; so `J₀` is
the mean.

## Main definitions

* `TauCeti.wienerChaos W P n`: the Wiener chaos of order `n`, a closed subspace of `Lp ℝ 2 P`.
* `TauCeti.chaosProj W P n`: the orthogonal projection `Jₙ` onto the chaos of order `n`.

## Main results

* `TauCeti.IsIsonormal.inner_toL2_wickPower`: the inner product of the classes of two Wick
  powers is `δₙₘ n! ⟪h, g⟫ⁿ`.
* `TauCeti.IsIsonormal.isOrtho_wienerChaos`, `TauCeti.IsIsonormal.orthogonalFamily_wienerChaos`:
  chaoses of different orders are orthogonal.
* `TauCeti.IsIsonormal.chaosProj_apply_of_mem_wienerChaos_of_ne`: `Jₙ` vanishes on the chaos of
  every other order.
* `TauCeti.wienerChaos_zero`: the chaos of order `0` is the space of constants.
* `TauCeti.chaosProj_zero_apply`, `TauCeti.chaosProj_zero`: `J₀ F` is the constant `P`-average of
  `F`, the mean of `F` when `P` is a probability measure.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, p. 6 (the
  Wiener chaos, its projection and the orthogonality of the chaoses, from Lemma 1.1.1, p. 5).
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Definition 2.2.3, p. 27.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Norm

variable {H : Type*} [Norm H] {W : H → Ω → ℝ} {n : ℕ}

/-- The Wiener chaos of order `n` of a family `W`: the closed linear span in `Lp ℝ 2 P` of the
classes of the Wick powers `:W(h)ⁿ:`. A Wick power that is not square integrable contributes
`0`. -/
noncomputable def wienerChaos (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (Set.range fun h : H ↦ toL2 P (wickPower W n h))).topologicalClosure

theorem wienerChaos_def (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    wienerChaos W P n =
      (Submodule.span ℝ (Set.range fun h : H ↦ toL2 P (wickPower W n h))).topologicalClosure :=
  (rfl)

/-- The Wiener chaos of order `n` is closed. -/
theorem isClosed_wienerChaos (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    IsClosed (wienerChaos W P n : Set (Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

/-- The class of the Wick power `:W(h)ⁿ:` lies in the Wiener chaos of order `n`. -/
theorem toL2_wickPower_mem_wienerChaos (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) (h : H) :
    toL2 P (wickPower W n h) ∈ wienerChaos W P n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h, rfl⟩)

/-- A closed subspace contains the Wiener chaos of order `n` as soon as it contains the classes
of the Wick powers of order `n`. -/
theorem wienerChaos_le {K : Submodule ℝ (Lp ℝ 2 P)} (hK : IsClosed (K : Set (Lp ℝ 2 P)))
    (h : ∀ h : H, toL2 P (wickPower W n h) ∈ K) : wienerChaos W P n ≤ K :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr h)) hK

/-- The Wiener chaos admits an orthogonal projection, being a closed subspace of a Hilbert
space. -/
instance hasOrthogonalProjection_wienerChaos (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    (wienerChaos W P n).HasOrthogonalProjection := by
  have := (isClosed_wienerChaos W P n).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The orthogonal projection `Jₙ` of `Lp ℝ 2 P` onto the Wiener chaos of order `n`. -/
noncomputable def chaosProj (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (wienerChaos W P n).starProjection

theorem chaosProj_def (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    chaosProj W P n = (wienerChaos W P n).starProjection :=
  (rfl)

/-- The chaos component `Jₙ F` lies in the Wiener chaos of order `n`. -/
theorem chaosProj_apply_mem (W : H → Ω → ℝ) (P : Measure Ω) (n : ℕ) (F : Lp ℝ 2 P) :
    chaosProj W P n F ∈ wienerChaos W P n :=
  Submodule.starProjection_apply_mem _ F

/-- `Jₙ` fixes exactly the elements of the Wiener chaos of order `n`. -/
theorem chaosProj_eq_self_iff {F : Lp ℝ 2 P} : chaosProj W P n F = F ↔ F ∈ wienerChaos W P n :=
  Submodule.starProjection_eq_self_iff

/-- `Jₙ` vanishes exactly on the orthogonal complement of the Wiener chaos of order `n`. -/
theorem chaosProj_apply_eq_zero_iff {F : Lp ℝ 2 P} :
    chaosProj W P n F = 0 ↔ F ∈ (wienerChaos W P n)ᗮ :=
  Submodule.starProjection_apply_eq_zero_iff _

/-- On a finite measure space, the Wiener chaos of order `0` of a family indexed by a nonempty
type is the space of constants: every Wick power of order `0` is the constant `1`. -/
theorem wienerChaos_zero [Nonempty H] [IsFiniteMeasure P] (W : H → Ω → ℝ) :
    wienerChaos W P 0 = LinearMap.range (Lp.constₗ 2 P ℝ : ℝ →ₗ[ℝ] Lp ℝ 2 P) := by
  have hgen : (Set.range fun h : H ↦ toL2 P (wickPower W 0 h)) = {Lp.const 2 P (1 : ℝ)} := by
    simp only [wickPower_zero, Pi.one_def, toL2_const, Set.range_const]
  have hrange : LinearMap.range (Lp.constₗ 2 P ℝ : ℝ →ₗ[ℝ] Lp ℝ 2 P) =
      Submodule.span ℝ {Lp.const 2 P (1 : ℝ)} := by
    ext F
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton, Lp.constₗ_apply]
    refine exists_congr fun c ↦ ?_
    have hc : c • Lp.const 2 P (1 : ℝ) = Lp.const 2 P c := by
      simpa only [Lp.constₗ_apply, smul_eq_mul, mul_one] using
        ((Lp.constₗ 2 P ℝ).map_smul c (1 : ℝ)).symm
    rw [hc]
  rw [wienerChaos_def, hgen, hrange]
  exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq

/-- On a finite measure space, the chaos component of order `0` of `F` is the constant
`P`-average of `F`. -/
theorem chaosProj_zero_apply [Nonempty H] [IsFiniteMeasure P] (W : H → Ω → ℝ) (F : Lp ℝ 2 P) :
    chaosProj W P 0 F = Lp.const 2 P (⨍ ω, F ω ∂P) := by
  rw [chaosProj_def, ← Measure.starProjection_range_constₗ (𝕜 := ℝ) F]
  -- `Submodule.HasOrthogonalProjection` is a `Prop`, so `simp_rw` unifies the projection instances.
  simp_rw [wienerChaos_zero W]

/-- On a probability space, the chaos component of order `0` of `F` is the constant `E F`: the
chaos of order `0` is the constants for every family `W`, also when the index space is trivial. -/
theorem chaosProj_zero [Nonempty H] [IsProbabilityMeasure P] (F : Lp ℝ 2 P) :
    chaosProj W P 0 F = toL2 P fun _ ↦ ∫ ω, F ω ∂P := by
  rw [chaosProj_zero_apply, toL2_const, average_eq_integral]

end Norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

namespace IsIsonormal

/-- **Covariance of Wick powers in `L²`.** For an isonormal process, the inner product of the
classes of `:W(h)ⁿ:` and `:W(g)ᵐ:` is `δₙₘ n! ⟪h, g⟫ⁿ`. -/
theorem inner_toL2_wickPower (hW : IsIsonormal W P) (n m : ℕ) (h g : H) :
    ⟪toL2 P (wickPower W n h), toL2 P (wickPower W m g)⟫ =
      if n = m then (n.factorial : ℝ) * ⟪h, g⟫ ^ n else 0 := by
  rw [inner_toL2 (hW.memLp_wickPower n h (by simp)) (hW.memLp_wickPower m g (by simp)),
    ← hW.integral_wickPower_mul n m h g]
  exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)

/-- For an isonormal process, Wiener chaoses of different orders are orthogonal. -/
theorem isOrtho_wienerChaos (hW : IsIsonormal W P) {n m : ℕ} (hnm : n ≠ m) :
    wienerChaos W P n ⟂ wienerChaos W P m := by
  rw [wienerChaos_def, wienerChaos_def, Submodule.isOrtho_topologicalClosure_left,
    Submodule.isOrtho_topologicalClosure_right, Submodule.isOrtho_span]
  rintro _ ⟨h, rfl⟩ _ ⟨g, rfl⟩
  rw [hW.inner_toL2_wickPower, ite_eq_right hnm]

/-- **Orthogonality of the chaoses.** For an isonormal process, the Wiener chaoses form an
orthogonal family of subspaces of `Lp ℝ 2 P`. -/
theorem orthogonalFamily_wienerChaos (hW : IsIsonormal W P) :
    OrthogonalFamily ℝ (fun n ↦ wienerChaos W P n) (fun n ↦ (wienerChaos W P n).subtypeₗᵢ) :=
  OrthogonalFamily.of_pairwise fun _ _ hnm ↦ hW.isOrtho_wienerChaos hnm

/-- For an isonormal process, `Jₙ` vanishes on the Wiener chaos of every order `m ≠ n`. -/
theorem chaosProj_apply_of_mem_wienerChaos_of_ne (hW : IsIsonormal W P) {n m : ℕ} (hnm : n ≠ m)
    {F : Lp ℝ 2 P} (hF : F ∈ wienerChaos W P m) : chaosProj W P n F = 0 :=
  chaosProj_apply_eq_zero_iff.mpr ((hW.isOrtho_wienerChaos hnm).symm hF)

end IsIsonormal

end TauCeti
