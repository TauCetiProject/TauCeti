/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Complex.OperatorNorm

/-!
# Coordinates of local Sobolev maps

A map into a finite-dimensional real normed space is locally Sobolev of order `k` if and
only if all its coordinates in a finite basis are (the local `Lᵖ` criterion
`Module.Basis.memLpLoc_iff` lives in `TauCeti.MeasureTheory.Function.MemLpLoc`). These
criteria allow scalar local estimates to be applied to vector-valued maps without choosing
compatible representatives of their iterated weak derivatives.

The criteria include the zero-dimensional codomain, order zero, and the exponent infinity.
They also show that testing one basis is equivalent to testing every basis.
Conversely, real functions in a local Sobolev class, one for each vector of a finite basis,
are the coordinates of a single map in that class (`Module.Basis.exists_memWkpLoc_repr_eq`).

For maps on `ℂ`, a weak derivative `D` is likewise tested through its two partial derivatives
`z ↦ D z 1` and `z ↦ D z I`: `TauCeti.memWkpLoc_succ_iff_apply_one_apply_I` characterises
`W^{k+1,q}_loc(U)` by local `L^q` membership and these two partial derivatives lying in
`W^{k,q}_loc(U)`, for an arbitrary codomain. In the other direction,
`TauCeti.exists_hasWeakFDerivOn_eLpNorm_le_add` assembles a weak derivative, with an `L^q` bound,
from weak derivatives along `1` and `I`.

On an open set, the precise representative of a locally `Lᵖ` map is reconstructed from the
precise representatives of its coordinates wherever these are continuous
(`Module.Basis.eqOn_preciseRepresentative_sum_repr`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (vector-valued Sobolev spaces).
-/

public noncomputable section

open TauCeti MeasureTheory

namespace Module.Basis

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : ENNReal} {U : Set ℂ} {k : ℕ} {f : ℂ → F}

variable {ι : Type*} [Finite ι]

/-- Local Sobolev membership of every order can be tested in any finite basis.
Scalar coordinate witnesses may be chosen independently; finite sums reconstruct the map
in the same Sobolev class. -/
theorem memWkpLoc_iff (b : Module.Basis ι ℝ F) :
    MemWkpLoc p U k f ↔ ∀ i, MemWkpLoc p U k (fun z => b.repr (f z) i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  constructor
  · intro h i
    exact h.clm_comp ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap)
  · intro h
    have hs : MemWkpLoc p U k (fun z => ∑ i, b.repr (f z) i • b i) := by
      apply MemWkpLoc.sum
      intro i _
      exact (h i).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
    simpa only [b.sum_repr] using hs

/-- Real functions `v i` in `MemWkpLoc p U k`, one for each vector of a finite basis `b` of `F`,
are the coordinates in `b` of a single function `ℂ → F` in `MemWkpLoc p U k`. -/
theorem exists_memWkpLoc_repr_eq (b : Module.Basis ι ℝ F) {v : ι → ℂ → ℝ}
    (hv : ∀ i, MemWkpLoc p U k (v i)) :
    ∃ V : ℂ → F, MemWkpLoc p U k V ∧ ∀ i, (fun z => b.repr (V z) i) = v i := by
  have := Fintype.ofFinite ι
  have hrepr : ∀ i, (fun z => b.repr (b.equivFun.symm fun j => v j z) i) = v i := fun i =>
    funext fun z => by rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]
  exact ⟨_, b.memWkpLoc_iff.2 fun i => (hrepr i).symm ▸ hv i, hrepr⟩

end Module.Basis

namespace Module.Basis

open TopologicalSpace TauCeti.MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
  {p : ENNReal} {Ω : Opens ℂ} {f : ℂ → F}

/-- On an open set `Ω`, the precise representative of a locally `Lᵖ` map, `1 ≤ p`, whose
coordinates in a finite basis `b` have precise representatives continuous on `Ω`, is the
combination of those precise representatives with the vectors of `b`. -/
theorem eqOn_preciseRepresentative_sum_repr (b : Module.Basis ι ℝ F) (hp : 1 ≤ p)
    (hf : MemLpLoc p Ω f)
    (hc : ∀ i, ContinuousOn (preciseRepresentative volume fun z => b.repr (f z) i) Ω) :
    Set.EqOn (preciseRepresentative volume f)
      (fun z => ∑ i, preciseRepresentative volume (fun w => b.repr (f w) i) z • b i) Ω := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    (hf.locallyIntegrableOn hp Ω.isOpen.isLocallyClosed) ?_
    (continuousOn_finsetSum _ fun i _ => (hc i).smul continuousOn_const)
  have hcoord : ∀ i, (fun z => b.repr (f z) i) =ᵐ[volume.restrict Ω]
      preciseRepresentative volume fun z => b.repr (f z) i := fun i =>
    (b.memLpLoc_iff.1 hf i).ae_eq_preciseRepresentative hp
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  conv_lhs => rw [← b.sum_repr (f z)]
  exact Finset.sum_congr rfl fun i _ => by rw [← hz i]

end Module.Basis

/-! ### Local Sobolev classes through the two partial derivatives -/

namespace TauCeti

open Complex TopologicalSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ENNReal} {U : Set ℂ} {k : ℕ}

/-- **Assembling a weak derivative from its partial derivatives.** A locally `L^q` map with a
weak derivative `D` on the interior of `U` whose partial derivatives `z ↦ D z 1` and `z ↦ D z I`
lie in `W^{k,q}_loc(U)` lies in `W^{k+1,q}_loc(U)`. The derivative `D` is rebuilt from its two
partial derivatives with `ContinuousLinearMap.smulRightL`. -/
theorem MemLpLoc.memWkpLoc_succ_of_hasWeakFDerivOn {ξ : ℂ → V} {D : ℂ → ℂ →L[ℝ] V}
    (hξ : MemLpLoc q U ξ) (hD : HasWeakFDerivOn volume (Opens.interior U) ξ D)
    (h1 : MemWkpLoc q U k fun z => D z 1) (hI : MemWkpLoc q U k fun z => D z I) :
    MemWkpLoc q U (k + 1) ξ := by
  have := hD.completeSpace
  refine memWkpLoc_succ_iff.2 ⟨hξ, D, hD, ?_⟩
  rw [ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM D]
  exact (h1.clm_comp _).add (hI.clm_comp _)

/-- **A weak derivative from two weak partial derivatives.** If a locally integrable `u` on an
open set of `ℂ` has weak derivatives `g₁` and `gI` along `1` and `I`, then it has a weak Fréchet
derivative there, whose `L^q` norm is at most the sum of the `L^q` norms of `g₁` and `gI`. -/
theorem exists_hasWeakFDerivOn_eLpNorm_le_add [CompleteSpace V] [Fact (1 ≤ q)] {W : Opens ℂ}
    {u g₁ gI : ℂ → V} (hloc : LocallyIntegrableOn u W volume)
    (hg₁ : HasWeakLineDerivOn volume W u g₁ 1) (hgI : HasWeakLineDerivOn volume W u gI I) :
    ∃ D : ℂ → ℂ →L[ℝ] V, HasWeakFDerivOn volume W u D ∧
      eLpNorm D q (volume.restrict W) ≤
        eLpNorm g₁ q (volume.restrict W) + eLpNorm gI q (volume.restrict W) := by
  let D : ℂ → ℂ →L[ℝ] V := fun z => reCLM.smulRight (g₁ z) + imCLM.smulRight (gI z)
  have hD1 (z : ℂ) : D z 1 = g₁ z := by simp [D]
  have hDI (z : ℂ) : D z I = gI z := by simp [D]
  refine ⟨D, Complex.basisOneI.hasWeakFDerivOn_of_forall hloc fun i => ?_, ?_⟩
  · fin_cases i
    · simpa [hD1] using hg₁
    · simpa [hDI] using hgI
  · have hm₁ := hg₁.locallyIntegrableOn_deriv.aestronglyMeasurable
    have hmI := hgI.locallyIntegrableOn_deriv.aestronglyMeasurable
    have hmD : AEStronglyMeasurable D (volume.restrict W) :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ V reCLM).continuous.comp_aestronglyMeasurable
        hm₁).add
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ V imCLM).continuous.comp_aestronglyMeasurable
        hmI)
    calc eLpNorm D q (volume.restrict W)
        ≤ eLpNorm (fun z => ‖g₁ z‖ + ‖gI z‖) q (volume.restrict W) := by
          refine eLpNorm_mono_real hmD fun z => ?_
          refine (norm_add_le _ _).trans_eq ?_
          simp [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ eLpNorm (fun z => ‖g₁ z‖) q (volume.restrict W) +
          eLpNorm (fun z => ‖gI z‖) q (volume.restrict W) :=
          eLpNorm_add_le (f := fun z => ‖g₁ z‖) (g := fun z => ‖gI z‖) Fact.out
      _ = eLpNorm g₁ q (volume.restrict W) + eLpNorm gI q (volume.restrict W) := by
          rw [eLpNorm_norm _ hm₁, eLpNorm_norm _ hmI]

/-- **Local Sobolev classes through partial derivatives.** A map lies in `W^{k+1,q}_loc(U)`
exactly when it is locally `L^q` on `U` and has a weak derivative on the interior of `U` whose
partial derivatives `z ↦ D z 1` and `z ↦ D z I` lie in `W^{k,q}_loc(U)`. -/
theorem memWkpLoc_succ_iff_apply_one_apply_I {ξ : ℂ → V} :
    MemWkpLoc q U (k + 1) ξ ↔ MemLpLoc q U ξ ∧ ∃ D : ℂ → ℂ →L[ℝ] V,
      HasWeakFDerivOn volume (Opens.interior U) ξ D ∧
        (MemWkpLoc q U k fun z => D z 1) ∧ MemWkpLoc q U k fun z => D z I := by
  refine ⟨fun h => ?_, fun ⟨hξ, D, hD, h1, hI⟩ =>
    hξ.memWkpLoc_succ_of_hasWeakFDerivOn hD h1 hI⟩
  obtain ⟨hξ, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 h
  have := hD.completeSpace
  exact ⟨hξ, D, hD, hDk.clm_comp (ContinuousLinearMap.apply ℝ V 1),
    hDk.clm_comp (ContinuousLinearMap.apply ℝ V I)⟩

end TauCeti
