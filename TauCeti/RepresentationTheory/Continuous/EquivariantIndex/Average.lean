/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GraphSpace
public import TauCeti.RepresentationTheory.Compact.Intertwiner.CompactOperator

/-!
# The equivariant index of averaged approximations

Let a compact group `G` act on Hilbert spaces `E` and `F` by strongly continuous unitary
representations `π` and `ρ`, and let `T₀ : π →ⁱL ρ` be an equivariant Fredholm operator. An
operator `T : E →L[𝕜] F` that approximates `T₀` need not commute with the actions, so it has no
equivariant index of its own. Its Haar average
`ContRepresentation.averageIntertwiner π hπ ρ hρ T`, `v ↦ ∫ g, ρ g⁻¹ (T (π g v))`, does. This file
shows that the average inherits the equivariant index of `T₀` in the two ways `T` can be close to
`T₀`:

* **In operator norm.** Averaging over unitary representations is a contraction that fixes `T₀`
  (`ContRepresentation.norm_averageOperator_sub_le_of_isUnitary`), so the average of `T` is at
  least as close to `T₀` as `T` is. By the local constancy of the equivariant index
  (`ContIntertwiningMap.exists_pos_equivariantIndex_eq_of_norm_sub_lt`), there is an `ε > 0` such
  that the average of every `T` with `‖T - T₀‖ < ε` is Fredholm with the equivariant index of `T₀`
  (`ContIntertwiningMap.exists_pos_equivariantIndex_averageIntertwiner_eq_of_norm_sub_lt`).
* **Up to a compact operator.** If `T - T₀` is compact, then the average of `T` is `T₀` plus the
  average of `T - T₀`, which is a compact intertwining map
  (`ContRepresentation.isCompactOperator_averageOperator`). Compact equivariant perturbations keep
  the equivariant index (`ContIntertwiningMap.equivariantIndex_add_of_isCompactOperator`), so the
  average of `T` has the equivariant index of `T₀`
  (`ContIntertwiningMap.exists_equivariantIndex_averageIntertwiner_eq_of_isCompactOperator_sub`).

For an elliptic operator `T₀` commuting with a compact group action on bundles over a compact
manifold, realized from the Sobolev space `H^m` to `L²` with the invariant metrics and density, the
first statement is how non-equivariant approximations of `T₀` are made equivariant without changing
the index, as in the proof of the multiplicativity of the index for external products. The
operators are bounded between fixed Hilbert spaces, for instance a graph space of `T₀` and `L²`,
on which the action is unitary.

**On a common domain.** Such realizations are partial operators `ι x ↦ A x` with domain the range
of an injective `ι : D →L H`, as `H^m` sits in `L²`. If `ι x ↦ A x` is closed, equivariant and
Fredholm on its graph space, the approximations `T : D →L K` are compared with `A` in the norm of
`D →L K`, and their averages are read on the graph space of `A` through the isomorphism
`x ↦ (ι x, A x)`. An operator `B` which, read there, is the average of an operator `T` close
enough to `A` gives a closed equivariant partial operator `ι x ↦ B x`, Fredholm on its graph space
with the equivariant index of `A`.

## Main statements

* `ContIntertwiningMap.exists_pos_equivariantIndex_averageIntertwiner_eq_of_norm_sub_lt`:
  averages of operators close to `T₀` in operator norm have the equivariant index of `T₀`.
* `ContIntertwiningMap.exists_equivariantIndex_averageIntertwiner_eq_of_isCompactOperator_sub`:
  averages of compact perturbations of `T₀` are Fredholm with the equivariant index of `T₀`.
* `exists_pos_equivariantIndex_graphSndIntertwiningMap_eq_of_averageOperator_eq` in
  `ContinuousLinearMap`: operators on a common domain which are averages of norm approximations of
  `A` have the equivariant index of `A`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, for averaging operators over a compact group in the closure of the calculus.
-/

public section

open ContRepresentation

namespace ContIntertwiningMap

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
  (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
  (hπu : π.IsUnitary) (hρu : ρ.IsUnitary)

include hπu hρu

/-- **Averages of norm approximations keep the equivariant index.** For an equivariant Fredholm
operator `T₀` between strongly continuous unitary representations of a compact group on Hilbert
spaces, there is an `ε > 0` such that the Haar average of every operator `T` with
`‖T - T₀‖ < ε` is Fredholm with the equivariant index of `T₀`. -/
theorem exists_pos_equivariantIndex_averageIntertwiner_eq_of_norm_sub_lt (T₀ : π →ⁱL ρ)
    (h₀ : T₀.toContinuousLinearMap.IsFredholm) :
    ∃ ε > 0, ∀ T : E →L[𝕜] F, ‖T - T₀.toContinuousLinearMap‖ < ε →
      ∃ hT : (averageIntertwiner π hπ ρ hρ T).toContinuousLinearMap.IsFredholm,
        (averageIntertwiner π hπ ρ hρ T).equivariantIndex hT hπ hρ =
          T₀.equivariantIndex h₀ hπ hρ := by
  obtain ⟨ε, hε, h⟩ := exists_pos_equivariantIndex_eq_of_norm_sub_lt hπ hρ hπu hρu T₀ h₀
  refine ⟨ε, hε, fun T hT ↦ h _ ?_⟩
  rw [toContinuousLinearMap_averageIntertwiner]
  exact (norm_averageOperator_sub_le_of_isUnitary π hπ ρ hρ hπu hρu T T₀).trans_lt hT

/-- **Averages of compact perturbations keep the equivariant index.** For an equivariant Fredholm
operator `T₀` between strongly continuous unitary representations of a compact group on Hilbert
spaces, the Haar average of every operator `T` with `T - T₀` compact is Fredholm with the
equivariant index of `T₀`. -/
theorem exists_equivariantIndex_averageIntertwiner_eq_of_isCompactOperator_sub (T₀ : π →ⁱL ρ)
    (h₀ : T₀.toContinuousLinearMap.IsFredholm) {T : E →L[𝕜] F}
    (hT : IsCompactOperator (T - T₀.toContinuousLinearMap)) :
    ∃ hT' : (averageIntertwiner π hπ ρ hρ T).toContinuousLinearMap.IsFredholm,
      (averageIntertwiner π hπ ρ hρ T).equivariantIndex hT' hπ hρ =
        T₀.equivariantIndex h₀ hπ hρ := by
  -- The average of `T` is `T₀` plus the compact intertwining map `C`, the average of `T - T₀`.
  set C := averageIntertwiner π hπ ρ hρ (T - T₀.toContinuousLinearMap)
  have hC : IsCompactOperator C.toContinuousLinearMap := by
    rw [toContinuousLinearMap_averageIntertwiner]
    exact isCompactOperator_averageOperator π hπ ρ hρ hT
  have hsum : averageIntertwiner π hπ ρ hρ T = T₀ + C := by
    ext v
    simp [C, averageOperator_sub]
  have hF : (T₀ + C).toContinuousLinearMap.IsFredholm := h₀.add_of_isCompactOperator hC
  refine ⟨by rw [hsum]; exact hF, ?_⟩
  rw [equivariantIndex_congr hsum _ hF]
  exact equivariantIndex_add_of_isCompactOperator hπ hρ hπu hρu h₀ hC

end ContIntertwiningMap

/-! ### Averages of norm approximations on a common domain -/

namespace ContinuousLinearMap

open LinearPMap

variable {𝕜 G D H K : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [CompleteSpace D] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K] [NormedSpace ℝ K]
  [SMulCommClass ℝ 𝕜 K] {π : ContRepresentation 𝕜 G H} {ρ : ContRepresentation 𝕜 G K}
  {ι : D →L[𝕜] H} {hι : Function.Injective ι}
  (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
  (hπu : π.IsUnitary) (hρu : ρ.IsUnitary)

include hπu hρu in
/-- **Averages of norm approximations on a common domain keep the equivariant index.** Let
`A : D →L K` be such that the partial operator `ι x ↦ A x`, with domain `range ι`, is closed,
commutes with unitary representations `π` and `ρ` of a compact group, and is Fredholm on its graph
space. There is a `δ > 0` with the following property. Let `T : D →L K` be any operator with
`‖T - A‖ < δ`, not necessarily equivariant, and let `B : D →L K` be the Haar average of `T` on the
graph space of `A`: both read there through the isomorphism `x ↦ (ι x, A x)` of `D` onto that graph
space (`ContinuousLinearMap.domainOperatorGraphSpaceEquiv`), the Haar average of `T` for the
representation on the graph space and `ρ` is `B`. Then the partial operator `ι x ↦ B x` is closed
and equivariant, and Fredholm on its graph space, with the equivariant index of `A`.

For elliptic operators of order `m` realized in `L²` with domain `H^m`, `D` is `H^m`, the norm of
`D →L K` is that of operators `H^m → L²`, and `B` is the Haar average of a classical approximation
`T` of `A`. -/
theorem exists_pos_equivariantIndex_graphSndIntertwiningMap_eq_of_averageOperator_eq
    {A : D →L[𝕜] K} (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed)
    (hf : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsEquivariant π ρ)
    (hF : (graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm) :
    ∃ δ > 0, ∀ T B : D →L[𝕜] K, ‖T - A‖ < δ →
      ContRepresentation.averageOperator
          ((ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpaceRepresentation π ρ hf)
          (continuous_graphSpaceRepresentation_apply hf hπ hρ) ρ hρ
          (T ∘L ((domainOperatorGraphSpaceEquiv hcl).symm : _ →L[𝕜] D)) =
        B ∘L ((domainOperatorGraphSpaceEquiv hcl).symm : _ →L[𝕜] D) →
      (ι.toLinearMap.domainOperator B.toLinearMap hι).IsClosed ∧
        ∃ (hfB : (ι.toLinearMap.domainOperator B.toLinearMap hι).IsEquivariant π ρ)
          (hFB : (graphSndIntertwiningMap hfB).toContinuousLinearMap.IsFredholm),
          (graphSndIntertwiningMap hfB).equivariantIndex hFB
              (continuous_graphSpaceRepresentation_apply hfB hπ hρ) hρ =
            (graphSndIntertwiningMap hf).equivariantIndex hF
              (continuous_graphSpaceRepresentation_apply hf hπ hρ) hρ := by
  have := hcl.completeSpace_graphSpace
  have hκ := continuous_graphSpaceRepresentation_apply hf hπ hρ
  have hκu := isUnitary_graphSpaceRepresentation hf hπu hρu
  set S := ((domainOperatorGraphSpaceEquiv hcl).symm :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace →L[𝕜] D)
  obtain ⟨r, hr, h⟩ :=
    ContIntertwiningMap.exists_pos_equivariantIndex_averageIntertwiner_eq_of_norm_sub_lt hκ hρ
      hκu hρu (graphSndIntertwiningMap hf) hF
  refine ⟨min r 1 / (‖S‖ + 1), by positivity, fun T B hTA hTB ↦ ?_⟩
  -- On the graph space of `A`, the operator `A` is `A ∘ S`, so `T ∘ S` is close to it.
  have hA : (graphSndIntertwiningMap hf).toContinuousLinearMap = A ∘L S := by
    rw [toContinuousLinearMap_graphSndIntertwiningMap]
    exact (ContinuousLinearEquiv.eq_comp_toContinuousLinearMap_symm _ _ _).2
      (graphSnd_comp_domainOperatorGraphSpaceEquiv hcl)
  have hTS : ‖T ∘L S - (graphSndIntertwiningMap hf).toContinuousLinearMap‖ < min r 1 := by
    rw [hA, ← sub_comp]
    calc ‖(T - A) ∘L S‖ ≤ ‖T - A‖ * ‖S‖ := opNorm_comp_le _ _
      _ ≤ ‖T - A‖ * (‖S‖ + 1) := by gcongr; linarith
      _ < min r 1 := (lt_div_iff₀ (by positivity)).1 hTA
  -- Averaging moves `T ∘ S` no further from `A ∘ S`, so `B ∘ S` is within `1` of it and
  -- `ι x ↦ B x` is closed.
  have hclB : (ι.toLinearMap.domainOperator B.toLinearMap hι).IsClosed :=
    isClosed_domainOperator_of_norm_sub_comp_lt_one hcl (by
      rw [sub_comp, ← hTB, ← hA]
      exact (ContRepresentation.norm_averageOperator_sub_le_of_isUnitary _ hκ ρ hρ hκu hρu _
        _).trans_lt (hTS.trans_le (min_le_right _ _)))
  -- `B` read on the graph space of `A` is an average, so an intertwiner: `ι x ↦ B x` is
  -- equivariant.
  have hfB : (ι.toLinearMap.domainOperator B.toLinearMap hι).IsEquivariant π ρ :=
    isEquivariant_domainOperator_of_toContinuousLinearMap_eq hcl hf
      (ContRepresentation.averageIntertwiner _ hκ ρ hρ (T ∘L S))
      (by rw [ContRepresentation.toContinuousLinearMap_averageIntertwiner, hTB])
  refine ⟨hclB, hfB, ?_⟩
  obtain ⟨hT, hidx⟩ := h (T ∘L S) (hTS.trans_le (min_le_left _ _))
  -- The average of `T ∘ S` is `B` read on the graph space of `A`.
  set e := domainOperatorGraphSpaceRepresentationEquiv hcl hclB hf hfB
  have hBe : ContRepresentation.averageIntertwiner _ hκ ρ hρ (T ∘L S) =
      (graphSndIntertwiningMap hfB).comp e.toContIntertwiningMap := by
    ext v
    rw [ContRepresentation.toContinuousLinearMap_averageIntertwiner, hTB]
    exact (DFunLike.congr_fun
    (toContinuousLinearMap_graphSndIntertwiningMap_comp_domainOperatorGraphSpaceRepresentationEquiv
      hcl hclB hf hfB) v).symm
  have hFB : (graphSndIntertwiningMap hfB).toContinuousLinearMap.IsFredholm := by
    have hFe := hBe ▸ hT
    rw [ContIntertwiningMap.toContinuousLinearMap_comp] at hFe
    exact (isFredholm_comp_equiv (f := e.toContinuousLinearEquiv)).1 hFe
  refine ⟨hFB, ?_⟩
  rw [← ContIntertwiningMap.equivariantIndex_comp_equiv _ e hFB hκ _ hρ, ← hidx]
  exact ContIntertwiningMap.equivariantIndex_congr hBe.symm _ _ hκ hρ

end ContinuousLinearMap
