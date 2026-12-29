/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Corners.CornerChart.Prod
import TauCeti.Geometry.Manifold.Corners.CornerChart.UnitInterval
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Face
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Breaks
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.FiberProduct

/-!
# The parametrized spaces are manifolds with corners

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale pseudo-gradients `X₀` and `X₁`, and let `Φ : [0, 1] × M → M'` be a homotopy which agrees
on `[0, 1] × M` with a `C¹` family `Ψ : ℝ → M → M'` that is Morse–Smale as a homotopy
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`) and whose ends `Ψ 0` and `Ψ 1` are
Morse–Smale maps. The parametrized space `H(x, r)` along `Φ`, from a critical point `x` of `f₀` to a
critical point `r` of `f₁` (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`), consists of
the triples of a parameter `t`, a broken half-trajectory leaving `x` and a broken half-trajectory
arriving at `r`, matched by `Φ t`. These spaces carry the chain homotopies between the maps of DG
Morse complexes along `Φ 0` and along `Φ 1`, whose construction needs their boundaries to be
collared manifolds.

This file charts `H(x, r)` near every configuration, in every index difference. A configuration `w`
can meet the boundary in three ways: it can lie at an end `t = 0` or `t = 1` of the homotopy, break
at the source, and break at the target. If `k` of these conditions hold, counting each break, an
open neighbourhood of `w` is homeomorphic to the corner ball `[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^m`
with `m = ind x - ind r + 1 - k`. The coordinates in `[0, δ)` belong to the conditions, and a
configuration near `w` satisfies one of them exactly when its coordinate there vanishes
(`IsParametrizedMorseSmaleMap.exists_homeomorph_cornerBall_morseParametrizedSpace`). So `H(x, r)` is
a topological manifold with corners of dimension `ind x - ind r + 1`. Consequently:

* its boundary `∂H(x, r)` is locally collared, and by M. Brown's theorem it is collared
  (`IsParametrizedMorseSmaleMap.isCollared_morseParametrizedSpaceBoundary`);
* `∂H(x, r)` is a topological manifold of dimension `ind x - ind r`, corners included
  (`IsParametrizedMorseSmaleMap.nonempty_chartedSpace_morseParametrizedSpaceBoundary`), so it is
  finite when `ind x = ind r` (`IsParametrizedMorseSmaleMap.finite_morseParametrizedSpaceBoundary`).

These are the hypotheses on the boundary in the existence theorem for representing parametrized
chain systems of fundamental classes
(`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units`). For the
continuation spaces along a single map the charts are in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Corner`.

## Proof

The parametrized space is the fibre product over `M'` of `[0, 1] × Ū(x)`, where `Ū(x)` is the Latour
cell of `x` for `X₀`, mapped by the homotopy applied to the parameter and the end, and the Latour
cell of `r` for `-X₁`, mapped by the end. The first factor has product corner charts
(`TauCeti.IsCornerChartAt.exists_prod`, `TauCeti.exists_isCornerChartAt_unitInterval`), in which the
stratum of `(t, a)` is the product of the stratum of `a` with an interval when `0 < t < 1` and with
a point when `t` is an end. So transversality along the strata is the Morse–Smale condition for the
homotopy in the first case and for its end `Ψ 0` or `Ψ 1` in the second, and the fibre product is a
corner ball
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_cornerBall_fiberProduct_neg`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.MorseParametrizedCornerIndex`: the ends and the breaks of a
  configuration, which index its depth coordinates.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`:

* `exists_homeomorph_cornerBall_morseParametrizedSpace`: near every configuration, the parametrized
  space is a corner ball.
* `isLocallyCollared_morseParametrizedSpaceBoundary`, `isCollared_morseParametrizedSpaceBoundary`:
  the boundary of a parametrized space is locally collared, and collared.
* `nonempty_chartedSpace_morseParametrizedSpaceBoundary`: the boundary of a parametrized space is a
  manifold of dimension `ind x - ind r`.
* `finite_morseParametrizedSpaceBoundary`: the boundary of a parametrized space is finite when
  `ind x ≤ ind r`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the parametrized spaces
  of continuation trajectories and the chain homotopies between continuation maps).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (the collaring theorem).
-/

public section

open Function Set Topology Module unitInterval
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {ι : Type*}

namespace IsAdaptedPseudoGradient

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {Φ : C(I × M, M')} {Ψ : ℝ → M → M'} {c₀ c₁ : ι → ℝ}

/-- **The corner indices of a parametrized configuration `w`**: the ends of the homotopy at which it
lies, `0` or `1`, and its breaks at the source and at the target. They index the depth coordinates
of the parametrized space at `w`. -/
abbrev MorseParametrizedCornerIndex
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) : Type _ :=
  {e : ({0, 1} : Set I) // w ∈ range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ e x r)} ⊕
    {z : criticalPoints 𝓘(ℝ, E) f₀ //
        w ∈ range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r)} ⊕
      {z : criticalPoints 𝓘(ℝ, E') f₁ //
        w ∈ range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x z r)}

namespace IsParametrizedMorseSmaleMap

variable (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ) (hΨΦ : ∀ (t : I) (y : M), Ψ t y = Φ (t, y))
  (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0)) (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1))
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ))
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
  (hdense₀ : ∀ y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ y) ⊆ closure (range c₁))

/-- The depth coordinates of `[0, 1] × Ū(x)` at a pair `u` of a parameter and a broken
half-trajectory: the ends of `[0, 1]` equal to the parameter, and the breaks of the
half-trajectory. -/
private abbrev CornerIndex (u : I × hX₀.morseLatourCell c₀ x) : Type _ :=
  {e : ({0, 1} : Set I) // u.1 = e} ⊕
    {z : criticalPoints 𝓘(ℝ, E) f₀ // u.2 ∈ range (hX₀.morseLatourCellComp hc₀ x z)}

include h h0 h1 h₀ hf₀ hΨ hdense₀ in
/-- **Corner charts of `[0, 1] × Ū(x)` in which the homotopy is `C¹`.** Near a pair `u` of a
parameter `t` and a broken half-trajectory leaving `x`, the product of `[0, 1]` with the Latour cell
of `x` is a corner ball whose depth coordinates belong to the ends of `[0, 1]` equal to `t` and to
the breaks of the half-trajectory. In this chart the homotopy, applied to the parameter and the end
of a half-trajectory, is `C¹`, and it is transverse along the stratum to the stable manifolds of
`X₁`. -/
private theorem exists_isCornerChartAt_prod_morseLatourCell [Countable ι]
    (u : I × hX₀.morseLatourCell c₀ x) [Fintype {e : ({0, 1} : Set I) // u.1 = e}]
    [Fintype {z : criticalPoints 𝓘(ℝ, E) f₀ // u.2 ∈ range (hX₀.morseLatourCellComp hc₀ x z)}] :
    ∃ (n m : ℕ) (O : Set (I × hX₀.morseLatourCell c₀ x)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall (CornerIndex hc₀ u)
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) δ)
      (G : (CornerIndex hc₀ u → ℝ) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → M'),
      n + m + Nat.card (CornerIndex hc₀ u) = manifoldMorseIndex 𝓘(ℝ, E) f₀ x + 1 ∧
      IsCornerChartAt 𝓘(ℝ, E') χ u (fun u' ↦ Ψ u'.1 u'.2.val.1) G ∧
      (∀ u' ∈ O, (∀ e : ({0, 1} : Set I), u'.1 = e → u.1 = e) ∧
        ∀ z, u'.2 ∈ range (hX₀.morseLatourCellComp hc₀ x z) →
          u.2 ∈ range (hX₀.morseLatourCellComp hc₀ x z)) ∧
      (∀ u' : O, (∀ e, u'.val.1 = e.val ↔ (χ u').val.1 (.inl e) = 0) ∧
        ∀ z, u'.val.2 ∈ range (hX₀.morseLatourCellComp hc₀ x z.val) ↔
          (χ u').val.1 (.inr z) = 0) ∧
      ∀ b : M', Ψ u.1 u.2.val.1 ∈ hX₁.flow.stableSet b →
        (LinearMap.range (((mfderiv 𝓘(ℝ, (CornerIndex hc₀ u → ℝ) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, E') G 0).toLinearMap :
            _ →ₗ[ℝ] E').comp (.inr ℝ _ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))) :
              Submodule ℝ E') ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Ψ u.1 u.2.val.1)) =
          ⊤ := by
  have := hf₀.finite_criticalPoints.to_subtype
  obtain ⟨n, O₀, δ₀, χ₀, G₀, hn, hχ₀, hsub₀, hz₀, hT⟩ := exists_isCornerChartAt_unitInterval u.1
  obtain ⟨m, O₁, δ₁, χ₁, G₁, hm, hχ₁, hsub₁, hz₁, ht⟩ :=
    h₀.exists_isCornerChartAt_morseLatourCell hf₀ hc₀ hdense₀ u.2
  obtain ⟨O, δ, χ, hχ, hcoord⟩ := hχ₀.exists_prod hχ₁
  have hΨu := hΨ.contMDiffAt (x := ((u.1 : ℝ), u.2.val.1))
  refine ⟨n, m, O, δ, χ, _, ?_, hχ.comp hΨu, fun u' hu' ↦ ?_, fun u' ↦ ?_, fun b hb ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum]
    omega
  · obtain ⟨hu₀, hu₁, -⟩ := hcoord ⟨u', hu'⟩
    exact ⟨hsub₀ _ hu₀, hsub₁ _ hu₁⟩
  · obtain ⟨hu₀, hu₁, hu⟩ := hcoord u'
    rw [cornerCoordProdEquiv_apply, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at hu
    exact ⟨fun e ↦ (hz₀ ⟨_, hu₀⟩ e).trans (Eq.congr (congrFun hu.1.1 e).symm rfl),
      fun z ↦ (hz₁ ⟨_, hu₁⟩ z).trans (Eq.congr (congrFun hu.2.1 z).symm rfl)⟩
  · obtain ⟨a, -, ha⟩ := exists_fst_morseLatourCell_mem_unstableSet hc₀ u.2
    refine eq_top_mono (sup_le_sup_right ?_ _) (h.map_prod_sup_span_mtangentConeAt_eq_top h0 h1
      (fun _ _ ↦ hΨ.mdifferentiableAt one_ne_zero) (z := ((u.1 : ℝ), u.2.val.1))
        (mem_parametrizedPairSlice.2 ⟨u.1.property, ha, hb⟩) hT)
    refine (Submodule.map_mono (Submodule.prod_mono le_rfl (ht a ha))).trans_eq ?_
    exact (congrArg _ (hχ₀.range_mfderiv_prodMap_comp_inr hχ₁)).symm.trans
      (hχ.range_mfderiv_comp_comp_inr (hΨu.mdifferentiableAt one_ne_zero)).symm

include h hΨΦ h0 h1 h₀ h₁ hf₀ hΨ hdense₀ hdense₁ in
/-- The chart of `exists_homeomorph_cornerBall_morseParametrizedSpace`, with the depth coordinates
indexed by the ends equal to the parameter and the breaks of the two half-trajectories. -/
private theorem exists_homeomorph_cornerBall_breaks [Countable ι]
    (hc₁' : ∀ i (z : criticalPoints 𝓘(ℝ, E') (-f₁)), (-c₁) i ≠ (-f₁) z)
    {r' : criticalPoints 𝓘(ℝ, E') (-f₁)} (hr : r'.val = r)
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r') :
    ∃ (m : ℕ) (O : Set (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r')) (δ : ℝ)
      (χ : O ≃ₜ cornerBall (CornerIndex hc₀ (w.val.1, w.val.2.1) ⊕
        {z : criticalPoints 𝓘(ℝ, E') (-f₁) //
          w.val.2.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)})
        (EuclideanSpace ℝ (Fin m)) δ),
      m + Nat.card (CornerIndex hc₀ (w.val.1, w.val.2.1) ⊕
        {z : criticalPoints 𝓘(ℝ, E') (-f₁) //
          w.val.2.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)}) +
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ x + 1 ∧
      IsOpen O ∧ w ∈ O ∧ 0 < δ ∧ ∀ w' : O,
        ((∀ e : ({0, 1} : Set I), w'.val.val.1 = e → w.val.1 = e) ∧
          (∀ z, w'.val.val.2.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z) →
            w.val.2.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z)) ∧
          ∀ z, w'.val.val.2.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z) →
            w.val.2.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)) ∧
        (∀ e, w'.val.val.1 = e.val ↔ (χ w').val.1 (.inl (.inl e)) = 0) ∧
        (∀ z, w'.val.val.2.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z.val) ↔
          (χ w').val.1 (.inl (.inr z)) = 0) ∧
        ∀ z, w'.val.val.2.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z.val) ↔
          (χ w').val.1 (.inr z) = 0 := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.neg.finite_criticalPoints.to_subtype
  cases nonempty_fintype {e : ({0, 1} : Set I) // w.val.1 = e}
  cases nonempty_fintype {z : criticalPoints 𝓘(ℝ, E) f₀ //
    w.val.2.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z)}
  obtain ⟨n, m₀, O₀, δ₀, χ₀, G₀, hm₀, hχ₀, hsub₀, hz₀, ht₀⟩ :=
    exists_isCornerChartAt_prod_morseLatourCell h h0 h1 h₀ hf₀ hΨ hc₀ hdense₀ (w.val.1, w.val.2.1)
  -- Regrouped as a space of pairs, the parametrized space is a fibre product with a Latour cell.
  let S : Set ((I × hX₀.morseLatourCell c₀ x) × (hX₁.neg hf₁).morseLatourCell (-c₁) r') :=
    {p | Ψ p.1.1 p.1.2.val.1 = p.2.val.1}
  let e : S ≃ₜ hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r' :=
    (Homeomorph.prodAssoc _ _ _).subtype fun p ↦ by
      rw [mem_morseParametrizedSpace]
      exact Eq.congr (hΨΦ _ _) rfl
  have he (w' : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r') :
      (e.symm w').val = ((w'.val.1, w'.val.2.1), w'.val.2.2) := rfl
  obtain ⟨m, O, δ, χ, hm, hO, hwO, hδ, hχ⟩ :=
    h₁.exists_homeomorph_cornerBall_fiberProduct_neg hf₁ hc₁' (hr ▸ hdense₁) (S := S)
      (w := e.symm w) (fun _ ↦ Iff.rfl) (by rwa [he]) ht₀
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hm
  refine ⟨m, e.symm ⁻¹' O, δ, (e.symm.subtype fun _ ↦ Iff.rfl).trans χ, ?_,
    hO.preimage e.symm.continuous, hwO, hδ, fun w' ↦ ?_⟩
  · rw [Nat.card_sum, ← hr]
    -- The breaks at the target in `hm` are those of `e.symm w`, whose components are those of `w`.
    simp only [he] at hm
    omega
  · obtain ⟨⟨hw₀, hl⟩, hsub₁, hz₁⟩ := hχ ⟨e.symm w', w'.property⟩
    exact ⟨⟨(hsub₀ _ hw₀).1, (hsub₀ _ hw₀).2, hsub₁⟩, fun i ↦ hl (.inl i) ▸ (hz₀ ⟨_, hw₀⟩).1 i,
      fun z ↦ hl (.inr z) ▸ (hz₀ ⟨_, hw₀⟩).2 z, hz₁⟩

include h hΨΦ h0 h1 h₀ h₁ hf₀ hΨ hc₀ hc₁ hdense₀ hdense₁

/-- **The parametrized spaces are manifolds with corners.** Let `X₀` and `X₁` be Morse–Smale
pseudo-gradients of Morse functions `f₀` on `M` and `f₁` on `M'`, and let `Φ : [0, 1] × M → M'`
agree on `[0, 1] × M` with a Morse–Smale homotopy `Ψ : ℝ → M → M'` of class `C¹` whose ends `Ψ 0`
and `Ψ 1` are Morse–Smale maps. Record configurations on countably many levels that avoid the
critical values, dense between `f₀ x` and the critical values of `f₀` below it and between `f₁ r`
and those of `f₁` above it.

Near every configuration `w` from `x` to `r`, the parametrized space `H(x, r)` along `Φ` is
homeomorphic to a corner ball `[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^m` with `m + k + ind r = ind x + 1`,
where `k` counts the breaks of `w`, at the source and at the target, and the end of the homotopy at
which `w` lies, if there is one. A configuration near `w` breaks only at breaks of `w` and lies at
an end only if `w` does, and it breaks at one of them, or lies at this end, exactly when the
corresponding coordinate vanishes. -/
theorem exists_homeomorph_cornerBall_morseParametrizedSpace [Countable ι]
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) :
    ∃ (m : ℕ) (O : Set (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall (MorseParametrizedCornerIndex hc₀ hc₁ w) (EuclideanSpace ℝ (Fin m)) δ),
      m + Nat.card (MorseParametrizedCornerIndex hc₀ hc₁ w) + manifoldMorseIndex 𝓘(ℝ, E') f₁ r =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x + 1 ∧
      IsOpen O ∧ w ∈ O ∧ 0 < δ ∧
      (∀ w' ∈ O,
        (∀ e : ({0, 1} : Set I),
          w' ∈ range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ e x r) →
            w ∈ range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ e x r)) ∧
        (∀ z, w' ∈ range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r) →
          w ∈ range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r)) ∧
        ∀ z, w' ∈ range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x z r) →
          w ∈ range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x z r)) ∧
      ∀ w' : O,
        (∀ e, w'.val ∈ range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ e.val x r) ↔
          (χ w').val.1 (.inl e) = 0) ∧
        (∀ z, w'.val ∈ range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z.val r) ↔
          (χ w').val.1 (.inr (.inl z)) = 0) ∧
        ∀ z, w'.val ∈ range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x z.val r) ↔
          (χ w').val.1 (.inr (.inr z)) = 0 := by
  let r' : criticalPoints 𝓘(ℝ, E') (-f₁) := Set.equivOfEq criticalPoints_neg.symm r
  have hc₁' := neg_apply_ne_of_forall_criticalPoints_ne hc₁
  have hI {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r} {t : I} :
      w ∈ range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r) ↔ w.val.1 = t :=
    Set.ext_iff.1 (range_morseParametrizedSpaceIncl t _ _) w
  -- The ends are those equal to the parameter, and the breaks those of the two half-trajectories.
  let eI : {e : ({0, 1} : Set I) // w.val.1 = e} ≃ {e : ({0, 1} : Set I) //
      w ∈ range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ e x r)} :=
    Equiv.subtypeEquivRight fun _ ↦ hI.symm
  let e₀ : {z : criticalPoints 𝓘(ℝ, E) f₀ //
      w.val.2.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z)} ≃ {z : criticalPoints 𝓘(ℝ, E) f₀ //
        w ∈ range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r)} :=
    Equiv.subtypeEquivRight fun z ↦ (mem_range_morseParametrizedSpaceSourceComp_iff hc₀).symm
  let e₁ : {z : criticalPoints 𝓘(ℝ, E') f₁ //
      w ∈ range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x z r)} ≃
        {z : criticalPoints 𝓘(ℝ, E') (-f₁) //
          w.val.2.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)} :=
    (Set.equivOfEq criticalPoints_neg.symm).subtypeEquiv fun z ↦
      mem_range_morseParametrizedSpaceTargetComp_iff hc₁
  obtain ⟨m, O, δ, χ, hm, hO, hwO, hδ, hχ⟩ := exists_homeomorph_cornerBall_breaks h hΨΦ h0 h1 h₀ h₁
    hf₀ hΨ hc₀ hdense₀ hdense₁ hc₁' (r' := r') rfl w
  let e := ((eI.sumCongr e₀).sumCongr e₁.symm).trans (Equiv.sumAssoc _ _ _)
  -- The depth coordinate at a corner index is that of `χ` at the corresponding end or break.
  have hχe (w' : O) {i j} (hij : e.symm i = j) :
      (χ w').val.1 j = 0 ↔ (χ.trans (cornerBallCongr e δ) w').val.1 i = 0 := by
    simp only [Homeomorph.trans_apply, coe_cornerBallCongr_apply, Function.comp_apply, hij]
  have heI (i) : e.symm (.inl i) = .inl (.inl ⟨i.val, hI.1 i.property⟩) := by
    simp [e, eI, Subtype.ext_iff]
  have he₀ (z) : e.symm (.inr (.inl z)) = .inl (.inr ⟨z.val,
      (mem_range_morseParametrizedSpaceSourceComp_iff hc₀).1 z.property⟩) := by
    simp [e, e₀, Subtype.ext_iff]
  have he₁ (z) : e.symm (.inr (.inr z)) = .inr ⟨Set.equivOfEq criticalPoints_neg.symm z.val,
      (mem_range_morseParametrizedSpaceTargetComp_iff hc₁).1 z.property⟩ := by
    simp [e, e₁]
  refine ⟨m, O, δ, χ.trans (cornerBallCongr e δ), (Nat.card_congr e) ▸ hm, hO, hwO, hδ,
    fun w' hw' ↦ ⟨fun i hi ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun w' ↦ ⟨fun i ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · exact hI.2 ((hχ ⟨w', hw'⟩).1.1 i (hI.1 hi))
  · exact (mem_range_morseParametrizedSpaceSourceComp_iff hc₀).2 ((hχ ⟨w', hw'⟩).1.2.1 z
      ((mem_range_morseParametrizedSpaceSourceComp_iff hc₀).1 hz))
  · exact (mem_range_morseParametrizedSpaceTargetComp_iff hc₁).2 ((hχ ⟨w', hw'⟩).1.2.2 _
      ((mem_range_morseParametrizedSpaceTargetComp_iff hc₁).1 hz))
  · exact (hI.trans ((hχ w').2.1 ⟨i.val, _⟩)).trans (hχe w' (heI i))
  · exact ((mem_range_morseParametrizedSpaceSourceComp_iff hc₀).trans
      ((hχ w').2.2.1 ⟨z.val, _⟩)).trans (hχe w' (he₀ z))
  · exact ((mem_range_morseParametrizedSpaceTargetComp_iff hc₁).trans
      ((hχ w').2.2.2 ⟨Set.equivOfEq criticalPoints_neg.symm z.val, _⟩)).trans (hχe w' (he₁ z))

/-- Near every configuration the parametrized space is a corner ball of dimension
`ind x - ind r + 1` whose faces are the boundary. -/
private theorem exists_homeomorph_cornerBall_mem_boundary_iff [Countable ι]
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) :
    ∃ (m : ℕ) (O : Set (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall (MorseParametrizedCornerIndex hc₀ hc₁ w) (EuclideanSpace ℝ (Fin m)) δ),
      m + Nat.card (MorseParametrizedCornerIndex hc₀ hc₁ w) + manifoldMorseIndex 𝓘(ℝ, E') f₁ r =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x + 1 ∧
      IsOpen O ∧ w ∈ O ∧ ∀ w' : O,
        w'.val ∈ hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r ↔
          ∃ i, (χ w').val.1 i = 0 := by
  obtain ⟨m, O, δ, χ, hm, hO, hwO, -, hsub, hχ⟩ :=
    h.exists_homeomorph_cornerBall_morseParametrizedSpace hΨΦ h0 h1 h₀ h₁ hf₀ hΨ hc₀ hc₁ hdense₀
      hdense₁ w
  refine ⟨m, O, δ, χ, hm, hO, hwO, fun w' ↦ ?_⟩
  obtain ⟨hI, hs, ht⟩ := hsub w' w'.property
  rw [morseParametrizedSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r hdense₀ hdense₁, mem_union,
    mem_union, mem_union, mem_iUnion, mem_iUnion, or_assoc, Sum.exists, Sum.exists]
  refine or_congr ⟨?_, fun ⟨⟨⟨e, he⟩, hw⟩, hz⟩ ↦ ?_⟩ (or_congr
    ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z, hs z hz⟩, ((hχ w').2.1 _).1 hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, ((hχ w').2.1 z).2 hz⟩⟩
    ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z, ht z hz⟩, ((hχ w').2.2 _).1 hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, ((hχ w').2.2 z).2 hz⟩⟩)
  · rintro (hw | hw)
    · exact ⟨⟨⟨0, Or.inl rfl⟩, hI _ hw⟩, ((hχ w').1 _).1 hw⟩
    · exact ⟨⟨⟨1, Or.inr rfl⟩, hI _ hw⟩, ((hχ w').1 _).1 hw⟩
  · have hw' := ((hχ w').1 _).2 hz
    rcases he with rfl | rfl
    exacts [Or.inl hw', Or.inr hw']

/-- **The boundary of a parametrized space is locally collared**, in every index difference: each
configuration at an end of the homotopy or with a broken half-trajectory has an open neighbourhood
`U` in `∂H(x, r)` with a collar, an open embedding `U × [0, 1) → H(x, r)` which is the inclusion at
depth `0`. In a corner chart, `∂H(x, r)` consists of the faces of the corner ball. -/
theorem isLocallyCollared_morseParametrizedSpaceBoundary [Countable ι] :
    IsLocallyCollared (Subtype.val : hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r →
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  refine isLocallyCollared_iff.2 fun w ↦ ?_
  obtain ⟨m, O, δ, χ, -, hO, hwO, hB⟩ := exists_homeomorph_cornerBall_mem_boundary_iff h hΨΦ
    h0 h1 h₀ h₁ hf₀ hΨ hc₀ hc₁ hdense₀ hdense₁ w.val
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO,
    hO.exists_isCollar_of_homeomorph_cornerBall χ hB⟩

/-- **The boundary of a parametrized space along a Morse–Smale homotopy is collared**, in every
index difference: there is an open embedding `∂H(x, r) × [0, 1) → H(x, r)` which is the inclusion at
depth `0`. The homotopy is of class `C¹` with Morse–Smale ends, for Morse–Smale pseudo-gradients of
Morse functions `f₀` and `f₁`, and configurations are recorded on countably many levels that avoid
the critical values, dense between `f₀ x` and the critical values of `f₀` below it and between
`f₁ r` and those of `f₁` above it. This is the collar hypothesis of
`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units`. -/
theorem isCollared_morseParametrizedSpaceBoundary [Countable ι] :
    IsCollared (Subtype.val : hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r →
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) := by
  have := IsMorseSmale.compactSpace_morseParametrizedSpace Φ h₀ h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x r
  have : CompactSpace (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) :=
    isCompact_iff_compactSpace.1 (IsMorseSmale.isClosed_morseParametrizedSpaceBoundary hc₀ hc₁ h₀ h₁
      hf₀ x r hdense₀ hdense₁).isCompact
  exact (h.isLocallyCollared_morseParametrizedSpaceBoundary hΨΦ h0 h1 h₀ h₁ hf₀ hΨ hc₀ hc₁ hdense₀
    hdense₁).isCollared Subtype.val_injective

/-- **The boundary of a parametrized space is a manifold of dimension `ind x - ind r`**, in every
index difference, also at the configurations which lie at an end and are broken, or are broken more
than once: in a corner chart, `∂H(x, r)` consists of the faces of the corner ball, and projecting
the corner along its diagonal straightens them. When `ind x < ind r` the boundary is empty, and
every `d` serves. -/
theorem nonempty_chartedSpace_morseParametrizedSpaceBoundary [Countable ι] {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun w ↦ ?_
  obtain ⟨m, O, δ, χ, hm, hO, hwO, hB⟩ := exists_homeomorph_cornerBall_mem_boundary_iff h hΨΦ
    h0 h1 h₀ h₁ hf₀ hΨ hc₀ hc₁ hdense₀ hdense₁ w.val
  -- `w` lies on some face, so the corner has positive codimension.
  obtain ⟨i, -⟩ := (hB ⟨w, hwO⟩).1 w.property
  have := Nonempty.intro i
  have hk := Nat.card_pos (α := MorseParametrizedCornerIndex hc₀ hc₁ w.val)
  exact hO.exists_openPartialHomeomorph_of_homeomorph_cornerBall χ hB
    (by rw [finrank_euclideanSpace_fin]; omega) hwO

/-- **The boundary of a parametrized space of dimension at most one is finite.** If
`ind x ≤ ind r`, only finitely many configurations from `x` to `r` lie at an end of the homotopy or
are broken: `∂H(x, r)` is a compact manifold of dimension zero. -/
theorem finite_morseParametrizedSpaceBoundary [Countable ι]
    (hxr : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r).Finite := by
  have := IsMorseSmale.compactSpace_morseParametrizedSpace Φ h₀ h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x r
  obtain ⟨hC⟩ := h.nonempty_chartedSpace_morseParametrizedSpaceBoundary (d := 0) hΨΦ h0 h1 h₀ h₁ hf₀
    hΨ hc₀ hc₁ hdense₀ hdense₁ fun hrx ↦ by omega
  exact (IsMorseSmale.isClosed_morseParametrizedSpaceBoundary hc₀ hc₁ h₀ h₁ hf₀ x r hdense₀
    hdense₁).isCompact.finite
      (isDiscrete_iff_discreteTopology.2 (hC.discreteTopology (EuclideanSpace ℝ (Fin 0))))

end IsParametrizedMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
