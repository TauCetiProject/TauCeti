/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Basic
public import TauCeti.Geometry.Lie.RealReductive.RestrictedWeylGroup
import TauCeti.Geometry.Lie.RealReductive.TraceForm
import TauCeti.Topology.Algebra.Group.Connected

/-!
# The restricted Weyl group and the closed positive chamber

Let `D` be Iwasawa data of a real Lie group `G`, with maximal compact subgroup `K` and maximal
abelian subspace `𝔞` of `𝔭`, and let `W = N_K(𝔞) / Z_K(𝔞)` be the restricted Weyl group
(`TauCeti.Lie.CartanInvolution.restrictedWeylGroup`). It contains the reflection of every restricted
root, so every orbit of `W` in `𝔞` meets the closed positive chamber, and `W` is transitive on the
open chambers. The elements of `W` which come from the identity component `K⁰` of `K` suffice for
this, since they include the reflections
(`TauCeti.Lie.ReductiveCartanDatum.exists_forall_restrictedRoots_mul_nonneg`).

The decomposition `G = K A K`, whose middle factor is unique modulo `W`, is in
`TauCeti.Geometry.Lie.RealReductive.Iwasawa.KAK`.

## Main results

* `TauCeti.Lie.IwasawaData.finite_restrictedWeylGroup`: `W` is finite.
* `TauCeti.Lie.IwasawaData.exists_restrictedWeylGroupAction_mem_chamber`: every orbit of `W` meets
  the closed positive chamber.
* `TauCeti.Lie.IwasawaData.exists_forall_pos_restrictedWeylGroupAction`: `W` is transitive on the
  open chambers.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §5.
-/

public section

open Module
open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie.IwasawaData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

variable (D : IwasawaData I G)

/-- **The restricted Weyl group of Iwasawa data is finite.** -/
instance finite_restrictedWeylGroup : Finite (D.cartan.restrictedWeylGroup D.𝔞) :=
  D.cartan.finite_restrictedWeylGroup D.isMaximalAbelianInP.le_cartanP
    fun _ hX _ hY ↦ D.lie_eq_zero hX hY

/-- The identity component of the fixed subgroup of the reductive Cartan datum of the Cartan
involution of `D` is contained in the fixed subgroup of the Cartan involution. -/
private theorem mem_fixedSubgroup_of_mem_ambientConnectedComponentOfOne [IsTopologicalGroup G]
    {w : G} (hw : w ∈ D.cartan.reductiveCartanDatum.fixedSubgroup.ambientConnectedComponentOfOne) :
    w ∈ D.cartan.fixedSubgroup := by
  have hK := Subgroup.ambientConnectedComponentOfOne_le _ hw
  rwa [D.cartan.toCartanInvolution_reductiveCartanDatum] at hK

/-- `𝔞` is maximal abelian in `𝔭` for the reductive Cartan datum of the Cartan involution. -/
private theorem isMaximalAbelianInP_reductiveCartanDatum :
    D.cartan.reductiveCartanDatum.differential.IsMaximalAbelianInP D.𝔞 := by
  rw [D.cartan.toCartanInvolution_reductiveCartanDatum]
  exact D.isMaximalAbelianInP

/-- **Every orbit of the restricted Weyl group in `𝔞` meets the closed positive chamber.** -/
theorem exists_restrictedWeylGroupAction_mem_chamber (X : D.𝔞) :
    ∃ w, (D.cartan.restrictedWeylGroupAction D.𝔞 w X : LeftInvariantDerivation I G) ∈
      D.chamber := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨H₀, -, hpos⟩ := D.exists_regular
  obtain ⟨w, hw, X', hX', h⟩ :=
    D.cartan.reductiveCartanDatum.exists_forall_restrictedRoots_mul_nonneg
      D.isMaximalAbelianInP_reductiveCartanDatum X H₀
  obtain ⟨v, rfl⟩ := (CartanInvolution.exists_restrictedWeylGroupAction_eq_iff_exists_Ad_eq
    D.isMaximalAbelianInP).2
      ⟨w, D.mem_fixedSubgroup_of_mem_ambientConnectedComponentOfOne hw.1, hX'⟩
  refine ⟨v, D.coe_mem_chamber.2 fun μ hμ ↦ ?_⟩
  rw [hpos] at hμ
  exact nonneg_of_mul_nonneg_left (h μ hμ.1) hμ.2

/-- **The restricted Weyl group is transitive on the open chambers**: every regular element of `𝔞`
is moved by some element of `W` to a point where all positive restricted roots are positive. -/
theorem exists_forall_pos_restrictedWeylGroupAction {X : D.𝔞}
    (hX : ∀ μ ∈ D.𝔞.restrictedRoots, μ X ≠ 0) :
    ∃ w, ∀ μ ∈ D.positiveRestrictedRoots, 0 < μ (D.cartan.restrictedWeylGroupAction D.𝔞 w X) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨H₀, -, hpos⟩ := D.exists_regular
  obtain ⟨w, hw, X', hX', h⟩ := D.cartan.reductiveCartanDatum.exists_forall_restrictedRoots_pos
    D.isMaximalAbelianInP_reductiveCartanDatum hX H₀
  obtain ⟨v, rfl⟩ := (CartanInvolution.exists_restrictedWeylGroupAction_eq_iff_exists_Ad_eq
    D.isMaximalAbelianInP).2
      ⟨w, D.mem_fixedSubgroup_of_mem_ambientConnectedComponentOfOne hw.1, hX'⟩
  refine ⟨v, fun μ hμ ↦ ?_⟩
  rw [hpos] at hμ
  exact h μ hμ.1 hμ.2

end TauCeti.Lie.IwasawaData
