/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LinearAlgebra.Quotient.Prod
public import TauCeti.LowDimTopology.Heegaard.AddBasepoint.Grading
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Minus
public import TauCeti.LowDimTopology.Heegaard.Flavor.Homology
public import TauCeti.LowDimTopology.Heegaard.Grading
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Grading

/-!
# The flavored homology and the Maslov gradings of connected sums with `S¹ × S²`

The connected sum `Y # (S¹ × S²)` of a pointed Heegaard diagram with the genus-one diagram of
`S¹ × S²`, taken in a region `r₀` (`TauCeti.HeegaardRegionSystem.sumCircleTimesSphere`), has the
generators `(x, i)` of the original diagram paired with one of the two new intersection points
`p = 0` and `q = 1`. The file `TauCeti.LowDimTopology.Heegaard.ConnectedSum.Minus` shows that, under
the splitting of the chains into their components at the generators `(x, p)` and `(x, q)`
(`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`), the minus, infinity and plus
differentials of the connected sum are two copies of those of `Y`. This file draws the
consequences for the homology and for the gradings.

* **The Maslov gradings.** For a domain of the connected sum from `(x, i)` to `(y, j)`, the
  quantity `μ(D) - 2 ∑ᵢ n_{zᵢ}(D)` recorded by a Maslov grading is that of its restriction to the
  old regions plus `j - i`
  (`TauCeti.HeegaardRegionSystem.maslovIndex_sub_two_mul_sum_sumCircleTimesSphere`). So a grading
  `gr'` of the generators of the connected sum is a Maslov grading, or a Maslov grading modulo a
  subgroup `Λ` of `ℚ`, exactly when `x ↦ gr'(x, p)` is one for the original diagram and
  `gr'(x, q) = gr'(x, p) - 1`, modulo `Λ`, for every `x`
  (`TauCeti.HeegaardRegionSystem.isMaslovGradingMod_sumCircleTimesSphere_iff`,
  `TauCeti.HeegaardRegionSystem.isMaslovGrading_sumCircleTimesSphere_iff`); the second condition
  comes from the bigon `B₁` from `(x, p)` to `(x, q)`, of Maslov index one and away from the
  basepoints. The Maslov gradings of the connected sum are therefore exactly the gradings
  `(x, i) ↦ gr(x) - i` (`TauCeti.HeegaardRegionSystem.addBasepointGrading`) for the Maslov
  gradings `gr` of `Y`
  (`TauCeti.HeegaardRegionSystem.isMaslovGrading_sumCircleTimesSphere_iff_exists`): the two
  generators `p` and `q` of the factor `W` lie in degrees `0` and `-1`. For the genus-one
  diagram of a lens space this pins down the gradings of `L(p, q) # (S¹ × S²)` up to one constant
  for each generator of `L(p, q)`
  (`TauCeti.HeegaardRegionSystem.isMaslovGrading_sumCircleTimesSphere_lensSpace_iff`).
* **The flavored homology.** The splitting carries `CF⁻ ⊆ CF^∞` onto the product of two copies of
  `CF⁻(Y)` (`TauCeti.HeegaardRegionSystem.map_minusLattice_addBasepointChainProdEquiv`), so it
  descends to a splitting `CF⁺(Y # (S¹ × S²)) ≅ CF⁺(Y) × CF⁺(Y)`
  (`TauCeti.HeegaardRegionSystem.sumCircleTimesSpherePlusChainProdEquiv`) intertwining the plus
  differentials. When the minus differential of `Y` squares to zero, these splittings induce
  isomorphisms of `(ZMod 2)[X]`-modules, with `X` acting as `U`,
  `HF°(Y # (S¹ × S²)) ≅ HF°(Y) × HF°(Y)` for `° = -, ∞, +`
  (`TauCeti.HeegaardRegionSystem.minusHomologySumCircleTimesSphereEquiv`,
  `TauCeti.HeegaardRegionSystem.infinityHomologySumCircleTimesSphereEquiv`,
  `TauCeti.HeegaardRegionSystem.plusHomologySumCircleTimesSphereEquiv`). This is
  `HF°(Y # (S¹ × S²)) ≅ HF°(Y) ⊗ W`, with `W = 𝔽₂ × 𝔽₂` spanned by `p` and `q`.
* **The degrees.** Grade the generators of the connected sum by `(x, i) ↦ gr(x) - i`, the first
  copy of the chains of `Y` by `gr` and the second by its shift by one. Then the splittings of
  `CF⁻`, `CF^∞` and `CF⁺` have degree zero
  (`isHomogeneous_addBasepointChainProdEquiv_minusGrading_sumCircleTimesSphere`,
  `isHomogeneous_addBasepointChainProdEquiv_infinityGrading_sumCircleTimesSphere`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_sumCircleTimesSpherePlusChainProdEquiv`), as the
  splitting of the hat chains already does
  (`TauCeti.HeegaardRegionSystem.isHomogeneous_addBasepointChainProdEquiv`, which applies to the
  connected sum because it has the generators of the diagram with an added basepoint). So the
  copy of `HF°(Y)` at `q` is shifted down by one.

As in `TauCeti.LowDimTopology.Heegaard.MinusDifferential`, these are counts of domains rather than
of holomorphic disks.

## Main definitions

* `TauCeti.HeegaardRegionSystem.sumCircleTimesSpherePlusChainProdEquiv`: the splitting of the chain
  group of `CF⁺` of the connected sum.
* `TauCeti.HeegaardRegionSystem.minusHomologySumCircleTimesSphereEquiv`,
  `TauCeti.HeegaardRegionSystem.infinityHomologySumCircleTimesSphereEquiv`,
  `TauCeti.HeegaardRegionSystem.plusHomologySumCircleTimesSphereEquiv`: the induced isomorphisms
  `HF°(Y # (S¹ × S²)) ≅ HF°(Y) × HF°(Y)`.

## Main results

* `TauCeti.HeegaardRegionSystem.isMaslovGradingMod_sumCircleTimesSphere_iff`,
  `TauCeti.HeegaardRegionSystem.isMaslovGrading_sumCircleTimesSphere_iff`,
  `TauCeti.HeegaardRegionSystem.isMaslovGrading_sumCircleTimesSphere_iff_exists`: the Maslov
  gradings of the connected sum.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.sumCircleTimesSphere`: `(x, i) ↦ gr(x) - i` is a
  Maslov grading of the connected sum when `gr` is one of the original diagram.
* `TauCeti.HeegaardRegionSystem.sumCircleTimesSpherePlusChainProdEquiv_comp_plusDifferential`: the
  splitting of `CF⁺` intertwines the plus differentials.
* `isHomogeneous_addBasepointChainProdEquiv_minusGrading_sumCircleTimesSphere`,
  `isHomogeneous_addBasepointChainProdEquiv_infinityGrading_sumCircleTimesSphere`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_sumCircleTimesSpherePlusChainProdEquiv`: the
  splittings have degree zero.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes `CF^∞`, `CF⁻`,
  `CF⁺` and their grading).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202) (the connected sum formulas and
  `HF⁺(#ᵏ (S¹ × S²))`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### Maslov gradings -/

section MaslovGrading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ} {Λ : AddSubgroup ℚ}

/-- **The grading quantity of a domain of the connected sum with `S¹ × S²`.** For a domain `D` of
the connected sum from `(x, i)` to `(y, j)`, the quantity `μ(D) - 2 ∑ᵢ n_{zᵢ}(D)` is that of its
restriction to the old regions plus `j - i`: the two bigons and `r₀` enter the Maslov index with
the signs of the boundary condition `D(B₁) + D(B₂) - 2 D(r₀) = j - i`, and the basepoints are the
old ones. -/
theorem maslovIndex_sub_two_mul_sum_sumCircleTimesSphere {x y : H.Generator} {i j : Fin 2}
    {D : Region ⊕ Fin 2 → ℤ}
    (hD : (H.sumCircleTimesSphere r₀).IsDomainBetween (H.addBasepointGenerator r₀ x i)
      (H.addBasepointGenerator r₀ y j) D) :
    (H.sumCircleTimesSphere r₀).maslovIndex (sumCircleTimesSphereEuler χ r₀)
        (H.addBasepointGenerator r₀ x i) (H.addBasepointGenerator r₀ y j) D -
        2 * ∑ z, (D ((H.sumCircleTimesSphere r₀).basepoint z) : ℚ) =
      H.maslovIndex χ x y (D ∘ Sum.inl) - 2 * ∑ z, ((D ∘ Sum.inl) (H.basepoint z) : ℚ) +
        (j - i : ℚ) := by
  have hs : (D (Sum.inr 0) : ℚ) + D (Sum.inr 1) - 2 * D (Sum.inl r₀) = (j : ℚ) - i := by
    exact_mod_cast ((H.isDomainBetween_sumCircleTimesSphere_iff r₀).mp hD).2
  rw [maslovIndex_sumCircleTimesSphere, sumCircleTimesSphere_basepoint]
  simp only [Function.comp_apply]
  linarith

variable {H}

/-- **The Maslov gradings modulo `Λ` of the connected sum with `S¹ × S²`.** A grading `gr'` of the
generators of the connected sum is a Maslov grading modulo `Λ` exactly when `x ↦ gr'(x, p)` is a
Maslov grading modulo `Λ` of the original diagram and `gr'(x, q) = gr'(x, p) - 1` modulo `Λ` for
every `x`. -/
theorem isMaslovGradingMod_sumCircleTimesSphere_iff
    {gr' : (H.sumCircleTimesSphere r₀).Generator → ℚ} :
    (H.sumCircleTimesSphere r₀).IsMaslovGradingMod Λ (sumCircleTimesSphereEuler χ r₀) gr' ↔
      H.IsMaslovGradingMod Λ χ (fun x => gr' (H.addBasepointGenerator r₀ x 0)) ∧
        ∀ x, (gr' (H.addBasepointGenerator r₀ x 1) : ℚ ⧸ Λ) =
          ((gr' (H.addBasepointGenerator r₀ x 0) - 1 : ℚ) : ℚ ⧸ Λ) := by
  refine ⟨fun h => ⟨⟨fun {x y D} hD => ?_⟩, fun x => ?_⟩, fun ⟨h, hq⟩ => ⟨fun {g g' D} hD => ?_⟩⟩
  · -- Extend `D` over the two bigons by its multiplicity on `r₀`.
    have h' := h.coe_sub_eq (hD.sumCircleTimesSphere (r₀ := r₀) 0 0)
    rw [H.maslovIndex_sub_two_mul_sum_sumCircleTimesSphere r₀
      (hD.sumCircleTimesSphere (r₀ := r₀) 0 0), Sum.elim_comp_inl] at h'
    simpa using h'
  · -- The bigon `B₁` joins `(x, p)` to `(x, q)` with Maslov index one, away from the basepoints.
    have hB := (isDomainBetween_zero x).sumCircleTimesSphere (r₀ := r₀) 0 1
    have h' := h.sub_sub_mem hB
    rw [H.maslovIndex_sub_two_mul_sum_sumCircleTimesSphere r₀ hB, Sum.elim_comp_inl] at h'
    -- On the old regions `B₁` is the zero domain: Maslov index zero, away from the basepoints.
    norm_num at h'
    refine QuotientAddGroup.eq_iff_sub_mem.mpr ?_
    convert Λ.neg_mem h' using 1
    ring
  · obtain ⟨⟨x, i⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
    obtain ⟨⟨y, j⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g'
    simp only [addBasepointGeneratorEquiv_apply] at hD ⊢
    have hE := ((H.isDomainBetween_sumCircleTimesSphere_iff r₀).mp hD).1
    -- Modulo `Λ`, the generator `(x, i)` has degree `gr'(x, p) - i`.
    have hi (x : H.Generator) (i : Fin 2) :
        gr' (H.addBasepointGenerator r₀ x i) - (gr' (H.addBasepointGenerator r₀ x 0) - i) ∈ Λ := by
      fin_cases i
      · simp
      · simpa using QuotientAddGroup.eq_iff_sub_mem.mp (hq x)
    rw [H.maslovIndex_sub_two_mul_sum_sumCircleTimesSphere r₀ hD, QuotientAddGroup.eq_iff_sub_mem]
    convert add_mem (sub_mem (hi x i) (hi y j)) (h.sub_sub_mem hE) using 1
    ring

/-- **The Maslov gradings of the connected sum with `S¹ × S²`.** A grading `gr'` of the generators
of the connected sum is a Maslov grading exactly when `x ↦ gr'(x, p)` is a Maslov grading of the
original diagram and `gr'(x, q) = gr'(x, p) - 1` for every `x`. -/
theorem isMaslovGrading_sumCircleTimesSphere_iff
    {gr' : (H.sumCircleTimesSphere r₀).Generator → ℚ} :
    (H.sumCircleTimesSphere r₀).IsMaslovGrading (sumCircleTimesSphereEuler χ r₀) gr' ↔
      H.IsMaslovGrading χ (fun x => gr' (H.addBasepointGenerator r₀ x 0)) ∧
        ∀ x, gr' (H.addBasepointGenerator r₀ x 1) = gr' (H.addBasepointGenerator r₀ x 0) - 1 := by
  simp only [← isMaslovGradingMod_bot_iff, isMaslovGradingMod_sumCircleTimesSphere_iff,
    QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_bot, sub_eq_zero]

/-- **Maslov gradings modulo `Λ` of the connected sum.** If `gr` is a Maslov grading modulo `Λ` of
a diagram, then `(x, i) ↦ gr(x) - i` is a Maslov grading modulo `Λ` of its connected sum with
`S¹ × S²`. -/
theorem IsMaslovGradingMod.sumCircleTimesSphere {gr : H.Generator → ℚ}
    (h : H.IsMaslovGradingMod Λ χ gr) :
    (H.sumCircleTimesSphere r₀).IsMaslovGradingMod Λ (sumCircleTimesSphereEuler χ r₀)
      (H.addBasepointGrading r₀ gr) :=
  (isMaslovGradingMod_sumCircleTimesSphere_iff r₀).mpr ⟨by simpa using h, fun x => by simp⟩

/-- **Maslov gradings of the connected sum.** If `gr` is a Maslov grading of a diagram, then
`(x, i) ↦ gr(x) - i` is a Maslov grading of its connected sum with `S¹ × S²`. -/
theorem IsMaslovGrading.sumCircleTimesSphere {gr : H.Generator → ℚ}
    (h : H.IsMaslovGrading χ gr) :
    (H.sumCircleTimesSphere r₀).IsMaslovGrading (sumCircleTimesSphereEuler χ r₀)
      (H.addBasepointGrading r₀ gr) :=
  isMaslovGradingMod_bot_iff.mp ((h.isMaslovGradingMod ⊥).sumCircleTimesSphere r₀)

/-- Every Maslov grading of the connected sum with `S¹ × S²` is `(x, i) ↦ gr(x) - i`
(`TauCeti.HeegaardRegionSystem.addBasepointGrading`) for a Maslov grading `gr` of the original
diagram. -/
theorem isMaslovGrading_sumCircleTimesSphere_iff_exists
    {gr' : (H.sumCircleTimesSphere r₀).Generator → ℚ} :
    (H.sumCircleTimesSphere r₀).IsMaslovGrading (sumCircleTimesSphereEuler χ r₀) gr' ↔
      ∃ gr, H.IsMaslovGrading χ gr ∧ gr' = H.addBasepointGrading r₀ gr := by
  refine ⟨fun h => ?_, fun ⟨gr, h, hgr⟩ => hgr ▸ h.sumCircleTimesSphere r₀⟩
  obtain ⟨h₀, h₁⟩ := (isMaslovGrading_sumCircleTimesSphere_iff r₀).mp h
  refine ⟨_, h₀, funext fun g => ?_⟩
  obtain ⟨⟨x, k⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
  fin_cases k
  · simp
  · simp [h₁ x]

/-- The connected sum with `S¹ × S²` carries a Maslov grading modulo `Λ` exactly when the original
diagram does. -/
theorem exists_isMaslovGradingMod_sumCircleTimesSphere_iff :
    (∃ gr', (H.sumCircleTimesSphere r₀).IsMaslovGradingMod Λ (sumCircleTimesSphereEuler χ r₀)
      gr') ↔ ∃ gr, H.IsMaslovGradingMod Λ χ gr :=
  ⟨fun ⟨_, h⟩ => ⟨_, ((isMaslovGradingMod_sumCircleTimesSphere_iff r₀).mp h).1⟩,
    fun ⟨_, h⟩ => ⟨_, h.sumCircleTimesSphere r₀⟩⟩

/-- The connected sum with `S¹ × S²` carries a Maslov grading exactly when the original diagram
does. -/
theorem exists_isMaslovGrading_sumCircleTimesSphere_iff :
    (∃ gr', (H.sumCircleTimesSphere r₀).IsMaslovGrading (sumCircleTimesSphereEuler χ r₀) gr') ↔
      ∃ gr, H.IsMaslovGrading χ gr := by
  simp only [← isMaslovGradingMod_bot_iff, exists_isMaslovGradingMod_sumCircleTimesSphere_iff]

/-- **The Maslov gradings of `L(p, q) # (S¹ × S²)`.** On the connected sum of the genus-one diagram
of a lens space with `S¹ × S²`, a grading `gr'` of the generators is a Maslov grading exactly when
`gr'(x, q) = gr'(x, p) - 1` for every generator `x` of the lens space: every grading of the lens
space diagram is a Maslov grading. For `p = 1` this is the diagram of `S¹ × S²` with its two
generators one degree apart. -/
theorem isMaslovGrading_sumCircleTimesSphere_lensSpace_iff {p : ℕ} [NeZero p] {q : (ZMod p)ˣ}
    {r r₀ : ZMod p} {gr' : ((lensSpace p q r).sumCircleTimesSphere r₀).Generator → ℚ} :
    ((lensSpace p q r).sumCircleTimesSphere r₀).IsMaslovGrading (sumCircleTimesSphereEuler 1 r₀)
        gr' ↔
      ∀ x, gr' ((lensSpace p q r).addBasepointGenerator r₀ x 1) =
        gr' ((lensSpace p q r).addBasepointGenerator r₀ x 0) - 1 := by
  rw [isMaslovGrading_sumCircleTimesSphere_iff]
  exact and_iff_right (isMaslovGrading_lensSpace _)

end MaslovGrading

/-! ### The chain group of `CF⁺` -/

section Chain

variable (R : Type*) [CommRing R] (r₀ : Region)

/-- The splitting of the chains of `CF^∞` of the connected sum with `S¹ × S²` carries the chains
with polynomial coefficients, `CF⁻`, onto the pairs of chains with polynomial coefficients. -/
theorem map_minusLattice_addBasepointChainProdEquiv :
    ((H.sumCircleTimesSphere r₀).minusLattice R).map
        ((H.addBasepointChainProdEquiv (R := R[T;T⁻¹]) r₀).restrictScalars R[X]).toLinearMap =
      (H.minusLattice R).prod (H.minusLattice R) := by
  ext ⟨c₁, c₂⟩
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, Submodule.mem_prod,
    mem_minusLattice_iff]
  rw [← (H.addBasepointGeneratorEquiv r₀).forall_congr_right]
  simp [Prod.forall, Fin.forall_fin_two, forall_and]

/-- The splitting of the chain group of `CF⁺ = CF^∞ ⧸ CF⁻` of the connected sum with `S¹ × S²`
into two copies of that of the original diagram, induced by the splitting of `CF^∞` into the
components at the generators `(x, p)` and `(x, q)`. -/
noncomputable def sumCircleTimesSpherePlusChainProdEquiv :
    (((H.sumCircleTimesSphere r₀).Generator →₀ R[T;T⁻¹]) ⧸
        (H.sumCircleTimesSphere r₀).minusLattice R) ≃ₗ[R[X]]
      ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) ×
        ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) :=
  (Submodule.Quotient.equiv _ _ ((H.addBasepointChainProdEquiv r₀).restrictScalars R[X])
    (H.map_minusLattice_addBasepointChainProdEquiv R r₀)).trans
    (Submodule.quotientProdEquiv _ _)

/-- The splitting of `CF⁺` sends the class of a chain of `CF^∞` to the classes of its two
components. -/
@[simp]
theorem sumCircleTimesSpherePlusChainProdEquiv_mk
    (c : (H.sumCircleTimesSphere r₀).Generator →₀ R[T;T⁻¹]) :
    H.sumCircleTimesSpherePlusChainProdEquiv R r₀ (Submodule.Quotient.mk c) =
      (Submodule.Quotient.mk (H.addBasepointChainProdEquiv r₀ c).1,
        Submodule.Quotient.mk (H.addBasepointChainProdEquiv r₀ c).2) := by
  simp [sumCircleTimesSpherePlusChainProdEquiv]

/-- The inverse of the splitting of `CF⁺` sends the classes of two chains of `CF^∞` to the class
of the chain with these two components. -/
@[simp]
theorem sumCircleTimesSpherePlusChainProdEquiv_symm_mk_mk (c₁ c₂ : H.Generator →₀ R[T;T⁻¹]) :
    (H.sumCircleTimesSpherePlusChainProdEquiv R r₀).symm
        (Submodule.Quotient.mk c₁, Submodule.Quotient.mk c₂) =
      Submodule.Quotient.mk ((H.addBasepointChainProdEquiv r₀).symm (c₁, c₂)) := by
  rw [LinearEquiv.symm_apply_eq, sumCircleTimesSpherePlusChainProdEquiv_mk,
    LinearEquiv.apply_symm_apply]

end Chain

/-! ### The differentials and the homology -/

section Differential

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ}

/-- **The plus complex of the connected sum with `S¹ × S²`.** Under the splitting of `CF⁺`, the
plus differential of the connected sum is the plus differential of the original diagram on each
component. -/
theorem sumCircleTimesSpherePlusChainProdEquiv_comp_plusDifferential :
    (H.sumCircleTimesSpherePlusChainProdEquiv (ZMod 2) r₀).toLinearMap ∘ₗ
        (H.sumCircleTimesSphere r₀).plusDifferential (sumCircleTimesSphereEuler χ r₀) =
      (H.plusDifferential χ).prodMap (H.plusDifferential χ) ∘ₗ
        (H.sumCircleTimesSpherePlusChainProdEquiv (ZMod 2) r₀).toLinearMap := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := (H.addBasepointChainProdEquiv r₀).symm.surjective c
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    LinearEquiv.coe_toLinearMap]
  rw [plusDifferential_sumCircleTimesSphere_mk]
  simp [plusDifferential_mk]

/-- **`HF⁻` of the connected sum with `S¹ × S²`**: the splitting of the chains with coefficients
`(ZMod 2)[X]` (`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`) induces an isomorphism of
`(ZMod 2)[X]`-modules `HF⁻(Y # (S¹ × S²)) ≅ HF⁻(Y) × HF⁻(Y)`. -/
noncomputable def minusHomologySumCircleTimesSphereEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    (H.sumCircleTimesSphere r₀).minusHomology (sumCircleTimesSphereEuler χ r₀)
        ((H.minusDifferential_sumCircleTimesSphere_comp_self_eq_zero_iff r₀).mpr hd) ≃ₗ[(ZMod 2)[X]]
      H.minusHomology χ hd × H.minusHomology χ hd :=
  ((H.addBasepointChainProdEquiv r₀).homologyEquiv _
      (LinearMap.prodMap_comp_prodMap_eq_zero hd hd)
      (H.addBasepointChainProdEquiv_comp_minusDifferential_sumCircleTimesSphere r₀)).trans
    ((H.minusDifferential χ).homologyProdEquiv (H.minusDifferential χ) hd hd)

/-- `TauCeti.HeegaardRegionSystem.minusHomologySumCircleTimesSphereEquiv` sends the class of a cycle
`z` to the classes of its components at the generators `(x, p)` and `(x, q)`. -/
@[simp]
theorem minusHomologySumCircleTimesSphereEquiv_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker ((H.sumCircleTimesSphere r₀).minusDifferential
      (sumCircleTimesSphereEuler χ r₀))) :
    H.minusHomologySumCircleTimesSphereEquiv r₀ hd (Submodule.Quotient.mk z) =
      have hz := LinearMap.mem_ker.mp (LinearMap.map_mem_ker_of_comp_eq
        (H.addBasepointChainProdEquiv r₀).toLinearMap
        (H.addBasepointChainProdEquiv_comp_minusDifferential_sumCircleTimesSphere r₀) z.property)
      (Submodule.Quotient.mk ⟨(H.addBasepointChainProdEquiv r₀ z.val).1, congrArg Prod.fst hz⟩,
        Submodule.Quotient.mk
          ⟨(H.addBasepointChainProdEquiv r₀ z.val).2, congrArg Prod.snd hz⟩) := by
  rw [minusHomologySumCircleTimesSphereEquiv, LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, LinearMap.homologyProdEquiv_mk]

/-- The inverse of `TauCeti.HeegaardRegionSystem.minusHomologySumCircleTimesSphereEquiv` sends the
classes of two cycles `a` and `b` to the class of the cycle with components `a` at the generators
`(x, p)` and `b` at the generators `(x, q)`. -/
@[simp]
theorem minusHomologySumCircleTimesSphereEquiv_symm_mk_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (a b : LinearMap.ker (H.minusDifferential χ)) :
    (H.minusHomologySumCircleTimesSphereEquiv r₀ hd).symm
        (Submodule.Quotient.mk a, Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨(H.addBasepointChainProdEquiv r₀).symm (a, b),
        LinearMap.map_mem_ker_of_comp_eq (H.addBasepointChainProdEquiv r₀).symm.toLinearMap
          ((LinearEquiv.symm_comp_eq_comp_symm_iff _).2
            (H.addBasepointChainProdEquiv_comp_minusDifferential_sumCircleTimesSphere r₀))
          (LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp a.property)
            (LinearMap.mem_ker.mp b.property)))⟩ := by
  rw [minusHomologySumCircleTimesSphereEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearMap.homologyProdEquiv_symm_mk, LinearEquiv.homologyEquiv_symm_mk]

/-- The splitting of the chains of the connected sum, with coefficients `(ZMod 2)[T;T⁻¹]` and as a
`(ZMod 2)[X]`-linear map, intertwines the infinity differentials. -/
theorem restrictScalars_addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere :
    ((H.addBasepointChainProdEquiv (R := (ZMod 2)[T;T⁻¹]) r₀).restrictScalars
          (ZMod 2)[X]).toLinearMap ∘ₗ
        ((H.sumCircleTimesSphere r₀).infinityDifferential
          (sumCircleTimesSphereEuler χ r₀)).restrictScalars (ZMod 2)[X] =
      ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]).prodMap
          ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]) ∘ₗ
        ((H.addBasepointChainProdEquiv r₀).restrictScalars (ZMod 2)[X]).toLinearMap :=
  LinearMap.ext fun c => by
    simpa using LinearMap.congr_fun
      (H.addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere (χ := χ) r₀) c

/-- **`HF^∞` of the connected sum with `S¹ × S²`**: the splitting of the chains with coefficients
`(ZMod 2)[T;T⁻¹]` induces an isomorphism of `(ZMod 2)[X]`-modules
`HF^∞(Y # (S¹ × S²)) ≅ HF^∞(Y) × HF^∞(Y)`. -/
noncomputable def infinityHomologySumCircleTimesSphereEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    (H.sumCircleTimesSphere r₀).infinityHomology (sumCircleTimesSphereEuler χ r₀)
        ((H.minusDifferential_sumCircleTimesSphere_comp_self_eq_zero_iff r₀).mpr hd) ≃ₗ[(ZMod 2)[X]]
      H.infinityHomology χ hd × H.infinityHomology χ hd :=
  (((H.addBasepointChainProdEquiv r₀).restrictScalars (ZMod 2)[X]).homologyEquiv _
      (LinearMap.prodMap_comp_prodMap_eq_zero
        (restrictScalars_infinityDifferential_comp_self_eq_zero hd)
        (restrictScalars_infinityDifferential_comp_self_eq_zero hd))
      (H.restrictScalars_addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere
        r₀)).trans
    (LinearMap.homologyProdEquiv _ _ _ _)

/-- `TauCeti.HeegaardRegionSystem.infinityHomologySumCircleTimesSphereEquiv` sends the class of a
cycle `z` to the classes of its components at the generators `(x, p)` and `(x, q)`. -/
@[simp]
theorem infinityHomologySumCircleTimesSphereEquiv_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker (((H.sumCircleTimesSphere r₀).infinityDifferential
      (sumCircleTimesSphereEuler χ r₀)).restrictScalars (ZMod 2)[X])) :
    H.infinityHomologySumCircleTimesSphereEquiv r₀ hd (Submodule.Quotient.mk z) =
      have hz := LinearMap.mem_ker.mp (LinearMap.map_mem_ker_of_comp_eq
        ((H.addBasepointChainProdEquiv r₀).restrictScalars (ZMod 2)[X]).toLinearMap
        (H.restrictScalars_addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere
          r₀) z.property)
      (Submodule.Quotient.mk ⟨(H.addBasepointChainProdEquiv r₀ z.val).1, congrArg Prod.fst hz⟩,
        Submodule.Quotient.mk
          ⟨(H.addBasepointChainProdEquiv r₀ z.val).2, congrArg Prod.snd hz⟩) := by
  rw [infinityHomologySumCircleTimesSphereEquiv, LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, LinearMap.homologyProdEquiv_mk]
  simp only [LinearEquiv.restrictScalars_apply]

/-- The inverse of `TauCeti.HeegaardRegionSystem.infinityHomologySumCircleTimesSphereEquiv` sends
the classes of two cycles `a` and `b` to the class of the cycle with components `a` at the
generators `(x, p)` and `b` at the generators `(x, q)`. -/
@[simp]
theorem infinityHomologySumCircleTimesSphereEquiv_symm_mk_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (a b : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])) :
    (H.infinityHomologySumCircleTimesSphereEquiv r₀ hd).symm
        (Submodule.Quotient.mk a, Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨(H.addBasepointChainProdEquiv r₀).symm (a, b),
        LinearMap.map_mem_ker_of_comp_eq
          ((H.addBasepointChainProdEquiv r₀).restrictScalars (ZMod 2)[X]).symm.toLinearMap
          ((LinearEquiv.symm_comp_eq_comp_symm_iff _).2 <|
          restrictScalars_addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere
            H r₀)
          (LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp a.property)
            (LinearMap.mem_ker.mp b.property)))⟩ := by
  rw [infinityHomologySumCircleTimesSphereEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearMap.homologyProdEquiv_symm_mk, LinearEquiv.homologyEquiv_symm_mk]
  simp only [LinearEquiv.restrictScalars_symm_apply]

/-- **`HF⁺` of the connected sum with `S¹ × S²`**: the splitting of `CF⁺`
(`TauCeti.HeegaardRegionSystem.sumCircleTimesSpherePlusChainProdEquiv`) induces an isomorphism of
`(ZMod 2)[X]`-modules `HF⁺(Y # (S¹ × S²)) ≅ HF⁺(Y) × HF⁺(Y)`. -/
noncomputable def plusHomologySumCircleTimesSphereEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    (H.sumCircleTimesSphere r₀).plusHomology (sumCircleTimesSphereEuler χ r₀)
        ((H.minusDifferential_sumCircleTimesSphere_comp_self_eq_zero_iff r₀).mpr hd) ≃ₗ[(ZMod 2)[X]]
      H.plusHomology χ hd × H.plusHomology χ hd :=
  ((H.sumCircleTimesSpherePlusChainProdEquiv (ZMod 2) r₀).homologyEquiv _
      (LinearMap.prodMap_comp_prodMap_eq_zero (plusDifferential_comp_self_eq_zero hd)
        (plusDifferential_comp_self_eq_zero hd))
      (H.sumCircleTimesSpherePlusChainProdEquiv_comp_plusDifferential r₀)).trans
    (LinearMap.homologyProdEquiv _ _ _ _)

/-- `TauCeti.HeegaardRegionSystem.plusHomologySumCircleTimesSphereEquiv` sends the class of a cycle
`z` of `CF⁺` to the classes of its two components under the splitting
`TauCeti.HeegaardRegionSystem.sumCircleTimesSpherePlusChainProdEquiv`. -/
@[simp]
theorem plusHomologySumCircleTimesSphereEquiv_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker ((H.sumCircleTimesSphere r₀).plusDifferential
      (sumCircleTimesSphereEuler χ r₀))) :
    H.plusHomologySumCircleTimesSphereEquiv r₀ hd (Submodule.Quotient.mk z) =
      have hz := LinearMap.mem_ker.mp (LinearMap.map_mem_ker_of_comp_eq
        (H.sumCircleTimesSpherePlusChainProdEquiv (ZMod 2) r₀).toLinearMap
        (H.sumCircleTimesSpherePlusChainProdEquiv_comp_plusDifferential r₀) z.property)
      (Submodule.Quotient.mk ⟨(H.sumCircleTimesSpherePlusChainProdEquiv (ZMod 2) r₀ z.val).1,
          congrArg Prod.fst hz⟩,
        Submodule.Quotient.mk ⟨(H.sumCircleTimesSpherePlusChainProdEquiv (ZMod 2) r₀ z.val).2,
          congrArg Prod.snd hz⟩) := by
  rw [plusHomologySumCircleTimesSphereEquiv, LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, LinearMap.homologyProdEquiv_mk]

/-- The inverse of `TauCeti.HeegaardRegionSystem.plusHomologySumCircleTimesSphereEquiv` sends the
classes of two cycles `a` and `b` of `CF⁺` to the class of the cycle with components `a` and `b`
under the splitting `TauCeti.HeegaardRegionSystem.sumCircleTimesSpherePlusChainProdEquiv`. -/
@[simp]
theorem plusHomologySumCircleTimesSphereEquiv_symm_mk_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (a b : LinearMap.ker (H.plusDifferential χ)) :
    (H.plusHomologySumCircleTimesSphereEquiv r₀ hd).symm
        (Submodule.Quotient.mk a, Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨(H.sumCircleTimesSpherePlusChainProdEquiv (ZMod 2) r₀).symm (a, b),
        LinearMap.map_mem_ker_of_comp_eq
          (H.sumCircleTimesSpherePlusChainProdEquiv (ZMod 2) r₀).symm.toLinearMap
          ((LinearEquiv.symm_comp_eq_comp_symm_iff _).2
            (H.sumCircleTimesSpherePlusChainProdEquiv_comp_plusDifferential r₀))
          (LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp a.property)
            (LinearMap.mem_ker.mp b.property)))⟩ := by
  rw [plusHomologySumCircleTimesSphereEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearMap.homologyProdEquiv_symm_mk, LinearEquiv.homologyEquiv_symm_mk]

end Differential

/-! ### The degrees of the chains -/

section ChainGrading

variable (R : Type*) [CommRing R] (r₀ : Region) (gr : H.Generator → ℚ)

/-- The degrees of the terms of the two components of a chain graded by `(x, k) ↦ gr(x) - k`: if
every term `U ^ k (x, i)` satisfying `P` has degree `q`, then those of the component at the
generators `(x, p)` have degree `q` for `gr`, and those of the component at the generators `(x, q)`
have degree `q + 1` for `gr`. -/
private theorem addBasepointGrading_sub_two_mul_eq {K : Type*} (f : K → ℚ)
    {P : (H.sumCircleTimesSphere r₀).Generator → K → Prop} {q : ℚ}
    (h : ∀ g k, P g k → H.addBasepointGrading r₀ gr g - 2 * f k = q) :
    (∀ y k, P (H.addBasepointGenerator r₀ y 0) k → gr y - 2 * f k = q) ∧
      ∀ y k, P (H.addBasepointGenerator r₀ y 1) k → gr y - 2 * f k = q + 1 := by
  refine ⟨fun y k hy => ?_, fun y k hy => ?_⟩ <;> have hq := h _ k hy <;>
    simp only [addBasepointGrading_addBasepointGenerator, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one] at hq <;> linarith

/-- **The splitting of `CF⁻` of the connected sum is graded.** Grade the chain group of `CF⁻` of
the connected sum with `S¹ × S²` by `(x, k) ↦ gr(x) - k`, the first copy of `CF⁻(Y)` by `gr` and
the second by the shift of this grading by one. Then the splitting
`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv` into the components at the generators
`(x, p)` and `(x, q)` has degree zero. -/
theorem isHomogeneous_addBasepointChainProdEquiv_minusGrading_sumCircleTimesSphere :
    LinearMap.IsHomogeneous (H.addBasepointChainProdEquiv (R := R[X]) r₀).toLinearMap
      ((H.sumCircleTimesSphere r₀).minusGrading R (H.addBasepointGrading r₀ gr)).piece
      ((H.minusGrading R gr).prod ((H.minusGrading R gr).shift 1)).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  simp only [minusGrading_piece, mem_minusGradedPiece_iff, add_zero,
    InternalGrading.prod_piece, Submodule.mem_prod, InternalGrading.shift_piece,
    LinearEquiv.coe_toLinearMap,
    addBasepointChainProdEquiv_apply_fst, addBasepointChainProdEquiv_apply_snd] at hc ⊢
  exact H.addBasepointGrading_sub_two_mul_eq r₀ gr (fun k : ℕ => (k : ℚ)) hc

/-- **The splitting of `CF^∞` of the connected sum is graded.** Grade the chain group of `CF^∞`
of the connected sum with `S¹ × S²` by `(x, k) ↦ gr(x) - k`, the first copy of `CF^∞(Y)` by `gr`
and the second by the shift of this grading by one. Then the splitting
`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv` into the components at the generators
`(x, p)` and `(x, q)` has degree zero. -/
theorem isHomogeneous_addBasepointChainProdEquiv_infinityGrading_sumCircleTimesSphere :
    LinearMap.IsHomogeneous (H.addBasepointChainProdEquiv (R := R[T;T⁻¹]) r₀).toLinearMap
      ((H.sumCircleTimesSphere r₀).infinityGrading R (H.addBasepointGrading r₀ gr)).piece
      ((H.infinityGrading R gr).prod ((H.infinityGrading R gr).shift 1)).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  simp only [infinityGrading_piece, mem_infinityGradedPiece_iff, add_zero,
    InternalGrading.prod_piece, Submodule.mem_prod, InternalGrading.shift_piece,
    LinearEquiv.coe_toLinearMap,
    addBasepointChainProdEquiv_apply_fst, addBasepointChainProdEquiv_apply_snd] at hc ⊢
  exact H.addBasepointGrading_sub_two_mul_eq r₀ gr (fun k : ℤ => (k : ℚ)) hc

/-- **The splitting of `CF⁺` of the connected sum is graded.** Grade the chain group of `CF⁺` of
the connected sum with `S¹ × S²` by `(x, k) ↦ gr(x) - k`, the first copy of `CF⁺(Y)` by `gr` and
the second by the shift of this grading by one. Then the splitting
`TauCeti.HeegaardRegionSystem.sumCircleTimesSpherePlusChainProdEquiv` has degree zero. -/
theorem isHomogeneous_sumCircleTimesSpherePlusChainProdEquiv :
    LinearMap.IsHomogeneous (H.sumCircleTimesSpherePlusChainProdEquiv R r₀).toLinearMap
      ((H.sumCircleTimesSphere r₀).plusGrading R (H.addBasepointGrading r₀ gr)).piece
      ((H.plusGrading R gr).prod ((H.plusGrading R gr).shift 1)).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨c, hc, rfl⟩ := mem_plusGrading_piece_iff.mp hy
  rw [← infinityGrading_piece] at hc
  have hc' := LinearMap.IsHomogeneous.map_mem
    (H.isHomogeneous_addBasepointChainProdEquiv_infinityGrading_sumCircleTimesSphere R r₀ gr) hc
  simp only [add_zero, InternalGrading.prod_piece, Submodule.mem_prod,
    InternalGrading.shift_piece] at hc' ⊢
  rw [infinityGrading_piece] at hc'
  rw [LinearEquiv.coe_toLinearMap, sumCircleTimesSpherePlusChainProdEquiv_mk]
  exact ⟨mk_mem_plusGrading_piece hc'.1, mk_mem_plusGrading_piece hc'.2⟩

end ChainGrading

end HeegaardRegionSystem

end TauCeti
