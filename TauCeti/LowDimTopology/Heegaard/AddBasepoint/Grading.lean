/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LowDimTopology.Heegaard.AddBasepoint
public import TauCeti.LowDimTopology.Heegaard.Grading

/-!
# Maslov gradings after adding a basepoint

Adding a basepoint in a region `r₀` of a Heegaard diagram
(`TauCeti.HeegaardRegionSystem.addBasepoint`) replaces each generator `x` by the two generators
`(x, 0)` and `(x, 1)`, where `0` and `1` are the two intersection points `p` and `q` of the new
`α`- and `β`-circles, and the hat chain group by `CF̂_{b+1} ≅ CF̂_b ⊗ W`, with `W` spanned by `p`
and `q` (`TauCeti.HeegaardRegionSystem.addBasepointChainEquiv`). This file attaches the Maslov
gradings to this identification: the generators `p` and `q` of `W` sit in degrees `0` and `-1`.

For a domain `D` of the new diagram from `(x, i)` to `(y, j)`, the quantity
`μ(D) - 2 ∑ᵢ n_{zᵢ}(D)` that a Maslov grading records is that of its restriction to the old
regions plus `j - i` (`TauCeti.HeegaardRegionSystem.maslovIndex_sub_two_mul_sum_addBasepoint`):
the two crescents and the remainder of `r₀` enter the Maslov index with the signs of the boundary
condition `D(C_α) + D(C_β) - D(r₀) - D(L) = j - i`, and the lens `L` enters it once and the
multiplicity at the new basepoint twice. Consequently:

* a Maslov grading `gr` of the original diagram (`TauCeti.HeegaardRegionSystem.IsMaslovGrading`)
  gives the Maslov grading `(x, k) ↦ gr(x) - k` of the new one
  (`TauCeti.HeegaardRegionSystem.addBasepointGrading`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.addBasepoint`), and every Maslov grading of the new
  diagram is of this form
  (`TauCeti.HeegaardRegionSystem.isMaslovGrading_addBasepoint_iff_exists`): its values at the
  generators `(x, 0)` form a Maslov grading of the original diagram, and it drops by one from
  `(x, 0)` to `(x, 1)`, along either crescent;
* the same holds for Maslov gradings modulo a subgroup `Λ` of `ℚ`
  (`TauCeti.HeegaardRegionSystem.isMaslovGradingMod_addBasepoint_iff`), the relative gradings of
  non-torsion spin^c structures, so that the new diagram carries a Maslov grading modulo `Λ`
  exactly when the original one does
  (`TauCeti.HeegaardRegionSystem.exists_isMaslovGradingMod_addBasepoint_iff`);
* the identification `CF̂_b ⊗ W ≅ CF̂_{b+1}` has degree zero when `W` is graded by `p ↦ 0` and
  `q ↦ -1` (`TauCeti.HeegaardRegionSystem.isHomogeneous_addBasepointChainEquiv`), and it carries
  the tensor-product grading onto the hat grading of the new diagram
  (`TauCeti.HeegaardRegionSystem.hatGrading_addBasepointGrading`). Since the hat differential of
  the new diagram is `∂ ⊗ 1` when `r₀` contains a basepoint
  (`TauCeti.HeegaardRegionSystem.hatDifferential_comp_addBasepointChainEquiv`), this is the
  graded form of `CF̂_{b+1} ≃ CF̂_b ⊗ W`, with `W` two-dimensional, zero differential and its two
  generators one degree apart.

## Main definitions

* `TauCeti.HeegaardRegionSystem.addBasepointGrading`: the grading `(x, k) ↦ gr(x) - k` of the
  generators of the diagram with an added basepoint.

## Main results

* `TauCeti.HeegaardRegionSystem.maslovIndex_sub_two_mul_sum_addBasepoint`: the grading quantity of
  a domain of the new diagram.
* `TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.addBasepoint` and
  `TauCeti.HeegaardRegionSystem.isMaslovGradingMod_addBasepoint_iff`: Maslov gradings modulo `Λ`
  of the new diagram.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.addBasepoint`,
  `TauCeti.HeegaardRegionSystem.isMaslovGrading_addBasepoint_iff` and
  `TauCeti.HeegaardRegionSystem.isMaslovGrading_addBasepoint_iff_exists`: Maslov gradings of the
  new diagram.
* `TauCeti.HeegaardRegionSystem.exists_isMaslovGradingMod_addBasepoint_iff` and
  `TauCeti.HeegaardRegionSystem.exists_isMaslovGrading_addBasepoint_iff`: existence of Maslov
  gradings is unchanged by adding a basepoint.
* `TauCeti.HeegaardRegionSystem.isHomogeneous_addBasepointChainEquiv` and
  `TauCeti.HeegaardRegionSystem.hatGrading_addBasepointGrading`: the graded identification
  `CF̂_b ⊗ W ≅ CF̂_{b+1}`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830)
  (each additional basepoint tensors the hat homology with a two-dimensional factor `W` whose
  generators differ in degree by one).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (the Maslov grading of
  multipointed Heegaard diagrams).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open scoped TensorProduct

section Grading

variable (r₀ : Region)

/-- The grading of the generators of the diagram with an added basepoint obtained from a grading
`gr` of the original generators: the generator `(x, k)` has degree `gr(x) - k`, so the new point
`p = 0` keeps the degree of `x` and the new point `q = 1` lowers it by one. For a Maslov grading
`gr` it is a Maslov grading of the new diagram
(`TauCeti.HeegaardRegionSystem.IsMaslovGrading.addBasepoint`). -/
noncomputable def addBasepointGrading (gr : H.Generator → ℚ) :
    (H.addBasepoint r₀).Generator → ℚ :=
  fun g => gr ((H.addBasepointGeneratorEquiv r₀).symm g).1 -
    (((H.addBasepointGeneratorEquiv r₀).symm g).2 : ℚ)

/-- The generator `(x, k)` has degree `gr(x) - k`. -/
@[simp]
theorem addBasepointGrading_addBasepointGenerator (gr : H.Generator → ℚ) (x : H.Generator)
    (k : Fin 2) :
    H.addBasepointGrading r₀ gr (H.addBasepointGenerator r₀ x k) = gr x - k := by
  simp [addBasepointGrading]

/-- An old domain `D` from `x` to `y`, extended by `D(r₀)` on the `α`-crescent and by zero on the
other new regions, is a domain from `(x, 0)` to `(y, 0)`. -/
private theorem isDomainBetween_addBasepoint_sumElim {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) :
    (H.addBasepoint r₀).IsDomainBetween (H.addBasepointGenerator r₀ x 0)
      (H.addBasepointGenerator r₀ y 0) (Sum.elim D ![D r₀, 0, 0]) :=
  (H.isDomainBetween_addBasepoint_iff r₀).mpr ⟨hD, by simp⟩

/-- The `α`-crescent is a domain from `(x, 0)` to `(x, 1)`. -/
private theorem isDomainBetween_addBasepoint_crescent (x : H.Generator) :
    (H.addBasepoint r₀).IsDomainBetween (H.addBasepointGenerator r₀ x 0)
      (H.addBasepointGenerator r₀ x 1) (Sum.elim 0 ![1, 0, 0]) :=
  (H.isDomainBetween_addBasepoint_iff r₀).mpr ⟨by simp, by simp⟩

end Grading

section MaslovGrading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ} {Λ : AddSubgroup ℚ}

/-- **The grading quantity of a domain after adding a basepoint.** For a domain `D` of the diagram
with an added basepoint from `(x, i)` to `(y, j)`, the quantity `μ(D) - 2 ∑ᵢ n_{zᵢ}(D)` is that of
its restriction to the old regions plus `j - i`. -/
theorem maslovIndex_sub_two_mul_sum_addBasepoint {x y : H.Generator} {i j : Fin 2}
    {D : Region ⊕ Fin 3 → ℤ}
    (hD : (H.addBasepoint r₀).IsDomainBetween (H.addBasepointGenerator r₀ x i)
      (H.addBasepointGenerator r₀ y j) D) :
    (H.addBasepoint r₀).maslovIndex (addBasepointEuler χ r₀) (H.addBasepointGenerator r₀ x i)
        (H.addBasepointGenerator r₀ y j) D -
        2 * ∑ z, (D ((H.addBasepoint r₀).basepoint z) : ℚ) =
      H.maslovIndex χ x y (D ∘ Sum.inl) - 2 * ∑ z, ((D ∘ Sum.inl) (H.basepoint z) : ℚ) +
        (j - i : ℚ) := by
  obtain ⟨-, hs⟩ := (H.isDomainBetween_addBasepoint_iff r₀).mp hD
  have hs' : (D (Sum.inr 0) : ℚ) + D (Sum.inr 1) - D (Sum.inl r₀) - D (Sum.inr 2) =
      (j - i : ℚ) := by
    exact_mod_cast hs
  rw [maslovIndex_addBasepoint]
  simp only [addBasepoint_basepoint, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, Finset.univ_unique, Finset.sum_singleton]
  linarith

variable {H}

/-- **Maslov gradings modulo `Λ` after adding a basepoint.** If `gr` is a Maslov grading modulo
`Λ` of a diagram, then `(x, k) ↦ gr(x) - k` is a Maslov grading modulo `Λ` of the diagram with an
added basepoint. -/
theorem IsMaslovGradingMod.addBasepoint {gr : H.Generator → ℚ} (h : H.IsMaslovGradingMod Λ χ gr) :
    (H.addBasepoint r₀).IsMaslovGradingMod Λ (addBasepointEuler χ r₀)
      (H.addBasepointGrading r₀ gr) where
  coe_sub_eq {x' y' D} hD := by
    obtain ⟨⟨x, i⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective x'
    obtain ⟨⟨y, j⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective y'
    simp only [addBasepointGeneratorEquiv_apply] at hD ⊢
    refine QuotientAddGroup.eq_iff_sub_mem.mpr ?_
    rw [H.maslovIndex_sub_two_mul_sum_addBasepoint r₀ hD,
      addBasepointGrading_addBasepointGenerator, addBasepointGrading_addBasepointGenerator]
    convert h.sub_sub_mem ((H.isDomainBetween_addBasepoint_iff r₀).mp hD).1 using 1
    ring

/-- **The Maslov gradings modulo `Λ` of the diagram with an added basepoint.** A grading `gr'` of
the new generators is a Maslov grading modulo `Λ` exactly when its values at the generators
`(x, 0)` form a Maslov grading modulo `Λ` of the original diagram and, modulo `Λ`, it drops by one
from each `(x, 0)` to `(x, 1)`. -/
theorem isMaslovGradingMod_addBasepoint_iff {gr' : (H.addBasepoint r₀).Generator → ℚ} :
    (H.addBasepoint r₀).IsMaslovGradingMod Λ (addBasepointEuler χ r₀) gr' ↔
      H.IsMaslovGradingMod Λ χ (fun x => gr' (H.addBasepointGenerator r₀ x 0)) ∧
        ∀ x, ((gr' (H.addBasepointGenerator r₀ x 1) : ℚ) : ℚ ⧸ Λ) =
          ((gr' (H.addBasepointGenerator r₀ x 0) - 1 : ℚ) : ℚ ⧸ Λ) := by
  constructor
  · intro h
    refine ⟨⟨fun {x y D} hD => QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩, fun x => ?_⟩
    · -- Extend `D` to a domain from `(x, 0)` to `(y, 0)`.
      have hD' := H.isDomainBetween_addBasepoint_sumElim r₀ hD
      have hmem := h.sub_sub_mem hD'
      rw [H.maslovIndex_sub_two_mul_sum_addBasepoint r₀ hD', Sum.elim_comp_inl] at hmem
      simpa using hmem
    · -- The `α`-crescent joins `(x, 0)` to `(x, 1)` with grading quantity one.
      have hC := H.isDomainBetween_addBasepoint_crescent r₀ x
      have hmem := h.sub_sub_mem hC
      rw [H.maslovIndex_sub_two_mul_sum_addBasepoint r₀ hC, Sum.elim_comp_inl] at hmem
      refine QuotientAddGroup.eq_iff_sub_mem.mpr ?_
      convert neg_mem hmem using 1
      simp
      ring
  · rintro ⟨h₀, h₁⟩
    -- Modulo `Λ`, the generator `(x, k)` has degree `gr'(x, 0) - k`.
    have hk (x : H.Generator) (k : Fin 2) :
        gr' (H.addBasepointGenerator r₀ x k) - (gr' (H.addBasepointGenerator r₀ x 0) - k) ∈ Λ := by
      fin_cases k
      · simp
      · simpa using QuotientAddGroup.eq_iff_sub_mem.mp (h₁ x)
    refine ⟨fun {x' y' D} hD => ?_⟩
    obtain ⟨⟨x, i⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective x'
    obtain ⟨⟨y, j⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective y'
    simp only [addBasepointGeneratorEquiv_apply] at hD ⊢
    refine QuotientAddGroup.eq_iff_sub_mem.mpr ?_
    rw [H.maslovIndex_sub_two_mul_sum_addBasepoint r₀ hD]
    convert add_mem (sub_mem (hk x i) (hk y j))
      (h₀.sub_sub_mem ((H.isDomainBetween_addBasepoint_iff r₀).mp hD).1) using 1
    ring

/-- **Maslov gradings after adding a basepoint.** If `gr` is a Maslov grading of a diagram, then
`(x, k) ↦ gr(x) - k` is a Maslov grading of the diagram with an added basepoint. -/
theorem IsMaslovGrading.addBasepoint {gr : H.Generator → ℚ} (h : H.IsMaslovGrading χ gr) :
    (H.addBasepoint r₀).IsMaslovGrading (addBasepointEuler χ r₀) (H.addBasepointGrading r₀ gr) :=
  isMaslovGradingMod_bot_iff.mp ((h.isMaslovGradingMod ⊥).addBasepoint r₀)

/-- **The Maslov gradings of the diagram with an added basepoint.** A grading `gr'` of the new
generators is a Maslov grading exactly when its values at the generators `(x, 0)` form a Maslov
grading of the original diagram and it drops by one from each `(x, 0)` to `(x, 1)`. -/
theorem isMaslovGrading_addBasepoint_iff {gr' : (H.addBasepoint r₀).Generator → ℚ} :
    (H.addBasepoint r₀).IsMaslovGrading (addBasepointEuler χ r₀) gr' ↔
      H.IsMaslovGrading χ (fun x => gr' (H.addBasepointGenerator r₀ x 0)) ∧
        ∀ x, gr' (H.addBasepointGenerator r₀ x 1) = gr' (H.addBasepointGenerator r₀ x 0) - 1 := by
  simp only [← isMaslovGradingMod_bot_iff, isMaslovGradingMod_addBasepoint_iff,
    QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_bot, sub_eq_zero]

/-- Every Maslov grading of the diagram with an added basepoint is `(x, k) ↦ gr(x) - k` for a
Maslov grading `gr` of the original diagram. -/
theorem isMaslovGrading_addBasepoint_iff_exists {gr' : (H.addBasepoint r₀).Generator → ℚ} :
    (H.addBasepoint r₀).IsMaslovGrading (addBasepointEuler χ r₀) gr' ↔
      ∃ gr, H.IsMaslovGrading χ gr ∧ gr' = H.addBasepointGrading r₀ gr := by
  refine ⟨fun h => ?_, fun ⟨gr, h, hgr⟩ => hgr ▸ h.addBasepoint r₀⟩
  obtain ⟨h₀, h₁⟩ := (isMaslovGrading_addBasepoint_iff r₀).mp h
  refine ⟨_, h₀, funext fun g => ?_⟩
  obtain ⟨⟨x, k⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
  fin_cases k
  · simp
  · simp [h₁ x]

/-- The diagram with an added basepoint carries a Maslov grading modulo `Λ` exactly when the
original diagram does. -/
theorem exists_isMaslovGradingMod_addBasepoint_iff :
    (∃ gr', (H.addBasepoint r₀).IsMaslovGradingMod Λ (addBasepointEuler χ r₀) gr') ↔
      ∃ gr, H.IsMaslovGradingMod Λ χ gr :=
  ⟨fun ⟨_, h⟩ => ⟨_, ((isMaslovGradingMod_addBasepoint_iff r₀).mp h).1⟩,
    fun ⟨_, h⟩ => ⟨_, h.addBasepoint r₀⟩⟩

/-- The diagram with an added basepoint carries a Maslov grading exactly when the original diagram
does. -/
theorem exists_isMaslovGrading_addBasepoint_iff :
    (∃ gr', (H.addBasepoint r₀).IsMaslovGrading (addBasepointEuler χ r₀) gr') ↔
      ∃ gr, H.IsMaslovGrading χ gr := by
  simp only [← isMaslovGradingMod_bot_iff, exists_isMaslovGradingMod_addBasepoint_iff]

end MaslovGrading

section ChainGrading

variable (r₀ : Region) (gr : H.Generator → ℚ)

/-- **The identification `CF̂_b ⊗ W ≅ CF̂_{b+1}` is graded.** Grade `CF̂_b` by `gr`, the
two-dimensional space `W` on the new points by `p = 0 ↦ 0` and `q = 1 ↦ -1`, their tensor product
by total degree, and the hat chain group of the diagram with an added basepoint by
`(x, k) ↦ gr(x) - k`. Then `TauCeti.HeegaardRegionSystem.addBasepointChainEquiv` has degree
zero. -/
theorem isHomogeneous_addBasepointChainEquiv :
    LinearMap.IsHomogeneous (H.addBasepointChainEquiv r₀).toLinearMap
      ((H.hatGrading gr).tensorProduct
        (InternalGrading.finsupp (ZMod 2) fun k : Fin 2 => -(k : ℚ))).piece
      ((H.addBasepoint r₀).hatGrading (H.addBasepointGrading r₀ gr)).piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro q t ht
  rw [add_zero]
  -- It suffices to treat pure tensors of homogeneous elements.
  refine InternalGrading.tensorProduct_piece_le _ _
    (C := (((H.addBasepoint r₀).hatGrading (H.addBasepointGrading r₀ gr)).piece q).comap
      (H.addBasepointChainEquiv r₀).toLinearMap) (fun p c hc w hw => ?_) ht
  rw [Submodule.mem_comap, InternalGrading.mem_finsupp_piece_iff]
  rw [InternalGrading.mem_finsupp_piece_iff] at hc hw
  intro g hg
  obtain ⟨⟨x, k⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
  rw [addBasepointGeneratorEquiv_apply] at hg ⊢
  rw [LinearEquiv.coe_coe, addBasepointChainEquiv_apply, finsuppTensorFinsupp'_apply_apply] at hg
  have hx := hc x (left_ne_zero_of_mul hg)
  have hk := hw k (right_ne_zero_of_mul hg)
  rw [addBasepointGrading_addBasepointGenerator]
  linarith

/-- **The graded identification `CF̂_b ⊗ W ≅ CF̂_{b+1}`.** Transporting the tensor-product grading
of `CF̂_b ⊗ W`, with `CF̂_b` graded by `gr` and `W` by `p ↦ 0` and `q ↦ -1`, along
`TauCeti.HeegaardRegionSystem.addBasepointChainEquiv` gives the hat grading of the diagram with
an added basepoint by `(x, k) ↦ gr(x) - k`. -/
theorem hatGrading_addBasepointGrading :
    (H.addBasepoint r₀).hatGrading (H.addBasepointGrading r₀ gr) =
      ((H.hatGrading gr).tensorProduct
        (InternalGrading.finsupp (ZMod 2) fun k : Fin 2 => -(k : ℚ))).map
          (H.addBasepointChainEquiv r₀) := by
  refine InternalGrading.ext fun q => SetLike.ext fun c => ?_
  rw [InternalGrading.mem_map_piece_iff,
    ← (H.isHomogeneous_addBasepointChainEquiv r₀ gr).linearEquiv_mem_piece_iff q,
    LinearEquiv.apply_symm_apply]

end ChainGrading

end HeegaardRegionSystem

end TauCeti
