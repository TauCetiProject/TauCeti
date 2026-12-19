/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AddBasepoint.Grading
public import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Grading
public import TauCeti.LowDimTopology.Heegaard.Stabilization.Flavor
public import TauCeti.LowDimTopology.Heegaard.StableInvariant

/-!
# The Maslov grading of the hat homology under the two stabilizations

The hat homology `\widetilde{HF}(D)` of a multipointed Heegaard diagram `D` is unchanged by a
stabilization of type `g` and is tensored with the two-dimensional space `W` by a stabilization of
type `b`, the addition of a basepoint in a region already containing one
(`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv`,
`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv`). This file records the Maslov
gradings in these identifications. For a Maslov grading `gr` of `D`, graded by
`TauCeti.HeegaardRegionSystem.IsMaslovGrading.hatHomologyGrading`:

* **Type `g`.** The stabilized diagram carries the Maslov grading `x ∪ {x₀} ↦ gr(x)`
  (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.stabilize`), and the identification of hat
  homologies has degree zero
  (`TauCeti.HeegaardRegionSystem.isHomogeneous_hatHomologyStabilizeEquiv`): the degree-`q` pieces
  agree (`TauCeti.HeegaardRegionSystem.hatHomologyStabilizePieceEquiv`).
* **Type `b`.** The diagram with an added basepoint carries the Maslov grading
  `(x, k) ↦ gr(x) - k` (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.addBasepoint`), in which the
  two generators of `W` sit in degrees `0` and `-1`. So the degree-`q` piece of the new hat
  homology is the product of the degree-`q` and degree-`(q + 1)` pieces of the old one
  (`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`), and its dimension is the sum
  of theirs (`TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_addBasepoint_piece`). This is
  the graded form of `\widetilde{HF}(D') ≅ \widetilde{HF}(D) ⊗ W`, with `W` having its two
  generators one degree apart. For the diagram of `S³` with two basepoints the hat homology is
  one-dimensional in degrees `0` and `-1` and zero elsewhere
  (`TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_lensSpace_one_addBasepoint_piece`).

The splitting comes from the splitting of the chains of the new diagram into their components at
the generators `(x, 0)` and `(x, 1)`, `CF̂_{b+1} ≅ CF̂_b × CF̂_b`
(`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`), which intertwines the hat differential
with two copies of the old one and has degree zero when the second copy is graded by `gr - 1`.
As in `TauCeti.LowDimTopology.Heegaard.StableInvariant`, the vanishing of `∂ ∘ ∂` is a hypothesis,
and no niceness is assumed.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hatHomologyStabilizePieceEquiv`: the degree-`q` pieces of the hat
  homologies before and after a stabilization of type `g`.
* `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`: the degree-`q` piece of the hat
  homology after adding a basepoint, as the product of the degree-`q` and degree-`(q + 1)` pieces
  before.

## Main results

* `TauCeti.HeegaardRegionSystem.isHomogeneous_hatHomologyStabilizeEquiv`: a stabilization of type
  `g` preserves the Maslov grading of hat homology.
* `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv_coe`: on a class of degree `q`, the
  identification `\widetilde{HF}(D') ≅ \widetilde{HF}(D) ⊗ W` is given by the two components of
  `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`.
* `TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_stabilize_piece` and
  `TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_addBasepoint_piece`: the graded
  dimensions after the two stabilizations.
* `TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_lensSpace_one_addBasepoint_piece`: the
  graded dimensions of the hat homology of the twice-pointed `S³`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §§6–7 (the stable invariant, with each additional basepoint tensoring the hat homology with a
  two-dimensional factor whose generators differ in degree by one).
-/

public section

open Module

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}
  {gr : H.Generator → ℚ}

/-! ### Stabilization of type `g` -/

section Stabilize

variable (r₀ : Region)

/-- **A stabilization of type `g` preserves the Maslov grading of hat homology.** The
identification `TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv` has degree zero, for the
grading of the hat homology of the original diagram by a Maslov grading `gr` and that of the
stabilized diagram by the Maslov grading `x ∪ {x₀} ↦ gr(x)`. -/
theorem isHomogeneous_hatHomologyStabilizeEquiv (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    LinearMap.IsHomogeneous (H.hatHomologyStabilizeEquiv r₀ hd).toLinearMap
      (h.hatHomologyGrading hd).piece
      ((h.stabilize r₀).hatHomologyGrading
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece 0 := by
  have hgr : (fun x => (gr ∘ (H.stabilizeGeneratorEquiv r₀).symm) (H.stabilizeGenerator r₀ x)) =
      gr := funext fun x => by simp [← stabilizeGeneratorEquiv_apply]
  have hf := H.isHomogeneous_stabilizeChainEquiv_hatGrading r₀
    (gr ∘ (H.stabilizeGeneratorEquiv r₀).symm)
  rw [hgr] at hf
  rw [hatHomologyStabilizeEquiv_def, IsMaslovGrading.hatHomologyGrading_def,
    IsMaslovGrading.hatHomologyGrading_def]
  exact (H.hatGrading (ZMod 2) gr).isHomogeneous_homologyEquiv _ _ _ hd _ _ hf

/-- **The pieces of hat homology after a stabilization of type `g`.** The identification
`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv` restricts to the degree-`q` pieces, for
the Maslov grading `gr` of the original diagram and `x ∪ {x₀} ↦ gr(x)` of the stabilized one. -/
noncomputable def hatHomologyStabilizePieceEquiv (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (q : ℚ) :
    (h.hatHomologyGrading hd).piece q ≃ₗ[ZMod 2]
      ((h.stabilize r₀).hatHomologyGrading
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece q :=
  (H.isHomogeneous_hatHomologyStabilizeEquiv r₀ h hd).pieceEquiv q

/-- The piece equivalence `TauCeti.HeegaardRegionSystem.hatHomologyStabilizePieceEquiv` is
`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv` on underlying classes. -/
@[simp]
theorem coe_hatHomologyStabilizePieceEquiv_apply (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (q : ℚ)
    (y : (h.hatHomologyGrading hd).piece q) :
    (H.hatHomologyStabilizePieceEquiv r₀ h hd q y :
        (H.stabilize r₀).hatHomology (stabilizeEuler χ r₀)
          (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)) =
      H.hatHomologyStabilizeEquiv r₀ hd y :=
  LinearMap.IsHomogeneous.coe_pieceEquiv_apply _ q y

/-- **A stabilization of type `g` preserves the graded dimensions of hat homology.** -/
theorem finrank_hatHomologyGrading_stabilize_piece (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (q : ℚ) :
    finrank (ZMod 2) (((h.stabilize r₀).hatHomologyGrading
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece q) =
      finrank (ZMod 2) ((h.hatHomologyGrading hd).piece q) :=
  (H.hatHomologyStabilizePieceEquiv r₀ h hd q).finrank_eq.symm

end Stabilize

/-! ### Stabilization of type `b` -/

section AddBasepoint

variable {r₀ : Region}

/-- **The pieces of hat homology after adding a basepoint.** For a basepoint added in a region
containing a basepoint, a stabilization of type `b`, and a Maslov grading `gr` of the original
diagram, the degree-`q` piece of the hat homology of the new diagram, graded by
`(x, k) ↦ gr(x) - k`, is the product of the degree-`q` and degree-`(q + 1)` pieces of the original
hat homology. The first factor comes from the cycles supported on the generators `(x, 0)`, the
second from those supported on the generators `(x, 1)`. -/
noncomputable def hatHomologyAddBasepointPieceEquiv (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) :
    ((h.addBasepoint r₀).hatHomologyGrading
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q ≃ₗ[ZMod 2]
      (h.hatHomologyGrading hd).piece q × (h.hatHomologyGrading hd).piece (q + 1) :=
  -- The splitting of the chains is a degree-zero chain isomorphism onto two copies of `CF̂_b`,
  -- the second graded by `gr - 1`; its homology is graded componentwise.
  LinearEquiv.ofEq _ _ (by rw [IsMaslovGrading.hatHomologyGrading_def]) ≪≫ₗ
    (InternalGrading.isHomogeneous_homologyEquiv
      ((H.addBasepoint r₀).hatGrading (ZMod 2) (H.addBasepointGrading r₀ gr))
      ((H.hatGrading (ZMod 2) gr).prod ((H.hatGrading (ZMod 2) gr).shift 1))
      (h.addBasepoint r₀).isHomogeneous_hatDifferential
      ((H.hatGrading (ZMod 2) gr).prod_piece_eq ((H.hatGrading (ZMod 2) gr).shift 1) ▸
        h.isHomogeneous_hatDifferential.prodMap
          (LinearMap.isHomogeneous_shift_piece_iff.2 h.isHomogeneous_hatDifferential))
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
      (LinearMap.prodMap_comp_prodMap_eq_zero hd hd)
      (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀)
      (H.isHomogeneous_addBasepointChainProdEquiv r₀ gr)).pieceEquiv q ≪≫ₗ
    (H.hatGrading (ZMod 2) gr).homologyProdPieceEquiv ((H.hatGrading (ZMod 2) gr).shift 1)
      h.isHomogeneous_hatDifferential
      (LinearMap.isHomogeneous_shift_piece_iff.2 h.isHomogeneous_hatDifferential) hd hd q ≪≫ₗ
    LinearEquiv.prodCongr (LinearEquiv.ofEq _ _ (by rw [IsMaslovGrading.hatHomologyGrading_def]))
      (LinearEquiv.ofEq _ _ (by
        rw [InternalGrading.homology_shift, InternalGrading.shift_piece,
          IsMaslovGrading.hatHomologyGrading_def]))

/-- The first component of `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv` is the
class of the component at the generators `(x, 0)`: the first component of the map induced on
homology by the splitting of the chains
(`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`), followed by the identification of the
homology of a product with the product of the homologies. -/
theorem coe_hatHomologyAddBasepointPieceEquiv_apply_fst (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (y : ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q y).1 : H.hatHomology χ hd) =
      ((H.hatDifferential χ).homologyProdEquiv (H.hatDifferential χ) hd hd
        ((H.addBasepointChainProdEquiv r₀).homologyEquiv
          (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
          (LinearMap.prodMap_comp_prodMap_eq_zero hd hd)
          (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀) y)).1 := by
  simp [hatHomologyAddBasepointPieceEquiv]

/-- The second component of `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv` is
the class of the component at the generators `(x, 1)`. -/
theorem coe_hatHomologyAddBasepointPieceEquiv_apply_snd (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (y : ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q y).2 : H.hatHomology χ hd) =
      ((H.hatDifferential χ).homologyProdEquiv (H.hatDifferential χ) hd hd
        ((H.addBasepointChainProdEquiv r₀).homologyEquiv
          (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
          (LinearMap.prodMap_comp_prodMap_eq_zero hd hd)
          (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀) y)).2 := by
  simp [hatHomologyAddBasepointPieceEquiv]

/-- `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv` sends the class of a cycle `z`
of degree `q` to a pair whose first component is the class of the component of `z` at the
generators `(x, 0)` (`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`). -/
@[simp]
theorem coe_hatHomologyAddBasepointPieceEquiv_mk_fst (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (z : LinearMap.ker ((H.addBasepoint r₀).hatDifferential (addBasepointEuler χ r₀)))
    (hz : Submodule.Quotient.mk z ∈ ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q ⟨Submodule.Quotient.mk z, hz⟩).1 :
        H.hatHomology χ hd) =
      Submodule.Quotient.mk ⟨(H.addBasepointChainProdEquiv r₀ z.val).1,
        LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp
          (LinearMap.map_mem_ker_of_comp_eq (H.addBasepointChainProdEquiv r₀).toLinearMap
            (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀) z.property)) :)⟩ := by
  simp [coe_hatHomologyAddBasepointPieceEquiv_apply_fst]

/-- `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv` sends the class of a cycle `z`
of degree `q` to a pair whose second component is the class of the component of `z` at the
generators `(x, 1)` (`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`). -/
@[simp]
theorem coe_hatHomologyAddBasepointPieceEquiv_mk_snd (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (z : LinearMap.ker ((H.addBasepoint r₀).hatDifferential (addBasepointEuler χ r₀)))
    (hz : Submodule.Quotient.mk z ∈ ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q ⟨Submodule.Quotient.mk z, hz⟩).2 :
        H.hatHomology χ hd) =
      Submodule.Quotient.mk ⟨(H.addBasepointChainProdEquiv r₀ z.val).2,
        LinearMap.mem_ker.mpr (congrArg Prod.snd (LinearMap.mem_ker.mp
          (LinearMap.map_mem_ker_of_comp_eq (H.addBasepointChainProdEquiv r₀).toLinearMap
            (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀) z.property)) :)⟩ := by
  simp [coe_hatHomologyAddBasepointPieceEquiv_apply_snd]

/-- **The graded and ungraded identifications agree.** For a class `y` of degree `q` in the hat
homology after adding a basepoint, `TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv`
sends `y` to `y₀ ⊗ (1, 0) + y₁ ⊗ (0, 1)`, where `(y₀, y₁)` is the image of `y` under
`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`, of degrees `q` and `q + 1`. So
`\widetilde{HF}(D') ≅ \widetilde{HF}(D) ⊗ W` has degree zero when the generators `(1, 0)` and
`(0, 1)` of `W` have degrees `0` and `-1`. -/
theorem hatHomologyAddBasepointEquiv_coe (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (y : ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    H.hatHomologyAddBasepointEquiv hr₀ hd y =
      ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q y).1 : H.hatHomology χ hd) ⊗ₜ
          ((1, 0) : ZMod 2 × ZMod 2) +
        ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q y).2 : H.hatHomology χ hd) ⊗ₜ
          ((0, 1) : ZMod 2 × ZMod 2) := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp

/-- **The graded dimensions of hat homology after adding a basepoint.** For a basepoint added in a
region containing a basepoint, the degree-`q` piece of the new hat homology has dimension
`dim HF̂_q + dim HF̂_{q+1}`: the two-dimensional factor `W` has its generators in degrees `0` and
`-1`. -/
theorem finrank_hatHomologyGrading_addBasepoint_piece (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) :
    finrank (ZMod 2) (((h.addBasepoint r₀).hatHomologyGrading
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) =
      finrank (ZMod 2) ((h.hatHomologyGrading hd).piece q) +
        finrank (ZMod 2) ((h.hatHomologyGrading hd).piece (q + 1)) := by
  rw [(H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q).finrank_eq, finrank_prod]

end AddBasepoint

/-! ### The twice-pointed sphere -/

/-- **The graded hat homology of the twice-pointed `S³`.** Add a second basepoint to the genus-one
diagram of `S³ = L(1, 1)`, in the region of its basepoint. With the grading `(x, k) ↦ -k`, its hat
homology is one-dimensional in degrees `0` and `-1` and zero elsewhere: it is
`\widetilde{HF}(S³) ⊗ W`, with the two generators of `W` one degree apart. -/
theorem finrank_hatHomologyGrading_lensSpace_one_addBasepoint_piece (q : ℚ) :
    finrank (ZMod 2)
        ((((isMaslovGrading_lensSpace (p := 1) (q := 1) (r := 0) 0).addBasepoint
            0).hatHomologyGrading
          ((lensSpace 1 1 0).hatDifferential_addBasepoint_comp_self_eq_zero
            ⟨(), lensSpace_basepoint ()⟩
            (hatDifferential_lensSpace_comp_self_eq_zero 1 1 0))).piece q) =
      if q = 0 ∨ q = -1 then 1 else 0 := by
  rw [finrank_hatHomologyGrading_addBasepoint_piece (isMaslovGrading_lensSpace 0)
      ⟨(), lensSpace_basepoint ()⟩ (hatDifferential_lensSpace_comp_self_eq_zero 1 1 0),
    IsMaslovGrading.finrank_hatHomologyGrading_piece_of_hatDifferential_eq_zero _
      hatDifferential_lensSpace,
    IsMaslovGrading.finrank_hatHomologyGrading_piece_of_hatDifferential_eq_zero _
      hatDifferential_lensSpace]
  -- The diagram of `S³` has a single generator, of degree `0`.
  have hcard : Fintype.card (lensSpace 1 1 0).Generator = 1 := by
    rw [← Nat.card_eq_fintype_card,
      ← Nat.card_eq_of_bijective _ (lensSpaceGenerator_bijective (p := 1) (q := 1) (r := 0)),
      Nat.card_unique]
  by_cases h₀ : q = 0
  · subst h₀
    simp [hcard]
  · by_cases h₁ : q = -1
    · subst h₁
      simp [hcard]
    · have h₁' : q + 1 ≠ 0 := fun h => h₁ (eq_neg_of_add_eq_zero_left h)
      simp [Ne.symm h₀, Ne.symm h₁', h₀, h₁]

end HeegaardRegionSystem

end TauCeti
