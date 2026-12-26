/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic

/-!
# Rough principal bundles by transition data

Let `G` be a closed subgroup of `U(n)` and let `X` be an open subset of a space `E` of finite
dimension `d`. A `G^{2,d/2}_loc` bundle on `X` is given by an open cover `(U i)` of `X` and
transition maps `O i j ∈ G^{2,d/2}_loc(U i ∩ U j)` (`ClosedSubgroup.MemWkpLoc`) with

`O i i = 1` and `O i j * O j k = O i k` almost everywhere.

At this critical regularity the transition maps need not be continuous, so the data do not define a
topological bundle directly. This is the notion of bundle underlying the connections of finite
Yang–Mills energy of Oh and Tataru.

The transition maps are functions on `E`, of which only the almost-everywhere class on the overlap
matters. Two presentations of the same bundle are compared by isomorphisms over a common refinement
(`ClosedSubgroup.RoughBundle.Isomorphism`), not by equality. The constructions below are exposed,
because the index type of the cover they produce occurs in every statement about them.

## Main declarations

* `ClosedSubgroup.RoughBundle`: bundles of class `G^{2,d/2}_loc`, by transition data.
* `ClosedSubgroup.RoughBundle.trivial`: the trivial bundle, on the cover with one member.
* `ClosedSubgroup.RoughBundle.refine`: the bundle on a refinement of the cover, or of its trace on
  a smaller open set.
* `ClosedSubgroup.RoughBundle.restrict`: the restriction to a smaller open set.
* `ClosedSubgroup.RoughBundle.ofContDiffOn`: smooth cocycles define rough bundles.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace ClosedSubgroup

universe w w'

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E]

/-- A **rough principal bundle** on the open set `X`, for a closed subgroup `G` of `U(n)`: an open
cover of `X` with transition maps of class `G^{2,d/2}_loc` on the overlaps, where `d` is the
dimension of `E`, which satisfy the cocycle conditions almost everywhere. -/
structure RoughBundle (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) (X : Opens E)
    (μ : Measure E := by volume_tac) where
  /-- The index type of the cover. -/
  ι : Type w
  /-- The members of the open cover. -/
  cover : ι → Opens E
  /-- The open sets `cover i` cover exactly `X`. -/
  iSup_cover : ⨆ i, cover i = X
  /-- The transition maps `O i j`, meaningful on `cover i ⊓ cover j`. -/
  transition : ι → ι → E → Matrix n n 𝕜
  /-- The transition maps are of class `G^{2,d/2}_loc`. -/
  memWkpLoc_transition (i j : ι) :
    G.MemWkpLoc 2 (finrank ℝ E / 2) (cover i ⊓ cover j) (transition i j) μ
  /-- `O i i = 1` almost everywhere on `cover i`. -/
  ae_transition_self (i : ι) : ∀ᵐ x ∂μ, x ∈ cover i → transition i i x = 1
  /-- `O i j * O j k = O i k` almost everywhere on the triple overlap. -/
  ae_transition_mul (i j k : ι) : ∀ᵐ x ∂μ, x ∈ cover i → x ∈ cover j → x ∈ cover k →
    transition i j x * transition j k x = transition i k x

namespace RoughBundle

variable {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {X Y : Opens E} {μ : Measure E}

section Elementary

variable (P : RoughBundle.{w} G X μ)

theorem cover_le (i : P.ι) : P.cover i ≤ X :=
  (le_iSup P.cover i).trans_eq P.iSup_cover

theorem exists_mem_cover {x : E} (hx : x ∈ X) : ∃ i, x ∈ P.cover i :=
  Opens.mem_iSup.1 (P.iSup_cover.symm ▸ hx)

/-- `O i j * O j i = 1` almost everywhere on `cover i ⊓ cover j`. -/
theorem ae_transition_mul_swap (i j : P.ι) : ∀ᵐ x ∂μ, x ∈ P.cover i → x ∈ P.cover j →
    P.transition i j x * P.transition j i x = 1 := by
  filter_upwards [P.ae_transition_mul i j i, P.ae_transition_self i] with x h h1 hi hj
  rw [h hi hj hi, h1 hi]

/-- `O j i = (O i j)⁻¹` almost everywhere on `cover i ⊓ cover j`. -/
theorem ae_transition_swap (i j : P.ι) : ∀ᵐ x ∂μ, x ∈ P.cover i → x ∈ P.cover j →
    P.transition j i x = (P.transition i j x)⁻¹ := by
  filter_upwards [P.ae_transition_mul_swap i j] with x h hi hj
  exact (Matrix.inv_eq_right_inv (h hi hj)).symm

end Elementary

/-! ### Refinement and restriction -/

/-- **Refinement.** A family of open sets `W k`, each contained in the member `r k` of the cover of
`P`, carries the bundle with the restricted transition maps. If the `W k` cover `X` this is a
refinement of the presentation `P`; if they cover a smaller open set `Y`, it presents the
restriction of the bundle to `Y`. -/
@[expose, simps]
def refine (P : RoughBundle.{w} G X μ) {κ : Type w'} (r : κ → P.ι) (W : κ → Opens E)
    (hW : ∀ k, W k ≤ P.cover (r k)) (hY : ⨆ k, W k = Y) : RoughBundle.{w'} G Y μ where
  ι := κ
  cover := W
  iSup_cover := hY
  transition k l := P.transition (r k) (r l)
  memWkpLoc_transition k l := (P.memWkpLoc_transition _ _).mono (inf_le_inf (hW k) (hW l))
  ae_transition_self k := (P.ae_transition_self (r k)).mono fun _ hx h => hx (hW k h)
  ae_transition_mul k l m := (P.ae_transition_mul (r k) (r l) (r m)).mono fun _ hx hk hl hm =>
    hx (hW k hk) (hW l hl) (hW m hm)

/-- **Restriction** of a rough bundle to a smaller open set `Y`, on the cover by the
`cover i ⊓ Y`. -/
@[expose, simps! ι cover transition]
def restrict (P : RoughBundle.{w} G X μ) (hY : Y ≤ X) : RoughBundle.{w} G Y μ :=
  P.refine id (fun i => P.cover i ⊓ Y) (fun _ => inf_le_left)
    (by rw [← iSup_inf_eq, P.iSup_cover, inf_eq_right.2 hY])

/-! ### Smooth and trivial bundles -/

section Haar

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

section Smooth

open scoped Matrix.Norms.Frobenius

/-- **Smooth bundles are rough bundles.** An open cover of `X` with `C²` transition maps on the
overlaps, with values in `G` and satisfying the cocycle conditions at every point, defines a rough
bundle. -/
@[expose, simps]
def ofContDiffOn {κ : Type w} (U : κ → Opens E) (hU : ⨆ i, U i = X)
    (O : κ → κ → E → Matrix n n 𝕜) (hO : ∀ i j, ContDiffOn ℝ 2 (O i j) (U i ⊓ U j : Opens E))
    (hG : ∀ i j, ∀ x ∈ U i ⊓ U j, O i j x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (hself : ∀ i, ∀ x ∈ U i, O i i x = 1)
    (hmul : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → O i j x * O j k x = O i k x) :
    RoughBundle.{w} G X μ where
  ι := κ
  cover := U
  iSup_cover := hU
  transition := O
  memWkpLoc_transition i j := memWkpLoc_of_contDiffOn (hO i j) (hG i j)
  ae_transition_self i := .of_forall (hself i)
  ae_transition_mul i j k := .of_forall (hmul i j k)

end Smooth

variable (G X μ) in
/-- The **trivial bundle** on `X`, on the cover with the single member `X`. -/
@[expose, simps]
def trivial : RoughBundle.{w} G X μ where
  ι := PUnit
  cover _ := X
  iSup_cover := iSup_const
  transition _ _ _ := 1
  memWkpLoc_transition _ _ := (memWkpLoc_const (1 : G)).congr_ae (.of_forall fun _ => by simp)
  ae_transition_self _ := .of_forall fun _ _ => rfl
  ae_transition_mul _ _ _ := .of_forall fun _ _ _ _ => one_mul 1

end Haar

end RoughBundle

end ClosedSubgroup
