/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.KnotTheory.Grid.Chain.Basic
public import TauCeti.KnotTheory.Grid.Grading.Parity
public import TauCeti.KnotTheory.Grid.StateCardinality

/-!
# The bigraded grid chain module

This file turns the integer `O`-Maslov and Alexander gradings of a grid diagram with odd component
count into a direct-sum decomposition of the grid chain module. The summand in bidegree `(m, a)` is
the direct sum of one copy of the coefficient ring for each state with `O`-Maslov grading `m` and
Alexander grading `a`.

The decomposition groups the standard basis through Mathlib's linear direct-sum reindexing and
sigma-currying equivalences; no second direct-sum or graded-module framework is introduced.

## Main definitions

* `TauCeti.OddComponentGridDiagram.BigradedChainPiece`: the homogeneous grid-chain module in one
  bidegree.
* `TauCeti.OddComponentGridDiagram.bigradedChainEquiv`: the grid chain module as the direct sum of
  its homogeneous pieces.
* `TauCeti.OddComponentGridDiagram.bigradedChainInclusion` and
  `TauCeti.OddComponentGridDiagram.bigradedChainProjection`: inclusion and projection of a piece.

## Main results

* `TauCeti.OddComponentGridDiagram.bigradedChainEquiv_single`: a state generator lies in its own
  bidegree.
* `TauCeti.OddComponentGridDiagram.range_bigradedChainInclusion`: the image of a homogeneous piece
  is the corresponding piece of the free grading `TauCeti.InternalGrading.finsupp` by bidegree.
* `TauCeti.OddComponentGridDiagram.finrank_bigradedChainPiece`: the rank of a homogeneous piece is
  the number of states in that bidegree.
* `TauCeti.OddComponentGridDiagram.sum_finrank_bigradedChainPiece`: the ranks of the occupied pieces
  add to `n!`.
* `TauCeti.OddComponentGridDiagram.map_bigradedChainInclusion_bigradedChainProjection`: a linear
  map shifting the bidegree of every generator by `r` sends homogeneous parts of bidegree `g` to
  homogeneous parts of bidegree `g + r`.

## References

The bigraded decomposition is the algebraic input for comparing the Alexander-graded Euler
characteristic with the grid determinant. The grading conventions follow Ozsváth--Stipsicz--Szabó,
*Grid Homology for Knots and Links*, Chapter 4.
-/

public section

open scoped DirectSum

namespace TauCeti

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

/-- The homogeneous grid-chain module in bidegree `g`: one copy of `R` for each state of that
bidegree. -/
abbrev BigradedChainPiece (R : Type*) [Semiring R] (g : ℤ × ℤ) :=
  ⨁ _ : {x : GridState n // G.bidegree x = g}, R

/-- Regroup a direct sum indexed by `ι` into the fibres of a degree function `f`.

This is the composite of Mathlib's linear reindexing and sigma-currying equivalences. -/
private noncomputable def sigmaFiberLinearEquiv {R : Type*} [Semiring R]
    {ι κ : Type*} [DecidableEq κ] (f : ι → κ) :
    (⨁ _ : ι, R) ≃ₗ[R] ⨁ k : κ, (⨁ _ : {i : ι // f i = k}, R) :=
  (DirectSum.lequivCongrLeft R (Equiv.sigmaFiberEquiv f).symm).trans
    (DirectSum.sigmaLcurryEquiv R (δ := fun _ (_ : {i // f i = _}) => R))

/-- The linear sigma-fibre equivalence has the same underlying function as Mathlib's additive
sigma-fibre equivalence. -/
private theorem sigmaFiberLinearEquiv_apply {R : Type*} [Semiring R]
    {ι κ : Type u} [DecidableEq κ] (f : ι → κ) (x : ⨁ _ : ι, R) :
    sigmaFiberLinearEquiv f x =
      DirectSum.sigmaFiberAddEquiv (β := fun _ : ι => R) f x := by
  ext k i
  rw [sigmaFiberLinearEquiv, LinearEquiv.trans_apply]
  -- `sigmaLcurryEquiv` has no application lemma, so expose its forward linear map.
  change DirectSum.sigmaLcurry R (α := fun k : κ => {i : ι // f i = k})
      (δ := fun _ _ => R)
      (DirectSum.lequivCongrLeft R (Equiv.sigmaFiberEquiv f).symm x) k i = _
  rw [DirectSum.sigmaLcurry_apply, DirectSum.lequivCongrLeft_apply,
    DirectSum.sigmaFiberAddEquiv_apply_apply, Equiv.symm_symm, Equiv.sigmaFiberEquiv_apply]

/-- The grid chain module decomposed as the direct sum of its (`O`-Maslov, Alexander)-homogeneous
pieces. -/
noncomputable def bigradedChainEquiv (R : Type*) [Semiring R] :
    GridChain R n ≃ₗ[R] ⨁ g : ℤ × ℤ, G.BigradedChainPiece R g :=
  (finsuppLEquivDirectSum R R (GridState n)).trans
    (sigmaFiberLinearEquiv G.bidegree)

/-- In the bigraded decomposition, the coefficient at a state in degree `g` is its original grid
chain coefficient. -/
@[simp]
theorem bigradedChainEquiv_apply_apply (R : Type*) [Semiring R]
    (c : GridChain R n) (g : ℤ × ℤ) (x : {x : GridState n // G.bidegree x = g}) :
    G.bigradedChainEquiv R c g x = c x := by
  rw [bigradedChainEquiv, LinearEquiv.trans_apply, sigmaFiberLinearEquiv_apply,
    DirectSum.sigmaFiberAddEquiv_apply_apply, finsuppLEquivDirectSum_apply]

/-- Reading a chain back off its homogeneous components: the coefficient at a state is the
component of the state's own bidegree, at that state. -/
@[simp]
theorem bigradedChainEquiv_symm_apply_apply (R : Type*) [Semiring R]
    (d : ⨁ g : ℤ × ℤ, G.BigradedChainPiece R g) (x : GridState n) :
    (G.bigradedChainEquiv R).symm d x = d (G.bidegree x) ⟨x, rfl⟩ := by
  conv_rhs => rw [← (G.bigradedChainEquiv R).apply_symm_apply d]
  exact (G.bigradedChainEquiv_apply_apply R _ (G.bidegree x) ⟨x, rfl⟩).symm

/-- A grid-state generator maps to the copy of the coefficient ring indexed by that state inside
its own bidegree. -/
@[simp]
theorem bigradedChainEquiv_single (R : Type*) [Semiring R] (x : GridState n) (r : R) :
    G.bigradedChainEquiv R (Finsupp.single x r) =
      DirectSum.lof R (ℤ × ℤ) (fun g => G.BigradedChainPiece R g) (G.bidegree x)
        (DirectSum.lof R {y : GridState n // G.bidegree y = G.bidegree x}
          (fun _ => R) ⟨x, rfl⟩ r) := by
  rw [bigradedChainEquiv, LinearEquiv.trans_apply, finsuppLEquivDirectSum_single,
    sigmaFiberLinearEquiv_apply]
  simpa only [DirectSum.lof_eq_of] using
    (DirectSum.sigmaFiberAddEquiv_of (β := fun _ : GridState n => R) G.bidegree x r)

/-- Include a homogeneous grid-chain piece into the total grid chain module. -/
noncomputable def bigradedChainInclusion (R : Type*) [Semiring R] (g : ℤ × ℤ) :
    G.BigradedChainPiece R g →ₗ[R] GridChain R n :=
  (G.bigradedChainEquiv R).symm.toLinearMap.comp
    (DirectSum.lof R (ℤ × ℤ) (G.BigradedChainPiece R) g)

/-- Project a grid chain onto one homogeneous piece. -/
noncomputable def bigradedChainProjection (R : Type*) [Semiring R] (g : ℤ × ℤ) :
    GridChain R n →ₗ[R] G.BigradedChainPiece R g :=
  (DirectSum.component R (ℤ × ℤ) (G.BigradedChainPiece R) g).comp
    (G.bigradedChainEquiv R).toLinearMap

/-- Homogeneous projection retains the coefficients of states of the specified bidegree. -/
@[simp]
theorem bigradedChainProjection_apply (R : Type*) [Semiring R] (g : ℤ × ℤ)
    (c : GridChain R n) (x : {x : GridState n // G.bidegree x = g}) :
    G.bigradedChainProjection R g c x = c x := by
  simp [bigradedChainProjection, ← DirectSum.apply_eq_component]

/-- Inclusion extends the coefficients of a homogeneous chain by zero. -/
@[simp]
theorem bigradedChainInclusion_apply (R : Type*) [Semiring R] (g : ℤ × ℤ)
    (c : G.BigradedChainPiece R g) (x : GridState n) :
    G.bigradedChainInclusion R g c x =
      if h : G.bidegree x = g then c ⟨x, h⟩ else 0 := by
  classical
  simp only [bigradedChainInclusion, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    bigradedChainEquiv_symm_apply_apply, DirectSum.lof_eq_of]
  split_ifs with h
  · subst g
    rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ h]
    rfl

/-- Projection is a left inverse to the inclusion of the same homogeneous piece. -/
@[simp]
theorem bigradedChainProjection_bigradedChainInclusion (R : Type*) [Semiring R] (g : ℤ × ℤ)
    (c : G.BigradedChainPiece R g) :
    G.bigradedChainProjection R g (G.bigradedChainInclusion R g c) = c := by
  ext x
  simp [bigradedChainInclusion_apply, x.property]

/-- Projection onto a different bidegree annihilates a homogeneous inclusion. -/
@[simp]
theorem bigradedChainProjection_bigradedChainInclusion_of_ne (R : Type*) [Semiring R]
    {g g' : ℤ × ℤ} (h : g ≠ g') (c : G.BigradedChainPiece R g') :
    G.bigradedChainProjection R g (G.bigradedChainInclusion R g' c) = 0 := by
  ext x
  simp [bigradedChainInclusion_apply, x.property, h]

/-- Inclusion of a homogeneous piece is injective. -/
theorem bigradedChainInclusion_injective (R : Type*) [Semiring R] (g : ℤ × ℤ) :
    Function.Injective (G.bigradedChainInclusion R g) :=
  Function.LeftInverse.injective (G.bigradedChainProjection_bigradedChainInclusion R g)

/-- The image of the homogeneous piece of bidegree `g` in the grid chains is the degree-`g` piece
of the free grading of the grid chains by bidegree: the chains supported on the states of
bidegree `g`. -/
theorem range_bigradedChainInclusion (R : Type*) [Ring R] (g : ℤ × ℤ) :
    LinearMap.range (G.bigradedChainInclusion R g) =
      (InternalGrading.finsupp R G.bidegree).piece g := by
  ext c
  rw [LinearMap.mem_range, InternalGrading.mem_finsupp_piece_iff]
  constructor
  · rintro ⟨c, rfl⟩ x hx
    rw [bigradedChainInclusion_apply] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd rfl hx
  · intro hc
    refine ⟨G.bigradedChainProjection R g c, Finsupp.ext fun x => ?_⟩
    rw [bigradedChainInclusion_apply]
    split_ifs with h
    · rw [bigradedChainProjection_apply]
    · by_contra hx
      exact h (hc x fun h₀ => hx h₀.symm)

/-- The rank of a homogeneous grid-chain piece is the number of states in its bidegree. -/
theorem finrank_bigradedChainPiece (R : Type*) [Semiring R] [StrongRankCondition R]
    (g : ℤ × ℤ) : Module.finrank R (G.BigradedChainPiece R g) =
      (Finset.univ.filter fun x : GridState n => G.bidegree x = g).card := by
  rw [Module.finrank_directSum]
  simp [Fintype.card_subtype]

/-- A homogeneous grid-chain piece has positive rank exactly when its bidegree is occupied by a
grid state. -/
theorem finrank_bigradedChainPiece_pos_iff (R : Type*) [Semiring R] [StrongRankCondition R]
    (g : ℤ × ℤ) :
    0 < Module.finrank R (G.BigradedChainPiece R g) ↔ g ∈ G.bidegreeSupport := by
  rw [G.finrank_bigradedChainPiece R g, Finset.card_pos, G.mem_bidegreeSupport_iff g]
  simp [Finset.filter_nonempty_iff]

/-- The ranks of all occupied homogeneous pieces add to `n!`, the number of grid states. -/
theorem sum_finrank_bigradedChainPiece (R : Type*) [Semiring R] [StrongRankCondition R] :
    ∑ g ∈ G.bidegreeSupport, Module.finrank R (G.BigradedChainPiece R g) = n.factorial := by
  simp_rw [G.finrank_bigradedChainPiece R]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-! ### Homogeneous parts of chains -/

/-- The homogeneous part of bidegree `g` of a state generator is the generator itself when the
state has bidegree `g`, and zero otherwise. -/
theorem bigradedChainInclusion_bigradedChainProjection_single (R : Type*) [Semiring R]
    (g : ℤ × ℤ) (x : GridState n) (a : R) :
    G.bigradedChainInclusion R g (G.bigradedChainProjection R g (Finsupp.single x a)) =
      if G.bidegree x = g then Finsupp.single x a else 0 := by
  ext y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : G.bidegree x = g <;> simp [hx]
  · by_cases hx : G.bidegree x = g <;> simp [hx, hxy]

/-- A linear map of grid chain modules that moves the bidegree of every state generator along an
injective map `φ` of bidegrees commutes with taking homogeneous parts: it sends the part of
bidegree `g` of a chain to the part of bidegree `φ g` of the image. -/
theorem map_bigradedChainInclusion_bigradedChainProjection_of_injective {m : ℕ}
    (G' : OddComponentGridDiagram m) {R : Type*} [Semiring R]
    (f : GridChain R n →ₗ[R] GridChain R m) {φ : ℤ × ℤ → ℤ × ℤ} (hφ : Function.Injective φ)
    (hf : ∀ (x : GridState n) (y : GridState m), G'.bidegree y ≠ φ (G.bidegree x) →
      f (Finsupp.single x 1) y = 0)
    (g : ℤ × ℤ) (c : GridChain R n) :
    f (G.bigradedChainInclusion R g (G.bigradedChainProjection R g c)) =
      G'.bigradedChainInclusion R (φ g) (G'.bigradedChainProjection R (φ g) (f c)) := by
  have hsingle (x : GridState n) (a : R) (y : GridState m)
      (hy : G'.bidegree y ≠ φ (G.bidegree x)) : f (Finsupp.single x a) y = 0 := by
    have ha : Finsupp.single x a = a • Finsupp.single x 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [ha, map_smul, smul_apply, hf x y hy, smul_zero]
  have key : f ∘ₗ (G.bigradedChainInclusion R g ∘ₗ G.bigradedChainProjection R g) =
      (G'.bigradedChainInclusion R (φ g) ∘ₗ G'.bigradedChainProjection R (φ g)) ∘ₗ f := by
    refine Finsupp.lhom_ext fun x a => ?_
    ext y
    simp only [LinearMap.comp_apply, bigradedChainInclusion_bigradedChainProjection_single,
      bigradedChainInclusion_apply, bigradedChainProjection_apply]
    by_cases hx : G.bidegree x = g <;> by_cases hy : G'.bidegree y = φ g
    · simp [hx, hy]
    · simpa [hx, hy] using hsingle x a y (hx ▸ hy)
    · have hne : G'.bidegree y ≠ φ (G.bidegree x) := fun h => hx (hφ (hy.symm.trans h).symm)
      simpa [hx, hy] using (hsingle x a y hne).symm
    · simp [hx, hy]
  exact LinearMap.congr_fun key c

/-- A linear map of grid chain modules that shifts the bidegree of every state generator by `r`
commutes with taking homogeneous parts: it sends the part of bidegree `g` of a chain to the part
of bidegree `g + r` of the image. -/
theorem map_bigradedChainInclusion_bigradedChainProjection {m : ℕ}
    (G' : OddComponentGridDiagram m) {R : Type*} [Semiring R]
    (f : GridChain R n →ₗ[R] GridChain R m) (r : ℤ × ℤ)
    (hf : ∀ (x : GridState n) (y : GridState m), G'.bidegree y ≠ G.bidegree x + r →
      f (Finsupp.single x 1) y = 0)
    (g : ℤ × ℤ) (c : GridChain R n) :
    f (G.bigradedChainInclusion R g (G.bigradedChainProjection R g c)) =
      G'.bigradedChainInclusion R (g + r) (G'.bigradedChainProjection R (g + r) (f c)) :=
  G.map_bigradedChainInclusion_bigradedChainProjection_of_injective G' f (add_left_injective r)
    hf g c

end OddComponentGridDiagram

end TauCeti
