/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Finite
public import TauCeti.KnotTheory.Grid.Homology.Unblocked
public import TauCeti.KnotTheory.Grid.Move.Bigraded
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Grading

/-!
# The homology of the Heegaard diagram of a grid diagram with `X = 0`

Let `G` be an `n × n` grid diagram and `H` its multi-pointed genus-one Heegaard diagram
(`TauCeti.GridDiagram.heegaardRegionSystem`), whose basepoints are the `n` markings `O`, the
`w`'s, and the `n` markings `X`, the `z`'s, with Euler characteristic `1` on every square. Its full
differential records the multiplicity of a counted domain at each marking by its own variable.
Keeping the variable `V_c` of the `O`-marking of each column `c` and setting the variables of the
`X`-markings to `0` (`TauCeti.HeegaardRegionSystem.aevalFullDifferential`) gives the minus link
Floer differential of `H`, with domains counted in place of holomorphic disks: an
`𝔽₂[V₀, …, V_{n-1}]`-linear endomorphism of the free module on the generators. Under the
identification of grid states with generators it is the unblocked grid differential `∂⁻`, and so it
squares to zero (`TauCeti.GridDiagram.aevalFullDifferential_sumElim_X_zero_comp_domLCongr` and
`TauCeti.GridDiagram.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero`, in
`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential`).

This file passes that identification to homology: the homology of the `X = 0` specialization is
the unblocked grid homology `GH⁻(G)` as a module over `𝔽₂[V₀, …, V_{n-1}]`
(`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`), the class of a cycle
going to the class of the corresponding chain of grid states. So the action of the variables on
`GH⁻(G)` is that on the homology of `H`. In particular two variables whose `O`-markings lie on the
same component of the link act identically on the homology of `H`
(`TauCeti.GridDiagram.X_smul_aevalFullDifferentialHomology_eq_of_sameCycle`), the property which
lets the homology of a knot grid be read as a module over `𝔽₂[U]`.

For a grid diagram with an odd number of components, in particular a knot, the identification also
carries the gradings. The chain `V^e · x` of the generator of a grid state `x` has bidegree
`(M_O(x) - 2 |e|, A(x) - |e|)` for the `O`-Maslov grading `M_O`, a Maslov grading of `H` pointed at
the `O`-markings (`TauCeti.GridDiagram.isMaslovGrading_maslovO`), and the Alexander grading `A`;
this bigrades the chain group over `𝔽₂`
(`TauCeti.OddComponentGridDiagram.minusChainGrading`). Its `O`-Maslov component is the Maslov
grading of the full complex of `H` pointed at the `O`-markings
(`TauCeti.OddComponentGridDiagram.coarsenGrading_minusChainGrading_fst`). Each variable has
bidegree `(-2, -1)`, and the full differential with `X = 0` has bidegree `(-1, 0)`
(`TauCeti.OddComponentGridDiagram.isHomogeneous_aevalFullDifferential`), so the homology is bigraded
(`TauCeti.OddComponentGridDiagram.minusHomologyGrading`), and the identification with `GH⁻(G)`
carries this bigrading to the bigrading of `GH⁻(G)`
(`TauCeti.OddComponentGridDiagram.map_minusHomologyGrading`). Each bigraded piece is therefore
finite-dimensional with the dimension of the corresponding piece of `GH⁻(G)`. By the invariance of
the bigraded `GH⁻` of a knot, these dimensions depend only on the knot: knot grids related by grid
moves have the same bigraded dimensions
(`TauCeti.GridDiagram.IsKnot.finrank_minusHomologyGrading_piece_eq_of_movesTo`). Unlike the hat
homology, which gains a two-dimensional factor `V` with each grid stabilization, the homology with
one variable for each `O`-marking has no stabilization factor, in accordance with the identification
of the homology with `HFK⁻` of the knot by Manolescu, Ozsváth and Sarkar. For a grid diagram of the
unknot it is one-dimensional in bidegree `(0, 0)` and nonzero in every bidegree `(-2 k, -k)`.

The comparison is combinatorial: it identifies complexes whose differentials count index-one
domains. That each empty rectangle carries exactly one holomorphic disk modulo translation is
analytic and is not formalized here.

## Main definitions

* `TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`: the homology of the
  full differential with `X = 0` is `GH⁻(G)`.
* `TauCeti.OddComponentGridDiagram.minusChainGrading`: the `(O-Maslov, Alexander)` bigrading of the
  chain group of the Heegaard diagram.
* `TauCeti.OddComponentGridDiagram.minusHomologyGrading`: the induced bigrading of the homology with
  `X = 0`.

## Main results

* `TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology_mk` and its inverse
  form `aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass`: the
  identification on classes of cycles.
* `TauCeti.GridDiagram.X_smul_aevalFullDifferentialHomology_eq_of_sameCycle`: variables of the
  same component act identically on the homology.
* `TauCeti.OddComponentGridDiagram.coarsenGrading_minusChainGrading_fst`: the `O`-Maslov component
  of the bigrading is the Maslov grading `TauCeti.HeegaardRegionSystem.fullGradedPiece` of the
  diagram pointed at the `O`-markings.
* `TauCeti.OddComponentGridDiagram.isHomogeneous_aevalFullDifferential`: the full differential
  with `X = 0` has bidegree `(-1, 0)`.
* `TauCeti.OddComponentGridDiagram.X_smul_mem_minusHomologyGrading_piece`: the variables act in
  bidegree `(-2, -1)`.
* `TauCeti.OddComponentGridDiagram.map_minusHomologyGrading`: the identification with `GH⁻` respects
  the bigradings, and `TauCeti.OddComponentGridDiagram.finrank_minusHomologyGrading_piece`: the
  bigraded dimensions are those of `GH⁻`.
* `TauCeti.GridDiagram.IsKnot.finrank_minusHomologyGrading_piece_eq_of_movesTo` and
  `IsKnot.finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank`: for knot
  grids the bigraded dimensions are invariant under grid moves and compute the bigraded
  `GH⁻` invariant of the knot.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2,
  where the knot Floer complex of the multi-pointed Heegaard diagram of a grid diagram, with one
  variable for each `O`-marking, is identified with the grid complex, with its Maslov and
  Alexander gradings, and its homology with `HFK⁻` of the knot.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys
  and Monographs **208**, AMS, 2015, Chapter 4, for the unblocked grid complex and the action of
  the variables on `GH⁻` (Lemma 4.6.9), and Theorem 5.3.1, the invariance of the bigraded `GH⁻` of
  a knot.
-/

public section

open CategoryTheory MvPolynomial

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} [NeZero n] (G : GridDiagram n)

local notation "𝔽" => ZMod 2

local notation "A" => MvPolynomial (Fin n) (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over `𝔽₂[V]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G)

/-- The values of the variables of the markings for the associated graded differential: `V_c` at
the `O`-marking of column `c`, and `0` at every `X`-marking. -/
local notation "g₀" => (Sum.elim MvPolynomial.X 0 : Fin n ⊕ Fin n → A)

/-! ### Homology -/

/-- **The homology of the Heegaard diagram of a grid diagram with `X = 0` is the unblocked grid
homology `GH⁻(G)`.** Under the identification of grid states with generators, the homology of the
full differential with the variable of each `O`-marking kept and those of the `X`-markings set to
`0` is `GH⁻(G)`, as a module over `𝔽₂[V₀, …, V_{n-1}]`. -/
noncomputable def aevalFullDifferentialHomologyEquivUnblockedHomology :
    (G.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
        G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero ≃ₗ[A]
      G.unblockedHomology 𝔽 :=
  ((ι).homologyEquiv (G.unblockedDifferential_comp_self_eq_zero 𝔽)
      G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero
      G.aevalFullDifferential_sumElim_X_zero_comp_domLCongr.symm).symm.trans
    (G.unblockedHomologyIso 𝔽).symm.toLinearEquiv

/-- The chain of grid states of a cycle of the full differential with `X = 0` is a cycle of the
unblocked grid differential. -/
theorem domLCongr_symm_mem_ker_unblockedDifferential
    {z : G.heegaardRegionSystem.Generator →₀ A}
    (hz : z ∈ LinearMap.ker (G.heegaardRegionSystem.aevalFullDifferential 1 g₀)) :
    (ι).symm z ∈ LinearMap.ker (G.unblockedDifferential 𝔽) :=
  LinearMap.map_mem_ker_of_comp_eq _ G.domLCongr_symm_comp_aevalFullDifferential_sumElim_X_zero hz

/-- The inverse identification sends the class in `GH⁻` of a cycle `z` of `∂⁻` to the class of
its chain of generators. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass
    (z : LinearMap.ker (G.unblockedDifferential 𝔽)) :
    G.aevalFullDifferentialHomologyEquivUnblockedHomology.symm (G.unblockedHomologyClass 𝔽 z) =
      Submodule.Quotient.mk ⟨ι z, LinearMap.map_mem_ker_of_comp_eq _
        G.aevalFullDifferential_sumElim_X_zero_comp_domLCongr.symm z.property⟩ := by
  simp only [aevalFullDifferentialHomologyEquivUnblockedHomology, LinearEquiv.symm_trans_apply,
    ← Iso.toLinearEquiv_symm, LinearEquiv.symm_symm]
  rw [Iso.toLinearEquiv_apply, unblockedHomologyIso_hom_unblockedHomologyClass]
  simp

/-- The identification of the homology with `X = 0` with `GH⁻` sends the class of a cycle `z` to
the class of its chain of grid states. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivUnblockedHomology_mk
    (z : LinearMap.ker (G.heegaardRegionSystem.aevalFullDifferential 1 g₀)) :
    G.aevalFullDifferentialHomologyEquivUnblockedHomology (Submodule.Quotient.mk z) =
      G.unblockedHomologyClass 𝔽
        ⟨(ι).symm z, G.domLCongr_symm_mem_ker_unblockedDifferential z.property⟩ := by
  rw [← LinearEquiv.eq_symm_apply,
    aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass]
  simp only [LinearEquiv.apply_symm_apply]

/-- **Variables of the same link component act identically on the homology with `X = 0`.** On the
homology of the full differential of the Heegaard diagram of a grid diagram with `X = 0`, the
variables of two `O`-markings whose columns lie on the same component of the link act identically.
-/
theorem X_smul_aevalFullDifferentialHomology_eq_of_sameCycle {c c' : Fin n}
    (h : G.componentPerm.SameCycle c c')
    (x : (G.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero) :
    (MvPolynomial.X c : A) • x = (MvPolynomial.X c' : A) • x := by
  apply G.aevalFullDifferentialHomologyEquivUnblockedHomology.injective
  rw [map_smul, map_smul]
  exact X_smul_unblockedHomology_eq_of_sameCycle h _

end GridDiagram

namespace OddComponentGridDiagram

open GridDiagram

variable {n : ℕ} [NeZero n] (G : OddComponentGridDiagram n)

local notation "𝔽" => ZMod 2

local notation "A" => MvPolynomial (Fin n) (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over `𝔽₂[V]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G.val)

/-- The values of the variables of the markings for the associated graded differential: `V_c` at
the `O`-marking of column `c`, and `0` at every `X`-marking. -/
local notation "g₀" => (Sum.elim MvPolynomial.X 0 : Fin n ⊕ Fin n → A)

/-! ### The bigrading of the chain group -/

/-- The **`(O-Maslov, Alexander)` bigrading of the chain group** `𝔽₂[V₀, …, V_{n-1}]⟨generators⟩`
of the Heegaard diagram of a grid diagram with an odd number of components: the chain `V^e · x` of
the generator of a grid state `x` lies in bidegree `(M_O(x) - 2 |e|, A(x) - |e|)`
(`TauCeti.OddComponentGridDiagram.monomialBidegree`). The pieces are vector spaces over `𝔽₂`,
not modules over the polynomial ring, since each variable moves the bidegree by `(-2, -1)`. -/
noncomputable def minusChainGrading :
    InternalGrading 𝔽 (G.val.heegaardRegionSystem.Generator →₀ A) (ℤ × ℤ) :=
  (G.bigradedChainMinusGrading 𝔽).map ((ι).restrictScalars 𝔽)

/-- A chain of generators has bidegree `p` exactly when every monomial `V^e` of its coefficient at
each generator `g` gives the chain `V^e · g` the bidegree `p`. -/
@[simp]
theorem mem_minusChainGrading_piece_iff {p : ℤ × ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} :
    c ∈ G.minusChainGrading.piece p ↔
      ∀ g, ∀ e ∈ (c g).support,
        G.monomialBidegree (G.val.gridStateEquivGenerator.symm g) e = p := by
  rw [minusChainGrading, InternalGrading.mem_map_piece_iff, bigradedChainMinusGrading_piece,
    mem_bigradedChainMinusPiece]
  simp only [LinearEquiv.restrictScalars_symm_apply, Finsupp.domLCongr_symm,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_symm]
  refine G.val.gridStateEquivGenerator.forall_congr_left.trans ?_
  simp only [Equiv.apply_symm_apply]

/-- The chain of generators of a chain of grid states has bidegree `p` exactly when the chain of
grid states is homogeneous of bidegree `p` for the bigrading of `GC⁻`. -/
theorem domLCongr_mem_minusChainGrading_piece_iff {p : ℤ × ℤ} {c : GridChainMinus 𝔽 n} :
    ι c ∈ G.minusChainGrading.piece p ↔ c ∈ G.bigradedChainMinusPiece 𝔽 p := by
  rw [minusChainGrading, ← bigradedChainMinusGrading_piece]
  exact InternalGrading.apply_mem_map_piece_iff _ ((ι).restrictScalars 𝔽) p c

/-- The chain `a V^e · g` of a generator `g` has bidegree `(M_O(x) - 2 |e|, A(x) - |e|)`, for `x`
the grid state of `g`. -/
theorem single_monomial_mem_minusChainGrading_piece (g : G.val.heegaardRegionSystem.Generator)
    (e : Fin n →₀ ℕ) (a : 𝔽) :
    Finsupp.single g (MvPolynomial.monomial e a) ∈
      G.minusChainGrading.piece
        (G.monomialBidegree (G.val.gridStateEquivGenerator.symm g) e) := by
  obtain ⟨x, rfl⟩ := G.val.gridStateEquivGenerator.surjective g
  have h := G.single_monomial_mem_bigradedChainMinusPiece 𝔽 x e a
  rw [← G.domLCongr_mem_minusChainGrading_piece_iff] at h
  simpa [Finsupp.domLCongr_apply, Finsupp.domCongr_apply] using h

/-- **The variables have bidegree `(-2, -1)`** on the chain group of the Heegaard diagram of a
grid diagram: multiplying a chain of bidegree `p` by the variable `V_c` of an `O`-marking lowers
its `O`-Maslov grading by two and its Alexander grading by one. -/
theorem X_smul_mem_minusChainGrading_piece (i : Fin n) {p : ℤ × ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} (hc : c ∈ G.minusChainGrading.piece p) :
    (MvPolynomial.X i : A) • c ∈ G.minusChainGrading.piece (p - (2, 1)) := by
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [G.domLCongr_mem_minusChainGrading_piece_iff] at hc
  rw [← map_smul, G.domLCongr_mem_minusChainGrading_piece_iff]
  exact G.X_smul_mem_bigradedChainMinusPiece i hc

/-- **The `O`-Maslov component of the bigrading is the Maslov grading of the Heegaard diagram.**
Forgetting the Alexander grading, the bigrading of the chain group is the grading of the full
complex of the Heegaard diagram pointed at its `O`-markings
(`TauCeti.HeegaardRegionSystem.fullGradedPiece`), in which `V^e · g` has degree
`gr(g) - 2 |e|`, for the Maslov grading `gr = M_O` of that diagram
(`TauCeti.GridDiagram.isMaslovGrading_maslovO`). -/
theorem coarsenGrading_minusChainGrading_fst (q : ℤ) :
    coarsenGrading G.minusChainGrading.piece Prod.fst q =
      (G.val.heegaardRegionSystem.withBasepoints fun c =>
          G.val.heegaardRegionSystem.basepoint (Sum.inl c)).fullGradedPiece
        (fun g => G.val.maslovO (G.val.gridStateEquivGenerator.symm g)) q := by
  apply le_antisymm
  · refine coarsenGrading_le_iff.2 fun p hp c hc => ?_
    rw [mem_minusChainGrading_piece_iff] at hc
    rw [HeegaardRegionSystem.mem_fullGradedPiece_iff]
    intro g e he
    have h := congrArg Prod.fst (hc g e (MvPolynomial.mem_support_iff.2 he))
    rw [monomialBidegree_fst, hp] at h
    rw [maslovO_eq_intCast, ← h]
    push_cast
    ring
  · intro c hc
    rw [HeegaardRegionSystem.mem_fullGradedPiece_iff] at hc
    rw [← Finsupp.sum_single c]
    refine Submodule.finsuppSum_mem _ _ _ _ fun g _ => ?_
    rw [(c g).as_sum, Finsupp.single_finsetSum]
    refine Submodule.sum_mem _ fun e he => ?_
    have hq : (G.monomialBidegree (G.val.gridStateEquivGenerator.symm g) e).1 = q := by
      have h := hc g e (MvPolynomial.mem_support_iff.1 he)
      rw [maslovO_eq_intCast] at h
      rw [monomialBidegree_fst]
      exact_mod_cast h
    exact hq ▸ mem_coarsenGrading_of_mem Prod.fst
      (G.single_monomial_mem_minusChainGrading_piece g e _)

/-- **The full differential with `X = 0` has bidegree `(-1, 0)`.** For the `(O-Maslov, Alexander)`
bigrading of the chain group, the minus differential of the Heegaard diagram of a grid diagram
lowers the `O`-Maslov grading by one and preserves the Alexander grading: under the identification
with grid states it is the unblocked grid differential `∂⁻`. -/
theorem isHomogeneous_aevalFullDifferential :
    (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).IsHomogeneous
      G.minusChainGrading.piece G.minusChainGrading.piece (-1, 0) := by
  refine LinearMap.isHomogeneous_def.2 fun p c hc => ?_
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [G.domLCongr_mem_minusChainGrading_piece_iff] at hc
  have hd := LinearMap.congr_fun G.val.aevalFullDifferential_sumElim_X_zero_comp_domLCongr c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hd
  rw [hd, G.domLCongr_mem_minusChainGrading_piece_iff]
  have h := G.unblockedDifferential_mem_bigradedChainMinusPiece hc
  rwa [sub_eq_add_neg, Prod.neg_mk, neg_zero] at h

/-! ### The bigrading of the homology -/

/-- The **bigrading of the homology with `X = 0`** of the Heegaard diagram of a grid diagram with
an odd number of components, by the `O`-Maslov and Alexander gradings: the piece of bidegree `p`
consists of the classes of cycles of bidegree `p`. -/
noncomputable def minusHomologyGrading :
    InternalGrading 𝔽
      ((G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
        G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero)
      (ℤ × ℤ) :=
  G.minusChainGrading.homology G.isHomogeneous_aevalFullDifferential
    G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero

/-- A class of the homology with `X = 0` has bidegree `p` exactly when it is the class of a cycle
of bidegree `p`. -/
theorem mem_minusHomologyGrading_piece_iff {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero} :
    y ∈ G.minusHomologyGrading.piece p ↔
      ∃ z : LinearMap.ker (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀),
        (z : G.val.heegaardRegionSystem.Generator →₀ A) ∈ G.minusChainGrading.piece p ∧
          (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homologyπ
            G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero z = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- **The variables act on the homology with `X = 0` in bidegree `(-2, -1)`.** -/
theorem X_smul_mem_minusHomologyGrading_piece (i : Fin n) {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero}
    (hy : y ∈ G.minusHomologyGrading.piece p) :
    (MvPolynomial.X i : A) • y ∈ G.minusHomologyGrading.piece (p - (2, 1)) := by
  rw [sub_eq_add_neg]
  refine G.minusChainGrading.smul_mem_homology_piece G.isHomogeneous_aevalFullDifferential
    G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero (fun q c hc => ?_) hy
  rw [← sub_eq_add_neg]
  exact G.X_smul_mem_minusChainGrading_piece i hc

/-- A class of the homology with `X = 0` has bidegree `p` exactly when its image in `GH⁻` has
bidegree `p`. -/
theorem aevalFullDifferentialHomologyEquivUnblockedHomology_mem_bigradedUnblockedHomologyPiece_iff
    {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero} :
    G.val.aevalFullDifferentialHomologyEquivUnblockedHomology y ∈
        G.bigradedUnblockedHomologyPiece 𝔽 p ↔
      y ∈ G.minusHomologyGrading.piece p := by
  rw [mem_bigradedUnblockedHomologyPiece_iff, mem_minusHomologyGrading_piece_iff]
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨⟨ι z, LinearMap.map_mem_ker_of_comp_eq _
        G.val.aevalFullDifferential_sumElim_X_zero_comp_domLCongr.symm z.property⟩,
      (G.domLCongr_mem_minusChainGrading_piece_iff).2 hz, ?_⟩
    rw [LinearMap.homologyπ_apply,
      ← aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass, hzy,
      LinearEquiv.symm_apply_apply]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨_, G.val.domLCongr_symm_mem_ker_unblockedDifferential z.property⟩, ?_,
      by rw [LinearMap.homologyπ_apply, aevalFullDifferentialHomologyEquivUnblockedHomology_mk]⟩
    rw [← G.domLCongr_mem_minusChainGrading_piece_iff, LinearEquiv.apply_symm_apply]
    exact hz

/-- **The identification of the homology with `X = 0` with `GH⁻` respects the bigradings.**
Transported along `TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`, the
`(O-Maslov, Alexander)` bigrading of the homology of the full differential with `X = 0` of the
Heegaard diagram of a grid diagram is the bigrading of the unblocked grid homology `GH⁻`. -/
theorem map_minusHomologyGrading :
    G.minusHomologyGrading.map
        (G.val.aevalFullDifferentialHomologyEquivUnblockedHomology.restrictScalars 𝔽) =
      G.bigradedUnblockedHomologyGrading 𝔽 :=
  InternalGrading.ext fun p => Submodule.ext fun y => by
    rw [InternalGrading.mem_map_piece_iff, bigradedUnblockedHomologyGrading_piece,
      LinearEquiv.restrictScalars_symm_apply,
      ← aevalFullDifferentialHomologyEquivUnblockedHomology_mem_bigradedUnblockedHomologyPiece_iff,
      LinearEquiv.apply_symm_apply]

/-- Each bigraded piece of the homology with `X = 0` is finite-dimensional over `𝔽₂`, as the
corresponding piece of `GH⁻` is. -/
instance finite_minusHomologyGrading_piece (p : ℤ × ℤ) :
    Module.Finite 𝔽 (G.minusHomologyGrading.piece p) :=
  have e := (Submodule.equivMapOfInjective _
    (G.val.aevalFullDifferentialHomologyEquivUnblockedHomology.restrictScalars 𝔽).injective
    (G.minusHomologyGrading.piece p)).trans (LinearEquiv.ofEq _ _ (by
      rw [← InternalGrading.map_piece, map_minusHomologyGrading,
        bigradedUnblockedHomologyGrading_piece]))
  Module.Finite.equiv e.symm

/-- **The bigraded dimensions of the homology with `X = 0`.** The piece of bidegree `p` of the
homology of the full differential with `X = 0` of the Heegaard diagram of a grid diagram has the
dimension of the piece of bidegree `p` of `GH⁻`. -/
theorem finrank_minusHomologyGrading_piece (p : ℤ × ℤ) :
    Module.finrank 𝔽 (G.minusHomologyGrading.piece p) =
      Module.finrank 𝔽 (G.bigradedUnblockedHomologyPiece 𝔽 p) := by
  rw [← bigradedUnblockedHomologyGrading_piece, ← map_minusHomologyGrading,
    InternalGrading.map_piece, LinearEquiv.finrank_map_eq]

end OddComponentGridDiagram

namespace GridDiagram.IsKnot

variable {n m : ℕ} [NeZero n] [NeZero m] {G : GridDiagram n} {G' : GridDiagram m}

/-- **The bigraded homology with `X = 0` of a knot grid is a knot invariant.** If two knot grid
diagrams are related by grid moves, the homologies with `X = 0` of their Heegaard diagrams have
the same dimension in every `(O-Maslov, Alexander)` bidegree. Unlike the hat homology, which gains
a factor `V` with each extra pair of basepoints, the homology with one variable for each
`O`-marking has no stabilization factor, in accordance with its identification with `HFK⁻` by
Manolescu–Ozsváth–Sarkar. -/
theorem finrank_minusHomologyGrading_piece_eq_of_movesTo (hG : G.IsKnot) (hG' : G'.IsKnot)
    (h : G.MovesTo G') (p : ℤ × ℤ) :
    Module.finrank (ZMod 2) (hG.toOddComponentGridDiagram.minusHomologyGrading.piece p) =
      Module.finrank (ZMod 2) (hG'.toOddComponentGridDiagram.minusHomologyGrading.piece p) := by
  rw [OddComponentGridDiagram.finrank_minusHomologyGrading_piece,
    OddComponentGridDiagram.finrank_minusHomologyGrading_piece,
    ← hG.bigradedUnblockedHomologyGrading_piece, ← hG'.bigradedUnblockedHomologyGrading_piece]
  exact hG.finrank_bigradedUnblockedHomologyGrading_piece_eq_of_movesTo (ZMod 2) hG' h p

/-- **The bigraded homology with `X = 0` computes the bigraded `GH⁻` invariant of the knot.** For a
knot grid diagram presenting the grid knot `L`, the homology with `X = 0` of its Heegaard diagram
has, in each `(O-Maslov, Alexander)` bidegree, the dimension
`TauCeti.GridLink.IsKnot.bigradedUnblockedHomologyPieceFinrank` of `L`. -/
theorem finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank
    {L : GridLink} (hL : L.IsKnot) (hG : G.IsKnot) (h : G.toGridLink = L) (p : ℤ × ℤ) :
    Module.finrank (ZMod 2) (hG.toOddComponentGridDiagram.minusHomologyGrading.piece p) =
      hL.bigradedUnblockedHomologyPieceFinrank (ZMod 2) p := by
  rw [OddComponentGridDiagram.finrank_minusHomologyGrading_piece,
    ← hG.bigradedUnblockedHomologyGrading_piece,
    hL.bigradedUnblockedHomologyPieceFinrank_eq_of_toGridLink_eq (ZMod 2) hG h]

/-- For a grid diagram of the unknot, the homology with `X = 0` of its Heegaard diagram is
one-dimensional in bidegree `(0, 0)`. -/
theorem finrank_minusHomologyGrading_piece_zero_of_toGridLink_eq_unknot (hG : G.IsKnot)
    (h : G.toGridLink = GridLink.unknot) :
    Module.finrank (ZMod 2) (hG.toOddComponentGridDiagram.minusHomologyGrading.piece (0, 0)) =
      1 := by
  rw [finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank
    GridLink.isKnot_unknot hG h, GridLink.bigradedUnblockedHomologyPieceFinrank_unknot_zero]

/-- For a grid diagram of the unknot, the homology with `X = 0` of its Heegaard diagram vanishes
outside the bidegrees `(2 a, a)` with `a ≤ 0` and `(2 a + 1, a)` with `a < 0`, the monomial cones of
the two grid states of the `2 × 2` unknot grid. -/
theorem finrank_minusHomologyGrading_piece_eq_zero_of_toGridLink_eq_unknot (hG : G.IsKnot)
    (h : G.toGridLink = GridLink.unknot) {p : ℤ × ℤ}
    (hp : ¬ ((p.snd ≤ 0 ∧ p.fst = 2 * p.snd) ∨ (p.snd < 0 ∧ p.fst = 2 * p.snd + 1))) :
    Module.finrank (ZMod 2) (hG.toOddComponentGridDiagram.minusHomologyGrading.piece p) = 0 := by
  rw [finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank
    GridLink.isKnot_unknot hG h,
    GridLink.bigradedUnblockedHomologyPieceFinrank_unknot_eq_zero (ZMod 2) hp]

/-- **Nonvanishing along the diagonal `(-2 k, -k)` for the unknot.** For a grid diagram of the
unknot, the homology with `X = 0` of its Heegaard diagram is nonzero in every bidegree
`(-2 k, -k)`. -/
theorem finrank_minusHomologyGrading_piece_pos_of_toGridLink_eq_unknot (hG : G.IsKnot)
    (h : G.toGridLink = GridLink.unknot) (k : ℕ) :
    0 < Module.finrank (ZMod 2)
      (hG.toOddComponentGridDiagram.minusHomologyGrading.piece (-2 * (k : ℤ), -(k : ℤ))) := by
  rw [finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank
    GridLink.isKnot_unknot hG h]
  exact GridLink.bigradedUnblockedHomologyPieceFinrank_unknot_neg_two_mul_neg_pos (ZMod 2) k

end GridDiagram.IsKnot

end TauCeti
