/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Filtered.Alexander
public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Basic
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Homology

/-!
# Gradings and filtrations of the minus complex of the Heegaard diagram of a grid diagram

Let `G` be an `n × n` grid diagram with an odd number of components, in particular a knot, and `H`
its multi-pointed genus-one Heegaard diagram (`TauCeti.GridDiagram.heegaardRegionSystem`), with the
`O`-markings as `w`-basepoints and the `X`-markings as `z`-basepoints. Its chain module over
`𝔽₂[V₀, …, V_{n-1}]` is free on the generators, which are the grid states. Specializing the variable
of each `X`-marking to `0` or to `1` in the full differential gives the unblocked grid differential
`∂⁻` and the filtered grid differential (`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential`),
and the homology of the first is `GH⁻(G)` (`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Homology`).
This file attaches the `(O-Maslov, Alexander)` gradings to these identifications.

* **The bigrading.** The monomial `V^e · x`, for a grid state `x` read as a generator, has bidegree
  `(M_O(x) - 2|e|, A(x) - |e|)` (`TauCeti.OddComponentGridDiagram.minusChainGrading`), so each
  variable has bidegree `(-2, -1)`. By `TauCeti.LowDimTopology.Heegaard.Grid.Grading`, `M_O` and
  `A` are the Maslov grading of `H` for the `w`-basepoints and its Alexander grading. The full
  differential with `X = 0` has bidegree `(-1, 0)`
  (`TauCeti.OddComponentGridDiagram.isHomogeneous_aevalFullDifferential_minusChainGrading`), and the
  induced bigrading of its homology (`TauCeti.OddComponentGridDiagram.minusHomologyGrading`) is
  carried to the bigrading of `GH⁻(G)` by the identification of the two homologies
  (`TauCeti.OddComponentGridDiagram.map_minusHomologyGrading`). So the bigraded pieces of the
  homology of `H` are the bigraded pieces of `GH⁻(G)`, with the same finite dimensions
  (`TauCeti.OddComponentGridDiagram.finrank_minusHomologyGrading_piece`).
* **The Alexander filtration.** The level `F_a`
  (`TauCeti.OddComponentGridDiagram.minusChainAlexanderFiltration`) consists of the chains all of
  whose monomials `V^e · x` have Alexander grading `A(x) - |e| ≤ a`, a submodule over
  `𝔽₂[V₀, …, V_{n-1}]`. The full differential with `X = 1`, which counts domains through the
  `X`-markings, maps `F_a` into itself, and differs there from the differential with `X = 0` by a
  chain of `F_{a-1}`
  (`aevalFullDifferential_sub_aevalFullDifferential_mem_minusChainAlexanderFiltration`, in the
  same namespace): the associated graded complex of the filtered complex of `H` is its complex
  with `X = 0`.

Both are the gradings of the grid complexes of Ozsváth, Stipsicz and Szabó transported along the
identification of grid states with generators, and the comparison is combinatorial: that each empty
rectangle carries exactly one holomorphic disk modulo translation is analytic and is not formalized
here.

## Main definitions

* `TauCeti.OddComponentGridDiagram.minusChainGrading`: the `(O-Maslov, Alexander)` bigrading of
  the chain module of `H` over `𝔽₂`.
* `TauCeti.OddComponentGridDiagram.minusHomologyGrading`: the induced bigrading of the homology of
  the full differential with `X = 0`.
* `TauCeti.OddComponentGridDiagram.minusChainAlexanderFiltration`: the Alexander filtration of the
  chain module of `H`.

## Main results

* `TauCeti.OddComponentGridDiagram.isHomogeneous_aevalFullDifferential_minusChainGrading`: the full
  differential with `X = 0` has bidegree `(-1, 0)`.
* `TauCeti.OddComponentGridDiagram.monomial_smul_mem_minusChainGrading_piece` and
  `TauCeti.OddComponentGridDiagram.monomial_smul_mem_minusHomologyGrading_piece`: a monomial of
  degree `d` lowers the bidegree of chains and of homology classes by `(2d, d)`.
* `TauCeti.OddComponentGridDiagram.map_minusHomologyGrading`: the identification of the homology
  with `X = 0` with `GH⁻(G)` respects the bigradings.
* `TauCeti.OddComponentGridDiagram.X_smul_mem_minusChainAlexanderFiltration`: each variable lowers
  the filtration level by one.
* `TauCeti.OddComponentGridDiagram.minusChainGrading_piece_le_minusChainAlexanderFiltration`: a
  chain of bidegree `(m, a)` lies in the level `F_a`.
* `TauCeti.OddComponentGridDiagram.aevalFullDifferential_mem_minusChainAlexanderFiltration`: the
  full differential with `X = 1` respects the Alexander filtration.
* `aevalFullDifferential_sub_aevalFullDifferential_mem_minusChainAlexanderFiltration`, in the
  namespace `TauCeti.OddComponentGridDiagram`: its associated graded differential is the full
  differential with `X = 0`.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2,
  where the knot Floer complex of the Heegaard diagram of a grid diagram, with its Maslov and
  Alexander gradings and its Alexander filtration, is identified with the grid complex.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys
  and Monographs **208**, AMS, 2015, §4.6 for the bigrading of `GH⁻` and Chapter 13 for the
  Alexander filtration of the filtered grid complex.
-/

public section

open Module MvPolynomial

namespace TauCeti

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

/-- The values of the variables of the markings for the filtered differential: `V_c` at the
`O`-marking of column `c`, and `1` at every `X`-marking. -/
local notation "g₁" => (Sum.elim MvPolynomial.X 1 : Fin n ⊕ Fin n → A)

/-! ### The bigrading of the chain module -/

/-- The **`(O-Maslov, Alexander)` bigrading of the chain module** of the Heegaard diagram of a grid
diagram with an odd number of components, over `𝔽₂[V₀, …, V_{n-1}]`: the monomial `V^e · x` at the
generator of a grid state `x` lies in bidegree `(M_O(x) - 2|e|, A(x) - |e|)`, its bidegree in the
unblocked grid complex. The variables move the bidegree, so the pieces are vector spaces over `𝔽₂`
and not modules over the polynomial ring. -/
noncomputable def minusChainGrading :
    InternalGrading 𝔽 (G.val.heegaardRegionSystem.Generator →₀ A) (ℤ × ℤ) :=
  (G.bigradedChainMinusGrading 𝔽).map ((ι).restrictScalars 𝔽)

/-- A chain of generators has bidegree `p` exactly when every monomial `V^e · x` occurring in it
has bidegree `p`. -/
@[simp]
theorem mem_minusChainGrading_piece_iff {p : ℤ × ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} :
    c ∈ G.minusChainGrading.piece p ↔
      ∀ x : GridState n, ∀ e ∈ (c (G.val.gridStateEquivGenerator x)).support,
        G.monomialBidegree x e = p := by
  rw [minusChainGrading, InternalGrading.mem_map_piece_iff, bigradedChainMinusGrading_piece,
    mem_bigradedChainMinusPiece]
  simp only [LinearEquiv.restrictScalars_symm_apply, Finsupp.domLCongr_symm,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_symm]

/-- The chain of generators of a chain of grid states has bidegree `p` exactly when the chain of
grid states has bidegree `p` in the unblocked grid complex. -/
theorem domLCongr_mem_minusChainGrading_piece_iff {p : ℤ × ℤ} {c : GridChainMinus 𝔽 n} :
    ι c ∈ G.minusChainGrading.piece p ↔ c ∈ G.bigradedChainMinusPiece 𝔽 p := by
  rw [minusChainGrading, ← bigradedChainMinusGrading_piece]
  exact InternalGrading.apply_mem_map_piece_iff _ ((ι).restrictScalars 𝔽) p c

/-- **The full differential with `X = 0` has bidegree `(-1, 0)`.** For the `(O-Maslov, Alexander)`
bigrading of the chain module, the full differential of the Heegaard diagram of a grid diagram with
the variables of the `X`-markings set to `0` lowers the `O`-Maslov grading by one and preserves the
Alexander grading. -/
theorem isHomogeneous_aevalFullDifferential_minusChainGrading :
    (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).IsHomogeneous
      G.minusChainGrading.piece G.minusChainGrading.piece (-(1, 0)) := by
  refine LinearMap.isHomogeneous_def.2 fun p c hc => ?_
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [domLCongr_mem_minusChainGrading_piece_iff] at hc
  rw [G.val.aevalFullDifferential_sumElim_X_zero_domLCongr,
    domLCongr_mem_minusChainGrading_piece_iff, ← sub_eq_add_neg]
  exact G.unblockedDifferential_mem_bigradedChainMinusPiece hc

/-- **A monomial of degree `d` has bidegree `(-2d, -d)`**: multiplying a chain of bidegree `p` by
a monomial of total degree `d` gives a chain of bidegree `p - (2d, d)`. -/
theorem monomial_smul_mem_minusChainGrading_piece (d : Fin n →₀ ℕ) (a : 𝔽) {p : ℤ × ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} (hc : c ∈ G.minusChainGrading.piece p) :
    (monomial d a : A) • c ∈
      G.minusChainGrading.piece (p - (2 * (d.degree : ℤ), (d.degree : ℤ))) := by
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [domLCongr_mem_minusChainGrading_piece_iff] at hc
  rw [← map_smul, domLCongr_mem_minusChainGrading_piece_iff]
  exact G.monomial_smul_mem_bigradedChainMinusPiece d a hc

/-! ### The bigrading of the homology with `X = 0` -/

/-- The **bigrading of the homology** of the full differential with `X = 0` of the Heegaard diagram
of a grid diagram with an odd number of components: the piece of bidegree `p` consists of the
classes of cycles of bidegree `p`. -/
noncomputable def minusHomologyGrading :
    InternalGrading 𝔽
      ((G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
        G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero) (ℤ × ℤ) :=
  G.minusChainGrading.homology G.isHomogeneous_aevalFullDifferential_minusChainGrading
    G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero

/-- A homology class has bidegree `p` exactly when it is the class of a cycle of bidegree `p`. -/
theorem mem_minusHomologyGrading_piece_iff {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero} :
    y ∈ G.minusHomologyGrading.piece p ↔
      ∃ z : LinearMap.ker (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀),
        (z : G.val.heegaardRegionSystem.Generator →₀ A) ∈ G.minusChainGrading.piece p ∧
          (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homologyπ
            G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero z = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- Multiplying a homology class of bidegree `p` by a monomial of total degree `d` gives a class
of bidegree `p - (2d, d)`. -/
theorem monomial_smul_mem_minusHomologyGrading_piece (d : Fin n →₀ ℕ) (a : 𝔽) {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero}
    (hy : y ∈ G.minusHomologyGrading.piece p) :
    (monomial d a : A) • y ∈
      G.minusHomologyGrading.piece (p - (2 * (d.degree : ℤ), (d.degree : ℤ))) := by
  rw [sub_eq_add_neg]
  refine G.minusChainGrading.smul_mem_homology_piece
    G.isHomogeneous_aevalFullDifferential_minusChainGrading
    G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero (fun q c hc => ?_) hy
  rw [← sub_eq_add_neg]
  exact G.monomial_smul_mem_minusChainGrading_piece d a hc

/-- A homology class with `X = 0` has bidegree `p` exactly when its image in `GH⁻` has bidegree
`p`. -/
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
Heegaard diagram of a grid diagram is the bigrading of the unblocked grid homology. -/
theorem map_minusHomologyGrading :
    G.minusHomologyGrading.map
        (G.val.aevalFullDifferentialHomologyEquivUnblockedHomology.restrictScalars 𝔽) =
      G.bigradedUnblockedHomologyGrading 𝔽 :=
  InternalGrading.ext fun p => Submodule.ext fun y => by
    rw [InternalGrading.mem_map_piece_iff, bigradedUnblockedHomologyGrading_piece,
      ← aevalFullDifferentialHomologyEquivUnblockedHomology_mem_bigradedUnblockedHomologyPiece_iff,
      LinearEquiv.restrictScalars_symm_apply, LinearEquiv.apply_symm_apply]

/-- **The bigraded dimensions of the homology with `X = 0`.** The piece of bidegree `p` of the
homology of the full differential with `X = 0` of the Heegaard diagram of a grid diagram has the
dimension of the piece of bidegree `p` of `GH⁻`. -/
theorem finrank_minusHomologyGrading_piece (p : ℤ × ℤ) :
    finrank 𝔽 (G.minusHomologyGrading.piece p) =
      finrank 𝔽 (G.bigradedUnblockedHomologyPiece 𝔽 p) := by
  rw [← bigradedUnblockedHomologyGrading_piece, ← map_minusHomologyGrading,
    InternalGrading.map_piece, LinearEquiv.finrank_map_eq]

/-! ### The Alexander filtration -/

/-- The level `F_a` of the **Alexander filtration** of the chain module of the Heegaard diagram of
a grid diagram with an odd number of components: the chains all of whose monomials `V^e · x` at the
generators of grid states `x` have Alexander grading `A(x) - |e| ≤ a`. Each variable lowers the
Alexander grading, so this is a submodule over `𝔽₂[V₀, …, V_{n-1}]`. -/
noncomputable def minusChainAlexanderFiltration (a : ℤ) :
    Submodule A (G.val.heegaardRegionSystem.Generator →₀ A) :=
  (G.alexanderFiltration 𝔽 a).map (ι).toLinearMap

/-- A chain of generators lies in the level `F_a` exactly when every monomial `V^e · x` occurring
in it has Alexander grading `A(x) - |e| ≤ a`. -/
@[simp]
theorem mem_minusChainAlexanderFiltration_iff {a : ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} :
    c ∈ G.minusChainAlexanderFiltration a ↔
      ∀ x : GridState n, ∀ e ∈ (c (G.val.gridStateEquivGenerator x)).support,
        G.alexanderℤ x - (e.degree : ℤ) ≤ a := by
  rw [minusChainAlexanderFiltration, Submodule.mem_map_equiv, mem_alexanderFiltration]
  simp only [Finsupp.domLCongr_symm, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_symm]

/-- The chain of generators of a chain of grid states lies in the level `F_a` exactly when the
chain of grid states lies in the level `F_a` of the Alexander filtration of the grid complex. -/
theorem domLCongr_mem_minusChainAlexanderFiltration_iff {a : ℤ} {c : GridChainMinus 𝔽 n} :
    ι c ∈ G.minusChainAlexanderFiltration a ↔ c ∈ G.alexanderFiltration 𝔽 a := by
  rw [minusChainAlexanderFiltration, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

/-- The levels of the Alexander filtration increase with the Alexander grading. -/
theorem minusChainAlexanderFiltration_mono : Monotone G.minusChainAlexanderFiltration :=
  fun _ _ hab => Submodule.map_mono (G.alexanderFiltration_mono 𝔽 hab)

/-- **The variable `V_i` has Alexander degree `-1`**: multiplying a chain in the level `F_a` by a
variable gives a chain in `F_{a-1}`. -/
theorem X_smul_mem_minusChainAlexanderFiltration (i : Fin n) {a : ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} (hc : c ∈ G.minusChainAlexanderFiltration a) :
    (X i : A) • c ∈ G.minusChainAlexanderFiltration (a - 1) := by
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [G.domLCongr_mem_minusChainAlexanderFiltration_iff] at hc
  rw [← map_smul, G.domLCongr_mem_minusChainAlexanderFiltration_iff]
  exact G.X_smul_mem_alexanderFiltration 𝔽 i hc

/-- A chain of bidegree `p` lies in the level `F_{p.2}` of the Alexander filtration: its
monomials have Alexander grading exactly `p.2`. -/
theorem minusChainGrading_piece_le_minusChainAlexanderFiltration (p : ℤ × ℤ) :
    G.minusChainGrading.piece p ≤ (G.minusChainAlexanderFiltration p.2).restrictScalars 𝔽 := by
  intro c hc
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [domLCongr_mem_minusChainGrading_piece_iff] at hc
  rw [Submodule.restrictScalars_mem, domLCongr_mem_minusChainAlexanderFiltration_iff]
  exact G.alexanderChainMinusPiece_le_alexanderFiltration 𝔽 p.2
    (G.bigradedChainMinusPiece_le_alexanderChainMinusPiece 𝔽 p.1 p.2 hc)

/-- The Alexander filtration is exhaustive: every chain lies in some level. -/
theorem iSup_minusChainAlexanderFiltration_eq_top :
    ⨆ a, G.minusChainAlexanderFiltration a = ⊤ := by
  simp only [minusChainAlexanderFiltration]
  rw [← Submodule.map_iSup,
    G.iSup_alexanderFiltration_eq_top 𝔽, Submodule.map_top, LinearEquiv.range]

/-- The Alexander filtration is separated: only the zero chain lies in every level. -/
theorem iInf_minusChainAlexanderFiltration_eq_bot :
    ⨅ a, G.minusChainAlexanderFiltration a = ⊥ := by
  simp only [minusChainAlexanderFiltration]
  rw [← Submodule.map_iInf _ (ι).injective,
    G.iInf_alexanderFiltration_eq_bot 𝔽, Submodule.map_bot]

/-- **The full differential with `X = 1` respects the Alexander filtration**: the full differential
of the Heegaard diagram of a grid diagram, with the variables of the `X`-markings set to `1`, maps
each level `F_a` into itself. -/
theorem aevalFullDifferential_mem_minusChainAlexanderFiltration {a : ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} (hc : c ∈ G.minusChainAlexanderFiltration a) :
    G.val.heegaardRegionSystem.aevalFullDifferential 1 g₁ c ∈
      G.minusChainAlexanderFiltration a := by
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [domLCongr_mem_minusChainAlexanderFiltration_iff] at hc
  rw [G.val.aevalFullDifferential_sumElim_X_one_domLCongr,
    domLCongr_mem_minusChainAlexanderFiltration_iff]
  exact G.filteredDifferential_mem_alexanderFiltration 𝔽 hc

/-- **The associated graded differential of the filtered complex is the differential with
`X = 0`**: on the level `F_a`, the full differential of the Heegaard diagram of a grid diagram with
the variables of the `X`-markings set to `1` differs from the one with these variables set to `0`
by a chain in `F_{a-1}`. -/
theorem aevalFullDifferential_sub_aevalFullDifferential_mem_minusChainAlexanderFiltration {a : ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} (hc : c ∈ G.minusChainAlexanderFiltration a) :
    G.val.heegaardRegionSystem.aevalFullDifferential 1 g₁ c -
        G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀ c ∈
      G.minusChainAlexanderFiltration (a - 1) := by
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [domLCongr_mem_minusChainAlexanderFiltration_iff] at hc
  rw [G.val.aevalFullDifferential_sumElim_X_one_domLCongr,
    G.val.aevalFullDifferential_sumElim_X_zero_domLCongr, ← map_sub,
    domLCongr_mem_minusChainAlexanderFiltration_iff]
  exact G.filteredDifferential_sub_unblockedDifferential_mem_alexanderFiltration 𝔽 hc

end OddComponentGridDiagram

end TauCeti
