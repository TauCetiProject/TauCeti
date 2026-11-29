/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Chain
public import TauCeti.KnotTheory.Grid.Homology.Alexander
public import TauCeti.KnotTheory.Grid.Homology.Unblocked
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.Algebra.Module.GradedModule.Homology

/-!
# The bigrading of unblocked grid homology

The homogeneous cycles and their classes give an internal direct sum decomposition of `GH⁻`
by `(O-Maslov, Alexander)` degree. The differential has degree `(-1, 0)`, and each variable
has degree `(-2, -1)`. Homogeneous projection preserves both cycles and boundaries, so a class
has a homogeneous representative precisely when it belongs to the corresponding piece.

The cycle pieces are defined over commutative semirings, and their internal direct sum
decomposition is recorded over commutative rings via `isInternal_bigradedUnblockedCyclesPiece`.
The homology grading and its consequences require a commutative ring of characteristic two
(`[CommRing R] [CharP R 2]`).

These pieces are modules over the ground ring, not over the polynomial coefficient ring.
As for the chain bigrading, an odd number of link components ensures integral Alexander degrees.
The decomposition allows degree-preserving homology comparisons to be restricted to each
bidegree without choosing cycle representatives.

Forgetting the `O`-Maslov degree recovers the Alexander grading of `GH⁻`: it is the coarsening of
the bigrading along the Alexander degree (`coarsen_bigradedUnblockedHomologyGrading_snd`), so a
comparison preserving the bigrading also preserves the Alexander grading, the coarsened piece
family agrees with the Alexander pieces (`coarsenGrading_bigradedUnblockedHomologyPiece_snd`), and
each Alexander piece of `GH⁻` is the supremum of its Maslov subpieces
(`iSup_bigradedUnblockedHomologyPiece_eq_alexanderUnblockedHomologyGrading_piece`).

## References

Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Sections 4.3 and 4.6.
-/

public section

open MvPolynomial

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)

section Cycles

variable [CommSemiring R]

/-- The cycles of `GC⁻` homogeneous of bidegree `g`. -/
noncomputable def bigradedUnblockedCyclesPiece (g : ℤ × ℤ) :
    Submodule R (LinearMap.ker (G.val.unblockedDifferential R)) :=
  (G.bigradedChainMinusPiece R g).comap
    ((LinearMap.ker (G.val.unblockedDifferential R)).subtype.restrictScalars R)

/-- Homogeneity of a cycle is homogeneity of its underlying chain. -/
@[simp]
theorem mem_bigradedUnblockedCyclesPiece {g : ℤ × ℤ}
    {z : LinearMap.ker (G.val.unblockedDifferential R)} :
    z ∈ G.bigradedUnblockedCyclesPiece R g ↔
      (z : GridChainMinus R n) ∈ G.bigradedChainMinusPiece R g := Iff.rfl

end Cycles

variable [CommRing R]

/-- The degree-`g` piece of the kernel grading of `GC⁻` is `bigradedUnblockedCyclesPiece`. -/
@[simp]
theorem ker_bigradedChainMinusGrading_piece (g : ℤ × ℤ) :
    ((G.bigradedChainMinusGrading R).ker
      (G.isHomogeneous_unblockedDifferential_bigradedChainMinusGrading R)).piece g =
      G.bigradedUnblockedCyclesPiece R g := by
  ext z
  simp [bigradedChainMinusGrading_piece]

/-- The homogeneous cycle modules form an internal direct sum. -/
theorem isInternal_bigradedUnblockedCyclesPiece :
    DirectSum.IsInternal (G.bigradedUnblockedCyclesPiece R) := by
  have hpieces : ((G.bigradedChainMinusGrading R).ker
    (G.isHomogeneous_unblockedDifferential_bigradedChainMinusGrading R)).piece =
      G.bigradedUnblockedCyclesPiece R :=
    funext (G.ker_bigradedChainMinusGrading_piece R)
  rw [← hpieces]
  exact ((G.bigradedChainMinusGrading R).ker
    (G.isHomogeneous_unblockedDifferential_bigradedChainMinusGrading R)).isInternal

variable [CharP R 2]

/-- The internal `(O-Maslov, Alexander)` grading of unblocked grid homology. -/
@[expose]
noncomputable def bigradedUnblockedHomologyGrading :
    InternalGrading R (G.val.unblockedHomology R) (ℤ × ℤ) :=
  ((G.bigradedChainMinusGrading R).homology
    (G.isHomogeneous_unblockedDifferential_bigradedChainMinusGrading R)
    (G.val.unblockedDifferential_comp_self_eq_zero R)).map
      ((G.val.unblockedHomologyIso R).symm.toLinearEquiv.restrictScalars R)

/-- The bidegree-`g` piece of `GH⁻`: classes of cycles homogeneous of bidegree `g`. -/
@[expose]
noncomputable def bigradedUnblockedHomologyPiece (g : ℤ × ℤ) :
    Submodule R (G.val.unblockedHomology R) :=
  (G.bigradedUnblockedHomologyGrading R).piece g

/-- The pieces of the bundled homology grading are the homogeneous homology pieces. -/
@[simp]
theorem bigradedUnblockedHomologyGrading_piece (g : ℤ × ℤ) :
    (G.bigradedUnblockedHomologyGrading R).piece g = G.bigradedUnblockedHomologyPiece R g := by
  rw [bigradedUnblockedHomologyPiece]

/-- A class has bidegree `g` exactly when it has a cycle representative of that bidegree. -/
theorem mem_bigradedUnblockedHomologyPiece_iff {g : ℤ × ℤ} {y : G.val.unblockedHomology R} :
    y ∈ G.bigradedUnblockedHomologyPiece R g ↔
      ∃ z : LinearMap.ker (G.val.unblockedDifferential R),
        (z : GridChainMinus R n) ∈ G.bigradedChainMinusPiece R g ∧
          G.val.unblockedHomologyClass R z = y := by
  rw [bigradedUnblockedHomologyPiece, bigradedUnblockedHomologyGrading,
    InternalGrading.mem_map_piece_iff, InternalGrading.mem_homology_piece_iff]
  simp only [bigradedChainMinusGrading_piece]
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨z, hz, ?_⟩
    apply (ModuleCat.mono_iff_injective (G.val.unblockedHomologyIso R).hom).mp inferInstance
    rw [GridDiagram.unblockedHomologyIso_hom_unblockedHomologyClass]
    exact hzy
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (G.val.unblockedHomologyIso_hom_unblockedHomologyClass R z).symm⟩

/-- The class of a homogeneous cycle lies in the homology piece of the same bidegree. -/
theorem unblockedHomologyClass_mem_bigradedUnblockedHomologyPiece {g : ℤ × ℤ}
    {z : LinearMap.ker (G.val.unblockedDifferential R)}
    (hz : (z : GridChainMinus R n) ∈ G.bigradedChainMinusPiece R g) :
    G.val.unblockedHomologyClass R z ∈ G.bigradedUnblockedHomologyPiece R g :=
  (G.mem_bigradedUnblockedHomologyPiece_iff R).mpr ⟨z, hz, rfl⟩

/-- The bigraded homology pieces span `GH⁻`. -/
theorem iSup_bigradedUnblockedHomologyPiece_eq_top :
    ⨆ g, G.bigradedUnblockedHomologyPiece R g = ⊤ :=
  (G.bigradedUnblockedHomologyGrading R).isInternal.submodule_iSup_eq_top

/-- The bigraded homology pieces are independent: a homogeneous boundary can be detected in
its own bidegree. -/
theorem iSupIndep_bigradedUnblockedHomologyPiece :
    iSupIndep (G.bigradedUnblockedHomologyPiece R) :=
  (G.bigradedUnblockedHomologyGrading R).isInternal.submodule_iSupIndep

/-- `GH⁻` is the internal direct sum of its `(O-Maslov, Alexander)` pieces. -/
theorem isInternal_bigradedUnblockedHomologyPiece :
    DirectSum.IsInternal (G.bigradedUnblockedHomologyPiece R) :=
  (G.bigradedUnblockedHomologyGrading R).isInternal

/-- Multiplication by a monomial of total degree `d.degree` lowers homology bidegree by
`(2 * d.degree, d.degree)`. -/
theorem monomial_smul_mem_bigradedUnblockedHomologyPiece (d : Fin n →₀ ℕ) (a : R)
    {g : ℤ × ℤ} {y : G.val.unblockedHomology R}
    (hy : y ∈ G.bigradedUnblockedHomologyPiece R g) :
    (monomial d a : MvPolynomial (Fin n) R) • y ∈
      G.bigradedUnblockedHomologyPiece R (g - (2 * (d.degree : ℤ), (d.degree : ℤ))) := by
  rw [bigradedUnblockedHomologyPiece, bigradedUnblockedHomologyGrading,
    InternalGrading.mem_map_piece_iff] at hy ⊢
  -- Use the polynomial-linear quotient isomorphism to transport the monomial action.
  suffices h : (G.val.unblockedHomologyIso R).hom ((monomial d a) • y) ∈
      ((G.bigradedChainMinusGrading R).homology
        (G.isHomogeneous_unblockedDifferential_bigradedChainMinusGrading R)
        (G.val.unblockedDifferential_comp_self_eq_zero R)).piece
          (g - (2 * (d.degree : ℤ), (d.degree : ℤ))) by exact h
  rw [map_smul, sub_eq_add_neg]
  refine (G.bigradedChainMinusGrading R).smul_mem_homology_piece
    (G.isHomogeneous_unblockedDifferential_bigradedChainMinusGrading R)
    (G.val.unblockedDifferential_comp_self_eq_zero R) (fun p c hc ↦ ?_) hy
  simp only [bigradedChainMinusGrading_piece] at hc ⊢
  simpa only [sub_eq_add_neg] using G.monomial_smul_mem_bigradedChainMinusPiece d a hc

/-- Multiplication by a grid variable lowers homology bidegree by `(2, 1)`. -/
theorem X_smul_mem_bigradedUnblockedHomologyPiece (i : Fin n) {g : ℤ × ℤ}
    {y : G.val.unblockedHomology R} (hy : y ∈ G.bigradedUnblockedHomologyPiece R g) :
    (X i : MvPolynomial (Fin n) R) • y ∈ G.bigradedUnblockedHomologyPiece R (g - (2, 1)) := by
  have h := G.monomial_smul_mem_bigradedUnblockedHomologyPiece R (Finsupp.single i 1) (1 : R) hy
  rwa [Finsupp.degree_single, Nat.cast_one, mul_one, ← X] at h

/-- An equivalence intertwining the unblocked differentials identifies each homology bidegree
if it identifies each chain bidegree. The converse membership implication includes the inverse
homology equivalence, so the image is the entire homogeneous piece. -/
theorem unblockedHomologyEquiv_mem_bigradedPiece_iff
    (G' : OddComponentGridDiagram n)
    {σ σ' : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : GridChainMinus R n ≃ₛₗ[σ] GridChainMinus R n)
    (he : ∀ c, G'.val.unblockedDifferential R (e c) = e (G.val.unblockedDifferential R c))
    (f : G.val.unblockedHomology R ≃ₛₗ[σ] G'.val.unblockedHomology R)
    (hf : ∀ z : LinearMap.ker (G.val.unblockedDifferential R),
      f (G.val.unblockedHomologyClass R z) = G'.val.unblockedHomologyClass R
        ⟨e z, G.val.map_mem_ker_unblockedDifferential_of_intertwining R G'.val e he z.property⟩)
    (hg : ∀ g c, e c ∈ G'.bigradedChainMinusPiece R g ↔
      c ∈ G.bigradedChainMinusPiece R g)
    {g : ℤ × ℤ} {y : G.val.unblockedHomology R} :
    f y ∈
        G'.bigradedUnblockedHomologyPiece R g ↔
      y ∈ G.bigradedUnblockedHomologyPiece R g := by
  constructor
  · intro hy
    obtain ⟨w, hw, hwy⟩ := (G'.mem_bigradedUnblockedHomologyPiece_iff R).mp hy
    have hz : e.symm w ∈ LinearMap.ker (G.val.unblockedDifferential R) := by
      rw [LinearMap.mem_ker]
      apply e.injective
      rw [map_zero, ← he, LinearEquiv.apply_symm_apply]
      exact LinearMap.mem_ker.mp w.property
    refine (G.mem_bigradedUnblockedHomologyPiece_iff R).mpr
      ⟨⟨e.symm w, hz⟩, (hg g _).mp (by simpa only [LinearEquiv.apply_symm_apply] using hw), ?_⟩
    apply f.injective
    rw [hf]
    simpa only [LinearEquiv.apply_symm_apply] using hwy
  · intro hy
    obtain ⟨z, hz, rfl⟩ := (G.mem_bigradedUnblockedHomologyPiece_iff R).mp hy
    rw [hf]
    exact G'.unblockedHomologyClass_mem_bigradedUnblockedHomologyPiece R ((hg g _).mpr hz)

/-! ### The Alexander grading as a coarsening -/

/-- A class of bidegree `(m, a)` has Alexander degree `a`. -/
theorem bigradedUnblockedHomologyPiece_le_alexanderUnblockedHomologyGrading_piece (m a : ℤ) :
    G.bigradedUnblockedHomologyPiece R (m, a) ≤
      (G.alexanderUnblockedHomologyGrading R).piece a := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (G.mem_bigradedUnblockedHomologyPiece_iff R).mp hy
  rw [mem_alexanderUnblockedHomologyGrading_piece_iff,
    GridDiagram.unblockedHomologyIso_hom_unblockedHomologyClass,
    mem_alexanderHomologyGrading_piece_iff]
  exact ⟨z, G.bigradedChainMinusPiece_le_alexanderChainMinusPiece R m a hz, rfl⟩

/-- The Alexander grading of `GH⁻` is the coarsening of its `(O-Maslov, Alexander)` bigrading
along the Alexander degree: the classes of Alexander degree `a` are the sums of classes of
bidegrees `(m, a)`. -/
theorem coarsen_bigradedUnblockedHomologyGrading_snd :
    (G.bigradedUnblockedHomologyGrading R).coarsen Prod.snd =
      G.alexanderUnblockedHomologyGrading R := by
  have hle : ((G.bigradedUnblockedHomologyGrading R).coarsen Prod.snd).piece ≤
      (G.alexanderUnblockedHomologyGrading R).piece := fun a ↦ by
    rw [InternalGrading.coarsen_piece, coarsenGrading_le_iff]
    rintro ⟨m, a⟩ rfl
    rw [bigradedUnblockedHomologyGrading_piece]
    exact G.bigradedUnblockedHomologyPiece_le_alexanderUnblockedHomologyGrading_piece R m a
  -- Both gradings are internal, so a piecewise inclusion of the coarsening is an equality.
  have heq := ((G.alexanderUnblockedHomologyGrading R).isInternal.submodule_iSupIndep
    |>.le_iff_eq_of_iSup_eq_top
      ((G.bigradedUnblockedHomologyGrading R).coarsen Prod.snd).isInternal.submodule_iSup_eq_top).mp
    hle
  exact InternalGrading.ext (congrFun heq)

/-- Coarsening the Maslov--Alexander homology pieces along `Prod.snd` recovers the Alexander
homology pieces. -/
@[simp]
theorem coarsenGrading_bigradedUnblockedHomologyPiece_snd :
    coarsenGrading (G.bigradedUnblockedHomologyPiece R) Prod.snd =
      (G.alexanderUnblockedHomologyGrading R).piece := by
  have hp : (G.bigradedUnblockedHomologyGrading R).piece = G.bigradedUnblockedHomologyPiece R :=
    funext (G.bigradedUnblockedHomologyGrading_piece R)
  simpa only [InternalGrading.coarsen_piece, hp] using
    congrArg InternalGrading.piece (G.coarsen_bigradedUnblockedHomologyGrading_snd R)

/-- Each Alexander piece of `GH⁻` is the supremum of the Maslov--Alexander pieces with that
Alexander degree. -/
@[simp]
theorem iSup_bigradedUnblockedHomologyPiece_eq_alexanderUnblockedHomologyGrading_piece (a : ℤ) :
    ⨆ m : ℤ, G.bigradedUnblockedHomologyPiece R (m, a) =
      (G.alexanderUnblockedHomologyGrading R).piece a := by
  rw [← coarsenGrading_snd, G.coarsenGrading_bigradedUnblockedHomologyPiece_snd R]

end TauCeti.OddComponentGridDiagram
