/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Basic
public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# Singular Euler--Poincaré for finite CW pairs

The cellular--singular comparison transfers finite generation and Euler--Poincaré from
cellular chains to relative singular homology. For a finite relative CW complex `(C, D)`
and a finitely generated coefficient module `M` over a ring `k` satisfying the strong rank
condition and rank--nullity (such as a division ring or a commutative domain), the alternating
sum of the finranks of `Hₙ(C, D; M)` is `finrank k M` times the alternating count of relative
cells. The singular homology groups vanish in all sufficiently large degrees, so the sum has
finite support.

Finite generation over a noetherian ring needs only finitely many cells in the degree in
question, and no dimension bound: sequential colimits of modules are exact, so the comparison
holds for every CW pair. Vanishing in a degree `n` with no cells works whenever the inclusion of
the `(n + 1)`-skeleton induces an isomorphism on `Hₙ` (in particular for every finite-dimensional
CW pair, and for every CW pair when sequential colimits are exact in the coefficient category, such
as modules over any ring), for any coefficient object in an abelian category with coproducts exact
for the cell sets. The ordinary singular homology statements are obtained from the quotient map for
the empty subspace, not from a separate comparison.

The source is A. Hatcher, *Algebraic Topology*, Section 2.2, Theorems 2.35 and 2.44.
-/

public section

noncomputable section

open CategoryTheory Limits Module Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

section Relative

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D]

section Vanishing

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] (R : A)

/-- Relative singular homology of a CW pair vanishes in any degree `n` in which the relative CW
structure has no cells, provided the `(n + 1)`-skeleton comparison map is an isomorphism on `Hₙ`
(as holds for every finite-dimensional CW pair and whenever sequential colimits are exact in `A`,
for instance for modules over any ring). -/
theorem isZero_singularHomology_complexBasePair_of_isEmpty_cell (n : ℕ)
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) R n)]
    [IsEmpty (cell C n)] : IsZero ((complexBasePair C).singularHomology R n) := by
  have hX : IsZero ((cellularChainComplex C R).X n) := by
    rw [cellularChainComplex_X]
    exact isZero_cellularChainGroup C n R
  exact (HomologicalComplex.ExactAt.of_isZero hX).isZero_homology.of_iso
    (cellularSingularHomologyIso C R n).symm

/-- Relative singular homology of a finite-dimensional CW pair vanishes in all sufficiently
large degrees, without any finiteness assumption on the number of cells in each degree. -/
theorem eventually_isZero_singularHomology_complexBasePair [FiniteDimensional C] :
    ∀ᶠ n in Filter.atTop, IsZero ((complexBasePair C).singularHomology R n) :=
  FiniteDimensional.eventually_isEmpty_cell.mono fun n hn ↦
    have : IsEmpty (cell C n) := hn
    isZero_singularHomology_complexBasePair_of_isEmpty_cell C R n

end Vanishing

section Ring

variable {k : Type u} [Ring k] (M : ModuleCat.{w} k)

/-- Over a noetherian ring, relative singular homology of a CW pair is finitely generated in each
degree with finitely many cells, for finitely generated coefficients. -/
theorem finite_singularHomology_complexBasePair [IsNoetherianRing k] [Module.Finite k M]
    (n : ℕ) [Finite (cell C n)] :
    Module.Finite k ((complexBasePair C).singularHomology M n : ModuleCat k) :=
  have := finite_cellularHomology C M n
  Module.Finite.equiv (cellularSingularHomologyIso C M n).toLinearEquiv

end Ring

section DivisionRing

variable {k : Type w} [DivisionRing k] (M : ModuleCat.{w} k) [Module.Finite k M]

/-- The truncated singular Euler--Poincaré formula. Only the cells through degree `n` need
be finite; absence of `(n + 1)`-cells makes the truncated alternating sums agree. -/
theorem sum_range_finrank_singularHomology_complexBasePair {n : ℕ}
    (hfinite : ∀ i ≤ n, Finite (cell C i)) (hn : IsEmpty (cell C (n + 1))) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * finrank k ((complexBasePair C).singularHomology M i : ModuleCat k) =
      finrank k M * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Nat.card (cell C i) := by
  simp_rw [← (cellularSingularHomologyIso C M _).toLinearEquiv.finrank_eq]
  exact sum_range_finrank_cellularHomology C M hfinite hn

end DivisionRing

section RankNullity

variable {k : Type u} [Ring k] [StrongRankCondition k] [HasRankNullity.{w} k]
  (M : ModuleCat.{w} k) [Module.Finite k M]

/-- **Euler--Poincaré for relative singular homology.** For a finite relative CW complex,
the alternating sum of the finranks of relative singular homology is the coefficient
finrank times the alternating count of relative cells. Both sums have finite support. -/
theorem finsum_finrank_singularHomology_complexBasePair [RelCWComplex.Finite C] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k ((complexBasePair C).singularHomology M i : ModuleCat k) =
      finrank k M * cwEulerChar C := by
  simp_rw [← (cellularSingularHomologyIso C M _).toLinearEquiv.finrank_eq]
  rw [← ChainComplex.homologyEulerChar_eq_finsum_finrank]
  exact homologyEulerChar_cellularChainComplex C M

end RankNullity

end Relative

section Absolute

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- Ordinary singular homology of a CW complex vanishes in any degree `n` in which it has no cells,
provided the `(n + 1)`-skeleton comparison map is an isomorphism on `Hₙ` (as holds for every
finite-dimensional CW complex and whenever sequential colimits are exact in `A`, for instance for
modules over any ring). -/
theorem isZero_singularHomology_of_isEmpty_cell {A : Type u}
    [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
    [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] (R : A) (n : ℕ)
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) R n)]
    [IsEmpty (cell C n)] :
    IsZero (((AlgebraicTopology.singularHomologyFunctor.{w} A n).obj R).obj (TopCat.of C)) :=
  (asIso ((complexBasePair C).singularHomologyπ R n)).isZero_iff.mpr
    (isZero_singularHomology_complexBasePair_of_isEmpty_cell C R n)

section Ring

variable {k : Type u} [Ring k] (M : ModuleCat.{w} k)

/-- Over a noetherian ring, ordinary singular homology of a CW complex is finitely generated in
each degree with finitely many cells, for finitely generated coefficients. -/
theorem finite_singularHomology_of_cwComplex [IsNoetherianRing k] [Module.Finite k M] (n : ℕ)
    [Finite (cell C n)] :
    Module.Finite k
      (((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} k) n).obj M).obj
        (TopCat.of C)) :=
  have := finite_singularHomology_complexBasePair C M n
  Module.Finite.equiv
    (asIso ((complexBasePair C).singularHomologyπ (C := ModuleCat.{w} k) M n)).symm.toLinearEquiv

/-- The ordinary singular homology of a CW complex has the dimension of its singular homology
relative to the empty subspace. -/
theorem finrank_singularHomology_eq_complexBasePair (i : ℕ) :
    finrank k (((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} k) i).obj M).obj
        (TopCat.of C)) =
      finrank k ((complexBasePair C).singularHomology M i : ModuleCat k) :=
  (asIso
    ((complexBasePair C).singularHomologyπ (C := ModuleCat.{w} k) M i)).toLinearEquiv.finrank_eq

end Ring

variable {k : Type u} [Ring k] [StrongRankCondition k] [HasRankNullity.{w} k]
  (M : ModuleCat.{w} k) [Module.Finite k M]

/-- **Euler--Poincaré for ordinary singular homology.** For a finite CW complex with
finitely generated coefficients over a ring satisfying the strong rank condition and rank--nullity,
the alternating homology finranks equal the coefficient finrank times the alternating cell count. -/
theorem finsum_finrank_singularHomology_of_finite_cwComplex [RelCWComplex.Finite C] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k
        (((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{w} k) i).obj M).obj
          (TopCat.of C)) =
      finrank k M * cwEulerChar C := by
  calc
    _ = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
        finrank k ((complexBasePair C).singularHomology M i : ModuleCat k) :=
      finsum_congr fun i ↦ congrArg (fun d : ℕ ↦ (-1 : ℤ) ^ i * d)
        (finrank_singularHomology_eq_complexBasePair C M i)
    _ = _ := finsum_finrank_singularHomology_complexBasePair C M

end Absolute

end TauCeti
