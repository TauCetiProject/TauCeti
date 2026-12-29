/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiniteBase
public import TauCeti.Topology.Category.TopCat.Trivialization
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-!
# The cohomology of a fibre bundle over a finite CW complex

Let `E` be a fibre bundle with fibre `F` over a finite CW complex `B` with `cₙ` cells of dimension
`n`. Over a division ring `k`, if the cohomology of `F` is finite-dimensional, then so is that of
the total space, and

`dim Hᵐ(E) ≤ ∑_{n + q = m} cₙ · dim Hq(F)`

(`TauCeti.TopCat.finrank_singularCohomology_totalSpace_le_sum`). This is the bound for Serre
fibrations, `TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`, since every
fibre is homeomorphic to `F`.

Summing over all degrees, the total dimension of the cohomology of `E` is at most
`(∑ cₙ) · ∑ dim Hq(F)`. If `B` has one zero-cell and this total bound is attained, then the bound is
attained in every degree, and restriction to the fibre over the zero-cell is surjective in every
degree (`TauCeti.TopCat.epi_singularCohomologyMap_fiberInclusion_of_mul_sum_le`). So in that case
the Leray–Hirsch theorem applies to `E`. For the Hopf fibration `S³ → S²` with fibre `S¹` the total
bound is `4`, the cohomology of `S³` has total dimension `2`, and the class of degree one of the
fibre does not extend.

## Main results

* `TauCeti.TopCat.finite_singularCohomology_totalSpace` and
  `TauCeti.TopCat.finite_singularHomology_totalSpace`: finiteness of the cohomology and of the
  homology of the total space.
* `TauCeti.TopCat.finrank_singularCohomology_totalSpace_le_sum`: the bound in each degree.
* `TauCeti.TopCat.finrank_singularCohomology_totalSpace_eq_zero`: the degrees in which the
  cohomology of the total space vanishes.
* `TauCeti.TopCat.epi_singularCohomologyMap_fiberInclusion_of_mul_sum_le`: if the bound on the total
  dimension is attained, every cohomology class of the fibre extends to the total space.

## References

* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2.
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory Module Set Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {B F : Type u} [TopologicalSpace B] [T2Space B] [TopologicalSpace F] (E : B → Type u)
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [CWComplex (univ : Set B)] [RelCWComplex.Finite (univ : Set B)]
  (R : Type u) [Ring R] (k : Type*) [DivisionRing k] [Linear k (ModuleCat.{u} R)]
  (M : ModuleCat.{u} R)

/-- Every fibre of a bundle has the cohomology of the model fibre. -/
private def fiberSingularCohomologyEquiv (b : B) (q : ℕ) :
    (_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q ≃ₗ[k]
      ((_root_.TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩ :
        _root_.TopCat.of (TotalSpace F E) ⟶ _root_.TopCat.of B).fiber b).singularCohomology
          (ModuleCat.of R R) k M q :=
  (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
    (Bundle.Trivialization.fiberIso (F := _root_.TopCat.of F)
      (p := _root_.TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩)
      (trivializationAt F E b)
      (FiberBundle.mem_baseSet_trivializationAt' b)).hom q)).toLinearEquiv

/-- **The cohomology of a fibre bundle over a finite CW complex is finite-dimensional** in degree
`m` if that of the fibre is in the degrees up to `m`. -/
theorem finite_singularCohomology_totalSpace {m : ℕ}
    (hF : ∀ q ≤ m, Module.Finite k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q)) :
    Module.Finite k
      ((_root_.TopCat.of (TotalSpace F E)).singularCohomology (ModuleCat.of R R) k M m) :=
  finite_singularCohomology_of_mem_serreFibrations (mem_serreFibrations_proj F E) R k M
    fun _ q hq _ ↦
      have := hF q (by omega)
      Module.Finite.equiv (fiberSingularCohomologyEquiv E R k M _ q)

/-- **The homology of a fibre bundle over a finite CW complex is finite-dimensional** in degree `m`
if that of the fibre is in the degrees up to `m`, over a field. -/
theorem finite_singularHomology_totalSpace (K : Type u) [Field K] {m : ℕ}
    (hF : ∀ q ≤ m, Module.Finite K
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) q).obj
        (ModuleCat.of K K)).obj (_root_.TopCat.of F))) :
    Module.Finite K (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) m).obj
      (ModuleCat.of K K)).obj (_root_.TopCat.of (TotalSpace F E))) :=
  (_root_.TopCat.finite_singularCohomology_iff _ m).1
    (finite_singularCohomology_totalSpace E K K (ModuleCat.of K K) fun q hq ↦
      (_root_.TopCat.finite_singularCohomology_iff _ q).2 (hF q hq))

omit [T2Space B] in
/-- The bound for Serre fibrations, for a fibre bundle. -/
private theorem sum_finsum_finrank_fiber_eq (m : ℕ) :
    ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1, finrank k
        (((_root_.TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩ :
          _root_.TopCat.of (TotalSpace F E) ⟶ _root_.TopCat.of B).fiber
            (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) =
      ∑ x ∈ Finset.antidiagonal m, Nat.card (cell (univ : Set B) x.1) *
        finrank k ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M x.2) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have : _root_.Finite (cell (univ : Set B) x.1) := RelCWComplex.FiniteType.finite_cell (D := ∅) x.1
  have := Fintype.ofFinite (cell (univ : Set B) x.1)
  rw [finsum_congr fun j ↦ (fiberSingularCohomologyEquiv E R k M (map x.1 j 0) x.2).finrank_eq.symm,
    finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    smul_eq_mul]

/-- **The dimension of the cohomology of a fibre bundle over a finite CW complex.** If the
cohomology of the fibre `F` is finite-dimensional in the degrees up to `m`, then `dim Hᵐ(E)` is at
most the sum over `n + q = m` of the number of `n`-cells of the base times `dim Hq(F)`. -/
theorem finrank_singularCohomology_totalSpace_le_sum {m : ℕ}
    (hF : ∀ q ≤ m, Module.Finite k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q)) :
    finrank k ((_root_.TopCat.of (TotalSpace F E)).singularCohomology (ModuleCat.of R R) k M m) ≤
      ∑ x ∈ Finset.antidiagonal m, Nat.card (cell (univ : Set B) x.1) *
        finrank k ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M x.2) := by
  rw [← sum_finsum_finrank_fiber_eq E]
  exact finrank_singularCohomology_le_sum_of_mem_serreFibrations (mem_serreFibrations_proj F E) R k
    M fun _ q hq _ ↦
      have := hF q (by omega)
      Module.Finite.equiv (fiberSingularCohomologyEquiv E R k M _ q)

omit [T2Space B] [RelCWComplex.Finite (univ : Set B)] in
/-- The terms of the bound vanish outside `S ×ˢ D` if the base has cells in the degrees of `S` only
and the cohomology of the fibre lives in the degrees of `D`. -/
private theorem natCard_cell_mul_finrank_eq_zero {S D : Finset ℕ}
    (hS : ∀ n ∉ S, IsEmpty (cell (univ : Set B) n))
    (hD : ∀ q ∉ D, finrank k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q) = 0)
    {x : ℕ × ℕ} (hx : x ∉ S ×ˢ D) :
    Nat.card (cell (univ : Set B) x.1) *
      finrank k ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M x.2) = 0 := by
  by_cases hx₁ : x.1 ∈ S
  · rw [hD x.2 fun hx₂ ↦ hx (Finset.mk_mem_product hx₁ hx₂), mul_zero]
  · have := hS x.1 hx₁
    rw [Nat.card_of_isEmpty, zero_mul]

/-- **The degrees of the cohomology of a fibre bundle over a finite CW complex.** Suppose that the
base has cells in the degrees of `S` only, and that the cohomology of the fibre `F` is
finite-dimensional in the degrees up to `m` and vanishes outside the degrees of `D`. Then `Hᵐ(E)`
vanishes unless `m = n + q` with `n ∈ S` and `q ∈ D`. -/
theorem finrank_singularCohomology_totalSpace_eq_zero {m : ℕ}
    (hF : ∀ q ≤ m, Module.Finite k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q))
    {S D : Finset ℕ} (hS : ∀ n ∉ S, IsEmpty (cell (univ : Set B) n))
    (hD : ∀ q ∉ D, finrank k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q) = 0)
    (hm : m ∉ (S ×ˢ D).image fun x ↦ x.1 + x.2) :
    finrank k
      ((_root_.TopCat.of (TotalSpace F E)).singularCohomology (ModuleCat.of R R) k M m) = 0 :=
  Nat.eq_zero_of_le_zero <| (finrank_singularCohomology_totalSpace_le_sum E R k M hF).trans_eq <|
    Finset.sum_eq_zero fun x hx ↦ natCard_cell_mul_finrank_eq_zero R k M hS hD fun hx' ↦
      hm (Finset.mem_image.2 ⟨x, hx', Finset.mem_antidiagonal.1 hx⟩)

/-- **Fibre classes extend when the bound on the total dimension is attained.** Let `E` be a fibre
bundle with fibre `F` over a finite CW complex `B` with one zero-cell `j`, and suppose that the
cohomology of `F` is finite-dimensional in every degree and vanishes outside the finite set `D`. If
the dimensions of the cohomology of the total space, in finitely many degrees, add up to at least
the number of cells of `B` times the total dimension of the cohomology of `F`, then restriction to
the fibre over the zero-cell, read through the preferred trivialization there, is surjective in
every degree. -/
theorem epi_singularCohomologyMap_fiberInclusion_of_mul_sum_le
    [Subsingleton (cell (univ : Set B) 0)]
    (hF : ∀ q, Module.Finite k ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q))
    {S D s : Finset ℕ} (hS : ∀ n ∉ S, IsEmpty (cell (univ : Set B) n))
    (hD : ∀ q ∉ D, finrank k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q) = 0)
    (h : (∑ n ∈ S, Nat.card (cell (univ : Set B) n)) * ∑ q ∈ D, finrank k
        ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q) ≤
      ∑ m ∈ s, finrank k
        ((_root_.TopCat.of (TotalSpace F E)).singularCohomology (ModuleCat.of R R) k M m))
    (j : cell (univ : Set B) 0) (m : ℕ) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (Bundle.Trivialization.fiberInclusion (F := _root_.TopCat.of F)
        (p := _root_.TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩)
        (trivializationAt F E (map 0 j 0))
        (FiberBundle.mem_baseSet_trivializationAt' (map 0 j 0))) m) := by
  have hle (m : ℕ) := finrank_singularCohomology_totalSpace_le_sum E R k M (m := m) fun q _ ↦ hF q
  -- The bounds in the degrees of `s` and in degree `m` add up to at most the total bound.
  have hsum := Finset.Nat.sum_sum_antidiagonal_le_sum (s := insert m s) (T := S ×ˢ D)
    (f := fun x ↦ Nat.card (cell (univ : Set B) x.1) * finrank k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M x.2)) fun _ ↦
    natCard_cell_mul_finrank_eq_zero R k M hS hD
  rw [Finset.sum_mul_sum, ← Finset.sum_product'] at h
  -- So the bound is attained in degree `m`.
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 (le_antisymm
    (Finset.sum_le_sum fun i _ ↦ hle i) (hsum.trans (h.trans
      (Finset.sum_le_sum_of_subset (Finset.subset_insert m s))))) m (Finset.mem_insert_self m s)
  have := epi_singularCohomologyMap_fiberι_of_sum_le_finrank (mem_serreFibrations_proj F E) R k M
    (m := m) (fun _ q _ _ ↦
      have := hF q
      Module.Finite.equiv (fiberSingularCohomologyEquiv E R k M _ q))
    ((sum_finsum_finrank_fiber_eq E R k M m).trans heq.symm).le j
  rw [Bundle.Trivialization.fiberInclusion_eq, _root_.TopCat.singularCohomologyMap_comp]
  infer_instance

end TauCeti.TopCat
