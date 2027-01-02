/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiniteBase
public import TauCeti.Topology.Category.TopCat.Trivialization
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# The cohomology of a fibre bundle over a CW complex

Let `E → B` be a fibre bundle with fibre `F` over a CW complex `B` with finitely many cells in each
dimension up to `m`. Every fibre is homeomorphic to `F`, so the results on the cohomology of a Serre
fibration over such a complex apply with the cohomology of `F` in place of that of the fibres. Over
a commutative ring, `Hᵐ(E)` is finitely generated when `H^q(F)` is Noetherian for `q ≤ m`
(`TauCeti.TopCat.finite_singularCohomology_totalSpace`). Over a domain, the bounds of
`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations` read

`rank Hᵐ(E) ≤ ∑_{i + q = m} #(i-cells of B) · rank H^q(F)`

(`TauCeti.TopCat.finrank_singularCohomology_totalSpace_le_sum`). If this bound is attained in degree
`m` over a field, then restriction to the fibre over every point of `B` is surjective in degree `m`
(`TauCeti.TopCat.epi_singularCohomologyMap_fiberι_totalSpace_of_sum_le_finrank`).

## References

* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {B F : Type u} [TopologicalSpace B] [TopologicalSpace F] {E : B → Type u}
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (R : Type u) [Ring R]

/-- The projection of the fibre bundle, as a morphism of `TopCat`. -/
local notation "π" => (_root_.TopCat.ofHom
  (ContinuousMap.mk TotalSpace.proj (FiberBundle.continuous_proj F E)) :
  _root_.TopCat.of (TotalSpace F E) ⟶ _root_.TopCat.of B)

section CommRing

variable (k : Type*) [CommRing k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

/-- The fibre over `b` has the cohomology of `F`, through the preferred trivialization at `b`. -/
private def fiberSingularCohomologyEquiv (b : B) (q : ℕ) :
    (_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q ≃ₗ[k]
      ((π).fiber b).singularCohomology (ModuleCat.of R R) k M q :=
  (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
    (Bundle.Trivialization.fiberIso (p := π) (trivializationAt F E b)
      (FiberBundle.mem_baseSet_trivializationAt' b)).hom q)).toLinearEquiv

variable [CWComplex (univ : Set B)]

variable {R k M} in
/-- The finiteness hypothesis of the finiteness theorem for the cohomology of a fibration, for the
fibres of a fibre bundle. -/
private theorem isNoetherian_fiber {m : ℕ}
    (hF : ∀ q ≤ m, IsNoetherian k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q))
    (n q : ℕ) (hnq : n + q = m) (j : cell (univ : Set B) n) :
    IsNoetherian k (((π).fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q) :=
  have := hF q (by omega)
  isNoetherian_of_linearEquiv (fiberSingularCohomologyEquiv R k M _ q)

variable {R k M} in
/-- The finiteness hypothesis of the bounds on the cohomology of a fibration, for the fibres of a
fibre bundle. -/
private theorem finite_fiber {m : ℕ}
    (hF : ∀ q ≤ m, Module.Finite k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q))
    (n q : ℕ) (hnq : n + q = m) (j : cell (univ : Set B) n) :
    Module.Finite k (((π).fiber (map n j 0)).singularCohomology (ModuleCat.of R R) k M q) :=
  have := hF q (by omega)
  Module.Finite.equiv (fiberSingularCohomologyEquiv R k M _ q)

/-- **The cohomology of a fibre bundle over a CW complex is finitely generated** in degree `m` if
the base has finitely many cells in each dimension up to `m`, and the cohomology of the fibre `F` is
a Noetherian module in every degree `q ≤ m`. Over a Noetherian ring it is enough that the cohomology
of `F` is finitely generated. -/
theorem finite_singularCohomology_totalSpace [T2Space B] {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hF : ∀ q ≤ m, IsNoetherian k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q)) :
    Module.Finite k
      ((_root_.TopCat.of (TotalSpace F E)).singularCohomology (ModuleCat.of R R) k M m) :=
  finite_singularCohomology_of_mem_serreFibrations (mem_serreFibrations_proj F E) R k M
    hcell (isNoetherian_fiber hF)

/-- The sum over the cells of the base in the bound on the cohomology of a fibration is a sum of
cell counts times ranks of the cohomology of `F`. -/
private theorem sum_finsum_finrank_fiber_eq {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n)) :
    ∑ x ∈ Finset.antidiagonal m, ∑ᶠ j : cell (univ : Set B) x.1,
        finrank k (((π).fiber (map x.1 j 0)).singularCohomology (ModuleCat.of R R) k M x.2) =
      ∑ x ∈ Finset.antidiagonal m, Nat.card (cell (univ : Set B) x.1) *
        finrank k ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M x.2) := by
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have := hcell x.1 ((Nat.le_add_right _ _).trans_eq (Finset.mem_antidiagonal.1 hx))
  have := Fintype.ofFinite (cell (univ : Set B) x.1)
  simp only [← (fiberSingularCohomologyEquiv R k M _ x.2).finrank_eq, finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]

/-- **The rank of the cohomology of a fibre bundle over a CW complex.** Let `k` be a domain. If `B`
has finitely many cells in each dimension up to `m`, and the cohomology of the fibre `F` is finitely
generated in degrees up to `m`, then `rank Hᵐ(E) ≤ ∑_{i + q = m} #(i-cells of B) · rank H^q(F)`. -/
theorem finrank_singularCohomology_totalSpace_le_sum [IsDomain k] [T2Space B] {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hF : ∀ q ≤ m, Module.Finite k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q)) :
    finrank k ((_root_.TopCat.of (TotalSpace F E)).singularCohomology (ModuleCat.of R R) k M m) ≤
      ∑ x ∈ Finset.antidiagonal m, Nat.card (cell (univ : Set B) x.1) *
        finrank k ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M x.2) := by
  rw [← sum_finsum_finrank_fiber_eq (E := E) R k M hcell]
  exact finrank_singularCohomology_le_sum_of_mem_serreFibrations (mem_serreFibrations_proj F E)
    R k M hcell (finite_fiber hF)

end CommRing

/-- **The equality case of the bound on the cohomology of a fibre bundle.** Let `k` be a field, let
`B` be a CW complex with finitely many cells in each dimension up to `m`, and let the cohomology of
the fibre `F` be finite-dimensional in degrees up to `m`. If `dim Hᵐ(E)` attains the upper bound of
`TauCeti.TopCat.finrank_singularCohomology_totalSpace_le_sum`, then restriction to the fibre over
every point of `B` is surjective in degree `m`. -/
theorem epi_singularCohomologyMap_fiberι_totalSpace_of_sum_le_finrank (k : Type*) [Field k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) [CWComplex (univ : Set B)] [T2Space B]
    {m : ℕ}
    (hcell : ∀ n ≤ m, _root_.Finite (cell (univ : Set B) n))
    (hF : ∀ q ≤ m, Module.Finite k
      ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M q))
    (h : ∑ x ∈ Finset.antidiagonal m, Nat.card (cell (univ : Set B) x.1) *
        finrank k ((_root_.TopCat.of F).singularCohomology (ModuleCat.of R R) k M x.2) ≤
      finrank k ((_root_.TopCat.of (TotalSpace F E)).singularCohomology (ModuleCat.of R R) k M m))
    (b : B) :
    Epi (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      ((π).fiberι b) m) := by
  rw [← sum_finsum_finrank_fiber_eq (E := E) R k M hcell] at h
  exact epi_singularCohomologyMap_fiberι_of_sum_le_finrank (mem_serreFibrations_proj F E) R k M
    hcell (finite_fiber hF) h b

end TauCeti.TopCat
