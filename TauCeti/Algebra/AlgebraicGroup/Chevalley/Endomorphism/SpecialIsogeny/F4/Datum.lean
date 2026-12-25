/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.F4.Root
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Perfect
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Comparison

/-!
# The exceptional isogeny on the elementary subgroup of an F₄ datum

The F₄ roots generate the full weight lattice. Chevalley's comparison therefore identifies
the elementary subgroups of any two F₄ data, in particular those of the simply connected
and adjoint forms. As in the construction of `ChevalleyDatum.b2ElementarySpecialIsogeny`,
we transport the exceptional isogeny along this comparison.

The resulting `f4ElementarySpecialIsogeny` exchanges long and short root groups, squares
to Frobenius and intertwines the comparisons. Its torus formula uses fundamental-weight
coordinates via `fullWeightTorusRestriction`, so it applies also when the chosen lattice
basis consists of the simple roots, as for the adjoint datum.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Corollary 5 to Theorem 4′,
  and Chapter 10, Theorem 28.
-/

public section

open Multiplicative

namespace TauCeti.DynkinType

namespace ChevalleyDatum

variable {ht : F4.Valid} (D : ChevalleyDatum F4 ht) (K : Type) [Field K] [CharP K 2]

/-- The exceptional isogeny on the elementary subgroup of an F₄ datum in characteristic two,
transported from the simply connected datum by the root-preserving comparison. -/
noncomputable def f4ElementarySpecialIsogeny : D.elementarySubgroup K →* D.elementarySubgroup K :=
  let h := D.weightLattice_F4.trans (F4.scChevalleyDatum_weightLattice ht).symm
  let e := elementaryComparisonEquiv K D h.le (elementaryComparison_injective D h)
  e.toMonoidHom.comp ((f4ChevalleySpecialIsogeny ht K).comp e.symm.toMonoidHom)

/-- On every root subgroup the exceptional isogeny exchanges root lengths and squares the
parameter exactly on the short source roots. -/
@[simp] theorem f4ElementarySpecialIsogeny_rootSubgroupPoints (γ : Fin F4.numRoots) (u : K) :
    D.f4ElementarySpecialIsogeny K
        ⟨D.rootSubgroupPoints γ K (ofAdd u), D.rootSubgroupPoints_mem_elementarySubgroup K γ _⟩ =
      ⟨D.rootSubgroupPoints (f4SpecialRootPerm γ) K
          (ofAdd (u ^ f4SpecialRootExponent γ)),
        D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ := by
  simp only [f4ElementarySpecialIsogeny, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    elementaryComparisonEquiv_symm_rootSubgroupPoints, f4ChevalleySpecialIsogeny_rootSubgroupPoints,
    elementaryComparisonEquiv_rootSubgroupPoints]

/-- **The exceptional isogeny on the positive simple root subgroups**:
`τ (x_{α_i}(u)) = x_{α_{σ i}}(u ^ e_i)`, where `σ` is the special node permutation of `F₄` and
`e_i` is `1` on long simple roots and `2` on short ones. -/
theorem f4ElementarySpecialIsogeny_simpleIndex {σ : Equiv.Perm (Fin F4.rank)}
    (hσ : F4.IsSpecialNodePerm σ) (i : Fin F4.rank) (u : K) :
    D.f4ElementarySpecialIsogeny K
        ⟨D.rootSubgroupPoints (F4.simpleIndex ht i) K (ofAdd u),
          D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ =
      ⟨D.rootSubgroupPoints (F4.simpleIndex ht (σ i)) K
          (ofAdd (u ^ if F4.IsLongSimpleRoot i then 1 else 2)),
        D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ := by
  simp only [f4ElementarySpecialIsogeny_rootSubgroupPoints, f4SpecialRootPerm_simpleIndex ht hσ,
    f4SpecialRootExponent_simpleIndex]

/-- **The exceptional isogeny on the negative simple root subgroups**:
`τ (x_{-α_i}(u)) = x_{-α_{σ i}}(u ^ e_i)`, where `σ` is the special node permutation of `F₄` and
`e_i` is `1` on long simple roots and `2` on short ones. -/
theorem f4ElementarySpecialIsogeny_reflectionPerm_simpleIndex {σ : Equiv.Perm (Fin F4.rank)}
    (hσ : F4.IsSpecialNodePerm σ) (i : Fin F4.rank) (u : K) :
    D.f4ElementarySpecialIsogeny K
        ⟨D.rootSubgroupPoints
            ((F4.simplyConnectedRootDatum ht).reflectionPerm (F4.simpleIndex ht i)
              (F4.simpleIndex ht i)) K (ofAdd u),
          D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ =
      ⟨D.rootSubgroupPoints
            ((F4.simplyConnectedRootDatum ht).reflectionPerm (F4.simpleIndex ht (σ i))
              (F4.simpleIndex ht (σ i))) K
          (ofAdd (u ^ if F4.IsLongSimpleRoot i then 1 else 2)),
        D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ := by
  simp only [f4ElementarySpecialIsogeny_rootSubgroupPoints, f4SpecialRootPerm_reflectionPerm,
    f4SpecialRootExponent_reflectionPerm_self, f4SpecialRootPerm_simpleIndex ht hσ,
    f4SpecialRootExponent_simpleIndex]

variable (ht) in
/-- Transport to the simply connected datum recovers the original isogeny. -/
@[simp] theorem f4ElementarySpecialIsogeny_scChevalleyDatum :
    (F4.scChevalleyDatum ht).f4ElementarySpecialIsogeny K = f4ChevalleySpecialIsogeny ht K := by
  refine (F4.scChevalleyDatum ht).elementarySubgroup_hom_ext K (fun i u => ?_) (fun i u => ?_) <;>
    rw [← ofAdd_toAdd u, f4ElementarySpecialIsogeny_rootSubgroupPoints,
      f4ChevalleySpecialIsogeny_rootSubgroupPoints]

/-- Chevalley's comparison between two F₄ data intertwines their exceptional isogenies. -/
theorem elementaryComparison_f4ElementarySpecialIsogeny (E : ChevalleyDatum F4 ht)
    (h : E.weightLattice ≤ D.weightLattice) (g : D.elementarySubgroup K) :
    elementaryComparison K E h (D.f4ElementarySpecialIsogeny K g) =
      E.f4ElementarySpecialIsogeny K ⟨elementaryComparison K E h g,
        (range_elementaryComparison E h).le ⟨g, rfl⟩⟩ :=
  elementaryComparison_apply_of_rootSubgroupPoints E h f4SpecialRootPerm
    (fun γ u => u ^ f4SpecialRootExponent γ)
    (D.f4ElementarySpecialIsogeny_rootSubgroupPoints K)
    (E.f4ElementarySpecialIsogeny_rootSubgroupPoints K) g

/-- The exceptional isogeny commutes with the comparison isomorphism between F₄ data. -/
theorem elementaryComparisonEquiv_f4ElementarySpecialIsogeny (E : ChevalleyDatum F4 ht)
    (h : E.weightLattice ≤ D.weightLattice)
    (hinj : Function.Injective (elementaryComparison K E h)) (g : D.elementarySubgroup K) :
    elementaryComparisonEquiv K E h hinj (D.f4ElementarySpecialIsogeny K g) =
      E.f4ElementarySpecialIsogeny K (elementaryComparisonEquiv K E h hinj g) := by
  have he : elementaryComparisonEquiv K E h hinj g = ⟨elementaryComparison K E h g,
      (range_elementaryComparison E h).le ⟨g, rfl⟩⟩ :=
    Subtype.ext (coe_elementaryComparisonEquiv_apply E h hinj g)
  apply Subtype.ext
  rw [he, coe_elementaryComparisonEquiv_apply, elementaryComparison_f4ElementarySpecialIsogeny]

/-- On the torus parametrized in fundamental-weight coordinates, the isogeny pulls back
characters by the weight map of the special isogeny of the root datum. -/
@[simp↓] theorem f4ElementarySpecialIsogeny_torusPoints_fullWeightTorusRestriction
    (s : Fin F4.rank → Kˣ) :
    D.f4ElementarySpecialIsogeny K
        ⟨D.torusPoints K (D.fullWeightTorusRestriction K s),
          D.torusPoints_mem_elementarySubgroup_of_mem_range K _ ⟨s, rfl⟩⟩ =
      ⟨D.torusPoints K
          (D.fullWeightTorusRestriction K (torusPointMap f4SpecialIsogeny.weightMap s)),
        D.torusPoints_mem_elementarySubgroup_of_mem_range K _ ⟨_, rfl⟩⟩ := by
  let h := D.weightLattice_F4.trans (F4.scChevalleyDatum_weightLattice ht).symm
  let e := elementaryComparisonEquiv K D h.le (elementaryComparison_injective D h)
  have he (r : Fin F4.rank → Kˣ) :
      e ⟨(F4.scChevalleyDatum ht).torusPoints K r,
          F4.scChevalleyDatum_torusPoints_mem_elementarySubgroup ht K r⟩ =
        ⟨D.torusPoints K (D.fullWeightTorusRestriction K r),
          D.torusPoints_mem_elementarySubgroup_of_mem_range K _ ⟨r, rfl⟩⟩ := by
    apply Subtype.ext
    rw [coe_elementaryComparisonEquiv_apply, elementaryComparison_torusPoints]
    simpa only [scChevalleyDatum_fullWeightTorusRestriction] using
      congrArg (D.torusPoints K)
        ((F4.scChevalleyDatum ht).torusRestriction_fullWeightTorusRestriction D h.le r)
  rw [← he s, ← elementaryComparisonEquiv_f4ElementarySpecialIsogeny,
    f4ElementarySpecialIsogeny_scChevalleyDatum, f4ChevalleySpecialIsogeny_torusPoints]
  exact he _

/-- The square of the exceptional isogeny on the elementary subgroup is the entrywise
Frobenius of the given datum. -/
@[simp] theorem f4ElementarySpecialIsogeny_apply_apply (g : D.elementarySubgroup K) :
    (D.f4ElementarySpecialIsogeny K (D.f4ElementarySpecialIsogeny K g) : D.points K) =
      D.frobenius 2 1 K g :=
  D.apply_apply_eq_frobenius_of_rootSubgroupPoints_pow f4SpecialRootPerm f4SpecialRootExponent
    (D.f4ElementarySpecialIsogeny_rootSubgroupPoints K) f4SpecialRootPerm_apply_apply
    (fun γ => (f4SpecialRootExponent_mul_f4SpecialRootExponent γ).trans (pow_one 2).symm) g

/-- The exceptional isogeny on the elementary subgroup is bijective over a perfect field. -/
theorem f4ElementarySpecialIsogeny_bijective [PerfectRing K 2] :
    Function.Bijective (D.f4ElementarySpecialIsogeny K) :=
  bijective_of_apply_apply_eq_frobenius (D.f4ElementarySpecialIsogeny_apply_apply K)

end ChevalleyDatum

/-! ## The simply connected datum -/

variable (ht : F4.Valid) (K : Type) [Field K] [CharP K 2]

/-- **The square of the exceptional isogeny is the Frobenius**: `τ (τ g)` is the image of `g` under
the Frobenius `x ↦ x ^ 2` of the matrix entries. -/
@[simp]
theorem f4ChevalleySpecialIsogeny_apply_apply
    (g : (F4.scChevalleyDatum ht).elementarySubgroup K) :
    (f4ChevalleySpecialIsogeny ht K (f4ChevalleySpecialIsogeny ht K g) :
        (F4.scChevalleyDatum ht).points K) =
      (F4.scChevalleyDatum ht).frobenius 2 1 K g := by
  simpa only [ChevalleyDatum.f4ElementarySpecialIsogeny_scChevalleyDatum] using
    (F4.scChevalleyDatum ht).f4ElementarySpecialIsogeny_apply_apply K g

/-- **The exceptional isogeny is bijective over a perfect field**, since its square is the
Frobenius, which is bijective on `E(K)` when `x ↦ x ^ 2` is bijective on `K`. -/
theorem f4ChevalleySpecialIsogeny_bijective [PerfectRing K 2] :
    Function.Bijective (f4ChevalleySpecialIsogeny ht K) := by
  simpa only [ChevalleyDatum.f4ElementarySpecialIsogeny_scChevalleyDatum] using
    (F4.scChevalleyDatum ht).f4ElementarySpecialIsogeny_bijective K

end TauCeti.DynkinType
