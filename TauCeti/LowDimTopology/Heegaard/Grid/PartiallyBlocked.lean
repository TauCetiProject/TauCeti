/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.PartiallyBlocked.Link
public import TauCeti.LowDimTopology.Heegaard.Grid.Hat.Homology
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Partially blocked grid homology of a link is a Heegaard Floer domain count

Let `G` be an `n × n` grid diagram and `H` its multi-pointed genus-one Heegaard diagram
(`TauCeti.GridDiagram.heegaardRegionSystem`), whose basepoints are the `n` markings `O`, the
`w`'s, and the `n` markings `X`, the `z`'s. The full differential of `H`
(`TauCeti.HeegaardRegionSystem.fullDifferential`) records the multiplicity of a counted domain at
each marking by its own variable; setting the variables of the `X`-markings to `0` gives the
unblocked grid complex `GC⁻` (`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential`).

This file treats a set `S` of columns. Setting the variables of the `X`-markings to `0`, the
variable of the `O`-marking of each column of `S` to `0`, and keeping the variable `V_c` of the
`O`-marking of every other column `c` (`TauCeti.GridDiagram.partiallyBlockedValues`) keeps exactly
the empty rectangles covering no `X`-marking and no `O`-marking of a column of `S`. The resulting
complex is free over `𝔽₂[V_c | c ∉ S]` on the generators, and specializing the coefficients of
grid chains (`TauCeti.GridDiagram.partiallyBlockedSpecialization`) identifies it with `GC⁻` modulo
the chains whose coefficients lie in the ideal of the variables of `S`. So its homology is the
partially blocked grid homology `G.partiallyBlockedHomology S`
(`TauCeti.GridDiagram.partiallyBlockedHomologyEquivHomologyAevalFullDifferential`).

When `G` presents an `ℓ`-component link and `S` contains exactly one column of each component,
this is the simply blocked grid homology `G-hat` of the link, and the hat homology of `H`, which
sets every variable to `0`, has `2 ^ (n - ℓ)` times its dimension
(`TauCeti.GridDiagram.finrank_hatHomology_eq_two_pow_sub_componentCount_mul`). This is the factor
`W ^ (n - ℓ)` of the extra pairs of basepoints, one pair for each `O`-marking beyond the first on
its component, read on the domain counts of the Heegaard diagram. The dimension does not depend
on which column of each component is blocked
(`TauCeti.GridDiagram.finrank_homology_aevalFullDifferential_partiallyBlockedValues_eq_of_bijOn`),
and the remaining variables, those of the `O`-markings outside `S`, act on it by zero
(`X_smul_homology_aevalFullDifferential_partiallyBlockedValues_eq_zero`): each is chain homotopic
to the variable of a blocked column on its component.
For a knot, `ℓ = 1` and `S` is a single column: the single-variable specialization, with the
bigrading of `G-hat`, is `TauCeti.LowDimTopology.Heegaard.Grid.SimplyBlocked.Basic`.

The comparison is combinatorial: it identifies complexes whose differentials count index-one
domains. That each empty rectangle carries exactly one holomorphic disk modulo translation is
analytic and is not formalized here.

## Main definitions

* `TauCeti.GridDiagram.partiallyBlockedValues`: the values of the variables of the markings for
  the differential blocked at the columns of `S`.
* `TauCeti.GridDiagram.partiallyBlockedSpecialization`: specializing the coefficients of a chain of
  grid states at `V_s = 0` for `s ∈ S`, as a chain of generators.
* `TauCeti.GridDiagram.partiallyBlockedHomologyEquivHomologyAevalFullDifferential`: partially
  blocked grid homology is the homology of the full differential at these values.

## Main results

* `TauCeti.GridDiagram.aeval_partiallyBlockedValues_fullCoefficient`: the specialized full
  coefficients are the unblocked grid coefficients with the variables of `S` set to `0`.
* `TauCeti.GridDiagram.ker_partiallyBlockedSpecialization`: the specialization kills exactly the
  chains blocked at `S`.
* `TauCeti.GridDiagram.partiallyBlockedSpecialization_comp_unblockedDifferential`: it intertwines
  `∂⁻` with the full differential at the partially blocked values.
* `TauCeti.GridDiagram.finrank_hatHomology_eq_two_pow_sub_componentCount_mul`: for a link grid of
  size `n` with `ℓ` components, the hat homology has `2 ^ (n - ℓ)` times the dimension of the
  homology at the values blocking one column of each component.
* `TauCeti.GridDiagram.finrank_homology_aevalFullDifferential_partiallyBlockedValues_eq_of_bijOn`:
  that dimension does not depend on the blocked columns.
* `X_smul_homology_aevalFullDifferential_partiallyBlockedValues_eq_zero`: the variable of a column
  on the link component of a blocked column acts by zero on the homology.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691),
  Theorem 1.1 and §2–3, identifying the complexes of the multi-pointed Heegaard diagram of a grid
  diagram of a link with the grid complexes, with one factor `V` for each extra pair of
  basepoints.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys
  and Monographs **208**, AMS (2015), §8.2, for simply blocked grid homology of a link and the
  relation `GH~ ≅ G-hat ⊗ W^{n-ℓ}`.
-/

public section

open MvPolynomial Module

namespace TauCeti

namespace GridDiagram

variable {n : ℕ}

local notation "F" => ZMod 2

/-- The coefficient map `𝔽₂[V_0, …, V_{n-1}] → 𝔽₂[V_c | c ∉ S]` setting the variables of the
columns of `S` to zero. -/
local notation "κ" S =>
  (killCompl (R := ZMod 2) (Subtype.val_injective (p := fun c : Fin n => c ∉ S)))

section Values

/-- The **values of the variables of the markings for the differential blocked at the columns of
`S`**: the variable `V_c` at the `O`-marking of a column `c ∉ S`, and `0` at the `O`-marking of a
column of `S` and at every `X`-marking. It is the value `V_c` at the `O`-marking of column `c` and
`0` at the `X`-markings, followed by setting `V_s = 0` for `s ∈ S`
(`TauCeti.GridDiagram.partiallyBlockedValues_apply`). -/
noncomputable def partiallyBlockedValues (S : Finset (Fin n)) :
    Fin n ⊕ Fin n → MvPolynomial {c : Fin n // c ∉ S} F :=
  fun b => (κ S) (Sum.elim MvPolynomial.X 0 b)

/-- The partially blocked value of a marking is its value with `X = 0`, with `V_s` then set to `0`
for `s ∈ S`. -/
theorem partiallyBlockedValues_apply (S : Finset (Fin n)) (b : Fin n ⊕ Fin n) :
    partiallyBlockedValues S b = (κ S) (Sum.elim MvPolynomial.X 0 b) :=
  (rfl)

/-- The `O`-marking of a column outside `S` keeps its variable. -/
@[simp]
theorem partiallyBlockedValues_inl_of_notMem {S : Finset (Fin n)} {c : Fin n} (h : c ∉ S) :
    partiallyBlockedValues S (Sum.inl c) = MvPolynomial.X ⟨c, h⟩ := by
  rw [partiallyBlockedValues_apply, Sum.elim_inl,
    ← rename_X (R := ZMod 2) (Subtype.val : {c : Fin n // c ∉ S} → Fin n) ⟨c, h⟩,
    killCompl_rename_app]

/-- The `O`-marking of a column of `S` has value `0`. -/
@[simp]
theorem partiallyBlockedValues_inl_of_mem {S : Finset (Fin n)} {c : Fin n} (h : c ∈ S) :
    partiallyBlockedValues S (Sum.inl c) = 0 := by
  rw [partiallyBlockedValues_apply, Sum.elim_inl]
  exact killCompl_X_of_notMem_range _ (by simpa using h)

/-- Every `X`-marking has value `0`. -/
@[simp]
theorem partiallyBlockedValues_inr (S : Finset (Fin n)) (c : Fin n) :
    partiallyBlockedValues S (Sum.inr c) = 0 := by
  rw [partiallyBlockedValues_apply, Sum.elim_inr, Pi.zero_apply, map_zero]

/-- Evaluating at the partially blocked values is evaluating with `X = 0`, then setting `V_s = 0`
for `s ∈ S`. -/
theorem aeval_partiallyBlockedValues (S : Finset (Fin n))
    (p : MvPolynomial (Fin n ⊕ Fin n) F) :
    aeval (partiallyBlockedValues S) p = (κ S) (aeval (Sum.elim MvPolynomial.X 0) p) := by
  rw [comp_aeval_apply]
  exact congrArg (fun g => aeval g p) (funext (partiallyBlockedValues_apply S))

end Values

variable [NeZero n] (G : GridDiagram n) (S : Finset (Fin n))

/-- The coefficient ring `𝔽₂[V_c | c ∉ S]` of the partially blocked differential. -/
local notation "A" => MvPolynomial {c : Fin n // c ∉ S} F

/-- The full differential of the Heegaard diagram of `G` at the partially blocked values. -/
local notation "D" => G.heegaardRegionSystem.aevalFullDifferential 1 (partiallyBlockedValues S)

/-- **The partially blocked grid differential counts the index-one domains avoiding the
`X`-markings and the `O`-markings of `S`.** In the full coefficient of the Heegaard diagram of a
grid diagram from `x` to `y`, set the variables of the `X`-markings and of the `O`-markings of the
columns of `S` to `0`, keeping the variables of the other `O`-markings. The result is the
coefficient of the unblocked grid differential `∂⁻` with the variables of `S` set to `0`. -/
@[simp]
theorem aeval_partiallyBlockedValues_fullCoefficient (x y : GridState n) :
    aeval (partiallyBlockedValues S)
        (G.heegaardRegionSystem.fullCoefficient 1 (G.gridStateEquivGenerator x)
          (G.gridStateEquivGenerator y)) =
      (κ S) (G.unblockedCoefficient F x y) := by
  rw [aeval_partiallyBlockedValues, aeval_sumElim_X_zero_fullCoefficient]

section Specialization

/-- **Specializing a chain of grid states at the partially blocked values.** The `𝔽₂`-linear map
from `GC⁻` to the chains of generators of the Heegaard diagram over `𝔽₂[V_c | c ∉ S]` that sets
the variables of the columns of `S` to `0` in every coefficient and identifies grid states with
generators (`TauCeti.GridDiagram.gridStateEquivGenerator`). -/
noncomputable def partiallyBlockedSpecialization :
    GridChainMinus F n →ₗ[F] G.heegaardRegionSystem.Generator →₀ A :=
  (Finsupp.domLCongr (M := A) (R := F) G.gridStateEquivGenerator).toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (κ S).toLinearMap

/-- The coefficient of the generator of a grid state `x` in the specialization of a chain `c` is
the coefficient of `x` in `c` with the variables of `S` set to `0`. -/
@[simp]
theorem partiallyBlockedSpecialization_apply (c : GridChainMinus F n) (x : GridState n) :
    G.partiallyBlockedSpecialization S c (G.gridStateEquivGenerator x) = (κ S) (c x) := by
  simp [partiallyBlockedSpecialization, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The specialization of a chain of grid states is the chain of generators of its coefficientwise
specialization at `V_s = 0` for `s ∈ S`. -/
theorem partiallyBlockedSpecialization_eq_equivMapDomain (c : GridChainMinus F n) :
    G.partiallyBlockedSpecialization S c =
      Finsupp.equivMapDomain G.gridStateEquivGenerator (Finsupp.mapRange (κ S) (map_zero _) c) :=
  Finsupp.ext fun g => by
    obtain ⟨x, rfl⟩ := G.gridStateEquivGenerator.surjective g
    simp [Finsupp.equivMapDomain_apply]

/-- Every chain of generators over `𝔽₂[V_c | c ∉ S]` is the specialization of a chain of grid
states. -/
theorem partiallyBlockedSpecialization_surjective :
    Function.Surjective (G.partiallyBlockedSpecialization S) := by
  refine (Finsupp.domLCongr (M := A) (R := F) G.gridStateEquivGenerator).surjective.comp ?_
  exact Finsupp.mapRange_surjective _ (map_zero _)
    fun p => ⟨rename Subtype.val p, killCompl_rename_app _ p⟩

/-- **The specialization kills exactly the chains blocked at `S`**: those whose coefficients lie
in the ideal generated by the variables of the columns of `S`. -/
theorem ker_partiallyBlockedSpecialization :
    LinearMap.ker (G.partiallyBlockedSpecialization S) =
      (blockedChains F S).restrictScalars F := by
  have hκ (p : MvPolynomial (Fin n) F) :
      (κ S) p = 0 ↔ p ∈ Ideal.span (MvPolynomial.X '' (S : Set (Fin n))) :=
    SetLike.ext_iff.1 (ker_killCompl_subtype (R := F) (S : Set (Fin n))) p
  ext c
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_blockedChains_iff]
  refine ⟨fun h x => (hκ _).1 ?_, fun h => Finsupp.ext fun g => ?_⟩
  · rw [← partiallyBlockedSpecialization_apply, h, Finsupp.coe_zero, Pi.zero_apply]
  · obtain ⟨x, rfl⟩ := G.gridStateEquivGenerator.surjective g
    rw [partiallyBlockedSpecialization_apply, Finsupp.coe_zero, Pi.zero_apply, hκ]
    exact h x

/-- **The partially blocked grid differential is the Heegaard Floer differential with `X = 0` and
`V_s = 0` for `s ∈ S`.** Specializing the coefficients of grid chains at the partially blocked
values intertwines the unblocked grid differential `∂⁻` with the full differential of the
Heegaard diagram of `G` at these values. -/
theorem partiallyBlockedSpecialization_comp_unblockedDifferential :
    G.partiallyBlockedSpecialization S ∘ₗ (G.unblockedDifferential F).restrictScalars F =
      (D).restrictScalars F ∘ₗ G.partiallyBlockedSpecialization S := by
  refine LinearMap.ext fun c => Finsupp.ext fun g => ?_
  obtain ⟨y, rfl⟩ := G.gridStateEquivGenerator.surjective g
  simp [partiallyBlockedSpecialization_eq_equivMapDomain, unblockedDifferential_apply_apply,
    HeegaardRegionSystem.aevalFullDifferential_apply, Finsupp.sum_equivMapDomain,
    Finsupp.sum_mapRange_index, map_finsuppSum, Finsupp.equivMapDomain_apply]

/-- The full differential at the partially blocked values of the specialization of a chain `c` is
the specialization of the unblocked grid differential of `c`. -/
@[simp]
theorem aevalFullDifferential_partiallyBlockedValues_partiallyBlockedSpecialization
    (c : GridChainMinus F n) :
    D (G.partiallyBlockedSpecialization S c) =
      G.partiallyBlockedSpecialization S (G.unblockedDifferential F c) :=
  (LinearMap.congr_fun (G.partiallyBlockedSpecialization_comp_unblockedDifferential S) c).symm

/-- Specialization turns multiplication by the variable `V_t` of a column `t ∉ S` into
multiplication by its variable in `𝔽₂[V_c | c ∉ S]`. -/
@[simp]
theorem partiallyBlockedSpecialization_X_smul (t : {c : Fin n // c ∉ S}) (c : GridChainMinus F n) :
    G.partiallyBlockedSpecialization S ((MvPolynomial.X t.val : MvPolynomial (Fin n) F) • c) =
      (MvPolynomial.X t : A) • G.partiallyBlockedSpecialization S c := by
  refine Finsupp.ext fun g => ?_
  obtain ⟨x, rfl⟩ := G.gridStateEquivGenerator.surjective g
  simp only [partiallyBlockedSpecialization_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
  rw [← rename_X (R := ZMod 2) Subtype.val t, killCompl_rename_app]

/-- The specialization of a chain is a cycle of the full differential at the partially blocked
values exactly when the boundary of the chain is blocked at `S`. -/
theorem partiallyBlockedSpecialization_mem_ker_iff {c : GridChainMinus F n} :
    G.partiallyBlockedSpecialization S c ∈ LinearMap.ker D ↔
      G.unblockedDifferential F c ∈ blockedChains F S := by
  rw [LinearMap.mem_ker,
    aevalFullDifferential_partiallyBlockedValues_partiallyBlockedSpecialization,
    ← LinearMap.mem_ker, ker_partiallyBlockedSpecialization, Submodule.restrictScalars_mem]

/-- The specialization of a chain whose boundary is blocked at `S` is a cycle of the full
differential at the partially blocked values. -/
theorem partiallyBlockedSpecialization_mem_ker {c : GridChainMinus F n}
    (hc : G.unblockedDifferential F c ∈ blockedChains F S) :
    G.partiallyBlockedSpecialization S c ∈ LinearMap.ker D :=
  (G.partiallyBlockedSpecialization_mem_ker_iff S).2 hc

/-- **The full differential at the partially blocked values squares to zero** for the Heegaard
diagram of a grid diagram, by the unblocked grid complex: specialization is surjective and
intertwines it with `∂⁻`. -/
theorem aevalFullDifferential_partiallyBlockedValues_comp_self_eq_zero : D ∘ₗ D = 0 := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨c, rfl⟩ := G.partiallyBlockedSpecialization_surjective S w
  simpa using
    congr(G.partiallyBlockedSpecialization S ($(G.unblockedDifferential_comp_self_eq_zero F) c))

end Specialization

section Homology

/-- **Partially blocked grid homology is the homology of the Heegaard diagram at the partially
blocked values.** Specializing the coefficients at `V_s = 0` for `s ∈ S` identifies the homology
of `GC⁻` modulo the chains blocked at `S` with the homology of the full differential of the
Heegaard diagram of `G`, with the variables of the `X`-markings and of the `O`-markings of `S` set
to `0` and those of the other `O`-markings kept, as `𝔽₂`-vector spaces. -/
noncomputable def partiallyBlockedHomologyEquivHomologyAevalFullDifferential :
    G.partiallyBlockedHomology S ≃ₗ[F]
      (D).homology (G.aevalFullDifferential_partiallyBlockedValues_comp_self_eq_zero S) :=
  (LinearMap.quotientHomologyEquivOfSurjective
    (G.restrictScalars_unblockedDifferential_comp_self_eq_zero F)
    (G.blockedChains_le_comap_unblockedDifferential S) _
    (G.partiallyBlockedSpecialization S) (G.partiallyBlockedSpecialization_surjective S)
    (G.ker_partiallyBlockedSpecialization S)
    (G.partiallyBlockedSpecialization_comp_unblockedDifferential S)).trans
    ((D).homologyRestrictScalarsEquiv F
      (G.aevalFullDifferential_partiallyBlockedValues_comp_self_eq_zero S))

/-- The identification sends the class of a chain `c` whose boundary is blocked at `S` to the
class of its specialization. -/
@[simp]
theorem partiallyBlockedHomologyEquivHomologyAevalFullDifferential_mk (c : GridChainMinus F n)
    (hc : G.unblockedDifferential F c ∈ blockedChains F S) :
    G.partiallyBlockedHomologyEquivHomologyAevalFullDifferential S
        (Submodule.Quotient.mk
          ⟨Submodule.Quotient.mk c, (Submodule.mk_mem_ker_mapQ_iff c).mpr hc⟩) =
      Submodule.Quotient.mk
        ⟨G.partiallyBlockedSpecialization S c, G.partiallyBlockedSpecialization_mem_ker S hc⟩ := by
  rw [partiallyBlockedHomologyEquivHomologyAevalFullDifferential, LinearEquiv.trans_apply,
    LinearMap.quotientHomologyEquivOfSurjective_mk
      (G.restrictScalars_unblockedDifferential_comp_self_eq_zero F)
      (G.blockedChains_le_comap_unblockedDifferential S)
      _ _ (G.partiallyBlockedSpecialization_surjective S)
      (G.ker_partiallyBlockedSpecialization S)
      (G.partiallyBlockedSpecialization_comp_unblockedDifferential S) c hc,
    LinearMap.homologyRestrictScalarsEquiv_mk]

/-- The inverse identification sends the class of the specialization of a chain `c` to the class
of `c`. -/
@[simp]
theorem partiallyBlockedHomologyEquivHomologyAevalFullDifferential_symm_mk
    (c : GridChainMinus F n) (hc : G.partiallyBlockedSpecialization S c ∈ LinearMap.ker D) :
    (G.partiallyBlockedHomologyEquivHomologyAevalFullDifferential S).symm
        (Submodule.Quotient.mk ⟨G.partiallyBlockedSpecialization S c, hc⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk c, (Submodule.mk_mem_ker_mapQ_iff c).mpr
        ((G.partiallyBlockedSpecialization_mem_ker_iff S).1 hc)⟩ := by
  rw [LinearEquiv.symm_apply_eq, partiallyBlockedHomologyEquivHomologyAevalFullDifferential_mk _ _ _
    ((G.partiallyBlockedSpecialization_mem_ker_iff S).1 hc)]

/-- **The variables act by zero on the homology at the partially blocked values.** If a column
`t ∉ S` lies on the link component of a column of `S`, multiplication by its variable `V_t` is zero
on the homology of the full differential at the partially blocked values: `V_t` is chain homotopic
to the variable of the blocked column, which is zero. So when `S` meets every component, the
homology is a module over `𝔽₂[V_c | c ∉ S]` on which every variable acts by zero, as on the
simply blocked grid homology of the link. -/
theorem X_smul_homology_aevalFullDifferential_partiallyBlockedValues_eq_zero
    {t : {c : Fin n // c ∉ S}} {i : Fin n} (hti : G.componentPerm.SameCycle t i) (hi : i ∈ S)
    (z : (D).homology (G.aevalFullDifferential_partiallyBlockedValues_comp_self_eq_zero S)) :
    (MvPolynomial.X t : A) • z = 0 := by
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨c, rfl⟩ := G.partiallyBlockedSpecialization_surjective S w
  have hc := (G.partiallyBlockedSpecialization_mem_ker_iff S).1 hw
  have hXc := G.unblockedDifferential_smul_mem_blockedChains (MvPolynomial.X t.val) hc
  -- Transport the vanishing of the class of `V_t • c` in partially blocked homology.
  calc (MvPolynomial.X t : A) • Submodule.Quotient.mk ⟨G.partiallyBlockedSpecialization S c, hw⟩
      = Submodule.Quotient.mk ⟨G.partiallyBlockedSpecialization S (MvPolynomial.X t.val • c),
          G.partiallyBlockedSpecialization_mem_ker S hXc⟩ := by
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        ext1
        exact (G.partiallyBlockedSpecialization_X_smul S t c).symm
    _ = G.partiallyBlockedHomologyEquivHomologyAevalFullDifferential S
          (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (MvPolynomial.X t.val • c),
            (Submodule.mk_mem_ker_mapQ_iff _).mpr hXc⟩) :=
        (G.partiallyBlockedHomologyEquivHomologyAevalFullDifferential_mk S _ hXc).symm
    _ = 0 := by
        rw [← LinearMap.quotientHomologyClass_def, G.quotientHomologyClass_X_smul_eq_zero hti hi hc,
          map_zero]
        exact hXc

/-- **The hat homology of a link grid is `2 ^ (n - ℓ)` copies of the homology at the partially
blocked values.** For a grid diagram of size `n` presenting an `ℓ`-component link and a set `S`
containing exactly one column of each component, the hat homology of its Heegaard diagram, which
sets every variable to `0`, has `2 ^ (n - ℓ)` times the dimension of the homology at the values
blocking the columns of `S`, which keeps the variables of the other `O`-markings: the factor
`W ^ (n - ℓ)` of the extra pairs of basepoints. -/
theorem finrank_hatHomology_eq_two_pow_sub_componentCount_mul
    (hS : Set.BijOn G.componentOfColumn S Set.univ) :
    finrank F (G.heegaardRegionSystem.hatHomology 1 G.hatDifferential_comp_self_eq_zero) =
      2 ^ (n - G.componentCount) * finrank F
        ((D).homology (G.aevalFullDifferential_partiallyBlockedValues_comp_self_eq_zero S)) := by
  rw [finrank_hatHomology, G.finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul hS,
    (G.partiallyBlockedHomologyEquivHomologyAevalFullDifferential S).finrank_eq]

/-- **The dimension of the homology at the partially blocked values does not depend on the
blocked columns.** For a link grid, any two sets `S` and `S'` containing exactly one column of each
component give homologies of the full differential at the partially blocked values of the same
dimension over `𝔽₂`. -/
theorem finrank_homology_aevalFullDifferential_partiallyBlockedValues_eq_of_bijOn
    {S S' : Finset (Fin n)} (hS : Set.BijOn G.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G.componentOfColumn S' Set.univ) :
    finrank F ((G.heegaardRegionSystem.aevalFullDifferential 1
        (partiallyBlockedValues S)).homology
          (G.aevalFullDifferential_partiallyBlockedValues_comp_self_eq_zero S)) =
      finrank F ((G.heegaardRegionSystem.aevalFullDifferential 1
        (partiallyBlockedValues S')).homology
          (G.aevalFullDifferential_partiallyBlockedValues_comp_self_eq_zero S')) := by
  rw [← (G.partiallyBlockedHomologyEquivHomologyAevalFullDifferential S).finrank_eq,
    ← (G.partiallyBlockedHomologyEquivHomologyAevalFullDifferential S').finrank_eq,
    G.finrank_partiallyBlockedHomology_eq_of_bijOn hS hS']

end Homology

end GridDiagram

end TauCeti
