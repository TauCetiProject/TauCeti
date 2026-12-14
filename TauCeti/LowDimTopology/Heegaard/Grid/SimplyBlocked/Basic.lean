/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.PartiallyBlocked.Basic
public import TauCeti.KnotTheory.Grid.Homology.SimplyBlocked.Invariance
public import TauCeti.LowDimTopology.Heegaard.Grid.Hat.Homology
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# The simply blocked grid complex is a Heegaard Floer domain count

Let `G` be an `n × n` grid diagram and `H` its multi-pointed genus-one Heegaard diagram
(`TauCeti.GridDiagram.heegaardRegionSystem`), whose basepoints are the `n` markings `O`, the
`w`'s, and the `n` markings `X`, the `z`'s, with Euler characteristic `1` on every square. The full
differential of `H` (`TauCeti.HeegaardRegionSystem.fullDifferential`) records the multiplicity of
a counted domain at each marking by its own variable. Setting the variables of the `X`-markings to
`1` or to `0` gives the filtered and the unblocked grid complexes, and the hat differential, which
counts the domains avoiding every basepoint, is the fully blocked grid differential (see
`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential` and
`TauCeti.LowDimTopology.Heegaard.Grid.Hat.Homology`).

This file treats the single-variable hat specialization. Fix a column `i`. Setting the variables of
the `X`-markings to `0`, the variable of the `O`-marking of column `i` to `0`, and keeping the
variable `V_c` of the `O`-marking of every other column `c`
(`TauCeti.GridDiagram.simplyBlockedValues`) keeps exactly the empty rectangles covering no
`X`-marking and not the `O`-marking of column `i`. So, under the identification of grid states with
generators, the specialized full differential is the simply blocked grid differential, an
endomorphism of the free module over `𝔽₂[V_c | c ≠ i]` on the generators
(`TauCeti.GridDiagram.aevalFullDifferential_simplyBlockedValues_comp_domLCongr`), and its homology
is the homology of the one-variable specialization of `GC⁻`, the simply blocked grid homology
`G-hat` for a knot grid
(`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology`).

For a knot grid of size `n`, the hat homology is `2 ^ (n - 1)` copies of the homology at the simply
blocked values (`TauCeti.GridDiagram.IsKnot.finrank_hatHomology_eq_two_pow_mul`), and unlike the
hat homology the latter has a dimension invariant under grid moves, without normalization
(`GridDiagram.IsKnot.finrank_homology_aevalFullDifferential_simplyBlockedValues_eq_of_movesTo`).
For a `2 × 2` grid diagram, which presents the unknot, it is one-dimensional while the hat homology
is two-dimensional
(`TauCeti.GridDiagram.finrank_homology_aevalFullDifferential_simplyBlockedValues_of_two`). This is
the factor `V ^ (n - 1)` of the comparison of Manolescu, Ozsváth and Sarkar, read on the domain
counts of the Heegaard diagram: the single-variable hat and the hat specializations are different
complexes, related by that factor.

The comparison is combinatorial: it identifies complexes whose differentials count index-one
domains. That each empty rectangle carries exactly one holomorphic disk modulo translation is
analytic and is not formalized here.

## Main definitions

* `TauCeti.GridDiagram.simplyBlockedValues`: the values of the variables of the markings for the
  simply blocked differential.
* `TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivSimplyBlockedDifferentialHomology`: the
  homology of the specialized full differential is the homology of the simply blocked grid
  differential.
* `TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology`: the
  homology of the specialized full differential is the homology of the one-variable
  specialization of `GC⁻`, as a module over `𝔽₂[V_c | c ≠ i]`.
* `TauCeti.GridDiagram.simplyBlockedValuesHomologyEquiv`: the same identification over `𝔽₂`, with
  the coefficient action of `ModuleCat.restrictScalars` on the target. Its compatibility with the
  `(O-Maslov, Alexander)` bigradings is in
  `TauCeti.LowDimTopology.Heegaard.Grid.SimplyBlocked.Grading`.

## Main results

* `TauCeti.GridDiagram.aeval_simplyBlockedValues_fullCoefficient`: the specialized full
  coefficients are the simply blocked grid coefficients.
* `TauCeti.GridDiagram.mapRange_aeval_simplyBlockedValues_fullDifferential` and
  `TauCeti.GridDiagram.aevalFullDifferential_simplyBlockedValues_comp_domLCongr`: the specialized
  full differential is the simply blocked grid differential.
* `TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology_mk` and
  its inverse form
  `aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology_symm_homologyClass`: the
  identification on classes of cycles.
* `TauCeti.GridDiagram.finrank_homology_aevalFullDifferential_simplyBlockedValues`: its homology
  has the dimension of the one-variable specialization of `GC⁻` over `𝔽₂`.
* `TauCeti.GridDiagram.IsKnot.finrank_hatHomology_eq_two_pow_mul`: for a knot grid the hat
  homology has `2 ^ (n - 1)` times that dimension.
* `GridDiagram.IsKnot.finrank_homology_aevalFullDifferential_simplyBlockedValues_eq_of_movesTo`:
  for knot grids related by grid moves, the dimensions agree, whatever the blocked columns.
* `TauCeti.GridDiagram.finrank_homology_aevalFullDifferential_simplyBlockedValues_of_two`: for a
  `2 × 2` grid diagram the dimension is `1`.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691),
  Theorem 1.1 and §2, identifying the complexes of the multi-pointed Heegaard diagram of a grid
  diagram with the grid complexes, with the factor `V^{n-1}` in bidegrees `(0, 0)` and `(-1, -1)`.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys
  and Monographs **208**, AMS (2015), §4.6, for the simply blocked grid complex and the relation
  `GH~ ≅ G-hat ⊗ W^{n-1}`.
-/

public section

open MvPolynomial Module

namespace TauCeti

namespace GridDiagram

variable {n : ℕ}

section Values

/-- The **values of the variables of the markings for the simply blocked differential**, for the
blocked column `i`: the variable `V_c` at the `O`-marking of a column `c ≠ i`, and `0` at the
`O`-marking of column `i` and at every `X`-marking. It is the value `V_c` at the `O`-marking of
column `c` and `0` at the `X`-markings, followed by setting `V_i = 0`
(`TauCeti.GridDiagram.simplyBlockedValues_apply`). -/
noncomputable def simplyBlockedValues (i : Fin n) :
    Fin n ⊕ Fin n → MvPolynomial {c : Fin n // c ≠ i} (ZMod 2) :=
  fun b => simplyBlockedRingHom (ZMod 2) i (Sum.elim MvPolynomial.X 0 b)

/-- The simply blocked value of a marking is its value with `X = 0`, with `V_i` then set to `0`. -/
theorem simplyBlockedValues_apply (i : Fin n) (b : Fin n ⊕ Fin n) :
    simplyBlockedValues i b = simplyBlockedRingHom (ZMod 2) i (Sum.elim MvPolynomial.X 0 b) :=
  (rfl)

/-- The `O`-marking of a column other than the blocked one keeps its variable. -/
@[simp]
theorem simplyBlockedValues_inl_of_ne {i c : Fin n} (h : c ≠ i) :
    simplyBlockedValues i (Sum.inl c) = MvPolynomial.X ⟨c, h⟩ := by
  rw [simplyBlockedValues_apply, Sum.elim_inl, simplyBlockedRingHom_apply,
    ← rename_X (R := ZMod 2) (Subtype.val : {c : Fin n // c ≠ i} → Fin n) ⟨c, h⟩,
    killCompl_rename_app]

/-- The `O`-marking of the blocked column has value `0`. -/
@[simp]
theorem simplyBlockedValues_inl_self (i : Fin n) : simplyBlockedValues i (Sum.inl i) = 0 := by
  rw [simplyBlockedValues_apply, Sum.elim_inl, simplyBlockedRingHom_X_eq_zero]

/-- Every `X`-marking has value `0`. -/
@[simp]
theorem simplyBlockedValues_inr (i c : Fin n) : simplyBlockedValues i (Sum.inr c) = 0 := by
  rw [simplyBlockedValues_apply, Sum.elim_inr, Pi.zero_apply, map_zero]

/-- Evaluating at the simply blocked values is evaluating with `X = 0`, then setting `V_i = 0`. -/
theorem aeval_simplyBlockedValues (i : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) (ZMod 2)) :
    aeval (simplyBlockedValues i) p =
      simplyBlockedRingHom (ZMod 2) i (aeval (Sum.elim MvPolynomial.X 0) p) := by
  rw [simplyBlockedRingHom_apply, comp_aeval_apply]
  exact congrArg (fun g => aeval g p) (funext fun b => by
    rw [simplyBlockedValues_apply, simplyBlockedRingHom_apply])

end Values

variable [NeZero n] (G : GridDiagram n) (i : Fin n)

/-- The coefficient ring `𝔽₂[V_c | c ≠ i]` of the simply blocked differential. -/
local notation "A" => MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over
`𝔽₂[V_c | c ≠ i]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G)

section Coefficients

/-- **The simply blocked grid differential counts the index-one domains avoiding the `X`-markings
and one `O`-marking.** In the full coefficient of the Heegaard diagram of a grid diagram from `x`
to `y`, set the variables of the `X`-markings and of the `O`-marking of column `i` to `0`, keeping
the variables of the other `O`-markings. The result is the coefficient of the simply blocked grid
differential: the sum, over the empty rectangles from `x` to `y` covering no `X`-marking and not
the `O`-marking of column `i`, of the product of the variables of the `O`-markings they cover. -/
@[simp]
theorem aeval_simplyBlockedValues_fullCoefficient (x y : GridState n) :
    aeval (simplyBlockedValues i)
        (G.heegaardRegionSystem.fullCoefficient 1 (G.gridStateEquivGenerator x)
          (G.gridStateEquivGenerator y)) =
      G.simplyBlockedCoefficient (ZMod 2) i x y := by
  rw [aeval_simplyBlockedValues, aeval_sumElim_X_zero_fullCoefficient,
    simplyBlockedRingHom_unblockedCoefficient]

end Coefficients

section Differentials

/-- **The simply blocked grid differential is the Heegaard Floer differential with `X = 0` and
`V_i = 0`.** Under the identification of grid states with the generators of the Heegaard diagram
of a grid diagram, specializing the coefficients of a chain at the simply blocked values
intertwines the full differential of the diagram with the simply blocked grid differential. -/
theorem mapRange_aeval_simplyBlockedValues_fullDifferential
    (c : GridState n →₀ MvPolynomial (Fin n ⊕ Fin n) (ZMod 2)) :
    Finsupp.mapRange (aeval (simplyBlockedValues i)) (map_zero _)
        (G.heegaardRegionSystem.fullDifferential 1
          (Finsupp.equivMapDomain G.gridStateEquivGenerator c)) =
      Finsupp.equivMapDomain G.gridStateEquivGenerator
        (G.simplyBlockedDifferential (ZMod 2) i
          (Finsupp.mapRange (aeval (simplyBlockedValues i)) (map_zero _) c)) := by
  -- Specialize with `X = 0` first, where the unblocked grid differential appears, then set
  -- `V_i = 0`.
  have hc : Finsupp.mapRange (aeval (simplyBlockedValues i)) (map_zero _) c =
      simplyBlockedSpecialization (ZMod 2) i
        (Finsupp.mapRange (aeval (Sum.elim MvPolynomial.X 0)) (map_zero _) c) :=
    Finsupp.ext fun x => by
      rw [Finsupp.mapRange_apply, simplyBlockedSpecialization_apply, Finsupp.mapRange_apply,
        aeval_simplyBlockedValues, simplyBlockedRingHom_apply]
  refine Finsupp.ext fun g => ?_
  obtain ⟨y, rfl⟩ := G.gridStateEquivGenerator.surjective g
  have h := congr($(G.mapRange_aeval_sumElim_X_zero_fullDifferential c)
    (G.gridStateEquivGenerator y))
  simp only [Finsupp.mapRange_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at h ⊢
  rw [hc, ← simplyBlockedSpecialization_unblockedDifferential, simplyBlockedSpecialization_apply,
    ← h, aeval_simplyBlockedValues, simplyBlockedRingHom_apply]

/-- **The simply blocked grid differential is the full differential at the simply blocked
values.** Under the identification of grid states with generators, the full differential of the
Heegaard diagram of a grid diagram, with the variables of the `X`-markings and of the `O`-marking
of column `i` set to `0` and those of the other `O`-markings kept, is the simply blocked grid
differential. -/
theorem aevalFullDifferential_simplyBlockedValues_comp_domLCongr :
    G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i) ∘ₗ (ι).toLinearMap =
      (ι).toLinearMap ∘ₗ G.simplyBlockedDifferential (ZMod 2) i := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun g => ?_
  obtain ⟨y, rfl⟩ := G.gridStateEquivGenerator.surjective g
  simp [Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The full differential at the simply blocked values of the chain of generators of a chain of
grid states `c` is the chain of generators of the simply blocked differential of `c`. -/
theorem aevalFullDifferential_simplyBlockedValues_domLCongr (c : GridChainHat (ZMod 2) n i) :
    G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i) (ι c) =
      ι (G.simplyBlockedDifferential (ZMod 2) i c) :=
  LinearMap.congr_fun (G.aevalFullDifferential_simplyBlockedValues_comp_domLCongr i) c

/-- The inverse identification of chains of generators with chains of grid states intertwines the
full differential at the simply blocked values and the simply blocked grid differential. -/
theorem domLCongr_symm_comp_aevalFullDifferential_simplyBlockedValues :
    (ι).symm.toLinearMap ∘ₗ
        G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i) =
      G.simplyBlockedDifferential (ZMod 2) i ∘ₗ (ι).symm.toLinearMap := by
  rw [LinearEquiv.toLinearMap_symm_comp_eq, ← LinearMap.comp_assoc,
    LinearEquiv.eq_comp_toLinearMap_symm,
    G.aevalFullDifferential_simplyBlockedValues_comp_domLCongr i]

/-- **The full differential at the simply blocked values squares to zero** for the Heegaard
diagram of a grid diagram, by the simply blocked grid complex
(`TauCeti.GridDiagram.simplyBlockedDifferential_comp_self_eq_zero`). -/
theorem aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero :
    G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i) ∘ₗ
        G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i) = 0 :=
  ((ι).comp_self_eq_zero_iff_of_comp_eq
    (G.aevalFullDifferential_simplyBlockedValues_comp_domLCongr i).symm).2
      (G.simplyBlockedDifferential_comp_self_eq_zero (ZMod 2) i)

end Differentials

section Homology

/-- **The homology at the simply blocked values is the homology of the simply blocked
differential.** The identification of chains of generators with chains of grid states identifies
the homology of the full differential of the Heegaard diagram of a grid diagram at the simply
blocked values with the homology of the simply blocked grid differential, as a square-zero
endomorphism over `𝔽₂[V_c | c ≠ i]`. -/
noncomputable def aevalFullDifferentialHomologyEquivSimplyBlockedDifferentialHomology :
    (G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
        (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i) ≃ₗ[A]
      (G.simplyBlockedDifferential (ZMod 2) i).homology
        (G.simplyBlockedDifferential_comp_self_eq_zero (ZMod 2) i) :=
  (ι).symm.homologyEquiv (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)
    (G.simplyBlockedDifferential_comp_self_eq_zero (ZMod 2) i)
    (G.domLCongr_symm_comp_aevalFullDifferential_simplyBlockedValues i)

/-- The identification with the homology of the simply blocked differential sends the class of a
cycle `z` to the class of its chain of grid states. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivSimplyBlockedDifferentialHomology_mk
    (z : LinearMap.ker
      (G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i))) :
    G.aevalFullDifferentialHomologyEquivSimplyBlockedDifferentialHomology i
        (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(ι).symm z, LinearMap.map_mem_ker_of_comp_eq _
        (G.domLCongr_symm_comp_aevalFullDifferential_simplyBlockedValues i) z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ z

/-- The inverse identification sends the class of a cycle `c` of the simply blocked differential
to the class of its chain of generators. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivSimplyBlockedDifferentialHomology_symm_mk
    (c : LinearMap.ker (G.simplyBlockedDifferential (ZMod 2) i)) :
    (G.aevalFullDifferentialHomologyEquivSimplyBlockedDifferentialHomology i).symm
        (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨ι c, LinearMap.map_mem_ker_of_comp_eq _
        (G.aevalFullDifferential_simplyBlockedValues_comp_domLCongr i).symm c.property⟩ := by
  rw [LinearEquiv.symm_apply_eq,
    aevalFullDifferentialHomologyEquivSimplyBlockedDifferentialHomology_mk]
  simp only [LinearEquiv.symm_apply_apply]

/-- **The homology of the Heegaard diagram of a grid diagram at the simply blocked values is the
homology of the one-variable specialization of `GC⁻`.** Under the identification of grid states
with generators, the homology of the full differential with the variables of the `X`-markings and
of the `O`-marking of column `i` set to `0` and those of the other `O`-markings kept is the
homology of the specialization of the unblocked grid complex at `V_i = 0`, as a module over
`𝔽₂[V_c | c ≠ i]`. For a knot grid this is the simply blocked grid homology `G-hat(G)`
(`TauCeti.GridDiagram.IsKnot.simplyBlockedHomology`). -/
noncomputable def aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology :
    (G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
        (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i) ≃ₗ[A]
      (G.simplyBlockedComplex (ZMod 2) i).homology () :=
  (G.aevalFullDifferentialHomologyEquivSimplyBlockedDifferentialHomology i).trans
    ((G.simplyBlockedComplex (ZMod 2) i).moduleCatHomologyIso.toLinearEquiv.trans
      ((G.simplyBlockedChainEquiv (ZMod 2) i).homologyEquiv
        (G.simplyBlockedComplex (ZMod 2) i).hom_d_comp_hom_d
        (G.simplyBlockedDifferential_comp_self_eq_zero (ZMod 2) i)
        (LinearMap.ext (G.simplyBlockedChainEquiv_d (ZMod 2) i)))).symm

/-- The inverse identification sends the class in the homology of the one-variable specialization
of `GC⁻` of a cycle `z` (`TauCeti.GridDiagram.oneVariableSpecializationHomologyClass`, shortened
to `homologyClass` in the name to fit the line length) to the class of the chain of generators of
its chain of grid states. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology_symm_homologyClass
    (z : LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom) :
    (G.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology i).symm
        (G.oneVariableSpecializationHomologyClass (ZMod 2) i z) =
      Submodule.Quotient.mk ⟨ι (G.simplyBlockedChainEquiv (ZMod 2) i z),
        LinearMap.map_mem_ker_of_comp_eq _
          (G.aevalFullDifferential_simplyBlockedValues_comp_domLCongr i).symm
          ((G.mem_ker_simplyBlockedComplex_d_iff (ZMod 2) i z).1 z.property)⟩ := by
  simp only [aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  rw [CategoryTheory.Iso.toLinearEquiv_apply,
    HomologicalComplex.moduleCatHomologyIso_hom_moduleCatKerHomologyClass]
  simp

/-- The chain of grid states of a cycle of the full differential at the simply blocked values is a
cycle of the one-variable specialization of `GC⁻`. -/
theorem simplyBlockedChainEquiv_symm_domLCongr_symm_mem_ker
    {z : G.heegaardRegionSystem.Generator →₀ A}
    (hz : z ∈ LinearMap.ker
      (G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i))) :
    (G.simplyBlockedChainEquiv (ZMod 2) i).symm ((ι).symm z) ∈
      LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom := by
  rw [G.mem_ker_simplyBlockedComplex_d_iff, LinearEquiv.apply_symm_apply]
  exact LinearMap.mem_ker.1 (LinearMap.map_mem_ker_of_comp_eq _
    (G.domLCongr_symm_comp_aevalFullDifferential_simplyBlockedValues i) hz)

/-- The identification of the homology at the simply blocked values with the homology of the
one-variable specialization of `GC⁻` sends the class of a cycle `z` to the class of its chain of
grid states. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology_mk
    (z : LinearMap.ker
      (G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i))) :
    G.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology i
        (Submodule.Quotient.mk z) =
      G.oneVariableSpecializationHomologyClass (ZMod 2) i
        ⟨_, G.simplyBlockedChainEquiv_symm_domLCongr_symm_mem_ker i z.property⟩ := by
  rw [← LinearEquiv.eq_symm_apply,
    aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology_symm_homologyClass]
  simp only [LinearEquiv.apply_symm_apply]

/-- The identification of the homology at the simply blocked values with the homology of the
one-variable specialization of `GC⁻`
(`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology`),
viewed over `𝔽₂`: the target carries the coefficient action of `ModuleCat.restrictScalars` along
the constant polynomials, the one on which the `(O-Maslov, Alexander)` bigrading of `G-hat`
(`TauCeti.OddComponentGridDiagram.bigradedHatHomologyGrading`) lives. -/
noncomputable def simplyBlockedValuesHomologyEquiv :
    (G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
        (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i) ≃ₗ[ZMod 2]
      (ModuleCat.restrictScalars (C : ZMod 2 →+* A)).obj
        ((G.simplyBlockedComplex (ZMod 2) i).homology ()) where
  __ := (G.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology i).toAddEquiv
  -- The action of `a` on the target is that of the constant polynomial `C a`
  -- (`ModuleCat.restrictScalars.smul_def`), so linearity over `𝔽₂[V_c | c ≠ i]` applies.
  map_smul' a y := (congrArg _ (algebraMap_smul A a y).symm).trans
    ((G.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology i).map_smul _ y)

/-- `TauCeti.GridDiagram.simplyBlockedValuesHomologyEquiv` is the identification over
`𝔽₂[V_c | c ≠ i]` on underlying classes. -/
theorem simplyBlockedValuesHomologyEquiv_apply
    (y : (G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
      (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)) :
    G.simplyBlockedValuesHomologyEquiv i y =
      G.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology i y :=
  (rfl)

/-- The identification over `𝔽₂` sends the class of a cycle `z` to the class of its chain of grid
states. -/
@[simp]
theorem simplyBlockedValuesHomologyEquiv_mk
    (z : LinearMap.ker
      (G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i))) :
    G.simplyBlockedValuesHomologyEquiv i (Submodule.Quotient.mk z) =
      G.oneVariableSpecializationHomologyClass (ZMod 2) i
        ⟨_, G.simplyBlockedChainEquiv_symm_domLCongr_symm_mem_ker i z.property⟩ := by
  rw [simplyBlockedValuesHomologyEquiv_apply,
    aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology_mk]

/-- The inverse identification over `𝔽₂` sends the class in `G-hat` of a cycle `z` of grid states
to the class of the chain of generators of `z`. -/
@[simp]
theorem simplyBlockedValuesHomologyEquiv_symm_homologyClass
    (z : LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom) :
    (G.simplyBlockedValuesHomologyEquiv i).symm
        (G.oneVariableSpecializationHomologyClass (ZMod 2) i z) =
      Submodule.Quotient.mk ⟨ι (G.simplyBlockedChainEquiv (ZMod 2) i z),
        LinearMap.map_mem_ker_of_comp_eq _
          (G.aevalFullDifferential_simplyBlockedValues_comp_domLCongr i).symm
          ((G.mem_ker_simplyBlockedComplex_d_iff (ZMod 2) i z).1 z.property)⟩ :=
  G.aevalFullDifferentialHomologyEquivOneVariableSpecializationHomology_symm_homologyClass i z

/-- **The homology at the simply blocked values has the dimension of the one-variable
specialization of `GC⁻`.** Over `𝔽₂`, the homology of the full differential of the Heegaard
diagram of a grid diagram at the simply blocked values has the dimension of the homology of the
specialization of the unblocked grid complex at `V_i = 0`, which for a knot grid is `G-hat(G)`. -/
theorem finrank_homology_aevalFullDifferential_simplyBlockedValues :
    finrank (ZMod 2)
        ((G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
          (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)) =
      finrank (ZMod 2) ((ModuleCat.restrictScalars (C : ZMod 2 →+* A)).obj
        ((G.simplyBlockedComplex (ZMod 2) i).homology ())) :=
  (G.simplyBlockedValuesHomologyEquiv i).finrank_eq

/-- **The hat homology of a knot grid is `2 ^ (n - 1)` copies of the homology at the simply
blocked values.** For a knot grid diagram of size `n` and any blocked column `i`, the hat homology
of its Heegaard diagram, which sets every variable to `0`, has `2 ^ (n - 1)` times the dimension of
the homology at the simply blocked values, which keeps the variables of the `O`-markings other
than that of column `i`: the factor `V ^ (n - 1)` of the extra pairs of basepoints. -/
theorem IsKnot.finrank_hatHomology_eq_two_pow_mul {G : GridDiagram n} (hG : G.IsKnot)
    (i : Fin n) :
    finrank (ZMod 2) (G.heegaardRegionSystem.hatHomology 1 G.hatDifferential_comp_self_eq_zero) =
      2 ^ (n - 1) * finrank (ZMod 2)
        ((G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
          (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)) := by
  rw [finrank_hatHomology, hG.finrank_fullyBlockedHomology i,
    finrank_homology_aevalFullDifferential_simplyBlockedValues]

/-- **The homology at the simply blocked values of a `2 × 2` grid diagram is one-dimensional.** A
`2 × 2` grid diagram presents the unknot, whose hat knot Floer homology has dimension `1`. Unlike
the two-dimensional hat homology (`TauCeti.GridDiagram.finrank_hatHomology_of_two`), the homology
at the simply blocked values carries no factor of the extra pair of basepoints. -/
theorem finrank_homology_aevalFullDifferential_simplyBlockedValues_of_two (G : GridDiagram 2)
    (i : Fin 2) :
    finrank (ZMod 2)
        ((G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
          (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)) = 1 := by
  have h := G.isKnot_of_two.finrank_hatHomology_eq_two_pow_mul i
  rw [finrank_hatHomology_of_two] at h
  omega

/-- **The dimension of the homology at the simply blocked values is invariant under grid
moves.** If the knot grid diagrams `G` and `G'` are related by grid moves, the homologies of their
Heegaard diagrams at the simply blocked values have the same dimension over `𝔽₂`, for any choice
of the blocked columns `i` and `i'`. No normalization by the number of basepoints is needed, unlike
for the hat homology
(`TauCeti.OddComponentGridDiagram.two_pow_mul_finrank_hatHomology_eq_of_movesTo`). -/
theorem IsKnot.finrank_homology_aevalFullDifferential_simplyBlockedValues_eq_of_movesTo
    {m : ℕ} [NeZero m] {G : GridDiagram n} {G' : GridDiagram m} (hG : G.IsKnot)
    (h : G.MovesTo G') (i : Fin n) (i' : Fin m) :
    finrank (ZMod 2)
        ((G.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
          (G.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)) =
      finrank (ZMod 2)
        ((G'.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i')).homology
          (G'.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i')) := by
  obtain ⟨e, -⟩ := IsKnot.bigradedSimplyBlockedHomologyIsomorphic_def.1
    (hG.bigradedSimplyBlockedHomologyIsomorphic_of_movesTo (ZMod 2) (h.isKnot_iff.2 hG) h i i')
  rw [finrank_homology_aevalFullDifferential_simplyBlockedValues,
    finrank_homology_aevalFullDifferential_simplyBlockedValues, e.finrank_eq]

end Homology

end GridDiagram

end TauCeti
