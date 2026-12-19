/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.DiscreteValuationRing.SmithNormalForm
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Smith coordinates and quotients over the p-adic integers

The cyclic quotient factors of a normalized Smith form over `ℤ_[p]` have cardinalities
`p ^ a i` by `PadicInt.natCard_quotient_span`. Closed additive subgroups correspond to
submodules by `ClosedAddSubgroup.toPadicIntSubmodule`. The normalized Smith form comes from
`Submodule.exists_smith_normal_form_pow`. The coordinate and quotient equivalences are
continuous by `TauCeti.isModuleTopology_of_finite_of_compactSpace`, using
`Module.Basis.SmithNormalForm.quotientEquiv` for the algebraic quotient.

## Main results

* `ClosedAddSubgroup.exists_padicInt_smith_coordinates`: simultaneous continuous linear
  coordinates for a closed subgroup and the ambient product.
* `Module.Basis.SmithNormalForm.nonempty_continuousLinearEquiv_quotient_padicInt`: the
  continuous linear quotient decomposition into cyclic factors and a free factor.
* `Module.Basis.SmithNormalForm.natCard_torsion_quotient_padicInt`: the order of the
  torsion submodule.
-/

public section

namespace Module.Basis.SmithNormalForm

variable {p : ℕ} [Fact p.Prime] {M ι : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  {N : Submodule ℤ_[p] M} {r : ℕ}

/-- The torsion subgroup of the quotient by a normalized Smith submodule of a free p-adic
module has order `p ^ (∑ i, a i)`. In particular it is finite, including when the subgroup
does not have full rank. -/
theorem natCard_torsion_quotient_padicInt (snf : Basis.SmithNormalForm N ι r)
    (a : Fin r → ℕ) (ha : ∀ i, snf.a i = (p : ℤ_[p]) ^ a i) :
    Nat.card (Submodule.torsion ℤ_[p] (M ⧸ N)) = p ^ ∑ i, a i := by
  rw [snf.natCard_torsion_quotient]
  calc
    _ = ∏ i, p ^ a i := Finset.prod_congr rfl fun i _ ↦ by
      rw [PadicInt.natCard_quotient_span (snf.a_ne_zero i), ha i,
        PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]
    _ = _ := Finset.prod_pow_eq_pow_sum Finset.univ a p

end Module.Basis.SmithNormalForm

namespace ClosedAddSubgroup

open Module

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]

/-- **Simultaneous Smith coordinates of a closed subgroup of a finite p-adic product.**
There are continuous linear coordinates on the ambient product and on the submodule
defined by the subgroup, in which inclusion sends the `i`-th coordinate to its multiple
by `p ^ a i` in the coordinate `snf.f i`; all unused ambient coordinates are zero. -/
theorem exists_padicInt_smith_coordinates (H : ClosedAddSubgroup (ι → ℤ_[p])) :
    ∃ (r : ℕ) (snf : Basis.SmithNormalForm (H.toPadicIntSubmodule p).toSubmodule ι r)
      (a : Fin r → ℕ) (eM : (ι → ℤ_[p]) ≃L[ℤ_[p]] (ι → ℤ_[p]))
      (eS : (H.toPadicIntSubmodule p).toSubmodule ≃L[ℤ_[p]] (Fin r → ℤ_[p])),
      (∀ i, snf.a i = (p : ℤ_[p]) ^ a i) ∧
      ⇑eM = snf.bM.equivFun ∧ ⇑eS = snf.bN.equivFun ∧
      (∀ (x : (H.toPadicIntSubmodule p).toSubmodule) i,
        eM x.val (snf.f i) = (p : ℤ_[p]) ^ a i * eS x i) ∧
      (∀ (x : (H.toPadicIntSubmodule p).toSubmodule) j, j ∉ Set.range snf.f → eM x.val j = 0) := by
  classical
  let := Fintype.ofFinite ι
  let S := (H.toPadicIntSubmodule p).toSubmodule
  obtain ⟨r, snf, a, ha⟩ := S.exists_smith_normal_form_pow (Pi.basisFun ℤ_[p] ι)
    PadicInt.irreducible_p
  have : IsModuleTopology ℤ_[p] (ι → ℤ_[p]) :=
    TauCeti.isModuleTopology_of_finite_of_compactSpace
  have : IsModuleTopology ℤ_[p] S := TauCeti.isModuleTopology_of_finite_of_compactSpace
  let eM := snf.bM.equivFun.toContinuousLinearEquivOfIsModuleTopology
  let eS := snf.bN.equivFun.toContinuousLinearEquivOfIsModuleTopology
  refine ⟨r, snf, a, eM, eS, ha, ?_, ?_, ?_, ?_⟩
  · funext x
    simp [eM]
  · funext x
    simp [eS]
  · intro x i
    simp [eM, eS, ha, smul_eq_mul]
  · intro x j hj
    simpa [eM] using snf.repr_eq_zero_of_notMem_range x hj

end ClosedAddSubgroup

namespace Module.Basis.SmithNormalForm

open Module

variable {p : ℕ} [Fact p.Prime] {M ι : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  {N : Submodule ℤ_[p] M} {r : ℕ}

/-- The quotient by a submodule in normalized Smith form is topologically a product of the
cyclic modules `ℤ_[p] / (p ^ a i)` and a free module of rank `Nat.card ι - r`.
The cyclic factors are finite by `PadicInt.quotientSpanPowEquivZMod`. -/
theorem nonempty_continuousLinearEquiv_quotient_padicInt [Finite ι]
    [TopologicalSpace M] [T2Space M] [ContinuousAdd M] [ContinuousSMul ℤ_[p] M]
    (snf : Basis.SmithNormalForm N ι r) (a : Fin r → ℕ)
    (ha : ∀ i, snf.a i = (p : ℤ_[p]) ^ a i) :
    Nonempty ((M ⧸ N) ≃L[ℤ_[p]] ((i : Fin r) → ℤ_[p] ⧸
      Ideal.span ({(p : ℤ_[p]) ^ a i} : Set ℤ_[p])) × (Fin (Nat.card ι - r) → ℤ_[p])) := by
  classical
  have : Module.Finite ℤ_[p] M := Module.Finite.of_basis snf.bM
  have : IsModuleTopology ℤ_[p] M := TauCeti.isModuleTopology_of_finite_of_compactSpace
  have : IsTopologicalAddGroup M := IsModuleTopology.isTopologicalAddGroup ℤ_[p] M
  have : Module.IsTorsionFree ℤ_[p] M := snf.bM.isTorsionFree
  have : IsNoetherian ℤ_[p] M := inferInstance
  have : IsClosed (N : Set M) := (Submodule.isCompact_of_fg (IsNoetherian.noetherian N)).isClosed
  let T := (i : Fin r) → ℤ_[p] ⧸ Ideal.span ({snf.a i} : Set ℤ_[p])
  let W := Submodule.span ℤ_[p] (snf.bM '' (Set.range snf.f)ᶜ)
  have hW : Module.finrank ℤ_[p] W = Nat.card ι - r := snf.finrank_span_compl
  let eW : W ≃ₗ[ℤ_[p]] (Fin (Nat.card ι - r) → ℤ_[p]) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hW)
  let eT : T ≃ₗ[ℤ_[p]] ((i : Fin r) → ℤ_[p] ⧸ Ideal.span ({(p : ℤ_[p]) ^ a i} : Set ℤ_[p])) :=
    LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (by rw [ha i])
  let e := snf.quotientEquiv.trans (eT.prodCongr eW)
  have : IsModuleTopology ℤ_[p] (M ⧸ N) :=
    TauCeti.isModuleTopology_of_finite_of_compactSpace
  have : IsModuleTopology ℤ_[p] (((i : Fin r) → ℤ_[p] ⧸
      Ideal.span ({(p : ℤ_[p]) ^ a i} : Set ℤ_[p])) × (Fin (Nat.card ι - r) → ℤ_[p])) :=
    TauCeti.isModuleTopology_of_finite_of_compactSpace
  exact ⟨e.toContinuousLinearEquivOfIsModuleTopology⟩

end Module.Basis.SmithNormalForm
