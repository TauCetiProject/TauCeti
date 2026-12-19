/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.LocalRing
public import Mathlib.Algebra.DirectSum.Module
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Submodule.Compl
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Binary decomposition of even unimodular forms

Over a local ring, a symmetric perfect pairing on a finite free module whose diagonal values
are all nonunits is an orthogonal sum of binary perfect pairings. This includes even forms
when two is not a unit. Each summand comes with a two-element basis, so this is a decomposition
of the actual module, not just an equality of ranks. In
particular its rank is even. The empty decomposition covers the zero module.

An isotropic vector pairing to `1` with a vector of even norm completes to a hyperbolic pair
(`LinearMap.BilinForm.IsSymm.exists_hyperbolic_of_apply_self_eq_zero`).

These binary constituents are the inputs to the classification of even unimodular dyadic
lattices. No inverse of two, domain hypothesis, or completeness assumption is used here.

The binary splitting step reuses
`LinearMap.BilinForm.IsSymm.exists_binary_isPerfPair_isCompl_orthogonal_of_dual_apply_eq_one`
from the local-ring API. The construction uses the unit-Gram criterion
`LinearMap.BilinForm.isModular_restrict_span_range` and the perfect-restriction splitting theorem
`LinearMap.BilinForm.isCompl_orthogonal_of_restrict_bijective`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §93A.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8, Lemma 4.1.
-/

public section

namespace LinearMap.BilinForm

open Module

/-- An isotropic vector `u` with `B u w = 1` completes to a hyperbolic pair when `B w w` is even:
subtract `d • u` from `w` when `B w w = 2 * d`. -/
theorem IsSymm.exists_hyperbolic_of_apply_self_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M} (hB : B.IsSymm) {u w : M} {d : R}
    (hu : B u u = 0) (huw : B u w = 1) (hw : B w w = 2 * d) :
    ∃ e f : M, B e f = 1 ∧ B e e = 0 ∧ B f f = 0 := by
  refine ⟨u, w - d • u, ?_, hu, ?_⟩
  · simp [hu, huw]
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hu,
      huw, hw, hB.eq w u]
    ring

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  (B : LinearMap.BilinForm R M) [B.IsPerfPair]

/-- A symmetric perfect pairing with nonunit diagonal values over a local ring is an internal
orthogonal sum of binary perfect pairings. Each constituent has a two-element basis. -/
theorem IsSymm.exists_binary_orthogonal_decomposition [Free R M] [Module.Finite R M]
    (hB : B.IsSymm) (hdiag : ∀ x, ¬ IsUnit (B x x)) :
    ∃ k : ℕ, ∃ N : Fin k → Submodule R M,
      DirectSum.IsInternal N ∧
      (∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0) ∧
      ∀ i, Nonempty (Basis (Fin 2) R (N i)) ∧ (B.restrict (N i)).IsPerfPair := by
  classical
  induction hn : finrank R M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hzero : n = 0
    · have : Subsingleton M := (Module.finrank_eq_zero_iff_of_free R M).mp (hn.trans hzero)
      refine ⟨0, Fin.elim0, ?_, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      exact ⟨by simp [iSupIndep], Subsingleton.elim _ _⟩
    have hpos : 0 < finrank R M := by omega
    let b := Module.finBasisOfFinrankEq R M (Nat.succ_pred_eq_of_pos hpos).symm
    obtain ⟨S, ⟨c⟩, hS, hc⟩ :=
      hB.exists_binary_isPerfPair_isCompl_orthogonal_of_dual_apply_eq_one B
      (b 0) (hdiag _) (b.coord 0) (by simp)
    -- The complement is finite free because it is a retract over a local ring.
    let T := B.orthogonal S
    have : Module.Finite R S := .of_basis c
    have : Free R S := .of_basis c
    obtain ⟨hfinite, hfree⟩ := T.finite_free_of_isCompl hc.symm
    have hdouble := B.orthogonal_orthogonal_of_sup_eq_top hB.isRefl
      (LinearMap.IsPerfPair.separatingRight (p := B) inferInstance) S hc.sup_eq_top
    have : (B.restrict T).IsPerfPair :=
      B.isPerfPair_restrict_of_isCompl_orthogonal T (by rw [hdouble]; exact hc.symm)
    have hsmall : finrank R T < n := by
      have hrank := (S.prodEquivOfIsCompl T hc).finrank_eq
      have hSrank : finrank R S = 2 := by simpa using Module.finrank_eq_card_basis c
      rw [Module.finrank_prod, hSrank, hn] at hrank
      omega
    -- Remove the binary summand and apply induction to the smaller perfect complement.
    obtain ⟨k, N, hN, horth, hperf⟩ := ih _ hsmall (B := B.restrict T)
      (hB.restrict T) (fun x ↦ hdiag x) rfl
    let P : Fin (k + 1) → Submodule R M := Fin.cons S (fun i ↦ (N i).map T.subtype)
    obtain ⟨hP, horthP⟩ := hB.isRefl.isInternal_orthogonal_finCons S hc N hN horth
    have hperfP : ∀ i, Nonempty (Basis (Fin 2) R (P i)) ∧
        (B.restrict (P i)).IsPerfPair := by
      refine Fin.cases ⟨⟨c⟩, hS⟩ fun i ↦ ?_
      let e := Submodule.equivMapOfInjective T.subtype T.injective_subtype (N i)
      obtain ⟨⟨d⟩, hd⟩ := hperf i
      refine ⟨⟨d.map e⟩, ?_⟩
      exact isModular_one_iff.mp (isModular_restrict_map_subtype_iff.mpr
        (isModular_one_iff.mpr hd))
    exact ⟨k + 1, P, hP, horthP, hperfP⟩

/-- A symmetric perfect pairing with nonunit diagonal values on a finite free module over a
local ring has even rank. In particular this holds for even forms when two is not a unit. -/
theorem IsSymm.even_finrank_of_isPerfPair [Free R M] [Module.Finite R M]
    (hB : B.IsSymm) (hdiag : ∀ x, ¬ IsUnit (B x x)) :
    Even (finrank R M) := by
  classical
  obtain ⟨k, N, hN, -, hc⟩ := hB.exists_binary_orthogonal_decomposition B hdiag
  let c : ∀ i, Basis (Fin 2) R (N i) := fun i ↦ Classical.choice (hc i).1
  have hrank := Module.finrank_eq_card_basis (hN.collectedBasis c)
  refine ⟨k, ?_⟩
  simpa [Fintype.card_sigma, mul_two] using hrank

end LinearMap.BilinForm
