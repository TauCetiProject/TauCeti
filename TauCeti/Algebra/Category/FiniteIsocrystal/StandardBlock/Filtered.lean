/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.StandardBlock
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Filtered morphisms out of a standard Frobenius block

Let `L` be a field with an automorphism `σ`, a `σ`-invariant discrete valuation and an element `π`
of additive valuation `1`. Let `D` be a finite isocrystal over `L` with a decreasing, exhaustive,
separated and weakly admissible filtration of `K ⊗ D`, for a field extension `K / L`.
Morphisms from the standard block `D(s, r)` to `D` correspond to the vectors `x` of `D` with
`Φ ^ r x = π ^ s • x`, through the image `x` of `e_0`. This file determines which of them are
filtered for the filtration of `K ⊗ D(s, r)` with the jumps `d_0, …, d_(r-1)`, where `∑ i, d_i = s`:
a nonzero morphism is filtered exactly when `Φ ^ i x` has the jump `d_i` for every `i < r`. A
filtered morphism gives only inequalities between the jumps; equality holds because the filtration
of `K ⊗ D` is weakly admissible.

So the nonzero vectors satisfying the Newton and Hodge equations are the nonzero filtered morphisms
out of the weakly admissible filtered isocrystals with underlying isocrystal `D(s, r)` and
filtration split by the standard basis.

This is a version without coefficients of a correspondence used by Chen. Chen considers the
filtered isocrystals of an admissible pair, and the morphisms from `D(s, r)` to the scalar extension
of `D` to the field fixed by `σ ^ r` that are linear over that field; they correspond to the same
vectors of `D`. The morphisms in this file go to `D` itself, carry no linearity over the fixed field
and need not be injective. The scalar extension and the passage to rank-one subobjects with
coefficients are not treated here.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockFilteredHomEquiv`: the bijection between nonzero filtered
  morphisms out of `D(s, r)` and vectors satisfying the Newton and Hodge equations with prescribed
  jumps.

## Main results

* `TauCeti.FiniteIsocrystal.standardBlockFiltration_le_comap_iff`: the criterion for a nonzero
  morphism to be filtered.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.3, proof of Proposition 3.3.6.
-/

public section

open CategoryTheory Function
open scoped TensorProduct WithZero

universe u

namespace TauCeti

namespace FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {hπ : π ≠ 0} {s : ℤ} {r : ℕ} [NeZero r] {D : FiniteIsocrystal.{u} σ}
  {v : Valuation L ℤᵐ⁰} {K : Type*} [Field K] [Algebra L K] {Fil : ℤ → Submodule K (K ⊗[L] D)}
  {d : Fin r → ℤ}

/-- **Filtered morphisms out of a standard block.** Let `σ` preserve the valuation `v` and let `π`
have additive valuation `1`. Let the filtration of `K ⊗ D` be decreasing, exhaustive, separated and
weakly admissible, and let `∑ i, d i = s`. A nonzero morphism `f` from `D(s, r)`, with the
filtration of jumps `d`, to `D` is filtered if and only if `Φ ^ i (f e_0)` has the jump `d i` for
every `i < r`. -/
theorem standardBlockFiltration_le_comap_iff (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (h : D.frobenius.IsWeaklyAdmissible v Fil)
    (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤) (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s)
    {f : standardBlock σ hπ s r ⟶ D} (hf : f ≠ 0) :
    (∀ i, standardBlockFiltration K d i ≤ (Fil i).comap (f.hom.baseChange K)) ↔
      ∀ i : Fin r, filtrationJump (tensorTraceFiltration L Fil)
        (D.frobenius^[i] (f.hom (Pi.single 0 1))) = d i := by
  have hx : f.hom (Pi.single 0 1) ≠ 0 := fun h0 ↦ hf (standardBlock_hom_ext (by simpa using h0))
  constructor
  · intro hfil i
    refine (h.filtrationJump_iterate_apply_eq (Φ := standardBlockFrobenius σ.toRingEquiv π s r)
      hv hvπ hFil htop hbot (Module.Basis.jumpFiltration_antitone _ d)
      (Module.Basis.iSup_jumpFiltration_eq_top _ d)
      f.hom_frobenius hfil (single_zero_mem_newtonHodgeVectors_standardBlockFrobenius K hd) hx
      i.isLt).trans ?_
    simp only [standardBlockFrobenius_iterate_single_zero, filtrationJump_tensorTraceFiltration,
      filtrationJump_standardBlockFiltration_one_tmul_single]
  · intro hjump
    refine (Module.Basis.jumpFiltration_le_comap_iff hFil _).2 fun i ↦ ?_
    have hne : D.frobenius^[i] (f.hom (Pi.single 0 1)) ≠ 0 := fun h0 ↦
      hx (D.frobenius_injective.iterate i (h0.trans (iterate_map_zero D.frobenius i).symm))
    rw [Module.Basis.baseChange_apply, Pi.basisFun_apply, LinearMap.baseChange_tmul,
      standardBlock_hom_single, ← hjump i, filtrationJump_tensorTraceFiltration]
    exact (hasFiltrationJump_filtrationJump hFil htop hbot (by simpa using hne)).mem

/-- A morphism out of `D(s, r)` is nonzero and filtered exactly when the image of `e_0` satisfies
the Newton and Hodge equations and its iterates have the prescribed jumps. -/
private theorem ne_zero_and_filtered_iff
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    (h : D.frobenius.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
    (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s) (f : standardBlock σ hπ s r ⟶ D) :
    (f ≠ 0 ∧ ∀ i, standardBlockFiltration K d i ≤ (Fil i).comap (f.hom.baseChange K)) ↔
      f.hom (Pi.single 0 1) ∈ D.frobenius.newtonHodgeVectors (tensorTraceFiltration L Fil) π r s ∧
        ∀ i : Fin r, filtrationJump (tensorTraceFiltration L Fil)
          (D.frobenius^[i] (f.hom (Pi.single 0 1))) = d i := by
  constructor
  · rintro ⟨hf, hfil⟩
    have hjump := (standardBlockFiltration_le_comap_iff hv hvπ h hFil htop hbot hd hf).1 hfil
    refine ⟨LinearMap.mem_newtonHodgeVectors.2
      ⟨fun h0 ↦ hf (standardBlock_hom_ext (by simpa using h0)),
      standardBlock_frobenius_iterate_rank_hom_single_zero f, ?_⟩, hjump⟩
    rw [birkhoffSum, ← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun i _ ↦ hjump i).trans hd
  · rintro ⟨hx, hjump⟩
    have hf : f ≠ 0 := by
      rintro rfl
      exact (LinearMap.mem_newtonHodgeVectors.1 hx).1 (by simp)
    exact ⟨hf, (standardBlockFiltration_le_comap_iff hv hvπ h hFil htop hbot hd hf).2 hjump⟩

/-- **Newton and Hodge equations through filtered morphisms.** Let `σ` preserve the valuation `v`
and let `π` have additive valuation `1`. Let the filtration of `K ⊗ D` be decreasing, exhaustive,
separated and weakly admissible, and let `∑ i, d i = s`. The nonzero filtered morphisms from
`D(s, r)`, with the filtration of jumps `d`, to `D` correspond, through the image `x` of `e_0`, to
the vectors `x` satisfying the Newton and Hodge equations for the period `r` and the integer `s`
such that `Φ ^ i x` has the jump `d i` for every `i < r`. -/
noncomputable def standardBlockFilteredHomEquiv (hπ : π ≠ 0) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (h : D.frobenius.IsWeaklyAdmissible v Fil)
    (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤) (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s) :
    {f : standardBlock σ hπ s r ⟶ D // f ≠ 0 ∧
      ∀ i, standardBlockFiltration K d i ≤ (Fil i).comap (f.hom.baseChange K)} ≃
    {x : D // x ∈ D.frobenius.newtonHodgeVectors (tensorTraceFiltration L Fil) π r s ∧
      ∀ i : Fin r, filtrationJump (tensorTraceFiltration L Fil) (D.frobenius^[i] x) = d i} :=
  ((standardBlockHomEquiv σ hπ s r D).subtypeEquiv fun f ↦ by
    simpa only [standardBlockHomEquiv_apply_coe] using
      ne_zero_and_filtered_iff hv hvπ h hFil htop hbot hd f).trans
    (Equiv.subtypeSubtypeEquivSubtype
      (q := fun x : D ↦ x ∈ D.frobenius.newtonHodgeVectors (tensorTraceFiltration L Fil) π r s ∧
        ∀ i : Fin r, filtrationJump (tensorTraceFiltration L Fil) (D.frobenius^[i] x) = d i)
      fun hx ↦ (LinearMap.mem_newtonHodgeVectors.1 hx.1).2.1)

variable (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
  (h : D.frobenius.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
  (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s)

/-- The vector corresponding to a filtered morphism `f` out of `D(s, r)` is `f e_0`. -/
@[simp]
theorem standardBlockFilteredHomEquiv_apply_coe
    (f : {f : standardBlock σ hπ s r ⟶ D // f ≠ 0 ∧
      ∀ i, standardBlockFiltration K d i ≤ (Fil i).comap (f.hom.baseChange K)}) :
    (standardBlockFilteredHomEquiv hπ hv hvπ h hFil htop hbot hd f : D) =
      f.val.hom (Pi.single 0 1) :=
  standardBlockHomEquiv_apply_coe f.val

/-- The filtered morphism out of `D(s, r)` corresponding to `x` is the lift of `x`. -/
@[simp]
theorem standardBlockFilteredHomEquiv_symm_apply_coe
    (x : {x : D // x ∈ D.frobenius.newtonHodgeVectors (tensorTraceFiltration L Fil) π r s ∧
      ∀ i : Fin r, filtrationJump (tensorTraceFiltration L Fil) (D.frobenius^[i] x) = d i}) :
    ((standardBlockFilteredHomEquiv hπ hv hvπ h hFil htop hbot hd).symm x).val =
      standardBlockLift x.val (LinearMap.mem_newtonHodgeVectors.1 x.property.1).2.1 :=
  standardBlockHomEquiv_symm_apply _

/-- The filtered morphism out of `D(s, r)` corresponding to `x` sends `e_i` to `Φ ^ i x`. -/
theorem standardBlockFilteredHomEquiv_symm_hom_single
    (x : {x : D // x ∈ D.frobenius.newtonHodgeVectors (tensorTraceFiltration L Fil) π r s ∧
      ∀ i : Fin r, filtrationJump (tensorTraceFiltration L Fil) (D.frobenius^[i] x) = d i})
    (i : Fin r) :
    ((standardBlockFilteredHomEquiv hπ hv hvπ h hFil htop hbot hd).symm x).val.hom
      (Pi.single i 1) = D.frobenius^[i] (x : D) := by
  rw [standardBlockFilteredHomEquiv_symm_apply_coe, standardBlockLift_hom_single]

end FiniteIsocrystal

end TauCeti
