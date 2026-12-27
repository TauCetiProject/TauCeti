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

Let `D` be a finite isocrystal with a weakly admissible filtration of `K ⊗ D`. Morphisms from the
standard block `D(s, r)` to `D` correspond to the vectors `x` of `D` with `Φ ^ r x = π ^ s • x`,
through the image `x` of `e_0`. This file determines which of them are filtered for the filtration
of `K ⊗ D(s, r)` with the jumps `d_0, …, d_(r-1)`, where `∑ i, d_i = s`: a nonzero morphism is
filtered exactly when `Φ ^ i x` has the jump `d_i` for every `i < r`. A filtered morphism gives only
inequalities between the jumps; equality holds because the filtration of `K ⊗ D` is weakly
admissible.

So the nonzero vectors satisfying the Newton and Hodge equations are the nonzero filtered morphisms
out of the weakly admissible filtered isocrystals with underlying isocrystal `D(s, r)` and
filtration split by the standard basis. This is the correspondence through which Chen describes the
rank-one subobjects, with coefficients in the field fixed by `σ ^ r`, of the filtered isocrystals of
an admissible pair.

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

/-- **Filtered morphisms out of a standard block.** Let the filtration of `K ⊗ D` be weakly
admissible and let `∑ i, d i = s`. A nonzero morphism `f` from `D(s, r)`, with the filtration of
jumps `d`, to `D` is filtered if and only if `Φ ^ i (f e_0)` has the jump `d i` for every
`i < r`. -/
theorem standardBlockFiltration_le_comap_iff (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) (h : D.frobenius.IsWeaklyAdmissible v Fil)
    (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤) (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s)
    {f : standardBlock σ hπ s r ⟶ D} (hf : f ≠ 0) :
    (∀ i, standardBlockFiltration K d i ≤ (Fil i).comap (f.hom.baseChange K)) ↔
      ∀ i : Fin r, filtrationJump (tensorTrace L Fil) (D.frobenius^[i] (f.hom (Pi.single 0 1))) =
        d i := by
  have hx : f.hom (Pi.single 0 1) ≠ 0 := fun h0 ↦ hf (standardBlock_hom_ext (by simpa using h0))
  constructor
  · intro hfil i
    have hdFil := ((Pi.basisFun L (Fin r)).baseChange K).hasFiltrationType_jumpFiltration d
    refine (h.filtrationJump_iterate_apply_eq (Φ := standardBlockFrobenius σ.toRingEquiv π s r)
      hv hvπ hσπ hFil htop hbot hdFil.antitone hdFil.iSup_eq_top
      f.hom_frobenius hfil (single_zero_mem_newtonHodgeVectors_standardBlockFrobenius K hd) hx
      i.isLt).trans ?_
    rw [standardBlockFrobenius_iterate_single_zero,
      filtrationJump_tensorTrace_standardBlockFiltration_single]
  · intro hjump
    refine (Module.Basis.jumpFiltration_le_comap_iff hFil _).2 fun i ↦ ?_
    have hne : D.frobenius^[i] (f.hom (Pi.single 0 1)) ≠ 0 := fun h0 ↦
      hx (D.frobenius_injective.iterate i (h0.trans (iterate_map_zero D.frobenius i).symm))
    rw [Module.Basis.baseChange_apply, Pi.basisFun_apply, LinearMap.baseChange_tmul,
      standardBlock_hom_single, ← hjump i, filtrationJump_tensorTrace]
    exact (hasFiltrationJump_filtrationJump hFil htop hbot (by simpa using hne)).mem

/-- The image of `e_0` under a nonzero filtered morphism satisfies the Newton and Hodge equations,
and its iterates have the prescribed jumps. -/
private theorem hom_single_zero_mem_newtonHodgeVectors
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π)
    (h : D.frobenius.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
    (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s)
    {f : standardBlock σ hπ s r ⟶ D} (hf : f ≠ 0)
    (hfil : ∀ i, standardBlockFiltration K d i ≤ (Fil i).comap (f.hom.baseChange K)) :
    f.hom (Pi.single 0 1) ∈ D.frobenius.newtonHodgeVectors (tensorTrace L Fil) π r s ∧
      ∀ i : Fin r, filtrationJump (tensorTrace L Fil) (D.frobenius^[i] (f.hom (Pi.single 0 1))) =
        d i := by
  have hjump := (standardBlockFiltration_le_comap_iff hv hvπ hσπ h hFil htop hbot hd hf).1 hfil
  refine ⟨LinearMap.mem_newtonHodgeVectors.2
    ⟨fun h0 ↦ hf (standardBlock_hom_ext (by simpa using h0)),
    standardBlock_frobenius_iterate_rank_hom_single_zero f, ?_⟩, hjump⟩
  rw [birkhoffSum, ← Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_congr rfl fun i _ ↦ hjump i).trans hd

/-- The morphism attached to a vector satisfying the Newton and Hodge equations with prescribed
jumps is nonzero and filtered. -/
private theorem standardBlockLift_ne_zero_and_filtered
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π)
    (h : D.frobenius.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
    (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s)
    {x : D} (hx : x ∈ D.frobenius.newtonHodgeVectors (tensorTrace L Fil) π r s)
    (hjump : ∀ i : Fin r, filtrationJump (tensorTrace L Fil) (D.frobenius^[i] x) = d i) :
    standardBlockLift (hπ := hπ) x (LinearMap.mem_newtonHodgeVectors.1 hx).2.1 ≠ 0 ∧
      ∀ i, standardBlockFiltration K d i ≤ (Fil i).comap ((standardBlockLift (hπ := hπ) x
        (LinearMap.mem_newtonHodgeVectors.1 hx).2.1).hom.baseChange K) := by
  obtain ⟨hx0, hN, -⟩ := LinearMap.mem_newtonHodgeVectors.1 hx
  have h0 := standardBlockLift_hom_single_zero (hπ := hπ) x hN
  have hne : standardBlockLift (hπ := hπ) x hN ≠ 0 := fun hzero ↦
    hx0 (h0.symm.trans (by rw [hzero, hom_zero, LinearMap.zero_apply]))
  refine ⟨hne, (standardBlockFiltration_le_comap_iff hv hvπ hσπ h hFil htop hbot hd hne).2
    fun i ↦ ?_⟩
  exact (congrArg (fun y ↦ filtrationJump (tensorTrace L Fil) (D.frobenius^[i] y)) h0).trans
    (hjump i)

/-- **Newton and Hodge equations through filtered morphisms.** Let the filtration of `K ⊗ D` be
weakly admissible and let `∑ i, d i = s`. The nonzero filtered morphisms from `D(s, r)`, with the
filtration of jumps `d`, to `D` correspond, through the image `x` of `e_0`, to the vectors `x`
satisfying the Newton and Hodge equations for the period `r` and the integer `s` such that `Φ ^ i x`
has the jump `d i` for every `i < r`. -/
noncomputable def standardBlockFilteredHomEquiv (hπ : π ≠ 0) (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) (h : D.frobenius.IsWeaklyAdmissible v Fil)
    (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤) (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s) :
    {f : standardBlock σ hπ s r ⟶ D // f ≠ 0 ∧
      ∀ i, standardBlockFiltration K d i ≤ (Fil i).comap (f.hom.baseChange K)} ≃
    {x : D // x ∈ D.frobenius.newtonHodgeVectors (tensorTrace L Fil) π r s ∧
      ∀ i : Fin r, filtrationJump (tensorTrace L Fil) (D.frobenius^[i] x) = d i} where
  toFun f := ⟨f.val.hom (Pi.single 0 1),
    hom_single_zero_mem_newtonHodgeVectors hv hvπ hσπ h hFil htop hbot hd f.property.1 f.property.2⟩
  invFun x := ⟨standardBlockLift x.val (LinearMap.mem_newtonHodgeVectors.1 x.property.1).2.1,
    standardBlockLift_ne_zero_and_filtered hv hvπ hσπ h hFil htop hbot hd x.property.1 x.property.2⟩
  left_inv _ := Subtype.ext (standardBlock_hom_ext (standardBlockLift_hom_single_zero _ _))
  right_inv _ := Subtype.ext (standardBlockLift_hom_single_zero _ _)

variable (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π)
  (h : D.frobenius.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
  (hbot : ⨅ i, Fil i = ⊥) (hd : ∑ i, d i = s)

/-- The vector corresponding to a filtered morphism `f` out of `D(s, r)` is `f e_0`. -/
@[simp]
theorem standardBlockFilteredHomEquiv_apply_coe
    (f : {f : standardBlock σ hπ s r ⟶ D // f ≠ 0 ∧
      ∀ i, standardBlockFiltration K d i ≤ (Fil i).comap (f.hom.baseChange K)}) :
    (standardBlockFilteredHomEquiv hπ hv hvπ hσπ h hFil htop hbot hd f : D) =
      f.val.hom (Pi.single 0 1) := (rfl)

/-- The filtered morphism out of `D(s, r)` corresponding to `x` is the lift of `x`. -/
@[simp]
theorem standardBlockFilteredHomEquiv_symm_apply_coe
    (x : {x : D // x ∈ D.frobenius.newtonHodgeVectors (tensorTrace L Fil) π r s ∧
      ∀ i : Fin r, filtrationJump (tensorTrace L Fil) (D.frobenius^[i] x) = d i}) :
    ((standardBlockFilteredHomEquiv hπ hv hvπ hσπ h hFil htop hbot hd).symm x).val =
      standardBlockLift x.val (LinearMap.mem_newtonHodgeVectors.1 x.property.1).2.1 := (rfl)

/-- The filtered morphism out of `D(s, r)` corresponding to `x` sends `e_i` to `Φ ^ i x`. -/
theorem standardBlockFilteredHomEquiv_symm_hom_single
    (x : {x : D // x ∈ D.frobenius.newtonHodgeVectors (tensorTrace L Fil) π r s ∧
      ∀ i : Fin r, filtrationJump (tensorTrace L Fil) (D.frobenius^[i] x) = d i}) (i : Fin r) :
    ((standardBlockFilteredHomEquiv hπ hv hvπ hσπ h hFil htop hbot hd).symm x).val.hom
      (Pi.single i 1) = D.frobenius^[i] (x : D) :=
  standardBlockLift_hom_single _ _ _

end FiniteIsocrystal

end TauCeti
