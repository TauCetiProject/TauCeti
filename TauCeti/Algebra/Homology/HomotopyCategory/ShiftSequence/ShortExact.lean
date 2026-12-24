/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The connecting map of a shifted short exact sequence

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence `S` of cochain complexes in an abelian
category. Its shift `0 ⟶ X₁⟦n⟧ ⟶ X₂⟦n⟧ ⟶ X₃⟦n⟧ ⟶ 0` is again short exact, and the identifications
`H^i(K⟦n⟧) ≅ H^{n+i}(K)` carry the maps which it induces in cohomology to those of `S`. The
differential of `K⟦n⟧` is `(-1)ⁿ • d`, so they carry its connecting map to `(-1)ⁿ` times that of `S`
(`CategoryTheory.ShortComplex.ShortExact.δ_map_shiftFunctor_comp_shiftIso_hom_app`).

A morphism `φ` from a short exact sequence `S` to the shift by `n` of a short exact sequence `T`,
whose components are maps of degree `n`, therefore commutes with the connecting maps up to the sign
`(-1)ⁿ` (`CategoryTheory.ShortComplex.ShortExact.δ_comp_shiftMap_τ₁`).

## Main results

* `CategoryTheory.ShortComplex.ShortExact.δ_map_shiftFunctor_comp_shiftIso_hom_app`: the
  connecting map of the shift by `n` of a short exact sequence is `(-1)ⁿ` times its connecting map.
* `CategoryTheory.ShortComplex.ShortExact.δ_comp_shiftMap_τ₁`: the maps of degree `n` induced by a
  morphism of short exact sequences `S ⟶ T⟦n⟧` commute with the connecting maps up to `(-1)ⁿ`.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press, 1994, §1.2.8 and §1.3.
-/

public section

open CategoryTheory

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] [Abelian C] {S : ShortComplex (CochainComplex C ℤ)}
  (hS : S.ShortExact)

/-- **The connecting map of a shifted short exact sequence.** The identifications
`H^i(K⟦n⟧) ≅ H^{n+i}(K)` carry the connecting map of the shift by `n` of a short exact sequence `S`
of cochain complexes to `(-1)ⁿ` times the connecting map of `S`. -/
@[reassoc]
lemma δ_map_shiftFunctor_comp_shiftIso_hom_app (n i j i' j' : ℤ) (hij : i + 1 = j)
    (hi : n + i = i') (hj : n + j = j') :
    (hS.map_of_exact (shiftFunctor (CochainComplex C ℤ) n)).δ i j hij ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n j j' hj).hom.app
          S.X₁ =
      n.negOnePow •
        (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n i i' hi).hom.app
          S.X₃ ≫ hS.δ i' j' (by simp only [ComplexShape.up_Rel]; lia)) := by
  obtain ⟨P, a₃, a₂, a₁, h₂, h₁, ha₁, ha₃, hδ⟩ :=
    (hS.map_of_exact (shiftFunctor (CochainComplex C ℤ) n)).exists_cycles_lift_δ
      (i := i) (j := j) hij
  obtain rfl : i' = i + n := by lia
  obtain rfl : j' = j + n := by lia
  have hij' : (ComplexShape.up ℤ).Rel (i + n) (j + n) := by
    simp only [ComplexShape.up_Rel]; lia
  -- The components of `K⟦n⟧` are those of `K`, and its differential is `(-1)ⁿ • d`.
  replace h₂ : a₂ ≫ S.g.f (i + n) = a₃ ≫ (S.X₃⟦n⟧).iCycles i := h₂
  replace h₁ : a₁ ≫ S.f.f (j + n) = n.negOnePow • a₂ ≫ S.X₂.d (i + n) (j + n) :=
    h₁.trans (Linear.comp_units_smul ..)
  have e₃ : a₃ ≫ (S.X₃⟦n⟧).iCycles i =
      a₃ ≫ (S.X₃.shiftCyclesIso n i (i + n) hi).hom ≫ S.X₃.iCycles (i + n) := by
    simp
  -- The cycles of `S.X₃` which `a₃` represents, read in `S.X₃` itself.
  have hz : (a₃ ≫ (S.X₃.shiftCyclesIso n i (i + n) hi).hom ≫ S.X₃.iCycles (i + n)) ≫
      S.X₃.d (i + n) (j + n) = 0 := by
    rw [Category.assoc, Category.assoc, HomologicalComplex.iCycles_d, Limits.comp_zero,
      Limits.comp_zero]
  have e₃' : S.X₃.liftCycles _ (j + n) ((ComplexShape.up ℤ).next_eq' hij') hz =
      a₃ ≫ (S.X₃.shiftCyclesIso n i (i + n) hi).hom := by
    rw [← cancel_mono (S.X₃.iCycles (i + n)), HomologicalComplex.liftCycles_i, Category.assoc]
  have key := hS.δ_eq (i + n) (j + n) hij' _ hz a₂ (h₂.trans e₃) (n.negOnePow • a₁)
    (by rw [Linear.units_smul_comp, h₁, smul_smul, Int.units_mul_self, one_smul]) _ rfl
  rw [e₃'] at key
  rw [← cancel_epi ((S.X₃⟦n⟧).homologyπ i), ← cancel_epi a₃]
  -- `hδ` is stated on the objects of `S.map (shiftFunctor _ n)`; projecting them out reads it on
  -- `S.X₁⟦n⟧` and `S.X₃⟦n⟧`, the form in which the goal and the shift lemmas are stated.
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃] at hδ
  rw [reassoc_of% hδ, CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app,
    Linear.comp_units_smul, Linear.comp_units_smul,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app_assoc,
    ← Category.assoc a₃, key, ← Linear.units_smul_comp, ← Category.assoc]
  congr 1
  rw [← cancel_mono (S.X₁.iCycles (j + n)), Linear.units_smul_comp,
    HomologicalComplex.liftCycles_i, smul_smul, Int.units_mul_self, one_smul, Category.assoc,
    CochainComplex.shiftCyclesIso_hom_iCycles, HomologicalComplex.liftCycles_i_assoc]
  simp

/-- **Maps of degree `n` commute with connecting maps up to `(-1)ⁿ`.** Let `φ : S ⟶ T⟦n⟧` be a
morphism from a short exact sequence of cochain complexes to the shift by `n` of another. The maps
`H^i(S.X₃) ⟶ H^{n+i}(T.X₃)` and `H^j(S.X₁) ⟶ H^{n+j}(T.X₁)` which its components induce commute with
the connecting maps of `S` and `T` up to the sign `(-1)ⁿ`. -/
@[reassoc]
lemma δ_comp_shiftMap_τ₁ {T : ShortComplex (CochainComplex C ℤ)} (hT : T.ShortExact) {n : ℤ}
    (φ : S ⟶ T.map (shiftFunctor (CochainComplex C ℤ) n)) (i j i' j' : ℤ) (hij : i + 1 = j)
    (hi : n + i = i') (hj : n + j = j') :
    hS.δ i j hij ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap φ.τ₁ j j' hj =
      n.negOnePow • ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap φ.τ₃
        i i' hi ≫ hT.δ i' j' (by simp only [ComplexShape.up_Rel]; lia)) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality φ hS
    (hT.map_of_exact (shiftFunctor (CochainComplex C ℤ) n)) i j hij
  -- `shiftMap` is the map induced in cohomology followed by the identification of the shift, since
  -- the shift by `i` of the homology functor in degree `0` is the homology functor in degree `i`.
  dsimp only [Functor.shiftMap, CochainComplex.homologyFunctor_shift,
    HomologicalComplex.homologyFunctor_map]
  rw [reassoc_of% h, hT.δ_map_shiftFunctor_comp_shiftIso_hom_app n i j i' j' hij hi hj,
    Linear.comp_units_smul, Category.assoc]

end CategoryTheory.ShortComplex.ShortExact
