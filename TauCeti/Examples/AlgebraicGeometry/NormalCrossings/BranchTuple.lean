/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.BranchTuple
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Ordered branch tuples of the two coordinate axes

For the divisor `V(xy) ⊂ 𝔸²_K` the two orderings of the coordinate axes give two points over
the origin. The transposition exchanges them.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData
  CategoryTheory Limits TauCeti.AlgebraicGeometry

universe v

namespace TauCeti.SmoothPair

variable (K : Type v) [Field K]

private theorem ker_Spec_map_constantCoeff :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.constantCoeff (σ := Fin 2) (R := K)))).ker =
      ((modelSNCData K 2 2 le_rfl).stratum Finset.univ).subschemeι.ker := by
  simp only [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, MvPolynomial.ker_constantCoeff,
    MvPolynomial.idealOfVars_fin_two, IdealSheafData.ker_subschemeι, SNCData.stratum_def,
    Finset.mem_univ, iSup_pos, AlgebraicChart.sncData_comp]
  let i₀ : Fin (modelAlgebraicChart K 2 2 le_rfl).r := ⟨0, by simp [modelAlgebraicChart_r]⟩
  let i₁ : Fin (modelAlgebraicChart K 2 2 le_rfl).r := ⟨1, by simp [modelAlgebraicChart_r]⟩
  have hb0 : (modelAlgebraicChart K 2 2 le_rfl).boundaryCoord i₀ = MvPolynomial.X 0 :=
    modelAlgebraicChart_boundaryCoord 2 2 le_rfl i₀
  have hb1 : (modelAlgebraicChart K 2 2 le_rfl).boundaryCoord i₁ = MvPolynomial.X 1 :=
    modelAlgebraicChart_boundaryCoord 2 2 le_rfl i₁
  have hsup : (⨆ i : (modelSNCData K 2 2 le_rfl).ι,
      Ideal.span {(modelAlgebraicChart K 2 2 le_rfl).boundaryCoord i.down}) =
      Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
    refine le_antisymm (iSup_le fun ⟨j⟩ ↦ ?_) (Ideal.span_le.mpr fun _ h ↦ ?_)
    · fin_cases j
      · exact Ideal.span_mono (by rintro _ rfl; left; exact hb0)
      · exact Ideal.span_mono (by rintro _ rfl; right; exact hb1)
    · rcases h with rfl | rfl
      · exact Submodule.mem_iSup_of_mem (ULift.up i₀) (Ideal.subset_span hb0.symm)
      · exact Submodule.mem_iSup_of_mem (ULift.up i₁) (Ideal.subset_span hb1.symm)
  apply IdealSheafData.ext_of_isAffine
  simp [IdealSheafData.ideal_iSup, IdealSheafData.ofIdealTop_ideal, ← Ideal.map_iSup, hsup,
    -modelAlgebraicChart_boundaryCoord]

private noncomputable def originIsoStratum (c : Fin 2 ↪ (modelSNCData K 2 2 le_rfl).ι) :
    Spec (CommRingCat.of K) ≅
      ((modelSNCData K 2 2 le_rfl).stratum (Finset.univ.map c)).subscheme := by
  have huniv : Finset.univ.map c = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
    have hcard : Fintype.card (Fin 2) = Fintype.card (modelSNCData K 2 2 le_rfl).ι := by
      simp
    obtain ⟨i, rfl⟩ := ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, hcard⟩).2 j
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let f := Spec.map (CommRingCat.ofHom (MvPolynomial.constantCoeff (σ := Fin 2) (R := K)))
  haveI : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ fun (y : K) ↦
    ⟨MvPolynomial.C y, MvPolynomial.constantCoeff_C (σ := Fin 2) y⟩
  have hker : ((modelSNCData K 2 2 le_rfl).stratum (Finset.univ.map c)).subschemeι.ker = f.ker :=
    huniv ▸ (ker_Spec_map_constantCoeff K).symm
  exact haveI := IsClosedImmersion.isIso_lift _ f hker; asIso (IsClosedImmersion.lift _ f hker.le)

/-- For `V(xy) ⊂ 𝔸²_K`, the ordered `2`-branch tuple scheme `\tilde{D}_2` consists of two points
(the two orderings `(L_x, L_y)` and `(L_y, L_x)` over the origin). -/
theorem natCard_branchTuple_modelSNCData_two_two :
    Nat.card ((modelSNCData K 2 2 le_rfl).branchTuple (Fin 2)) = 2 := by
  let C := modelSNCData K 2 2 le_rfl
  let eCoprod := (sigmaMk fun c : Fin 2 ↪ C.ι ↦ (C.stratum (Finset.univ.map c)).subscheme).trans
    (TopCat.homeoOfIso (asIso (C.branchTupleIso (Fin 2)).hom.base))
  have (c : Fin 2 ↪ C.ι) : Finite (C.stratum (Finset.univ.map c)).subscheme :=
    Finite.of_equiv _ (TopCat.homeoOfIso (asIso (originIsoStratum K c).hom.base)).toEquiv
  have h1 (c : Fin 2 ↪ C.ι) : Nat.card (C.stratum (Finset.univ.map c)).subscheme = 1 :=
    (Nat.card_congr (TopCat.homeoOfIso (asIso (originIsoStratum K c).hom.base)).toEquiv).symm.trans
      Nat.card_unique
  rw [← Nat.card_congr eCoprod.toEquiv, Nat.card_sigma]
  simp only [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
  rw [Fintype.card_embedding_eq]; simp [C, modelSNCData]

/-- The transposition `Equiv.swap 0 1` acts freely on points of `\tilde{D}_2` for `V(xy) ⊂ 𝔸²_K`. -/
theorem distinctFiberProductPermIso_swap_ne_self_modelSNCData_two_two
    (x : (modelSNCData K 2 2 le_rfl).branchTuple (Fin 2)) :
    (distinctFiberProductPermIso (modelSNCData K 2 2 le_rfl).componentUnionToBase
      (Equiv.swap (0 : Fin 2) 1)).hom x ≠ x :=
  distinctFiberProductPermIso_ne_self _ _ (Fin 2) (by decide) x

end TauCeti.SmoothPair
