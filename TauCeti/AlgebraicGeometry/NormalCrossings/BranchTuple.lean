/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DistinctFiberProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings
public import TauCeti.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Ordered distinct branch tuples for strict normal crossings divisors

Given a strict normal crossings datum `C : X.SNCData`, let `C.componentUnionToBase` be the
canonical finite unramified morphism `∐ i, (C.comp i).subscheme ⟶ X`. This file defines
`C.branchTuple J` (Deligne, *Théorie de Hodge II*, (3.1.4)), proves its stratum decomposition
`C.branchTuple J ≅ ∐ (c : J ↪ C.ι), (C.stratum (Finset.univ.map c)).subscheme`, and checks
`r = 0` and the coordinate axes `V(xy) ⊂ 𝔸²_K`.

## References
* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The wide pullback over `X` of closed subschemes `I : J → X.IdealSheafData` is isomorphic to
the closed subscheme of `⨆ j, I j`. -/
noncomputable def widePullbackSubschemeIso {X : Scheme.{u}} {J : Type} [Fintype J]
    (I : J → X.IdealSheafData) :
    widePullback X (fun j ↦ (I j).subscheme) (fun j ↦ (I j).subschemeι) ≅
      (⨆ j : J, I j).subscheme where
  hom := IsClosedImmersion.lift (⨆ j : J, I j).subschemeι (WidePullback.base _) (by
    rw [ker_subschemeι]; refine iSup_le fun j ↦ ?_
    calc I j = (I j).subschemeι.ker := (ker_subschemeι _).symm
      _ ≤ (WidePullback.π (fun j ↦ (I j).subschemeι) j ≫ (I j).subschemeι).ker :=
          Scheme.Hom.le_ker_comp _ _
      _ = (WidePullback.base (fun j ↦ (I j).subschemeι)).ker := by rw [WidePullback.π_arrow])
  inv := WidePullback.lift (⨆ j : J, I j).subschemeι
    (fun j ↦ IsClosedImmersion.lift (I j).subschemeι (⨆ j : J, I j).subschemeι
      (by rw [ker_subschemeι, ker_subschemeι]; exact le_iSup I j))
    (fun _ ↦ IsClosedImmersion.lift_fac _ _ _)
  hom_inv_id := by
    ext1
    · rename_i j; rw [← cancel_mono (I j).subschemeι]; simp [WidePullback.π_arrow]
    · simp
  inv_hom_id := by rw [← cancel_mono (⨆ j : J, I j).subschemeι]; simp

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_hom_subschemeι {X : Scheme.{u}} {J : Type} [Fintype J]
    (I : J → X.IdealSheafData) : (widePullbackSubschemeIso I).hom ≫ (⨆ j : J, I j).subschemeι =
      WidePullback.base _ := IsClosedImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_inv_base {X : Scheme.{u}} {J : Type} [Fintype J]
    (I : J → X.IdealSheafData) : (widePullbackSubschemeIso I).inv ≫ WidePullback.base _ =
      (⨆ j : J, I j).subschemeι := by simp [widePullbackSubschemeIso]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.SNCData

variable {X : Scheme.{u}} (C : X.SNCData)

/-- The disjoint union of the irreducible components of `C`. -/
noncomputable abbrev componentUnion : Scheme.{u} := ∐ fun i : C.ι ↦ (C.comp i).subscheme

/-- The canonical morphism from the disjoint union of the components of `C` to `X`. -/
noncomputable abbrev componentUnionToBase : C.componentUnion ⟶ X :=
  Sigma.desc fun i : C.ι ↦ (C.comp i).subschemeι

instance : IsFinite C.componentUnionToBase := TauCeti.IsFinite.sigmaDesc fun _ ↦ inferInstance

instance : Unramified C.componentUnionToBase :=
  have : IsZariskiLocalAtSource @FormallyUnramified.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @FormallyUnramified.{u})
  have : FormallyUnramified C.componentUnionToBase := IsZariskiLocalAtSource.sigmaDesc fun _ ↦
    inferInstance
  ⟨⟩

/-- **Deligne's scheme `\tilde{D}_J` of ordered `J`-tuples of distinct branches** of `C`. -/
noncomputable abbrev branchTuple (J : Type) [Fintype J] : Scheme.{u} :=
  distinctFiberProduct C.componentUnionToBase J

/-- The canonical finite unramified morphism `C.branchTuple J ⟶ X`. -/
noncomputable abbrev branchTupleToBase (J : Type) [Fintype J] : C.branchTuple J ⟶ X :=
  distinctFiberProductBase C.componentUnionToBase J

private noncomputable def stratumMapIso {J : Type} [Fintype J] (c : J ↪ C.ι) :
    (C.stratum (Finset.univ.map c)).subscheme ≅ (⨆ j : J, C.comp (c j)).subscheme :=
  have heq : C.stratum (Finset.univ.map c) = ⨆ j : J, C.comp (c j) := by
    rw [SNCData.stratum_def]; simp only [Finset.mem_map, Finset.mem_univ, true_and, iSup_exists]
    rw [iSup_comm]; simp
  { hom := IsClosedImmersion.lift _ _ (by
      rw [IdealSheafData.ker_subschemeι, IdealSheafData.ker_subschemeι, heq])
    inv := IsClosedImmersion.lift _ _ (by
      rw [IdealSheafData.ker_subschemeι, IdealSheafData.ker_subschemeι, heq])
    hom_inv_id := by rw [← cancel_mono (C.stratum _).subschemeι]; simp
    inv_hom_id := by rw [← cancel_mono (⨆ j : J, C.comp (c j)).subschemeι]; simp }

/-- **Stratum decomposition of `C.branchTuple J`**: the scheme of ordered `J`-tuples of distinct
branches is isomorphic to `∐ (c : J ↪ C.ι), (C.stratum (Finset.univ.map c)).subscheme`. -/
noncomputable def branchTupleIso (J : Type) [Fintype J] :
    (∐ fun c : J ↪ C.ι ↦ (C.stratum (Finset.univ.map c)).subscheme) ≅ C.branchTuple J :=
  (Sigma.mapIso fun c : J ↪ C.ι ↦
    C.stratumMapIso c ≪≫ (IdealSheafData.widePullbackSubschemeIso fun j ↦ C.comp (c j)).symm) ≪≫
    distinctFiberProductSigmaIso (fun i : C.ι ↦ (C.comp i).subscheme)
      (fun i : C.ι ↦ (C.comp i).subschemeι) J

@[reassoc (attr := simp)]
theorem sigmaι_branchTupleIso_hom_toBase {J : Type} [Fintype J] (c : J ↪ C.ι) :
    Sigma.ι _ c ≫ (C.branchTupleIso J).hom ≫ C.branchTupleToBase J =
      (C.stratum (Finset.univ.map c)).subschemeι := by
  rw [branchTupleIso, Iso.trans_hom, Category.assoc]
  dsimp only [Sigma.mapIso]; rw [Functor.mapIso_hom]; dsimp only [colim_map]; rw [ι_colimMap_assoc]
  have hbase : colimit.ι (Discrete.functor fun c : J ↪ C.ι ↦
      widePullback X (fun j ↦ (C.comp (c j)).subscheme) (fun j ↦ (C.comp (c j)).subschemeι))
      ⟨c⟩ ≫ (distinctFiberProductSigmaIso (fun i : C.ι ↦ (C.comp i).subscheme)
        (fun i : C.ι ↦ (C.comp i).subschemeι) J).hom ≫ C.branchTupleToBase J =
      WidePullback.base _ :=
    sigmaι_distinctFiberProductSigmaIso_hom_base _ _ J c
  rw [hbase]; simp [stratumMapIso]

/-- When `#C.ι < #J`, there are no ordered `J`-tuples of distinct branches of `C`. -/
theorem isEmpty_branchTuple_of_card_lt (J : Type) [Fintype J]
    (hcard : Fintype.card C.ι < Fintype.card J) : IsEmpty (C.branchTuple J) :=
  isEmpty_distinctFiberProduct_sigmaDesc_of_card_lt _ _ J hcard

/-- Every non-identity permutation of `J` acts freely on points of `C.branchTuple J`. -/
theorem distinctFiberProductPermIso_ne_self {J : Type} [Fintype J]
    {σ : Equiv.Perm J} (hσ : σ ≠ 1) (x : C.branchTuple J) :
    (distinctFiberProductPermIso C.componentUnionToBase J σ).hom x ≠ x := by
  intro hx; obtain ⟨j, hj⟩ : ∃ j : J, σ.symm j ≠ j := by
    by_contra h; push Not at h; exact hσ (Equiv.symm_bijective.injective (Equiv.ext h))
  have hπ : distinctFiberProductπ C.componentUnionToBase J (σ.symm j) x =
      distinctFiberProductπ C.componentUnionToBase J j x := by
    have hp := congrArg (distinctFiberProductπ C.componentUnionToBase J j) hx
    rwa [← Scheme.Hom.comp_apply, distinctFiberProductPermIso_hom_π] at hp
  let D := fun i : C.ι ↦ (C.comp i).subscheme
  let P := fun c : J ↪ C.ι ↦ widePullback X (fun k ↦ D (c k)) (fun k ↦ (C.comp (c k)).subschemeι)
  obtain ⟨⟨c, w⟩, hw⟩ := (sigmaMk P).surjective
    ((distinctFiberProductSigmaIso D (fun i ↦ (C.comp i).subschemeι) J).inv x)
  have hxw : x = (distinctFiberProductSigmaIso D (fun i ↦ (C.comp i).subschemeι) J).hom
      (Sigma.ι P c w) := by
    rw [← sigmaMk_mk P c w, hw, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; simp
  have hcomp (k : J) : distinctFiberProductπ C.componentUnionToBase J k x =
      Sigma.ι D (c k) (WidePullback.π (fun m ↦ (C.comp (c m)).subschemeι) k w) := by
    dsimp only [P, SNCData.componentUnionToBase]
    rw [hxw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      sigmaι_distinctFiberProductSigmaIso_hom_π D (fun i ↦ (C.comp i).subschemeι) J c k,
      Scheme.Hom.comp_apply]
  exact (disjoint_opensRange_sigmaι D (c (σ.symm j)) (c j) (c.injective.ne hj)).le_bot
    ⟨⟨_, (hcomp (σ.symm j)).symm⟩, ⟨_, (hπ.trans (hcomp j)).symm⟩⟩

end AlgebraicGeometry.Scheme.SNCData

namespace TauCeti.SmoothPair

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe v

namespace AlgebraicChart

variable {K : Type*} [Field K] {R : CommRingCat.{v}} {σ : K →+* R} {I : Ideal R}
  (c : AlgebraicChart K σ I)

/-- For the empty divisor (`r = 0`), the `0`-tuple branch scheme is `Spec R`. -/
noncomputable def branchTupleEmptyIso : c.sncData.branchTuple (Fin 0) ≅ Spec R :=
  distinctFiberProductEmptyIso c.sncData.componentUnionToBase (Fin 0)

/-- For the empty divisor (`r = 0`), `c.sncData.branchTuple J` is empty for nonempty `J`. -/
theorem isEmpty_branchTuple_of_r_eq_zero (hr : c.r = 0) (J : Type) [Fintype J] [Nonempty J] :
    IsEmpty (c.sncData.branchTuple J) := by
  have : IsEmpty c.sncData.ι := ⟨fun i ↦ Fin.elim0 (hr ▸ i.down)⟩
  have : IsEmpty c.sncData.componentUnion := ⟨fun x ↦
    let ⟨⟨i, _⟩, _⟩ := (sigmaMk fun i : c.sncData.ι ↦ (c.sncData.comp i).subscheme).surjective x
    IsEmpty.false i⟩
  exact isEmpty_distinctFiberProduct_of_isEmpty c.sncData.componentUnionToBase J

end AlgebraicChart

variable (K : Type v) [Field K]

/-- The strict normal crossings datum of coordinate hyperplanes `X_0⋯X_{r-1} = 0` in `𝔸ⁿ_K`. -/
noncomputable abbrev modelSNCData (n r : ℕ) (hr : r ≤ n) :
    (Spec (CommRingCat.of (MvPolynomial (Fin n) K))).SNCData :=
  AlgebraicChart.sncData (R := CommRingCat.of (MvPolynomial (Fin n) K))
    (modelAlgebraicChart K n r hr)

private theorem ker_Spec_map_constantCoeff :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.constantCoeff (σ := Fin 2) (R := K)))).ker =
      ((modelSNCData K 2 2 le_rfl).stratum Finset.univ).subschemeι.ker := by
  rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, MvPolynomial.ker_constantCoeff,
    MvPolynomial.idealOfVars_fin_two, IdealSheafData.ker_subschemeι, SNCData.stratum_def]
  simp only [Finset.mem_univ, iSup_pos, AlgebraicChart.sncData_comp]
  let i₀ : Fin (modelAlgebraicChart K 2 2 le_rfl).r := ⟨0, by simp [modelAlgebraicChart_r]⟩
  let i₁ : Fin (modelAlgebraicChart K 2 2 le_rfl).r := ⟨1, by simp [modelAlgebraicChart_r]⟩
  have hb0 : (modelAlgebraicChart K 2 2 le_rfl).boundaryCoord i₀ = MvPolynomial.X 0 := by
    rw [AlgebraicChart.boundaryCoord_def]; rfl
  have hb1 : (modelAlgebraicChart K 2 2 le_rfl).boundaryCoord i₁ = MvPolynomial.X 1 := by
    rw [AlgebraicChart.boundaryCoord_def]; rfl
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
  simp [IdealSheafData.ideal_iSup, IdealSheafData.ofIdealTop_ideal, ← Ideal.map_iSup, hsup]

private noncomputable def originIsoStratum (c : Fin 2 ↪ (modelSNCData K 2 2 le_rfl).ι) :
    Spec (CommRingCat.of K) ≅
      ((modelSNCData K 2 2 le_rfl).stratum (Finset.univ.map c)).subscheme := by
  have huniv : Finset.univ.map c = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
    have hcard : Fintype.card (Fin 2) = Fintype.card (modelSNCData K 2 2 le_rfl).ι := by
      simp [AlgebraicChart.sncData, modelAlgebraicChart_r]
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
theorem natCard_branchTuple_modelAlgebraicChart_two :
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
  rw [Fintype.card_embedding_eq]; simp [C, AlgebraicChart.sncData]

/-- The transposition `Equiv.swap 0 1` acts freely on points of `\tilde{D}_2` for `V(xy) ⊂ 𝔸²_K`. -/
theorem distinctFiberProductPermIso_swap_ne_self_modelAlgebraicChart_two
    (x : (modelSNCData K 2 2 le_rfl).branchTuple (Fin 2)) :
    (distinctFiberProductPermIso (modelSNCData K 2 2 le_rfl).componentUnionToBase
      (Fin 2) (Equiv.swap 0 1)).hom x ≠ x :=
  (modelSNCData K 2 2 le_rfl).distinctFiberProductPermIso_ne_self (by decide) x

end TauCeti.SmoothPair
