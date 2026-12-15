/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DistinctFiberProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.WidePullback
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings

/-!
# Ordered distinct branch tuples for strict normal crossings divisors

Given a strict normal crossings datum `C : X.SNCData`, let `C.componentUnionToBase` be the
canonical finite unramified morphism `∐ i, (C.comp i).subscheme ⟶ X`. This file defines
the scheme of ordered distinct branches of `C` (Deligne, *Théorie de Hodge II*, (3.1.4)).

## Main results

* `Scheme.SNCData.branchTupleIso` decomposes `C.branchTuple J` into a coproduct of strata
  indexed by injections `c : J ↪ C.ι`. Its projection formulas identify the base map,
  each branch on a summand, and the action of forgetful maps.
* `Scheme.SNCData.isEmpty_branchTuple_of_card_lt` gives emptiness when there are too few
  branches. For an algebraic chart with empty boundary, all nonempty tuple schemes are empty.
* `Scheme.SNCData.branchTupleEmptyIso` identifies the empty tuple scheme with the base.

## References
* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.SNCData

variable {X : Scheme.{u}} (C : X.SNCData)

/-- The disjoint union of the components `(C.comp i).subscheme` of `C`. -/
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
noncomputable abbrev branchTuple (J : Type) [Finite J] : Scheme.{u} :=
  distinctFiberProduct C.componentUnionToBase J

/-- The canonical finite unramified morphism `C.branchTuple J ⟶ X`. -/
noncomputable abbrev branchTupleToBase (J : Type) [Finite J] : C.branchTuple J ⟶ X :=
  distinctFiberProduct.base C.componentUnionToBase J

/-- The scheme of empty tuples of branches of `C` is isomorphic to the base `X`. -/
noncomputable def branchTupleEmptyIso (J : Type) [Finite J] [IsEmpty J] : C.branchTuple J ≅ X :=
  distinctFiberProductEmptyIso C.componentUnionToBase J

@[simp]
theorem branchTupleEmptyIso_hom (J : Type) [Finite J] [IsEmpty J] :
    (C.branchTupleEmptyIso J).hom = C.branchTupleToBase J :=
  distinctFiberProductEmptyIso_hom C.componentUnionToBase J

@[reassoc (attr := simp)]
theorem branchTupleEmptyIso_inv_toBase (J : Type) [Finite J] [IsEmpty J] :
    (C.branchTupleEmptyIso J).inv ≫ C.branchTupleToBase J = 𝟙 X :=
  distinctFiberProductEmptyIso_inv_base C.componentUnionToBase J

private noncomputable def stratumMapIso {J : Type} [Fintype J] (c : J ↪ C.ι) :
    (C.stratum (Finset.univ.map c)).subscheme ≅ (⨆ j : J, C.comp (c j)).subscheme :=
  have heq := C.stratum_univ_map c
  { hom := IdealSheafData.inclusion heq.ge
    inv := IdealSheafData.inclusion heq.le
    hom_inv_id := by simp
    inv_hom_id := by simp }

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
  simp only [branchTupleIso, Iso.trans_hom, Category.assoc, Sigma.ι_mapIso_hom_assoc, Iso.symm_hom]
  rw [sigmaι_distinctFiberProductSigmaIso_hom_base
    (fun i : C.ι ↦ (C.comp i).subscheme) (fun i : C.ι ↦ (C.comp i).subschemeι) J c]
  simp [stratumMapIso]

@[reassoc (attr := simp)]
theorem sigmaι_branchTupleIso_hom_π {J : Type} [Fintype J] (c : J ↪ C.ι) (j : J) :
    Sigma.ι _ c ≫ (C.branchTupleIso J).hom ≫ distinctFiberProduct.π C.componentUnionToBase J j =
      IdealSheafData.inclusion
        (C.comp_le_stratum (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)) ≫
        Sigma.ι (fun i : C.ι ↦ (C.comp i).subscheme) (c j) := by
  simp only [branchTupleIso, Iso.trans_hom, Category.assoc, Sigma.ι_mapIso_hom_assoc, Iso.symm_hom]
  rw [sigmaι_distinctFiberProductSigmaIso_hom_π
    (fun i : C.ι ↦ (C.comp i).subscheme) (fun i : C.ι ↦ (C.comp i).subschemeι) J c j]
  simp [stratumMapIso]

/-- Forgetting branches along `e : J' ↪ J` sends the `c`-stratum summand to the
`(e.trans c)`-stratum summand via the canonical inclusion of closed subschemes. -/
@[reassoc (attr := simp)]
theorem sigmaι_branchTupleIso_hom_map {J J' : Type} [Fintype J] [Fintype J']
    (e : J' ↪ J) (c : J ↪ C.ι) :
    Sigma.ι _ c ≫ (C.branchTupleIso J).hom ≫ distinctFiberProduct.map C.componentUnionToBase e =
      IdealSheafData.inclusion (C.stratum_mono (by
        rw [← Finset.map_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ _))) ≫
        Sigma.ι (fun c' : J' ↪ C.ι ↦ (C.stratum (Finset.univ.map c')).subscheme) (e.trans c) ≫
        (C.branchTupleIso J').hom := by
  ext1
  · simp
  · simp only [Category.assoc, distinctFiberProduct.map_π, sigmaι_branchTupleIso_hom_π]
    rename_i j'
    have hle : C.stratum (Finset.univ.map (e.trans c)) ≤ C.stratum (Finset.univ.map c) :=
      C.stratum_mono
        (by rw [← Finset.map_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ _))
    have hcomp : C.comp (c (e j')) ≤ C.stratum (Finset.univ.map (e.trans c)) :=
      C.comp_le_stratum (Finset.mem_map.mpr ⟨j', Finset.mem_univ _, rfl⟩)
    exact (IdealSheafData.inclusion_comp_assoc hcomp hle
      (Sigma.ι (fun i : C.ι ↦ (C.comp i).subscheme) (c (e j')))).symm

/-- When `#C.ι < #J`, there are no ordered `J`-tuples of distinct branches of `C`. -/
theorem isEmpty_branchTuple_of_card_lt (J : Type) [Finite J]
    (hcard : Nat.card C.ι < Nat.card J) : IsEmpty (C.branchTuple J) :=
  isEmpty_distinctFiberProduct_sigmaDesc_of_card_lt _ _ J hcard

end AlgebraicGeometry.Scheme.SNCData

namespace TauCeti.SmoothPair

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe v

namespace AlgebraicChart

variable {K : Type*} [Field K] {R : CommRingCat.{v}} {σ : K →+* R} {I : Ideal R}
  (c : AlgebraicChart K σ I)

/-- For the empty divisor (`r = 0`), `c.sncData.branchTuple J` is empty for nonempty `J`. -/
theorem isEmpty_branchTuple_of_r_eq_zero (hr : c.r = 0) (J : Type) [Finite J] [Nonempty J] :
    IsEmpty (c.sncData.branchTuple J) := by
  apply c.sncData.isEmpty_branchTuple_of_card_lt J
  simpa only [Nat.card_eq_fintype_card, c.card_sncData_ι, hr] using (Nat.card_pos : 0 < Nat.card J)

end AlgebraicChart

end TauCeti.SmoothPair
