/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.MacLaneCubical.Basic

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.Homology.Single.Cokernel

/-!
# The augmentation of Mac Lane's cubical construction

Let `F : C ⥤ D` be a functor between preadditive categories, not assumed additive, and let
`α : F ⟶ L` be a natural transformation to an additive functor. Since `L` has no deviation from
additivity, `α` extends to an augmentation `Q(F)(A) ⟶ L(A)[0]` of the cubical construction
`CategoryTheory.Functor.macLaneComplex`, natural in `A`
(`CategoryTheory.Functor.macLaneAugmentation`). For the functor `A ↦ ℤ[A]` on abelian groups and the
counit `ℤ[A] ⟶ A` this is the map `[a] ↦ a`, not the map sending every `[a]` to `1`.

In degree `0` the augmentation is a quasi-isomorphism exactly when the sequence
`F(A²) ⟶ F(A) ⟶ L(A) ⟶ 0` is exact, where the first map is the deviation
`F(p₀ + p₁) - F(p₀) - F(p₁)` at the two projections
(`CategoryTheory.Functor.quasiIsoAt_macLaneAugmentation_app_iff`).

## References

* S. Mac Lane, *Homologie des anneaux et des modules*, Colloque de topologie algébrique, Louvain,
  1956, 55–80.
-/

public section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasFiniteProducts C]

private theorem aug_naturality {F L : C ⥤ D} (α : F ⟶ L) {A B : C} (f : A ⟶ B) :
    F.map (cubePowerMap f 0) ≫ F.map (Pi.π _ default) ≫ α.app B =
      (F.map (Pi.π _ default) ≫ α.app A) ≫ L.map f := by
  rw [← F.map_comp_assoc, Limits.Pi.map_π, F.map_comp_assoc, α.naturality, Category.assoc]

variable [Preadditive C] [Preadditive D] {F L : C ⥤ D} [L.Additive] (α : F ⟶ L)

variable (F) in
/-- The differential in degree `1`, after identifying `A^(2⁰)` with `A`, is the deviation of `F` at
the two projections of `A^(2¹)`. -/
@[reassoc]
theorem macLaneFace_zero_comp_map_π (A : C) :
    F.macLaneFace A (0 : Fin 1) ≫ F.map (Pi.π _ default) =
      F.deviation (Pi.π (fun _ : Fin 1 → Bool ↦ A) fun _ ↦ false) (Pi.π _ fun _ ↦ true) := by
  have h (ε : Bool) : (0 : Fin 1).insertNth (α := fun _ ↦ Bool) ε default = fun _ ↦ ε := by
    ext i
    rw [Fin.fin_one_eq_zero i, Fin.insertNth_apply_same]
  simp only [macLaneFace_def, deviation_comp_map, cubePowerFace_π, h]

private theorem d_one_zero_comp (A : C) :
    F.macLaneFace A (0 : Fin 1) ≫ F.map (Pi.π _ default) ≫ α.app A = 0 := by
  rw [α.naturality, macLaneFace_comp_app_assoc, macLaneFace_def, L.deviation_eq_zero, zero_comp,
    comp_zero]

variable [HasZeroObject D]

/-- The augmentation `Q(F)(A) ⟶ L(A)[0]` given by a natural transformation `α : F ⟶ L` to an
additive functor `L`. -/
noncomputable def macLaneAugmentation : F.macLaneComplex ⟶ L ⋙ ChainComplex.single₀ D where
  app A := (ChainComplex.toSingle₀Equiv _ _).symm ⟨F.map (Pi.π _ default) ≫ α.app A, by
    rw [macLaneComplex_obj_d_one_zero]
    exact d_one_zero_comp α A⟩
  naturality A B f := by
    refine (ChainComplex.toSingle₀Equiv _ _).injective (Subtype.ext ?_)
    simp only [ChainComplex.toSingle₀Equiv_apply_coe, HomologicalComplex.comp_f, comp_map,
      ChainComplex.single₀_map_f_zero, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
    exact aug_naturality α f

@[simp]
theorem macLaneAugmentation_app_f_zero (A : C) :
    ((macLaneAugmentation α).app A).f 0 = F.map (Pi.π _ default) ≫ α.app A :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The augmentation is natural in the functor `F`. -/
@[reassoc (attr := simp)]
theorem macLaneComplexMapNatTrans_comp_macLaneAugmentation {F' : C ⥤ D} (β : F' ⟶ F) :
    macLaneComplexMapNatTrans β ≫ macLaneAugmentation α = macLaneAugmentation (β ≫ α) := by
  ext A : 2
  refine (ChainComplex.toSingle₀Equiv _ _).injective (Subtype.ext ?_)
  simp only [ChainComplex.toSingle₀Equiv_apply_coe, NatTrans.comp_app, HomologicalComplex.comp_f,
    macLaneAugmentation_app_f_zero, macLaneComplexMapNatTrans_app_f]
  exact (β.naturality_assoc _ _).symm

/-- The sequence `F(A²) ⟶ F(A) ⟶ L(A)` whose first map is the deviation of `F` at the two
projections and whose second map is `α`. -/
noncomputable abbrev additivityShortComplex (A : C) : ShortComplex D :=
  ShortComplex.mk
    (F.deviation (Pi.π (fun _ : Fin 1 → Bool ↦ A) fun _ ↦ false) (Pi.π _ fun _ ↦ true))
    (α.app A) (by rw [deviation_comp_app, L.deviation_eq_zero, comp_zero])

/-- The augmentation `Q(F)(A) ⟶ L(A)[0]` is a quasi-isomorphism in degree `0` exactly when
`F(A²) ⟶ F(A) ⟶ L(A) ⟶ 0` is exact. -/
theorem quasiIsoAt_macLaneAugmentation_app_iff {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [HasFiniteProducts C] [Abelian D] {F L : C ⥤ D} [L.Additive] (α : F ⟶ L)
    (A : C) :
    QuasiIsoAt ((macLaneAugmentation α).app A) 0 ↔
      (additivityShortComplex α A).Exact ∧ Epi (α.app A) := by
  let e : cubePower A 0 ≅ A := productUniqueIso _
  have he : e.hom = Pi.π _ default :=
    (productUniqueIso_hom _).trans
      (congrArg (Pi.π fun _ : Fin 0 → Bool ↦ A) (Subsingleton.elim _ _))
  have h₁₂ : (additivityShortComplex α A).f = F.macLaneFace A (0 : Fin 1) ≫ F.map e.hom := by
    rw [he, macLaneFace_zero_comp_map_π]
  have h₂₃ : F.map e.hom ≫ α.app A = ((macLaneAugmentation α).app A).f 0 := by
    rw [macLaneAugmentation_app_f_zero, he]
  rw [ChainComplex.quasiIsoAt_zero_iff_exact_and_epi_f_zero]
  exact ShortComplex.exact_and_epi_g_iff_of_iso
    (ShortComplex.isoMk (Iso.refl (F.obj (cubePower A 1))) (F.mapIso e) (Iso.refl (L.obj A))
      ((Category.id_comp _).trans (h₁₂.trans
        (congrArg (· ≫ F.map e.hom) (F.macLaneComplex_obj_d_one_zero A).symm)))
      (h₂₃.trans (Category.comp_id _).symm))

end CategoryTheory.Functor
