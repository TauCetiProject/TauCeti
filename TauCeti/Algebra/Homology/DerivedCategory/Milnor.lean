/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# The Milnor sequence for a tower in the derived category

For a distinguished triangle with second arrow the product-difference map of a tower,
`DerivedCategory.milnor_shortExact` gives the Milnor sequence in degree `q` when cohomology
preserves the tower product in degrees `q - 1` and `q`. This is the triangle step of
[Stacks Project, Tag 0D6K](https://stacks.math.columbia.edu/tag/0D6K).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated

universe v u w

namespace DerivedCategory

open HomologySequence

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (F : ℕᵒᵖ ⥤ DerivedCategory C) [HasProduct fun n : ℕ ↦ F.obj (op n)]
  [HasProductsOfShape ℕ C]

local notation "e" F:arg " atDegree " q:arg =>
  piComparison (homologyFunctor _ q) (fun n : ℕ ↦ Functor.obj F (op n))

/-- The product comparison in degree `q` intertwines the difference maps. -/
lemma homologyFunctor_map_towerDifference (q : ℤ) :
    (homologyFunctor C q).map F.towerDifference ≫ e F atDegree q =
      e F atDegree q ≫ (F ⋙ homologyFunctor C q).towerDifference := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Category.assoc, piComparison_comp_π, ← Functor.map_comp,
    F.towerDifference_π, Functor.map_sub, Functor.map_comp]
  change _ = _ ≫ (F ⋙ homologyFunctor C q).towerDifference ≫
    Pi.π (fun n : ℕ ↦ (F ⋙ homologyFunctor C q).obj (op n)) n
  rw [Functor.towerDifference_π, Preadditive.comp_sub, ← Category.assoc, Functor.comp_map]
  have h (m : ℕ) :
      e F atDegree q ≫ Pi.π (fun n : ℕ ↦ (F ⋙ homologyFunctor C q).obj (op n)) m =
        (homologyFunctor C q).map (Pi.π (fun n : ℕ ↦ F.obj (op n)) m) :=
    piComparison_comp_π _ _ m
  rw [h, h]
variable {L : DerivedCategory C} (i : L ⟶ ∏ᶜ (fun n : ℕ ↦ F.obj (op n)))
  (p : ∏ᶜ (fun n : ℕ ↦ F.obj (op n)) ⟶ L⟦(1 : ℤ)⟧)


/-- The connecting map in degree `q - 1` descends to the first derived limit. -/
def milnorIn (hT : Triangle.mk i F.towerDifference p ∈ distTriang _) (q : ℤ)
    [IsIso (e F atDegree (q - 1))] :
    (F ⋙ homologyFunctor C (q - 1)).towerLimOne ⟶ (homologyFunctor C q).obj L :=
  cokernel.desc _ (inv (e F atDegree (q - 1)) ≫ δ (Triangle.mk i F.towerDifference p) (q - 1) q) (by
    rw [← cancel_epi (e F atDegree (q - 1)), ← Category.assoc,
      ← homologyFunctor_map_towerDifference]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, comp_zero]
    exact comp_δ _ hT (q - 1) q)

/-- The first arrow of the triangle induces a map to the limit of degree `q` cohomology. -/
def milnorOut (hT : Triangle.mk i F.towerDifference p ∈ distTriang _) (q : ℤ) :
    (homologyFunctor C q).obj L ⟶ (F ⋙ homologyFunctor C q).towerLim :=
  kernel.lift _ ((homologyFunctor C q).map i ≫ e F atDegree q) (by
    rw [Category.assoc, ← homologyFunctor_map_towerDifference, ← Category.assoc,
      ← Functor.map_comp, (show i ≫ F.towerDifference = 0 from
        comp_distTriang_mor_zero₁₂ (Triangle.mk i F.towerDifference p) hT),
          Functor.map_zero, zero_comp])

/-- The two comparison maps form the Milnor complex in degree `q`. -/
def milnor (hT : Triangle.mk i F.towerDifference p ∈ distTriang _) (q : ℤ)
    [IsIso (e F atDegree (q - 1))] : ShortComplex C :=
  ShortComplex.mk (milnorIn F i p hT q) (milnorOut F i p hT q) (by
    rw [← cancel_epi (cokernel.π (F ⋙ homologyFunctor C (q - 1)).towerDifference),
      ← cancel_mono (kernel.ι (F ⋙ homologyFunctor C q).towerDifference)]
    simp only [milnorIn, milnorOut, Category.assoc, kernel.lift_ι, cokernel.π_desc_assoc]
    rw [← Category.assoc (δ (Triangle.mk i F.towerDifference p) (q - 1) q),
      (show δ (Triangle.mk i F.towerDifference p) (q - 1) q ≫
        (homologyFunctor C q).map i = 0 from δ_comp _ hT (q - 1) q),
      zero_comp, zero_comp, comp_zero, comp_zero])

/-- The Milnor sequence of the supplied triangle in degree `q`. -/
lemma milnor_shortExact (hT : Triangle.mk i F.towerDifference p ∈ distTriang _) (q : ℤ)
    [IsIso (e F atDegree (q - 1))] [IsIso (e F atDegree q)] :
    (milnor F i p hT q).ShortExact := by
  let T := Triangle.mk i F.towerDifference p
  let A := homologyFunctor C (q - 1)
  let B := homologyFunctor C q
  let S := ShortComplex.mk (δ T (q - 1) q) (B.map T.mor₁) (δ_comp T hT (q - 1) q)
  let R := milnor F i p hT q
  let J := ShortComplex.mk R.f (R.g ≫ kernel.ι (F ⋙ B).towerDifference)
    ((R.zero_assoc (kernel.ι (F ⋙ B).towerDifference)).trans zero_comp)
  let φ : S ⟶ J :=
    { τ₁ := e F atDegree (q - 1) ≫ cokernel.π (F ⋙ A).towerDifference
      τ₂ := 𝟙 (B.obj L)
      τ₃ := e F atDegree q
      comm₁₂ := by
        dsimp [S, J, R, T, B, A, milnor, milnorIn]
        rw [Category.assoc, cokernel.π_desc, IsIso.hom_inv_id_assoc, Category.comp_id]
      comm₂₃ := by
        dsimp [S, J, R, T, B, milnor, milnorOut]
        rw [Category.id_comp, kernel.lift_ι] }
  let χ : R ⟶ J :=
    { τ₁ := 𝟙 R.X₁
      τ₂ := 𝟙 R.X₂
      τ₃ := kernel.ι (F ⋙ B).towerDifference
      comm₁₂ := by simp only [J, Category.id_comp, Category.comp_id]
      comm₂₃ := by simp only [J, Category.id_comp] }
  have : Epi φ.τ₁ := epi_comp (e F atDegree (q - 1)) (cokernel.π (F ⋙ A).towerDifference)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (B.obj L)))
  have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
  have : Epi χ.τ₁ := by dsimp [χ]; infer_instance
  have : IsIso χ.τ₂ := by dsimp [χ]; infer_instance
  have : Mono χ.τ₃ := inferInstanceAs (Mono (kernel.ι (F ⋙ B).towerDifference))
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono χ).mpr
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (exact₁ T hT (q - 1) q))
  · let U := ShortComplex.mk (A.map T.mor₂) (δ T (q - 1) q) (comp_δ T hT (q - 1) q)
    let V := ShortComplex.mk (F ⋙ A).towerDifference (inv (e F atDegree (q - 1)) ≫ δ T (q - 1) q)
      (by
        rw [← cancel_epi (e F atDegree (q - 1)), ← Category.assoc,
          ← homologyFunctor_map_towerDifference]
        simp only [Category.assoc, IsIso.hom_inv_id_assoc, comp_zero]
        exact comp_δ _ hT (q - 1) q)
    let ψ : U ⟶ V :=
      { τ₁ := e F atDegree (q - 1), τ₂ := e F atDegree (q - 1), τ₃ := 𝟙 (U.X₃)
        comm₁₂ := (homologyFunctor_map_towerDifference F (q - 1)).symm
        comm₂₃ := by
          dsimp [U, V]
          rw [IsIso.hom_inv_id_assoc, Category.comp_id] }
    have : Epi ψ.τ₁ := inferInstanceAs (Epi (e F atDegree (q - 1)))
    have : IsIso ψ.τ₂ := by dsimp [ψ, A, B]; infer_instance
    have : Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 U.X₃))
    exact (ShortComplex.exact_iff_mono_cokernel_desc V).mp
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp (exact₃ T hT (q - 1) q))
  · let U := ShortComplex.mk (B.map T.mor₁) (B.map T.mor₂)
      (by rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero])
    let V := ShortComplex.mk (B.map i ≫ e F atDegree q) (F ⋙ B).towerDifference
      (by
        rw [Category.assoc, ← homologyFunctor_map_towerDifference, ← Category.assoc,
          ← Functor.map_comp, (show i ≫ F.towerDifference = 0 from
        comp_distTriang_mor_zero₁₂ (Triangle.mk i F.towerDifference p) hT),
          Functor.map_zero, zero_comp])
    let ψ : U ⟶ V :=
      { τ₁ := 𝟙 (U.X₁), τ₂ := e F atDegree q, τ₃ := e F atDegree q
        comm₁₂ := by
          dsimp [U, V, T]
          rw [Category.id_comp]
        comm₂₃ := (homologyFunctor_map_towerDifference F q).symm }
    have : Epi ψ.τ₁ := by dsimp [ψ, A, B]; infer_instance
    have : IsIso ψ.τ₂ := by dsimp [ψ, A, B]; infer_instance
    have : Mono ψ.τ₃ := by dsimp [ψ, A, B]; infer_instance
    exact (ShortComplex.exact_iff_epi_kernel_lift V).mp
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp (exact₂ T hT q))

end DerivedCategory
