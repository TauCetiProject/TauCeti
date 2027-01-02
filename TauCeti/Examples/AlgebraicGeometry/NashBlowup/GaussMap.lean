/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.GaussMap
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Free
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Examples of Gauss maps

* The Nash blowup of a scheme locally of finite presentation over `Spec R` and immersed in affine
  space over `Spec R` is the closure of the graph of the Gauss map
  of the coordinates.
* For affine `n`-space itself, the Grassmannian of rank-`n` quotients of the free sheaf of rank `n`
  is the base, so the Gauss map is the structure morphism, and the closure of its graph is affine
  space.
* For the line `y = 2x` in the affine plane, the Gauss map is constant with value the quotient
  `(1, 2) : R² ⟶ R`, that is, the point `[1 : 2]`. The kernel of this quotient, spanned by
  `(-2, 1)`, gives the conormal direction `[-2 : 1]`. Over a field this is another point, except in
  characteristic `5`, where `(-2, 1) = -2 • (1, 2)`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.Examples.GaussMap

variable (R : Type u) [CommRing R]

/-- The Nash blowup of a scheme locally of finite presentation over `Spec R` and immersed in affine
space over `Spec R` is the closure of the graph of the Gauss
map of the coordinates. -/
example {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of R))] {ι : Type u} [Finite ι]
    (i : X ⟶ 𝔸(ι; Spec (.of R))) [i.IsOver (Spec (.of R))] [IsImmersion i] (d : ℕ) :
    ∃ e : nashBlowup R X d ≅ graphClosure _ _ _
        (gaussMap R (fun j ↦ i.appTop (AffineSpace.coord _ j)) d) (gaussMap_toBase R _ d),
      e.hom ≫ graphClosureFst _ _ _ _ _ = nashBlowupHom R X d :=
  ⟨nashBlowupIsoGraphClosure R _ d, by simp⟩

section AffineSpace

variable (ι : Type u) [Finite ι]

/-- The Gauss map of affine `n`-space is the structure morphism to the base, which is the
Grassmannian of rank-`n` quotients of the free sheaf of rank `n`. -/
theorem gaussMap_affineSpace :
    gaussMap R (X := 𝔸(ι; Spec (.of R))) (AffineSpace.coord _) (Nat.card ι) =
      (smoothLocusOfDim R 𝔸(ι; Spec (.of R)) (Nat.card ι)).ι ≫
        (𝔸(ι; Spec (.of R)) ↘ Spec (.of R)) ≫
          inv (Scheme.Modules.grassmannianToBase
            (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj (Nat.card ι)) := by
  rw [← Category.assoc, IsIso.eq_comp_inv, gaussMap_toBase]

/-- The closure of the graph of the Gauss map of affine `n`-space is affine `n`-space. -/
theorem isIso_graphClosureFst_gaussMap_affineSpace :
    IsIso (graphClosureFst _ _ _
      (gaussMap R (X := 𝔸(ι; Spec (.of R))) (AffineSpace.coord _) (Nat.card ι))
      (gaussMap_toBase R _ _)) := by
  have := AffineSpace.smoothOfRelativeDimension_of_card_eq (Spec (.of R)) (rfl : Nat.card ι = _)
  have h := nashBlowupIsoGraphClosure_hom_graphClosureFst R
    (X := 𝔸(ι; Spec (.of R))) (AffineSpace.coord _) (Nat.card ι)
  rw [← Iso.eq_inv_comp] at h
  rw [h]
  infer_instance

end AffineSpace

/-! ### The line `y = 2x` -/

section Line

/-- The coordinates `(t, 2t)` on the affine line. -/
def lineCoord (j : ULift.{u} (Fin 2)) : Γ(𝔸(PUnit.{u + 1}; Spec (.of R)), ⊤) :=
  ![AffineSpace.coord _ .unit, 2 * AffineSpace.coord _ .unit] j.down

/-- The line `y = 2x` in the affine plane, as the morphism `t ↦ (t, 2t)`. -/
def line : 𝔸(PUnit.{u + 1}; Spec (.of R)) ⟶ 𝔸(ULift.{u} (Fin 2); Spec (.of R)) :=
  AffineSpace.homOfVector (𝔸(PUnit; Spec (.of R)) ↘ Spec (.of R)) (lineCoord R)

instance isOver_line : (line R).IsOver (Spec (.of R)) :=
  ⟨AffineSpace.homOfVector_over _ _⟩

theorem line_appTop_coord (j : ULift.{u} (Fin 2)) :
    (line R).appTop (AffineSpace.coord _ j) = lineCoord R j :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- The line is a closed subscheme of the plane: the first projection is a retraction. -/
instance isClosedImmersion_line : IsClosedImmersion (line R) := by
  let q : 𝔸(ULift.{u} (Fin 2); Spec (.of R)) ⟶ 𝔸(PUnit.{u + 1}; Spec (.of R)) :=
    AffineSpace.reindex (fun _ ↦ ⟨0⟩) _
  have h : line R ≫ q = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · simp [line, q]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        line_appTop_coord]
      simp [lineCoord]
  have : IsSeparated (q ≫ 𝔸(PUnit; Spec (.of R)) ↘ Spec (.of R)) := by
    rw [AffineSpace.reindex_over]
    infer_instance
  have : IsSeparated q := IsSeparated.of_comp _ (𝔸(PUnit; Spec (.of R)) ↘ Spec (.of R))
  exact (line R).isClosedImmersion_of_comp_eq_id h

/-- The quotient `(1, 2) : 𝒪² ⟶ 𝒪` of free sheaves on `Spec R`. -/
def oneTwo : FiniteLocallyFreeSheaf.free (Spec (.of R)) (ULift.{u} (Fin 2)) ⟶
    FiniteLocallyFreeSheaf.free (Spec (.of R)) PUnit.{u + 1} :=
  FiniteLocallyFreeSheaf.freeMatrixHom (.of fun _ j ↦ ![1, 2] j.down)

instance epi_oneTwo : Epi (oneTwo R).hom := by
  have h : FiniteLocallyFreeSheaf.freeMatrixHom
      (.of fun j _ ↦ ![1, 0] j.down : Matrix (ULift.{u} (Fin 2)) PUnit.{u + 1} Γ(Spec (.of R), ⊤)) ≫
        oneTwo R = 𝟙 _ := by
    rw [oneTwo, ← FiniteLocallyFreeSheaf.freeMatrixHom_mul,
      ← FiniteLocallyFreeSheaf.freeMatrixHom_one]
    congr 1
    ext
    rw [Matrix.mul_apply, ← Equiv.ulift.symm.sum_comp]
    simp
  exact epi_of_epi_fac (congrArg (·.hom) h)

/-- The point `[1 : 2]` of the Grassmannian of rank-one quotients of `𝒪²`: the image of the unique
point `Spec R ⟶ G(1, 𝒪) = Spec R` under the closed immersion induced by the quotient `(1, 2)`. -/
def linePoint : Spec (.of R) ⟶ Scheme.Modules.grassmannian
    (FiniteLocallyFreeSheaf.free (Spec (.of R)) (ULift.{u} (Fin 2))).obj 1 :=
  have := FiniteLocallyFreeSheaf.isIso_grassmannianToBase_of_rank_eq
    (FiniteLocallyFreeSheaf.free (Spec (.of R)) PUnit.{u + 1}) (k := 1) (by simp)
  inv (Scheme.Modules.grassmannianToBase
    (FiniteLocallyFreeSheaf.free (Spec (.of R)) PUnit.{u + 1}).obj 1) ≫
      (oneTwo R).hom.grassmannianComap 1

/-- **The Gauss map of the line `y = 2x` is constant with value `[1 : 2]`.** -/
theorem gaussMap_line :
    gaussMap R (fun j ↦ (line R).appTop (AffineSpace.coord _ j)) 1 =
      (smoothLocusOfDim R 𝔸(PUnit.{u + 1}; Spec (.of R)) 1).ι ≫
        (𝔸(PUnit.{u + 1}; Spec (.of R)) ↘ Spec (.of R)) ≫ linePoint R := by
  have := FiniteLocallyFreeSheaf.isIso_grassmannianToBase_of_rank_eq
    (FiniteLocallyFreeSheaf.free (Spec (.of R)) PUnit.{u + 1}) (k := 1) (by simp)
  rw [← gaussMap_grassmannianComap R _ 1 (AffineSpace.coord _) (oneTwo R).hom ?_, linePoint,
    ← gaussMap_toBase_assoc R (AffineSpace.coord _) 1, IsIso.hom_inv_id_assoc]
  rw [pullbackCoordinateDifferentials_def, pullbackCoordinateDifferentials_def, oneTwo]
  -- Composites with Mathlib's `pullbackObjFreeIso` are not reducibly composites in `X.Modules`, so
  -- `rw` does not see them and the pullback rule for matrices enters by `Eq.trans`.
  refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
    (FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom _ _)).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  have h2 : (𝔸(PUnit.{u + 1}; Spec (.of R)) ↘ Spec (.of R)).appTop 2 = 2 :=
    map_ofNat (𝔸(PUnit.{u + 1}; Spec (.of R)) ↘ Spec (.of R)).appTop.hom 2
  refine (freeMatrixHom_comp_coordinateDifferentials R _ ?_ _).trans ?_
  · rintro _ ⟨j⟩
    fin_cases j
    · simp
    · simp only [Matrix.map_apply, Matrix.of_apply]
      refine (congrArg _ (h2.trans one_add_one_eq_two.symm)).trans ?_
      rw [map_add, PresheafOfModulesOfCommRing.Derivation.d_one, add_zero]
  · congr 1
    funext j
    rw [line_appTop_coord, lineCoord]
    obtain ⟨j⟩ := j
    fin_cases j
    · simp
    · simpa using congrArg (· * _) h2

end Line

end TauCeti.Examples.GaussMap
