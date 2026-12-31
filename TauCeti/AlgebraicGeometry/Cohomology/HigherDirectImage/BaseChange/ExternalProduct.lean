/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Transform
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ExternalProduct
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula

/-!
# Higher direct image transforms of external products

Fix a commutative square `g' ≫ f = f' ≫ g` and an isomorphism `R^q f_* M ≅ 𝒪_Y`. Suppose that
base change at `M` in degree `q` and the unit of `g^* ⊣ g_*` at the structure sheaf are invertible.

* `CategoryTheory.CommSq.exists_higherDirectImageTransform_externalProduct` factors the
  transform of an external product through the direct image of a section of a vector bundle.
* `CategoryTheory.CommSq.exists_isIso_higherDirectImageTransform_sum_externalProduct_iff`
  tests invertibility of the transform of an integral combination for a common bundle `E`.
  Cancelling the pushforward of the bundle comparison `Ψ` leaves a sum of maps into `g_* E`.

The factorization uses `CategoryTheory.CommSq.higherDirectImageTransform_eq_unit_comp`
and naturality of the transform in the source and target.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe v u

namespace CategoryTheory.CommSq

variable {X Y Z P : Scheme.{u}} {f : X ⟶ Y} {g : Z ⟶ Y} {f' : P ⟶ Z} {g' : P ⟶ X}

variable (w : CommSq g' f' f g) (q : ℕ) {M : X.Modules}

/-- Suppose that `R^q f_* M ≅ 𝒪_Y`, base change at `M` in degree `q` is invertible and
the adjunction unit for `g` is invertible at the structure sheaf. Then the transform of
`s ⊠ m` factors as `R^q f_* m`, a fixed isomorphism `τ` and the pushforward of the composite
of `s` with an isomorphism `Ψ` depending on the bundle. -/
theorem exists_higherDirectImageTransform_externalProduct
    [IsIso ((higherDirectImageBaseChange w.w q).app M)]
    [IsIso ((pullbackPushforwardAdjunction g).unit.app (𝟙_ Y.Modules))]
    (t : (f.higherDirectImage q).obj M ≅ 𝟙_ Y.Modules) :
    ∃ τ : (f.higherDirectImage q).obj M ≅ (pushforward g).obj (𝟙_ Z.Modules),
      ∀ E : FiniteLocallyFreeSheaf Z, ∃ Ψ : E.obj ≅ (f'.higherDirectImage q).obj
          ((pullback f').obj E.obj ⊗ (pullback g').obj M),
        ∀ {N : X.Modules} (s : Γ(E.obj, ⊤)) (m : N ⟶ M),
          higherDirectImageTransform w q (f'.externalProduct g' s m) =
            (f.higherDirectImage q).map m ≫ τ.hom ≫
              (pushforward g).map
                ((E.obj.unitHomEquivTop.symm s : 𝟙_ Z.Modules ⟶ E.obj) ≫ Ψ.hom) := by
  let E₁ : FiniteLocallyFreeSheaf Z := ⟨𝟙_ Z.Modules, (isFiniteLocallyFree Z).prop_unit⟩
  let F := (pullback g').obj M
  let κ : F ⟶ (pullback f').obj (𝟙_ Z.Modules) ⊗ F :=
    (λ_ _).inv ≫ (pullbackObjUnitIso f').inv ▷ F
  have hunit : IsIso ((pullbackPushforwardAdjunction g).unit.app
      ((f.higherDirectImage q).obj M)) :=
    (NatTrans.isIso_app_iff_of_iso _ t).mpr inferInstance
  have hκ : IsIso (higherDirectImageTransform w q κ) := by
    rw [higherDirectImageTransform_eq_unit_comp]
    infer_instance
  -- Trivialize the direct image on the corner before choosing the bundle.
  let e : 𝟙_ Z.Modules ≅ (f'.higherDirectImage q).obj F :=
    (pullbackObjUnitIso g).symm ≪≫ (pullback g).mapIso t.symm ≪≫
      asIso ((higherDirectImageBaseChange w.w q).app M)
  let Ψ (E : FiniteLocallyFreeSheaf Z) :=
    (ρ_ E.obj).symm ≪≫ whiskerLeftIso E.obj e ≪≫
      (f'.higherDirectImageTensorLeftModulesIso E q).app F
  refine ⟨asIso (higherDirectImageTransform w q κ) ≪≫ (pushforward g).mapIso (Ψ E₁).symm,
    fun E ↦ ⟨Ψ E, fun {N} s m ↦ ?_⟩⟩
  let a : 𝟙_ Z.Modules ⟶ E.obj := E.obj.unitHomEquivTop.symm s
  have hs : a ≫ (Ψ E).hom =
      (Ψ E₁).hom ≫ (f'.higherDirectImage q).map ((pullback f').map a ▷ F) := by
    have h := f'.whiskerRight_comp_higherDirectImageTensorLeftModulesIso_hom_app
      (E₁ := E₁) (E₂ := E) ⟨a⟩ q F
    dsimp only at h
    simp only [Ψ, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
    rw [← h, rightUnitor_inv_naturality_assoc, whiskerLeftIso_hom, whiskerLeftIso_hom,
      ← whisker_exchange_assoc]
  have hfac : f'.externalProduct g' s m =
      (pullback g').map m ≫ κ ≫ (pullback f').map a ▷ F := by
    simp only [Scheme.Hom.externalProduct_def, Scheme.Hom.pullbackSectionsLE_top,
      unitHomEquivTop_symm_pullbackSections, κ, a, F, Category.assoc, ← comp_whiskerRight]
    -- The section equivalence uses the unit of SheafOfModules, the tensor unit of P.Modules.
    rfl
  rw [hfac, ← map_comp_higherDirectImageTransform, ← higherDirectImageTransform_comp_map]
  rw [hs]
  simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_assoc]

/-- Suppose `R^q f_* M ≅ 𝒪_Y`, base change at `M` in degree `q` is invertible and the adjunction
unit for `g` is invertible at `𝒪_Y`. There is a single isomorphism `τ : R^q f_* M ≅ g_* 𝒪_Z`
such that for every vector bundle `E` on `Z` the transform of `∑ cᵢ • (sᵢ ⊠ mᵢ)` is invertible
exactly when the sum `∑ cᵢ • (R^q f_* mᵢ ≫ τ ≫ g_* sᵢ)` into `g_* E` is invertible, for
finite families with integer coefficients. -/
theorem exists_isIso_higherDirectImageTransform_sum_externalProduct_iff
    [IsIso ((higherDirectImageBaseChange w.w q).app M)]
    [IsIso ((pullbackPushforwardAdjunction g).unit.app (𝟙_ Y.Modules))]
    (t : (f.higherDirectImage q).obj M ≅ 𝟙_ Y.Modules) :
    ∃ τ : (f.higherDirectImage q).obj M ≅ (pushforward g).obj (𝟙_ Z.Modules),
      ∀ (E : FiniteLocallyFreeSheaf Z) {N : X.Modules} {ι : Type v} (I : Finset ι)
        (s : ι → Γ(E.obj, ⊤)) (m : ι → (N ⟶ M)) (c : ι → ℤ),
          IsIso (higherDirectImageTransform w q
            (∑ i ∈ I, c i • f'.externalProduct g' (s i) (m i))) ↔
          IsIso (∑ i ∈ I, c i • ((f.higherDirectImage q).map (m i) ≫ τ.hom ≫
            (pushforward g).map (E.obj.unitHomEquivTop.symm (s i)))) := by
  obtain ⟨τ, hτ⟩ := exists_higherDirectImageTransform_externalProduct w q t
  refine ⟨τ, fun E N ι I s m c ↦ ?_⟩
  obtain ⟨Ψ, hΨ⟩ := hτ E
  rw [← isIso_comp_right_iff (∑ i ∈ I, _) ((pushforward g).map Ψ.hom)]
  refine iff_of_eq (congrArg _ ?_)
  rw [higherDirectImageTransform_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [higherDirectImageTransform_zsmul, hΨ, Preadditive.zsmul_comp]
  have hmap := (pushforward g).map_comp (E.obj.unitHomEquivTop.symm (s i) : 𝟙_ Z.Modules ⟶ E.obj)
    Ψ.hom
  rw [hmap]
  simp only [Category.assoc]

end CategoryTheory.CommSq
