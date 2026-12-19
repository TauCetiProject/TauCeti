/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Sheaf
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Transition
public import TauCeti.Geometry.Toric.Algebraic.Regular
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Line-bundle structure of Cartier invariant divisors on toric schemes

For an invariant divisor `D = ∑ a_ρ D_ρ` on a fan `Φ`, every local Cartier character `m_σ : M`
with `m_σ(v_ρ) = -a_ρ` for all rays `ρ ≤ σ` trivializes `S_σ(D)` over `R[P_σ]` via
`TauCeti.Toric.Fan.coneDivisorSectionsCartierEquiv`. On overlaps `σ ⊓ τ`, two frames `m_σ` and
`m_τ` differ by the unit `χ^{m_σ - m_τ}` in `R[(σ ⊓ τ)ᵛ]`.

This file promotes those frames to the glued sheaf `O(D) = Φ.divisorSheaf R a`: chart
trivializations `𝒪_{U_σ} ≅ O(D)|_{U_σ}` and overlap transition
automorphisms, invertibility for locally Cartier divisors (in particular over regular fans), and
global triviality when a single character gives the frame on every chart, including `D = 0`.

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Proposition 4.2.6, Theorem 4.2.8 and §6.0.
* W. Fulton, *Introduction to Toric Varieties*, §§3.3–3.4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory AddMonoidAlgebra

open scoped AlgebraMonoidAlgebra Pointwise

namespace TauCeti.Toric.Fan

universe u

section Invertibility

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

private def cartierFrameIso {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (𝟙_ (affineChart R Φ.lattice σ).Modules) ≅ tilde (Φ.coneDivisorSectionsModuleCat R σ a) :=
  tildeSelf.symm ≪≫ (tilde.functor _).mapIso
    (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso

private theorem cartierFrameIso_hom_app_one {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (U : (affineChart R Φ.lattice σ).Opens) :
    (cartierFrameIso R hm).hom.app U (1 : Γ(affineChart R Φ.lattice σ, U)) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a) U
        (coneDivisorSectionsCartierEquiv (R := R) hm 1) := by
  rw [← TauCeti.AlgebraicGeometry.tilde_toOpen_one
    (CommRingCat.of (affineChartRing R Φ.lattice σ.val)) U]
  exact TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen _ U 1

variable (Φ) in
/-- The trivialization `𝒪_{U_σ} ≅ O(D)|_{U_σ}` determined by a local Cartier frame `m` on `σ`. -/
def divisorSheafChartTrivialization {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (𝟙_ (affineChart R Φ.lattice σ).Modules) ≅
      (Φ.divisorSheaf R a).restrict (Φ.affineChartι R σ) :=
  cartierFrameIso R hm ≪≫ (Φ.restrictDivisorSheafIso R a σ).symm

/-- Reading a Cartier chart trivialization through `restrictDivisorSheafIso` gives the `tilde`
map of `coneDivisorSectionsCartierEquiv`. -/
@[simp]
theorem divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom {σ : Φ.cones}
    {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (Φ.divisorSheafChartTrivialization R hm).hom ≫ (Φ.restrictDivisorSheafIso R a σ).hom =
      (tildeSelf (R := CommRingCat.of (affineChartRing R Φ.lattice σ.val))).inv ≫
        (tilde.functor _).map (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso.hom := by
  dsimp only [divisorSheafChartTrivialization, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (tildeSelf.inv ≫ ·) ((tilde.functor _).mapIso_hom _)

variable (Φ) in
/-- Restricting `divisorSheafChartTrivialization` along a face morphism `f : τ ⟶ σ` in the fan
diagram to `(Φ.divisorSheaf R a).restrict (Φ.affineChartι R τ)`. -/
def divisorSheafChartTrivializationRestrict {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    (𝟙_ (affineChart R Φ.lattice τ).Modules) ≅
      (Φ.divisorSheaf R a).restrict (Φ.affineChartι R τ) :=
  (Scheme.Modules.restrictUnitIso (Spec.map (chartRestrictRingHom R (leOfHom f)))).symm ≪≫
    (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).mapIso
      (Φ.divisorSheafChartTrivialization R hm) ≪≫
    ((Scheme.Modules.restrictFunctorComp (Spec.map (chartRestrictRingHom R (leOfHom f)))
      (Φ.affineChartι R σ)).app (Φ.divisorSheaf R a)).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr
      (Φ.specMap_chartRestrictRingHom_comp_affineChartι R (leOfHom f))).app (Φ.divisorSheaf R a)

/-- The restricted frame is obtained by restricting the chart frame and identifying the
composite chart map with the chart map of the face. -/
theorem divisorSheafChartTrivializationRestrict_def {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    Φ.divisorSheafChartTrivializationRestrict R hm f =
      (Scheme.Modules.restrictUnitIso (Spec.map (chartRestrictRingHom R (leOfHom f)))).symm ≪≫
        (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).mapIso
          (Φ.divisorSheafChartTrivialization R hm) ≪≫
        ((Scheme.Modules.restrictFunctorComp (Spec.map (chartRestrictRingHom R (leOfHom f)))
          (Φ.affineChartι R σ)).app (Φ.divisorSheaf R a)).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr
          (Φ.specMap_chartRestrictRingHom_comp_affineChartι R (leOfHom f))).app
            (Φ.divisorSheaf R a) :=
  (rfl)

private theorem restrict_tildeCartier_eq {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    (Scheme.Modules.restrictUnitIso (Spec.map (chartRestrictRingHom R (leOfHom f)))).inv ≫
        (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).map
          (cartierFrameIso R hm).hom ≫
        ((Scheme.Modules.restrictAdjunction
          (Spec.map (chartRestrictRingHom R (leOfHom f)))).homEquiv _ _).symm
          (TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
            (coneDivisorSectionsRestrictHom R (leOfHom f) a)) =
      (cartierFrameIso R (fun ρ hρ ↦ hm ρ (hρ.trans (leOfHom f)))).hom := by
  let g := Spec.map (chartRestrictRingHom R (leOfHom f))
  apply (Scheme.Modules.unitHomEquivTop _).injective
  -- The tensor unit in `Scheme.Modules` unfolds to the unit of the underlying module sheaves.
  erw [← Category.assoc, Scheme.Modules.unitHomEquivTop_comp, Scheme.Modules.unitHomEquivTop_comp]
  have hunit : (Scheme.Modules.unitHomEquivTop _ (Scheme.Modules.restrictUnitIso g).inv) =
      (1 : Γ(affineChart R Φ.lattice σ, g ''ᵁ ⊤)) :=
    (Scheme.Modules.unitHomEquivTop_apply _ _).trans (map_one (g.appIso ⊤).inv.hom)
  -- A section of a restricted sheaf is computed over the image open in the original sheaf.
  erw [hunit, cartierFrameIso_hom_app_one R hm (g ''ᵁ ⊤)]
  rw [TauCeti.AlgebraicGeometry.restrictAdjunction_homEquiv_symm_tildeToPushforward_app_toOpen,
    coneDivisorSectionsRestrictHom_cartierEquiv, map_one]
  exact ((Scheme.Modules.unitHomEquivTop_apply _ _).trans
    (cartierFrameIso_hom_app_one R _ ⊤)).symm

/-- Restricting a chart trivialization from `σ` to a face `τ ≤ σ` gives the chart trivialization
on `τ` associated to the same character `m`. -/
theorem divisorSheafChartTrivializationRestrict_eq {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    Φ.divisorSheafChartTrivializationRestrict R hm f =
      Φ.divisorSheafChartTrivialization R (fun ρ hρ ↦ hm ρ (hρ.trans (leOfHom f))) := by
  ext1
  rw [← cancel_mono (Φ.restrictDivisorSheafIso R a τ).hom,
    Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  rw [divisorSheafChartTrivializationRestrict_def]
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [restrictDivisorSheafIso_hom_naturality R a f, Iso.inv_hom_id_assoc]
  -- The mapped chart isomorphism lives on the restriction of the structure sheaf.
  erw [Functor.mapIso_hom, ← Functor.map_comp_assoc,
    Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  exact restrict_tildeCartier_eq R hm f

/-- Over any cone `δ ≤ σ ⊓ τ`, passing between the restricted chart trivializations of frames `m`
on `σ` and `n` on `τ` acts by multiplication by the restricted `cartierTransitionUnit`. -/
theorem divisorSheafChartTrivializationRestrict_trans_symm {σ τ δ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) (hδ : δ ≤ σ ⊓ τ) :
    (Φ.divisorSheafChartTrivializationRestrict R hm (homOfLE (hδ.trans inf_le_left))).hom ≫
        (Φ.divisorSheafChartTrivializationRestrict R hn (homOfLE (hδ.trans inf_le_right))).inv =
      (tildeSelf (R := CommRingCat.of (affineChartRing R Φ.lattice δ.val))).inv ≫
        (tilde.functor _).map
          (ModuleCat.ofHom (LinearMap.mulLeft (affineChartRing R Φ.lattice δ.val)
            ((chartRestrictRingHom R hδ).hom
              (cartierTransitionUnit R hm hn :
                affineChartRing R Φ.lattice (σ ⊓ τ).val)))) ≫ tildeSelf.hom := by
  rw [divisorSheafChartTrivializationRestrict_eq R hm,
    divisorSheafChartTrivializationRestrict_eq R hn]
  rw [Iso.comp_inv_eq, ← cancel_mono (Φ.restrictDivisorSheafIso R a δ).hom, Category.assoc,
    Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  simp only [Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  -- The face chart unfolds to the spectrum used by both copies of `tildeSelf`.
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  congr 2
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h :=
    coneDivisorSectionsCartierEquiv_symm_coneDivisorSectionsRestrict_coneDivisorSectionsCartierEquiv
      R hm hn hδ 1
  rw [map_one (faceAffineChartRingMap R Φ.lattice
    (Φ.isFaceOf_of_le σ.property δ.property (hδ.trans inf_le_left))), one_mul] at h
  have hmap :
      (faceAffineChartRingMap R Φ.lattice
        (Φ.isFaceOf_of_le (σ ⊓ τ).property δ.property hδ)).toRingHom =
        (chartRestrictRingHom R hδ).hom :=
    faceAffineChartRingMap_toRingHom ..
  rw [← AlgHom.coe_toRingHom, ← AlgHom.toRingHom_eq_coe, hmap] at h
  have hframe := coneDivisorSectionsRestrictHom_cartierEquiv R hm (hδ.trans inf_le_left) 1
  rw [map_one (chartRestrictRingHom R (hδ.trans inf_le_left)).hom] at hframe
  have h' := (LinearEquiv.symm_apply_eq _).mp h
  simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, LinearEquiv.coe_toLinearMap]
  -- The two restriction maps preserve the same Laurent polynomial.
  apply Subtype.ext
  have hframe' := congrArg Subtype.val hframe
  have h'' := congrArg Subtype.val h'
  rw [coe_coneDivisorSectionsRestrictHom_apply] at hframe'
  rw [coe_coneDivisorSectionsRestrict] at h''
  exact hframe'.symm.trans h''

variable (Φ) in
/-- An invariant divisor admits `divisorSheaf` as an invertible sheaf whenever every cone of `Φ`
supports a local Cartier character `m`. -/
theorem isInvertible_divisorSheaf_of_exists_cartier (a : Φ.Ray → ℤ)
    (ha : ∀ σ : Φ.cones, ∃ m : N →+ ℤ, ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Φ.finiteFanScheme R) (Φ.divisorSheaf R a) := by
  refine (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_forall_restrict
    (Φ.affineChartOpenCover R) (Φ.divisorSheaf R a)).2 fun σ ↦ ?_
  obtain ⟨m, hm⟩ := ha σ
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).prop_of_iso
    (Φ.divisorSheafChartTrivialization R hm)
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit _)

variable (Φ) in
/-- Over a regular fan, every integer invariant divisor gives an invertible sheaf. -/
theorem isInvertible_divisorSheaf_of_isRegular (hΦ : Φ.IsRegular) (a : Φ.Ray → ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Φ.finiteFanScheme R) (Φ.divisorSheaf R a) :=
  Φ.isInvertible_divisorSheaf_of_exists_cartier R a fun σ ↦
    exists_forall_ray_le_eq_neg (isRegular_iff.mp hΦ σ.val σ.property) a

variable (Φ) in
/-- The line bundle `O(D)` on `X_{Φ,R}` associated to an invariant divisor whose divisor sheaf is
invertible. -/
def divisorInvertibleSheaf (a : Φ.Ray → ℤ)
    [h : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Φ.finiteFanScheme R) (Φ.divisorSheaf R a)] :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (Φ.finiteFanScheme R) :=
  ⟨Φ.divisorSheaf R a, h⟩

/-- The underlying module sheaf of the line bundle of an invariant divisor is `O(D)`. -/
@[simp]
theorem divisorInvertibleSheaf_obj (a : Φ.Ray → ℤ)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Φ.finiteFanScheme R) (Φ.divisorSheaf R a)] :
    (Φ.divisorInvertibleSheaf R a).obj = Φ.divisorSheaf R a :=
  (rfl)

end Invertibility

section GlobalCartier

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) {a : Φ.Ray → ℤ} {m : N →+ ℤ}
  (hm : ∀ ρ : Φ.Ray, m ρ.primitiveGenerator = -a ρ)

private theorem cartierFrame_transition_toOpen {τ σ : Φ.cones} (f : τ ⟶ σ)
    (U : (colimit (Φ.affineChartDiagram R)).Opens) :
    ((Φ.divisorSheafGlueData R a).transition f).app U
        (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
          (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U)
          (coneDivisorSectionsCartierEquiv (R := R) (fun ρ _ ↦ hm ρ) 1)) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R τ a)
        (colimit.ι (Φ.affineChartDiagram R) τ ⁻¹ᵁ U)
        (coneDivisorSectionsCartierEquiv (R := R) (fun ρ _ ↦ hm ρ) 1) := by
  refine ((Φ.divisorSheafGlueData R a).transition_app_apply f U _).trans ?_
  -- The gluing formula uses `Hom.app`, whose underlying map is the presheaf's `val.app`.
  erw [Φ.divisorSheafGlueData_map_toOpen R a f (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U)
    (coneDivisorSectionsCartierEquiv (R := R) (fun ρ _ ↦ hm ρ) 1)]
  rw [coneDivisorSectionsRestrictHom_cartierEquiv, map_one]
  exact ConcreteCategory.congr_hom (tilde.toOpen_res
    (Φ.coneDivisorSectionsModuleCat R τ a)
    ((Φ.affineChartDiagram R).map f ⁻¹ᵁ (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U))
    (colimit.ι (Φ.affineChartDiagram R) τ ⁻¹ᵁ U)
    (eqToHom (by rw [← colimit.w (Φ.affineChartDiagram R) f]; rfl))) _

private theorem cartierFrame_compat {τ σ : Φ.cones} (f : τ ⟶ σ) :
    (SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R σ).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map
          (cartierFrameIso R (fun ρ _ ↦ hm ρ)).hom) ≫
      (Φ.divisorSheafGlueData R a).transition f =
    SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R τ).toRingCatSheafHom ≫
      (Scheme.Modules.pushforward (Φ.affineChartι R τ)).map
        (cartierFrameIso R (fun ρ _ ↦ hm ρ)).hom := by
  apply (Scheme.Modules.unitHomEquivTop _).injective
  -- The glued sheaf lives on the colimit presenting the fan scheme.
  erw [Scheme.Modules.unitHomEquivTop_comp]
  have hchart (ρ : Φ.cones) :
      (((Scheme.Modules.pushforward (Φ.affineChartι R ρ)).obj
          (tilde (Φ.coneDivisorSectionsModuleCat R ρ a))).unitHomEquivTop
        (SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R ρ).toRingCatSheafHom ≫
          (Scheme.Modules.pushforward (Φ.affineChartι R ρ)).map
            (cartierFrameIso R (fun ρ _ ↦ hm ρ)).hom)) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R ρ a) (Φ.affineChartι R ρ ⁻¹ᵁ ⊤)
        (coneDivisorSectionsCartierEquiv (R := R) (fun ρ _ ↦ hm ρ) 1) := by
    -- The scheme module unit and pushforward unfold to the sheaves used by the unit map.
    erw [Scheme.Modules.unitHomEquivTop_comp, Scheme.Modules.pushforward_map_app,
      Scheme.Modules.unitHomEquivTop_apply]
    have hunit := (SheafOfModules.unitToPushforwardObjUnit_val_app_apply
      (Φ.affineChartι R ρ).toRingCatSheafHom (X := .op ⊤) 1).trans
      (map_one ((Φ.affineChartι R ρ).app ⊤).hom)
    exact (congrArg _ hunit).trans (cartierFrameIso_hom_app_one R _ _)
  -- The preimages on the glued chart diagram are the preimages under `affineChartι`.
  erw [hchart σ, hchart τ]
  exact Φ.cartierFrame_transition_toOpen R hm f ⊤

/-- The morphism `𝒪_{X_{Φ,R}} ⟶ O(D)` induced by a single Cartier character on all charts. -/
def divisorSheafHomOfGlobalCartier :
    (𝟙_ (Φ.finiteFanScheme R).Modules) ⟶ Φ.divisorSheaf R a :=
  (Φ.divisorSheafGlueData R a).lift
    (fun σ ↦ SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R σ).toRingCatSheafHom ≫
      (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map
        (cartierFrameIso R (fun ρ _ ↦ hm ρ)).hom)
    (fun f ↦ Φ.cartierFrame_compat R hm f)

/-- Projecting the global Cartier morphism onto a chart recovers the local Cartier frame. -/
@[reassoc]
theorem divisorSheafHomOfGlobalCartier_comp_π (σ : Φ.cones) :
    Φ.divisorSheafHomOfGlobalCartier R hm ≫ (Φ.divisorSheafGlueData R a).π σ =
      SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R σ).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map
          ((Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom ≫
            (Φ.restrictDivisorSheafIso R a σ).hom) := by
  rw [Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  exact (Φ.divisorSheafGlueData R a).lift_π _ _ _

private theorem restrict_divisorSheafHomOfGlobalCartier (σ : Φ.cones) :
    (Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)).inv ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map
          (Φ.divisorSheafHomOfGlobalCartier R hm) =
      (Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom := by
  let j := Φ.affineChartι R σ
  have hchart : (Φ.restrictDivisorSheafIso R a σ).hom =
      (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (Φ.divisorSheaf R a) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
          ((Φ.divisorSheafGlueData R a).π σ) :=
    (Φ.restrictDivisorSheafIso_hom R a σ).trans
      (((Φ.divisorSheafGlueData R a).restrictGluedHom_eq σ).trans
        (Scheme.Modules.restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm j _).symm)
  have hnat := (Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality
    (Φ.divisorSheafHomOfGlobalCartier R hm)
  have hframe :
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
          (Φ.divisorSheafHomOfGlobalCartier R hm ≫ (Φ.divisorSheafGlueData R a).π σ) =
        (Scheme.Modules.pullbackObjUnitIso j).hom ≫
          ((Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom ≫
            (Φ.restrictDivisorSheafIso R a σ).hom) := by
    refine (congrArg _ (Φ.divisorSheafHomOfGlobalCartier_comp_π R hm σ)).trans ?_
    -- The projection's target is given using the chart diagram, which unfolds to the affine chart.
    erw [Adjunction.homEquiv_naturality_right_symm]
    exact congrArg (· ≫ _) ((Equiv.symm_apply_eq _).2
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom j).symm)
  apply (cancel_mono (Φ.restrictDivisorSheafIso R a σ).hom).mp
  -- Expand the chart projection on the restriction side, identifying its source with the
  -- sheaf computed by the restriction functor on the affine chart.
  conv_lhs => erw [Category.assoc, hchart, reassoc_of% hnat]
  -- Transpose the composite on the colimit scheme, identified with the fan scheme.
  erw [← Adjunction.homEquiv_naturality_left_symm, hframe]
  -- The restriction and pullback comparisons compose to the unit isomorphism on the chart.
  erw [← Category.assoc ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app _),
    Scheme.Modules.restrictFunctorIsoPullback_unit, Iso.inv_hom_id_assoc]

/-- The global Cartier morphism is an isomorphism by its restriction to the chart cover. -/
instance isIso_divisorSheafHomOfGlobalCartier : IsIso (Φ.divisorSheafHomOfGlobalCartier R hm) := by
  have hcov : TopologicalSpace.IsOpenCover fun σ ↦ (Φ.affineChartι R σ).opensRange := by
    exact (Φ.affineChartOpenCover R).isOpenCover_opensRange
  rw [Scheme.Modules.isIso_iff_of_isOpenCover_opensRange (Φ.affineChartι R) hcov]
  intro σ
  apply (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback _) _).mp
  let e := Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)
  have h := (Iso.inv_comp_eq e).mp (Φ.restrict_divisorSheafHomOfGlobalCartier R hm σ)
  exact h ▸ inferInstanceAs (IsIso (e.hom ≫
    (Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom))

/-- A single Cartier character on all charts gives a global trivialization of `O(D)`. -/
def divisorSheafIsoOfGlobalCartier : (𝟙_ (Φ.finiteFanScheme R).Modules) ≅ Φ.divisorSheaf R a :=
  asIso (Φ.divisorSheafHomOfGlobalCartier R hm)

/-- The forward map of the global Cartier trivialization is the glued Cartier morphism. -/
@[simp]
theorem divisorSheafIsoOfGlobalCartier_hom :
    (Φ.divisorSheafIsoOfGlobalCartier R hm).hom = Φ.divisorSheafHomOfGlobalCartier R hm :=
  (rfl)

/-- The restriction of a global Cartier trivialization is the chart trivialization given by
the same character. -/
theorem restrict_divisorSheafIsoOfGlobalCartier_hom (σ : Φ.cones) :
    (Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)).inv ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map
          (Φ.divisorSheafIsoOfGlobalCartier R hm).hom =
      (Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom :=
  Φ.restrict_divisorSheafHomOfGlobalCartier R hm σ

/-- The weight-zero frame trivializes the zero divisor sheaf over any coefficient ring. -/
def divisorSheafZeroIso : (𝟙_ (Φ.finiteFanScheme R).Modules) ≅ Φ.divisorSheaf R 0 :=
  Φ.divisorSheafIsoOfGlobalCartier R (m := 0) (fun _ ↦ rfl)

/-- The zero-divisor trivialization is the global Cartier trivialization of weight zero. -/
theorem divisorSheafZeroIso_eq :
    Φ.divisorSheafZeroIso R =
      Φ.divisorSheafIsoOfGlobalCartier R (a := 0) (m := 0) (fun _ ↦ rfl) :=
  (rfl)

/-- The zero divisor has the weight-zero trivialization on every chart. -/
theorem restrict_divisorSheafZeroIso_hom (σ : Φ.cones) :
    (Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)).inv ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map (Φ.divisorSheafZeroIso R).hom =
      (Φ.divisorSheafChartTrivialization R (a := 0) (m := 0) (fun _ _ ↦ rfl)).hom :=
  Φ.restrict_divisorSheafIsoOfGlobalCartier_hom R (m := 0) (fun _ ↦ rfl) σ

end GlobalCartier

end TauCeti.Toric.Fan
