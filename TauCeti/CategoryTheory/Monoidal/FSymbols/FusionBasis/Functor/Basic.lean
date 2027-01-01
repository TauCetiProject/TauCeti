/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.CategoryTheory.Preadditive.IdentityDecomposition

/-!
# Transport of normalized fusion bases

A fully faithful linear monoidal functor carries a fusion basis, including its
chosen unit identification and both normalized unit channels, to its image family.
The construction is functorial in the functor (`map_id` and `map_map`) and commutes with transport
along isomorphisms of the family (`map_congrIso`). So if `F` carries `φ` to `ψ` and `G` carries `ψ`
to `θ`, up to isomorphisms of the members of the families, then `F ⋙ G` carries `φ` to `θ`
(`congrIso_map_comp`).

The images of the basis vectors under any additive functor `G` separate the morphisms into
`G.obj (S a ⊗ S b)`, for a split simple family (`hom_ext_of_comp_map_basis`).
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FusionBasis
universe u v w u' v' u'' v'' z
variable {ι : Type u}
  {R : Type v} [CommSemiring R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  {S : ι → C} (φ : FusionBasis R S N) (F : C ⥤ D)
  [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Monoidal]

/-- A linear monoidal embedding transports the whole normalized fusion basis. -/
def map : FusionBasis R (fun a ↦ F.obj (S a)) N where
  unitIso := Functor.Monoidal.εIso F ≪≫ F.mapIso φ.unitIso
  basis a b c := (φ.basis a b c).map ((F.homLinearEquiv R _ _).trans
    (Linear.homCongr R (Functor.Monoidal.μIso F (S a) (S b)).symm (Iso.refl _)))
  basis_unitLeft a := by
    simp only [Module.Basis.map_apply, Functor.homLinearEquiv_trans_homCongr_μIso_apply,
      φ.basis_unitLeft, F.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.OplaxMonoidal.left_unitality_hom, Functor.Monoidal.μ_δ_assoc]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Functor.Monoidal.εIso_inv,
      comp_whiskerRight, Category.assoc]
  basis_unitRight a := by
    simp only [Module.Basis.map_apply, Functor.homLinearEquiv_trans_homCongr_μIso_apply,
      φ.basis_unitRight, F.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc,
      ← Functor.OplaxMonoidal.right_unitality_hom, Functor.Monoidal.μ_δ_assoc]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Functor.Monoidal.εIso_inv,
      whiskerLeft_comp, Category.assoc]

/-- The transported basis uses the actual monoidal tensorator. -/
@[simp]
theorem map_basis (a b c : ι) (i : Fin (N.N a b c)) :
    (φ.map F).basis a b c i = Functor.LaxMonoidal.μ F (S a) (S b) ≫
      F.map (φ.basis a b c i) := by
  simp only [map, Module.Basis.map_apply, Functor.homLinearEquiv_trans_homCongr_μIso_apply]

/-- The transported unit identification uses the actual monoidal unit map. -/
@[simp]
theorem map_unitIso_hom :
    (φ.map F).unitIso.hom = Functor.LaxMonoidal.ε F ≫ F.map φ.unitIso.hom := by
  simp only [map, Iso.trans_hom, Functor.Monoidal.εIso_hom, Functor.mapIso_hom]

/-- The inverse unit identification uses the actual oplax unit map. -/
@[simp]
theorem map_unitIso_inv :
    (φ.map F).unitIso.inv = F.map φ.unitIso.inv ≫ Functor.OplaxMonoidal.η F := by
  simp only [map, Iso.trans_inv, Functor.Monoidal.εIso_inv, Functor.mapIso_inv]

/-- Transport along the identity functor does nothing. -/
@[simp]
theorem map_id : φ.map (𝟭 C) = φ := by
  refine FusionBasis.ext (Iso.ext ?_) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · rw [map_unitIso_hom, Functor.LaxMonoidal.id_ε, Functor.id_map, Category.id_comp]
  · rw [map_basis, Functor.LaxMonoidal.id_μ, Functor.id_map, Category.id_comp]

/-- Transport along `F` and then along `G` is transport along `F ⋙ G`. -/
theorem map_map {E : Type u''} [Category.{v''} E] [Preadditive E] [Linear R E]
    [MonoidalCategory E] (G : D ⥤ E) [G.Additive] [G.Linear R] [G.Full] [G.Faithful]
    [G.Monoidal] :
    (φ.map F).map G = φ.map (F ⋙ G) := by
  refine FusionBasis.ext (Iso.ext ?_) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · simp only [map_unitIso_hom, Functor.LaxMonoidal.comp_ε, Functor.comp_map, G.map_comp,
      Category.assoc]
  · simp only [map_basis, Functor.LaxMonoidal.comp_μ, Functor.comp_map, G.map_comp,
      Category.assoc, Functor.comp_obj]

/-- Transport along a functor commutes with transport along isomorphisms of the family. -/
theorem map_congrIso {T : ι → C} (e : ∀ a, S a ≅ T a) :
    (φ.congrIso e).map F = (φ.map F).congrIso fun a ↦ F.mapIso (e a) := by
  refine FusionBasis.ext (Iso.ext ?_) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · simp only [map_unitIso_hom, congrIso_unitIso, Iso.trans_hom, F.map_comp, Category.assoc,
      Functor.mapIso_hom]
  · simp only [map_basis, congrIso_basis, F.map_comp, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.LaxMonoidal.μ_natural_assoc, Category.assoc]

/-- If `F` carries `φ` to `ψ` and `G` carries `ψ` to `θ`, up to isomorphisms of the members of the
families, then `F ⋙ G` carries `φ` to `θ`. -/
theorem congrIso_map_comp {E : Type u''} [Category.{v''} E] [Preadditive E] [Linear R E]
    [MonoidalCategory E] (G : D ⥤ E) [G.Additive] [G.Linear R] [G.Full] [G.Faithful]
    [G.Monoidal] {T : ι → D} {ψ : FusionBasis R T N} {U : ι → E} {θ : FusionBasis R U N}
    {e : ∀ a, F.obj (S a) ≅ T a} {e' : ∀ a, G.obj (T a) ≅ U a} (h : (φ.map F).congrIso e = ψ)
    (h' : (ψ.map G).congrIso e' = θ) :
    (φ.map (F ⋙ G)).congrIso (fun a ↦ G.mapIso (e a) ≪≫ e' a) = θ := by
  rw [← h', ← h, map_congrIso, map_map, congrIso_congrIso]

section HomExt

omit [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Monoidal] [Linear R D]
  [MonoidalCategory D]

/-- For a split simple family with a fusion basis `φ` and an additive functor `G`, two morphisms
into `G.obj (S a ⊗ S b)` are equal if they agree after composition with the images under `G` of the
basis vectors `φ^{ab→c}_i`. -/
theorem hom_ext_of_comp_map_basis [Limits.HasFiniteBiproducts C] (hS : IsSplitSimpleFamily R S)
    (G : C ⥤ D) [G.Additive] {a b : ι} {Z : D} {f g : Z ⟶ G.obj (S a ⊗ S b)}
    (h : ∀ (c : ι) (i : Fin (N.N a b c)),
      f ≫ G.map (φ.basis a b c i) = g ≫ G.map (φ.basis a b c i)) : f = g := by
  -- The two agree after composition with the image of every morphism to a member of the family.
  have hp (c : ι) (p : S a ⊗ S b ⟶ S c) : f ≫ G.map p = g ≫ G.map p := by
    rw [← (φ.basis a b c).sum_repr p]
    simp only [G.map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    -- `G` need not be linear: a multiple `r • p` is the composite of `p` with `r • 𝟙`.
    rw [← Category.comp_id (φ.basis a b c i), ← Linear.comp_smul, G.map_comp, ← Category.assoc, h,
      Category.assoc]
  obtain ⟨K, _, k, p, q, hpq⟩ := hS.exists_sum_comp_eq_id (S a ⊗ S b)
  exact G.hom_ext_of_sum_comp_eq_id' hpq fun n ↦ hp _ (p n)

end HomExt

end TauCeti.FusionBasis
