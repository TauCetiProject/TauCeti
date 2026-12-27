/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.Geometry.Manifold.ConnectedSum.Topology
public import TauCeti.Geometry.Manifold.Instances.TopCatSphere

/-!
# Marked integral second homology of a connected sum

The native puncture inclusions identify the second homology of each summand with that of its
puncture. The two native inclusions into the connected sum then give its marked direct sum.
The neck is the embedded punctured coordinate space, homotopy equivalent to a sphere of
dimension at least three; its first and second homology vanish, so the existing
Mayer–Vietoris sum map is an isomorphism.
No simple-connectivity, compactness, orientation, or precomputed splitting is assumed.

This supplies the marked homology maps needed by FourManifolds §1.3. Intersection forms and
isotopy independence are further comparisons, not conclusions of this module.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Clarendon Press
  (1990), §1.1.2(v), p. 4, for the connected-sum second-homology decomposition.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Topology

namespace TauCeti.ConnectedSum

section Puncture

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T1Space M]

/-- Removing the centre of an open coordinate ball of dimension at least four preserves integral H₂.
The map is the native puncture inclusion, as obtained from the local-homology pair sequence. -/
theorem isIso_secondHomologyMap_puncture (hE : 3 < Module.finrank ℝ E)
    {e : E → M} (he : IsOpenEmbedding e) :
    IsIso (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e : Set M)))) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let φ := (he.toOpenPartialHomeomorph e).symm
  have hx : e 0 ∈ φ.source := by simp [φ]
  let P := TopPair.ofSubset ({e 0}ᶜ : Set (TopCat.of M))
  have h₃ : IsZero (P.singularHomology (ModuleCat.of ℤ ℤ) 3) :=
    isZero_singularHomology_complSingleton_of_ne (ModuleCat.of ℤ ℤ) φ hx rfl (by omega)
  have h₂ : IsZero (P.singularHomology (ModuleCat.of ℤ ℤ) 2) :=
    isZero_singularHomology_complSingleton_of_ne (ModuleCat.of ℤ ℤ) φ hx rfl (by omega)
  have hi := P.isIso_homologyMap_map_of_isZero (ModuleCat.of ℤ ℤ) h₃ h₂
  rw [show P.map = TopCat.ofHom (ContinuousMap.subtypeVal {e 0}ᶜ) from
    TopPair.ofSubset_map _] at hi
  dsimp only [P, TopPair.snd, TopPair.fst, TopPair.ofSubset, TopPair.of, TopPair.map,
    MorphismProperty.Arrow.mk] at hi
  rw [singularHomologyFunctor_obj_map, coe_puncture]
  simpa only [singularHomologyFunctor_obj_obj_eq_toSSet_homology] using hi

/-- The puncture-to-summand identification is the integral second-homology map of the inclusion. -/
def secondHomologyPunctureEquiv (hE : 3 < Module.finrank ℝ E)
    {e : E → M} (he : IsOpenEmbedding e) :
    singularHomologyModule ℤ ℤ (puncture e) 2 ≃ₗ[ℤ] singularHomologyModule ℤ ℤ M 2 :=
  letI := isIso_secondHomologyMap_puncture hE he
  (asIso (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e : Set M))))).toLinearEquiv

/-- The puncture equivalence applies the actual inclusion-induced map. -/
@[simp]
theorem secondHomologyPunctureEquiv_apply (hE : 3 < Module.finrank ℝ E)
    {e : E → M} (he : IsOpenEmbedding e) (x : singularHomologyModule ℤ ℤ (puncture e) 2) :
    secondHomologyPunctureEquiv hE he x =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e : Set M)))).hom x := by
  simp only [secondHomologyPunctureEquiv, Iso.toLinearEquiv_apply, asIso_hom]

end Puncture

variable {E M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
  {e₁ : E → M} {e₂ : E → N}

/-- The integral homology of the native neck vanishes in positive degrees below its sphere
 dimension. This is the same punctured coordinate-space overlap as for the fundamental group. -/
theorem isZero_singularHomology_neck
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) {k : ℕ}
    (hk₀ : k ≠ 0) (hk : k + 1 < Module.finrank ℝ E) :
    IsZero (singularHomologyModule ℤ ℤ ↥(range (inl e₁ e₂) ∩ range (inr e₁ e₂)) k) := by
  let e := (isEmbedding_neckMap h₁ h₂).toHomeomorph.trans
    (Homeomorph.setCongr (range_neckMap h₁ h₂))
  let h := e.symm.toHomotopyEquiv.trans (complSingletonHomotopyEquivSphere (0 : E))
  have hd : Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 := by omega
  exact h.isZero_singularHomology_of_sphere_of_ne (ModuleCat.of ℤ ℤ) hd hk₀ (by omega)

private theorem isIso_secondHomologyDesc_range (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    IsIso (biprod.desc
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (range (inl e₁ e₂)))))
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (range (inr e₁ e₂)))))) := by
  let U := range (inl e₁ e₂)
  let V := range (inr e₁ e₂)
  have hn₂ := isZero_singularHomology_neck h₁ h₂ (k := 2) (by decide) (by omega)
  have hn₁ := isZero_singularHomology_neck h₁ h₂ (k := 1) (by decide) (by omega)
  rw [singularHomologyModule, singularHomologyFunctor_obj_obj_eq_toSSet_homology] at hn₂ hn₁
  have hMV := TopCat.isIso_mayerVietorisFromBiprod_of_isZero
    (X := TopCat.of (TauCeti.ConnectedSum e₁ e₂)) (U := U) (V := V) (ModuleCat.of ℤ ℤ)
    (isOpenEmbedding_inl h₁ h₂).isOpen_range (isOpenEmbedding_inr h₁ h₂).isOpen_range
    (range_inl_union_range_inr e₁ e₂) 2
    hn₂ (by
      intro m hm
      have : m = 1 := by omega
      subst m
      exact hn₁)
  rw [mayerVietorisFromBiprod_eq_desc] at hMV
  simpa only [singularHomologyFunctor_obj_obj_eq_toSSet_homology] using hMV

private theorem isIso_secondHomologyDesc (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    IsIso (biprod.desc
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩))
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩))) := by
  let F := (singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  change IsIso (biprod.desc (F.map _) (F.map _))
  let U := range (inl e₁ e₂)
  let V := range (inr e₁ e₂)
  let l := (isOpenEmbedding_inl h₁ h₂).isEmbedding.toHomeomorph
  let r := (isOpenEmbedding_inr h₁ h₂).isEmbedding.toHomeomorph
  have := isIso_secondHomologyDesc_range hE h₁ h₂
  have : IsIso (F.map (TopCat.ofHom l.toContinuousMap)) :=
    by
      have hh : IsIso (F.mapIso (TopCat.isoOfHomeo
          (X := TopCat.of (puncture e₁)) (Y := TopCat.of U) l)).hom := inferInstance
      simpa only [Functor.mapIso_hom, TopCat.isoOfHomeo] using hh
  have : IsIso (F.map (TopCat.ofHom r.toContinuousMap)) :=
    by
      have hh : IsIso (F.mapIso (TopCat.isoOfHomeo
          (X := TopCat.of (puncture e₂)) (Y := TopCat.of V) r)).hom := inferInstance
      simpa only [Functor.mapIso_hom, TopCat.isoOfHomeo] using hh
  have hl : TopCat.ofHom l.toContinuousMap ≫ TopCat.ofHom (ContinuousMap.subtypeVal U) =
      TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩ := by
    ext x
    exact (isOpenEmbedding_inl h₁ h₂).isEmbedding.toHomeomorph_apply_coe x
  have hr : TopCat.ofHom r.toContinuousMap ≫ TopCat.ofHom (ContinuousMap.subtypeVal V) =
      TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩ := by
    ext x
    exact (isOpenEmbedding_inr h₁ h₂).isEmbedding.toHomeomorph_apply_coe x
  have : IsIso (biprod.map (F.map (TopCat.ofHom l.toContinuousMap))
      (F.map (TopCat.ofHom r.toContinuousMap))) :=
    inferInstanceAs (IsIso (biprod.mapIso
      (asIso (F.map (TopCat.ofHom l.toContinuousMap)))
      (asIso (F.map (TopCat.ofHom r.toContinuousMap)))).hom)
  have hh : biprod.map (F.map (TopCat.ofHom l.toContinuousMap))
      (F.map (TopCat.ofHom r.toContinuousMap)) ≫
      biprod.desc (F.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
        (F.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) =
      biprod.desc (F.map (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩))
        (F.map (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)) := by
    apply biprod.hom_ext' <;> simp [← Functor.map_comp, hl, hr]
  rw [← hh]
  infer_instance

/-- The actual two punctured-summand maps give the second homology of the native connected sum.
This is the native Mayer–Vietoris map, transported from the categorical biproduct to a product. -/
def puncturedSecondHomologyEquiv (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    (singularHomologyModule ℤ ℤ (puncture e₁) 2 ×
      singularHomologyModule ℤ ℤ (puncture e₂) 2) ≃ₗ[ℤ]
        singularHomologyModule ℤ ℤ (TauCeti.ConnectedSum e₁ e₂) 2 :=
  let F := (singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  letI := isIso_secondHomologyDesc hE h₁ h₂
  let i := (ModuleCat.biprodIsoProd (F.obj (TopCat.of (puncture e₁)))
    (F.obj (TopCat.of (puncture e₂)))).symm ≪≫
      asIso (biprod.desc (F.map (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩))
        (F.map (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)))
  let a : (singularHomologyModule ℤ ℤ (puncture e₁) 2 ×
      singularHomologyModule ℤ ℤ (puncture e₂) 2) ≃+
        singularHomologyModule ℤ ℤ (TauCeti.ConnectedSum e₁ e₂) 2 :=
    { toFun := i.hom.hom
      invFun := i.inv.hom
      left_inv := ModuleCat.inv_hom_apply i
      right_inv := ModuleCat.hom_inv_apply i
      map_add' := i.hom.hom.map_add' }
  a.toIntLinearEquiv

/-- On a pair of classes, the punctured splitting adds the two actual native inclusion maps. -/
theorem puncturedSecondHomologyEquiv_apply (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule ℤ ℤ (puncture e₁) 2)
    (y : singularHomologyModule ℤ ℤ (puncture e₂) 2) :
    puncturedSecondHomologyEquiv hE h₁ h₂ (x, y) =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom x +
        (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom y := by
  simp only [puncturedSecondHomologyEquiv, AddEquiv.coe_toIntLinearEquiv]
  change ((ModuleCat.biprodIsoProd _ _).inv ≫ biprod.desc _ _).hom (x, y) = _
  rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
    ModuleCat.biprodIsoProd_inv_comp_fst, ModuleCat.biprodIsoProd_inv_comp_snd]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, LinearMap.fst_apply, LinearMap.snd_apply]

/-- The marked integral H₂ splitting transports each summand class through the inverse of its
actual puncture inclusion, then through the corresponding native connected-sum inclusion. -/
def secondHomologyEquiv (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    (singularHomologyModule ℤ ℤ M 2 × singularHomologyModule ℤ ℤ N 2) ≃ₗ[ℤ]
      singularHomologyModule ℤ ℤ (TauCeti.ConnectedSum e₁ e₂) 2 :=
  (((secondHomologyPunctureEquiv hE h₁).symm.toAddEquiv.prodCongr
    (secondHomologyPunctureEquiv hE h₂).symm.toAddEquiv).trans
      (puncturedSecondHomologyEquiv hE h₁ h₂).toAddEquiv).toIntLinearEquiv

/-- The marked splitting has the prescribed native formula for arbitrary summand classes. -/
theorem secondHomologyEquiv_apply (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule ℤ ℤ M 2) (y : singularHomologyModule ℤ ℤ N 2) :
    secondHomologyEquiv hE h₁ h₂ (x, y) =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom
        ((secondHomologyPunctureEquiv hE h₁).symm x) +
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom
        ((secondHomologyPunctureEquiv hE h₂).symm y) := by
  change puncturedSecondHomologyEquiv hE h₁ h₂
    ((secondHomologyPunctureEquiv hE h₁).symm x,
      (secondHomologyPunctureEquiv hE h₂).symm y) = _
  exact puncturedSecondHomologyEquiv_apply hE h₁ h₂ _ _

/-- The left factor is the native inclusion after inverse puncture transport. -/
@[simp]
theorem secondHomologyEquiv_apply_left (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule ℤ ℤ M 2) :
    secondHomologyEquiv hE h₁ h₂ (x, 0) =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom
        ((secondHomologyPunctureEquiv hE h₁).symm x) := by
  rw [secondHomologyEquiv_apply]
  simp only [map_zero]
  simp

/-- The right factor is the native inclusion after inverse puncture transport. -/
@[simp]
theorem secondHomologyEquiv_apply_right (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (y : singularHomologyModule ℤ ℤ N 2) :
    secondHomologyEquiv hE h₁ h₂ (0, y) =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom
        ((secondHomologyPunctureEquiv hE h₂).symm y) := by
  rw [secondHomologyEquiv_apply]
  simp only [map_zero]
  simp

/-- Recovering the coordinates of a native left-inclusion class applies its puncture inclusion. -/
@[simp]
theorem secondHomologyEquiv_symm_inl (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule ℤ ℤ (puncture e₁) 2) :
    (secondHomologyEquiv hE h₁ h₂).symm
      ((((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom x) =
      ((((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e₁ : Set M)))).hom x, 0) := by
  apply (secondHomologyEquiv hE h₁ h₂).injective
  rw [LinearEquiv.apply_symm_apply, secondHomologyEquiv_apply_left]
  rw [← secondHomologyPunctureEquiv_apply hE h₁, LinearEquiv.symm_apply_apply]

/-- Recovering the coordinates of a native right-inclusion class applies its puncture inclusion. -/
@[simp]
theorem secondHomologyEquiv_symm_inr (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (y : singularHomologyModule ℤ ℤ (puncture e₂) 2) :
    (secondHomologyEquiv hE h₁ h₂).symm
      ((((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom y) =
      (0, (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e₂ : Set N)))).hom y) := by
  apply (secondHomologyEquiv hE h₁ h₂).injective
  rw [LinearEquiv.apply_symm_apply, secondHomologyEquiv_apply_right]
  rw [← secondHomologyPunctureEquiv_apply hE h₂, LinearEquiv.symm_apply_apply]

/-- Connected sum with the actual standard four-sphere adds no integral second homology.
The equivalence is the left marked factor, hence uses the inverse puncture inclusion. -/
def secondHomologySphereEquiv (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) {e₂ : E → TopCat.sphere 4} (h₂ : IsOpenEmbedding e₂) :
    singularHomologyModule ℤ ℤ M 2 ≃ₗ[ℤ]
      singularHomologyModule ℤ ℤ (TauCeti.ConnectedSum e₁ e₂) 2 :=
  have : Subsingleton (singularHomologyModule ℤ ℤ (TopCat.sphere 4) 2) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℤ ℤ)
        (n := 4) (q := 1) (by decide))
  letI : Unique (singularHomologyModule ℤ ℤ (TopCat.sphere 4) 2) :=
    { default := 0, uniq := fun x ↦ Subsingleton.elim x 0 }
  ((AddEquiv.prodUnique (M := singularHomologyModule ℤ ℤ M 2)
    (N := singularHomologyModule ℤ ℤ (TopCat.sphere 4) 2)).symm.trans
      (secondHomologyEquiv hE h₁ h₂).toAddEquiv).toIntLinearEquiv

/-- The four-sphere equivalence is induced by the actual left inclusion with inverse transport. -/
@[simp]
theorem secondHomologySphereEquiv_apply (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) {e₂ : E → TopCat.sphere 4} (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule ℤ ℤ M 2) :
    secondHomologySphereEquiv hE h₁ h₂ x =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom
          ((secondHomologyPunctureEquiv hE h₁).symm x) := by
  change secondHomologyEquiv hE h₁ h₂ (x, 0) = _
  exact secondHomologyEquiv_apply_left hE h₁ h₂ x

/-- There is an actual stereographic coordinate ball in the standard closed four-sphere for
which the native connected sum has the same integral H₂ as the other summand. -/
theorem exists_secondHomologyEquiv_sphere_four
    {e₁ : EuclideanSpace ℝ (Fin 4) → M} (h₁ : IsOpenEmbedding e₁) :
    ∃ e₂ : EuclideanSpace ℝ (Fin 4) → TopCat.sphere 4,
      IsOpenEmbedding e₂ ∧ Nonempty (singularHomologyModule ℤ ℤ M 2 ≃ₗ[ℤ]
        singularHomologyModule ℤ ℤ (TauCeti.ConnectedSum e₁ e₂) 2) := by
  obtain ⟨e₂, h₂⟩ := TauCeti.TopCat.exists_isOpenEmbedding_sphere 4
  exact ⟨e₂, h₂, ⟨secondHomologySphereEquiv (by simp) h₁ h₂⟩⟩

end TauCeti.ConnectedSum
