/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
public import TauCeti.Geometry.Manifold.ConnectedSum.Basic
public import TauCeti.Geometry.Manifold.Instances.TopCatSphere

/-!
# Marked homology splitting of a connected sum

Let `n` be the real coordinate dimension. The native puncture inclusion identifies the degree-`k`
homology of a summand with that of its puncture whenever `k` and `k + 1` differ from `n`: the
local homology vanishes in those degrees. The neck is the embedded punctured coordinate space,
homotopy equivalent to a sphere of dimension `n - 1`; its homology vanishes in degrees `k` and
`k - 1` when `2 ≤ k` and `k`, `k + 1` differ from `n`, so the existing Mayer–Vietoris sum map is
an isomorphism. The two native inclusions into the connected sum then give its marked direct sum
`Hₖ(M; A) × Hₖ(N; A) ≃ Hₖ(M # N; A)` for any ring `R` and `R`-module `A` in the universe of the
spaces (`TauCeti.ConnectedSum.singularHomologyEquiv`); the vanishing and isomorphism statements
hold with coefficients in any abelian category.
No simple-connectivity, compactness, orientation, or precomputed splitting is assumed.

Connected sum with the standard `m`-sphere leaves this homology unchanged
(`TauCeti.ConnectedSum.singularHomologySphereEquiv`); the open coordinate embedding forces `m = n`.

The integral second homology `TauCeti.secondHomology` is the case `k = 2` with coefficients
`ULift ℤ`, where the conditions reduce to `3 < n` (`TauCeti.ConnectedSum.secondHomologyEquiv`). Its
marked maps identify the summand classes used in comparing intersection forms of oriented closed
four-manifolds, which are defined on `TauCeti.secondHomology`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Clarendon Press
  (1990), §1.1.2(v), p. 4, for the connected-sum second-homology decomposition.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Topology

universe u v w

namespace TauCeti.ConnectedSum

section Puncture

variable {E M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T1Space M]

/-- Removing the centre of an open coordinate ball preserves singular homology in every degree `k`
such that the local homology vanishes in degrees `k` and `k + 1`, that is, `k` and `k + 1` differ
from the dimension. The map is the native puncture inclusion, as obtained from the local-homology
pair sequence. -/
theorem isIso_singularHomologyMap_puncture {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) {k : ℕ} (hE : 0 < Module.finrank ℝ E) (hk : k ≠ Module.finrank ℝ E)
    (hk' : k + 1 ≠ Module.finrank ℝ E) {e : E → M} (he : IsOpenEmbedding e) :
    IsIso (((singularHomologyFunctor C k).obj R).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e : Set M)))) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hE
  let φ := (he.toOpenPartialHomeomorph e).symm
  have hx : e 0 ∈ φ.source := by simp [φ]
  let P := TopPair.ofSubset ({e 0}ᶜ : Set (TopCat.of M))
  have h₃ : IsZero (P.singularHomology R (k + 1)) :=
    isZero_singularHomology_complSingleton_of_ne R φ hx rfl hk'
  have h₂ : IsZero (P.singularHomology R k) :=
    isZero_singularHomology_complSingleton_of_ne R φ hx rfl hk
  have hi := P.isIso_homologyMap_map_of_isZero R h₃ h₂
  rw [show P.map = TopCat.ofHom (ContinuousMap.subtypeVal {e 0}ᶜ) from
    TopPair.ofSubset_map _] at hi
  dsimp only [P, TopPair.snd, TopPair.fst, TopPair.ofSubset, TopPair.of, TopPair.map,
    MorphismProperty.Arrow.mk] at hi
  rw [singularHomologyFunctor_obj_map, coe_puncture]
  simpa only [singularHomologyFunctor_obj_obj_eq_toSSet_homology] using hi

variable (R : Type*) [Ring R] (A : Type w) [AddCommGroup A] [Module R A]

/-- The puncture-to-summand identification in degree `k` with coefficients in `A`: the homology
map of the inclusion. -/
def singularHomologyPunctureEquiv {k : ℕ} (hE : 0 < Module.finrank ℝ E)
    (hk : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    {e : E → M} (he : IsOpenEmbedding e) :
    singularHomologyModule R A (puncture e) k ≃ₗ[R] singularHomologyModule R A M k :=
  letI := isIso_singularHomologyMap_puncture (ModuleCat.of R A) hE hk hk' he
  (asIso (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e : Set M))))).toLinearEquiv

/-- The puncture equivalence applies the actual inclusion-induced map. -/
@[simp]
theorem singularHomologyPunctureEquiv_apply {k : ℕ} (hE : 0 < Module.finrank ℝ E)
    (hk : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    {e : E → M} (he : IsOpenEmbedding e) (x : singularHomologyModule R A (puncture e) k) :
    singularHomologyPunctureEquiv R A hE hk hk' he x =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e : Set M)))).hom x := by
  simp only [singularHomologyPunctureEquiv, Iso.toLinearEquiv_apply, asIso_hom]

end Puncture

section General

variable {E M N : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
  {e₁ : E → M} {e₂ : E → N}

section Neck

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The homology of the native neck vanishes in every positive degree other than its sphere
dimension. The fundamental group uses the same punctured coordinate-space overlap. -/
theorem isZero_singularHomology_neck
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) {k : ℕ}
    (hE : 0 < Module.finrank ℝ E) (hk₀ : k ≠ 0) (hk : k + 1 ≠ Module.finrank ℝ E) :
    IsZero (((singularHomologyFunctor C k).obj R).obj
      (TopCat.of ↥(range (inl e₁ e₂) ∩ range (inr e₁ e₂)))) := by
  let e := (isEmbedding_neckMap h₁ h₂).toHomeomorph.trans
    (Homeomorph.setCongr (range_neckMap h₁.injective h₂.injective))
  let h := e.symm.toHomotopyEquiv.trans (complSingletonHomotopyEquivSphere (0 : E))
  have hd : Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 := by omega
  exact h.isZero_singularHomology_of_sphere_of_ne R hd hk₀ (by omega)

private theorem isIso_singularHomologyDesc_range {k : ℕ} (hE : 0 < Module.finrank ℝ E)
    (hk : 2 ≤ k) (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    IsIso (biprod.desc
      (((singularHomologyFunctor C k).obj R).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (range (inl e₁ e₂)))))
      (((singularHomologyFunctor C k).obj R).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (range (inr e₁ e₂)))))) := by
  let U := range (inl e₁ e₂)
  let V := range (inr e₁ e₂)
  have hn := isZero_singularHomology_neck R h₁ h₂ hE (k := k) (by omega) hk'
  rw [singularHomologyFunctor_obj_obj_eq_toSSet_homology] at hn
  have hMV := TopCat.isIso_mayerVietorisFromBiprod_of_isZero
    (X := TopCat.of (TauCeti.ConnectedSum e₁ e₂)) (U := U) (V := V) R
    (isOpenEmbedding_inl h₁ h₂).isOpen_range (isOpenEmbedding_inr h₁ h₂).isOpen_range
    (range_inl_union_range_inr e₁ e₂) k hn (by
      intro m hm
      have hm' := isZero_singularHomology_neck R h₁ h₂ hE (k := m) (by omega) (by omega)
      rwa [singularHomologyFunctor_obj_obj_eq_toSSet_homology] at hm')
  rw [mayerVietorisFromBiprod_eq_desc] at hMV
  simpa only [singularHomologyFunctor_obj_obj_eq_toSSet_homology] using hMV

private theorem isIso_singularHomologyDesc {k : ℕ} (hE : 0 < Module.finrank ℝ E)
    (hk : 2 ≤ k) (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    IsIso (biprod.desc
      (((singularHomologyFunctor C k).obj R).map
      (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩))
      (((singularHomologyFunctor C k).obj R).map
      (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩))) := by
  let F := (singularHomologyFunctor C k).obj R
  -- Fold the homology functor so the transport below applies to the stated inclusion maps.
  change IsIso (biprod.desc (F.map _) (F.map _))
  let U := range (inl e₁ e₂)
  let V := range (inr e₁ e₂)
  let l := (isOpenEmbedding_inl h₁ h₂).isEmbedding.toHomeomorph
  let r := (isOpenEmbedding_inr h₁ h₂).isEmbedding.toHomeomorph
  have := isIso_singularHomologyDesc_range R hE hk hkn hk' h₁ h₂
  let leftIso := F.mapIso (TopCat.isoOfHomeo (X := TopCat.of (puncture e₁)) (Y := TopCat.of U) l)
  let rightIso := F.mapIso (TopCat.isoOfHomeo (X := TopCat.of (puncture e₂)) (Y := TopCat.of V) r)
  have hl : TopCat.ofHom l.toContinuousMap ≫ TopCat.ofHom (ContinuousMap.subtypeVal U) =
      TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩ := by
    ext x
    exact (isOpenEmbedding_inl h₁ h₂).isEmbedding.toHomeomorph_apply_coe x
  have hr : TopCat.ofHom r.toContinuousMap ≫ TopCat.ofHom (ContinuousMap.subtypeVal V) =
      TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩ := by
    ext x
    exact (isOpenEmbedding_inr h₁ h₂).isEmbedding.toHomeomorph_apply_coe x
  have : IsIso (biprod.map (F.map (TopCat.ofHom l.toContinuousMap))
      (F.map (TopCat.ofHom r.toContinuousMap))) := by
    simpa only [leftIso, rightIso, biprod.mapIso_hom, Functor.mapIso_hom, TopCat.isoOfHomeo]
      using (biprod.mapIso leftIso rightIso).isIso_hom
  have hh : biprod.map (F.map (TopCat.ofHom l.toContinuousMap))
      (F.map (TopCat.ofHom r.toContinuousMap)) ≫
      biprod.desc (F.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
        (F.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) =
      biprod.desc (F.map (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩))
        (F.map (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)) := by
    apply biprod.hom_ext' <;> simp [← Functor.map_comp, hl, hr]
  rw [← hh]
  infer_instance

end Neck

section Splitting

variable (R : Type*) [Ring R] (A : Type w) [AddCommGroup A] [Module R A] {k : ℕ}

/-- The actual two punctured-summand maps give the degree-`k` homology of the native connected
sum, for `2 ≤ k` with `k` and `k + 1` different from the dimension. This is the native
Mayer–Vietoris map, transported from the categorical biproduct to a product. -/
def puncturedSingularHomologyEquiv (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    (singularHomologyModule R A (puncture e₁) k ×
      singularHomologyModule R A (puncture e₂) k) ≃ₗ[R]
        singularHomologyModule R A (TauCeti.ConnectedSum e₁ e₂) k :=
  let F := (singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)
  letI := isIso_singularHomologyDesc (ModuleCat.of R A) hE hk hkn hk' h₁ h₂
  ((ModuleCat.biprodIsoProd (F.obj (TopCat.of (puncture e₁)))
    (F.obj (TopCat.of (puncture e₂)))).symm ≪≫
      asIso (biprod.desc (F.map (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩))
        (F.map (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)))).toLinearEquiv

/-- On a pair of classes, the punctured splitting adds the two actual native inclusion maps. -/
@[simp]
theorem puncturedSingularHomologyEquiv_apply (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule R A (puncture e₁) k)
    (y : singularHomologyModule R A (puncture e₂) k) :
    puncturedSingularHomologyEquiv R A hE hk hkn hk' h₁ h₂ (x, y) =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom x +
        (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom y := by
  let F := (singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)
  let := isIso_singularHomologyDesc (ModuleCat.of R A) hE hk hkn hk' h₁ h₂
  let f := F.map (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)
  let g := F.map (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)
  let i := (ModuleCat.biprodIsoProd _ _).symm ≪≫ asIso (biprod.desc f g)
  -- The equivalence applies the categorical iso `i`, whose source is the product written as
  -- `ModuleCat.of`; its underlying function is that of `i.hom`.
  change i.hom.hom (x, y) = _
  dsimp only [i, Iso.trans_hom, Iso.symm_hom, asIso_hom]
  rw [← ModuleCat.biprodIsoProd_hom_comp_ofHom_coprod, Iso.inv_hom_id_assoc,
    ModuleCat.hom_ofHom, LinearMap.coprod_apply]

/-- The marked splitting of degree-`k` homology: each summand class goes through the inverse of
its actual puncture inclusion, then through the corresponding native connected-sum inclusion. -/
def singularHomologyEquiv (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    (singularHomologyModule R A M k × singularHomologyModule R A N k) ≃ₗ[R]
      singularHomologyModule R A (TauCeti.ConnectedSum e₁ e₂) k :=
  ((singularHomologyPunctureEquiv R A hE hkn hk' h₁).symm.prodCongr
    (singularHomologyPunctureEquiv R A hE hkn hk' h₂).symm).trans
      (puncturedSingularHomologyEquiv R A hE hk hkn hk' h₁ h₂)

/-- The marked splitting has the prescribed native formula for arbitrary summand classes. -/
theorem singularHomologyEquiv_apply (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule R A M k) (y : singularHomologyModule R A N k) :
    singularHomologyEquiv R A hE hk hkn hk' h₁ h₂ (x, y) =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom
        ((singularHomologyPunctureEquiv R A hE hkn hk' h₁).symm x) +
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom
        ((singularHomologyPunctureEquiv R A hE hkn hk' h₂).symm y) := by
  rw [singularHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    puncturedSingularHomologyEquiv_apply]

/-- The left factor is the native inclusion after inverse puncture transport. -/
@[simp]
theorem singularHomologyEquiv_apply_left (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule R A M k) :
    singularHomologyEquiv R A hE hk hkn hk' h₁ h₂ (x, 0) =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom
        ((singularHomologyPunctureEquiv R A hE hkn hk' h₁).symm x) := by
  rw [singularHomologyEquiv_apply, map_zero, map_zero, add_zero]

/-- The right factor is the native inclusion after inverse puncture transport. -/
@[simp]
theorem singularHomologyEquiv_apply_right (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (y : singularHomologyModule R A N k) :
    singularHomologyEquiv R A hE hk hkn hk' h₁ h₂ (0, y) =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom
        ((singularHomologyPunctureEquiv R A hE hkn hk' h₂).symm y) := by
  rw [singularHomologyEquiv_apply, map_zero, map_zero, zero_add]

/-- Recovering the coordinates of a native left-inclusion class applies its puncture inclusion. -/
@[simp]
theorem singularHomologyEquiv_symm_inl (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule R A (puncture e₁) k) :
    (singularHomologyEquiv R A hE hk hkn hk' h₁ h₂).symm
      ((((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom x) =
      ((((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e₁ : Set M)))).hom x, 0) := by
  apply (singularHomologyEquiv R A hE hk hkn hk' h₁ h₂).injective
  rw [LinearEquiv.apply_symm_apply, singularHomologyEquiv_apply_left,
    ← singularHomologyPunctureEquiv_apply R A hE hkn hk' h₁, LinearEquiv.symm_apply_apply]

/-- Recovering the coordinates of a native right-inclusion class applies its puncture inclusion. -/
@[simp]
theorem singularHomologyEquiv_symm_inr (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (y : singularHomologyModule R A (puncture e₂) k) :
    (singularHomologyEquiv R A hE hk hkn hk' h₁ h₂).symm
      ((((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom y) =
      (0, (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e₂ : Set N)))).hom y) := by
  apply (singularHomologyEquiv R A hE hk hkn hk' h₁ h₂).injective
  rw [LinearEquiv.apply_symm_apply, singularHomologyEquiv_apply_right,
    ← singularHomologyPunctureEquiv_apply R A hE hkn hk' h₂, LinearEquiv.symm_apply_apply]

/-- An open embedding of the coordinate space into the standard `m`-sphere forces the coordinate
dimension to be `m`, by invariance of dimension in a stereographic chart. -/
private theorem finrank_eq_of_isOpenEmbedding_sphere (hE : 0 < Module.finrank ℝ E) {m : ℕ}
    {e : E → TopCat.sphere.{w} m} (he : IsOpenEmbedding e) : Module.finrank ℝ E = m := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hE
  let Q := (he.toOpenPartialHomeomorph e).trans (chartAt (ULift.{w} (Fin m) → ℝ) (e 0))
  have h0 : (0 : E) ∈ Q.source := by simp [Q]
  have : Nonempty Q.source := ⟨⟨0, h0⟩⟩
  rw [Q.open_source.isOpenEmbedding_subtypeVal.finrank_eq Q.isOpenEmbedding_restrict,
    Module.finrank_fintype_fun_eq_card, Fintype.card_ulift, Fintype.card_fin]

/-- Connected sum with the actual standard `m`-sphere does not change homology in degree `k`,
for `2 ≤ k` with `k` and `k + 1` different from the dimension. The open coordinate embedding forces
the dimension to be `m`. The equivalence is the left marked factor, hence uses the inverse puncture
inclusion. -/
def singularHomologySphereEquiv (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) {m : ℕ} {e₂ : E → TopCat.sphere.{w} m} (h₂ : IsOpenEmbedding e₂) :
    singularHomologyModule R A M k ≃ₗ[R]
      singularHomologyModule R A (TauCeti.ConnectedSum e₁ e₂) k :=
  have : Subsingleton (singularHomologyModule R A (TopCat.sphere.{w} m) k) := by
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    exact ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of R A) (n := m)
        (finrank_eq_of_isOpenEmbedding_sphere hE h₂ ▸ hkn))
  letI : Unique (singularHomologyModule R A (TopCat.sphere.{w} m) k) := uniqueOfSubsingleton 0
  (LinearEquiv.prodUnique (R := R) (M := singularHomologyModule R A M k)
    (M₂ := singularHomologyModule R A (TopCat.sphere.{w} m) k)).symm.trans
      (singularHomologyEquiv R A hE hk hkn hk' h₁ h₂)

/-- The `m`-sphere equivalence is induced by the actual left inclusion with inverse transport. -/
@[simp]
theorem singularHomologySphereEquiv_apply (hE : 0 < Module.finrank ℝ E) (hk : 2 ≤ k)
    (hkn : k ≠ Module.finrank ℝ E) (hk' : k + 1 ≠ Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) {m : ℕ} {e₂ : E → TopCat.sphere.{w} m} (h₂ : IsOpenEmbedding e₂)
    (x : singularHomologyModule R A M k) :
    singularHomologySphereEquiv R A hE hk hkn hk' h₁ h₂ x =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R A)).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom
          ((singularHomologyPunctureEquiv R A hE hkn hk' h₁).symm x) := by
  rw [singularHomologySphereEquiv, LinearEquiv.trans_apply]
  -- The reverse product equivalence inserts the chosen unique element, zero.
  change singularHomologyEquiv R A hE hk hkn hk' h₁ h₂ (x, 0) = _
  exact singularHomologyEquiv_apply_left R A hE hk hkn hk' h₁ h₂ x

end Splitting

end General

/-! ### The integral second homology

The case `k = 2` with integer coefficients, where the dimension conditions reduce to
`3 < finrank ℝ E`. The statements use `TauCeti.secondHomology`, the home of intersection forms;
it is the general homology with coefficients in `ULift ℤ`. -/

section Integral

variable {E M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
  {e₁ : E → M} {e₂ : E → N}

/-- The integral H₂ puncture-to-summand identification, the case `k = 2` of
`singularHomologyPunctureEquiv`. -/
def secondHomologyPunctureEquiv {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T1Space M] (hE : 3 < Module.finrank ℝ E)
    {e : E → M} (he : IsOpenEmbedding e) :
    secondHomology (puncture e) ≃ₗ[ℤ] secondHomology M :=
  singularHomologyPunctureEquiv ℤ (ULift.{0} ℤ) (by omega) (by omega) (by omega) he

/-- The integral H₂ puncture equivalence applies the actual inclusion-induced map. -/
@[simp]
theorem secondHomologyPunctureEquiv_apply {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T1Space M] (hE : 3 < Module.finrank ℝ E)
    {e : E → M} (he : IsOpenEmbedding e) (x : secondHomology (puncture e)) :
    secondHomologyPunctureEquiv hE he x =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e : Set M)))).hom x :=
  singularHomologyPunctureEquiv_apply ℤ (ULift.{0} ℤ) _ _ _ he x

/-- The marked integral H₂ splitting, the case `k = 2` of `singularHomologyEquiv`: each summand
class goes through the inverse of its actual puncture inclusion, then through the corresponding
native connected-sum inclusion. -/
def secondHomologyEquiv (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    (secondHomology M × secondHomology N) ≃ₗ[ℤ] secondHomology (TauCeti.ConnectedSum e₁ e₂) :=
  -- The general equivalence uses the componentwise ℤ action on the product; the statement uses
  -- the canonical ℤ action. Transfer the same additive equivalence.
  let a :=
    letI : Module ℤ (secondHomology M × secondHomology N) := Prod.instModule
    (singularHomologyEquiv ℤ (ULift.{0} ℤ) (by omega) le_rfl (by omega) (by omega) h₁ h₂).toAddEquiv
  a.toIntLinearEquiv

/-- The integral H₂ splitting has the same underlying function as the general splitting; only the
ℤ action on the product is transferred. -/
theorem coe_secondHomologyEquiv (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    ⇑(secondHomologyEquiv hE h₁ h₂) =
      ⇑(singularHomologyEquiv ℤ (ULift.{0} ℤ) (by omega) le_rfl (by omega) (by omega) h₁ h₂) :=
  -- Transferring the ℤ action leaves the underlying function unchanged.
  funext fun _ ↦ rfl

/-- The marked integral H₂ splitting has the prescribed native formula. -/
theorem secondHomologyEquiv_apply (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (x : secondHomology M) (y : secondHomology N) :
    secondHomologyEquiv hE h₁ h₂ (x, y) =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom
        ((secondHomologyPunctureEquiv hE h₁).symm x) +
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom
        ((secondHomologyPunctureEquiv hE h₂).symm y) :=
  -- Transferring the ℤ action leaves the underlying function unchanged.
  singularHomologyEquiv_apply ℤ (ULift.{0} ℤ) (by omega) le_rfl (by omega) (by omega) h₁ h₂ x y

/-- The left integral H₂ factor is the native inclusion after inverse puncture transport. -/
@[simp]
theorem secondHomologyEquiv_apply_left (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) (x : secondHomology M) :
    secondHomologyEquiv hE h₁ h₂ (x, 0) =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom
        ((secondHomologyPunctureEquiv hE h₁).symm x) := by
  rw [secondHomologyEquiv_apply, map_zero, map_zero, add_zero]

/-- The right integral H₂ factor is the native inclusion after inverse puncture transport. -/
@[simp]
theorem secondHomologyEquiv_apply_right (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) (y : secondHomology N) :
    secondHomologyEquiv hE h₁ h₂ (0, y) =
      (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom
        ((secondHomologyPunctureEquiv hE h₂).symm y) := by
  rw [secondHomologyEquiv_apply, map_zero, map_zero, zero_add]

/-- Recovering the integral H₂ coordinates of a native left-inclusion class applies its puncture
inclusion. -/
@[simp]
theorem secondHomologyEquiv_symm_inl (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) (x : secondHomology (puncture e₁)) :
    (secondHomologyEquiv hE h₁ h₂).symm
      ((((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩)).hom x) =
      ((((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e₁ : Set M)))).hom x, 0) := by
  apply (secondHomologyEquiv hE h₁ h₂).injective
  rw [LinearEquiv.apply_symm_apply, secondHomologyEquiv_apply_left,
    ← secondHomologyPunctureEquiv_apply hE h₁, LinearEquiv.symm_apply_apply]

/-- Recovering the integral H₂ coordinates of a native right-inclusion class applies its puncture
inclusion. -/
@[simp]
theorem secondHomologyEquiv_symm_inr (hE : 3 < Module.finrank ℝ E)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) (y : secondHomology (puncture e₂)) :
    (secondHomologyEquiv hE h₁ h₂).symm
      ((((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩)).hom y) =
      (0, (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (puncture e₂ : Set N)))).hom y) := by
  apply (secondHomologyEquiv hE h₁ h₂).injective
  rw [LinearEquiv.apply_symm_apply, secondHomologyEquiv_apply_right,
    ← secondHomologyPunctureEquiv_apply hE h₂, LinearEquiv.symm_apply_apply]

/-- There is an open coordinate embedding into the standard four-sphere for
which the native connected sum has the same integral H₂ as the other summand. -/
theorem exists_secondHomologyEquiv_sphere_four
    {e₁ : EuclideanSpace ℝ (Fin 4) → M} (h₁ : IsOpenEmbedding e₁) :
    ∃ e₂ : EuclideanSpace ℝ (Fin 4) → TopCat.sphere 4,
      IsOpenEmbedding e₂ ∧ Nonempty (secondHomology M ≃ₗ[ℤ]
        secondHomology (TauCeti.ConnectedSum e₁ e₂)) := by
  obtain ⟨e₂, h₂⟩ := TauCeti.TopCat.exists_isOpenEmbedding_sphere 4
  exact ⟨e₂, h₂, ⟨singularHomologySphereEquiv ℤ (ULift.{0} ℤ) (by simp) le_rfl (by simp)
    (by simp) h₁ h₂⟩⟩

end Integral

end TauCeti.ConnectedSum
