/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.CategoryTheory.Abelian.CommSq.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.CategoryTheory.Abelian.CommSq.ShortExact
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Stalks of kernels, cokernels and exact sequences of scheme modules

Taking the stalk `M_x` of an `𝒪_X`-module at a point `x` is exact. This file records the
consequences of this used to compute supports `{x | M_x ≠ 0}` along morphisms of `𝒪_X`-modules:

* a monomorphism is injective on stalks
  (`AlgebraicGeometry.Scheme.Modules.Hom.stalkₗ_injective_of_mono`), complementing Tau Ceti's
  surjectivity of epimorphisms on stalks;
* an exact sequence of `𝒪_X`-modules is exact on stalks
  (`AlgebraicGeometry.Scheme.Modules.exact_stalkₗ_of_exact`), and a short complex is short exact
  exactly when all its stalk complexes are
  (`AlgebraicGeometry.Scheme.Modules.shortExact_iff_forall_shortExact_map_stalkFunctor`), for
  instance the one given by a commutative square with two opposite sides isomorphisms on each stalk;
* a pullback square is bicartesian if on each stalk one of the two maps into the final corner is an
  isomorphism
  (`AlgebraicGeometry.Scheme.Modules.bicartesianSq_of_isPullback_of_forall_isIso_stalkFunctor_map`);
* `Hom.cokernelStalkLinearEquiv` identifies a cokernel stalk with the quotient by the image
  of the map on stalks, over the original local ring;
* the support of a module lies in `Z` exactly when its stalks vanish outside `Z`
  (`AlgebraicGeometry.Scheme.Modules.setOf_nontrivial_stalk_subset_iff`);
* a module vanishes exactly when all its stalks do
  (`AlgebraicGeometry.Scheme.Modules.isZero_iff_forall_subsingleton_stalk`), and a biproduct has
  zero stalk where both summands do (`AlgebraicGeometry.Scheme.Modules.subsingleton_stalk_biprod`);
* the kernel of a morphism injective on the stalk at `x`, and the cokernel of a morphism
  surjective on it, have zero stalk at `x`; conversely a monomorphism is an isomorphism on the
  stalks where its cokernel vanishes;
* a morphism bijective on sections over every open inside `R`, for instance one restricting to an
  isomorphism over an open subscheme, is bijective on stalks at the points of `R`.

Exactness and injectivity on stalks are the results for sheaves of modules on a ringed space
(`SheafOfModules.exact_stalkMapCommRing_of_exact`,
`SheafOfModules.mono_iff_forall_injective_stalkMapCommRing`); the remaining proofs work with germs,
since stalks of sheaves of modules on the small Zariski site are filtered colimits of sections.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- A monomorphism of `𝒪_X`-modules is injective on every stalk. -/
theorem Hom.stalkₗ_injective_of_mono (φ : M ⟶ N) [Mono φ] (x : X) :
    Function.Injective (φ.stalkₗ x) := by
  rw [Hom.stalkₗ_eq_stalkMapCommRing]
  exact (SheafOfModules.mono_iff_forall_injective_stalkMapCommRing φ).mp ‹Mono φ› x

/-- The support of the source of a monomorphism of `𝒪_X`-modules is contained in the support
of its target. -/
theorem Hom.setOf_nontrivial_stalk_subset_of_mono (φ : M ⟶ N) [Mono φ] :
    {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ {x : X | Nontrivial (N.presheaf.stalk x)} := by
  exact fun x (_ : Nontrivial _) ↦ (φ.stalkₗ_injective_of_mono x).nontrivial

/-- The support of the target of an epimorphism of `𝒪_X`-modules is contained in the support
of its source. -/
theorem Hom.setOf_nontrivial_stalk_subset_of_epi (φ : M ⟶ N) [Epi φ] :
    {x : X | Nontrivial (N.presheaf.stalk x)} ⊆ {x : X | Nontrivial (M.presheaf.stalk x)} := by
  exact fun x (_ : Nontrivial _) ↦ (φ.stalkₗ_surjective_of_epi x).nontrivial

/-- The support of an `𝒪_X`-module is contained in `Z` if and only if its stalks vanish
outside `Z`. -/
theorem setOf_nontrivial_stalk_subset_iff (M : X.Modules) {Z : Set X} :
    {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ Z ↔
      ∀ x ∉ Z, Subsingleton (M.presheaf.stalk x) := by
  simp only [Set.subset_def, Set.mem_ofPred_eq, ← not_subsingleton_iff_nontrivial, not_imp_comm]

/-- An `𝒪_X`-module is zero exactly when all its stalks are zero. -/
theorem isZero_iff_forall_subsingleton_stalk (M : X.Modules) :
    IsZero M ↔ ∀ x : X, Subsingleton (M.presheaf.stalk x) :=
  -- the stalks of `M` are by definition those of the underlying sheaf of modules over `X.sheaf`
  (SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj (R := X.sheaf) (F := M)).trans
    (forall_congr' fun _ ↦ ModuleCat.isZero_iff_subsingleton)

/-- **Stalks are exact.** An exact sequence `M₁ ⟶ M₂ ⟶ M₃` of `𝒪_X`-modules is exact on the
stalks at every point. -/
theorem exact_stalkₗ_of_exact {K : ShortComplex X.Modules} (hK : K.Exact) (x : X) :
    Function.Exact (K.f.stalkₗ x) (K.g.stalkₗ x) := by
  rw [Hom.stalkₗ_eq_stalkMapCommRing, Hom.stalkₗ_eq_stalkMapCommRing]
  exact SheafOfModules.exact_stalkMapCommRing_of_exact hK x

/-- **Short exactness is detected on stalks**: a short complex of `𝒪_X`-modules is short exact
exactly when all its stalk complexes are. -/
theorem shortExact_iff_forall_shortExact_map_stalkFunctor {S : ShortComplex X.Modules} :
    S.ShortExact ↔ ∀ x : X, (S.map (stalkFunctor x)).ShortExact := by
  refine ⟨fun h x ↦ h.map_of_exact (stalkFunctor x), fun hS ↦ ?_⟩
  apply ShortExact.reflects_shortExact_of_faithful
    (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X)
  have h : JointlyReflectIsomorphisms fun x : X ↦
      TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
    ⟨fun f hf ↦ (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso f).2 hf⟩
  -- `stalkFunctor x` is by definition the composite of `toSheaf X` with the `x`-th functor of `h`.
  exact (h.shortExact_iff _).2 hS

/-- A commutative square of `𝒪_X`-modules gives a short exact sequence, and so is bicartesian, if on
the stalks at every point two opposite sides of it are isomorphisms. -/
theorem shortExact_shortComplex_of_forall_isIso_stalkFunctor_map {M₁ M₂ M₃ M₄ : X.Modules}
    {t : M₁ ⟶ M₂} {l : M₁ ⟶ M₃} {r : M₂ ⟶ M₄} {b : M₃ ⟶ M₄} (sq : CommSq t l r b)
    (h : ∀ x : X, (IsIso ((stalkFunctor x).map t) ∧ IsIso ((stalkFunctor x).map b)) ∨
      (IsIso ((stalkFunctor x).map l) ∧ IsIso ((stalkFunctor x).map r))) :
    sq.shortComplex.ShortExact := by
  refine shortExact_iff_forall_shortExact_map_stalkFunctor.mpr fun x ↦ ?_
  have sqx := (stalkFunctor x).map_commSq sq
  have hx : BicartesianSq ((stalkFunctor x).map t) ((stalkFunctor x).map l)
      ((stalkFunctor x).map r) ((stalkFunctor x).map b) := by
    rcases h x with ⟨_, _⟩ | ⟨_, _⟩
    · exact .of_isPullback_isPushout (IsPullback.of_horiz_isIso sqx) (IsPushout.of_horiz_isIso sqx)
    · exact .of_isPullback_isPushout (IsPullback.of_vert_isIso sqx) (IsPushout.of_vert_isIso sqx)
  exact ShortComplex.shortExact_of_iso (sq.shortComplexMapIso (F := stalkFunctor x)).symm
    hx.shortExact_shortComplex

/-- A pullback square of `𝒪_X`-modules is bicartesian if on the stalks at every point one of the two
maps into the final corner is an isomorphism. -/
theorem bicartesianSq_of_isPullback_of_forall_isIso_stalkFunctor_map {M₁ M₂ M₃ M₄ : X.Modules}
    {t : M₁ ⟶ M₂} {l : M₁ ⟶ M₃} {r : M₂ ⟶ M₄} {b : M₃ ⟶ M₄} (sq : IsPullback t l r b)
    (h : ∀ x : X, IsIso ((stalkFunctor x).map r) ∨ IsIso ((stalkFunctor x).map b)) :
    BicartesianSq t l r b := by
  refine .of_shortExact_shortComplex sq.toCommSq
    (shortExact_shortComplex_of_forall_isIso_stalkFunctor_map sq.toCommSq fun x ↦ ?_)
  have sqx := sq.map (stalkFunctor x)
  obtain hx | hx := h x
  · exact .inr ⟨sqx.isIso_snd_of_isIso, hx⟩
  · exact .inl ⟨sqx.isIso_fst_of_isIso, hx⟩

/-- The stalk of a cokernel is the quotient of the target stalk by the image of the stalk map.
This equivalence is linear over the scheme's original local ring. -/
noncomputable def Hom.cokernelStalkLinearEquiv (φ : M ⟶ N) (x : X) :
    (N.presheaf.stalk x ⧸ LinearMap.range (φ.stalkₗ x)) ≃ₗ[X.presheaf.stalk x]
      (cokernel φ).presheaf.stalk x :=
  (Submodule.quotEquivOfEq _ _
    (exact_stalkₗ_of_exact (ShortComplex.exact_cokernel φ) x).linearMap_ker_eq.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ ((cokernel.π φ).stalkₗ_surjective_of_epi x))

/-- The stalk cokernel equivalence sends the class of a germ to its image under the cokernel
projection on stalks. -/
@[simp]
theorem Hom.cokernelStalkLinearEquiv_mk (φ : M ⟶ N) (x : X) (m : N.presheaf.stalk x) :
    φ.cokernelStalkLinearEquiv x (Submodule.Quotient.mk m) = (cokernel.π φ).stalkₗ x m := by
  simp [Hom.cokernelStalkLinearEquiv]

/-- The inverse stalk cokernel equivalence sends the cokernel projection of a stalk element to
its class modulo the image. -/
@[simp]
theorem Hom.cokernelStalkLinearEquiv_symm_stalkₗ (φ : M ⟶ N) (x : X)
    (m : N.presheaf.stalk x) :
    (φ.cokernelStalkLinearEquiv x).symm ((cokernel.π φ).stalkₗ x m) =
      Submodule.Quotient.mk m := by
  rw [← Hom.cokernelStalkLinearEquiv_mk, LinearEquiv.symm_apply_apply]

/-- The kernel of a morphism of `𝒪_X`-modules that is injective on the stalk at `y` has zero stalk
at `y`. -/
theorem Hom.subsingleton_stalk_kernel_of_injective_stalkₗ (φ : M ⟶ N) {y : X}
    (hφ : Function.Injective (φ.stalkₗ y)) : Subsingleton ((kernel φ).presheaf.stalk y) := by
  refine subsingleton_of_forall_eq 0 fun k ↦ (kernel.ι φ).stalkₗ_injective_of_mono y (hφ ?_)
  rw [← LinearMap.comp_apply, ← Hom.stalkₗ_comp, kernel.condition, Hom.stalkₗ_zero, map_zero,
    map_zero, LinearMap.zero_apply]

/-- The cokernel of a morphism of `𝒪_X`-modules that is surjective on the stalk at `y` has zero
stalk at `y`. -/
theorem Hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ (φ : M ⟶ N) {y : X}
    (hφ : Function.Surjective (φ.stalkₗ y)) : Subsingleton ((cokernel φ).presheaf.stalk y) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨n, rfl⟩ := (cokernel.π φ).stalkₗ_surjective_of_epi y c
  obtain ⟨m, rfl⟩ := hφ n
  rw [← LinearMap.comp_apply, ← Hom.stalkₗ_comp, cokernel.condition, Hom.stalkₗ_zero,
    LinearMap.zero_apply]

/-- A monomorphism of `𝒪_X`-modules is an isomorphism on the stalks where its cokernel vanishes. -/
theorem Hom.isIso_stalkFunctor_map_of_subsingleton_stalk_cokernel (φ : M ⟶ N) [Mono φ] (x : X)
    [h : Subsingleton ((cokernel φ).presheaf.stalk x)] : IsIso ((stalkFunctor x).map φ) := by
  have hS := (TauCeti.cokernelSequence_shortExact φ).map_of_exact (stalkFunctor x)
  exact hS.isIso_f_iff.mpr (AddCommGrpCat.isZero_iff_subsingleton.mpr h)

/-- The biproduct of two `𝒪_X`-modules has zero stalk at every point where both summands do. -/
theorem subsingleton_stalk_biprod {y : X} [Subsingleton (M.presheaf.stalk y)]
    [Subsingleton (N.presheaf.stalk y)] : Subsingleton ((M ⊞ N).presheaf.stalk y) := by
  refine subsingleton_of_forall_eq 0 fun w ↦ ?_
  have h := congrArg (fun f ↦ Hom.stalkₗ f y w) (biprod.total (X := M) (Y := N))
  simp only [Hom.stalkₗ_add, Hom.stalkₗ_comp, Hom.stalkₗ_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply] at h
  rw [← h, Subsingleton.elim ((biprod.fst : M ⊞ N ⟶ M).stalkₗ y w) 0,
    Subsingleton.elim ((biprod.snd : M ⊞ N ⟶ N).stalkₗ y w) 0, map_zero, map_zero, add_zero]

/-- A morphism of `𝒪_X`-modules that is bijective on the sections over every open contained in
`R` is bijective on the stalks at the points of `R`. -/
theorem Hom.stalkₗ_bijective_of_bijective_app (φ : M ⟶ N) {R : X.Opens}
    (h : ∀ W ≤ R, Function.Bijective (φ.app W)) {y : X} (hy : y ∈ R) :
    Function.Bijective (φ.stalkₗ y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨W, hyW, s, rfl⟩ := M.presheaf.exists_germ_eq a
    have hyWR : y ∈ W ⊓ R := ⟨hyW, hy⟩
    rw [← M.presheaf.germ_res_apply (homOfLE (inf_le_left : W ⊓ R ≤ W)) y hyWR] at ha ⊢
    rw [Hom.stalkₗ_germ, ← map_zero (ConcreteCategory.hom (N.presheaf.germ (W ⊓ R) y hyWR))] at ha
    obtain ⟨V, hyV, i, i', e⟩ := TopCat.Presheaf.germ_eq _ y _ _ _ _ ha
    rw [map_zero, ← Hom.naturality_apply] at e
    have hzero := (h V (i.le.trans inf_le_right)).1
      (e.trans (map_zero (ConcreteCategory.hom (φ.app V))).symm)
    rw [← M.presheaf.germ_res_apply i y hyV, hzero, map_zero]
  · intro b
    obtain ⟨W, hyW, t, rfl⟩ := N.presheaf.exists_germ_eq b
    obtain ⟨s, hs⟩ := (h (W ⊓ R) inf_le_right).2 (N.presheaf.map (homOfLE inf_le_left).op t)
    have hyWR : y ∈ W ⊓ R := ⟨hyW, hy⟩
    refine ⟨M.presheaf.germ (W ⊓ R) y hyWR s, ?_⟩
    rw [Hom.stalkₗ_germ, hs, TopCat.Presheaf.germ_res_apply]

/-- A morphism of `𝒪_X`-modules whose restriction along an open immersion `j` is an isomorphism
is bijective on the stalks at the points of the image of `j`. -/
theorem Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (φ : M ⟶ N) [IsIso ((restrictFunctor j).map φ)] {y : X}
    (hy : y ∈ j.opensRange) : Function.Bijective (φ.stalkₗ y) := by
  refine φ.stalkₗ_bijective_of_bijective_app (fun W hW ↦ ?_) hy
  -- Sections over `W ⊆ j(U)` are sections of the restriction over `j⁻¹ W`.
  have hW' : j ''ᵁ (j ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
  have e : φ.app (j ''ᵁ (j ⁻¹ᵁ W)) = (M.restrictAppIso j _).inv ≫
      ((restrictFunctor j).map φ).app (j ⁻¹ᵁ W) ≫ (N.restrictAppIso j _).hom := by
    rw [restrictFunctor_map_app_restrictAppIso_hom, Iso.inv_hom_id_assoc]
  have : IsIso (φ.app (j ''ᵁ (j ⁻¹ᵁ W))) := by
    rw [e]
    infer_instance
  rw [← hW']
  exact ConcreteCategory.bijective_of_isIso _

end AlgebraicGeometry.Scheme.Modules
