/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.CategoryTheory.Thin
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Local sections as modules over global functions

Restricting global functions to an open equips its sections with a common scalar ring.
Restriction maps are linear over that ring, so differences of restrictions and their
cokernels can be formed as modules, even when the opens have different coordinate rings.
The map on sections over `U` of a morphism of `𝒪_X`-modules is `Γ(X, U)`-linear
(`AlgebraicGeometry.Scheme.Modules.Hom.appₗ`).
Likewise, for opens `V ≤ U`, restricting functions from `U` makes `Γ(M, V)` a `Γ(X, U)`-module
(`AlgebraicGeometry.Scheme.Modules.restrictionModule`), compatibly with the `Γ(X, U)`-algebra
`Γ(X, V)` (`AlgebraicGeometry.Scheme.Modules.isScalarTower_restriction`).
For a scheme over a commutative ring, this action is compatible with that of the base ring
(`AlgebraicGeometry.Scheme.Modules.isScalarTower_sections`). Along a morphism over the base,
`pushforwardSectionsBaseLinearEquiv` identifies sections of a pushforward with those on the
preimage as modules over the base ring. For global sections, where the base ring acts through
`Scheme.Modules.baseRingToGlobalSections`, this is
`Scheme.Modules.pushforwardGlobalSectionsBaseLinearEquiv`.

Let `f` be a function and `η` a section over `N`, and `ω` a section over `W`. An equation `f ω = η`
on an open subset of `N` and of `W` restricts to smaller opens
(`Scheme.Modules.smul_map_eq_map_restrict`). So the equation on `N ∩ W` restricts to `N' ∩ W'` for
`N' ⊆ N` and `W' ⊆ W` (`Scheme.Modules.smul_map_eq_map_of_le`), and can be checked after restricting
`ω` to an open subset of `W` containing `N ∩ W` (`Scheme.Modules.smul_map_eq_map_of_inf_le`).
If `f ω = a e` on `N ∩ W`, and `η` is a section over an open containing `N` and `W` with `η = b e`
on `N`, then `f (ω + η) = (a + f b) e` on `N ∩ W` (`Scheme.Modules.smul_map_add_eq_map`).

The sections of a sheaf of modules on a scheme over `R` are thus `R`-modules, and the restriction
maps are `R`-linear: this is the presheaf of `R`-modules
`(Scheme.Modules.sectionsBasePresheafFunctor R).obj M`. Its underlying presheaf of abelian groups
is the presheaf of sections (`Scheme.Modules.sectionsBasePresheafCompForget₂Iso`), its top
component is the module of global sections
(`Scheme.Modules.globalSectionsLinearEquivSectionsBaseTop`), and multiplication by `r : R` on
it is induced by multiplication by the global function `r`
(`Scheme.Modules.sectionsBasePresheafFunctor_map_globalSectionsSmul`). Taking that top component
gives the additive functor of global sections as `R`-modules
(`Scheme.Modules.globalSectionsBaseFunctor`).

For a family of opens `V i` covering `W`, restriction to the cover
(`Scheme.Modules.sectionsRestrictPiBaseLinear`) and the differences of restrictions to opens
containing the pairwise intersections (`Scheme.Modules.sectionsDiffPiBaseLinear`) are `R`-linear.
By the sheaf condition the first is injective and its image is the kernel of the second
(`Scheme.Modules.sectionsRestrictPiBaseLinear_injective`,
`Scheme.Modules.exact_sectionsRestrictPiBaseLinear`). In particular, sections are determined by
their restrictions to affine opens (`Scheme.Modules.sections_ext_of_isAffineOpen`), and even to
the affine opens contained in a member of a given open cover
(`Scheme.Modules.sections_ext_of_iSup_eq_top`).

Compatible families of sections of `M` are its global sections (`Scheme.Modules.sectionsEquivTop`),
and so are the morphisms `𝒪_X ⟶ M` out of the structure sheaf (`Scheme.Modules.unitHomEquivTop`),
additively (`Scheme.Modules.unitHomAddEquivTop`).
A global section whose morphism `𝒪_X ⟶ M` is an isomorphism is a *free generator* of `M`.
Morphisms out of `M` are determined by their value on it
(`Scheme.Modules.hom_ext_of_epi_unitHomEquivTop_symm`), and isomorphisms preserve free generators
(`Scheme.Modules.isIso_unitHomEquivTop_symm_app`).
The morphism out of a free module defined by a family of global sections sends the generators to
these sections (`Scheme.Modules.app_freeHomEquiv_symm_freeSection`).
Over an open `V`, the image of a morphism `φ : F ⟶ M` is closed under taking spans
(`Scheme.Modules.Hom.exists_app_eq_of_mem_span`), and a morphism killing a set of sections kills
its span (`Scheme.Modules.Hom.app_eq_zero_of_mem_span`). A morphism that is an isomorphism on
sections over `V` carries generating sets of sections over `V` to generating sets
(`Scheme.Modules.Hom.span_image_app_eq_top_iff`).
On an irreducible scheme, a morphism
which is injective on sections near the generic point, out of a module whose restriction maps to
opens containing the generic point are injective, is a monomorphism
(`Scheme.Modules.Hom.mono_of_injective_app_of_genericPoint_mem`). Conversely, on every scheme a
monomorphism is injective on sections (`Scheme.Modules.Hom.app_injective_of_mono`), and sections
over every open are left exact (`Scheme.Modules.exact_app_of_mono`). The sections killed by
`f - 𝟙 M`, for an endomorphism `f` of `M`, are the sections fixed by `f`
(`Scheme.Modules.Hom.sub_id_app_apply_eq_zero_iff`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

/-- Applying a module isomorphism and its inverse on sections recovers the original section. -/
@[simp]
theorem _root_.CategoryTheory.Iso.modules_hom_inv_id_app_apply {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (s : Γ(M, U)) :
    e.inv.app U (e.hom.app U s) = s := by
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, CategoryTheory.Iso.hom_inv_id,
    Hom.id_app, ConcreteCategory.id_apply]

/-- Applying the inverse of a module isomorphism and then the isomorphism recovers the section. -/
@[simp]
theorem _root_.CategoryTheory.Iso.modules_inv_hom_id_app_apply {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (s : Γ(N, U)) :
    e.hom.app U (e.inv.app U s) = s :=
  e.symm.modules_hom_inv_id_app_apply U s

/-- A module sheaf is zero if and only if each of its section groups is trivial. -/
theorem isZero_iff_subsingleton_sections (M : X.Modules) :
    IsZero M ↔ ∀ U : X.Opens, Subsingleton Γ(M, U) := by
  refine ⟨fun h U ↦ ?_, fun h ↦ ?_⟩
  · exact ModuleCat.isZero_iff_subsingleton.mp
      (((SheafOfModules.forget X.ringCatSheaf) ⋙
        PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).map_isZero h)
  · refine (IsZero.iff_id_eq_zero M).mpr (hom_ext _ _ fun U ↦ ?_)
    have := h U
    ext x
    exact Subsingleton.elim _ _

/-- Sections over any open are a module over global functions, by restriction of scalars. -/
instance (priority := 900) sectionsGlobalModule (M : X.Modules) (U : X.Opens) :
    Module Γ(X, ⊤) Γ(M, U) :=
  Module.compHom Γ(M, U) (X.presheaf.map U.leTop.op).hom

/-- A global function acts on local sections by its restriction to the open. -/
lemma sectionsGlobal_smul (M : X.Modules) (U : X.Opens)
    (r : Γ(X, ⊤)) (s : Γ(M, U)) :
    r • s = X.presheaf.map U.leTop.op r • s :=
  (rfl)

/-- Restriction of local sections is linear over global functions. -/
def sectionsRestrictionLinear (M : X.Modules) {U V : X.Opens} (i : U ⟶ V) :
    Γ(M, V) →ₗ[Γ(X, ⊤)] Γ(M, U) where
  toFun := M.presheaf.map i.op
  map_add' := map_add _
  map_smul' r s := by
    simp only [sectionsGlobal_smul, RingHom.id_apply, M.map_smul]
    congr 1
    rw [← X.presheaf.map_comp_apply]
    congr 1

@[simp]
lemma sectionsRestrictionLinear_apply (M : X.Modules) {U V : X.Opens}
    (i : U ⟶ V) (s : Γ(M, V)) :
    sectionsRestrictionLinear M i s = M.presheaf.map i.op s :=
  (rfl)

/-- The map on sections over an open `U` of a morphism `φ : M ⟶ N` of `𝒪_X`-modules, as a
`Γ(X, U)`-linear map `Γ(M, U) → Γ(N, U)`. -/
def Hom.appₗ {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) where
  toFun := φ.app U
  map_add' := map_add _
  map_smul' := φ.app_smul

@[simp]
lemma Hom.coe_appₗ {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) : ⇑(φ.appₗ U) = ⇑(φ.app U) :=
  (rfl)

@[simp]
lemma Hom.appₗ_apply {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (s : Γ(M, U)) :
    φ.appₗ U s = φ.app U s :=
  (rfl)

@[simp]
lemma Hom.appₗ_id (M : X.Modules) (U : X.Opens) : Hom.appₗ (𝟙 M) U = LinearMap.id :=
  (rfl)

@[simp]
lemma Hom.appₗ_comp {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (U : X.Opens) :
    Hom.appₗ (φ ≫ ψ) U = ψ.appₗ U ∘ₗ φ.appₗ U :=
  (rfl)

section RestrictionScalars

variable (M : X.Modules) {U V : X.Opens} (hVU : V ≤ U)

/-- `Γ(M, V)` as a `Γ(X, U)`-module through restriction of functions, for opens `V ≤ U`. -/
abbrev restrictionModule : Module Γ(X, U) Γ(M, V) :=
  Module.compHom _ (X.presheaf.map (homOfLE hVU).op).hom

/-- The scalar action of `Scheme.Modules.restrictionModule` is through restriction of
functions. -/
theorem smul_restrictionModule (r : Γ(X, U)) (m : Γ(M, V)) :
    letI := M.restrictionModule hVU
    r • m = X.presheaf.map (homOfLE hVU).op r • m :=
  rfl

/-- `Scheme.restrictionAlgebra` and `Scheme.Modules.restrictionModule` form a scalar tower
`Γ(X, U) → Γ(X, V) → Γ(M, V)`. -/
theorem isScalarTower_restriction :
    letI := Scheme.restrictionAlgebra hVU
    letI := M.restrictionModule hVU
    IsScalarTower Γ(X, U) Γ(X, V) Γ(M, V) :=
  letI := Scheme.restrictionAlgebra hVU
  letI := M.restrictionModule hVU
  .of_algebraMap_smul fun r m ↦ by
    rw [smul_restrictionModule, Scheme.algebraMap_restrictionAlgebra]

end RestrictionScalars

section RestrictionEquation

variable (M : X.Modules) {N W : X.Opens}

/-- Let `f` be a function on `N`, let `η` and `ω` be sections of `M` over `N` and `W`, and let `V`
be an open subset of `N` and of `W`. If `f ω = η` on `V`, then `f ω = η` on every open `V' ⊆ V`. -/
lemma smul_map_eq_map_restrict {V V' : X.Opens} (hV : V' ≤ V) (hN : V ≤ N) (hW : V ≤ W)
    {f : Γ(X, N)} {ω : Γ(M, W)} {η : Γ(M, N)}
    (h : X.presheaf.map (homOfLE hN).op f • M.presheaf.map (homOfLE hW).op ω =
      M.presheaf.map (homOfLE hN).op η) :
    X.presheaf.map (homOfLE (hV.trans hN)).op f • M.presheaf.map (homOfLE (hV.trans hW)).op ω =
      M.presheaf.map (homOfLE (hV.trans hN)).op η := by
  have h' := congrArg (M.presheaf.map (homOfLE hV).op) h
  rwa [map_smul, Functor.map_map_apply X.presheaf _ _ (homOfLE (hV.trans hN)).op,
    Functor.map_map_apply M.presheaf _ _ (homOfLE (hV.trans hW)).op,
    Functor.map_map_apply M.presheaf _ _ (homOfLE (hV.trans hN)).op] at h'

/-- Let `f` be a function on `N`, and let `η` and `ω` be sections of `M` over `N` and `W`. If
`f ω = η` on `N ∩ W`, then for `N' ⊆ N` and `W' ⊆ W` the restrictions of `f` and `η` to `N'` and of
`ω` to `W'` satisfy the same equation on `N' ∩ W'`. -/
lemma smul_map_eq_map_of_le {N' W' : X.Opens} (hN : N' ≤ N) (hW : W' ≤ W) {f : Γ(X, N)}
    {ω : Γ(M, W)} {η : Γ(M, N)}
    (h : X.presheaf.map (homOfLE inf_le_left : N ⊓ W ⟶ N).op f •
        M.presheaf.map (homOfLE inf_le_right : N ⊓ W ⟶ W).op ω =
      M.presheaf.map (homOfLE inf_le_left : N ⊓ W ⟶ N).op η) :
    X.presheaf.map (homOfLE inf_le_left : N' ⊓ W' ⟶ N').op (X.presheaf.map (homOfLE hN).op f) •
        M.presheaf.map (homOfLE inf_le_right : N' ⊓ W' ⟶ W').op
          (M.presheaf.map (homOfLE hW).op ω) =
      M.presheaf.map (homOfLE inf_le_left : N' ⊓ W' ⟶ N').op
        (M.presheaf.map (homOfLE hN).op η) := by
  rw [Functor.map_map_apply X.presheaf _ _ (homOfLE (inf_le_left.trans hN)).op,
    Functor.map_map_apply M.presheaf _ _ (homOfLE (inf_le_right.trans hW)).op,
    Functor.map_map_apply M.presheaf _ _ (homOfLE (inf_le_left.trans hN)).op]
  exact M.smul_map_eq_map_restrict (inf_le_inf hN hW) inf_le_left inf_le_right h

/-- Let `f` be a function on `N`, and let `η` and `ω` be sections of `M` over `N` and `W`. If
`N ∩ W ⊆ W' ⊆ W` and `f ω = η` holds on `N ∩ W'` for the restriction of `ω` to `W'`, then `f ω = η`
holds on `N ∩ W`. -/
lemma smul_map_eq_map_of_inf_le {W' : X.Opens} (hW : W' ≤ W) (hN : N ⊓ W ≤ W') {f : Γ(X, N)}
    {ω : Γ(M, W)} {η : Γ(M, N)}
    (h : X.presheaf.map (homOfLE inf_le_left : N ⊓ W' ⟶ N).op f •
        M.presheaf.map (homOfLE inf_le_right : N ⊓ W' ⟶ W').op
          (M.presheaf.map (homOfLE hW).op ω) =
      M.presheaf.map (homOfLE inf_le_left : N ⊓ W' ⟶ N).op η) :
    X.presheaf.map (homOfLE inf_le_left : N ⊓ W ⟶ N).op f •
        M.presheaf.map (homOfLE inf_le_right : N ⊓ W ⟶ W).op ω =
      M.presheaf.map (homOfLE inf_le_left : N ⊓ W ⟶ N).op η := by
  rw [Functor.map_map_apply M.presheaf _ _ (homOfLE (inf_le_right.trans hW)).op] at h
  exact M.smul_map_eq_map_restrict (le_inf inf_le_left hN) inf_le_left (inf_le_right.trans hW) h

/-- Let `f`, `a`, `b` be functions and `e` a section of `M` on `N`, and let `ω` and `η` be sections
of `M` over `W` and over an open `N₀` containing `N` and `W`. If `f ω = a e` on `N ∩ W` and
`η = b e` on `N`, then `f (ω + η) = (a + f b) e` on `N ∩ W`. -/
lemma smul_map_add_eq_map {N₀ : X.Opens} (hN : N ≤ N₀) (hW : W ≤ N₀) {f a b : Γ(X, N)}
    {e : Γ(M, N)} {ω : Γ(M, W)} {η : Γ(M, N₀)}
    (h : X.presheaf.map (homOfLE inf_le_left : N ⊓ W ⟶ N).op f •
        M.presheaf.map (homOfLE inf_le_right : N ⊓ W ⟶ W).op ω =
      M.presheaf.map (homOfLE inf_le_left : N ⊓ W ⟶ N).op (a • e))
    (hη : M.presheaf.map (homOfLE hN).op η = b • e) :
    X.presheaf.map (homOfLE inf_le_left : N ⊓ W ⟶ N).op f •
        M.presheaf.map (homOfLE inf_le_right : N ⊓ W ⟶ W).op
          (ω + M.presheaf.map (homOfLE hW).op η) =
      M.presheaf.map (homOfLE inf_le_left : N ⊓ W ⟶ N).op ((a + f * b) • e) := by
  rw [map_add, smul_add, h, add_smul, map_add, mul_smul, ← hη, map_smul _ _ f]
  exact congrArg _ (congrArg _ (Functor.map_map_apply_eq_map_map_apply M.presheaf _ _ _ _ η))

end RestrictionEquation

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- For a scheme over a commutative ring `R`, global functions act on local sections compatibly
with `R`, where `R` acts on functions and on sections over `U` through
`Scheme.baseRingToStructurePresheaf`. -/
lemma isScalarTower_sections (M : X.Modules) (U : X.Opens) :
    letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    letI : Module R Γ(M, U) :=
      Module.compHom Γ(M, U) ((X.baseRingToStructurePresheaf R).app (op U)).hom
    IsScalarTower R Γ(X, ⊤) Γ(M, U) :=
  letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  letI : Module R Γ(M, U) :=
    Module.compHom Γ(M, U) ((X.baseRingToStructurePresheaf R).app (op U)).hom
  .of_algebraMap_smul fun r x ↦ by
    rw [sectionsGlobal_smul, RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply,
      ← (X.baseRingToStructurePresheaf R).naturality U.leTop.op]
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    -- `r` acts on sections through `Module.compHom`, by its image in `Γ(X, U)`.
    rfl

/-- The action of `R` on the sections over `W` of a sheaf of modules on a scheme over `R`, through
`Scheme.baseRingToStructurePresheaf`, as in `Scheme.Modules.isScalarTower_sections`. -/
abbrev sectionsBaseModule (M : X.Modules) (W : X.Opens) : Module R Γ(M, W) :=
  Module.compHom Γ(M, W) ((X.baseRingToStructurePresheaf R).app (op W)).hom

/-- The base-ring action on sections over `U` factors through the functions on `U`. -/
lemma isScalarTower_sectionsBaseModule (M : X.Modules) (U : X.Opens) :
    letI := X.algebraOfOver R U
    letI := sectionsBaseModule R M U
    IsScalarTower R Γ(X, U) Γ(M, U) :=
  letI := X.algebraOfOver R U
  letI := sectionsBaseModule R M U
  .of_algebraMap_smul fun _ _ ↦ rfl

/-- Sections that span over the base ring also span over the functions on their open. -/
theorem span_eq_top_of_sectionsBaseModule (M : X.Modules) {U : X.Opens} {s : Set Γ(M, U)}
    (h : letI := sectionsBaseModule R M U; Submodule.span R s = ⊤) :
    Submodule.span Γ(X, U) s = ⊤ := by
  let := X.algebraOfOver R U
  let := sectionsBaseModule R M U
  have := isScalarTower_sectionsBaseModule R M U
  exact Submodule.span_eq_top_of_span_eq_top R Γ(X, U) s h

/-- Restriction of sections commutes with the action of the base ring through
`Scheme.baseRingToStructurePresheaf`. -/
lemma presheaf_map_baseRingToStructurePresheaf_smul (M : X.Modules) {W V : X.Opens}
    (i : V ⟶ W) (s : R) (x : Γ(M, W)) :
    M.presheaf.map i.op ((X.baseRingToStructurePresheaf R).app (op W) s • x) =
      (X.baseRingToStructurePresheaf R).app (op V) s • M.presheaf.map i.op x := by
  have h := congrArg (fun f ↦ f.hom s) ((X.baseRingToStructurePresheaf R).naturality i.op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp, RingHom.comp_apply] at h
  rw [map_smul, ← h]

/-- The presheaf of sections of a sheaf of modules on a scheme over `R`, as a presheaf of
`R`-modules: the sections over `W` keep their carrier and restriction maps, and `R` acts through
`Scheme.baseRingToStructurePresheaf` (`Scheme.Modules.sectionsBaseModule`). The body is exposed
because the carrier of each object is `Γ(M, W)` by definition, which already the statements of
the application lemmas below rely on. -/
@[expose]
def sectionsBasePresheafFunctor : X.Modules ⥤ (X.Opensᵒᵖ ⥤ ModuleCat.{u} R) where
  obj M :=
    { obj W := letI := sectionsBaseModule R M W.unop; ModuleCat.of R Γ(M, W.unop)
      map {W V} i :=
        letI := sectionsBaseModule R M W.unop
        letI := sectionsBaseModule R M V.unop
        ModuleCat.ofHom
          { toFun := M.presheaf.map i
            map_add' := map_add _
            map_smul' := presheaf_map_baseRingToStructurePresheaf_smul R M i.unop }
      map_id W :=
        letI := sectionsBaseModule R M W.unop
        ModuleCat.hom_ext (LinearMap.ext fun x ↦ congrArg (fun f ↦ f.hom x) (M.presheaf.map_id W))
      map_comp {W _ Z} i j :=
        letI := sectionsBaseModule R M W.unop
        letI := sectionsBaseModule R M Z.unop
        ModuleCat.hom_ext (LinearMap.ext fun x ↦
          congrArg (fun f ↦ f.hom x) (M.presheaf.map_comp i j)) }
  map {M N} f :=
    { app W :=
        letI := sectionsBaseModule R M W.unop
        letI := sectionsBaseModule R N W.unop
        ModuleCat.ofHom
          { toFun := f.app W.unop
            map_add' := map_add _
            map_smul' _ _ := Hom.app_smul _ _ _ }
      naturality W V i :=
        letI := sectionsBaseModule R M W.unop
        letI := sectionsBaseModule R N V.unop
        ModuleCat.hom_ext (LinearMap.ext fun x ↦
          congrArg (fun g ↦ g.hom x) (f.mapPresheaf.naturality i)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The base ring `R` acts on the sections over `W` of the presheaf of `R`-modules of sections
through `Scheme.baseRingToStructurePresheaf`. -/
lemma sectionsBasePresheafFunctor_obj_obj_smul (M : X.Modules) (W : X.Opens) (r : R)
    (x : ((sectionsBasePresheafFunctor R).obj M).obj (op W)) :
    r • x = HSMul.hSMul (β := Γ(M, W)) ((X.baseRingToStructurePresheaf R).app (op W) r) x :=
  rfl

/-- The restriction maps of the presheaf of `R`-modules of sections are those of `M`. -/
@[simp]
lemma sectionsBasePresheafFunctor_obj_map_hom_apply (M : X.Modules) {W V : X.Opensᵒᵖ}
    (i : W ⟶ V) (x : Γ(M, W.unop)) :
    (((sectionsBasePresheafFunctor R).obj M).map i).hom x = M.presheaf.map i x :=
  rfl

/-- A morphism of sheaves of modules acts on the presheaves of `R`-modules of sections by its
action on sections. -/
@[simp]
lemma sectionsBasePresheafFunctor_map_app_hom_apply {M N : X.Modules} (f : M ⟶ N)
    (W : X.Opensᵒᵖ) (x : Γ(M, W.unop)) :
    (((sectionsBasePresheafFunctor R).map f).app W).hom x = f.app W.unop x :=
  rfl

/-- The underlying presheaf of abelian groups of the presheaf of `R`-modules of sections is the
presheaf of sections. -/
def sectionsBasePresheafCompForget₂Iso (M : X.Modules) :
    (sectionsBasePresheafFunctor R).obj M ⋙ forget₂ (ModuleCat.{u} R) Ab ≅ M.presheaf :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- Forgetting the action of the base ring leaves each underlying section unchanged. -/
@[simp]
lemma sectionsBasePresheafCompForget₂Iso_hom_app_apply (M : X.Modules) (W : X.Opensᵒᵖ)
    (x : ((sectionsBasePresheafFunctor R).obj M).obj W) :
    (AddCommGrpCat.Hom.hom ((sectionsBasePresheafCompForget₂Iso R M).hom.app W) :
      ((sectionsBasePresheafFunctor R).obj M).obj W →+ Γ(M, W.unop)) x = x := (rfl)

/-- The presheaf of `R`-modules of sections of a sheaf of modules is a sheaf. -/
lemma isSheaf_sectionsBasePresheafFunctor_obj (M : X.Modules) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) ((sectionsBasePresheafFunctor R).obj M) := by
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} R) Ab)]
  exact (Presheaf.isSheaf_of_iso_iff (sectionsBasePresheafCompForget₂Iso R M)).2 M.isSheaf

/-- The global sections of `M`, with `R` acting through `Scheme.Modules.baseRingToGlobalSections`,
are the top component of the presheaf of `R`-modules of sections: the carriers are equal and the
two actions of `R` agree
(`Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul`). -/
def globalSectionsLinearEquivSectionsBaseTop (M : X.Modules) :
    Γ(M, ⊤) ≃ₗ[R] ((sectionsBasePresheafFunctor R).obj M).obj (op ⊤) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s

/-- The identification of global sections with the top sections of the presheaf of `R`-modules
is the identity on sections. -/
@[simp]
lemma globalSectionsLinearEquivSectionsBaseTop_apply (M : X.Modules) (s : Γ(M, ⊤)) :
    globalSectionsLinearEquivSectionsBaseTop R M s = s :=
  (rfl)

/-- The inverse identification of the top sections of the presheaf of `R`-modules with global
sections is the identity on sections. -/
@[simp]
lemma globalSectionsLinearEquivSectionsBaseTop_symm_apply (M : X.Modules)
    (s : ((sectionsBasePresheafFunctor R).obj M).obj (op ⊤)) :
    (globalSectionsLinearEquivSectionsBaseTop R M).symm s = s :=
  (rfl)

/-- The identification `sectionsBasePresheafCompForget₂Iso` is natural in the sheaf of modules. -/
@[reassoc]
lemma sectionsBasePresheafCompForget₂Iso_hom_naturality {M N : X.Modules} (f : M ⟶ N) :
    Functor.whiskerRight ((sectionsBasePresheafFunctor R).map f) (forget₂ (ModuleCat.{u} R) Ab) ≫
        (sectionsBasePresheafCompForget₂Iso R N).hom =
      (sectionsBasePresheafCompForget₂Iso R M).hom ≫ f.mapPresheaf := by
  ext W x
  rfl

/-- Multiplication by `s : R` on the presheaf of `R`-modules of sections is induced by the
multiplication by the global function `s` on the sheaf of modules. -/
lemma sectionsBasePresheafFunctor_map_globalSectionsSmul (M : X.Modules) (s : R) :
    (sectionsBasePresheafFunctor R).map (M.globalSectionsSmul (baseRingToGlobalSections R X s)) =
      s • 𝟙 ((sectionsBasePresheafFunctor R).obj M) := by
  ext W (x : Γ(M, W.unop))
  -- Both sides multiply `x` by the restriction of the global function `s` to `W`.
  change (M.globalSectionsSmul (baseRingToGlobalSections R X s)).app W.unop x =
    (X.baseRingToStructurePresheaf R).app (op W.unop) s • x
  rw [globalSectionsSmul_app, Scheme.baseRingToStructurePresheaf_app]
  rfl

section Restriction

variable (M : X.Modules) {W : X.Opens} {ι : Type*} (V : ι → X.Opens)

/-- The restrictions of the sections over `W` to a family of opens `V i ≤ W`, linear over the
base ring `R`, for any action of `R` on the sections over `W` through functions and for the action
through functions on the sections over each `V i`. -/
def sectionsRestrictPiBaseLinear (hV : ∀ i, V i ≤ W) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    ∀ [Module R Γ(M, W)] [IsScalarTower R Γ(X, W) Γ(M, W)],
      letI := fun i ↦ sectionsBaseModule R M (V i)
      Γ(M, W) →ₗ[R] ∀ i, Γ(M, V i) := by
  letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  intro _ _
  letI := fun i ↦ sectionsBaseModule R M (V i)
  exact
    { toFun s i := M.presheaf.map (homOfLE (hV i)).op s
      map_add' _ _ := funext fun _ ↦ map_add _ _ _
      map_smul' t s := funext fun i ↦ by
        rw [← IsScalarTower.algebraMap_smul Γ(X, W) t s, RingHom.id_apply]
        exact presheaf_map_baseRingToStructurePresheaf_smul R M (homOfLE (hV i)) t s }

/-- The components of `sectionsRestrictPiBaseLinear` are the restriction maps. -/
@[simp]
lemma sectionsRestrictPiBaseLinear_apply (hV : ∀ i, V i ≤ W) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    ∀ [Module R Γ(M, W)] [IsScalarTower R Γ(X, W) Γ(M, W)] (s : Γ(M, W)) (i : ι),
      sectionsRestrictPiBaseLinear R M V hV s i = M.presheaf.map (homOfLE (hV i)).op s := by
  intro _ _ _ _
  rfl

/-- A section over `W` is determined by its restrictions to a family of opens covering `W`. -/
lemma sectionsRestrictPiBaseLinear_injective (hV : ∀ i, V i ≤ W) (hW : W ≤ ⨆ i, V i) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    ∀ [Module R Γ(M, W)] [IsScalarTower R Γ(X, W) Γ(M, W)],
      Function.Injective (sectionsRestrictPiBaseLinear R M V hV) := by
  intro _ _ s t h
  exact TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    V W (fun i ↦ homOfLE (hV i)) hW s t fun i ↦ congrFun h i

variable {κ : Type*} (W' : κ → X.Opens) (a b : κ → ι) (ha : ∀ p, W' p ≤ V (a p))
  (hb : ∀ p, W' p ≤ V (b p))

/-- The differences `s (a p)|_{W' p} - s (b p)|_{W' p}` of the restrictions of a family of sections
over the `V i` to opens `W' p ≤ V (a p) ⊓ V (b p)`, linear over the base ring `R` acting through
functions. -/
def sectionsDiffPiBaseLinear :
    letI := fun i ↦ sectionsBaseModule R M (V i)
    letI := fun p ↦ sectionsBaseModule R M (W' p)
    (∀ i, Γ(M, V i)) →ₗ[R] ∀ p, Γ(M, W' p) :=
  letI := fun i ↦ sectionsBaseModule R M (V i)
  letI := fun p ↦ sectionsBaseModule R M (W' p)
  LinearMap.pi fun p ↦
    (((sectionsBasePresheafFunctor R).obj M).map (homOfLE (ha p)).op).hom ∘ₗ
        LinearMap.proj (R := R) (φ := fun i ↦ ((sectionsBasePresheafFunctor R).obj M).obj
          (op (V i))) (a p) -
      (((sectionsBasePresheafFunctor R).obj M).map (homOfLE (hb p)).op).hom ∘ₗ
        LinearMap.proj (R := R) (φ := fun i ↦ ((sectionsBasePresheafFunctor R).obj M).obj
          (op (V i))) (b p)

/-- The components of `sectionsDiffPiBaseLinear` are differences of restrictions. -/
@[simp]
lemma sectionsDiffPiBaseLinear_apply (s : ∀ i, Γ(M, V i)) (p : κ) :
    sectionsDiffPiBaseLinear R M V W' a b ha hb s p =
      M.presheaf.map (homOfLE (ha p)).op (s (a p)) -
        M.presheaf.map (homOfLE (hb p)).op (s (b p)) := by
  rfl

/-- Families of sections over the `V i` whose restrictions agree on the opens `W' p` are exactly the
restrictions of the sections over `W`, when the `V i` cover `W` and every pairwise intersection
`V i ⊓ V j` lies in some `W' p` with `a p = i` and `b p = j`. -/
lemma exact_sectionsRestrictPiBaseLinear (hV : ∀ i, V i ≤ W) (hW : W ≤ ⨆ i, V i)
    (hab : ∀ i j, ∃ p, a p = i ∧ b p = j ∧ V i ⊓ V j ≤ W' p) :
    letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    ∀ [Module R Γ(M, W)] [IsScalarTower R Γ(X, W) Γ(M, W)],
      Function.Exact (sectionsRestrictPiBaseLinear R M V hV)
        (sectionsDiffPiBaseLinear R M V W' a b ha hb) := by
  intro _ _ x
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  constructor
  · intro h
    have hc : TopCat.Presheaf.IsCompatible F.obj V x := fun i j ↦ by
      obtain ⟨p, rfl, rfl, hp⟩ := hab i j
      have h' := congrFun h p
      rw [sectionsDiffPiBaseLinear_apply, Pi.zero_apply, sub_eq_zero] at h'
      have := congrArg (M.presheaf.map (homOfLE hp).op) h'
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp] at this
      -- Both sides restrict to `V (a p) ⊓ V (b p)`; morphisms between opens are unique.
      exact this
    obtain ⟨z, hz, -⟩ := F.existsUnique_gluing' V W (fun i ↦ homOfLE (hV i)) hW x hc
    exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩
    funext p
    rw [sectionsDiffPiBaseLinear_apply, sectionsRestrictPiBaseLinear_apply,
      sectionsRestrictPiBaseLinear_apply, Pi.zero_apply, sub_eq_zero,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    -- Both sides restrict `z` to `W' p`; morphisms between opens are unique.
    rfl

end Restriction

variable {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of R))]

/-- The base ring acts on sections of a pushforward over `U` as it acts on sections over the
preimage of `U`: pushforward restricts scalars along `f.app U`, which carries the image of the
base ring in `Γ(Y, U)` to its image in `Γ(X, f ⁻¹ᵁ U)`. -/
lemma pushforward_baseRingToStructurePresheaf_smul (M : X.Modules) (U : Y.Opens) (r : R)
    (s : Γ((pushforward f).obj M, U)) :
    (Y.baseRingToStructurePresheaf R).app (op U) r • s =
      ((X.baseRingToStructurePresheaf R).app (op (f ⁻¹ᵁ U)) r •
        show Γ(M, f ⁻¹ᵁ U) from s : Γ(M, f ⁻¹ᵁ U)) := by
  -- Scalars act on pushforward sections through `f.app U` by definition of the pushforward.
  change f.app U ((Y.baseRingToStructurePresheaf R).app (op U) r) •
    (show Γ(M, f ⁻¹ᵁ U) from s) = _
  rw [app_baseRingToStructurePresheaf]

/-- The sections of a pushforward over an open have the same base-ring module structure as
the sections on its preimage. -/
def pushforwardSectionsBaseLinearEquiv (M : X.Modules) (U : Y.Opens) :
    letI : Module R Γ((pushforward f).obj M, U) := Module.compHom _
      ((Y.baseRingToStructurePresheaf R).app (op U)).hom
    letI : Module R Γ(M, f ⁻¹ᵁ U) := Module.compHom _
      ((X.baseRingToStructurePresheaf R).app (op (f ⁻¹ᵁ U))).hom
    Γ((pushforward f).obj M, U) ≃ₗ[R] Γ(M, f ⁻¹ᵁ U) := by
  let : Module R Γ((pushforward f).obj M, U) := Module.compHom Γ((pushforward f).obj M, U)
    ((Y.baseRingToStructurePresheaf R).app (op U)).hom
  let : Module R Γ(M, f ⁻¹ᵁ U) := Module.compHom Γ(M, f ⁻¹ᵁ U)
    ((X.baseRingToStructurePresheaf R).app (op (f ⁻¹ᵁ U))).hom
  exact
    { toFun := id
      invFun := id
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' := pushforward_baseRingToStructurePresheaf_smul R f M U }

-- Normalize the implicit section types before registering simp rules: `pushforward_obj_obj`
-- otherwise rewrites their left-hand sides before the section formulas can apply.
@[simp]
lemma pushforwardSectionsBaseLinearEquiv_apply (M : X.Modules) (U : Y.Opens)
    (s : Γ((pushforward f).obj M, U)) :
    dsimp% only [pushforward_obj_obj] (pushforwardSectionsBaseLinearEquiv R f M U s) = s := by
  rfl

@[simp]
lemma pushforwardSectionsBaseLinearEquiv_symm_apply (M : X.Modules) (U : Y.Opens)
    (s : Γ(M, f ⁻¹ᵁ U)) :
    dsimp% only [pushforward_obj_obj] ((pushforwardSectionsBaseLinearEquiv R f M U).symm s) =
      s := by
  rfl

/-- The global sections of a pushforward are the global sections of the module, as modules over the
base ring. The base ring acts on both through `Scheme.Modules.baseRingToGlobalSections`. -/
def pushforwardGlobalSectionsBaseLinearEquiv (M : X.Modules) :
    Γ((pushforward f).obj M, ⊤) ≃ₗ[R] Γ(M, ⊤) :=
  globalSectionsLinearEquivSectionsBaseTop R ((pushforward f).obj M) ≪≫ₗ
    pushforwardSectionsBaseLinearEquiv R f M ⊤ ≪≫ₗ
      (globalSectionsLinearEquivSectionsBaseTop R M).symm

/-- The identification of the global sections of a pushforward is the identity on sections. -/
@[simp]
lemma pushforwardGlobalSectionsBaseLinearEquiv_apply (M : X.Modules)
    (s : Γ((pushforward f).obj M, ⊤)) :
    dsimp% only [pushforward_obj_obj, Scheme.Hom.preimage_top]
      (pushforwardGlobalSectionsBaseLinearEquiv R f M s) = s := by
  rfl

/-- The inverse identification of the global sections of a pushforward is the identity on
sections. -/
@[simp]
lemma pushforwardGlobalSectionsBaseLinearEquiv_symm_apply (M : X.Modules) (s : Γ(M, ⊤)) :
    dsimp% only [pushforward_obj_obj, Scheme.Hom.preimage_top]
      ((pushforwardGlobalSectionsBaseLinearEquiv R f M).symm s) = s := by
  rfl

end

section GlobalSectionsBase

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- Global sections of sheaves of modules on a scheme `X` over `R`, as `R`-modules: the
component over the whole space of the presheaf of `R`-modules of sections, where `R` acts
through `Scheme.baseRingToStructurePresheaf`. -/
noncomputable abbrev globalSectionsBaseFunctor : X.Modules ⥤ ModuleCat.{u} R :=
  sectionsBasePresheafFunctor R ⋙ (CategoryTheory.evaluation _ _).obj (op ⊤)

instance : (globalSectionsBaseFunctor R X).Additive where
  map_add := rfl

variable {R X} in
/-- **Global sections of a pushforward**: for a morphism `f : X ⟶ Y` over `R`, the global
sections of `f_* M` are those of `M`, as `R`-modules, naturally in `M`. It is the identity on
sections (`pushforwardSectionsBaseLinearEquiv` over the whole space). -/
noncomputable def pushforwardCompGlobalSectionsBaseIso {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] :
    pushforward f ⋙ globalSectionsBaseFunctor R Y ≅ globalSectionsBaseFunctor R X :=
  NatIso.ofComponents (fun M ↦ (pushforwardSectionsBaseLinearEquiv R f M ⊤).toModuleIso)
    fun _ ↦ rfl

variable {R X} in
-- Normalize the section types before registering the simp rule, so that its left-hand side is in
-- simp normal form.
/-- The identification `Γ_R(Y, f_* M) ≅ Γ_R(X, M)` is the identity on sections. -/
@[simp]
lemma pushforwardCompGlobalSectionsBaseIso_hom_app_apply {Y : Scheme.{u}}
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (M : X.Modules)
    (s : (globalSectionsBaseFunctor R Y).obj ((pushforward f).obj M)) :
    dsimp% only [Functor.comp_obj, evaluation_obj_obj]
      (((pushforwardCompGlobalSectionsBaseIso f).hom.app M).hom s) = s :=
  (rfl)

variable {R X} in
-- Normalize the section types before registering the simp rule, so that its left-hand side is in
-- simp normal form.
/-- The inverse identification `Γ_R(X, M) ≅ Γ_R(Y, f_* M)` is the identity on sections. -/
@[simp]
lemma pushforwardCompGlobalSectionsBaseIso_inv_app_apply {Y : Scheme.{u}}
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (M : X.Modules)
    (s : (globalSectionsBaseFunctor R X).obj M) :
    dsimp% only [Functor.comp_obj, evaluation_obj_obj]
      (((pushforwardCompGlobalSectionsBaseIso f).inv.app M).hom s) = s :=
  (rfl)

end GlobalSectionsBase

section AffineExt

variable {X : Scheme.{u}}

/-- Any two sections of a sheaf of modules over an empty open are equal. -/
lemma section_ext_of_isEmpty {M : X.Modules} {U : X.Opens} [hU : IsEmpty U]
    (s t : Γ(M, U)) : s = t := by
  apply TopCat.Presheaf.section_ext
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
  intro x hx
  exact (hU.false ⟨x, hx⟩).elim

/-- The sections of a sheaf of modules over an empty open form a trivial group. -/
instance subsingleton_sections_of_isEmpty (M : X.Modules) (U : X.Opens) [IsEmpty U] :
    Subsingleton Γ(M, U) :=
  ⟨section_ext_of_isEmpty⟩

/-- For an open cover `U` of `X`, sections of an `𝒪_X`-module over `W` agree if their
restrictions agree on every affine open `V ≤ W` contained in a member of the cover. -/
theorem sections_ext_of_iSup_eq_top {ι : Type*} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤)
    {M : X.Modules} {W : X.Opens} {s t : Γ(M, W)}
    (hst : ∀ (V : X.Opens), IsAffineOpen V → ∀ i, V ≤ U i → ∀ hVW : V ≤ W,
      M.presheaf.map (homOfLE hVW).op s = M.presheaf.map (homOfLE hVW).op t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun V : {V : X.Opens // IsAffineOpen V ∧ (∃ i, V ≤ U i) ∧ V ≤ W} ↦ V.val) W
    (fun V ↦ homOfLE V.property.2.2)
    (fun x hx ↦ by
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hU.ge (Set.mem_univ x))
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open
          (TopologicalSpace.Opens.mem_inf.2 ⟨hx, hi⟩) (W ⊓ U i).is_open'
      exact TopologicalSpace.Opens.mem_iSup.2
        ⟨⟨V, hV, ⟨i, hVW.trans inf_le_right⟩, hVW.trans inf_le_left⟩, hxV⟩)
    s t fun ⟨V, hV, ⟨i, hVi⟩, hVW⟩ ↦ hst V hV i hVi hVW

/-- Sections of an `𝒪_X`-module over `V` agree if their restrictions to all affine opens contained
in `V` agree. -/
lemma sections_ext_of_isAffineOpen {M : X.Modules} {V : X.Opens} {s t : Γ(M, V)}
    (h : ∀ (U : X.Opens), IsAffineOpen U → ∀ hUV : U ≤ V,
      M.presheaf.map (homOfLE hUV).op s = M.presheaf.map (homOfLE hUV).op t) : s = t :=
  sections_ext_of_iSup_eq_top (U := fun _ : Unit ↦ ⊤) iSup_const fun U hU _ _ hUV ↦ h U hU hUV

/-- A morphism of `𝒪_X`-modules on an irreducible scheme which is injective on sections over every
open contained in a neighbourhood `U` of the generic point is a monomorphism, provided the
restriction maps of its source to opens containing the generic point are injective, as they are
for a vector bundle on an integral scheme. -/
theorem Hom.mono_of_injective_app_of_genericPoint_mem [IrreducibleSpace X] {M N : X.Modules}
    (φ : M ⟶ N) {U : X.Opens} (hU : genericPoint X ∈ U)
    (hφ : ∀ W ≤ U, Function.Injective (φ.app W))
    (hM : ∀ (W W' : X.Opens) (i : W' ⟶ W), genericPoint X ∈ W' →
      Function.Injective (M.presheaf.map i.op)) :
    Mono φ := by
  refine (SheafOfModules.forget _).mono_of_mono_map
    (_root_.PresheafOfModules.mono_of_injective fun W ↦ ?_)
  induction W with | op W => ?_
  -- The component of the underlying morphism of presheaves of modules at `op W` is `φ.app W` by
  -- definition (`Scheme.Modules.Hom.app`).
  change Function.Injective (φ.app W)
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_cases hη : genericPoint X ∈ W
  · -- Restrict to `W ⊓ U`, where `φ` is injective.
    let i : W ⊓ U ⟶ W := homOfLE inf_le_left
    have hnat : φ.app (W ⊓ U) (M.presheaf.map i.op a) = N.presheaf.map i.op (φ.app W a) :=
      φ.mapPresheaf.naturality_apply i.op a
    rw [ha, map_zero] at hnat
    exact hM W (W ⊓ U) i ⟨hη, hU⟩ ((hφ _ inf_le_right (hnat.trans (map_zero _).symm)).trans
      (map_zero _).symm)
  · have : IsEmpty W := ⟨fun x ↦ hη ((genericPoint_specializes x.val).mem_open W.isOpen x.property)⟩
    exact section_ext_of_isEmpty a 0

/-- A monomorphism of `𝒪_X`-modules is injective on sections over every open. -/
theorem Hom.app_injective_of_mono {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (U : X.Opens) :
    Function.Injective (φ.app U) := by
  have : Mono φ.mapPresheaf := (toPresheaf X).map_mono φ
  simpa only [mapPresheaf_app] using
    ConcreteCategory.injective_of_mono_of_preservesPullback (φ.mapPresheaf.app (op U))

/-- **Sections are left exact.** A complex `M₁ ⟶ M₂ ⟶ M₃` of module sheaves that is exact, with
`M₁ ⟶ M₂` a monomorphism, gives an exact sequence of sections over every open. -/
theorem exact_app_of_mono {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f] (U : X.Opens) :
    Function.Exact (S.f.app U) (S.g.app U) := by
  let T : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (op U)
  have : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf _))
  have : T.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  -- `(S.map T).f` and `(S.map T).g` are the components of `S.f` and `S.g` at `U`, as maps of
  -- modules.
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hS.map_of_mono_of_preservesKernel T ‹_› inferInstance)

/-- The sections killed by an endomorphism `f` minus the identity are the sections fixed by `f`. -/
theorem Hom.sub_id_app_apply_eq_zero_iff {M : X.Modules} (f : M ⟶ M) (U : X.Opens) (s : Γ(M, U)) :
    (f - 𝟙 M).app U s = 0 ↔ f.app U s = s := by
  have h : (f - 𝟙 M).app U s = f.app U s - s := by
    rw [Hom.sub_app, Hom.id_app]
    exact congr($(AddCommGrpCat.hom_sub (f.app U) (𝟙 _)) s)
  rw [h, sub_eq_zero]

end AffineExt

section Span

variable {X : Scheme.{u}}

/-- Over any open `V`, the image of a morphism `φ : F ⟶ M` of `𝒪_X`-modules is a
`Γ(V, 𝒪_X)`-submodule: it contains the span of every set of sections over `V` that it contains. -/
theorem Hom.exists_app_eq_of_mem_span {F M : X.Modules} (φ : F ⟶ M) {V : X.Opens}
    {s : Set Γ(M, V)} (hs : s ⊆ Set.range (φ.app V)) {y : Γ(M, V)}
    (hy : y ∈ Submodule.span Γ(X, V) s) : ∃ z, φ.app V z = y :=
  (Submodule.span_le (p := LinearMap.range (φ.val.app (op V)).hom)).mpr hs hy

/-- A morphism of `𝒪_X`-modules which kills a set of sections over an open `V` kills its
`Γ(V, 𝒪_X)`-span. -/
theorem Hom.app_eq_zero_of_mem_span {F M : X.Modules} (φ : F ⟶ M) {V : X.Opens}
    {s : Set Γ(F, V)} (hs : ∀ x ∈ s, φ.app V x = 0) {y : Γ(F, V)}
    (hy : y ∈ Submodule.span Γ(X, V) s) : φ.app V y = 0 := by
  have h := LinearMap.eqOn_span (f := φ.appₗ V) (g := 0)
    (fun x hx ↦ by rw [Hom.appₗ_apply, hs x hx, LinearMap.zero_apply]) hy
  rwa [Hom.appₗ_apply, LinearMap.zero_apply] at h

/-- Let `K` act on the sections of `M` and `N` over an open `U` such that linear maps over the
functions on `U` are `K`-linear. If `φ : M ⟶ N` is an isomorphism on sections over `U`, then a set
generates the `K`-module of sections of `M` over `U` if and only if its image generates that of `N`.
-/
@[simp]
theorem Hom.span_image_app_eq_top_iff (K : Type*) [Semiring K] {M N : X.Modules} (φ : M ⟶ N)
    {U : X.Opens} [IsIso (φ.app U)] [Module K Γ(M, U)] [Module K Γ(N, U)]
    [LinearMap.CompatibleSMul Γ(M, U) Γ(N, U) K Γ(X, U)] (s : Set Γ(M, U)) :
    Submodule.span K (φ.app U '' s) = ⊤ ↔ Submodule.span K s = ⊤ := by
  let e := (LinearEquiv.ofBijective (φ.appₗ U)
    (ConcreteCategory.bijective_of_isIso (φ.app U))).restrictScalars K
  have he (x) : e x = φ.app U x := φ.appₗ_apply U x
  rw [← Set.image_congr fun x _ ↦ he x, Submodule.span_image_linearEquiv, Submodule.map_eq_top_iff]

/-- For `X` over `Spec K` and `φ : M ⟶ N` that is an isomorphism on global sections, a set generates
the `K`-module of global sections of `M` if and only if its image generates that of `N`. -/
@[simp]
theorem Hom.span_image_app_top_eq_top_iff {K : Type u} [CommRing K] [X.Over (Spec (.of K))]
    {M N : X.Modules} (φ : M ⟶ N) [IsIso (φ.app ⊤)] (s : Set Γ(M, ⊤)) :
    Submodule.span K (M := Γ(N, ⊤)) (φ.app ⊤ '' s) = ⊤ ↔ Submodule.span K s = ⊤ := by
  have := LinearMap.CompatibleSMul.of_compHom (M := Γ(M, ⊤)) (N := Γ(N, ⊤))
    (σ := baseRingToGlobalSections K X) (base_smul_globalSections K X _)
    (base_smul_globalSections K X _)
  exact φ.span_image_app_eq_top_iff K s

end Span

section EqToHom

variable {X : Scheme.{u}}

/-- Transporting a section along an equality of `𝒪_X`-modules and back is the identity. -/
@[simp]
lemma eqToHom_app_eqToHom_symm_app {M N : X.Modules} (h : M = N) (U : X.Opens) (y : Γ(N, U)) :
    (eqToHom h).app U ((eqToHom h.symm).app U y) = y := by
  subst h
  rfl

/-- Applying `eqToHom h₁ ≫ k ≫ eqToHom h₂` to a section of `M` transported to `M'` along
`h₁.symm` is applying `k` and then transporting along `h₂ : N = N'`. -/
lemma eqToHom_comp_comp_eqToHom_app {M M' N N' : X.Modules} (h₁ : M' = M) (k : M ⟶ N)
    (h₂ : N = N') (W : X.Opens) (y : Γ(M, W)) :
    (eqToHom h₁ ≫ k ≫ eqToHom h₂).app W ((eqToHom h₁.symm).app W y) =
      (eqToHom h₂).app W (k.app W y) := by
  subst h₁ h₂
  simp

end EqToHom

section UnitHom

variable {X : Scheme.{u}} (M : X.Modules)

/-- Compatible families of sections of `M` are its global sections: a family goes to its section
over `X`, and a global section to the family of its restrictions. -/
noncomputable def sectionsEquivTop : M.sections ≃ Γ(M, ⊤) where
  toFun s := s.val (op ⊤)
  invFun t := PresheafOfModules.sectionsMk (fun U ↦ M.presheaf.map U.unop.leTop.op t)
    fun {U _} f ↦ (ConcreteCategory.congr_hom (M.presheaf.map_comp U.unop.leTop.op f) t).symm
  left_inv s := PresheafOfModules.sections_ext _ _ fun U ↦
    PresheafOfModules.sections_property s U.unop.leTop.op
  right_inv t := Functor.map_apply_eq_self M.presheaf _ t

@[simp]
lemma sectionsEquivTop_apply (s : M.sections) : M.sectionsEquivTop s = s.val (op ⊤) :=
  (rfl)

@[simp]
lemma sectionsEquivTop_symm_val (t : Γ(M, ⊤)) (U : X.Opens) :
    (M.sectionsEquivTop.symm t).val (op U) = M.presheaf.map U.leTop.op t :=
  (rfl)

/-- Applying `p : M ⟶ N` to a compatible family of sections applies `p` to its global section. -/
lemma sectionsEquivTop_sectionsMap {N : X.Modules} (p : M ⟶ N) (s : M.sections) :
    N.sectionsEquivTop (SheafOfModules.sectionsMap p s) = p.app ⊤ (M.sectionsEquivTop s) :=
  (rfl)

/-- The morphism `𝒪_X^{(I)} ⟶ M` defined by a family `s` of global sections of `M` sends the `k`-th
generator of the free module to `s k`. This is Mathlib's
`SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection`, evaluated at the terminal open `X`. -/
@[simp]
lemma app_freeHomEquiv_symm_freeSection {I : Type u} (s : I → Γ(M, ⊤)) (k : I) :
    Hom.app (M := SheafOfModules.free I) (M.freeHomEquiv.symm fun k ↦ M.sectionsEquivTop.symm (s k))
        ⊤ (sectionsEquivTop (SheafOfModules.free I) (SheafOfModules.freeSection k)) =
      s k := by
  -- `Hom.app ⊤` applies the morphism to the global section of a compatible family
  -- (`sectionsEquivTop_sectionsMap`, which holds by `rfl`).
  exact (congrArg M.sectionsEquivTop
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ k)).trans
    (Equiv.apply_symm_apply _ _)

/-- Morphisms `𝒪_X ⟶ M` out of the structure sheaf are the global sections of `M`: a morphism
goes to the image of `1` over `X`. This is Mathlib's `SheafOfModules.unitHomEquiv`, followed by
the evaluation of a compatible family of sections at the terminal open `X`
(`Scheme.Modules.sectionsEquivTop`). -/
noncomputable def unitHomEquivTop : (SheafOfModules.unit X.ringCatSheaf ⟶ M) ≃ Γ(M, ⊤) :=
  M.unitHomEquiv.trans M.sectionsEquivTop

@[simp]
lemma unitHomEquivTop_apply (f : SheafOfModules.unit X.ringCatSheaf ⟶ M) :
    M.unitHomEquivTop f = f.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) :=
  (rfl)

/-- `unitHomEquivTop` is Mathlib's `unitHomEquiv` followed by `sectionsEquivTop`. -/
lemma unitHomEquivTop_eq_sectionsEquivTop (f : SheafOfModules.unit X.ringCatSheaf ⟶ M) :
    M.unitHomEquivTop f = M.sectionsEquivTop (M.unitHomEquiv f) :=
  (rfl)

/-- The zero morphism out of the structure sheaf corresponds to the zero global section. -/
-- Keep the source in `X.Modules` so zero-morphism synthesis uses its abelian structure,
-- rather than trying to infer it on the underlying sheaf-of-modules wrapper.
@[simp]
lemma unitHomEquivTop_zero :
    M.unitHomEquivTop (0 : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ M) = 0 := by
  exact (unitHomEquivTop_apply M _).trans rfl

/-- The sum of two morphisms out of the structure sheaf corresponds to the sum of their global
sections. -/
@[simp]
lemma unitHomEquivTop_add (f g : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ M) :
    M.unitHomEquivTop (f + g) = M.unitHomEquivTop f + M.unitHomEquivTop g :=
  -- Addition of morphisms of `𝒪_X`-modules is defined sectionwise.
  (rfl)

/-- `unitHomEquivTop` as an additive equivalence between the morphisms `𝒪_X ⟶ M` and the global
sections of `M`. -/
noncomputable def unitHomAddEquivTop :
    ((show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ M) ≃+ Γ(M, ⊤) :=
  .mk' M.unitHomEquivTop M.unitHomEquivTop_add

@[simp]
lemma unitHomAddEquivTop_apply
    (f : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ M) :
    M.unitHomAddEquivTop f = M.unitHomEquivTop f :=
  (rfl)

@[simp]
lemma unitHomAddEquivTop_symm_apply (s : Γ(M, ⊤)) :
    M.unitHomAddEquivTop.symm s = M.unitHomEquivTop.symm s :=
  (rfl)

lemma unitHomEquivTop_symm_val_app (t : Γ(M, ⊤)) (U : X.Opens) (r : Γ(X, U)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((M.unitHomEquivTop.symm t).val.app (op U) r = r • M.presheaf.map U.leTop.op t) :=
  (rfl)

/-- The morphism from the structure sheaf defined by a global section is an isomorphism
if scalar multiplication by its restriction is bijective on every open. -/
theorem isIso_unitHomEquivTop_symm_of_bijective (s : Γ(M, ⊤))
    (h : ∀ U : X.Opens, Function.Bijective fun r : Γ(X, U) ↦ r • M.presheaf.map U.leTop.op s) :
    IsIso (M.unitHomEquivTop.symm s) := by
  exact TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (M.sectionsEquivTop.symm s) fun W ↦ by
    rw [PresheafOfModules.sections.eval, sectionsEquivTop_symm_val]
    exact h W.unop

/-- Composing a morphism `𝒪_X ⟶ M` with `p : M ⟶ N` applies `p` to the corresponding global
section. -/
lemma unitHomEquivTop_comp {N : X.Modules} (f : SheafOfModules.unit X.ringCatSheaf ⟶ M)
    (p : M ⟶ N) : N.unitHomEquivTop (f ≫ p) = p.app ⊤ (M.unitHomEquivTop f) :=
  (rfl)

variable {M} in
/-- Composing the morphism `𝒪_X ⟶ M` of a global section `s` with `p : M ⟶ N` gives the morphism
of the global section `p s`. This is Mathlib's `SheafOfModules.unitHomEquiv_symm_comp` for global
sections in place of compatible families. -/
lemma unitHomEquivTop_symm_comp {N : X.Modules} (s : Γ(M, ⊤)) (p : M ⟶ N) :
    M.unitHomEquivTop.symm s ≫ p = N.unitHomEquivTop.symm (p.app ⊤ s) := by
  rw [Equiv.eq_symm_apply, unitHomEquivTop_comp, Equiv.apply_symm_apply]

/-- Multiplying the source of the morphism `𝒪_X ⟶ M` of a global section `s` by a global function
`r` gives the morphism of `r • s`. -/
@[reassoc]
lemma globalSectionsSmul_comp_unitHomEquivTop_symm (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) :
    globalSectionsSmul (show X.Modules from SheafOfModules.unit X.ringCatSheaf) r ≫
        M.unitHomEquivTop.symm s = M.unitHomEquivTop.symm (r • s) := by
  rw [← globalSectionsSmul_app_top_apply, ← unitHomEquivTop_symm_comp]
  exact globalSectionsSmul_naturality _ r

variable {M} in
/-- If a map of module sheaves is surjective on global sections, every morphism from the
structure sheaf to its target lifts through it. -/
theorem exists_unitHom_comp_eq_of_surjective_app_top
    {N : X.Modules} {p : M ⟶ N}
    (h : Function.Surjective (p.app ⊤)) (u : SheafOfModules.unit X.ringCatSheaf ⟶ N) :
    ∃ t : SheafOfModules.unit X.ringCatSheaf ⟶ M, t ≫ p = u := by
  obtain ⟨s, hs⟩ := h (N.unitHomEquivTop u)
  exact ⟨M.unitHomEquivTop.symm s, by rw [unitHomEquivTop_symm_comp, hs, Equiv.symm_apply_apply]⟩

variable {M} in
/-- Morphisms out of a module are determined by their value on a global section `s` that generates
it, in particular on a free generator. -/
theorem hom_ext_of_epi_unitHomEquivTop_symm {N : X.Modules} (s : Γ(M, ⊤))
    (hs : Epi (C := X.Modules) (M.unitHomEquivTop.symm s)) {φ ψ : M ⟶ N}
    (h : φ.app ⊤ s = ψ.app ⊤ s) : φ = ψ := by
  refine hs.left_cancellation _ _ ((unitHomEquivTop_symm_comp s φ).trans ?_)
  rw [h]
  exact (unitHomEquivTop_symm_comp s ψ).symm

variable {M} in
/-- An isomorphism carries free generators to free generators. -/
theorem isIso_unitHomEquivTop_symm_app {N : X.Modules} (φ : M ⟶ N) [IsIso φ] (s : Γ(M, ⊤))
    (hs : IsIso (C := X.Modules) (M.unitHomEquivTop.symm s)) :
    IsIso (C := X.Modules) (N.unitHomEquivTop.symm (φ.app ⊤ s)) := by
  rw [← unitHomEquivTop_symm_comp]
  exact IsIso.comp_isIso (C := X.Modules)

/-- The global section `1` generates the structure sheaf freely. -/
instance isIso_unitHomEquivTop_symm_one :
    IsIso (C := X.Modules)
      ((unitHomEquivTop (SheafOfModules.unit X.ringCatSheaf)).symm (1 : Γ(X, ⊤))) := by
  have h : (unitHomEquivTop (SheafOfModules.unit X.ringCatSheaf)).symm (1 : Γ(X, ⊤)) =
      𝟙 (SheafOfModules.unit X.ringCatSheaf) := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    -- The component of the identity morphism over `X` is by definition the identity on `Γ(X, ⊤)`,
    -- so it sends `1` to `1`.
    exact (unitHomEquivTop_apply (SheafOfModules.unit X.ringCatSheaf) (𝟙 _)).symm
  rw [h]
  exact IsIso.id (C := X.Modules) _

end UnitHom

end AlgebraicGeometry.Scheme.Modules
