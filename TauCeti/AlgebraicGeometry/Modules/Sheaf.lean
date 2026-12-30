/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.CategoryTheory.Sites.ExactImageSieve
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# The underlying abelian sheaf of a sheaf of modules on a scheme

Mathlib packages the forgetful functors out of the category `X.Modules` of `𝒪_X`-modules on a
scheme that land in presheaves: `AlgebraicGeometry.Scheme.Modules.toPresheafOfModules` and
`AlgebraicGeometry.Scheme.Modules.toPresheaf`. This file adds the one that lands in abelian
sheaves, and records that it is exact.
It also gives epimorphism criteria using surjectivity on sections over the members of a basis
(in particular over affine opens) or local generators of the target, and an isomorphism criterion
using sections over the members of a basis.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.evalAtSectionAddHom`: evaluation of morphisms at a fixed
  section, as a homomorphism of groups;
* `AlgebraicGeometry.Scheme.Modules.Hom.app_app_eq_of_comp_eq`: the two composites of a commutative
  square of morphisms agree on every section;
* `AlgebraicGeometry.Scheme.Modules.Hom.exists_comp_eq_iff_range_subset`: a morphism factors through
  a monomorphism exactly when its range on each open lies in the range of the monomorphism.
* `TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf`, the functor sending an `𝒪_X`-module to its
  underlying sheaf of abelian groups, with instances saying that it is additive and preserves
  finite limits and finite colimits;
* `AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv`, the `Γ(X, U)`-linear equivalence of
  sections over `U` induced by an isomorphism of `𝒪_X`-modules;
* `TauCeti.AlgebraicGeometry.Scheme.Modules.shortExact_map_toSheaf`: a short exact sequence of
  `𝒪_X`-modules stays short exact after forgetting the module structures;
* `AlgebraicGeometry.Scheme.Modules.exists_app_eq_of_exact`: in an exact sequence of
  `𝒪_X`-modules, a section of the middle term killed by the second map lifts locally;
* `AlgebraicGeometry.Scheme.Modules.Hom.epi_of_surjective_app_of_isBasis`: a morphism of
  `𝒪_X`-modules that is surjective on the sections over the members of a basis is an epimorphism;
* `AlgebraicGeometry.Scheme.Modules.hom_ext_of_isAffineOpen`: morphisms of `𝒪_X`-modules agreeing
  on the sections over every affine open are equal;
* `AlgebraicGeometry.Scheme.Modules.Hom.naturality_apply`: a morphism of `𝒪_X`-modules commutes
  with restriction of sections;
* `AlgebraicGeometry.Scheme.Modules.Hom.epi_of_forall_exists_surjective_smul`: a morphism of
  `𝒪_X`-modules is an epimorphism if every point has a neighbourhood on which the image of a single
  section generates the target;
* `AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_isBasis`: a morphism of `𝒪_X`-modules that is an
  isomorphism on the sections over the members of a basis is an isomorphism;
* `AlgebraicGeometry.Scheme.Modules.isZero_of_isEmpty`: on an empty scheme every module is zero.

`TauCeti/AlgebraicGeometry/Cohomology/Basic.lean` defines the cohomology of an `𝒪_X`-module as
the sheaf cohomology of its underlying abelian sheaf, so this exactness is what puts that
cohomology into a long exact sequence. No formalization is vendored: the functor is
Mathlib's `SheafOfModules.toSheaf` for the sheaf of rings `X.ringCatSheaf`, and its exactness is
`TauCeti/Algebra/Category/ModuleCat/Sheaf/Exactness.lean`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

variable {X : Scheme.{u}} (M : X.Modules) {N : X.Modules} (U : X.Opens) (x : Γ(M, U))

/-- Evaluation of morphisms of modules at a section `x`, as a homomorphism of groups. -/
noncomputable def evalAtSectionAddHom : (M ⟶ N) →+ Γ(N, U) :=
  AddMonoidHom.mk' (fun φ ↦ φ.app U x) fun φ ψ ↦ by rw [Hom.add_app, AddCommGrpCat.hom_add_apply]

@[simp]
lemma evalAtSectionAddHom_apply (φ : M ⟶ N) : evalAtSectionAddHom M U x φ = φ.app U x := by
  rfl

end

namespace Hom

/-- A composite of morphisms of scheme modules acts on a local section by applying its factors in
turn. -/
theorem comp_app_apply
    {X : Scheme.{u}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) {U : X.Opens} (s : Γ(M, U)) :
    (f ≫ g).app U s = g.app U (f.app U s) := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]

variable {X : Scheme.{u}} {M M' N K : X.Modules}

variable (U : X.Opens) (x : Γ(M, U))

variable {U} in
/-- The values of the two composites of a commutative square on a section agree. -/
lemma app_app_eq_of_comp_eq {φ : M ⟶ N} {ψ : N ⟶ K} {φ' : M ⟶ M'} {ψ' : M' ⟶ K}
    (h : φ ≫ ψ = φ' ≫ ψ') (x : Γ(M, U)) : ψ.app U (φ.app U x) = ψ'.app U (φ'.app U x) := by
  rw [← comp_app_apply, h, comp_app_apply]

/-- The value of an integral multiple of a morphism on a section. -/
@[simp]
lemma zsmul_app_apply (n : ℤ) (φ : M ⟶ N) : (n • φ).app U x = n • φ.app U x := by
  simp only [← evalAtSectionAddHom_apply, map_zsmul]

/-- The value of a finite sum of morphisms on a section. -/
@[simp]
lemma sum_app_apply {ι : Type*} (s : Finset ι) (φ : ι → (M ⟶ N)) :
    (∑ i ∈ s, φ i).app U x = ∑ i ∈ s, (φ i).app U x := by
  simp only [← evalAtSectionAddHom_apply, map_sum]

end Hom

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti

namespace AlgebraicGeometry

noncomputable section

/-- Composition of scheme-module morphisms acts sectionwise by composition. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_val_app_apply
    {X : Scheme.{u}} {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (U : X.Opens) (m : M.val.obj (.op U)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((f ≫ g).val.app (.op U) m = g.val.app (.op U) (f.val.app (.op U) m)) := rfl

/-- Two sectionwise evaluations give the evaluation of the composite. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_val_app_apply_of_eq
    {X : Scheme.{u}} {M N P : X.Modules} {f : M ⟶ N} {g : N ⟶ P} (U : X.Opens)
    {a : M.val.obj (.op U)} {b : N.val.obj (.op U)} {c : P.val.obj (.op U)}
    (hf : f.val.app (.op U) a = b) (hg : g.val.app (.op U) b = c) :
    (f ≫ g).val.app (.op U) a = c :=
  (Scheme.Modules.Hom.comp_val_app_apply f g U a).trans
    ((congrArg (fun x ↦ g.val.app (.op U) x) hf).trans hg)

/-- The identity morphism of scheme modules fixes every local section. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.id_val_app_apply
    {X : Scheme.{u}} {M : X.Modules} (U : X.Opens) (m : M.val.obj (.op U)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((𝟙 M : Scheme.Modules.Hom M M).val.app (.op U) m = m) := by
  -- The value-map evaluation is the scheme-module map on the underlying open.
  change Scheme.Modules.Hom.app (𝟙 M) U m = m
  rw [Scheme.Modules.Hom.id_app]
  rfl

namespace Scheme.Modules

variable (X : Scheme.{u})

/-- Filtered colimits indexed by categories in `Type` (such as `ℕ`) are exact in the scheme's
module category. This is the universe-zero case of the universe-`u` AB5 property. -/
instance instAB5OfSizeSmall : AB5OfSize.{0, 0} X.Modules :=
  AB5OfSize_of_univLE.{0, 0, u, u} _

variable {X} in
/-- An isomorphism of `𝒪_X`-modules induces a `Γ(X, U)`-linear equivalence between the modules
of sections over `U`, given by the components of the isomorphism and of its inverse at `U`. -/
def _root_.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U) where
  toFun := e.hom.app U
  invFun := e.inv.app U
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul e.hom
  left_inv x := by simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  right_inv x := by simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]

variable {X} in
/-- The linear equivalence induced by `e` on sections over `U` is the component of `e.hom`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_apply {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    Scheme.Modules.sectionsLinearEquiv e U x = e.hom.app U x := by
  rw [Scheme.Modules.sectionsLinearEquiv]
  rfl

variable {X} in
/-- The inverse of the linear equivalence induced by `e` on sections over `U` is the component
of `e.inv`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_symm_apply {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (x : Γ(N, U)) :
    (Scheme.Modules.sectionsLinearEquiv e U).symm x = e.inv.app U x := by
  rw [Scheme.Modules.sectionsLinearEquiv]
  rfl

variable {X} in
/-- A morphism of `𝒪_X`-modules acts on sections over `U` as its underlying morphism of presheaves
of modules does. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.Hom.app_apply {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (x : Γ(M, U)) :
    φ.app U x = φ.val.app (Opposite.op U) x :=
  (rfl)

/-- The forgetful functor from `𝒪_X`-modules to sheaves of abelian groups on `X`.

This is `SheafOfModules.toSheaf` for the sheaf of rings `X.ringCatSheaf`, packaged so that the
source is the category `X.Modules`; compare `AlgebraicGeometry.Scheme.Modules.toPresheaf`. -/
@[expose]
def toSheaf : X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  _root_.SheafOfModules.toSheaf X.ringCatSheaf

variable {X} in
/-- The morphism of abelian sheaves underlying the image of `φ` under `toSheaf X` is the morphism
of underlying presheaves `φ.mapPresheaf`. -/
@[simp]
lemma toSheaf_map_hom {M N : X.Modules} (φ : M ⟶ N) : ((toSheaf X).map φ).hom = φ.mapPresheaf :=
  (rfl)

instance : (toSheaf X).Additive :=
  inferInstanceAs (_root_.SheafOfModules.toSheaf X.ringCatSheaf).Additive

instance : (toSheaf X).Faithful :=
  inferInstanceAs (_root_.SheafOfModules.toSheaf X.ringCatSheaf).Faithful

instance : PreservesFiniteLimits (toSheaf X) :=
  inferInstanceAs (PreservesFiniteLimits (_root_.SheafOfModules.toSheaf X.ringCatSheaf))

instance : PreservesFiniteColimits (toSheaf X) :=
  inferInstanceAs (PreservesFiniteColimits (_root_.SheafOfModules.toSheaf X.ringCatSheaf))

variable {X}

/-- Forgetting the module structures of a short exact sequence of `𝒪_X`-modules leaves a short
exact sequence of sheaves of abelian groups. -/
theorem shortExact_map_toSheaf {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (toSheaf X)).ShortExact :=
  hS.map_of_exact _

/-- **Kernel sections lift locally.** In an exact sequence `F' ⟶ F ⟶ F''` of `𝒪_X`-modules, a
section of `F` over `U` with image zero in `F''` comes from `F'` near every point of `U`. The
sequence stays exact after `toSheaf X`, where kernel sections lift locally
(`CategoryTheory.ShortComplex.Exact.imageSieve_mem`). -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_app_eq_of_exact
    {K : ShortComplex X.Modules} (hK : K.Exact) {U : X.Opens} (s : Γ(K.X₂, U))
    (hs : K.g.app U s = 0) {x : X} (hx : x ∈ U) :
    ∃ (V : X.Opens) (i : V ⟶ U) (t : Γ(K.X₁, V)), x ∈ V ∧
      K.f.app V t = K.X₂.presheaf.map i.op s := by
  -- `toSheaf X` sends a morphism to its `mapPresheaf`, rewritten below; the sections of the
  -- underlying sheaf of an `𝒪_X`-module are its sections by definition.
  obtain ⟨V, i, ⟨t, ht⟩, hxV⟩ := (hK.map (toSheaf X)).imageSieve_mem (U := U) s (by
    rw [ShortComplex.map_g, toSheaf_map_hom, Scheme.Modules.mapPresheaf_app]
    exact hs) x hx
  rw [ShortComplex.map_f, toSheaf_map_hom, Scheme.Modules.mapPresheaf_app] at ht
  exact ⟨V, i, t, hxV, ht⟩

/-- A morphism of `𝒪_X`-modules that is surjective on the sections over the members of a basis of
the topology of `X` is an epimorphism. No quasicoherence hypothesis is required. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.epi_of_surjective_app_of_isBasis
    {M N : X.Modules} (f : M ⟶ N) {ι : Type*} {B : ι → X.Opens}
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (hf : ∀ i, Function.Surjective (f.app (B i))) : Epi f := by
  have : Sheaf.IsLocallySurjective ((toSheaf X).map f) := by
    constructor
    intro U s x hx
    obtain ⟨_, ⟨i, rfl⟩, hxi, hiU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB) hx
    exact ⟨B i, homOfLE hiU, hf i (N.presheaf.map (homOfLE hiU).op s), hxi⟩
  exact (toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- Surjectivity on sections over affine opens implies that a module-sheaf morphism is an
epimorphism. No quasicoherence hypothesis is required. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
    {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ U : X.Opens, IsAffineOpen U → Function.Surjective (f.app U)) : Epi f :=
  Scheme.Modules.Hom.epi_of_surjective_app_of_isBasis f (B := fun U : X.affineOpens ↦ U.val)
    X.isBasis_range_affineOpens fun U ↦ hf U.val U.property

/-- Morphisms of `𝒪_X`-modules agreeing on the sections over every affine open are equal. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.hom_ext_of_isAffineOpen {M N : X.Modules}
    {f g : M ⟶ N} (h : ∀ U : X.Opens, IsAffineOpen U → f.app U = g.app U) : f = g :=
  SheafOfModules.hom_ext_of_isBasis (B := fun U : X.affineOpens ↦ (U : X.Opens))
    X.isBasis_range_affineOpens
    -- `hom_ext_of_isBasis` compares the underlying maps `f.val.app (op U)` of sheaves of modules;
    -- `Hom.app f U` is that map seen through `forget₂`, so the two agree definitionally.
    fun U ↦ ConcreteCategory.congr_hom (h U U.property)

/-- A morphism of `𝒪_X`-modules commutes with restriction of sections. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.naturality_apply {M N : X.Modules}
    (f : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    f.app V (M.presheaf.map i.op s) = N.presheaf.map i.op (f.app U s) :=
  PresheafOfModules.naturality_apply f.val i.op s

/-- A morphism of modules over an open commutes with restriction to smaller opens. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.over_hom_app_map
    {X : Scheme.{u}} {L N : X.Modules} {U W V : X.Opens}
    (φ : L.over U ⟶ N.over U) (j : W ⟶ U) (i : V ⟶ W) (z : Γ(L, W)) :
    φ.val.app (.op (Over.mk (i ≫ j))) (L.presheaf.map i.op z) =
      N.presheaf.map i.op (φ.val.app (.op (Over.mk j)) z) :=
  PresheafOfModules.naturality_apply φ.val
    (Over.homMk i : Over.mk (i ≫ j) ⟶ Over.mk j).op z

/-- **A morphism onto local generators is an epimorphism.** If every point of `X` has an open
neighbourhood `V` and a section `s` of `M` over `V` such that, on every open `W ⊆ V`, every section
of `N` is a regular multiple of the restriction of `f s`, then `f : M ⟶ N` is an epimorphism. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.epi_of_forall_exists_surjective_smul
    {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ x : X, ∃ (V : X.Opens) (_ : x ∈ V) (s : Γ(M, V)), ∀ (W : X.Opens) (i : W ⟶ V),
      Function.Surjective fun r : Γ(X, W) ↦ r • N.presheaf.map i.op (f.app V s)) : Epi f := by
  have : Sheaf.IsLocallySurjective ((toSheaf X).map f) := by
    constructor
    intro U t x hx
    obtain ⟨V, hxV, s, hs⟩ := h x
    obtain ⟨r, hr⟩ := hs (U ⊓ V) (homOfLE inf_le_right)
      (N.presheaf.map (homOfLE inf_le_left).op t)
    refine ⟨U ⊓ V, homOfLE inf_le_left, ⟨r • M.presheaf.map (homOfLE inf_le_right).op s, ?_⟩,
      ⟨hx, hxV⟩⟩
    refine (f.app_smul r _).trans ((congrArg (r • ·) ?_).trans hr)
    exact f.naturality_apply (homOfLE inf_le_right) s
  exact (toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- A morphism of `𝒪_X`-modules is an isomorphism as soon as it is one on the sections over the
members of a basis of the topology of `X`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_isBasis {M N : X.Modules}
    (φ : M ⟶ N) {ι : Type*} {B : ι → X.Opens} (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (h : ∀ i, IsIso (φ.app (B i))) : IsIso φ := by
  let ψ : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) ⟶ ⟨N.presheaf, N.isSheaf⟩ :=
    ObjectProperty.homMk φ.mapPresheaf
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB h
  have : IsIso ((TopCat.Sheaf.forget _ _).map ψ) := Functor.map_isIso _ _
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦
    NatIso.isIso_app_of_isIso ((TopCat.Sheaf.forget _ _).map ψ) (Opposite.op U)

/-- On an empty scheme, every `𝒪_X`-module is a zero object. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isZero_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    (M : X.Modules) : IsZero M :=
  -- The sections of `X.ringCatSheaf` over `U` are, by definition, the ring `Γ(X, U)` viewed in
  -- `RingCat` through the forgetful functor, whose underlying type is that of `Γ(X, U)`; it is a
  -- subsingleton because `U` is empty.
  TauCeti.SheafOfModules.isZero_of_forall_subsingleton (S := X.ringCatSheaf)
    (fun U ↦ inferInstanceAs (Subsingleton Γ(X, U.unop))) M

/-- A morphism factors through a monomorphism if its image on sections over every open lies
in the image of the monomorphism on those sections. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.exists_comp_eq_iff_range_subset
    {M N P : X.Modules}
    (i : N ⟶ P) [Mono i] (g : M ⟶ P) :
    (∃ f : M ⟶ N, f ≫ i = g) ↔ ∀ W : X.Opens, Set.range (g.app W) ⊆ Set.range (i.app W) := by
  refine ⟨fun ⟨f, hf⟩ W _ ⟨m, hm⟩ ↦ ⟨f.app W m, by simpa [← hf] using hm⟩, fun hsub ↦ ?_⟩
  have hg : g ≫ cokernel.π i = 0 := by
    apply Scheme.Modules.hom_ext
    intro W
    ext x
    obtain ⟨y, hy⟩ := hsub W (Set.mem_range_self x)
    have hzero := congrArg (fun k : N ⟶ cokernel i ↦ k.app W y) (cokernel.condition i)
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hzero ⊢
    rw [← hy]
    simpa using hzero
  exact ⟨Abelian.monoLift i g hg, Abelian.monoLift_comp i g hg⟩

end Scheme.Modules

end

end AlgebraicGeometry

end TauCeti
