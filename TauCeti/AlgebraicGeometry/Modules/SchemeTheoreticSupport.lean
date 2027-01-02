/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso
import TauCeti.CategoryTheory.Adjunction.IsoUnit

/-!
# The scheme-theoretic support of a quasi-coherent module

Let `M` be a quasi-coherent `𝒪_X`-module of finite type, so that its sections over every affine
open are finitely generated, and let `Ann(M)` be its annihilator ideal sheaf
(`AlgebraicGeometry.Scheme.Modules.annihilator`). This file shows that the closed subscheme
`V(Ann M)` is the scheme-theoretic support of `M`.

* Its underlying closed set is the support `{x | M_x ≠ 0}` of `M`, which is therefore closed.
* `M` is the pushforward of a module on `V(Ann M)`, and `V(Ann M)` is the smallest closed
  subscheme with this property: for a closed immersion `i : Z ⟶ X`, the module `M` is the
  pushforward of a module on `Z` exactly when the ideal sheaf of `i` is contained in `Ann(M)`,
  that is, when `Z` contains `V(Ann M)`.

When the support of `M` is finite, `V(Ann M)` is a finite scheme. If `X` is locally of finite
type over a locally Artinian scheme `S`, for instance over a field, then `V(Ann M)` is finite
over `S`: it is locally quasi-finite over `S` and quasi-compact, and Mathlib's
`AlgebraicGeometry.IsFinite.of_locallyQuasiFinite` applies. So a coherent sheaf with finite
support on a scheme of finite type over a field `k` is the pushforward of a module on a closed
subscheme finite over `k`. On a Noetherian irreducible scheme of dimension at most one, such as a
curve, the support is finite as soon as it misses the generic point, that is, as soon as the stalk
of `M` at the generic point vanishes.

For a closed immersion `i` whose ideal sheaf annihilates `M`, the module on `Z` is the pullback
`i^* M`: on the stalks at `x` the unit `M ⟶ i_* i^* M` of the pullback-pushforward adjunction is the
quotient map `M_x → M_x ⧸ I_x M_x`, and `I_x` kills `M_x`. So the unit is an isomorphism. This does
not use that `M` is quasi-coherent. Conversely, functions in the ideal sheaf of any morphism
`f : Z ⟶ X` act by zero on every pushforward `f_* G`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.mem_support_annihilator_iff_nontrivial_stalk`: a point lies
  in the support of `Ann(M)` exactly when the stalk of `M` there is nonzero.
* `AlgebraicGeometry.Scheme.Modules.isClosed_setOf_nontrivial_stalk`: the support of a
  quasi-coherent module of finite type is closed.
* `AlgebraicGeometry.Scheme.Modules.exists_closeds_lt_of_subsingleton_stalk`: if the stalk at a
  point of a closed subset `T` is zero, a quasi-coherent module of finite type supported in `T` is
  supported in a smaller closed subset.
* `Scheme.Modules.finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint`:
  on a Noetherian irreducible scheme of dimension at most one, a quasi-coherent module of finite
  type whose stalk at the generic point vanishes has finite support.
* `AlgebraicGeometry.Scheme.Modules.stalkIdeal_le_annihilator_stalk`: if an ideal sheaf annihilates
  the sections of `M` over the affine opens, then its stalks annihilate the stalks of `M`.
* `AlgebraicGeometry.Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator`: if the ideal
  sheaf of a closed immersion `i` annihilates the sections of a sheaf of modules `M`, then
  `M ⟶ i_* i^* M` is an isomorphism.
* `AlgebraicGeometry.Scheme.Modules.isIso_pullbackPushforwardAdjunction_unit_app_pushforward` and
  `AlgebraicGeometry.Scheme.Modules.isIso_pullbackPushforwardAdjunction_counit_app`: for a closed
  immersion `i` and any sheaf of modules `E`, the unit at `i_* E` and the counit `i^* i_* E ⟶ E` are
  isomorphisms.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_pushforward_iff_ker_le_annihilator`: `M` is the
  pushforward of a module along a closed immersion `i` exactly when `i.ker ≤ Ann(M)`.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_pushforward_subschemeι_annihilator`: `M` is the
  pushforward of a module on `V(Ann M)`.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_pushforward_of_finite_support`: a quasi-coherent
  module of finite type with finite support is a pushforward from a closed subscheme finite
  over a locally Artinian base.
* `AlgebraicGeometry.Scheme.Modules.isFinite_subschemeι_annihilator_comp`: if the support of `M`
  is finite and `f : X ⟶ S` is locally of finite type over a locally Artinian scheme, then
  `V(Ann M) ⟶ X ⟶ S` is finite.

## References

* Stacks Project, Lemmas 29.5.1 (056I), 29.5.3 (056J), 29.5.4 (05JU) and
  [Definition 29.5.5](https://stacks.math.columbia.edu/tag/05JV): the support and the
  scheme-theoretic support of a quasi-coherent module of finite type.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Z : Scheme.{u}}

/-- The annihilator subscheme of a quasi-coherent module of finite type misses any open on
which the module vanishes. -/
theorem disjoint_support_annihilator_of_isZero_restrict (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (U : X.Opens)
    (hU : IsZero (M.restrict U.ι)) :
    Disjoint (U : Set X) ((M.annihilator hM).support : Set X) := by
  refine Set.disjoint_left.mpr fun x hx hsupp ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have : Subsingleton Γ(M, V) := (isZero_restrict_iff M U).mp hU V hVU
  have hann : (M.annihilator hM).ideal ⟨V, hV⟩ = ⊤ := by
    rw [M.annihilator_ideal hM, eq_top_iff]
    intro r _
    exact Module.mem_annihilator.mpr fun x ↦ Subsingleton.elim _ _
  -- Express membership in the closed set to use its affine zero-locus description.
  change x ∈ (M.annihilator hM).support at hsupp
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hxV, hann] at hsupp
  have h1 := (Scheme.mem_zeroLocus_iff _ _ _).mp hsupp 1 Submodule.mem_top
  rw [Scheme.basicOpen_one] at h1
  exact h1 hxV

section Support

variable (M : X.Modules) [M.IsQuasicoherent]
  (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))

/-- **The support of a quasi-coherent module of finite type.** A point `x` lies in the support of
the annihilator ideal sheaf `Ann(M)` exactly when the stalk `M_x` is nonzero. -/
theorem mem_support_annihilator_iff_nontrivial_stalk {x : X} :
    x ∈ (M.annihilator hM).support ↔ Nontrivial (M.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have := hM ⟨U, hU⟩
  let p := hU.primeIdealOf ⟨x, hxU⟩
  have := M.isLocalizedModule_germₗ ⟨x, hxU⟩ hU
  -- Over `U`, both conditions say that `p` lies in the support of the finite module `Γ(M, U)`,
  -- whose localization at `p` is the stalk `M_x`.
  rw [(M.annihilator hM).mem_support_iff_ideal_le_primeIdealOf ⟨U, hU⟩ hxU, annihilator_ideal,
    ← Module.mem_support_iff_of_finite, Module.mem_support_iff]
  let := M.moduleSectionStalk (U := U) ⟨x, hxU⟩
  exact (IsLocalizedModule.iso p.asIdeal.primeCompl (M.germₗ ⟨x, hxU⟩)).toEquiv.nontrivial_congr

include hM in
/-- **The support of a quasi-coherent module of finite type is closed.** It is the support of the
annihilator ideal sheaf. -/
theorem isClosed_setOf_nontrivial_stalk : IsClosed {x : X | Nontrivial (M.presheaf.stalk x)} := by
  convert (M.annihilator hM).support.isClosed using 1
  ext x
  exact (M.mem_support_annihilator_iff_nontrivial_stalk hM).symm

include hM in
/-- **The support becomes smaller where a stalk vanishes.** If a quasi-coherent module of finite
type is supported in a closed subset `T` and its stalk at a point `ξ` of `T` is zero, then it is
supported in a strictly smaller closed subset. -/
theorem exists_closeds_lt_of_subsingleton_stalk {T : TopologicalSpace.Closeds X} {ξ : X}
    (hξT : ξ ∈ T) (hMT : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T)
    (hξ : Subsingleton (M.presheaf.stalk ξ)) :
    ∃ T' < T, {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ (T' : Set X) := by
  let T' : TopologicalSpace.Closeds X := ⟨_, M.isClosed_setOf_nontrivial_stalk hM⟩
  have hT' : (T' : Set X) = {x : X | Nontrivial (M.presheaf.stalk x)} :=
    TopologicalSpace.Closeds.coe_mk _ _
  refine ⟨T', lt_of_le_of_ne (SetLike.coe_subset_coe.mp (hT'.trans_le hMT)) fun h ↦ ?_, hT'.ge⟩
  rw [← h, ← SetLike.mem_coe, hT'] at hξT
  exact not_nontrivial_iff_subsingleton.mpr hξ hξT

include hM in
/-- **Torsion sheaves on a curve have finite support.** On a Noetherian irreducible scheme of
dimension at most one, a quasi-coherent module of finite type whose stalk at the generic point
vanishes is supported on finitely many points. -/
theorem finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint [IrreducibleSpace X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1)
    (h : Subsingleton (M.presheaf.stalk (genericPoint X))) :
    {x : X | Nontrivial (M.presheaf.stalk x)}.Finite :=
  TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hX
    (M.isClosed_setOf_nontrivial_stalk hM) (not_nontrivial_iff_subsingleton.mpr h)

/-- **Finitely supported modules live on a finite closed subscheme.** If the support of `M` is
finite and `f : X ⟶ S` is locally of finite type over a locally Artinian scheme `S`, for instance
the spectrum of a field, then the closed subscheme `V(Ann M)` is finite over `S`. -/
theorem isFinite_subschemeι_annihilator_comp {S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    [IsLocallyArtinian S] (hfin : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) :
    IsFinite ((M.annihilator hM).subschemeι ≫ f) := by
  -- The underlying set of `V(Ann M)` is the support of `M`, so `V(Ann M)` is a finite scheme.
  have hrange : Set.range (M.annihilator hM).subschemeι =
      {x | Nontrivial (M.presheaf.stalk x)} := by
    rw [IdealSheafData.range_subschemeι]
    ext x
    exact M.mem_support_annihilator_iff_nontrivial_stalk hM
  have : Finite (Set.range (M.annihilator hM).subschemeι) := hrange ▸ hfin.to_subtype
  have : Finite (M.annihilator hM).subscheme :=
    Finite.of_injective_finite_range (M.annihilator hM).subschemeι.isEmbedding.injective
  -- Every subset of a finite space is compact, and every fibre is finite.
  have : QuasiCompact ((M.annihilator hM).subschemeι ≫ f) :=
    ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
  have : LocallyQuasiFinite ((M.annihilator hM).subschemeι ≫ f) :=
    .of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  exact .of_locallyQuasiFinite _

end Support

/-- Functions in the ideal sheaf of a morphism `f : Z ⟶ X` act by zero on the sections of every
pushforward `f_* G` over an affine open. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_ideal_le_annihilator_pushforward (f : Z ⟶ X)
    (G : Z.Modules) (U : X.affineOpens) :
    f.ker.ideal U ≤ Module.annihilator Γ(X, U) Γ((pushforward f).obj G, U) := by
  intro r hr
  have hr := RingHom.mem_ker.mp (f.ideal_ker_le U hr)
  -- `r` acts on `Γ(f_* G, U) = Γ(G, f⁻¹ U)` through `f.app U r = 0`.
  exact Module.mem_annihilator.mpr fun s ↦ by
    rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul, hr, zero_smul]
    -- The zero of `Γ(G, f⁻¹ U)` is the zero of `Γ(f_* G, U)`.
    rfl

/-- If a quasi-coherent module `M` of finite type is the pushforward of a module along a
morphism `f`, then the ideal sheaf of `f` is contained in `Ann(M)`. -/
theorem ker_le_annihilator_of_iso_pushforward {M : X.Modules} [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (f : Z ⟶ X)
    {G : Z.Modules} (e : M ≅ (pushforward f).obj G) : f.ker ≤ M.annihilator hM :=
  IdealSheafData.le_def.mpr fun U ↦ by
    rw [annihilator_ideal, (sectionsLinearEquiv e U).annihilator_eq]
    exact f.ker_ideal_le_annihilator_pushforward G U

/-- If an ideal sheaf `I` annihilates the sections of `M` over every affine open, then the stalk
`I_x` annihilates `M_x`. -/
theorem stalkIdeal_le_annihilator_stalk {I : X.IdealSheafData} {M : X.Modules}
    (h : ∀ U : X.affineOpens, I.ideal U ≤ Module.annihilator Γ(X, U) Γ(M, U)) (x : X) :
    I.stalkIdeal x ≤ Module.annihilator (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  intro r hr
  refine Module.mem_annihilator.2 fun m ↦ ?_
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  rw [← M.presheaf.germ_res_apply (homOfLE hVU) x hxV s]
  -- the elements killing this germ form an ideal, which contains the germs of `I(V)`
  suffices I.stalkIdeal x ≤ Ideal.torsionOf (X.presheaf.stalk x) (M.presheaf.stalk x)
      (M.presheaf.germ V x hxV (M.presheaf.map (homOfLE hVU).op s)) from
    (Ideal.mem_torsionOf_iff _ _).1 (this hr)
  rw [I.stalkIdeal_eq_map ⟨V, hV⟩ x hxV, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_torsionOf_iff]
  exact (M.germ_smul x V hxV a _).symm.trans
    ((congrArg _ (Module.mem_annihilator.1 (h ⟨V, hV⟩ ha) _)).trans (map_zero _))

/-- **Modules annihilated by the ideal of a closed immersion.** If the ideal sheaf of a closed
immersion `i : Z ⟶ X` annihilates the sections of a sheaf of modules `M` over every affine open,
then the unit `M ⟶ i_* i^* M` of the pullback-pushforward adjunction is an isomorphism, so `M`
is the pushforward of the module `i^* M` on `Z`. -/
theorem isIso_unit_app_of_ker_ideal_le_annihilator (i : Z ⟶ X) [IsClosedImmersion i]
    (M : X.Modules)
    (h : ∀ U : X.affineOpens, i.ker.ideal U ≤ Module.annihilator Γ(X, U) Γ(M, U)) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app M) := by
  refine (Hom.isIso_iff_forall_bijective_stalkₗ _).2 fun x ↦
    ⟨LinearMap.ker_eq_bot.1 ((i.ker_stalkₗ_unit_app_of_isClosedImmersion M x).trans ?_),
      i.stalkₗ_unit_app_surjective_of_isClosedImmersion M x⟩
  exact Submodule.le_annihilator_iff.1
    ((stalkIdeal_le_annihilator_stalk h x).trans_eq Submodule.annihilator_top.symm)

/-- For a closed immersion `i` and any sheaf of modules `E`, the unit `M ⟶ i_* i^* M` is an
isomorphism at the pushforward `M = i_* E`. -/
instance isIso_pullbackPushforwardAdjunction_unit_app_pushforward (i : Z ⟶ X)
    [IsClosedImmersion i] (E : Z.Modules) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app ((pushforward i).obj E)) :=
  isIso_unit_app_of_ker_ideal_le_annihilator i _ (i.ker_ideal_le_annihilator_pushforward E)

/-- For a closed immersion `i` and any sheaf of modules `E`, the counit `i^* i_* E ⟶ E` is an
isomorphism. -/
instance isIso_pullbackPushforwardAdjunction_counit_app (i : Z ⟶ X) [IsClosedImmersion i]
    (E : Z.Modules) : IsIso ((pullbackPushforwardAdjunction i).counit.app E) :=
  (pullbackPushforwardAdjunction i).isIso_counit_app_of_isIso_unit_app E

/-- **Pushforwards along a closed immersion.** A quasi-coherent module `M` of finite type is the
pushforward of a module along a closed immersion `i : Z ⟶ X` exactly when the ideal sheaf of `i`
is contained in the annihilator ideal sheaf `Ann(M)`, that is, when the closed subscheme `Z`
contains `V(Ann M)`. -/
theorem exists_iso_pushforward_iff_ker_le_annihilator {M : X.Modules} [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (i : Z ⟶ X)
    [IsClosedImmersion i] :
    (∃ G : Z.Modules, Nonempty (M ≅ (pushforward i).obj G)) ↔ i.ker ≤ M.annihilator hM := by
  refine ⟨fun ⟨_, ⟨e⟩⟩ ↦ ker_le_annihilator_of_iso_pushforward hM i e, fun hle ↦ ?_⟩
  have := isIso_unit_app_of_ker_ideal_le_annihilator i M fun U ↦
    (IdealSheafData.le_def.mp hle U).trans_eq (M.annihilator_ideal hM U)
  exact ⟨(pullback i).obj M, ⟨asIso ((pullbackPushforwardAdjunction i).unit.app M)⟩⟩

/-- **The scheme-theoretic support.** A quasi-coherent module `M` of finite type is the pushforward
of a module on the closed subscheme `V(Ann M)` cut out by its annihilator ideal sheaf. By
`exists_iso_pushforward_iff_ker_le_annihilator`, every closed subscheme with this property
contains `V(Ann M)`. -/
theorem exists_iso_pushforward_subschemeι_annihilator (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) :
    ∃ G : (M.annihilator hM).subscheme.Modules,
      Nonempty (M ≅ (pushforward (M.annihilator hM).subschemeι).obj G) :=
  (exists_iso_pushforward_iff_ker_le_annihilator hM _).mpr (IdealSheafData.ker_subschemeι _).le

/-- A quasi-coherent sheaf of finite type with finite support, on a scheme locally of finite type
over a locally Artinian scheme `S`, is the direct image of a quasi-coherent sheaf of finite type
along a closed immersion `ι : Z ⟶ X` with `Z` finite over `S` and image the support: its
scheme-theoretic support `V(Ann M)`, with the sheaf `ι^* M`. -/
theorem exists_iso_pushforward_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] {S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    [IsLocallyArtinian S] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ X) (_ : IsClosedImmersion ι) (_ : IsFinite (ι ≫ f))
      (G : Z.Modules) (_ : G.IsQuasicoherent) (_ : G.IsFiniteType),
      Set.range ι = {x : X | Nontrivial (M.presheaf.stalk x)} ∧
        Nonempty (M ≅ (pushforward ι).obj G) := by
  have hM' (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(M, U) :=
    finite_sections_of_isAffineOpen M U U.property
  let I := M.annihilator hM'
  have := isIso_unit_app_of_ker_ideal_le_annihilator I.subschemeι M
    (fun U ↦ ((IdealSheafData.ker_subschemeι I).le U).trans (annihilator_ideal M hM' U).le)
  refine ⟨I.subscheme, I.subschemeι, inferInstance,
    isFinite_subschemeι_annihilator_comp M hM' f hM,
    (pullback I.subschemeι).obj M, inferInstance, inferInstance, ?_,
    ⟨asIso ((pullbackPushforwardAdjunction I.subschemeι).unit.app M)⟩⟩
  ext x
  rw [IdealSheafData.range_subschemeι, SetLike.mem_coe,
    mem_support_annihilator_iff_nontrivial_stalk M hM', Set.mem_ofPred_eq]

end AlgebraicGeometry.Scheme.Modules
