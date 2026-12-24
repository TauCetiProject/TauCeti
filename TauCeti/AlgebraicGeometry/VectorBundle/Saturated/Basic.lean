/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber
public import TauCeti.AlgebraicGeometry.VectorBundle.Subbundle
import TauCeti.AlgebraicGeometry.VectorBundle.DimensionOne
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Saturated subsheaves and saturated subbundles of a vector bundle

Let `X` be an integral scheme with function field `k(X)` and `E` a vector bundle on `X` with generic
fiber `E_η`. A subspace `W` of `E_η` determines the quasi-coherent subsheaf `E ∩ W` of `E`, whose
sections are the sections of `E` with generic value in `W`
(`FiniteLocallyFreeSheaf.saturatedSubsheaf`). The quotient `E / (E ∩ W)` is torsion-free, and every
quasi-coherent subsheaf with torsion-free quotient, that is every *saturated* subsheaf, arises in
this way from a unique `W` (`FiniteLocallyFreeSheaf.exists_saturatedSubsheaf_eq_iff`,
`FiniteLocallyFreeSheaf.saturatedSubsheaf_injective`). Saturated subsheaves therefore form the
modular lattice of subspaces of `E_η`: intersections correspond to intersections, and the sum of
two subspaces corresponds to the saturation of the sum of the two subsheaves.

That the sections of `E ∩ W` over affine opens `V ⊆ U` are compatible is a matter of clearing
denominators: near a point of `V`, some power of a function on `U` times a given section over `V`
extends to `U`, and this does not move its generic value out of `W`.

On a normal curve, or any locally Noetherian normal integral scheme of dimension at most one, affine
coordinate rings are Dedekind domains, so torsion-free quotients are locally free and `E ∩ W` is a
subbundle of `E` (`FiniteLocallyFreeSheaf.isLocallySplit_saturatedSubsheaf`). It is bundled as
`FiniteLocallyFreeSheaf.saturatedSubbundle`; its generic fiber is `W` and its rank is `dim W`.

## Main declarations

* `FiniteLocallyFreeSheaf.saturatedSubsheaf`: the subsheaf of the sections with generic value in
  `W`.
* `FiniteLocallyFreeSheaf.submodule_saturatedSubsheaf_le_iff`: inclusions of saturated subsheaves
  are inclusions of their generic fibers.
* `FiniteLocallyFreeSheaf.exists_saturatedSubsheaf_eq_iff`: the subsheaves of this form are those
  with torsion-free quotient.
* `FiniteLocallyFreeSheaf.saturatedSubbundle`: the saturated subbundle with generic fiber `W`, on a
  normal curve.
* `FiniteLocallyFreeSheaf.range_genericFiber_map_saturatedSubbundleι` and
  `FiniteLocallyFreeSheaf.rank_saturatedSubbundle`: its generic fiber and its rank.

## References

* D. Huybrechts and M. Lehn, *The Geometry of Moduli Spaces of Sheaves*, second edition, Cambridge
  University Press, 2010, §1.1, for saturated subsheaves.
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)
  (W : Submodule X.functionField ((genericFiber X).obj E).obj)

/-- The sections of `E` over `U` with generic value in `W`; all sections when `U` is empty. -/
private def genericSubmodule (U : X.Opens) : Submodule Γ(X, U) Γ(E.obj, U) where
  carrier := {s | ∀ _ : Nonempty U, sectionsToGenericFiber E U s ∈ W}
  add_mem' hs ht h := by rw [map_add]; exact add_mem (hs h) (ht h)
  zero_mem' h := by rw [map_zero]; exact zero_mem _
  smul_mem' a s hs h := by rw [LinearMap.map_smulₛₗ]; exact W.smul_mem _ (hs h)

private theorem mem_genericSubmodule {U : X.Opens} [h : Nonempty U] {s : Γ(E.obj, U)} :
    s ∈ genericSubmodule E W U ↔ sectionsToGenericFiber E U s ∈ W :=
  ⟨fun hs ↦ hs h, fun hs _ ↦ hs⟩

/-- Let `V ⊆ U` be affine opens and `f` a function on `U` with `∅ ≠ D(f) ⊆ V`. For every section `s`
of `E` over `V`, the product of `s` with some power of `f` extends to a section of `E` over `U`. -/
private theorem exists_restrict_eq_pow_smul {U V : X.affineOpens} [Nonempty (U : X.Opens)]
    [Nonempty (V : X.Opens)] (h : (V : X.Opens) ≤ U) {f : Γ(X, U)} (hf : X.basicOpen f ≤ V)
    [Nonempty (X.basicOpen f)] (s : Γ(E.obj, V)) :
    ∃ (n : ℕ) (m : Γ(E.obj, U)),
      E.obj.presheaf.map (homOfLE h).op m = X.presheaf.map (homOfLE h).op f ^ n • s := by
  have hres {A B : X.Opens} [Nonempty A] [Nonempty B] (hAB : B ≤ A) (a : Γ(X, A)) :
      (X.germToFunctionField B).hom (X.presheaf.map (homOfLE hAB).op a) =
        (X.germToFunctionField A).hom a :=
    X.presheaf.germ_res_apply (homOfLE hAB) _ _ a
  have := E.obj.isLocalizedModule_basicOpenRestrict U.property f
  obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    (E.obj.basicOpenRestrict f) (E.obj.presheaf.map (homOfLE hf).op s)
  have hm' : E.obj.presheaf.map (homOfLE (X.basicOpen_le f)).op m =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n) •
        E.obj.presheaf.map (homOfLE hf).op s := by
    rw [← E.obj.basicOpenRestrict_apply, ← E.obj.basicOpen_smul_def]
    exact hm.symm
  -- The two sections over `V` have the same generic value.
  refine ⟨n, m, sectionsToGenericFiber_injective E V ?_⟩
  rw [sectionsToGenericFiber_restrict,
    ← sectionsToGenericFiber_restrict E (homOfLE (X.basicOpen_le f)) m, hm', LinearMap.map_smulₛₗ,
    LinearMap.map_smulₛₗ, sectionsToGenericFiber_restrict, hres, ← map_pow, hres]

/-- The sections of `E` with generic value in `W` over an affine open `V ⊆ U` are spanned by the
restrictions of those over `U`. -/
private theorem genericSubmodule_eq_span {U V : X.affineOpens} (h : (V : X.Opens) ≤ U) :
    genericSubmodule E W V = Submodule.span Γ(X, V)
      (E.obj.presheaf.map (homOfLE h).op '' genericSubmodule E W U) := by
  rcases isEmpty_or_nonempty (V : X.Opens) with hV | hV
  · have : Subsingleton Γ(E.obj, V) := ⟨fun s t ↦ Scheme.Modules.section_ext_of_isEmpty s t⟩
    exact Subsingleton.elim _ _
  have hU : Nonempty (U : X.Opens) := ⟨⟨hV.some.val, h hV.some.property⟩⟩
  refine le_antisymm (fun s hs ↦ ?_) (Submodule.span_le.mpr ?_)
  · -- It suffices to extend multiples of `s` by powers of functions generating the unit ideal.
    let t : Set Γ(X, V) := {g | ∃ f : Γ(X, U), X.basicOpen f ≤ V ∧ Nonempty (X.basicOpen f) ∧
      X.presheaf.map (homOfLE h).op f = g}
    have ht : Ideal.span t = ⊤ := by
      refine V.property.self_le_iSup_basicOpen_iff.mp fun x hx ↦ ?_
      obtain ⟨f, hf, hxf⟩ := U.property.exists_basicOpen_le ⟨x, hx⟩ (h hx)
      refine Opens.mem_iSup.mpr ⟨⟨_, f, hf, ⟨⟨x, hxf⟩⟩, rfl⟩, ?_⟩
      rw [Scheme.basicOpen_res]
      exact ⟨hx, hxf⟩
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ t ht s ?_
    rintro ⟨_, f, hf, _, rfl⟩
    obtain ⟨n, m, hm⟩ := exists_restrict_eq_pow_smul E h hf s
    refine ⟨n, hm ▸ Submodule.subset_span ⟨m, ?_, rfl⟩⟩
    rw [SetLike.mem_coe, mem_genericSubmodule, ← sectionsToGenericFiber_restrict E (homOfLE h), hm,
      ← mem_genericSubmodule]
    exact Submodule.smul_mem _ _ hs
  · rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, mem_genericSubmodule] at hs ⊢
    rwa [sectionsToGenericFiber_restrict]

/-- **The saturated subsheaf with generic fiber `W`**: for a subspace `W` of the generic fiber of
`E`, the quasi-coherent subsheaf `E ∩ W` of the sections of `E` whose generic value lies in `W`. -/
def saturatedSubsheaf : E.obj.AffineSubmoduleData where
  submodule U := genericSubmodule E W U
  submodule_eq_span h := genericSubmodule_eq_span E W h

variable {E W} in
/-- Over a nonempty affine open, the sections of the saturated subsheaf are the sections of `E` with
generic value in `W`. -/
@[simp]
theorem mem_submodule_saturatedSubsheaf_iff {U : X.affineOpens} [Nonempty (U : X.Opens)]
    {s : Γ(E.obj, U)} :
    s ∈ (E.saturatedSubsheaf W).submodule U ↔ sectionsToGenericFiber E U s ∈ W :=
  mem_genericSubmodule E W

omit [IsIntegral X] in
/-- On an empty affine open all submodules of sections agree. -/
private theorem submodule_eq_of_isEmpty {M : X.Modules} (D D' : M.AffineSubmoduleData)
    (U : X.affineOpens) [IsEmpty (U : X.Opens)] : D.submodule U = D'.submodule U :=
  have : Subsingleton Γ(M, U) := ⟨fun s t ↦ Scheme.Modules.section_ext_of_isEmpty s t⟩
  Subsingleton.elim _ _

variable {E} in
/-- Saturated subsheaves are contained in one another exactly when their generic fibers are. -/
theorem submodule_saturatedSubsheaf_le_iff {A B : Submodule X.functionField
    ((genericFiber X).obj E).obj} :
    (∀ U, (E.saturatedSubsheaf A).submodule U ≤ (E.saturatedSubsheaf B).submodule U) ↔ A ≤ B := by
  refine ⟨fun h v hv ↦ ?_, fun h U ↦ ?_⟩
  · obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := ⊤) trivial
    have : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
    obtain ⟨c, hc, s, hs⟩ := exists_sectionsToGenericFiber_eq_smul E hU v
    have hsA : s ∈ (E.saturatedSubsheaf A).submodule ⟨U, hU⟩ :=
      mem_submodule_saturatedSubsheaf_iff.mpr (by rw [hs]; exact A.smul_mem _ hv)
    rw [← Submodule.smul_mem_iff _ hc, ← hs]
    exact mem_submodule_saturatedSubsheaf_iff.mp (h _ hsA)
  · rcases isEmpty_or_nonempty (U : X.Opens) with hE | hE
    · exact (submodule_eq_of_isEmpty _ _ U).le
    · exact fun s hs ↦ mem_submodule_saturatedSubsheaf_iff.mpr
        (h (mem_submodule_saturatedSubsheaf_iff.mp hs))

/-- A saturated subsheaf is determined by its generic fiber. -/
theorem saturatedSubsheaf_injective : Function.Injective E.saturatedSubsheaf := fun _ _ h ↦
  le_antisymm (submodule_saturatedSubsheaf_le_iff.mp fun U ↦ (congrArg (·.submodule U) h).le)
    (submodule_saturatedSubsheaf_le_iff.mp fun U ↦ (congrArg (·.submodule U) h).ge)

/-- The saturated subsheaf of the whole generic fiber is all of `E`. -/
@[simp]
theorem submodule_saturatedSubsheaf_top (U : X.affineOpens) :
    (E.saturatedSubsheaf ⊤).submodule U = ⊤ := by
  rcases isEmpty_or_nonempty (U : X.Opens) with hE | hE
  · have : Subsingleton Γ(E.obj, U) := ⟨fun s t ↦ Scheme.Modules.section_ext_of_isEmpty s t⟩
    exact Subsingleton.elim _ _
  · exact eq_top_iff.mpr fun s _ ↦ mem_submodule_saturatedSubsheaf_iff.mpr Submodule.mem_top

/-- The saturated subsheaf of the zero subspace is zero. -/
@[simp]
theorem submodule_saturatedSubsheaf_bot (U : X.affineOpens) :
    (E.saturatedSubsheaf ⊥).submodule U = ⊥ := by
  rcases isEmpty_or_nonempty (U : X.Opens) with hE | hE
  · have : Subsingleton Γ(E.obj, U) := ⟨fun s t ↦ Scheme.Modules.section_ext_of_isEmpty s t⟩
    exact Subsingleton.elim _ _
  · refine eq_bot_iff.mpr fun s hs ↦ sectionsToGenericFiber_injective E U ?_
    rw [(Submodule.mem_bot _).mp (mem_submodule_saturatedSubsheaf_iff.mp hs), map_zero]

/-- The intersection of two saturated subsheaves is the saturated subsheaf of the intersection of
their generic fibers. -/
theorem saturatedSubsheaf_inf (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    E.saturatedSubsheaf (A ⊓ B) = E.saturatedSubsheaf A ⊓ E.saturatedSubsheaf B := by
  refine Scheme.Modules.AffineSubmoduleData.ext (funext fun U ↦ ?_)
  rcases isEmpty_or_nonempty (U : X.Opens) with hE | hE
  · exact submodule_eq_of_isEmpty _ _ U
  · ext s
    simp only [Scheme.Modules.AffineSubmoduleData.submodule_inf, Submodule.mem_inf,
      mem_submodule_saturatedSubsheaf_iff]

/-- **Saturated subsheaves have torsion-free quotient.** -/
theorem isTorsionFree_quotient_saturatedSubsheaf (U : X.affineOpens) :
    Module.IsTorsionFree Γ(X, U) (Γ(E.obj, U) ⧸ (E.saturatedSubsheaf W).submodule U) := by
  rcases isEmpty_or_nonempty (U : X.Opens) with hE | hE
  · have : Subsingleton Γ(E.obj, U) := ⟨fun s t ↦ Scheme.Modules.section_ext_of_isEmpty s t⟩
    have : Subsingleton (Γ(E.obj, U) ⧸ (E.saturatedSubsheaf W).submodule U) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    infer_instance
  refine Submodule.isTorsionFree_quotient_iff.mpr fun a s ha hs ↦ ?_
  have ha' := (map_ne_zero_iff _ (X.germToFunctionField_injective (U : X.Opens))).mpr
    (isRegular_iff_ne_zero.mp ha)
  rw [mem_submodule_saturatedSubsheaf_iff, LinearMap.map_smulₛₗ] at hs
  exact mem_submodule_saturatedSubsheaf_iff.mpr ((Submodule.smul_mem_iff _ ha').mp hs)

/-- The generic values of the sections of a quasi-coherent subsheaf over two nonempty affine opens
span the same subspace of the generic fiber. -/
private theorem span_image_submodule_eq (D : E.obj.AffineSubmoduleData) (U V : X.affineOpens)
    [Nonempty (U : X.Opens)] [Nonempty (V : X.Opens)] :
    Submodule.span X.functionField (sectionsToGenericFiber E U '' D.submodule U) =
      Submodule.span X.functionField (sectionsToGenericFiber E V '' D.submodule V) := by
  -- It suffices to compare with a smaller affine open.
  have key {U V : X.affineOpens} [Nonempty (U : X.Opens)] [Nonempty (V : X.Opens)]
      (h : (V : X.Opens) ≤ U) :
      Submodule.span X.functionField (sectionsToGenericFiber E U '' D.submodule U) =
        Submodule.span X.functionField (sectionsToGenericFiber E V '' D.submodule V) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨s, hs, rfl⟩
      rw [← sectionsToGenericFiber_restrict E (homOfLE h)]
      exact Submodule.subset_span ⟨_, D.map_mem_submodule h hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, D.submodule_eq_span h] at hs
      induction hs using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨t, ht, rfl⟩ := hx
        rw [sectionsToGenericFiber_restrict]
        exact Submodule.subset_span ⟨t, ht, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a _ _ hx => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx
  obtain ⟨W, hW, hxW, hWUV⟩ := exists_isAffineOpen_mem_and_subset (x := genericPoint X)
    (U := (U : X.Opens) ⊓ V) ⟨Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩
  have : Nonempty W := ⟨⟨genericPoint X, hxW⟩⟩
  exact (key (V := ⟨W, hW⟩) (hWUV.trans inf_le_left)).trans
    (key (V := ⟨W, hW⟩) (hWUV.trans inf_le_right)).symm

variable {E} in
/-- **The saturated subsheaves of `E` are its subsheaves with torsion-free quotient.** A
quasi-coherent subsheaf of `E` has torsion-free quotient if and only if it consists of the sections
of `E` with generic value in some subspace of the generic fiber; the subspace is unique by
`saturatedSubsheaf_injective`. -/
theorem exists_saturatedSubsheaf_eq_iff {D : E.obj.AffineSubmoduleData} :
    (∃ W, E.saturatedSubsheaf W = D) ↔
      ∀ U : X.affineOpens, Module.IsTorsionFree Γ(X, U) (Γ(E.obj, U) ⧸ D.submodule U) := by
  refine ⟨by rintro ⟨W, rfl⟩; exact E.isTorsionFree_quotient_saturatedSubsheaf W, fun h ↦ ?_⟩
  obtain ⟨U₀, hU₀, hx₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := ⊤) trivial
  have : Nonempty U₀ := ⟨⟨genericPoint X, hx₀⟩⟩
  let V₀ : X.affineOpens := ⟨U₀, hU₀⟩
  refine ⟨Submodule.span X.functionField (sectionsToGenericFiber E U₀ '' D.submodule V₀),
    Scheme.Modules.AffineSubmoduleData.ext (funext fun U ↦ ?_)⟩
  rcases isEmpty_or_nonempty (U : X.Opens) with hE | hE
  · exact submodule_eq_of_isEmpty _ _ U
  ext s
  rw [mem_submodule_saturatedSubsheaf_iff, E.span_image_submodule_eq D V₀ U]
  refine ⟨fun hs ↦ ?_, fun hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩⟩
  obtain ⟨a, ha, t, ht, hts⟩ := exists_sectionsToGenericFiber_eq_smul_of_mem_span E U.property _ hs
  refine Submodule.isTorsionFree_quotient_iff.mp (h U) a s (isRegular_iff_ne_zero.mpr ha) ?_
  rwa [← sectionsToGenericFiber_injective E U (hts.trans
    ((sectionsToGenericFiber E U).map_smulₛₗ a s).symm)]

/-! ### Saturated subbundles on normal curves -/

section Curve

variable [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)

omit [IsIntegral X] [IsNormalScheme X] in
/-- The sections of a finite locally free sheaf over an affine open of a locally Noetherian scheme
form a Noetherian module. -/
private theorem isNoetherian_sections (U : X.affineOpens) :
    _root_.IsNoetherian Γ(X, U) Γ(E.obj, U) := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  have := (E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property U U.property).1
  infer_instance

include hX in
/-- **Saturated subsheaves on a normal curve are subbundles**: over every affine open they are
direct summands. -/
theorem isLocallySplit_saturatedSubsheaf : (E.saturatedSubsheaf W).IsLocallySplit := by
  refine (Scheme.Modules.AffineSubmoduleData.isLocallySplit_iff_isFiniteLocallyFree_quotient
    E.property).mpr (Scheme.Modules.isFiniteLocallyFree_of_isTorsionFree hX _ (fun U ↦ ?_)
      fun U ↦ ?_)
  · have := E.isNoetherian_sections U
    exact Module.Finite.equiv ((E.saturatedSubsheaf W).sectionsQuotientEquiv U).symm
  · have := E.isTorsionFree_quotient_saturatedSubsheaf W U
    exact ((E.saturatedSubsheaf W).sectionsQuotientEquiv U).injective.moduleIsTorsionFree _
      (map_smul _)

/-- The saturated subbundle of `E` with generic fiber `W`, on a normal curve: the subbundle of the
sections of `E` whose generic value lies in `W`. -/
@[expose]
def saturatedSubbundle : FiniteLocallyFreeSheaf X :=
  ⟨(E.saturatedSubsheaf W).sheaf, Scheme.Modules.AffineSubmoduleData.isFiniteLocallyFree_sheaf
    E.property (E.isLocallySplit_saturatedSubsheaf W hX)⟩

/-- The module underlying the saturated subbundle is the saturated subsheaf. -/
@[simp]
theorem saturatedSubbundle_obj :
    (E.saturatedSubbundle W hX).obj = (E.saturatedSubsheaf W).sheaf :=
  (rfl)

/-- The inclusion of a saturated subbundle into `E`. -/
def saturatedSubbundleι : E.saturatedSubbundle W hX ⟶ E :=
  ObjectProperty.homMk (E.saturatedSubsheaf W).ι

/-- The morphism of modules underlying the inclusion of a saturated subbundle is the inclusion of
the saturated subsheaf. -/
@[simp]
theorem saturatedSubbundleι_hom :
    (E.saturatedSubbundleι W hX).hom = (E.saturatedSubsheaf W).ι :=
  (rfl)

instance : Mono (E.saturatedSubbundleι W hX).hom :=
  inferInstanceAs (Mono (E.saturatedSubsheaf W).ι)

/-- The inclusion of a saturated subbundle is injective on sections over every open. -/
theorem saturatedSubbundleι_app_injective (U : X.Opens) :
    Function.Injective ((E.saturatedSubbundleι W hX).hom.app U) :=
  (E.saturatedSubsheaf W).ι_app_injective U

/-- **The generic fiber of a saturated subbundle**: the inclusion of the saturated subbundle of `W`
identifies its generic fiber with `W`. -/
theorem range_genericFiber_map_saturatedSubbundleι :
    LinearMap.range ((genericFiber X).map (E.saturatedSubbundleι W hX)).hom.hom = W := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
  -- Generic values of sections over `U` of the subbundle and of `E` are compatible.
  have hι (t : Γ((E.saturatedSubsheaf W).sheaf, U)) :
      ((genericFiber X).map (E.saturatedSubbundleι W hX)).hom
        (sectionsToGenericFiber (E.saturatedSubbundle W hX) U t) =
      sectionsToGenericFiber E U ((E.saturatedSubsheaf W).ι.app U t) :=
    (sectionsToGenericFiber_naturality (E.saturatedSubbundleι W hX) U t).symm
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨c, hc, t, ht⟩ := exists_sectionsToGenericFiber_eq_smul (E.saturatedSubbundle W hX) hU v
    rw [← Submodule.smul_mem_iff _ hc, ← map_smul, ← ht]
    exact (hι t).symm ▸ mem_submodule_saturatedSubsheaf_iff.mp
      ((E.saturatedSubsheaf W).ι_app_mem_submodule ⟨U, hU⟩ t)
  · obtain ⟨c, hc, s, hs⟩ := exists_sectionsToGenericFiber_eq_smul E hU v
    have hsW : s ∈ (E.saturatedSubsheaf W).submodule ⟨U, hU⟩ :=
      mem_submodule_saturatedSubsheaf_iff.mpr (by rw [hs]; exact W.smul_mem _ hv)
    have hsW' : s ∈ (E.saturatedSubsheaf W).sections U :=
      ((E.saturatedSubsheaf W).sections_eq ⟨U, hU⟩).ge hsW
    rw [← Submodule.smul_mem_iff _ hc, ← hs, ← (E.saturatedSubsheaf W).ι_app_sectionMk s hsW']
    exact ⟨_, hι _⟩

/-- **Sections of a saturated subbundle.** Over a nonempty open, the sections of `E` coming from the
saturated subbundle of `W` are those with generic value in `W`. -/
theorem exists_saturatedSubbundleι_app_eq_iff {U : X.Opens} [Nonempty U] {s : Γ(E.obj, U)} :
    (∃ t, (E.saturatedSubbundleι W hX).hom.app U t = s) ↔ sectionsToGenericFiber E U s ∈ W := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [sectionsToGenericFiber_naturality]
    exact (E.range_genericFiber_map_saturatedSubbundleι W hX).le ⟨_, rfl⟩
  · intro hs
    have hmem : s ∈ (E.saturatedSubsheaf W).sections U :=
      (E.saturatedSubsheaf W).mem_sections_iff.mpr fun V hV ↦ by
        rcases isEmpty_or_nonempty (V : X.Opens) with hE | hE
        · rw [Scheme.Modules.section_ext_of_isEmpty (E.obj.presheaf.map (homOfLE hV).op s) 0]
          exact zero_mem _
        · rwa [mem_submodule_saturatedSubsheaf_iff, sectionsToGenericFiber_restrict]
    exact ⟨(E.saturatedSubsheaf W).sectionMk s hmem, (E.saturatedSubsheaf W).ι_app_sectionMk s hmem⟩

/-- The rank of a saturated subbundle is the dimension of its generic fiber. -/
@[simp]
theorem rank_saturatedSubbundle (x : X) :
    (E.saturatedSubbundle W hX).rank x = Module.finrank X.functionField W := by
  rw [(E.saturatedSubbundle W hX).rank.apply_eq_of_preconnectedSpace x (genericPoint X),
    ← finrank_genericFiber, ← LinearMap.finrank_range_of_inj
      (genericFiber_map_injective (E.saturatedSubbundleι W hX)),
    range_genericFiber_map_saturatedSubbundleι]

end Curve

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
