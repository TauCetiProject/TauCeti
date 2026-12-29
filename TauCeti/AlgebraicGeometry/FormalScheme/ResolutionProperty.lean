/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Coherent.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Dimension
public import TauCeti.AlgebraicGeometry.LineBundle.Ample

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalBasis
import TauCeti.Algebra.Homology.HomologicalComplex.Replacement
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# The resolution property of a formal scheme

A formal scheme `X` has the resolution property if every coherent `𝒪_X`-module, that is, every
module of finite presentation, is a quotient of a finite locally free one
(`TauCeti.FormalScheme.HasResolutionProperty`). An ordinary scheme with an ample line bundle has it.

On a regular formal scheme of finite dimension with coherent structure sheaf and the resolution
property, every bounded complex of coherent modules receives a quasi-isomorphism from a bounded
complex of finite locally free ones. Indeed, a coherent module is finite locally free exactly when
its stalks are projective. By regularity, the stalks of a coherent module have projective dimension
at most `dim X`, and this bound drops by one when the module is replaced by the kernel of a
surjection from a finite locally free module. So after `dim X` steps the kernels are themselves
finite locally free.

## Main definitions

* `TauCeti.FormalScheme.HasResolutionProperty`: the resolution property.

## Main results

* `TauCeti.FormalScheme.isFiniteLocallyFree_iff_forall_hasProjectiveDimensionLT_stalk`: finite
  local freeness in terms of the projective dimension of the stalks.
* `TauCeti.FormalScheme.exists_quasiIso_of_isFinitePresentation`: finite locally free resolutions of
  bounded complexes of coherent modules.
* `AlgebraicGeometry.Scheme.hasResolutionProperty_toFormalScheme_of_isAmple`: a scheme with an ample
  line bundle, for instance an affine scheme, has the resolution property.

## References

* The Stacks Project, *Derived Categories of Schemes*, Section 0F85 (the resolution property).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercises III.6.8 and III.6.9.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti.FormalScheme

/-- A formal scheme `X` has the **resolution property** if every coherent `𝒪_X`-module is a quotient
of a finite locally free one. -/
class HasResolutionProperty (X : FormalScheme.{u}) : Prop where
  /-- Every coherent module is a quotient of a finite locally free one. -/
  exists_epi (F : X.Modules) [F.IsFinitePresentation] : ∃ (E : X.Modules) (p : E ⟶ F),
    SheafOfModules.isFiniteLocallyFree X.ringCatSheaf E ∧ Epi p

variable {X : FormalScheme.{u}}

/-! ### Local freeness and projective dimension of stalks -/

/-- A coherent module on a formal scheme is finite locally free if and only if each of its stalks is
a projective module, that is, has projective dimension `< 1`. -/
theorem isFiniteLocallyFree_iff_forall_hasProjectiveDimensionLT_stalk {F : X.Modules} :
    SheafOfModules.isFiniteLocallyFree X.ringCatSheaf F ↔ F.IsFinitePresentation ∧
      ∀ x : X, HasProjectiveDimensionLT ((Modules.stalkFunctor X x).obj F) 1 := by
  refine (SheafOfModules.isFiniteLocallyFree_iff_forall_free_stalk (R := X.sheaf) F).trans
    (and_congr_right fun hF ↦ forall_congr' fun x ↦ ?_)
  rw [← projective_iff_hasProjectiveDimensionLT_one, ← IsProjective.iff_projective]
  have key {A N : Type u} [CommRing A] [IsLocalRing A] [AddCommGroup N] [Module A N]
      [Module.Finite A N] : Module.Free A N ↔ Module.Projective A N :=
    ⟨fun _ ↦ .of_free, fun _ ↦ Module.free_of_flat_of_isLocalRing⟩
  -- the stalk of `F` as a value of `stalkFunctor` is by definition the stalk of its presheaf
  have : Module.Finite (X.presheaf.stalk x) ((Modules.stalkFunctor X x).obj F) :=
    SheafOfModules.finite_stalk_of_isFiniteType (R := X.sheaf) F x
  exact key (A := X.presheaf.stalk x) (N := (Modules.stalkFunctor X x).obj F)

variable (X) in
/-- The coherent modules all of whose stalks have projective dimension at most `n`. -/
private def stalkwiseProjectiveDimensionLE (n : ℕ) : ObjectProperty X.Modules := fun F ↦
  F.IsFinitePresentation ∧
    ∀ x : X, HasProjectiveDimensionLT ((Modules.stalkFunctor X x).obj F) (n + 1)

/-- The kernel of a surjection between coherent modules, from one whose stalks have projective
dimension at most `n` to one whose stalks have projective dimension at most `n + 1`, has stalks of
projective dimension at most `n`. -/
private lemma stalkwiseProjectiveDimensionLE_X₁ [X.sheaf.IsCoherentRing]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) {n : ℕ}
    (h₂ : stalkwiseProjectiveDimensionLE X n S.X₂)
    (h₃ : stalkwiseProjectiveDimensionLE X (n + 1) S.X₃) :
    stalkwiseProjectiveDimensionLE X n S.X₁ := by
  refine ⟨(SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_isLimit_kernelFork
    hS.fIsKernel h₂.1 h₃.1, fun x ↦ ?_⟩
  have := hS.mono_f
  have := hS.epi_g
  have hSx : (S.map (Modules.stalkFunctor X x)).ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
        (SheafOfModules.exact_stalkMapCommRing_of_exact (R := X.sheaf) hS.exact x)
      mono_f := (ModuleCat.mono_iff_injective _).mpr
        ((SheafOfModules.mono_iff_forall_injective_stalkMapCommRing (R := X.sheaf) S.f).mp ‹_› x)
      epi_g := (ModuleCat.epi_iff_surjective _).mpr
        (SheafOfModules.stalkMapCommRing_surjective_of_epi (R := X.sheaf) S.g x) }
  exact hSx.hasProjectiveDimensionLT_X₁ (n + 1) (h₂.2 x) (h₃.2 x)

/-- **Finite locally free resolutions of bounded complexes.** Let `X` be a regular formal scheme of
finite dimension with coherent structure sheaf, for instance a locally noetherian one, and with the
resolution property. Every bounded complex of coherent modules receives a quasi-isomorphism from a
bounded complex of finite locally free modules. -/
theorem exists_quasiIso_of_isFinitePresentation [X.sheaf.IsCoherentRing] [X.IsRegular]
    [X.HasResolutionProperty] (hX : X.dim < ⊤) {K : CochainComplex X.Modules ℤ}
    (hb : CochainComplex.bounded X.Modules K) (hK : ∀ i, (K.X i).IsFinitePresentation) :
    ∃ (E : CochainComplex X.Modules ℤ) (f : E ⟶ K), CochainComplex.bounded X.Modules E ∧
      (∀ i, SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (E.X i)) ∧ QuasiIso f := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, X.dim ≤ d :=
    (not_forall.mp (mt ENat.WithBot.eq_top_iff_forall_ge.mpr hX.ne)).imp fun _ h ↦ (not_le.mp h).le
  let D := stalkwiseProjectiveDimensionLE X
  have hD : D 0 = SheafOfModules.isFiniteLocallyFree X.ringCatSheaf := by
    ext F
    exact isFiniteLocallyFree_iff_forall_hasProjectiveDimensionLT_stalk.symm
  have : (D 0).IsClosedUnderIsomorphisms := hD ▸ inferInstance
  have : (D 0).IsClosedUnderBinaryProducts := hD ▸ inferInstance
  have : (D 0).ContainsZero := hD ▸ inferInstance
  have hcover (n : ℕ) (F : X.Modules) (hF : D (n + 1) F) : ∃ G p, D 0 G ∧ Epi (p : G ⟶ F) := by
    have := hF.1
    rw [hD]
    exact HasResolutionProperty.exists_epi F
  obtain ⟨E, f, hE, hf, hfin⟩ := K.exists_quasiIso_of_syzygies (fun i ↦ ⟨i + 1, rfl⟩)
    (fun j ↦ ⟨j - 1, by simp⟩) D hcover
    (fun n S hS h₂ h₃ ↦ stalkwiseProjectiveDimensionLE_X₁ hS
      ⟨h₂.1, fun x ↦ have := h₂.2 x; hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by lia)⟩ h₃) d
    fun i ↦ ⟨hK i, fun x ↦
      IsRegularLocalRing.hasProjectiveDimensionLE ((ringKrullDim_stalk_le_dim x).trans hd) _⟩
  refine ⟨E, f, (CochainComplex.bounded_iff_exists_finset_isZero_X _ E).mpr ?_,
    fun i ↦ hD.le _ (hE i), hf⟩
  obtain ⟨s, hs⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X _ K).mp hb
  have hE' := hfin (s.finite_toSet.subset fun i hi ↦ by_contra fun h ↦ hi (hs i h))
  exact ⟨hE'.toFinset, fun i hi ↦ by simpa using hi⟩

end TauCeti.FormalScheme

open TauCeti.AlgebraicGeometry in
/-- A scheme with an ample line bundle, for instance a quasi-projective scheme over a field, has the
resolution property as a formal scheme: a coherent module is a quotient of a finite direct sum of
copies of a negative power of the ample line bundle. -/
theorem AlgebraicGeometry.Scheme.hasResolutionProperty_toFormalScheme_of_isAmple {S : Scheme.{u}}
    {L : InvertibleSheaf S} (hL : (LineBundleClass.mk L).IsAmple) :
    S.toFormalScheme.HasResolutionProperty where
  exists_epi F hF := by
    let F' : S.Modules := S.toFormalSchemeModulesEquiv.functor.obj F
    -- `S.toFormalScheme.Modules` is by definition `S.Modules`, and the equivalence is the identity
    have : F'.IsFinitePresentation := hF
    obtain ⟨n, m, p, hp⟩ :=
      (F'.eventually_exists_epi_biproduct_tensorPow_dual_of_isAmple L hL).exists
    let E : Fin m → S.Modules := fun _ ↦ (TauCeti.tensorPow L n).dual.obj
    have hE : Scheme.Modules.isFiniteLocallyFree S (⨁ E) :=
      ObjectProperty.prop_of_isLimit _ (biproduct.isLimit E) fun _ ↦
        Scheme.isInvertible_le_isFiniteLocallyFree S _ (TauCeti.tensorPow L n).dual.property
    -- for the same reason, `p`, `hE` and `hp` are statements about modules on `S.toFormalScheme`
    exact ⟨S.toFormalSchemeModulesEquiv.inverse.obj (⨁ E), p, hE, hp⟩

/-- An affine scheme has the resolution property as a formal scheme: every line bundle on it is
ample. -/
instance AlgebraicGeometry.Scheme.hasResolutionProperty_toFormalScheme_of_isAffine
    {S : Scheme.{u}} [IsAffine S] : S.toFormalScheme.HasResolutionProperty :=
  Scheme.hasResolutionProperty_toFormalScheme_of_isAmple
    (L := 𝟙_ (TauCeti.AlgebraicGeometry.InvertibleSheaf S))
    (TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_of_isAffine _)
