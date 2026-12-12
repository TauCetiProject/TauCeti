/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.DepthAtPoint
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Closed
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
public import TauCeti.RingTheory.Depth.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.CategoryTheory.Monoidal.Closed.Kernels

/-!
# Coherence, stalks, and depth of internal Hom on locally Noetherian schemes

On a locally Noetherian scheme `X`, the internal Hom `𝓗om(M, N)` between coherent `𝒪_X`-modules
is finitely presented (`AlgebraicGeometry.Scheme.Modules.isFinitePresentation_ihom`). For any
finitely presented `M`, the stalk of the dual `𝓗om(M, 𝒪_X)` at `x` is canonically linearly
equivalent to `Module.Dual 𝒪_{X,x} M_x` (`AlgebraicGeometry.Scheme.Modules.dualStalkLinearEquiv`).

Consequently, a depth bound `n ≤ 2` on `N_x` (or on `𝒪_{X,x}` for the dual) passes to
`𝓗om(M, N)_x` (`AlgebraicGeometry.Scheme.Modules.le_stalkDepth_ihom` and
`AlgebraicGeometry.Scheme.Modules.le_stalkDepth_dual`; Stacks, Lemma 15.24.10 (0AV5)).

## References

* [Stacks Project, Lemma 15.24.10](https://stacks.math.columbia.edu/tag/0AV5)
* [Stacks Project, Lemma 17.22.4](https://stacks.math.columbia.edu/tag/01CP)
* [Stacks Project, Lemma 31.13.11](https://stacks.math.columbia.edu/tag/0EBI)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

private theorem isFinitePresentation_ihom_free (I : Type u) [Finite I] (N : X.Modules)
    [N.IsQuasicoherent] [N.IsFiniteType] :
    ((ihom (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules)).obj N).IsQuasicoherent ∧
    ((ihom (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules)).obj N).IsFiniteType := by
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  have : F.IsQuasicoherent := inferInstance; have : F.IsFiniteType := inferInstance
  let e : (ihom F).obj N ≅ F ⊗ N := TauCeti.SheafOfModules.ihomFreeIso (R := X.sheaf) I N
  have hq : (F ⊗ N).IsQuasicoherent := inferInstance
  have hf : (F ⊗ N).IsFiniteType := inferInstance
  exact ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm hq,
    SheafOfModules.IsFiniteType.of_iso e.symm (M := F ⊗ N)⟩

private theorem isFinitePresentation_ihom_of_presentation [IsLocallyNoetherian X]
    (M N : _root_.SheafOfModules.{u} X.ringCatSheaf) (P : M.Presentation) [P.IsFinite]
    [N.IsQuasicoherent] [N.IsFiniteType] :
    letI : MonoidalCategory (_root_.SheafOfModules.{u} X.ringCatSheaf) := instMonoidalCategory X
    letI : MonoidalClosed (_root_.SheafOfModules.{u} X.ringCatSheaf) := instMonoidalClosed X
    ((ihom M).obj N).IsFinitePresentation := by
  let : Preadditive (_root_.SheafOfModules.{u} X.ringCatSheaf) :=
    inferInstanceAs (Preadditive X.Modules)
  let : MonoidalCategory (_root_.SheafOfModules.{u} X.ringCatSheaf) := instMonoidalCategory X
  let : BraidedCategory (_root_.SheafOfModules.{u} X.ringCatSheaf) :=
    (TauCeti.SheafOfModules.symmetricCategory X.sheaf).toBraidedCategory
  let : MonoidalClosed (_root_.SheafOfModules.{u} X.ringCatSheaf) := instMonoidalClosed X
  let f := P.relations.π ≫ kernel.ι P.generators.π
  have : P.generators.IsFiniteType := SheafOfModules.Presentation.IsFinite.isFiniteType_generators
  have : P.relations.IsFiniteType := SheafOfModules.Presentation.IsFinite.isFiniteType_relations
  have : Finite P.generators.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  have : Finite P.relations.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  obtain ⟨h1, h2⟩ := isFinitePresentation_ihom_free P.generators.I N
  obtain ⟨h3, _⟩ := isFinitePresentation_ihom_free P.relations.I N
  have e := TauCeti.ihomIsoKernelOfIsColimit f P.generators.π
    (by dsimp only [f]; rw [Category.assoc, kernel.condition, Limits.comp_zero]) P.isColimit N
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e.symm
    (@isFinitePresentation_kernel X _ _ _ ((pre f).app N) h1 h2 h3)

/-- On a locally Noetherian scheme, internal Hom between coherent `𝒪_X`-modules is finitely
presented. -/
instance isFinitePresentation_ihom [IsLocallyNoetherian X] (M N : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsQuasicoherent] [N.IsFiniteType] :
    ((ihom M).obj N).IsFinitePresentation := by
  refine isFinitePresentation_of_isFinitePresentation_restrict ((ihom M).obj N)
    (fun U : X.affineOpens ↦ U.val) (iSup_affineOpens_eq_top X) fun U ↦ ?_
  have : IsAffine U.val.toScheme := U.property
  have : (M.restrict U.val.ι).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (M.restrict U.val.ι)).isFinitePresentation
  obtain ⟨P, _⟩ := (M.restrict U.val.ι).exists_isFinite_presentation_of_isAffine
  have hfp : ((ihom (M.restrict U.val.ι)).obj (N.restrict U.val.ι)).IsFinitePresentation :=
    isFinitePresentation_ihom_of_presentation (M.restrict U.val.ι) (N.restrict U.val.ι) P
  exact (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso
    (asIso (((restrictFunctor U.val.ι).ihomComparison M).app N)).symm hfp

/-- On a locally Noetherian scheme, internal Hom between coherent `𝒪_X`-modules is
quasi-coherent. -/
instance isQuasicoherent_ihom_of_isLocallyNoetherian [IsLocallyNoetherian X] (M N : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsQuasicoherent] [N.IsFiniteType] :
    ((ihom M).obj N).IsQuasicoherent :=
  SheafOfModules.instIsQuasicoherentOfIsFinitePresentation ((ihom M).obj N)

/-- On a locally Noetherian scheme, internal Hom between coherent `𝒪_X`-modules is of finite
type. -/
instance isFiniteType_ihom_of_isLocallyNoetherian [IsLocallyNoetherian X] (M N : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsQuasicoherent] [N.IsFiniteType] :
    ((ihom M).obj N).IsFiniteType :=
  SheafOfModules.instIsFiniteTypeOfIsFinitePresentation ((ihom M).obj N)

/-- For a finitely presented `𝒪_X`-module `M`, the stalk of `𝓗om(M, N)` at `x` is canonically
linearly equivalent to `M_x →ₗ[𝒪_{X,x}] N_x`. -/
def ihomStalkLinearEquiv (M N : X.Modules) [M.IsFinitePresentation] (x : X) :
    ((ihom M).obj N).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x) :=
  SheafOfModules.ihomStalkEquiv (X := X.toTopCat) (R := X.sheaf) M N x

/-- Evaluating `ihomStalkLinearEquiv` on a germ `s` of `𝓗om(M, N)` and a germ `m` of `M`
over a common open `U` yields the germ of `s(m)` in `N_x`. -/
@[simp]
theorem ihomStalkLinearEquiv_germ_apply (M N : X.Modules) [M.IsFinitePresentation] (x : X)
    (U : X.Opens) (hx : x ∈ U) (s : Γ((ihom M).obj N, U)) (m : Γ(M, U)) :
    ihomStalkLinearEquiv M N x (((ihom M).obj N).presheaf.germ U x hx s)
        (M.presheaf.germ U x hx m) =
      N.presheaf.germ U x hx (((M.ihomObjEquiv N U s).val.app (op (Over.mk (𝟙 U)))) m) :=
  (congrArg (fun φ ↦ φ (M.presheaf.germ U x hx m))
    (SheafOfModules.ihomStalkEquiv_apply (X := X.toTopCat) (R := X.sheaf) M N x _)).trans
    (SheafOfModules.ihomStalkComparison_germ_apply (X := X.toTopCat) (R := X.sheaf) M N
      x U hx s U (𝟙 U) hx m)

/-- For a finitely presented `𝒪_X`-module `M`, the stalk of its dual `𝓗om(M, 𝒪_X)` at `x` is
canonically linearly equivalent to `Module.Dual 𝒪_{X,x} M_x`. -/
def dualStalkLinearEquiv (M : X.Modules) [M.IsFinitePresentation] (x : X) :
    ((ihom M).obj (𝟙_ X.Modules)).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      Module.Dual (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  letI := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  (ihomStalkLinearEquiv M (𝟙_ X.Modules) x).trans
    (LinearEquiv.congrRight (unitStalkLinearEquiv x).symm)

/-- Evaluating `dualStalkLinearEquiv` on a germ `s` of `𝓗om(M, 𝒪_X)` and a germ `m` of `M`
over a common open `U` yields the germ of `s(m)` in `𝒪_{X,x}`. -/
@[simp]
theorem dualStalkLinearEquiv_germ_apply (M : X.Modules) [M.IsFinitePresentation] (x : X)
    (U : X.Opens) (hx : x ∈ U) (s : Γ((ihom M).obj (𝟙_ X.Modules), U)) (m : Γ(M, U)) :
    dualStalkLinearEquiv M x (((ihom M).obj (𝟙_ X.Modules)).presheaf.germ U x hx s)
        (M.presheaf.germ U x hx m) =
      X.presheaf.germ U x hx
        (((M.ihomObjEquiv (𝟙_ X.Modules) U s).val.app (op (Over.mk (𝟙 U)))) m) := by
  let := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  -- Rewrite the dual of the unit stalk in terms of `unitStalkLinearEquiv`.
  change (unitStalkLinearEquiv x).symm
      (ihomStalkLinearEquiv M (𝟙_ X.Modules) x
        (((ihom M).obj (𝟙_ X.Modules)).presheaf.germ U x hx s) (M.presheaf.germ U x hx m)) = _
  rw [ihomStalkLinearEquiv_germ_apply]
  exact unitStalkLinearEquiv_symm_germ x U hx _

/-- Every stalk of a quasi-coherent finite-type `𝒪_X`-module is finite over `𝒪_{X,x}`. -/
theorem finite_stalk (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (x : X) :
    Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have := M.finite_sections_of_isAffineOpen U hU; let x' : U := ⟨x, hxU⟩
  let := X.presheaf.algebra_section_stalk x'; let := M.moduleSectionStalk x'
  let := M.isScalarTower_sectionStalk x'; have := hU.isLocalization_stalk x'
  have := M.isLocalizedModule_germₗ x' hU
  exact Module.Finite.of_isLocalizedModule (hU.primeIdealOf x').asIdeal.primeCompl (M.germₗ x')

/-- On a locally Noetherian scheme, a depth bound `n ≤ 2` on the stalk `N_x` of a coherent module
passes to `𝓗om(M, N)_x` for any coherent module `M`. -/
theorem le_stalkDepth_ihom [IsLocallyNoetherian X] (M N : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsQuasicoherent] [N.IsFiniteType]
    (x : X) {n : ℕ} (hn : n ≤ 2) (hdepth : (n : ℕ∞) ≤ N.stalkDepth x) :
    (n : ℕ∞) ≤ ((ihom M).obj N).stalkDepth x := by
  have := (isPseudoCoherent_of_isLocallyNoetherian M).isFinitePresentation
  have := finite_stalk M x; have := finite_stalk N x
  rw [stalkDepth_def, IsLocalRing.depth_eq_of_linearEquiv (ihomStalkLinearEquiv M N x)]
  rw [stalkDepth_def] at hdepth
  exact IsLocalRing.depth_hom_ge hn hdepth

/-- On a locally Noetherian scheme, a depth bound `n ≤ 2` on the local ring `𝒪_{X,x}` passes
to the stalk `𝓗om(M, 𝒪_X)_x` of the dual of any coherent module `M`. -/
theorem le_stalkDepth_dual [IsLocallyNoetherian X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (x : X) {n : ℕ} (hn : n ≤ 2)
    (hdepth : (n : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    (n : ℕ∞) ≤ ((ihom M).obj (𝟙_ X.Modules)).stalkDepth x :=
  le_stalkDepth_ihom M (𝟙_ X.Modules) x hn <| by
    -- Identify the tensor unit `𝟙_ X.Modules` with `SheafOfModules.unit X.ringCatSheaf`.
    change (n : ℕ∞) ≤ stalkDepth (SheafOfModules.unit X.ringCatSheaf) x
    simpa only [stalkDepth_unit] using hdepth

end

end AlgebraicGeometry.Scheme.Modules
