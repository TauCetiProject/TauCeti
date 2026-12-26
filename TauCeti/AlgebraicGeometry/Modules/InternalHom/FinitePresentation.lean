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
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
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
equivalent to `Module.Dual 𝒪_{X,x} M_x` (`AlgebraicGeometry.Scheme.Modules.dualStalkLinearEquiv`),
and under these equivalences the stalk of the dual `φ^∨ : 𝓗om(N, 𝒪_X) ⟶ 𝓗om(M, 𝒪_X)` of a
morphism `φ : M ⟶ N` is the transpose of the stalk of `φ`
(`AlgebraicGeometry.Scheme.Modules.dualStalkLinearEquiv_comp_stalkₗ_pre`, pointwise
`AlgebraicGeometry.Scheme.Modules.dualStalkLinearEquiv_stalkₗ_pre_apply`). More generally, the stalk
of `𝓗om(φ, P) : 𝓗om(N, P) ⟶ 𝓗om(M, P)` is composition with the stalk of `φ`
(`AlgebraicGeometry.Scheme.Modules.ihomStalkEquiv_stalkₗ_pre_apply`), so it is surjective when the
stalk of `φ` has a retraction (`AlgebraicGeometry.Scheme.Modules.stalkₗ_pre_app_surjective`).

Consequently, a depth bound `n ≤ 2` on `N_x` (or on `𝒪_{X,x}` for the dual) passes to
`𝓗om(M, N)_x` (`AlgebraicGeometry.Scheme.Modules.le_stalkDepth_ihom` and
`AlgebraicGeometry.Scheme.Modules.le_stalkDepth_dual`; Stacks, Lemma 15.24.10 (0AV5)).

## References

* [Stacks Project, Lemma 15.24.10](https://stacks.math.columbia.edu/tag/0AV5)
* [Stacks Project, Lemma 17.22.4](https://stacks.math.columbia.edu/tag/01CP)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

-- Presentation maps and ihomFreeIso live in SheafOfModules. Use the instances underlying
-- X.Modules here so kernel composition and internal Hom use the same category throughout.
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
  let G : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) P.generators.I
  let R : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) P.relations.I
  have : ((ihom G).obj N).IsQuasicoherent :=
    isQuasicoherent_ihom_of_isLocallyFree (X := X) G N
  have : ((ihom R).obj N).IsQuasicoherent :=
    isQuasicoherent_ihom_of_isLocallyFree (X := X) R N
  have eG : (ihom G).obj N ≅ G ⊗ N :=
    TauCeti.SheafOfModules.ihomFreeIso (R := X.sheaf) P.generators.I N
  have : ((ihom G).obj N).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso eG.symm (M := G ⊗ N)
  have e := TauCeti.ihomIsoKernelOfIsColimit f P.generators.π
    (by dsimp only [f]; rw [Category.assoc, kernel.condition, Limits.comp_zero]) P.isColimit N
  let g : (ihom G).obj N ⟶ (ihom R).obj N := (pre f).app N
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e.symm
    (isFinitePresentation_kernel g)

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

/-- The stalk of the internal Hom identifies with linear maps between the stalks. -/
def ihomStalkLinearEquiv (M N : X.Modules) [M.IsFinitePresentation] (x : X) :
    ((ihom M).obj N).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x) :=
  SheafOfModules.ihomStalkEquiv (X := X.toTopCat) (R := X.sheaf) M N x

/-- Evaluation of germs over a common open agrees with the germ of evaluation. -/
@[simp] theorem ihomStalkLinearEquiv_germ_apply (M N : X.Modules) [M.IsFinitePresentation]
    (x : X) (U : X.Opens) (hx : x ∈ U)
    (s : Γ((ihom M).obj N, U)) (m : Γ(M, U)) :
    ihomStalkLinearEquiv M N x (((ihom M).obj N).presheaf.germ U x hx s)
        (M.presheaf.germ U x hx m) =
      N.presheaf.germ U x hx
        (((M.ihomObjEquiv N U s).val.app (op (Over.mk (𝟙 U)))) m) := by
  -- Scheme-module stalks and germs are those of the underlying sheaves over X.sheaf.
  unfold ihomStalkLinearEquiv
  refine (congrArg (· (M.presheaf.germ U x hx m))
    (SheafOfModules.ihomStalkEquiv_apply (X := X.toTopCat) (R := X.sheaf)
      M N x (((ihom M).obj N).presheaf.germ U x hx s))).trans ?_
  exact SheafOfModules.ihomStalkComparison_germ_apply (X := X.toTopCat) (R := X.sheaf)
    M N x U hx s U (𝟙 U) hx m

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
  have h := ihomStalkLinearEquiv_germ_apply M (𝟙_ X.Modules) x U hx s m
  exact (congrArg (unitStalkLinearEquiv x).symm h).trans (unitStalkLinearEquiv_symm_germ x U hx _)

/-- **The stalk of a restriction map is composition with the stalk.** For a morphism `φ : M ⟶ N` of
finitely presented `𝒪_X`-modules and an `𝒪_X`-module `P`, let `s` be a germ at `x` of `𝓗om(N, P)`,
seen as a linear map `N_x → P_x`. The stalk of `𝓗om(φ, P) : 𝓗om(N, P) ⟶ 𝓗om(M, P)` sends `s` to
`s ∘ φ_x`. -/
theorem ihomStalkEquiv_stalkₗ_pre_apply {M N : X.Modules} [M.IsFinitePresentation]
    [N.IsFinitePresentation] (φ : M ⟶ N) (P : X.Modules) (x : X)
    (s : ((ihom N).obj P).presheaf.stalk x) (m : M.presheaf.stalk x) :
    SheafOfModules.ihomStalkEquiv (X := X.toTopCat) (R := X.sheaf) M P x
        (((pre φ).app P).stalkₗ x s) m =
      SheafOfModules.ihomStalkEquiv (X := X.toTopCat) (R := X.sheaf) N P x s (φ.stalkₗ x m) := by
  -- Both sides evaluate the stalk comparison of internal Hom, which is contravariant in the
  -- source (`SheafOfModules.ihomStalkComparison_pre`).
  refine (congrArg (· m) (SheafOfModules.ihomStalkEquiv_apply (X := X.toTopCat) (R := X.sheaf)
    M P x _)).trans (.trans ?_ (congrArg (· (φ.stalkₗ x m)) (SheafOfModules.ihomStalkEquiv_apply
      (X := X.toTopCat) (R := X.sheaf) N P x s)).symm)
  rw [Hom.coe_stalkₗ, Hom.coe_stalkₗ]
  exact SheafOfModules.ihomStalkComparison_pre (X := X.toTopCat) (R := X.sheaf) N P x φ s m

/-- **The stalk of a dual morphism is the transpose of the stalk**, pointwise. For a morphism
`φ : M ⟶ N` of finitely presented `𝒪_X`-modules, evaluating under `dualStalkLinearEquiv` the stalk
at `x` of its dual `φ^∨ : 𝓗om(N, 𝒪_X) ⟶ 𝓗om(M, 𝒪_X)` at a germ `s` on `m ∈ M_x` is evaluating
`s` on `φ_x m`. -/
@[simp]
theorem dualStalkLinearEquiv_stalkₗ_pre_apply {M N : X.Modules} [M.IsFinitePresentation]
    [N.IsFinitePresentation] (φ : M ⟶ N) (x : X)
    (s : ((ihom N).obj (𝟙_ X.Modules)).presheaf.stalk x) (m : M.presheaf.stalk x) :
    dualStalkLinearEquiv M x (((pre φ).app (𝟙_ X.Modules)).stalkₗ x s) m =
      dualStalkLinearEquiv N x s (φ.stalkₗ x m) := by
  exact congrArg (unitStalkLinearEquiv x).symm
    (ihomStalkEquiv_stalkₗ_pre_apply φ (𝟙_ X.Modules) x s m)

/-- **The stalk of a dual morphism is the transpose of the stalk.** For a morphism `φ : M ⟶ N` of
finitely presented `𝒪_X`-modules, the stalk at `x` of its dual
`φ^∨ : 𝓗om(N, 𝒪_X) ⟶ 𝓗om(M, 𝒪_X)` corresponds under `dualStalkLinearEquiv` to the transpose
`(φ_x)^* : N_x^* → M_x^*` of the stalk map of `φ`. -/
theorem dualStalkLinearEquiv_comp_stalkₗ_pre {M N : X.Modules} [M.IsFinitePresentation]
    [N.IsFinitePresentation] (φ : M ⟶ N) (x : X) :
    (dualStalkLinearEquiv M x).toLinearMap ∘ₗ ((pre φ).app (𝟙_ X.Modules)).stalkₗ x =
      (φ.stalkₗ x).dualMap ∘ₗ (dualStalkLinearEquiv N x).toLinearMap := by
  ext s m
  exact dualStalkLinearEquiv_stalkₗ_pre_apply φ x s m

/-- **Restriction of local homomorphisms along a map split on stalks.** Let `φ : M ⟶ N` be a
morphism of finitely presented `𝒪_X`-modules whose stalk map at `x` has a retraction, for instance a
monomorphism when `𝒪_{X,x}` is a field. Then `𝓗om(N, P) ⟶ 𝓗om(M, P)` is surjective on the stalks at
`x`, for every `𝒪_X`-module `P`. -/
theorem stalkₗ_pre_app_surjective {M N : X.Modules} [M.IsFinitePresentation]
    [N.IsFinitePresentation] (φ : M ⟶ N) (P : X.Modules) (x : X)
    (r : N.presheaf.stalk x →ₗ[X.presheaf.stalk x] M.presheaf.stalk x)
    (hr : r ∘ₗ φ.stalkₗ x = LinearMap.id) :
    Function.Surjective (((pre φ).app P).stalkₗ x) := by
  let eM := SheafOfModules.ihomStalkEquiv (X := X.toTopCat) (R := X.sheaf) M P x
  let eN := SheafOfModules.ihomStalkEquiv (X := X.toTopCat) (R := X.sheaf) N P x
  intro t
  let s := eN.symm (eM t ∘ₗ r)
  have hs : eN s = eM t ∘ₗ r := eN.apply_symm_apply _
  refine ⟨s, eM.injective (LinearMap.ext fun m ↦ ?_)⟩
  refine (ihomStalkEquiv_stalkₗ_pre_apply φ P x s m).trans ?_
  exact (LinearMap.congr_fun hs _).trans (congrArg (eM t) (LinearMap.congr_fun hr m))

/-- On a locally Noetherian scheme, a depth bound `n ≤ 2` on the stalk `N_x` of a coherent module
passes to `𝓗om(M, N)_x` for any coherent module `M`. -/
theorem le_stalkDepth_ihom [IsLocallyNoetherian X] (M N : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsQuasicoherent] [N.IsFiniteType]
    (x : X) {n : ℕ} (hn : n ≤ 2) (hdepth : (n : ℕ∞) ≤ N.stalkDepth x) :
    (n : ℕ∞) ≤ ((ihom M).obj N).stalkDepth x := by
  have := (isPseudoCoherent_of_isLocallyNoetherian M).isFinitePresentation
  have e : ((ihom M).obj N).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x) :=
    SheafOfModules.ihomStalkEquiv (X := X.toTopCat) (R := X.sheaf) M N x
  rw [stalkDepth_def, IsLocalRing.depth_eq_of_linearEquiv e]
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
