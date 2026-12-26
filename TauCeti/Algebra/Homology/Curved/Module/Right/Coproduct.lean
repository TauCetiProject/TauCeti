/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Abelian
public import TauCeti.Algebra.Homology.Curved.Module.Right.Homotopy
public import TauCeti.Algebra.Module.GradedModule.DirectSum
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic

/-!
# Coproducts of curved differential graded right modules

The external direct sum of a family of curved right modules over one curved DG algebra, with the
componentwise grading, right action and differential, is again a curved right module of the same
curvature. Its summand inclusions are closed morphisms, and it is the coproduct of the family in
the closed degree-zero category.

The quotient functor to the curved homotopy category carries this coproduct to a coproduct. A
morphism out of the direct sum in the homotopy category lifts to a closed morphism by fullness of
the quotient functor. For uniqueness, odd homotopies chosen on the summands glue, through the
direct-sum universal property, to an odd homotopy on the direct sum. Hence the curved homotopy
category has all coproducts indexed by `Type u`. These are the coproducts under which the
coacyclic objects of the second kind are closed.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.directSum`: the direct sum of a family of curved right modules.
* `TauCeti.CurvedDGRightModuleCat.closedDirectSumCofan`: the cofan of closed summand inclusions.
* `TauCeti.CurvedDGRightModuleCat.closedDirectSumMap`: the summandwise closed morphism between
  direct sums.
* `TauCeti.CurvedDGRightModuleCat.homotopyDirectSumCofan`: its image in the curved homotopy
  category.

## Main results

* `TauCeti.CurvedDGRightModuleCat.closedDirectSumCofanIsColimit`: the direct sum is a coproduct
  in the closed degree-zero category.
* `TauCeti.CurvedDGRightModuleCat.shortExact_closedDirectSumMap`: direct sums of closed short exact
  sequences are short exact.
* `TauCeti.CurvedDGRightModuleCat.dgClosedToHomotopy_map_directSum_ext`: closed maps out of a
  direct sum are homotopic as soon as their restrictions to all summands are.
* `TauCeti.CurvedDGRightModuleCat.isZero_homotopy_directSum`: the direct sum of a family of
  contractible curved right modules is contractible.
* `TauCeti.CurvedDGRightModuleCat.homotopyDirectSumCofanIsColimit`: the direct sum is a coproduct
  in the curved homotopy category.
* The `HasCoproducts` instances on the closed and homotopy categories, and the preservation of
  all coproducts indexed by `Type u` by the graded forgetful functor and by the quotient functor.

## References

* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.6.
* The Tau Ceti contributors, `TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic`: the
  direct-sum universal property follows the corresponding construction for graded modules.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace TauCeti.CurvedDGRightModuleCat

universe uR uA uM uJ uN

section Objects

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w} {J : Type uJ}

/-- The direct sum of a family of curved right modules, with componentwise grading, right action
and differential. -/
@[expose, implicit_reducible]
noncomputable def directSum (M : J → CurvedDGRightModuleCat.{uR, uA, uM} h) :
    CurvedDGRightModuleCat.{uR, uA, max uJ uM} h := by
  let G := InternalGrading.directSum fun j ↦ InternalGrading.ofDecomposition (M j).grading
  letI : DirectSum.Decomposition G.piece := G.isInternal.chooseDecomposition
  letI : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece G.piece :=
    ⟨fun {_ _} _ _ ha hx ↦ by
      simp only [G, InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff,
        InternalGrading.ofDecomposition_piece] at hx ⊢
      exact fun j ↦ SetLike.GradedSMul.smul_mem ha (hx j)⟩
  refine
    { carrier := ⨁ j, M j
      grading := G.piece
      differential := DirectSum.lmap fun j ↦ (M j).differential
      isCurvedDGRightModule := ⟨?_, ?_, ?_⟩ }
  · rw [LinearMap.isHomogeneous_def]
    intro p x hx
    simp only [G, InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff,
      InternalGrading.ofDecomposition_piece, DirectSum.lmap_apply] at hx ⊢
    exact fun j ↦ (M j).isCurvedDGRightModule.isHomogeneous.map_mem (hx j)
  · intro q x hx a
    simp only [G, InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff,
      InternalGrading.ofDecomposition_piece] at hx
    ext j
    simpa only [DirectSum.add_apply, Units.smul_def, DirectSum.smul_apply,
      DirectSum.lmap_apply] using (M j).isCurvedDGRightModule.leibniz (hx j) a
  · intro x
    ext j
    simpa only [DirectSum.smul_apply, DirectSum.lmap_apply] using
      (M j).isCurvedDGRightModule.sq_eq (x j)

variable (M : J → CurvedDGRightModuleCat.{uR, uA, uM} h)

/-- The homogeneous pieces of the direct sum are those of the direct-sum grading. -/
theorem directSum_grading :
    (directSum M).grading =
      InternalGrading.directSumPiece fun j ↦ InternalGrading.ofDecomposition (M j).grading :=
  funext fun p ↦ InternalGrading.directSum_piece _ p

/-- Membership in a homogeneous piece of the direct sum is componentwise. -/
@[simp]
theorem mem_directSum_grading_iff (p : ℤ) (x : ⨁ j, M j) :
    x ∈ (directSum M).grading p ↔ ∀ j, x j ∈ (M j).grading p := by
  rw [directSum_grading]
  simpa only [InternalGrading.ofDecomposition_piece] using
    InternalGrading.mem_directSumPiece_iff
      (fun j ↦ InternalGrading.ofDecomposition (M j).grading) p x

/-- The differential of the direct sum is componentwise. -/
theorem directSum_differential :
    (directSum M).differential = DirectSum.lmap fun j ↦ (M j).differential :=
  (rfl)

/-- Each component of the direct-sum differential is the differential of that summand. The
coercion to functions is written out because the carrier of `directSum M` is not syntactically a
function type; it is the one `DirectSum.ext` produces. -/
@[simp]
theorem directSum_differential_apply (x : ⨁ j, M j) (j : J) :
    DFunLike.coe (F := Π₀ j, M j) ((directSum M).differential x) j = (M j).differential (x j) :=
  (rfl)

/-- The differential of the direct sum preserves each summand. -/
@[simp]
theorem directSum_differential_of [DecidableEq J] (j : J) (x : M j) :
    (directSum M).differential (DirectSum.of (fun j ↦ M j) j x) =
      DirectSum.of (fun j ↦ M j) j ((M j).differential x) := by
  rw [directSum_differential, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
    DirectSum.lmap_lof]

/-- Precomposing a direct-sum universal map with the differential of the direct sum gives the
universal map of the summand maps precomposed with the summand differentials. -/
theorem toModule_comp_directSum_differential [DecidableEq J] {N : Type uN} [AddCommGroup N]
    [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] (φ : ∀ j, M j →ₗ[Aᵐᵒᵖ] N) :
    (DirectSum.toModule Aᵐᵒᵖ J N φ).restrictScalars R ∘ₗ (directSum M).differential =
      DirectSum.toModule R J N fun j ↦ (φ j).restrictScalars R ∘ₗ (M j).differential := by
  refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, DirectSum.toModule_lof,
    directSum_differential, DirectSum.lmap_lof]
  exact DirectSum.toModule_lof Aᵐᵒᵖ j _

end Objects

universe u

-- The closed category, the quotient and its object wrappers keep the curved-module carriers.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w} {J : Type u} (M : J → CurvedDGRightModuleCat.{u, u, u} h)

section Closed

/-- The direct-sum universal map of a family of maps changing degree by `q` changes degree by
`q`. -/
private theorem toModule_mem_grading [DecidableEq J] {N : CurvedDGRightModuleCat.{u, u, u} h}
    (φ : ∀ j, M j →ₗ[Aᵐᵒᵖ] N) {q : ℤ}
    (hφ : ∀ j p (x : M j), x ∈ (M j).grading p → φ j x ∈ N.grading (p + q))
    {p : ℤ} {x : ⨁ j, M j} (hx : x ∈ (directSum M).grading p) :
    DirectSum.toModule Aᵐᵒᵖ J N φ x ∈ N.grading (p + q) :=
  InternalGrading.toModule_mem_of_mem_directSumPiece
    (fun j ↦ InternalGrading.ofDecomposition (M j).grading) N.grading φ
    (fun j x hx ↦ hφ j p x (by rwa [InternalGrading.ofDecomposition_piece] at hx))
    (by rwa [directSum_grading] at hx)

/-- The inclusion of a summand into the direct sum, as a closed morphism. -/
noncomputable def closedDirectSumι (j : J) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (directSum M) := by
  classical
  exact closedHomOf (DirectSum.lof Aᵐᵒᵖ J (fun j ↦ M j) j)
    (fun p x hx ↦ by
      rw [directSum_grading]
      exact InternalGrading.lof_mem_directSumPiece
          (fun j ↦ InternalGrading.ofDecomposition (M j).grading) p j
          ⟨x, by rwa [InternalGrading.ofDecomposition_piece]⟩)
    (fun x ↦ directSum_differential_of M j x)

/-- The closed summand inclusion is the direct-sum inclusion. -/
@[simp]
theorem closedHom_closedDirectSumι [hJ : DecidableEq J] (j : J) :
    closedHom (closedDirectSumι M j) = DirectSum.lof Aᵐᵒᵖ J (fun j ↦ M j) j := by
  cases Subsingleton.elim hJ (Classical.decEq J)
  exact closedHom_closedHomOf _ _ _

variable {M} in
/-- The closed morphism out of the direct sum restricting to a prescribed family of closed
morphisms on the summands. -/
noncomputable def closedDirectSumDesc {N : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (directSum M) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N := by
  classical
  exact closedHomOf (DirectSum.toModule Aᵐᵒᵖ J N fun j ↦ closedHom (f j))
    (fun p x hx ↦ by
      simpa only [add_zero] using toModule_mem_grading M (fun j ↦ closedHom (f j)) (q := 0)
        (fun j p x hx ↦ by simpa only [add_zero] using closedHom_mem (f j) hx) hx)
    (fun x ↦ by
      let F := DirectSum.toModule Aᵐᵒᵖ J N fun j ↦ closedHom (f j)
      refine LinearMap.congr_fun (?_ : N.differential ∘ₗ F.restrictScalars R =
        F.restrictScalars R ∘ₗ (directSum M).differential) x
      rw [toModule_comp_directSum_differential]
      refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun y ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, DirectSum.toModule_lof]
      rw [DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of Aᵐᵒᵖ, DirectSum.toModule_lof]
      exact differential_closedHom (f j) y)

/-- The closed morphism out of the direct sum is the direct-sum universal map. -/
@[simp]
theorem closedHom_closedDirectSumDesc [hJ : DecidableEq J] {N : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) :
    closedHom (closedDirectSumDesc f) = DirectSum.toModule Aᵐᵒᵖ J N fun j ↦ closedHom (f j) := by
  cases Subsingleton.elim hJ (Classical.decEq J)
  exact closedHom_closedHomOf _ _ _

/-- The closed morphism out of the direct sum restricts to the prescribed morphisms. -/
@[reassoc (attr := simp)]
theorem closedDirectSumι_desc {N : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) (j : J) :
    closedDirectSumι M j ≫ closedDirectSumDesc f = f j := by
  classical
  apply closedHom_ext
  intro x
  rw [closedHom_comp, LinearMap.comp_apply, closedHom_closedDirectSumι,
    closedHom_closedDirectSumDesc, DirectSum.toModule_lof]

/-- Closed morphisms out of the direct sum are determined by their restrictions to the
summands. -/
theorem closedDirectSum_hom_ext {N : CurvedDGRightModuleCat.{u, u, u} h}
    {f g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (directSum M) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N}
    (hfg : ∀ j, closedDirectSumι M j ≫ f = closedDirectSumι M j ≫ g) : f = g := by
  classical
  apply closedHom_injective
  apply DirectSum.linearMap_ext
  intro j
  ext x
  simpa only [closedHom_comp, LinearMap.comp_apply, closedHom_closedDirectSumι] using
    congrArg (fun k ↦ closedHom k x) (hfg j)

/-- The cofan of closed summand inclusions into the direct sum. -/
noncomputable abbrev closedDirectSumCofan :
    Cofan fun j ↦ ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j) :=
  Cofan.mk (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (directSum M))
    (closedDirectSumι M)

/-- The direct sum is the coproduct in the closed degree-zero category. -/
noncomputable def closedDirectSumCofanIsColimit : IsColimit (closedDirectSumCofan M) :=
  Cofan.IsColimit.mk _ (fun s ↦ closedDirectSumDesc s.inj)
    (fun s j ↦ closedDirectSumι_desc M s.inj j)
    (fun s _ hm ↦ closedDirectSum_hom_ext M fun j ↦
      (hm j).trans (closedDirectSumι_desc M s.inj j).symm)

noncomputable instance
    (X : J → ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
      (CurvedDGRightModuleCat.{u, u, u} h)) :
    HasCoproduct X :=
  HasColimit.mk
    { cocone := closedDirectSumCofan fun j ↦ ForgetEnrichment.to _ (X j)
      isColimit := closedDirectSumCofanIsColimit _ }

instance : HasCoproducts.{u}
    (ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (CurvedDGRightModuleCat.{u, u, u} h)) :=
  ⟨fun _ ↦ ⟨fun _ ↦ hasColimit_of_iso Discrete.natIsoFunctor⟩⟩

/-- The graded forgetful functor preserves the direct-sum coproducts. -/
instance : PreservesColimit
    (Discrete.functor fun j ↦ ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j))
    (forgetDifferential (h := h)) := by
  classical
  refine preservesColimit_of_preserves_colimit_cocone (closedDirectSumCofanIsColimit M)
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm <| IsColimit.ofIsoColimit
      (GradedModuleCat.coproductCofanIsColimit fun j ↦ toGradedModuleCat (M j))
      (Cofan.ext (GradedModuleCat.isoMk (LinearEquiv.refl Aᵐᵒᵖ (⨁ j, M j)) fun p x ↦ ?_)
        fun j ↦ GradedModuleCat.hom_ext ?_))
  · -- `isoMk` states the condition on the points of the two cofans; name their gradings.
    change x ∈ (GradedModuleCat.coproductCofan fun j ↦ toGradedModuleCat (M j)).pt.grading.piece p ↔
      x ∈ (toGradedModuleCat (directSum M)).grading.piece p
    rw [GradedModuleCat.mem_coproductCofan_pt_piece_iff]
    simpa only [toGradedModuleCat_piece] using (mem_directSum_grading_iff M p x).symm
  · rw [GradedModuleCat.hom_comp, GradedModuleCat.isoMk_hom_hom,
      GradedModuleCat.hom_coproductCofan_inj, LinearEquiv.refl_toLinearMap, LinearMap.id_comp]
    exact ((forgetDifferential_map_hom _).trans (closedHom_closedDirectSumι M j)).symm

/-- The graded forgetful functor preserves all coproducts indexed by `J`. -/
instance : PreservesColimitsOfShape (Discrete J) (forgetDifferential (h := h)) :=
  ⟨fun {F} ↦ preservesColimit_of_iso_diagram (K₁ := Discrete.functor fun j ↦
    ForgetEnrichment.of _ (ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) (F.obj ⟨j⟩)))
    _ (Discrete.natIsoFunctor (F := F)).symm⟩

variable {M} in
/-- The closed morphism between direct sums applying a family of closed morphisms summand by
summand. -/
noncomputable def closedDirectSumMap {K : J → CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (K j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j)) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (directSum K) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (directSum M) :=
  closedDirectSumDesc fun j ↦ f j ≫ closedDirectSumι M j

variable {M} in
/-- Restricting `closedDirectSumMap` to a summand applies that summand's closed morphism followed
by the target summand inclusion. -/
@[reassoc (attr := simp)]
theorem closedDirectSumι_map {K : J → CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (K j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j)) (j : J) :
    closedDirectSumι K j ≫ closedDirectSumMap f = f j ≫ closedDirectSumι M j :=
  closedDirectSumι_desc K _ j

/-- Mapping summandwise identities gives the identity on the direct sum. -/
@[simp]
theorem closedDirectSumMap_id :
    closedDirectSumMap (fun j ↦ 𝟙 (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j))) =
      𝟙 (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (directSum M)) :=
  closedDirectSum_hom_ext M fun j ↦ by simp

variable {M} in
/-- Mapping summandwise composites composes the induced maps on direct sums. -/
@[reassoc (attr := simp)]
theorem closedDirectSumMap_comp {K L : J → CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (K j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (L j))
    (g : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (L j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j)) :
    closedDirectSumMap f ≫ closedDirectSumMap g =
      closedDirectSumMap fun j ↦ f j ≫ g j :=
  closedDirectSum_hom_ext K fun j ↦ by simp

variable {M} in
/-- Mapping summandwise zero morphisms gives the zero morphism between direct sums. -/
@[simp]
theorem closedDirectSumMap_zero {K : J → CurvedDGRightModuleCat.{u, u, u} h} :
    closedDirectSumMap (fun j ↦ (0 : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (K j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j))) = 0 :=
  closedDirectSum_hom_ext K fun j ↦ by simp

variable {M} in
/-- Evaluating `closedDirectSumMap` on a summand element applies that summand's closed morphism
and includes the result in the target summand. -/
@[simp]
theorem closedHom_closedDirectSumMap_of [DecidableEq J]
    {K : J → CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (K j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j)) (j : J) (x : K j) :
    closedHom (closedDirectSumMap f) (DirectSum.of (fun i ↦ K i) j x) =
      DirectSum.of (fun i ↦ M i) j (closedHom (f j) x) := by
  have hι := congrArg (fun l ↦ closedHom l x) (closedDirectSumι_map f j)
  simpa only [closedHom_comp, LinearMap.comp_apply, closedHom_closedDirectSumι,
    DirectSum.lof_eq_of Aᵐᵒᵖ] using hι

variable {M} in
/-- The underlying right-linear map of `closedDirectSumMap` is `DirectSum.lmap` of the
summandwise closed morphisms. -/
theorem closedHom_closedDirectSumMap {K : J → CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (K j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j)) :
    closedHom (closedDirectSumMap f) = DirectSum.lmap fun j ↦ closedHom (f j) := by
  classical
  refine DirectSum.linearMap_ext Aᵐᵒᵖ fun j ↦ LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of Aᵐᵒᵖ,
    closedHom_closedDirectSumMap_of, DirectSum.lmap_of]

variable {M} in
/-- Each coordinate of `closedDirectSumMap` applies that summand's closed morphism. -/
@[simp]
theorem closedHom_closedDirectSumMap_apply {K : J → CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (K j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j))
    (x : ⨁ j, K j) (j : J) :
    DFunLike.coe (F := ⨁ j, M j) (closedHom (closedDirectSumMap f) x) j =
      closedHom (f j) (x j) := by
  rw [closedHom_closedDirectSumMap]
  rfl

variable {M} in
/-- Direct sums of short exact sequences in the closed category of curved right modules are short
exact. -/
theorem shortExact_closedDirectSumMap
    {K L : J → CurvedDGRightModuleCat.{u, u, u} h}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (K j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (L j))
    (g : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (L j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j))
    (hfg : ∀ j, f j ≫ g j = 0)
    (hS : ∀ j, (ShortComplex.mk (f j) (g j) (hfg j)).ShortExact) :
    (ShortComplex.mk (closedDirectSumMap f) (closedDirectSumMap g)
      (by simp only [closedDirectSumMap_comp, hfg, closedDirectSumMap_zero])).ShortExact := by
  have hSj : ∀ j, Function.Injective (closedHom (f j)) ∧
      Function.Surjective (closedHom (g j)) ∧
      Function.Exact (closedHom (f j)) (closedHom (g j)) :=
    fun j ↦ shortExact_iff.mp (hS j)
  refine shortExact_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [closedHom_closedDirectSumMap, DirectSum.lmap_injective]
    exact fun j ↦ (hSj j).1
  · rw [closedHom_closedDirectSumMap, DirectSum.lmap_surjective]
    exact fun j ↦ (hSj j).2.1
  · rw [closedHom_closedDirectSumMap, closedHom_closedDirectSumMap,
      LinearMap.exact_iff, DirectSum.ker_lmap, DirectSum.range_lmap]
    exact congrArg (fun p ↦ (Submodule.pi Set.univ p).comap (DirectSum.coeFnLinearMap Aᵐᵒᵖ))
      (funext fun j ↦ LinearMap.exact_iff.mp (hSj j).2.2)

end Closed

section Homotopy

/-- Two closed morphisms out of a direct sum are homotopic as soon as their restrictions to all
summands are: odd homotopies on the summands glue to an odd homotopy on the direct sum. -/
theorem dgClosedToHomotopy_map_directSum_ext {N : CurvedDGRightModuleCat.{u, u, u} h}
    {f g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (directSum M) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N}
    (hfg : ∀ j, (dgClosedToHomotopy R).map (closedDirectSumι M j ≫ f) =
      (dgClosedToHomotopy R).map (closedDirectSumι M j ≫ g)) :
    (dgClosedToHomotopy R).map f = (dgClosedToHomotopy R).map g := by
  classical
  simp only [quotient_map_eq_iff_exists_homotopy, closedHom_comp, LinearMap.comp_apply,
    closedHom_closedDirectSumι] at hfg ⊢
  choose k hk using hfg
  let K := DirectSum.toModule Aᵐᵒᵖ J N fun j ↦ (k j).val
  refine ⟨⟨K, ?_⟩, fun x ↦ ?_⟩
  · rw [dgRightModuleCochains.mem_iff, LinearMap.isHomogeneous_def]
    intro p x hx
    exact toModule_mem_grading M (fun j ↦ (k j).val)
      (fun j p y hy ↦ (dgRightModuleCochains.mem_iff.mp (k j).property).map_mem hy) hx
  · refine LinearMap.congr_fun (?_ : (closedHom f).restrictScalars R -
      (closedHom g).restrictScalars R =
        (N.differential ∘ₗ K.restrictScalars R : directSum M →ₗ[R] N) +
          K.restrictScalars R ∘ₗ (directSum M).differential) x
    rw [toModule_comp_directSum_differential]
    refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, DirectSum.toModule_lof]
    rw [DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of Aᵐᵒᵖ, DirectSum.toModule_lof]
    exact hk j y

/-- The cofan of homotopy classes of the summand inclusions into the direct sum. -/
noncomputable abbrev homotopyDirectSumCofan : Cofan fun j ↦ DGHomotopyCategory.of R (M j) :=
  Cofan.mk (DGHomotopyCategory.of R (directSum M))
    fun j ↦ (dgClosedToHomotopy R).map (closedDirectSumι M j)

/-- The direct sum is the coproduct in the curved homotopy category. -/
noncomputable def homotopyDirectSumCofanIsColimit : IsColimit (homotopyDirectSumCofan M) :=
  Cofan.IsColimit.mk _
    (fun s ↦ (dgClosedToHomotopy R).map (closedDirectSumDesc fun j ↦
      (dgClosedToHomotopy R).preimage
        (X := ForgetEnrichment.of _ (M j))
        (Y := ForgetEnrichment.of _ (DGHomotopyCategory.underlying R s.pt)) (s.inj j)))
    (fun s j ↦ by
      simp only [cofan_mk_inj, ← Functor.map_comp, closedDirectSumι_desc,
        Functor.map_preimage])
    (fun s m hm ↦ by
      obtain ⟨m, rfl⟩ := (dgClosedToHomotopy R).map_surjective
        (X := ForgetEnrichment.of _ (directSum M))
        (Y := ForgetEnrichment.of _ (DGHomotopyCategory.underlying R s.pt)) m
      refine dgClosedToHomotopy_map_directSum_ext M fun j ↦ ?_
      rw [closedDirectSumι_desc, Functor.map_preimage, Functor.map_comp]
      exact hm j)

variable {M} in
/-- The direct sum of a family of contractible curved right modules is contractible. -/
theorem isZero_homotopy_directSum
    (hM : ∀ j, IsZero (DGHomotopyCategory.of R (M j))) :
    IsZero (DGHomotopyCategory.of R (directSum M)) :=
  (IsZero.iff_id_eq_zero _).mpr <|
    (homotopyDirectSumCofanIsColimit M).hom_ext fun ⟨j⟩ ↦ (hM j).eq_of_src _ _

/-- The quotient functor to the curved homotopy category preserves the direct-sum coproducts. -/
instance : PreservesColimit
    (Discrete.functor fun j ↦ ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j))
    (dgClosedToHomotopy R) :=
  preservesColimit_of_preserves_colimit_cocone (closedDirectSumCofanIsColimit M)
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm (homotopyDirectSumCofanIsColimit M))

/-- The quotient functor to the curved homotopy category preserves all coproducts indexed by
`J`. -/
instance : PreservesColimitsOfShape (Discrete J)
    (dgClosedToHomotopy R (C := CurvedDGRightModuleCat.{u, u, u} h)) :=
  ⟨fun {F} ↦ preservesColimit_of_iso_diagram (K₁ := Discrete.functor fun j ↦
    ForgetEnrichment.of _ (ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) (F.obj ⟨j⟩)))
    _ (Discrete.natIsoFunctor (F := F)).symm⟩

noncomputable instance (X : J → DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :
    HasCoproduct X :=
  HasColimit.mk
    { cocone := homotopyDirectSumCofan fun j ↦ DGHomotopyCategory.underlying R (X j)
      isColimit := homotopyDirectSumCofanIsColimit _ }

instance : HasCoproducts.{u} (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :=
  ⟨fun _ ↦ ⟨fun _ ↦ hasColimit_of_iso Discrete.natIsoFunctor⟩⟩

end Homotopy

end TauCeti.CurvedDGRightModuleCat
