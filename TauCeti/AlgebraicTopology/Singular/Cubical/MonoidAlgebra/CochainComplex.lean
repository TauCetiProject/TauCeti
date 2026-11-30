/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.AlgebraicTopology.Singular.Cubical.ChainComplex
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Action

/-!
# The cochain complex of the cubical chain module

The module `TauCeti.cubicalChainModule Y G R` of normalized cubical chains of a space `Y`, graded
with the chains of dimension `n` in cohomological degree `-n` and with the boundary as
differential, is the form in which cubical chains enter DG modules over the chains of a monoid.
Its graded cochain complex (`TauCeti.cubicalChainModuleCochainComplex`) is the normalized cubical
chain complex of `Y` (`TauCeti.normalizedCubicalChainComplex`), reindexed as a cochain complex in
nonpositive degrees along `n ↦ -n`, the form in which the spectral sequences of filtered spaces
are built from it (`TauCeti.cubicalChainModuleCochainComplexIso`). The isomorphism sends a chain
of dimension `n` to itself (`TauCeti.cubicalChainModuleCochainComplexIso_hom_f_apply`), and it is
natural in continuous maps
(`TauCeti.cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom`).

## Main definitions

* `TauCeti.cubicalChainModuleCochainComplex Y G R`: the graded cochain complex of the cubical chain
  module.
* `TauCeti.cubicalChainModuleCochainComplexHom R f`: the cochain map induced by a continuous map.
* `TauCeti.cubicalChainModuleCochainComplexIso Y G R`: its isomorphism with the reindexed
  normalized cubical chain complex.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti

universe u

variable (Y : Type u) [TopologicalSpace Y] (G : Type*) (R : Type u) [CommRing R]

/-- The **cochain complex of the cubical chain module** of `Y`: the graded cochain complex of the
module of normalized cubical chains, with the chains of dimension `n` in degree `-n` and the
boundary as differential. -/
abbrev cubicalChainModuleCochainComplex : CochainComplex (ModuleCat.{u} R) ℤ :=
  gradedCochainComplex (cubicalChainModuleGrading Y G R) (cubicalChainModuleDifferential Y G R)
    (cubicalChainModuleDifferential_isHomogeneous Y G R)
    fun _ _ ↦ cubicalChainModuleDifferential_cubicalChainModuleDifferential _

/-- The chains of dimension `n` are the homogeneous elements of degree `-n` of the cubical chain
module. -/
def cubicalChainModuleGradingEquiv (n : ℕ) :
    NormalizedCubicalChain Y R n ≃ₗ[R] cubicalChainModuleGrading Y G R (-(n : ℤ)) :=
  LinearEquiv.ofBijective ((cubicalChainModuleLof Y G R n).codRestrict _ cubicalChainModuleLof_mem)
    ⟨fun c c' h ↦ by
        have := congrArg (fun x : cubicalChainModuleGrading Y G R (-(n : ℤ)) ↦
          cubicalChainModuleEquiv Y G R x n) h
        simpa [cubicalChainModuleEquiv_lof, DirectSum.lof_eq_of] using this,
      fun x ↦ (exists_cubicalChainModuleLof_eq x.property n (neg_neg _).symm).imp fun _ h ↦
        Subtype.ext h⟩

variable {Y G R}

/-- The equivalence `TauCeti.cubicalChainModuleGradingEquiv` sends a chain of dimension `n` to
itself, as an element of the cubical chain module. -/
@[simp]
theorem coe_cubicalChainModuleGradingEquiv (n : ℕ) (c : NormalizedCubicalChain Y R n) :
    (cubicalChainModuleGradingEquiv Y G R n c : cubicalChainModule Y G R) =
      cubicalChainModuleLof Y G R n c :=
  (rfl)

/-- A homogeneous element of degree `-n` is the chain of dimension `n` it corresponds to under
`TauCeti.cubicalChainModuleGradingEquiv`. -/
@[simp]
theorem cubicalChainModuleLof_cubicalChainModuleGradingEquiv_symm (n : ℕ)
    (x : cubicalChainModuleGrading Y G R (-(n : ℤ))) :
    cubicalChainModuleLof Y G R n ((cubicalChainModuleGradingEquiv Y G R n).symm x) = x := by
  rw [← coe_cubicalChainModuleGradingEquiv, LinearEquiv.apply_symm_apply]

/-- The chains of dimension `n` embed in the cubical chain module. -/
theorem cubicalChainModuleLof_injective (n : ℕ) :
    Function.Injective (cubicalChainModuleLof Y G R n) :=
  Subtype.val_injective.comp (cubicalChainModuleGradingEquiv Y G R n).injective

/-- The cubical chain module has no nonzero element of positive degree. -/
theorem cubicalChainModuleGrading_eq_bot {i : ℤ} (hi : 0 < i) :
    cubicalChainModuleGrading Y G R i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx ↦ eq_zero_of_mem_cubicalChainModuleGrading hx hi

variable (Y G R)

/-- The components of `cubicalChainModuleRestrictionHom`: a homogeneous element of degree `-n` is a
chain of dimension `n`. -/
private def cubicalChainModuleRestrictionHomF (n : ℕ) :
    ((cubicalChainModuleCochainComplex Y G R).restriction ComplexShape.embeddingDownNat).X n ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).X n :=
  ModuleCat.ofHom ((cubicalChainModuleGradingEquiv Y G R n).symm.toLinearMap ∘ₗ
    (gradedCochainComplexXEquiv (-(n : ℤ))).toLinearMap)

/-- The components of `cubicalChainModuleRestrictionHom` send a homogeneous element to the chain it
is. -/
private theorem cubicalChainModuleLof_cubicalChainModuleRestrictionHomF_apply (n : ℕ)
    (x : ((cubicalChainModuleCochainComplex Y G R).restriction ComplexShape.embeddingDownNat).X n) :
    cubicalChainModuleLof Y G R n (cubicalChainModuleRestrictionHomF Y G R n x) =
      gradedCochainComplexXEquiv (-(n : ℤ)) x :=
  cubicalChainModuleLof_cubicalChainModuleGradingEquiv_symm n _

/-- The restriction of the cochain complex of the cubical chain module to the degrees `-n`, sent
to the normalized cubical chain complex: a homogeneous element of degree `-n` is a chain of
dimension `n`. -/
private def cubicalChainModuleRestrictionHom :
    (cubicalChainModuleCochainComplex Y G R).restriction ComplexShape.embeddingDownNat ⟶
      (normalizedCubicalChainComplex R).obj (TopCat.of Y) where
  f := cubicalChainModuleRestrictionHomF Y G R
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine (cubicalChainModuleGradingEquiv Y G R j).injective (Subtype.ext ?_)
    -- The terms of the restricted complex are the graded pieces only up to unfolding the graded
    -- cochain complex, which blocks rewriting with `ModuleCat.hom_comp`; state the composites as
    -- applications instead.
    change cubicalChainModuleLof Y G R j ((((normalizedCubicalChainComplex R).obj
        (TopCat.of Y)).d (j + 1) j) (cubicalChainModuleRestrictionHomF Y G R (j + 1) x)) =
      cubicalChainModuleLof Y G R j (cubicalChainModuleRestrictionHomF Y G R j
        ((((cubicalChainModuleCochainComplex Y G R).restriction
          ComplexShape.embeddingDownNat).d (j + 1) j) x))
    rw [cubicalChainModuleLof_cubicalChainModuleRestrictionHomF_apply]
    refine (congrArg (cubicalChainModuleLof Y G R j)
      (normalizedCubicalChainComplex_obj_d_apply (TopCat.of Y) j _)).trans
        ((cubicalChainModuleDifferential_lof_succ (Y := Y) (G := G) j _).symm.trans ?_)
    rw [cubicalChainModuleLof_cubicalChainModuleRestrictionHomF_apply]
    exact (gradedCochainComplexXEquiv_d_of_add_one_eq (by simp) x).symm

/-- The degrees `-n` are closed under the predecessor, so the restriction lifts to the
extension. -/
private theorem hasLift_cubicalChainModuleRestrictionHom :
    ComplexShape.embeddingDownNat.HasLift (cubicalChainModuleRestrictionHom Y G R) :=
  fun _ hj _ _ ↦ (hj.false_of_isTruncLE).elim

/-- The cochain map from the cochain complex of the cubical chain module to the reindexed
normalized cubical chain complex. -/
private def cubicalChainModuleCochainComplexHomExtend :
    cubicalChainModuleCochainComplex Y G R ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).extend
        ComplexShape.embeddingDownNat :=
  ComplexShape.embeddingDownNat.liftExtend (cubicalChainModuleRestrictionHom Y G R)
    (hasLift_cubicalChainModuleRestrictionHom Y G R)

/-- The cochain map to the reindexed normalized cubical chain complex is an isomorphism in each
degree: in degree `-n` it is the identification of the homogeneous elements with the chains of
dimension `n`, and in positive degrees both terms vanish. -/
private theorem isIso_cubicalChainModuleCochainComplexHomExtend :
    IsIso (cubicalChainModuleCochainComplexHomExtend Y G R) := by
  suffices ∀ i, IsIso ((cubicalChainModuleCochainComplexHomExtend Y G R).f i) from
    Hom.isIso_of_components _
  intro i
  by_cases hi : ∃ n, ComplexShape.embeddingDownNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    rw [cubicalChainModuleCochainComplexHomExtend, ComplexShape.Embedding.isIso_liftExtend_f_iff _ _
      _ hn]
    exact ((gradedCochainComplexXEquiv _ ≪≫ₗ
      (cubicalChainModuleGradingEquiv Y G R n).symm).toModuleIso.isIso_hom)
  · refine isIso_of_source_target_iso_zero _ (IsZero.isoZero ?_)
      ((isZero_extend_X _ _ i fun n h ↦ hi ⟨n, h⟩).isoZero)
    rw [ModuleCat.isZero_iff_subsingleton, gradedCochainComplex_X,
      cubicalChainModuleGrading_eq_bot (by
        by_contra h
        exact hi ⟨(-i).toNat, by simp; omega⟩)]
    infer_instance

/-- **The cochain complex of the cubical chain module is the normalized cubical chain complex**,
reindexed as a cochain complex in nonpositive degrees along `n ↦ -n`: a homogeneous element of
degree `-n` is a chain of dimension `n`. -/
def cubicalChainModuleCochainComplexIso :
    cubicalChainModuleCochainComplex Y G R ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).extend
        ComplexShape.embeddingDownNat :=
  haveI := isIso_cubicalChainModuleCochainComplexHomExtend Y G R
  asIso (cubicalChainModuleCochainComplexHomExtend Y G R)

variable {Y G R}

/-- The isomorphism `TauCeti.cubicalChainModuleCochainComplexIso` sends a homogeneous element of
degree `-n` to the chain of dimension `n` it is. -/
theorem cubicalChainModuleCochainComplexIso_hom_f_apply {n : ℕ} {i : ℤ}
    (h : ComplexShape.embeddingDownNat.f n = i)
    (x : (cubicalChainModuleCochainComplex Y G R).X i) :
    cubicalChainModuleLof Y G R n
      (((((normalizedCubicalChainComplex R).obj (TopCat.of Y)).extendXIso
        ComplexShape.embeddingDownNat h).hom
          (((cubicalChainModuleCochainComplexIso Y G R).hom.f i).hom x))) =
      gradedCochainComplexXEquiv i x := by
  subst h
  rw [cubicalChainModuleCochainComplexIso, asIso_hom, cubicalChainModuleCochainComplexHomExtend,
    ComplexShape.Embedding.liftExtend_f _ _ _ rfl]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
  exact cubicalChainModuleLof_cubicalChainModuleGradingEquiv_symm n _

variable {Y' : Type u} [TopologicalSpace Y'] {G' : Type*}

variable (R) in
/-- The cochain map of the cochain complexes of the cubical chain modules induced by a continuous
map: the push-forward of chains. -/
abbrev cubicalChainModuleCochainComplexHom (f : C(Y, Y')) :
    cubicalChainModuleCochainComplex Y G R ⟶ cubicalChainModuleCochainComplex Y' G' R :=
  gradedCochainComplexHom (cubicalChainModuleLinearMap R f)
    (cubicalChainModuleLinearMap_isHomogeneous f)
    fun _ x ↦ cubicalChainModuleDifferential_linearMap f (x : cubicalChainModule Y G R)

/-- **Naturality of `TauCeti.cubicalChainModuleCochainComplexIso`**: it carries the push-forward of
chains along a continuous map `f` to the map of normalized cubical chain complexes induced by `f`.
-/
@[reassoc]
theorem cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom
    (f : C(Y, Y')) :
    cubicalChainModuleCochainComplexHom (G := G) (G' := G') R f ≫
        (cubicalChainModuleCochainComplexIso Y' G' R).hom =
      (cubicalChainModuleCochainComplexIso Y G R).hom ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f))
          ComplexShape.embeddingDownNat := by
  refine (ComplexShape.embeddingDownNat.homEquiv _ _).injective (Subtype.ext ?_)
  simp only [ComplexShape.Embedding.homEquiv_apply_coe, cubicalChainModuleCochainComplexIso,
    asIso_hom, cubicalChainModuleCochainComplexHomExtend]
  rw [ComplexShape.Embedding.homRestrict_comp_extendMap,
    ComplexShape.Embedding.homRestrict_precomp, ComplexShape.Embedding.homRestrict_liftExtend,
    ComplexShape.Embedding.homRestrict_liftExtend]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    cubicalChainModuleLof_injective (G := G') n ?_)
  -- As in `cubicalChainModuleRestrictionHom`, state the composites as applications, with the
  -- map of normalized chains induced by `TopCat.ofHom f` as the push-forward along `f`.
  change cubicalChainModuleLof Y' G' R n (cubicalChainModuleRestrictionHomF Y' G' R n
      ((cubicalChainModuleCochainComplexHom (G := G) (G' := G') R f).f _ x)) =
    cubicalChainModuleLof Y' G' R n
      (NormalizedCubicalChain.map R f n (cubicalChainModuleRestrictionHomF Y G R n x))
  rw [cubicalChainModuleLof_cubicalChainModuleRestrictionHomF_apply]
  exact (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ _ x).trans
    ((congrArg _
      (cubicalChainModuleLof_cubicalChainModuleRestrictionHomF_apply Y G R n x).symm).trans
        (cubicalChainModuleLinearMap_lof f _))

end TauCeti
