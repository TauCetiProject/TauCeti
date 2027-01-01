/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalBasis
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Module.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Local frames of a holomorphic vector bundle as local bases of its module of sections

Let `V` be a holomorphic vector bundle with finite-dimensional model fibre `F` over a complex
manifold `X`, and `𝒪` the sheaf of holomorphic functions on `X`. A trivialization `e` of `V` and a
basis `b` of `F` give a frame of `V` over the base set of `e`. Its vectors are holomorphic sections
(`TauCeti.holomorphicSectionModule.frameSection`), and a holomorphic section over an open subset `U`
of the base set is a unique linear combination of them with holomorphic coefficients
(`TauCeti.holomorphicSectionModule.frameCoeff`). So the frame is a local basis of the `𝒪`-module of
holomorphic sections of `V`, which therefore is locally free, of the same rank `r = dim F` at every
point of `X`.

The coefficients of a section are defined by its coordinates in `e`. Two frames over `U` are
related by the matrix of holomorphic functions whose value at `x` is the matrix of the coordinate
change of the trivializations at `x`
(`TauCeti.holomorphicSectionModule.frameCoeff_frameSection_apply`).

## Main declarations

* `TauCeti.holomorphicSectionModule.frameSection`: the vectors of a local frame, as sections of the
  `𝒪`-module.
* `TauCeti.holomorphicSectionModule.frameCoeff`: the coefficients of a section in a local frame.
* `TauCeti.holomorphicSectionModule.isLocalBasis_frameSection`: a local frame is a local basis of
  the `𝒪`-module.
* `TauCeti.holomorphicSectionModule.isFiniteLocallyFree`: the `𝒪`-module is finite locally free.
* `TauCeti.holomorphicSectionModule.exists_isLocalBasis` and
  `TauCeti.holomorphicSectionModule.rank_stalk`: its rank is `dim F` at every point.

## References

* Jean-Pierre Demailly, *Complex Analytic and Differential Geometry*, Chapter V, Sections 8 and 11.
-/

public noncomputable section

open Bundle CategoryTheory Module Opposite TopologicalSpace
open SheafOfModules (IsLocalBasis)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

open TopCat.Presheaf in
/-- The stalks of an `𝒪`-module are modules over the rings of germs of holomorphic functions. This
is `SheafOfModules.stalkModule`, which instance search does not find for `TopCat.of X`. -/
instance holomorphicStructureSheaf.instModuleStalk
    (M : SheafOfModules.{0} (ringCatSheaf (holomorphicStructureSheaf I X))) (x : TopCat.of X) :
    Module ↑(stalk (C := CommRingCat.{0}) (holomorphicStructureSheaf I X).obj x)
      ↑(stalk M.val.presheaf x) :=
  SheafOfModules.stalkModule (R := holomorphicStructureSheaf I X) M x

namespace holomorphicSectionModule

section Frame

universe v

variable {V : X → Type v} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ω F V I] {ι : Type*}
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (b : Basis ι ℂ F)
  {U : Opens X}

variable (I) in
/-- The `i`-th vector of the local frame of a trivialization `e` and a basis `b` of the model fibre,
as a section over an open subset of the base set of `e`. -/
def frameSection (hU : (U : Set X) ⊆ e.baseSet) (i : ι) :
    (holomorphicSectionModule I F V).val.obj (op U) :=
  (sectionsEquiv (op U)).symm <| holomorphicSectionSheaf.ofContMDiff
    (fun x ↦ e.localFrame b i x) fun x ↦ (contMDiffAt_mk_subtype_iff _ (e.localFrame b i)
      (fun _ ↦ rfl) x).2 (contMDiffAt_localFrame_of_mem ω e b i (hU x.property))

/-- The values of the sections of a local frame are the vectors of the frame. -/
theorem sectionsEquiv_frameSection_apply (hU : (U : Set X) ⊆ e.baseSet) (i : ι) (x : U) :
    sectionsEquiv (op U) (frameSection I e b hU i) x = e.localFrame b i x := by
  rw [frameSection, LinearEquiv.apply_symm_apply]
  exact holomorphicSectionSheaf.ofContMDiff_apply _ _ x

/-- The sections of a local frame restrict to those over a smaller open set. -/
theorem map_frameSection {W : Opens X} (hU : (U : Set X) ⊆ e.baseSet) (h : W ⟶ U) (i : ι) :
    (holomorphicSectionModule I F V).val.map h.op (frameSection I e b hU i) =
      frameSection I e b (U := W) ((SetLike.coe_subset_coe.2 h.le).trans hU) i :=
  -- The left side is, by definition, a section over `W` with the scalars restricted from `U`.
  section_ext (U := op W) (V := V) fun x ↦ (sectionsEquiv_map_apply h.op _ x).trans <|
    (sectionsEquiv_frameSection_apply e b hU i _).trans
      (sectionsEquiv_frameSection_apply e b _ i x).symm

/-- The values of a linear combination of the sections of a local frame. -/
theorem sectionsEquiv_sum_smul_frameSection_apply [Fintype ι] (hU : (U : Set X) ⊆ e.baseSet)
    (c : ι → (holomorphicStructureSheaf I X).obj.obj (op U)) (x : U) :
    sectionsEquiv (op U) (∑ i, c i • frameSection I e b hU i) x =
      ∑ i, c i x • e.localFrame b i x :=
  (sectionsEquiv_sum_smul_apply _ _ _ x).trans <| Finset.sum_congr rfl fun i _ ↦
    congrArg (c i x • ·) (sectionsEquiv_frameSection_apply e b hU i x)

variable [FiniteDimensional ℂ F]

/-- The `i`-th coefficient of a holomorphic section in the local frame of a trivialization `e` and a
basis `b` of the model fibre, as a holomorphic function. It is linear over the holomorphic
functions. -/
def frameCoeff (hU : (U : Set X) ⊆ e.baseSet) (i : ι) :
    (holomorphicSectionModule I F V).val.obj (op U) →ₗ[(holomorphicStructureSheaf I X).obj.obj
      (op U)] (holomorphicStructureSheaf I X).obj.obj (op U) where
  toFun s := holomorphicStructureSheaf.ofContMDiff
    (fun x ↦ b.repr (e.continuousLinearMapAt ℂ x (sectionsEquiv (op U) s x)) i) <| by
      have h := ((e.contMDiff_iff fun x : U ↦ e.mem_source.2 (hU x.property)).1
        (holomorphicSectionSheaf.contMDiff (sectionsEquiv (op U) s))).2
      refine ((b.coord i).toContinuousLinearMap.contMDiff.comp h).congr fun x ↦ ?_
      simp [e.continuousLinearMapAt_apply_of_mem ℂ (hU x.property)]
  map_add' s t := holomorphicStructureSheaf.ext fun x ↦ by
    simp [holomorphicStructureSheaf.ofContMDiff_apply]
  map_smul' f s := holomorphicStructureSheaf.ext fun x ↦ by
    simp [holomorphicStructureSheaf.ofContMDiff_apply]

/-- The coefficients of a section at a point are the coordinates of its value there. -/
theorem frameCoeff_apply (hU : (U : Set X) ⊆ e.baseSet) (i : ι)
    (s : (holomorphicSectionModule I F V).val.obj (op U)) (x : U) :
    frameCoeff e b hU i s x =
      b.repr (e.continuousLinearMapAt ℂ x (sectionsEquiv (op U) s x)) i :=
  holomorphicStructureSheaf.ofContMDiff_apply _ _ x

/-- **Change of frame.** The coefficients, in the frame of `e` and `b`, of the vectors of the frame
of `e'` and `b'` are the entries of the matrix of the coordinate change from `e'` to `e`, in the
bases `b'` and `b`. They express the second frame through the first, by
`TauCeti.holomorphicSectionModule.sum_frameCoeff_smul_frameSection`. -/
theorem frameCoeff_frameSection_apply [Finite ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e' : Trivialization F (π F V)) [MemTrivializationAtlas e'] (b' : Basis ι' ℂ F)
    (hU : (U : Set X) ⊆ e.baseSet) (hU' : (U : Set X) ⊆ e'.baseSet) (i : ι) (j : ι') (x : U) :
    frameCoeff e b hU i (frameSection I e' b' hU' j) x =
      LinearMap.toMatrix b' b (e'.coordChangeL ℂ e x).toLinearMap i j := by
  rw [frameCoeff_apply, sectionsEquiv_frameSection_apply, LinearMap.toMatrix_apply,
    ← Manifold.symmL_basis_eq_localFrame, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv,
    e'.coordChangeL_apply e ⟨hU' x.property, hU x.property⟩,
    e.continuousLinearMapAt_apply_of_mem ℂ (hU x.property), e'.symmL_apply (hU' x.property)]

variable [Fintype ι]

/-- A holomorphic section is the linear combination of the sections of a local frame with its
coefficients. -/
theorem sum_frameCoeff_smul_frameSection (hU : (U : Set X) ⊆ e.baseSet)
    (s : (holomorphicSectionModule I F V).val.obj (op U)) :
    ∑ i, frameCoeff e b hU i s • frameSection I e b hU i = s :=
  section_ext fun x ↦ by
    refine (sectionsEquiv_sum_smul_frameSection_apply e b hU _ x).trans ?_
    refine (Finset.sum_congr rfl fun i _ ↦ congrArg (· • e.localFrame b i x)
      (frameCoeff_apply e b hU i s x)).trans ?_
    exact (b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (hU x.property) _).symm

/-- The coefficients of a linear combination of the sections of a local frame are those of the
combination. -/
theorem frameCoeff_sum_smul_frameSection (hU : (U : Set X) ⊆ e.baseSet)
    (c : ι → (holomorphicStructureSheaf I X).obj.obj (op U)) (i : ι) :
    frameCoeff e b hU i (∑ j, c j • frameSection I e b hU j) = c i :=
  holomorphicStructureSheaf.ext fun x ↦ by
    classical
    rw [frameCoeff_apply, sectionsEquiv_sum_smul_frameSection_apply]
    refine (congrArg (fun v ↦ b.repr v i) ?_).trans
      (congrFun (b.repr_sum_self fun j ↦ c j x) i)
    simp only [map_sum, map_smul, Manifold.continuousLinearMapAt_localFrame b (hU x.property)]

end Frame

section LocallyFree

variable {V : X → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ω F V I]

/-- **Local frames are local bases.** The sections of `V` given by a trivialization `e` and a finite
basis of the model fibre are a local basis of the `𝒪`-module of holomorphic sections over every open
subset of the base set of `e`. -/
theorem isLocalBasis_frameSection {ι : Type*} [Fintype ι] (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (b : Basis ι ℂ F) {U : Opens X} (hU : (U : Set X) ⊆ e.baseSet) :
    IsLocalBasis (C := Opens (TopCat.of X)) (R := holomorphicStructureSheaf I X)
      (holomorphicSectionModule I F V) (frameSection I e b hU) := by
  have : FiniteDimensional ℂ F := .of_basis b
  refine SheafOfModules.isLocalBasis_iff.2 fun W h ↦ ?_
  have hW : ((W : Opens X) : Set X) ⊆ e.baseSet := (SetLike.coe_subset_coe.2 h.le).trans hU
  -- The sections over `W`, as a module over the commutative ring `𝒪(W)`, are by definition those
  -- over the underlying ring, so that the linear combinations agree.
  have key (c : ι → (holomorphicStructureSheaf I X).obj.obj (op W)) :=
    (Fintype.linearCombination_apply ((holomorphicStructureSheaf I X).obj.obj (op W))
      (M := PresheafOfModulesOfCommRing.obj (R := (holomorphicStructureSheaf I X).obj)
        (holomorphicSectionModule I F V).val (op W))
      (fun k ↦ (holomorphicSectionModule I F V).val.map h.op (frameSection I e b hU k)) c).trans <|
    Finset.sum_congr rfl fun i _ ↦ congrArg (c i • ·) (map_frameSection e b hU h i)
  exact Function.bijective_iff_has_inverse.2 ⟨fun s i ↦ frameCoeff e b hW i s,
    fun c ↦ funext fun i ↦ (congrArg (frameCoeff e b hW i) (key c)).trans
      (frameCoeff_sum_smul_frameSection e b hW c i),
    fun s ↦ (key _).trans (sum_frameCoeff_smul_frameSection e b hW s)⟩

variable (I F V) [FiniteDimensional ℂ F]

/-- Near every point the `𝒪`-module of holomorphic sections has a local basis with `r` elements,
where `r` is the rank of the bundle. -/
theorem exists_isLocalBasis (x : X) : ∃ (U : Opens X) (_ : x ∈ U)
    (s : Fin (finrank ℂ F) → (holomorphicSectionModule I F V).val.obj (op U)),
    IsLocalBasis (C := Opens (TopCat.of X)) (R := holomorphicStructureSheaf I X)
      (holomorphicSectionModule I F V) s :=
  ⟨⟨_, (trivializationAt F V x).open_baseSet⟩, mem_baseSet_trivializationAt F V x,
    _, isLocalBasis_frameSection _ (finBasis ℂ F) subset_rfl⟩

/-- **The `𝒪`-module of holomorphic sections of a holomorphic vector bundle of finite rank is finite
locally free.** -/
theorem isFiniteLocallyFree : SheafOfModules.isFiniteLocallyFree
    (ringCatSheaf (holomorphicStructureSheaf I X)) (holomorphicSectionModule I F V) :=
  (SheafOfModules.isFiniteLocallyFree_iff_forall_exists_isLocalBasis _).2 fun x ↦
    let ⟨U, hx, s, hs⟩ := exists_isLocalBasis I F V x
    ⟨U, hx, _, inferInstance, s, hs⟩

/-- The `𝒪`-module of holomorphic sections of a holomorphic vector bundle of finite rank is of
finite presentation. On a finite-dimensional complex manifold without boundary, `𝒪` is a coherent
sheaf of rings (`TauCeti.holomorphicStructureSheaf.isCoherentRing`), and then modules of finite
presentation are the coherent ones. -/
instance instIsFinitePresentation : (holomorphicSectionModule I F V).IsFinitePresentation :=
  (isFiniteLocallyFree I F V).2

open TopCat.Presheaf in
/-- **The rank.** The stalks of the `𝒪`-module of holomorphic sections of a holomorphic vector
bundle have the rank of the bundle. -/
theorem rank_stalk (x : TopCat.of X) :
    Module.rank ↑(stalk (C := CommRingCat.{0}) (holomorphicStructureSheaf I X).obj x)
      ↑(stalk (holomorphicSectionModule I F V).val.presheaf x) = finrank ℂ F := by
  obtain ⟨U, hx, s, hs⟩ := exists_isLocalBasis I F V x
  have : Nontrivial ↑(stalk (C := CommRingCat.{0}) (holomorphicStructureSheaf I X).obj x) :=
    inferInstanceAs (Nontrivial ((holomorphicStructureSheaf I X).presheaf.stalk x))
  rw [rank_eq_card_basis (hs.stalkBasis x hx), Fintype.card_fin]

end LocallyFree

end holomorphicSectionModule

end TauCeti
