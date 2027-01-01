/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Module.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# Morphisms between modules of holomorphic sections are maps of vector bundles

Let `V₁` and `V₂` be holomorphic vector bundles over a complex manifold `X`, with `V₁` of finite
rank, and `𝒪` the sheaf of holomorphic functions on `X`. A holomorphic map `V₁ → V₂` which is linear
on the fibres induces an `𝒪`-linear morphism of the sheaves of holomorphic sections. We show that
every `𝒪`-linear morphism `f` arises in this way from a unique map of vector bundles
(`TauCeti.holomorphicSectionModule.homEquiv`).

The map on the fibre at `x` is determined by `f`, because every vector of `V₁ x` is the value of a
section near `x`. It exists because the value of `f s` at `x` depends only on the value of `s` at
`x`: in a local frame `t i` of `V₁` the section `s` is `∑ i, c i • t i` with holomorphic functions
`c i`, so that the value of `f s` at `x` is `∑ i, c i x • f (t i) x`. This formula also shows that
the fibre maps depend holomorphically on `x`.

The rank of `V₁` has to be finite: over a point, the morphisms are all linear maps between the model
fibres, and the maps of vector bundles are the continuous ones.

## Main declarations

* `TauCeti.holomorphicSectionModule.fiberMap`: the linear map `V₁ x → V₂ x` given by an `𝒪`-linear
  morphism, with `TauCeti.holomorphicSectionModule.fiberMap_sectionsEquiv_apply`.
* `TauCeti.holomorphicSectionModule.contMDiff_fiberMap`: these maps form a holomorphic map of the
  total spaces.
* `TauCeti.holomorphicSectionModule.homEquiv`: the bijection between holomorphic maps of vector
  bundles and `𝒪`-linear morphisms.
* `TauCeti.holomorphicSectionModule.finiteDimensional_of_iso`: a bundle whose `𝒪`-module of sections
  is isomorphic to that of a bundle of finite rank has finite rank.
* `TauCeti.holomorphicSectionModule.fiberEquiv` and
  `TauCeti.holomorphicSectionModule.nonempty_iso_iff`: two holomorphic vector bundles, one of which
  has finite rank, are isomorphic if and only if their `𝒪`-modules of holomorphic sections are.

## References

* Jean-Pierre Demailly, *Complex Analytic and Differential Geometry*, Chapter V, Sections 8 and 11.
-/

public noncomputable section

open Bundle CategoryTheory Module Opposite TopologicalSpace
open scoped ContDiff Manifold

universe v

namespace TauCeti.holomorphicSectionModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {V₁ : X → Type v} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  {V₂ : X → Type v} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂]

variable [ContMDiffVectorBundle ω F₁ V₁ I]

/-- Let `t i` be the sections of a local frame of `V₁` near `x`, and `f` an `𝒪`-linear morphism.
The value of `f s` at `x` is the linear combination of the values of the `f (t i)` whose
coefficients are the coordinates of the value of `s` at `x`. In particular it depends on `s` only
through this value. -/
theorem sectionsEquiv_app_apply_eq_sum {ι : Type*} [Fintype ι]
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂)
    (e : Trivialization F₁ (π F₁ V₁)) [MemTrivializationAtlas e] (b : Basis ι ℂ F₁)
    {U W : Opens X} (hU : (U : Set X) ⊆ e.baseSet)
    (s : (holomorphicSectionModule I F₁ V₁).val.obj (op W)) {x : X} (hxU : x ∈ U) (hxW : x ∈ W) :
    sectionsEquiv (op W) (f.val.app (op W) s) ⟨x, hxW⟩ =
      ∑ i, b.repr (e.continuousLinearMapAt ℂ x (sectionsEquiv (op W) s ⟨x, hxW⟩)) i •
        sectionsEquiv (op U) (f.val.app (op U) (e.frameSection I b hU i)) ⟨x, hxU⟩ := by
  have : FiniteDimensional ℂ F₁ := .of_basis b
  let Y : Opens X := W ⊓ U
  have hY : (Y : Set X) ⊆ e.baseSet := Set.inter_subset_right.trans hU
  let iW : Y ⟶ W := homOfLE inf_le_left
  let iU : Y ⟶ U := homOfLE inf_le_right
  let y : Y := ⟨x, hxW, hxU⟩
  let t : (holomorphicSectionModule I F₁ V₁).val.obj (op Y) :=
    (holomorphicSectionModule I F₁ V₁).val.map iW.op s
  have ht : sectionsEquiv (op Y) t y = sectionsEquiv (op W) s ⟨x, hxW⟩ :=
    sectionsEquiv_map_apply iW.op s y
  have hf (i : ι) : sectionsEquiv (op Y) (f.val.app (op Y) (e.frameSection I b hY i)) y =
      sectionsEquiv (op U) (f.val.app (op U) (e.frameSection I b hU i)) ⟨x, hxU⟩ :=
    (congrArg (fun s : (holomorphicSectionModule I F₁ V₁).val.obj (op Y) ↦
      sectionsEquiv (op Y) (f.val.app (op Y) s) y) (e.map_frameSection b hU iU i)).symm.trans
        (sectionsEquiv_app_map_apply f iU.op _ y)
  refine (sectionsEquiv_app_map_apply f iW.op s y).symm.trans ?_
  refine (congrArg (fun t ↦ sectionsEquiv (op Y) (f.val.app (op Y) t) y)
    (e.sum_frameCoeff_smul_frameSection b hY t)).symm.trans ?_
  refine (sectionsEquiv_app_sum_smul_apply _ f _ _ y).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hf i, e.frameCoeff_apply, ht]

variable [FiniteDimensional ℂ F₁]

/-- The linear map `V₁ x → V₂ x` given by an `𝒪`-linear morphism `f` between the modules of
holomorphic sections. It maps the value of a section `s` at `x` to the value of `f s`, see
`TauCeti.holomorphicSectionModule.fiberMap_sectionsEquiv_apply`. The definition uses a local frame
at `x`; `TauCeti.holomorphicSectionModule.fiberMap_apply_eq_sum` allows any other. -/
def fiberMap (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂) (x : X) :
    V₁ x →ₗ[ℂ] V₂ x :=
  let e := trivializationAt F₁ V₁ x
  let U : Opens X := ⟨e.baseSet, e.open_baseSet⟩
  ∑ i, ((finBasis ℂ F₁).coord i ∘ₗ (e.continuousLinearMapAt ℂ x).toLinearMap).smulRight
    (sectionsEquiv (op U) (f.val.app (op U) (e.frameSection I (finBasis ℂ F₁) subset_rfl i))
      ⟨x, mem_baseSet_trivializationAt F₁ V₁ x⟩)

/-- The fibre maps of `f` map the values of a section `s` to those of `f s`. -/
@[simp]
theorem fiberMap_sectionsEquiv_apply
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂)
    {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionModule I F₁ V₁).val.obj U)
    (x : ↥(unop U)) :
    fiberMap f x (sectionsEquiv U s x) = sectionsEquiv U (f.val.app U s) x := by
  refine Eq.trans ?_ (sectionsEquiv_app_apply_eq_sum f (trivializationAt F₁ V₁ (x : X))
    (finBasis ℂ F₁) (U := ⟨_, (trivializationAt F₁ V₁ (x : X)).open_baseSet⟩) subset_rfl s
    (mem_baseSet_trivializationAt F₁ V₁ (x : X)) x.property).symm
  simp [fiberMap]

/-- In a local frame the fibre map is given by the images of the vectors of the frame. -/
theorem fiberMap_apply_eq_sum {ι : Type*} [Fintype ι]
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂)
    (e : Trivialization F₁ (π F₁ V₁)) [MemTrivializationAtlas e] (b : Basis ι ℂ F₁)
    {U : Opens X} (hU : (U : Set X) ⊆ e.baseSet) {x : X} (hx : x ∈ U) (v : V₁ x) :
    fiberMap f x v = ∑ i, b.repr (e.continuousLinearMapAt ℂ x v) i •
      sectionsEquiv (op U) (f.val.app (op U) (e.frameSection I b hU i)) ⟨x, hx⟩ := by
  obtain ⟨W, hxW, s, rfl⟩ := exists_sectionsEquiv_apply_eq (I := I) (F := F₁) v
  exact (fiberMap_sectionsEquiv_apply f s ⟨x, hxW⟩).trans
    (sectionsEquiv_app_apply_eq_sum f e b hU s hx hxW)

/-- The fibre map of `f` at `x` is the only linear map which maps the value at `x` of every section
`s` near `x` to that of `f s`. -/
theorem fiberMap_eq_of_forall
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂) {x : X}
    (φ : V₁ x →ₗ[ℂ] V₂ x)
    (h : ∀ (U : Opens X) (hx : x ∈ U) (s : (holomorphicSectionModule I F₁ V₁).val.obj (op U)),
      φ (sectionsEquiv (op U) s ⟨x, hx⟩) = sectionsEquiv (op U) (f.val.app (op U) s) ⟨x, hx⟩) :
    fiberMap f x = φ :=
  LinearMap.ext fun v ↦ by
    obtain ⟨U, hx, s, rfl⟩ := exists_sectionsEquiv_apply_eq (I := I) (F := F₁) v
    exact (fiberMap_sectionsEquiv_apply f s ⟨x, hx⟩).trans (h U hx s).symm

/-- The fibre maps of an `𝒪`-linear morphism form a holomorphic map of the total spaces. -/
theorem contMDiff_fiberMap
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂) :
    ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (fiberMap f v.proj v.snd)) := by
  intro v₀
  let e := trivializationAt F₁ V₁ v₀.proj
  let b := finBasis ℂ F₁
  let U : Opens X := ⟨e.baseSet, e.open_baseSet⟩
  have hv₀ : v₀.proj ∈ U := mem_baseSet_trivializationAt F₁ V₁ v₀.proj
  have hp : ContMDiffAt (I.prod 𝓘(ℂ, F₁)) I ω (fun v : TotalSpace F₁ V₁ ↦ v.proj) v₀ :=
    contMDiffAt_proj V₁
  -- The images of the vectors of the frame, extended by zero.
  let t (i) : ∀ x, V₂ x := extendSectionByZero fun x : U ↦
    sectionsEquiv (op U) (f.val.app (op U) (e.frameSection I b subset_rfl i)) x
  have ht (i) : ContMDiffAt I (I.prod 𝓘(ℂ, F₂)) ω (fun x ↦ TotalSpace.mk' F₂ x (t i x)) v₀.proj :=
    (holomorphicSectionSheaf.contMDiff_mk_iff_extendSection _).1
      (holomorphicSectionSheaf.contMDiff _) ⟨v₀.proj, hv₀⟩
  have hc (i) : ContMDiffAt (I.prod 𝓘(ℂ, F₁)) 𝓘(ℂ) ω
      (fun v : TotalSpace F₁ V₁ ↦ b.coord i (e v).2) v₀ :=
    (b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp v₀
      ((e.contMDiffAt_iff (e.mem_source.2 hv₀)).1 contMDiffAt_id).2
  refine (ContMDiffAt.sum_sectionAlong Finset.univ (fun i v ↦ b.coord i (e v).2 • t i v.proj) hp
    fun i _ ↦ (hc i).smul_totalSpace ((ht i).comp v₀ hp)).congr_of_eventuallyEq ?_
  filter_upwards [hp.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hv₀)] with v hv
  rw [fiberMap_apply_eq_sum f e b subset_rfl hv, e.continuousLinearMapAt_apply_of_mem ℂ hv]
  simp only [t, extendSectionByZero_of_mem _ hv, Basis.coord_apply]

/-- The fibre maps of the zero morphism are zero. -/
@[simp]
theorem fiberMap_zero (x : X) :
    fiberMap (0 : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂) x = 0 :=
  fiberMap_eq_of_forall _ _ fun U hx s ↦ by
    rw [sectionsEquiv_zero_app_apply, LinearMap.zero_apply]

-- The `no_index` in this and the following `simp` lemmas is needed for `simp` to find them: the
-- type of the morphisms is indexed differently in the lemma and in a goal.
/-- The fibre maps of a sum of morphisms are the sums of the fibre maps. -/
@[simp]
theorem fiberMap_add
    (f g : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂) (x : X) :
    fiberMap (no_index (f + g)) x = fiberMap f x + fiberMap g x :=
  fiberMap_eq_of_forall _ _ fun U hx s ↦ by
    rw [sectionsEquiv_add_app_apply, LinearMap.add_apply, fiberMap_sectionsEquiv_apply f s ⟨x, hx⟩,
      fiberMap_sectionsEquiv_apply g s ⟨x, hx⟩]

/-- The fibre maps of the morphism induced by a map of vector bundles are those of this map. -/
@[simp]
theorem fiberMap_homOfLinearMap (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd))) (x : X) :
    fiberMap (homOfLinearMap φ hφ) x = φ x :=
  fiberMap_eq_of_forall _ _ fun U hx s ↦ by
    rw [sectionsEquiv_homOfLinearMap_app, holomorphicSectionSheaf.homOfLinearMap_app_apply]

/-- An `𝒪`-linear morphism is induced by its fibre maps. -/
@[simp]
theorem homOfLinearMap_fiberMap
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂) :
    homOfLinearMap (fiberMap f) (contMDiff_fiberMap f) = f :=
  hom_ext fun U s x ↦ by
    rw [sectionsEquiv_homOfLinearMap_app, holomorphicSectionSheaf.homOfLinearMap_app_apply,
      fiberMap_sectionsEquiv_apply]

variable (I F₁ V₁ F₂ V₂) in
/-- **Maps of holomorphic vector bundles are `𝒪`-linear morphisms of their modules of sections.**
If `V₁` has finite rank, then `φ ↦ (s ↦ φ ∘ s)` is a bijection from the holomorphic maps `V₁ → V₂`
which are linear on the fibres to the morphisms between the `𝒪`-modules of holomorphic sections. -/
def homEquiv :
    {φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x // ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd))} ≃
      (holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂) where
  toFun φ := homOfLinearMap φ.val φ.property
  invFun f := ⟨fiberMap f, contMDiff_fiberMap f⟩
  left_inv φ := Subtype.ext <| funext <| fiberMap_homOfLinearMap φ.val φ.property
  right_inv := homOfLinearMap_fiberMap

@[simp]
theorem homEquiv_apply
    (φ : {φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x // ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd))}) :
    DFunLike.coe (F := no_index _) (homEquiv I F₁ V₁ F₂ V₂) φ = homOfLinearMap φ.val φ.property :=
  (rfl)

@[simp]
theorem coe_homEquiv_symm_apply
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂) :
    Subtype.val (no_index ((homEquiv I F₁ V₁ F₂ V₂).symm f)) = fiberMap f :=
  (rfl)

/-- The fibre maps of the identity are the identity. -/
@[simp]
theorem fiberMap_id (x : X) :
    fiberMap (no_index (𝟙 (holomorphicSectionModule I F₁ V₁))) x = LinearMap.id :=
  fiberMap_eq_of_forall _ _ fun U hx s ↦ by
    rw [sectionsEquiv_id_app_apply, LinearMap.id_apply]

section Comp

variable [FiniteDimensional ℂ F₂] [ContMDiffVectorBundle ω F₂ V₂ I]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
  {V₃ : X → Type v} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, TopologicalSpace (V₃ x)]
  [FiberBundle F₃ V₃] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℂ (V₃ x)] [VectorBundle ℂ F₃ V₃]

/-- The fibre maps of a composite are the composites of the fibre maps. -/
@[simp]
theorem fiberMap_comp (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂)
    (g : holomorphicSectionModule I F₂ V₂ ⟶ holomorphicSectionModule I F₃ V₃) (x : X) :
    fiberMap (no_index (f ≫ g)) x = fiberMap g x ∘ₗ fiberMap f x :=
  fiberMap_eq_of_forall _ _ fun U hx s ↦ by
    rw [sectionsEquiv_comp_app_apply, LinearMap.comp_apply,
      fiberMap_sectionsEquiv_apply f s ⟨x, hx⟩, fiberMap_sectionsEquiv_apply g _ ⟨x, hx⟩]

end Comp

section Iso

variable [ContMDiffVectorBundle ω F₂ V₂ I]

/-- If the modules of holomorphic sections of two bundles over a nonempty base are isomorphic and
the first bundle has finite rank, then so has the second, because the fibre maps are onto. -/
theorem finiteDimensional_of_iso
    (f : holomorphicSectionModule I F₁ V₁ ≅ holomorphicSectionModule I F₂ V₂) (x : X) :
    FiniteDimensional ℂ F₂ := by
  have : FiniteDimensional ℂ (V₁ x) := VectorBundle.finiteDimensional ℂ F₁ V₁ x
  have hf : Function.Surjective (fiberMap f.hom x) := fun w ↦ by
    obtain ⟨U, hx, s, rfl⟩ := exists_sectionsEquiv_apply_eq (I := I) (F := F₂) w
    refine ⟨sectionsEquiv (op U) (f.inv.val.app (op U) s) ⟨x, hx⟩, ?_⟩
    rw [fiberMap_sectionsEquiv_apply f.hom _ ⟨x, hx⟩, ← sectionsEquiv_comp_app_apply, f.inv_hom_id,
      sectionsEquiv_id_app_apply]
  exact (VectorBundle.finiteDimensional_iff ℂ F₂ V₂ x).1 (.of_surjective (fiberMap f.hom x) hf)

/-- The linear equivalence `V₁ x ≃ V₂ x` given by an isomorphism between the modules of holomorphic
sections. -/
def fiberEquiv (f : holomorphicSectionModule I F₁ V₁ ≅ holomorphicSectionModule I F₂ V₂) (x : X) :
    V₁ x ≃ₗ[ℂ] V₂ x :=
  have : FiniteDimensional ℂ F₂ := finiteDimensional_of_iso f x
  .ofLinearMap (fiberMap f.hom x) (fiberMap f.inv x)
    (by rw [← fiberMap_comp, f.inv_hom_id, fiberMap_id])
    (by rw [← fiberMap_comp, f.hom_inv_id, fiberMap_id])

@[simp]
theorem toLinearMap_fiberEquiv
    (f : holomorphicSectionModule I F₁ V₁ ≅ holomorphicSectionModule I F₂ V₂) (x : X) :
    (fiberEquiv f x).toLinearMap = fiberMap f.hom x :=
  (rfl)

@[simp]
theorem fiberEquiv_apply
    (f : holomorphicSectionModule I F₁ V₁ ≅ holomorphicSectionModule I F₂ V₂) (x : X) (v : V₁ x) :
    fiberEquiv f x v = fiberMap f.hom x v :=
  (rfl)

@[simp]
theorem toLinearMap_fiberEquiv_symm [FiniteDimensional ℂ F₂]
    (f : holomorphicSectionModule I F₁ V₁ ≅ holomorphicSectionModule I F₂ V₂) (x : X) :
    (fiberEquiv f x).symm.toLinearMap = fiberMap f.inv x :=
  (rfl)

@[simp]
theorem fiberEquiv_symm_apply [FiniteDimensional ℂ F₂]
    (f : holomorphicSectionModule I F₁ V₁ ≅ holomorphicSectionModule I F₂ V₂) (x : X) (w : V₂ x) :
    (fiberEquiv f x).symm w = fiberMap f.inv x w :=
  (rfl)

variable (I F₁ V₁ F₂ V₂) in
/-- **Holomorphic vector bundles are determined by their modules of sections.** Two holomorphic
vector bundles, one of which has finite rank, are isomorphic if and only if their `𝒪`-modules of
holomorphic sections are. -/
theorem nonempty_iso_iff :
    Nonempty (holomorphicSectionModule I F₁ V₁ ≅ holomorphicSectionModule I F₂ V₂) ↔
      ∃ φ : ∀ x, V₁ x ≃ₗ[ℂ] V₂ x,
        ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
          (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)) ∧
        ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₁)) ω
          (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₁ v.proj ((φ v.proj).symm v.snd)) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨φ, hφ, hφ'⟩ ↦ ⟨isoOfLinearEquiv φ hφ hφ'⟩⟩
  cases isEmpty_or_nonempty X
  · exact ⟨isEmptyElim, fun v ↦ isEmptyElim v.proj, fun v ↦ isEmptyElim v.proj⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    have : FiniteDimensional ℂ F₂ := finiteDimensional_of_iso f x
    exact ⟨fiberEquiv f, by simpa only [fiberEquiv_apply] using contMDiff_fiberMap f.hom,
      by simpa only [fiberEquiv_symm_apply] using contMDiff_fiberMap f.inv⟩

end Iso

end TauCeti.holomorphicSectionModule
