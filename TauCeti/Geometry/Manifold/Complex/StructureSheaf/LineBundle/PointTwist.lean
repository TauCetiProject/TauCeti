/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Evaluation
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Functor
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Sections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Sheaves.Exact

/-!
# The point-twist exact sequence for holomorphic bundles

For a holomorphic vector bundle `V` on a Riemann surface and a point `p`, multiplication by the
canonical section of `𝒪(p)` induces the short exact sequence of sheaves
`0 → 𝒪(V) → 𝒪(V(p)) → V(p)_p → 0`, where the last object is the skyscraper sheaf with the
indicated fibre. The quotient map is evaluation in the fibre of the twisted bundle, and the
first map is `TauCeti.pointTwistMul` on section values.

Exactness on sections follows by division by the centred chart coordinate at `p`; the value
at `p` is filled by the divided slope. Evaluation onto the skyscraper is locally surjective,
so this is a short exact sequence of sheaves, even when evaluation on global sections is
not surjective. For a line bundle, the quotient has dimension one. This sequence is the
point-twist step in the Riemann–Roch staircase for arbitrary holomorphic line bundles.

Opposite point twists cancel: the bundle isomorphisms `V(p)(-p) ≅ V` and `V(-p)(p) ≅ V` of
`TauCeti.signedPointTwistCancelDiffeomorph` induce isomorphisms of sheaves of holomorphic sections.

The sequence API and the short-exactness proof follow
`TauCeti.holomorphicStructureSheaf.pointEvaluationSequence` and
`TauCeti.holomorphicStructureSheaf.isLimitPointEvaluationKernel` in
`TauCeti.Geometry.Manifold.Complex.StructureSheaf.Evaluation`; both kernel arguments use
`TopCat.Sheaf.isLimitKernelForkOfApp`.

## Main results

* `TauCeti.holomorphicSectionSheaf.exact_pointTwistInclusion_evaluationToSkyscraper_app`:
  exactness on sections over every open set.
* `TauCeti.holomorphicSectionSheaf.pointTwistSequence_shortExact`: the short exact sequence
  of sheaves, whose maps are multiplication by the canonical section and fibre evaluation.
* `TauCeti.holomorphicSectionSheaf.signedPointTwistCancelIso`: the cancellation of opposite point
  twists on sheaves of holomorphic sections.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.holomorphicSectionSheaf

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ω F V 𝓘(ℂ)]

local instance : IsManifold 𝓘(ℂ) ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance

/-- Multiplication by the canonical section of `𝒪(p)`, as a morphism of sheaves of holomorphic
bundle sections. -/
def pointTwistInclusion (p : X) : holomorphicSectionSheaf 𝓘(ℂ) F V ⟶
    holomorphicSectionSheaf 𝓘(ℂ) F (pointTwistCore F V p).Fiber where
  hom.app U := ModuleCat.ofHom
    { toFun s := ofContMDiff (I := 𝓘(ℂ)) (F := F)
        (V := (pointTwistCore F V p).Fiber) (fun y ↦ pointTwistMul F V p y (s y)) (by
        intro y
        -- The domain is `unop U : Opens (TopCat.of X)`, but the lemma is stated over `Opens X`;
        -- `erw` matches up to this defeq.
        erw [contMDiffAt_mk_subtype_iff (V := (pointTwistCore F V p).Fiber) _
          (fun z ↦ pointTwistMul F V p z (extendSectionByZero (toFun _ _ _ s) z))
          (fun z ↦ by rw [extendSectionByZero_apply_coe])]
        exact contMDiffAt_pointTwistMul_section
          ((contMDiff_mk_iff_extendSection _).1 (contMDiff s) y))
      -- `ofContMDiff` lands in sections over `op (unop U)`, only defeq to those over `U`,
      -- so its value lemma is applied with `erw`.
      map_add' s t := ext fun y ↦ by
        erw [ofContMDiff_apply, add_apply, add_apply, ofContMDiff_apply, ofContMDiff_apply]
        exact map_add _ _ _
      map_smul' c s := ext fun y ↦ by
        erw [ofContMDiff_apply, smul_apply, smul_apply, ofContMDiff_apply]
        exact map_smul _ _ _ }
  hom.naturality U W h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply ext
    intro y
    -- Read the naturality equation as restriction of the constructed section.
    change toFun 𝓘(ℂ) F (pointTwistCore F V p).Fiber
      (ofContMDiff _ _) y =
      toFun 𝓘(ℂ) F (pointTwistCore F V p).Fiber
        ((holomorphicSectionSheaf 𝓘(ℂ) F (pointTwistCore F V p).Fiber).obj.map h
          (ofContMDiff _ _)) y
    -- `ofContMDiff` produces sections over `op (unop _)`, only defeq to the restriction carrier.
    conv_rhs => erw [map_apply, ofContMDiff_apply]
    erw [ofContMDiff_apply, map_apply]

/-- The point-twist inclusion multiplies each value by the canonical section. -/
@[simp]
theorem pointTwistInclusion_app_apply (p : X) {U : (Opens X)ᵒᵖ}
    (s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj U) (y : U.unop) :
    (pointTwistInclusion F V p).hom.app U s y = pointTwistMul F V p y (s y) := by
  -- Unfold the `ModuleCat.ofHom` wrapper; the section lives over `op (unop U)`, hence `erw`.
  erw [pointTwistInclusion, ModuleCat.ofHom_apply, ofContMDiff_apply]

/-- The point-twist inclusion vanishes at the twist point. -/
theorem pointTwistInclusion_app_apply_self (p : X) {U : (Opens X)ᵒᵖ}
    (s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj U) (hp : p ∈ U.unop) :
    (pointTwistInclusion F V p).hom.app U s ⟨p, hp⟩ = 0 := by
  rw [pointTwistInclusion_app_apply, pointTwistMul_self]
  -- The two sides index the fibre by points of `Opens X` and `Opens (TopCat.of X)`, so the
  -- zero-application lemma is closed up to this defeq by `exact` rather than `rw`.
  exact _root_.zero_apply _

/-- The point-twist inclusion is injective on sections over every open set. -/
theorem pointTwistInclusion_app_injective (p : X) (U : Opens X) :
    Function.Injective ((pointTwistInclusion F V p).hom.app (op U)) := by
  have : PerfectSpace X := ChartedSpace.perfectSpace (H := ℂ)
  refine fun s t h ↦ eq_of_forall_ne (x := p) fun z hz ↦ ?_
  have hz' := congrArg (fun r ↦ toFun 𝓘(ℂ) F (pointTwistCore F V p).Fiber r z) h
  rw [pointTwistInclusion_app_apply, pointTwistInclusion_app_apply] at hz'
  rw [← pointTwistDiv_pointTwistMul (F := F) hz (s z), hz', pointTwistDiv_pointTwistMul hz]

/-- The point-twist inclusion is a monomorphism of holomorphic section sheaves. -/
instance pointTwistInclusion_mono (p : X) : Mono (pointTwistInclusion F V p) := by
  have (U : (Opens X)ᵒᵖ) : Mono ((pointTwistInclusion F V p).hom.app U) :=
    (ModuleCat.mono_iff_injective _).2 (pointTwistInclusion_app_injective F V p U.unop)
  have : Mono (pointTwistInclusion F V p).hom :=
    NatTrans.mono_of_mono_app (pointTwistInclusion F V p).hom
  exact Sheaf.Hom.mono_of_presheaf_mono (Opens.grothendieckTopology (TopCat.of X))
    (ModuleCat ℂ) (pointTwistInclusion F V p)

/-- **Cancellation of opposite point twists on sheaves of holomorphic sections.** The twist of
`V(±p)` at `p` with the opposite sign has the same sheaf of holomorphic sections as `V`: this is
`𝒪(V(p)(-p)) ≅ 𝒪(V)` for `s = true` and `𝒪(V(-p)(p)) ≅ 𝒪(V)` for `s = false`. It applies the fibre
isomorphisms `TauCeti.signedPointTwistCancelEquiv` to section values. -/
def signedPointTwistCancelIso (p : X) (s : Bool) :
    holomorphicSectionSheaf 𝓘(ℂ) F
        (signedPointTwistCore F (signedPointTwistCore F V p s).Fiber p (!s)).Fiber ≅
      holomorphicSectionSheaf 𝓘(ℂ) F V :=
  isoOfLinearEquiv (fun z ↦ (signedPointTwistCancelEquiv F V p s z).toLinearEquiv)
    ((signedPointTwistCancelDiffeomorph (n := ω) F V 𝓘(ℂ) p s).contMDiff.congr fun _ ↦
      (signedPointTwistCancelDiffeomorph_apply ..).symm)
    ((signedPointTwistCancelDiffeomorph (n := ω) F V 𝓘(ℂ) p s).symm.contMDiff.congr fun _ ↦
      (signedPointTwistCancelDiffeomorph_symm_apply ..).symm)

omit [IsManifold 𝓘(ℂ) 1 X] [ContMDiffVectorBundle ω F V 𝓘(ℂ)] in
/-- The cancellation isomorphism applies `TauCeti.signedPointTwistCancelEquiv` to each value. -/
@[simp]
theorem signedPointTwistCancelIso_hom_app_apply (p : X) (s : Bool) {U : (Opens X)ᵒᵖ}
    (t : (holomorphicSectionSheaf 𝓘(ℂ) F
      (signedPointTwistCore F (signedPointTwistCore F V p s).Fiber p (!s)).Fiber).obj.obj U)
    (y : U.unop) :
    (signedPointTwistCancelIso F V p s).hom.hom.app U t y =
      signedPointTwistCancelEquiv F V p s y (t y) :=
  isoOfLinearEquiv_hom_app_apply _ _ _ t y

omit [IsManifold 𝓘(ℂ) 1 X] [ContMDiffVectorBundle ω F V 𝓘(ℂ)] in
/-- The inverse of the cancellation isomorphism applies the inverse of
`TauCeti.signedPointTwistCancelEquiv` to each value. -/
@[simp]
theorem signedPointTwistCancelIso_inv_app_apply (p : X) (s : Bool) {U : (Opens X)ᵒᵖ}
    (t : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj U) (y : U.unop) :
    (signedPointTwistCancelIso F V p s).inv.hom.app U t y =
      (signedPointTwistCancelEquiv F V p s y).symm (t y) :=
  isoOfLinearEquiv_inv_app_apply _ _ _ t y

variable [CompleteSpace F]

/-- A holomorphic section of the point twist vanishing at the twist point is the product of
a holomorphic section with the canonical section, on its entire open domain. -/
theorem exists_pointTwistInclusion_app_eq (p : X) (U : Opens X)
    (t : (holomorphicSectionSheaf 𝓘(ℂ) F (pointTwistCore F V p).Fiber).obj.obj (op U))
    (ht : ∀ hp : p ∈ U, t ⟨p, hp⟩ = 0) :
    ∃ s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op U),
      (pointTwistInclusion F V p).hom.app (op U) s = t := by
  classical
  let τ := extendSectionByZero (toFun 𝓘(ℂ) F (pointTwistCore F V p).Fiber t)
  have hτ (y : U) := (contMDiff_mk_iff_extendSection _).1 (contMDiff t) y
  obtain ⟨σ, hσp, hστ⟩ : ∃ σ : ∀ z, V z,
      (∀ _hp : p ∈ U, ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω
        (fun z ↦ TotalSpace.mk' F z (σ z)) p) ∧
      ∀ z ∈ U, pointTwistMul F V p z (σ z) = τ z := by
    by_cases hp : p ∈ U
    · obtain ⟨σ, hσ, hστ⟩ := exists_contMDiffAt_pointTwistMul_eq (by simp : (ω : ℕ∞ω) ≠ 0)
        (hτ ⟨p, hp⟩) (by
          -- `t` lives over `unop (op U)`, only defeq to the `U` of `extendSectionByZero_of_mem`.
          erw [extendSectionByZero_of_mem _ hp, ht hp]
          exact (pointTwistPoleMul F V p p).map_zero)
      exact ⟨σ, fun _ ↦ hσ, fun z _ ↦ hστ z⟩
    · exact ⟨fun z ↦ pointTwistDiv F V p z (τ z), fun h ↦ (hp h).elim,
        fun z hz ↦ pointTwistMul_pointTwistDiv (F := F) (E := V)
          (fun h : z = p ↦ hp (h ▸ hz)) (τ z)⟩
  refine ⟨ofContMDiff (fun z ↦ σ z) ?_, ext fun z ↦ ?_⟩
  · intro z
    rw [contMDiffAt_mk_subtype_iff _ σ (fun _ ↦ rfl)]
    by_cases hzp : (z : X) = p
    · exact hzp ▸ hσp (hzp ▸ z.property)
    · exact contMDiffAt_of_eventually_pointTwistMul_eq hzp (hτ z)
        (Filter.mem_of_superset (U.isOpen.mem_nhds z.property) hστ)
  · -- `ofContMDiff` lands in sections over `op U`, only defeq to the carrier used here.
    erw [pointTwistInclusion_app_apply, ofContMDiff_apply]
    exact (hστ z z.property).trans (extendSectionByZero_apply_coe _ z)

variable (p : X) [∀ U : Opens (TopCat.of X), Decidable (p ∈ U)]

/-- On each open set, sections in the kernel of fibre evaluation on `V(p)` are exactly the
images of sections of `V`. -/
theorem exact_pointTwistInclusion_evaluationToSkyscraper_app (U : Opens X) :
    Function.Exact ((pointTwistInclusion F V p).hom.app (op U))
      ((evaluationToSkyscraper 𝓘(ℂ) F (pointTwistCore F V p).Fiber p).hom.app (op U)) := by
  intro t
  rw [evaluationToSkyscraper_app_eq_zero_iff]
  exact ⟨exists_pointTwistInclusion_app_eq F V p U t, by
    rintro ⟨s, rfl⟩ hp
    exact pointTwistInclusion_app_apply_self F V p s hp⟩

omit [CompleteSpace F] in
/-- Multiplication by the canonical section followed by evaluation at its zero is zero. -/
@[reassoc (attr := simp)]
theorem pointTwistInclusion_evaluationToSkyscraper :
    pointTwistInclusion F V p ≫ evaluationToSkyscraper 𝓘(ℂ) F (pointTwistCore F V p).Fiber p =
      0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  -- Identify the zero morphism of sheaves with the pointwise zero module morphism.
  change (evaluationToSkyscraper 𝓘(ℂ) F (pointTwistCore F V p).Fiber p).hom.app U
    ((pointTwistInclusion F V p).hom.app U s) = 0
  rw [evaluationToSkyscraper_app_eq_zero_iff]
  exact pointTwistInclusion_app_apply_self F V p s

/-- The point-twist complex `𝒪(V) → 𝒪(V(p)) → V(p)_p`, with skyscraper last term. -/
def pointTwistSequence : ShortComplex (TopCat.Sheaf (ModuleCat ℂ) (TopCat.of X)) :=
  ShortComplex.mk (pointTwistInclusion F V p)
    (evaluationToSkyscraper 𝓘(ℂ) F (pointTwistCore F V p).Fiber p)
    (pointTwistInclusion_evaluationToSkyscraper F V p)

omit [CompleteSpace F] in
/-- The sections of `V` form the first object of the point-twist complex. -/
@[simp]
theorem pointTwistSequence_X₁ :
    (pointTwistSequence F V p).X₁ = holomorphicSectionSheaf 𝓘(ℂ) F V := (rfl)

omit [CompleteSpace F] in
/-- The sections of `V(p)` form the middle object of the point-twist complex. -/
@[simp]
theorem pointTwistSequence_X₂ :
    (pointTwistSequence F V p).X₂ = holomorphicSectionSheaf 𝓘(ℂ) F (pointTwistCore F V p).Fiber :=
  (rfl)

omit [CompleteSpace F] in
/-- The fibre skyscraper of `V(p)` at `p` is the last object of the point-twist complex. -/
@[simp]
theorem pointTwistSequence_X₃ : (pointTwistSequence F V p).X₃ =
    skyscraperSheaf (X := TopCat.of X) p (ModuleCat.of ℂ ((pointTwistCore F V p).Fiber p)) :=
  (rfl)

-- Transport along the object equations keeps these arrow lemmas usable without exposing the def.
omit [CompleteSpace F] in
/-- The first arrow of the point-twist complex is multiplication by the canonical section. -/
@[simp]
theorem pointTwistSequence_f : (pointTwistSequence F V p).f =
    eqToHom (pointTwistSequence_X₁ F V p) ≫ pointTwistInclusion F V p ≫
      eqToHom (pointTwistSequence_X₂ F V p).symm := (rfl)

omit [CompleteSpace F] in
/-- The second arrow of the point-twist complex is evaluation at the twist point. -/
@[simp]
theorem pointTwistSequence_g : (pointTwistSequence F V p).g =
    eqToHom (pointTwistSequence_X₂ F V p) ≫
      evaluationToSkyscraper 𝓘(ℂ) F (pointTwistCore F V p).Fiber p ≫
      eqToHom (pointTwistSequence_X₃ F V p).symm := (rfl)

omit [CompleteSpace F] in
/-- The objects and maps of the point-twist sequence. -/
theorem pointTwistSequence_def : pointTwistSequence F V p =
    ShortComplex.mk (pointTwistInclusion F V p)
      (evaluationToSkyscraper 𝓘(ℂ) F (pointTwistCore F V p).Fiber p)
      (pointTwistInclusion_evaluationToSkyscraper F V p) := (rfl)

/-- **The point-twist short exact sequence** for a holomorphic vector bundle on a Riemann
surface: its quotient is the fibre skyscraper of the twisted bundle at the twist point. -/
theorem pointTwistSequence_shortExact : (pointTwistSequence F V p).ShortExact := by
  -- The definition is not exposed: unfold it so instance search finds `Mono` of the first arrow.
  rw [pointTwistSequence_def]
  have hk := TopCat.Sheaf.isLimitKernelForkOfApp _ _
    (pointTwistInclusion_evaluationToSkyscraper F V p)
    (exact_pointTwistInclusion_evaluationToSkyscraper_app F V p)
    (pointTwistInclusion_app_injective F V p)
  exact { exact := ShortComplex.exact_of_f_is_kernel _ hk }

end TauCeti.holomorphicSectionSheaf
