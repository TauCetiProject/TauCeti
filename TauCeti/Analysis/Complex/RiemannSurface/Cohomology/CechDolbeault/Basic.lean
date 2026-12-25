/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Topology.Sheaves.Cech.Cocycle.Class
import TauCeti.Geometry.Manifold.PartitionOfUnity.CechSplitting
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.LocalForcing

/-!
# Čech cocycles of holomorphic sections and smooth `(0,1)`-forms

Let `V` be a holomorphic vector bundle of finite rank over a Riemann surface `X`. This file compares
Čech one-cocycles of the sheaf `𝒪(V)` of holomorphic sections with smooth `V`-valued `(0,1)`-forms
modulo the image of `∂bar` on smooth sections.

Let `U` be an open cover of `X`. A smooth partition of unity writes a cocycle `c` of `𝒪(V)` for `U`
as `c i j = g j - g i` with `g i` a smooth section of `V` over `U i`. Since `c i j` is holomorphic,
`∂bar (g i)` and `∂bar (g j)` agree on `U i ∩ U j`, so the `∂bar (g i)` glue to a global smooth
`(0,1)`-form `η`.

The complex subspace `TauCeti.cechDolbeault F V U` consists of all pairs `(c, η)` with common smooth
primitives: smooth sections `g i` over the `U i`, not necessarily from a partition of unity, with
`c i j = g j - g i` and `η = ∂bar (g i)`. The splitting above gives one such pair for each cocycle
`c`. In every such pair, `c` is a coboundary exactly when `η = ∂bar f` for a global smooth section
`f`.

Conversely, `∂bar s = η` can be solved locally, for every smooth `(0,1)`-form `η`. If
`η = ∂bar (g i)` on the members `U i` of a cover, then the differences `g j - g i` are holomorphic
and form a cocycle which corresponds to `η`. So every form corresponds to a cocycle on some cover.

These are the facts behind the Dolbeault isomorphism `H¹(X, 𝒪(V)) ≃ coker ∂bar`, which is
constructed in `TauCeti.Analysis.Complex.RiemannSurface.Cohomology.CechDolbeault.Isomorphism`.

## Main definitions

* `TauCeti.cechDolbeault F V U`: the pairs of a Čech one-cocycle of `𝒪(V)` for `U` and a smooth
  `(0,1)`-form with common smooth primitives.

## Main results

* `TopologicalSpace.IsOpenCover.exists_mem_cechDolbeault`: on a Hausdorff σ-compact surface every
  cocycle corresponds to some form.
* `TauCeti.exists_pointOpenCover_mem_cechDolbeault`: on a Hausdorff surface every form corresponds
  to some cocycle, on some cover.
* `TopologicalSpace.IsOpenCover.exists_d₀₁_eq_iff_mem_range_dbarSmoothL`: of a cocycle and a form
  which correspond, the first is a coboundary exactly when the second is `∂bar` of a smooth section.
* `TauCeti.cocyclesMap₁_mem_cechDolbeault`: the correspondence is stable under refinement of the
  cover.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §15 (Theorem 15.14, Dolbeault's theorem for
  the structure sheaf).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 2.6.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace TauCeti.Topology
  TauCeti.Topology.CechOne
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

universe u v w

namespace TauCeti

open SmoothAlmostComplexStructure

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : X → Type v} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]

local instance instVectorBundleRealCechDolbeault : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instContMDiffVectorBundleRealCechDolbeault :
    ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ))

variable {ι : Type w} {U : ι → Opens (TopCat.of X)}

/-! ### Cocycles and forms with common primitives -/

variable (F V U) in
/-- **The Čech–Dolbeault correspondence.** The complex subspace of pairs `(c, η)` of a Čech
one-cocycle `c` of holomorphic sections of `V` for `U` and a smooth `(0,1)`-form `η` with values in
`V` which have common smooth primitives: sections `g i` of `V`, smooth on `U i`, with
`c i j = g j - g i` on `U i ∩ U j` and `η = ∂bar (g i)` on `U i`. -/
def cechDolbeault :
    Submodule ℂ (cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U ×
      smoothZeroOneSections F V) where
  carrier := {p | ∃ g : ι → Π x, V x,
    (∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% (g i)) (U i)) ∧
    (∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), p.1.val i j ⟨x, hi, hj⟩ = g j x - g i x) ∧
    ∀ i, ∀ x ∈ U i, p.2.val x = dbarSection ℂ F (g i) x}
  zero_mem' := by
    refine ⟨fun _ ↦ 0, fun i ↦ (contMDiff_zeroSection ℝ V).contMDiffOn, fun i j x hi hj ↦ ?_,
      fun i x _ ↦ ?_⟩
    · simp
    · simpa using ContMDiffSection.dbarSmoothL_apply (F := F) (V := V) 0 x
  add_mem' := by
    rintro ⟨c, η⟩ ⟨c', η'⟩ ⟨g, hg, hc, hη⟩ ⟨g', hg', hc', hη'⟩
    refine ⟨g + g', fun i ↦ (hg i).add_section (hg' i), fun i j x hi hj ↦ ?_, fun i x hx ↦ ?_⟩
    · simp [hc i j x hi hj, hc' i j x hi hj, add_sub_add_comm]
    · have hU := (U i).isOpen.mem_nhds hx
      simp [hη i x hx, hη' i x hx, isRealCauchyRiemannOperator_dbarSection.add
        (((hg i).mdifferentiableOn (by simp)).mdifferentiableAt hU)
        (((hg' i).mdifferentiableOn (by simp)).mdifferentiableAt hU)]
  smul_mem' := by
    rintro a ⟨c, η⟩ ⟨g, hg, hc, hη⟩
    refine ⟨a • g, fun i ↦ contMDiffOn_const.smul_totalSpace (hg i), fun i j x hi hj ↦ ?_,
      fun i x hx ↦ ?_⟩
    · simp [hc i j x hi hj, smul_sub]
    · simp [hη i x hx, isComplexLinearOperator_dbarSection.map_smul a
        (((hg i).mdifferentiableOn (by simp)).mdifferentiableAt ((U i).isOpen.mem_nhds hx))]

/-- A cocycle `c` and a form `η` correspond when there are sections `g i`, smooth on `U i`, with
`c i j = g j - g i` on `U i ∩ U j` and `η = ∂bar (g i)` on `U i`. -/
theorem mem_cechDolbeault_iff {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U}
    {η : smoothZeroOneSections F V} :
    (c, η) ∈ cechDolbeault F V U ↔ ∃ g : ι → Π x, V x,
      (∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% (g i)) (U i)) ∧
      (∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), c.val i j ⟨x, hi, hj⟩ = g j x - g i x) ∧
      ∀ i, ∀ x ∈ U i, η.val x = dbarSection ℂ F (g i) x :=
  Iff.rfl

/-- Near `x`, let `σ'` be the sum of `σ` and a holomorphic section. If `σ` is real differentiable at
`x`, then `σ'` and `σ` have the same `∂bar` at `x`. -/
private theorem dbarSection_eq_of_eventuallyEq_add {W : Opens X} {σ σ' : Π x, V x} {x : X}
    (hx : x ∈ W) (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (T% σ) x)
    (s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op W))
    (h : ∀ᶠ y in 𝓝 x, σ' y = σ y + extendSectionByZero s y) :
    dbarSection ℂ F σ' x = dbarSection ℂ F σ x := by
  have hD := isRealCauchyRiemannOperator_dbarSection (E := ℂ) (F := F) (V := V)
  have hW := W.isOpen.mem_nhds hx
  have hs := ((holomorphicSectionSheaf.contMDiffOn_real_extendSectionByZero (n := 1)
    s).mdifferentiableOn one_ne_zero).mdifferentiableAt hW
  rw [hD.apply_eq_of_eventuallyEq (σ' := σ + extendSectionByZero s)
    (mdifferentiableAt_add_section hσ hs) h, hD.add hσ hs,
    (((holomorphicSectionSheaf.contMDiffOn_extendSectionByZero s).mdifferentiableOn
      (by simp)).mdifferentiableAt hW).dbarSection_eq_zero, add_zero]

/-- **Every cocycle corresponds to a form.** On a Hausdorff σ-compact Riemann surface, for every
Čech one-cocycle `c` of holomorphic sections of `V` there are a smooth `(0,1)`-form `η` and smooth
sections `g i` over the members of the cover with `c i j = g j - g i` and `η = ∂bar (g i)`. -/
theorem _root_.TopologicalSpace.IsOpenCover.exists_mem_cechDolbeault [T2Space X]
    [SigmaCompactSpace X] (hU : IsOpenCover U)
    (c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U) :
    ∃ η, (c, η) ∈ cechDolbeault F V U := by
  have hD := isRealCauchyRiemannOperator_dbarSection (E := ℂ) (F := F) (V := V)
  have hcu {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
      extendSectionByZero (c.val i j) x = c.val i j ⟨x, hi, hj⟩ :=
    extendSectionByZero_of_mem _ (⟨hi, hj⟩ : x ∈ U i ⊓ U j)
  obtain ⟨g, hg, hcg⟩ := exists_contMDiffOn_section_eq_sub_of_cocycle (I := 𝓘(ℝ, ℂ)) (n := ⊤)
    (fun i ↦ (U i).isOpen) hU.iSup_set_eq_univ
    (ξ := fun i j ↦ extendSectionByZero (c.val i j))
    (fun i j ↦ holomorphicSectionSheaf.contMDiffOn_real_extendSectionByZero _) fun i j k x hx ↦ by
      rw [hcu hx.1.1 hx.1.2, hcu hx.1.2 hx.2, hcu hx.1.1 hx.2]
      exact holomorphicSectionSheaf.cocycle_apply_add c i j k x hx.1.1 hx.1.2 hx.2
  -- Near a point of `U i ∩ U j`, `g j = g i + c i j` and `∂bar (c i j) = 0`.
  have hglue {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
      dbarSection ℂ F (g j) x = dbarSection ℂ F (g i) x := by
    have hx : x ∈ U i ⊓ U j := ⟨hi, hj⟩
    refine dbarSection_eq_of_eventuallyEq_add hx
      (((hg i).mdifferentiableOn (by simp)).mdifferentiableAt ((U i).isOpen.mem_nhds hi))
      (c.val i j) ?_
    filter_upwards [(U i ⊓ U j).isOpen.mem_nhds hx] with y hy
    rw [hcg i j y hy, add_sub_cancel]
  have hsmooth (k : ι) : ContMDiffCovariantDerivativeOn F ∞ (dbarSection ℂ F (V := V)) (U k) :=
    hD.contMDiffCovariantDerivativeOn_mono_of_isOpen
      (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) (U k).isOpen (subset_univ _)
  choose i hi using hU.exists_mem
  refine ⟨⟨⟨fun x ↦ dbarSection ℂ F (g (i x)) x, fun x ↦ ?_⟩,
    mem_smoothZeroOneSections_iff.2 fun x ↦ hD.isZeroOneForm _ x⟩,
    mem_cechDolbeault_iff.2 ⟨g, hg, fun j k x hj hk ↦ ?_, fun j x hj ↦ hglue hj (hi x)⟩⟩
  · refine (((hsmooth (i x)).contMDiff (hg (i x))).congr fun y hy ↦ ?_).contMDiffAt
      ((U (i x)).isOpen.mem_nhds (hi x))
    rw [hglue hy (hi y)]
  · rw [← hcu hj hk, hcg j k x ⟨hj, hk⟩]

/-- If a coboundary corresponds to a form `η`, then `η = ∂bar f` for a global smooth section `f`:
the smooth primitives of the coboundary, minus its holomorphic ones, glue to `f`. -/
private theorem mem_range_dbarSmoothL_of_d₀₁_eq (hU : IsOpenCover U)
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} {η : smoothZeroOneSections F V}
    (h : (c, η) ∈ cechDolbeault F V U) {a : ∀ i, (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj
      (op (U i))} (ha : d₀₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U a = c) :
    η ∈ (dbarSmoothL F V).range := by
  obtain ⟨g, hg, hc, hη⟩ := mem_cechDolbeault_iff.1 h
  have hga {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
      g j x - a j ⟨x, hj⟩ = g i x - a i ⟨x, hi⟩ := by
    have h := hc i j x hi hj
    rw [← ha, d₀₁_apply, holomorphicSectionSheaf.sub_apply, holomorphicSectionSheaf.map_apply,
      holomorphicSectionSheaf.map_apply] at h
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact h.symm
  choose i hi using hU.exists_mem
  have hU' (x : X) : (U (i x) : Set X) ∈ 𝓝 x := (U (i x)).isOpen.mem_nhds (hi x)
  have hloc (x : X) : ∀ᶠ y in 𝓝 x,
      g (i y) y - a (i y) ⟨y, hi y⟩ = (g (i x) - extendSectionByZero (a (i x))) y := by
    filter_upwards [hU' x] with y hy
    rw [Pi.sub_apply, extendSectionByZero_of_mem _ hy, hga hy (hi y)]
  have hsmooth (x : X) := ((hg (i x)).sub_section
    (holomorphicSectionSheaf.contMDiffOn_real_extendSectionByZero (a (i x)))).contMDiffAt (hU' x)
  obtain ⟨f, hf⟩ : ∃ f : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, ∀ x, f x = g (i x) x - a (i x) ⟨x, hi x⟩ :=
    ⟨⟨fun x ↦ g (i x) x - a (i x) ⟨x, hi x⟩, fun x ↦ (hsmooth x).congr_of_eventuallyEq
      ((hloc x).mono fun y hy ↦ congrArg (TotalSpace.mk' F y) hy)⟩, fun _ ↦ rfl⟩
  refine ⟨f, Subtype.ext (ContMDiffSection.ext fun x ↦ ?_)⟩
  rw [f.dbarSmoothL_apply, hη (i x) x (hi x)]
  -- Near `x`, `g (i x) = f + a (i x)`.
  refine (dbarSection_eq_of_eventuallyEq_add (hi x) ((f.contMDiff x).mdifferentiableAt (by simp))
    (a (i x)) ((hloc x).mono fun y hy ↦ ?_)).symm
  rw [hf, hy, Pi.sub_apply, sub_add_cancel]

/-- A section of `V` which is smooth over an open set `W` and has `∂bar = 0` there is a holomorphic
section over `W`. -/
theorem holomorphicSectionSheaf.exists_apply_eq_of_dbarSection_eq_zero {W : Opens (TopCat.of X)}
    {σ : Π x, V x} (hσ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% σ) W)
    (h : ∀ x ∈ W, dbarSection ℂ F σ x = 0) :
    ∃ s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op W), ∀ x hx, s ⟨x, hx⟩ = σ x := by
  have hhol : ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω (T% σ) W :=
    MDifferentiableOn.contMDiffOn (fun x hx ↦ ((dbarSection_eq_zero_iff
      ((hσ.mdifferentiableOn (by simp)).mdifferentiableAt (W.isOpen.mem_nhds hx))).1
        (h x hx)).mdifferentiableWithinAt) W.isOpen
  exact ⟨holomorphicSectionSheaf.ofContMDiff (fun x : W ↦ σ x) fun x ↦
    (contMDiffAt_mk_subtype_iff _ σ (fun _ ↦ rfl) x).2
      (hhol.contMDiffAt (W.isOpen.mem_nhds x.property)),
    fun _ _ ↦ holomorphicSectionSheaf.ofContMDiff_apply _ _ _⟩

/-- If a cocycle corresponds to `∂bar f` for a global smooth section `f`, then it is a coboundary:
its smooth primitives become holomorphic after subtracting `f`. -/
private theorem exists_d₀₁_eq_of_mem_cechDolbeault_dbarSmoothL
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} {f : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯}
    (h : (c, dbarSmoothL F V f) ∈ cechDolbeault F V U) :
    ∃ a, d₀₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U a = c := by
  obtain ⟨g, hg, hc, hη⟩ := mem_cechDolbeault_iff.1 h
  choose a ha using fun i ↦ holomorphicSectionSheaf.exists_apply_eq_of_dbarSection_eq_zero
    ((hg i).sub_section f.contMDiff.contMDiffOn) fun x hx ↦ by
      rw [isRealCauchyRiemannOperator_dbarSection.sub
        (((hg i).mdifferentiableOn (by simp)).mdifferentiableAt ((U i).isOpen.mem_nhds hx))
        ((f.contMDiff x).mdifferentiableAt (by simp)), ← hη i x hx,
        ContMDiffSection.dbarSmoothL_apply, sub_self]
  refine ⟨a, funext fun i ↦ funext fun j ↦ holomorphicSectionSheaf.ext fun x ↦ ?_⟩
  rw [d₀₁_apply, holomorphicSectionSheaf.sub_apply, holomorphicSectionSheaf.map_apply,
    holomorphicSectionSheaf.map_apply]
  refine (congrArg₂ _ (ha j x x.property.2) (ha i x x.property.1)).trans ?_
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
  exact (hc i j x x.property.1 x.property.2).symm

/-- **Coboundaries correspond to exact forms.** If a Čech one-cocycle `c` of holomorphic sections of
`V` corresponds to a smooth `(0,1)`-form `η`, then `c` is a coboundary exactly when `η` is `∂bar` of
a global smooth section. -/
theorem _root_.TopologicalSpace.IsOpenCover.exists_d₀₁_eq_iff_mem_range_dbarSmoothL
    (hU : IsOpenCover U) {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U}
    {η : smoothZeroOneSections F V} (h : (c, η) ∈ cechDolbeault F V U) :
    (∃ a, d₀₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U a = c) ↔ η ∈ (dbarSmoothL F V).range :=
  ⟨fun ⟨_, ha⟩ ↦ mem_range_dbarSmoothL_of_d₀₁_eq hU h ha,
    fun ⟨_, hf⟩ ↦ exists_d₀₁_eq_of_mem_cechDolbeault_dbarSmoothL (hf ▸ h)⟩

/-! ### Restriction to a finer cover -/

/-- **The correspondence is stable under refinement.** If a cocycle `c` for `U` corresponds to a
form `η`, then so does the restriction of `c` along any refinement of `U`. -/
theorem cocyclesMap₁_mem_cechDolbeault {κ : Type w} {W : κ → Opens (TopCat.of X)}
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U)
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} {η : smoothZeroOneSections F V}
    (h : (c, η) ∈ cechDolbeault F V U) : (cocyclesMap₁ φ c, η) ∈ cechDolbeault F V W := by
  obtain ⟨g, hg, hc, hη⟩ := mem_cechDolbeault_iff.1 h
  have hle (k : κ) : W k ≤ U (φ.f k) := leOfHom (φ.φ k)
  refine mem_cechDolbeault_iff.2 ⟨fun k ↦ g (φ.f k), fun k ↦ (hg _).mono (hle k),
    fun k l x hk hl ↦ ?_, fun k x hx ↦ hη _ x (hle k hx)⟩
  rw [cocyclesMap₁_apply_coe, cochainsMap₁_apply, holomorphicSectionSheaf.map_apply]
  exact hc _ _ x (hle k hk) (hle l hl)

/-! ### From forms to cocycles -/

/-- If smooth sections `g i` over the members of `U` all have the same `∂bar`, a smooth
`(0,1)`-form `η`, then their differences `g j - g i` form a cocycle of holomorphic sections, which
corresponds to `η`. -/
theorem exists_mem_cechDolbeault_of_dbarSection_eq {g : ι → Π x, V x}
    (hg : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% (g i)) (U i))
    {η : smoothZeroOneSections F V} (hη : ∀ i, ∀ x ∈ U i, dbarSection ℂ F (g i) x = η.val x) :
    ∃ c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U, (c, η) ∈ cechDolbeault F V U := by
  have hd (i : ι) {x : X} (hx : x ∈ U i) :=
    ((hg i).mdifferentiableOn (by simp)).mdifferentiableAt ((U i).isOpen.mem_nhds hx)
  choose c hc using fun i j ↦ holomorphicSectionSheaf.exists_apply_eq_of_dbarSection_eq_zero
    (W := U i ⊓ U j) (((hg j).mono inf_le_right).sub_section ((hg i).mono inf_le_left))
      fun x hx ↦ by
        rw [isRealCauchyRiemannOperator_dbarSection.sub (hd j hx.2) (hd i hx.1), hη j x hx.2,
          hη i x hx.1, sub_self]
  have hcoc : c ∈ cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U := by
    refine (mem_cocycles₁_iff _ _).2 fun i j k ↦ holomorphicSectionSheaf.ext fun x ↦ ?_
    simp only [holomorphicSectionSheaf.add_apply, holomorphicSectionSheaf.sub_apply,
      holomorphicSectionSheaf.map_apply, holomorphicSectionSheaf.zero_apply, Opens.inclusion]
    refine (congrArg₂ _ (congrArg₂ _ (hc j k _ _) (hc i k _ _)) (hc i j _ _)).trans ?_
    simp only [Pi.sub_apply]
    abel
  exact ⟨⟨c, hcoc⟩, mem_cechDolbeault_iff.2
    ⟨g, hg, fun i j x hi hj ↦ hc i j x ⟨hi, hj⟩, fun i x hx ↦ (hη i x hx).symm⟩⟩

/-- **Every form corresponds to a cocycle.** On a Hausdorff Riemann surface, every smooth
`(0,1)`-form with values in `V` corresponds to a Čech one-cocycle of holomorphic sections of `V`, on
a cover on whose members the form is `∂bar` of smooth sections. -/
theorem exists_pointOpenCover_mem_cechDolbeault [T2Space X] (η : smoothZeroOneSections F V) :
    ∃ (W : PointOpenCover (TopCat.of X))
      (c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W.opens),
      (c, η) ∈ cechDolbeault F V W.opens := by
  choose s _ _ _ hs using fun x : X ↦
    exists_contMDiffSection_eventually_dbarSection_eq η isOpen_univ (mem_univ x) 0
  choose N hN hNo hxN using fun x ↦ eventually_nhds_iff.1 (hs x)
  let W : PointOpenCover (TopCat.of X) := ⟨fun x ↦ ⟨N x, hNo x⟩, hxN⟩
  obtain ⟨c, hc⟩ := exists_mem_cechDolbeault_of_dbarSection_eq (U := W.opens)
    (g := fun x ↦ ⇑(s x)) (fun x ↦ (s x).contMDiff.contMDiffOn) hN
  exact ⟨W, c, hc⟩

end TauCeti
