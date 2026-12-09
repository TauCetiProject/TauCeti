/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.Bergman.Cochains
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.Bergman.Lifting
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.DolbeaultGluing
import TauCeti.Analysis.Fredholm.Schwartz
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Finiteness of holomorphic Čech `H¹` of a chart cover

Let `X` be a Riemann surface with a finite family of holomorphic charts `e i`, and let
`W'' ≤ W' ≤ W` be three families of opens with `closure (W'' i) ⊆ W' i`, `closure (W' i) ⊆ W i`,
and `closure (W i)` compact inside a coordinate disc `U i` of `e i`. Cocycles are taken in the
frames of a line bundle with holomorphic overlap scalars `g`, as in
`TauCeti.RiemannSurface.ChartBergman`; the structure sheaf is `g = 1`.

The middle projection of the compatible triples `(ξ, ξ', η)` (with `ξ' = ξ + δη` on `W''`) onto
the square-integrable cocycles on `W'` is surjective (`ChartBergman.middleProjection_surjective`),
and restriction of square-integrable cocycles from `W` to `W'` is compact
(`ChartBergman.isCompactOperator_restrictCocycles₁`). By Schwartz's lemma
(`ContinuousLinearMap.exists_finset_forall_eq_add_sub_of_surjective_of_isCompactOperator`),
finitely many cocycles span modulo the cocycles `ξ' - ξ|W'`, and on `W''` each of these is the
coboundary `δη`. Hence:

* `ChartBergman.exists_finset_forall_cocycles₁_eq_add_smul_sub`: finitely many square-integrable
  cocycles on `W'` span all square-integrable cocycles on `W'`, restricted to `W''`, up to
  coboundaries of square-integrable zero-cochains on `W''`.
* `ChartBergman.exists_finset_forall_cocycle_eq_add_smul_sub`: when the `W'' i` cover `X`, the
  same finitely many cocycles span every holomorphic Čech `1`-cocycle on the `W''`, with no
  integrability assumption, up to holomorphic coboundaries on `W''`. So the holomorphic Čech `H¹`
  of the cover `W''`, for the structure sheaf or for a line bundle with these frames, is finite
  dimensional.
* `ChartBergman.finite_homology_one_cechComplex_holomorphicSectionSheaf`: for a holomorphic line
  bundle, with `g i j` the transition scalars `Bundle.Trivialization.scalarCoordChange` between
  holomorphic frames on discs inside their base sets, the native Čech `H¹` of the sheaf of
  holomorphic sections on the cover `W''` is finitely generated. Native cocycles are read in the
  frames, and realized square-integrable cocycles are native cocycles
  (`ChartBergman.toBundleSections₁_mem_cocycles₁_iff`).

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §14 (Theorem 14.9).
-/

public noncomputable section

open Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold

universe u

namespace TauCeti.RiemannSurface.ChartBergman

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] {ι : Type*} [Finite ι]
  {e : ι → OpenPartialHomeomorph X ℂ} {W W' W'' : ι → Opens X}
  {U : ι → Set X} {c : ι → ℂ} {R : ι → ℝ≥0∞}

/-- **Finiteness of Bergman `H¹`** (Forster 14.9). Let `closure (W'' i) ⊆ W' i`,
`closure (W' i) ⊆ W i`, and `closure (W i)` compact inside the coordinate disc `U i`, with the
`W' i` covering `X`. Then finitely many square-integrable cocycles `s` on `W'` span all of them up
to coboundaries on `W''`: every square-integrable cocycle `ξ` on `W'` is `b + δη` on the overlaps
of `W''`, for some `b` in the span of `s` and some square-integrable zero-cochain `η` on `W''`. -/
theorem exists_finset_forall_cocycles₁_eq_add_smul_sub
    (g : ι → ι → X → ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hW : ∀ i, (W i : Set X) ⊆ (e i).source)
    (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hU : ∀ i, U i = (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hKW : ∀ i, IsCompact (closure (W i : Set X)))
    (hWU : ∀ i, closure (W i : Set X) ⊆ U i) (hcov : IsOpenCover W')
    (hW'W : ∀ i, closure (W' i : Set X) ⊆ W i)
    (hIW : ∀ i, closure (W'' i : Set X) ⊆ W' i)
    (hg : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g i j) (U i ∩ U j))
    (hg_one : ∀ i, ∀ x ∈ W' i, g i i x = 1)
    (hg_mul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x) :
    ∃ s : Finset (cocycles₁ g (subset_source_of_le hW fun i ↦ subset_closure.trans (hW'W i))),
      ∀ ξ : cocycles₁ g (subset_source_of_le hW fun i ↦ subset_closure.trans (hW'W i)),
        ∃ b ∈ Submodule.span ℂ (s : Set (cocycles₁ g
            (subset_source_of_le hW fun i ↦ subset_closure.trans (hW'W i)))),
          ∃ η : (i : ι) → bergmanSpace ℂ ((e i).imageOpens (W'' i)),
            ∀ i j, ∀ x ∈ W'' i ⊓ W'' j,
              WeightedBergmanSpace.representative (ξ.val i j) (e i x) =
                WeightedBergmanSpace.representative (b.val i j) (e i x) +
                  g i j x • WeightedBergmanSpace.representative (η j) (e j x) -
                    WeightedBergmanSpace.representative (η i) (e i x) := by
  have := Fintype.ofFinite ι
  have h' (i : ι) : W' i ≤ W i := subset_closure.trans (hW'W i)
  have h'' (i : ι) : W'' i ≤ W' i := subset_closure.trans (hIW i)
  have hKW' (i : ι) : IsCompact (closure (W' i : Set X)) :=
    (hKW i).of_isClosed_subset isClosed_closure ((hW'W i).trans subset_closure)
  -- Schwartz's lemma: the middle projection is onto and `ξ ↦ ξ|W'` is compact, so finitely many
  -- cocycles span modulo the cocycles `ξ' - ξ|W'` of the compatible triples `(ξ, ξ', η)`.
  have hK :
      IsCompactOperator ((restrictCocycles₁ g hW h').comp (outerProjection g hW h' h'')) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_restrictCocycles₁ g hW hKW' hW'W).comp_clm _
  -- Explicit instances: instance search through these imported subtypes does not unify.
  have : CompleteSpace (compatibleTriples g hW h' h'') :=
    completeSpace_compatibleTriples g hW h' h''
  have : CompleteSpace (cocycles₁ g (subset_source_of_le hW h')) := completeSpace_cocycles₁ g _
  obtain ⟨s, hs⟩ :=
    ContinuousLinearMap.exists_finset_forall_eq_add_sub_of_surjective_of_isCompactOperator (𝕜 := ℂ)
      (E := compatibleTriples g hW h' h'') (F := cocycles₁ g (subset_source_of_le hW h'))
      (middleProjection g hW h' h'')
      ((restrictCocycles₁ g hW h').comp (outerProjection g hW h' h''))
      (middleProjection_surjective g he hW h' hR hU hKW hWU hcov hIW hg hg_one hg_mul) hK
  refine ⟨s, fun ξ ↦ ?_⟩
  obtain ⟨b, hb, t, rfl⟩ := hs ξ
  obtain ⟨-, -, ht⟩ := (mem_compatibleTriples_iff g hW h' h'').mp t.property
  -- On `W''`, `ξ' - ξ|W' = δη` for the compatible triple `t = (ξ, ξ', η)`.
  refine ⟨b, hb, t.val.2.2, fun i j x hx ↦ ?_⟩
  have hx' := (e i).map_mem_imageOpens (hW i (h' i (h'' i hx.1))) (V := W' i ⊓ W' j)
    ⟨h'' i hx.1, h'' j hx.2⟩
  simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, coe_middleProjection, coe_restrictCocycles₁,
    coe_outerProjection, restrictCochains₁_apply, WeightedBergmanSpace.representative_add _ _ hx',
    WeightedBergmanSpace.representative_sub _ _ hx', BergmanSpace.representative_restrict _ _ hx',
    ht i j x hx, smul_eq_mul]
  ring

/-- **Finiteness of holomorphic Čech `H¹` of a chart cover** (Forster 14.9). Let
`closure (W'' i) ⊆ W' i`, `closure (W' i) ⊆ W i`, and `closure (W i)` compact inside the coordinate
disc `U i`, with the `W'' i` covering `X`. Then finitely many square-integrable cocycles `s` on
`W'` span the holomorphic Čech `1`-cocycles of the cover `W''` up to holomorphic coboundaries:
every holomorphic `ζ` on the `W'' i ⊓ W'' j` with `ζ i j + g i j • ζ j k = ζ i k` is
`b + δη` there, for some `b` in the span of `s` and holomorphic `η i` on `W'' i`. No integrability
or boundedness of `ζ` is assumed. -/
theorem exists_finset_forall_cocycle_eq_add_smul_sub
    (g : ι → ι → X → ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hW : ∀ i, (W i : Set X) ⊆ (e i).source)
    (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hU : ∀ i, U i = (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hKW : ∀ i, IsCompact (closure (W i : Set X)))
    (hWU : ∀ i, closure (W i : Set X) ⊆ U i)
    (hW'W : ∀ i, closure (W' i : Set X) ⊆ W i)
    (hIW : ∀ i, closure (W'' i : Set X) ⊆ W' i) (hcov : IsOpenCover W'')
    (hg : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g i j) (U i ∩ U j))
    (hg_one : ∀ i, ∀ x ∈ W' i, g i i x = 1)
    (hg_mul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x) :
    ∃ s : Finset (cocycles₁ g (subset_source_of_le hW fun i ↦ subset_closure.trans (hW'W i))),
      ∀ ζ : ι → ι → X → ℂ, (∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ζ i j) (W'' i ⊓ W'' j)) →
        (∀ i j k, ∀ x ∈ W'' i ⊓ W'' j ⊓ W'' k, ζ i j x + g i j x • ζ j k x = ζ i k x) →
        ∃ b ∈ Submodule.span ℂ (s : Set (cocycles₁ g
            (subset_source_of_le hW fun i ↦ subset_closure.trans (hW'W i)))),
          ∃ η : ι → X → ℂ, (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (η i) (W'' i)) ∧
            ∀ i j, ∀ x ∈ W'' i ⊓ W'' j,
              ζ i j x = WeightedBergmanSpace.representative (b.val i j) (e i x) +
                g i j x • η j x - η i x := by
  have h' (i : ι) : W' i ≤ W i := subset_closure.trans (hW'W i)
  have h'' (i : ι) : W'' i ≤ W' i := subset_closure.trans (hIW i)
  have hcov' : IsOpenCover W' :=
    IsOpenCover.mk (top_unique (hcov.iSup_eq_top ▸ iSup_mono h''))
  obtain ⟨s, hs⟩ := exists_finset_forall_cocycles₁_eq_add_smul_sub g he hW hR hU hKW hWU hcov'
    hW'W hIW hg hg_one hg_mul
  refine ⟨s, fun ζ hζ hζc ↦ ?_⟩
  have : CompactSpace X := by
    refine ⟨(isCompact_iUnion hKW).of_isClosed_subset isClosed_univ fun x _ ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcov.exists_mem x
    exact mem_iUnion.mpr ⟨i, subset_closure (h' i (h'' i hi))⟩
  -- Extend `ζ` to a holomorphic cocycle `ζ'` on the discs `U i`, up to a coboundary on `W''`.
  obtain ⟨ζ', η₀, hζ', hζ'c, hη₀, hζη₀, -⟩ :=
    exists_mdifferentiableOn_cocycle_eq_add_smul_sub_of_chart_eball he hR hU
      (V := fun i ↦ (W'' i : Set X)) (fun i ↦ (W'' i).isOpen)
      (fun i x hx ↦ hWU i (subset_closure (h' i (h'' i hx)))) hcov.iSup_set_eq_univ hg
      (fun i x hx ↦ hg_one i x (h'' i hx)) hg_mul hζ hζc
  -- Its restriction to `W'` is a square-integrable cocycle, which `s` spans modulo `δ`.
  have hKW' (i : ι) : IsCompact (closure (W' i : Set X)) :=
    (hKW i).of_isClosed_subset isClosed_closure ((hW'W i).trans subset_closure)
  obtain ⟨Z, hZc, hZ⟩ := exists_cocycle_representative_eq g he hKW'
    (fun i ↦ (hW'W i).trans (subset_closure.trans (hWU i))) (fun i ↦ (hW'W i).trans (hW i))
    ζ' hζ' hζ'c
  obtain ⟨b, hb, η, hbη⟩ := hs ⟨Z, hZc⟩
  refine ⟨b, hb, fun i ↦ WeightedBergmanSpace.representative (η i) ∘ e i - η₀ i, fun i ↦ ?_,
    fun i j x hx ↦ ?_⟩
  · exact (mdifferentiableOn_representative_comp_chart (he i)
      (fun x hx ↦ hW i (h' i (h'' i hx))) (η i)).sub (hη₀ i)
  · have hZx := hZ i j x ⟨h'' i hx.1, h'' j hx.2⟩
    have hbx := hbη i j x hx
    have hζx := hζη₀ i j x hx
    simp only [Pi.sub_apply, Function.comp_apply, smul_eq_mul] at hbx hζx ⊢
    linear_combination -hζx - hZx + hbx

end TauCeti.RiemannSurface.ChartBergman

/-! ### Holomorphic line bundles -/

open Bundle CategoryTheory

namespace TauCeti.RiemannSurface.ChartBergman

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ω F V 𝓘(ℂ)]
  {ι : Type} (τ : ι → Trivialization F (π F V)) [∀ i, (τ i).IsLinear ℂ]
  (q : ι → F ≃L[ℂ] ℂ)
  (hτa : ∀ i, (τ i).toOpenPartialHomeomorph ∈
    (contMDiffFiberwiseLinear X F 𝓘(ℂ) ω).maximalAtlas (TotalSpace F V))
  {e : ι → OpenPartialHomeomorph X ℂ} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
  {W W' W'' : ι → Opens X}

omit [IsManifold 𝓘(ℂ) 1 X] in
include hτa in
/-- The frame coordinates of a native Čech one-cocycle of `𝒪(L)` on a family `W` inside the base
sets of the frames, extended by zero off the overlaps, are holomorphic functions on the overlaps
satisfying the twisted cocycle identity `ζ i j + g i j • ζ j k = ζ i k`, where `g i j` converts
coordinates in the frame of `j` into the frame of `i`. -/
private theorem exists_mdifferentiableOn_eq_of_mem_cocycles₁
    (hτ : ∀ i, (W i : Set X) ⊆ (τ i).baseSet)
    (z : Topology.CechOne.cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W) :
    ∃ ζ : ι → ι → X → ℂ, (∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ζ i j) (W i ⊓ W j)) ∧
      (∀ i j k, ∀ x ∈ W i ⊓ W j ⊓ W k,
        ζ i j x + (τ j).scalarCoordChange (τ i) (q j) (q i) x • ζ j k x = ζ i k x) ∧
      ∀ i j (x : ↥(W i ⊓ W j)),
        ζ i j x = q i ((τ i).continuousLinearMapAt ℂ x (z.val i j x)) := by
  classical
  let ζ : ι → ι → X → ℂ := fun i j x ↦
    if hx : x ∈ W i ⊓ W j then q i ((τ i).continuousLinearMapAt ℂ x (z.val i j ⟨x, hx⟩)) else 0
  have hζ_eq (i j : ι) (x : ↥(W i ⊓ W j)) :
      ζ i j x = q i ((τ i).continuousLinearMapAt ℂ x (z.val i j x)) := by
    simp only [ζ]
    split_ifs with h
    · rfl
    · exact absurd x.property h
  refine ⟨ζ, fun i j x hx ↦ ?_, fun i j k x hx ↦ ?_, hζ_eq⟩
  · -- `ζ i j` is the frame coordinate of the native section `z i j`, a holomorphic function.
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y : ↥(W i ⊓ W j) ↦ ζ i j y) ⟨x, hx⟩ :=
      (holomorphicStructureSheafModules.contMDiff ((τ i).holomorphicSectionLinearEquiv (q i)
        (hτa i) (fun y (hy : y ∈ W i ⊓ W j) ↦ hτ i hy.1) (z.val i j)) ⟨x, hx⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hζ_eq i j y).trans
          ((τ i).holomorphicSectionLinearEquiv_apply (q i) (hτa i) _ (z.val i j) y).symm)
    exact ((contMDiffAt_subtype_iff.1 hc).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · have := congrArg (fun s ↦ q i ((τ i).continuousLinearMapAt ℂ x
        (holomorphicSectionSheaf.toFun 𝓘(ℂ) F V s ⟨x, hx⟩ : V x)))
      ((Topology.CechOne.mem_cocycles₁_iff (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W).1
        z.property i j k)
    simp only [holomorphicSectionSheaf.add_apply,
      holomorphicSectionSheaf.sub_apply, holomorphicSectionSheaf.map_apply,
      holomorphicSectionSheaf.zero_apply, map_add, map_sub, map_zero] at this
    -- Read `z j k` in the frame of `i` through the transition scalar from the frame of `j`.
    have hjk := (τ j).scalarCoordChange_mul_coordinate (τ i) (q j) (q i) (hτ j hx.1.2)
      (hτ i hx.1.1) (z.val j k ⟨x, hx.1.2, hx.2⟩)
    rw [hζ_eq i j ⟨x, hx.1⟩, hζ_eq j k ⟨x, hx.1.2, hx.2⟩, hζ_eq i k ⟨x, hx.1.1, hx.2⟩,
      smul_eq_mul]
    linear_combination this + hjk

include hτa in
/-- Two native Čech one-cocycles of `𝒪(L)` on a family `W` inside the base sets of the frames
have the same class when, at every point of every overlap, their frame coordinates differ by the
twisted coboundary `g i j • η j - η i` of holomorphic functions `η i` on the members. -/
private theorem toHomology_eq_of_forall_coordinate_eq (hτ : ∀ i, (W i : Set X) ⊆ (τ i).baseSet)
    (z z' : Topology.CechOne.cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W)
    (η : ι → X → ℂ) (hη : ∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (η i) (W i))
    (h : ∀ i j (x : ↥(W i ⊓ W j)),
      q i ((τ i).continuousLinearMapAt ℂ x (z.val i j x)) =
        q i ((τ i).continuousLinearMapAt ℂ x (z'.val i j x)) +
          (τ j).scalarCoordChange (τ i) (q j) (q i) x * η j x - η i x) :
    Topology.CechOne.toHomology (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W z =
      Topology.CechOne.toHomology (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W z' := by
  have hηs (i : ι) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun x : W i ↦ η i x) := fun x ↦
    contMDiffAt_subtype_iff.2 (((hη i).contMDiffOn (W i).isOpen).contMDiffAt
      ((W i).isOpen.mem_nhds x.property))
  -- The sections of `𝒪(L)` with frame coordinates `η i`.
  let b (i : ι) := ((τ i).holomorphicSectionLinearEquiv (q i) (hτa i) (hτ i)).symm
    (holomorphicStructureSheafModules.ofContMDiff _ (hηs i))
  refine (Topology.CechOne.toHomology_eq_iff (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W z z').2
    ⟨b, ?_⟩
  funext i j
  ext x
  simp only [Topology.CechOne.d₀₁_apply, holomorphicSectionSheaf.sub_apply,
    holomorphicSectionSheaf.map_apply, Pi.sub_apply]
  -- Compare frame coordinates in the frame of `i`, an injective linear map on the fibre.
  let L := ((τ i).continuousLinearEquivAt ℂ x (hτ i x.property.1)).trans (q i)
  apply L.injective
  simp only [map_sub, L, ContinuousLinearEquiv.trans_apply,
    Trivialization.coe_continuousLinearEquivAt_eq]
  have hb (k : ι) (y : X) (hy : y ∈ W k) :
      q k ((τ k).continuousLinearMapAt ℂ y (b k ⟨y, hy⟩)) = η k y := by
    rw [Trivialization.holomorphicSectionLinearEquiv_symm_apply,
      (τ k).continuousLinearMapAt_symmL (hτ k hy), (q k).apply_symm_apply,
      holomorphicStructureSheafModules.ofContMDiff_apply]
  rw [← (τ j).scalarCoordChange_mul_coordinate (τ i) (q j) (q i) (hτ j x.property.2)
    (hτ i x.property.1)]
  simp only [Opens.inclusion]
  rw [hb j x x.property.2, hb i x x.property.1, h i j x]
  ring

include q hτa he in
/-- **The Čech `H¹` of `𝒪(L)` on nested frame discs is finitely generated** (Forster 14.9). Let
`τ i` be holomorphic trivializations of a line bundle with scalar model coordinates `q i`, and let
`closure (W'' i) ⊆ W' i`, `closure (W' i) ⊆ W i`, and `closure (W i)` compact inside the coordinate
disc `(e i).source ∩ e i ⁻¹' eball (c i) (R i)`, which lies in the base set of `τ i`, with the
`W'' i` covering `X`. Then the degree one Čech cohomology of the sheaf of holomorphic sections on
the cover `W''` is a finitely generated complex vector space. -/
theorem finite_homology_one_cechComplex_holomorphicSectionSheaf [T2Space X] [Finite ι]
    {c : ι → ℂ} {R : ι → ENNReal} (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hRτ : ∀ i, (e i).source ∩ e i ⁻¹' eball (c i) (R i) ⊆ (τ i).baseSet)
    (hKW : ∀ i, IsCompact (closure (W i : Set X)))
    (hWU : ∀ i, closure (W i : Set X) ⊆ (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hW'W : ∀ i, closure (W' i : Set X) ⊆ W i)
    (hIW : ∀ i, closure (W'' i : Set X) ⊆ W' i) (hcov : IsOpenCover W'') :
    Module.Finite ℂ (((cechComplexFunctor (C := Opens (TopCat.of X)) W'').obj
      (holomorphicSectionSheaf 𝓘(ℂ) F V).obj).homology 1) := by
  classical
  let g : ι → ι → X → ℂ := fun i j ↦ (τ j).scalarCoordChange (τ i) (q j) (q i)
  have hW (i : ι) : (W i : Set X) ⊆ (e i).source :=
    subset_closure.trans ((hWU i).trans inter_subset_left)
  have hτW (i : ι) : (W i : Set X) ⊆ (τ i).baseSet :=
    subset_closure.trans ((hWU i).trans (hRτ i))
  have h' (i : ι) : W' i ≤ W i := subset_closure.trans (hW'W i)
  have h'' (i : ι) : W'' i ≤ W' i := subset_closure.trans (hIW i)
  have hW' := subset_source_of_le hW h'
  have hW'' := subset_source_of_le hW' h''
  have hτW' (i : ι) : (W' i : Set X) ⊆ (τ i).baseSet := fun _ hx ↦ hτW i (h' i hx)
  have hτW'' (i : ι) : (W'' i : Set X) ⊆ (τ i).baseSet := fun _ hx ↦ hτW' i (h'' i hx)
  -- The transition scalars are holomorphic, trivial on the diagonal and multiplicative.
  obtain ⟨s, hs⟩ := exists_finset_forall_cocycle_eq_add_smul_sub g he hW hR (fun _ ↦ rfl) hKW hWU
    hW'W hIW hcov
    (fun i j ↦ ((Trivialization.contMDiffOn_scalarCoordChange (τ j) (τ i) (q j) (q i) (hτa j)
      (hτa i)).mdifferentiableOn (by simp)).mono fun _ hx ↦ ⟨hRτ j hx.2, hRτ i hx.1⟩)
    (fun i _ hx ↦ (τ i).scalarCoordChange_self (q i) (hτW' i hx))
    (fun i j k _ hx ↦ (τ k).scalarCoordChange_mul_scalarCoordChange (τ j) (τ i) (q k) (q j) (q i)
      (hRτ k hx.2) (hRτ j hx.1.2) (hRτ i hx.1.1))
  -- Restrict square-integrable cocycles on `W'` to native cocycles on `W''`, then take classes.
  let Φ : cocycles₁ g hW' →ₗ[ℂ]
      Topology.CechOne.cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W'' :=
    LinearMap.codRestrict _ (toBundleSections₁ τ q hτa he hW'' hτW'' ∘ₗ
      (cocycles₁ g hW'').subtype ∘ₗ (restrictCocycles₁ g hW' h'').toLinearMap)
      fun ξ ↦ (toBundleSections₁_mem_cocycles₁_iff τ q hτa he hW'' hτW'').2
        (restrictCocycles₁ g hW' h'' ξ).property
  have hΦ (ξ : cocycles₁ g hW') (i j : ι) (x : ↥(W'' i ⊓ W'' j)) :
      q i ((τ i).continuousLinearMapAt ℂ x ((Φ ξ).val i j x)) =
        WeightedBergmanSpace.representative (ξ.val i j) (e i x) := by
    simp only [Φ, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe, coe_restrictCocycles₁, toBundleSections₁_apply]
    refine ((τ i).bergmanSection_coordinate_self (q i) (hτa i) (he i) _ _ _ x).trans ?_
    rw [restrictCochains₁_apply, BergmanSpace.representative_restrict _ _
      ((e i).map_mem_imageOpens (hW'' i x.property.1) x.property)]
  let Fh := Topology.CechOne.toHomology (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W'' ∘ₗ Φ
  refine ⟨⟨s.image Fh, eq_top_iff.2 fun y _ ↦ ?_⟩⟩
  obtain ⟨z, rfl⟩ :=
    Topology.CechOne.toHomology_surjective (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W'' y
  obtain ⟨ζ, hζ, hζc, hζ_eq⟩ := exists_mdifferentiableOn_eq_of_mem_cocycles₁ τ q hτa hτW'' z
  obtain ⟨b, hb, η, hη, hζη⟩ := hs ζ hζ hζc
  -- `z` and the realization of `b` differ by the twisted coboundary of `η`.
  have hzb : Topology.CechOne.toHomology (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W'' z = Fh b :=
    toHomology_eq_of_forall_coordinate_eq τ q hτa hτW'' z (Φ b) η hη fun i j x ↦ by
      rw [← hζ_eq, hζη i j x x.property, hΦ, smul_eq_mul]
  rw [hzb, Finset.coe_image, Submodule.span_image]
  exact Submodule.mem_map_of_mem hb

end TauCeti.RiemannSurface.ChartBergman
