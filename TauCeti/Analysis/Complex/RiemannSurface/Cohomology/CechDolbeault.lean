/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
import TauCeti.Geometry.Manifold.PartitionOfUnity.CechSplitting
import TauCeti.Topology.Sheaves.Cech.Cocycle.Class

/-!
# Čech cocycles of holomorphic sections and the cokernel of `∂bar`

Let `V` be a holomorphic vector bundle of finite rank over a Riemann surface `X`. This file compares
Čech one-cocycles of the sheaf `𝒪(V)` of holomorphic sections with smooth `V`-valued `(0,1)`-forms
modulo the image of `∂bar` on smooth sections.

Let `U` be an open cover of `X`. A smooth partition of unity writes a cocycle `c` of `𝒪(V)` for `U`
as `c i j = g j - g i` with `g i` a smooth section of `V` over `U i`. Since `c i j` is holomorphic,
`∂bar (g i)` and `∂bar (g j)` agree on `U i ∩ U j`, so the `∂bar (g i)` glue to a global smooth
`(0,1)`-form `η`.

The real subspace `TauCeti.cechDolbeault F V U` consists of all pairs `(c, η)` with common smooth
primitives: smooth sections `g i` over the `U i`, not necessarily from a partition of unity, with
`c i j = g j - g i` and `η = ∂bar (g i)`. The splitting above gives one such pair for each cocycle
`c`. In every such pair, `c` is a coboundary exactly when `η = ∂bar f` for a global smooth section
`f`.

So the classes of finitely many cocycles are linearly independent over `ℝ` as soon as the classes of
the corresponding forms are, and conversely. As finitely many classes in `H¹(X, 𝒪(V))` are
represented on one cover, `H¹(X, 𝒪(V))` is finite-dimensional whenever the cokernel of `∂bar` is.

These are the facts behind the injectivity of the Dolbeault isomorphism `H¹(X, 𝒪(V)) ≃ coker ∂bar`.
The map itself is not constructed here, and neither is its surjectivity, which needs the local
solvability of `∂bar g = η`.

## Main definitions

* `TauCeti.cechDolbeault F V U`: the pairs of a Čech one-cocycle of `𝒪(V)` for `U` and a smooth
  `(0,1)`-form with common smooth primitives.

## Main results

* `TopologicalSpace.IsOpenCover.exists_mem_cechDolbeault`: on a Hausdorff σ-compact surface every
  cocycle corresponds to some form.
* `TopologicalSpace.IsOpenCover.exists_d₀₁_eq_iff_mem_range_dbarSmoothL`: of a cocycle and a form
  which correspond, the first is a coboundary exactly when the second is `∂bar` of a smooth section.
* `TauCeti.finite_cechCohomology_one_of_finite_quotient_range_dbarSmoothL`: if the cokernel of
  `∂bar` on smooth sections is finite-dimensional, so is `H¹(X, 𝒪(V))`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §15 (Theorem 15.14, Dolbeault's theorem for
  the structure sheaf).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 2.6.
-/

public noncomputable section

open Bundle CategoryTheory Opposite Set TopologicalSpace TauCeti.Topology TauCeti.Topology.CechOne
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

universe u v

namespace TauCeti

open SmoothAlmostComplexStructure

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : X → Type v} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]

local instance instVectorBundleRealCechDolbeault : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instContMDiffVectorBundleRealCechDolbeault :
    ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ))

variable {ι : Type*} {U : ι → Opens (TopCat.of X)}

/-! ### Cocycles and forms with common primitives -/

variable (F V U) in
/-- **The Čech–Dolbeault correspondence.** The real subspace of pairs `(c, η)` of a Čech one-cocycle
`c` of holomorphic sections of `V` for `U` and a smooth `(0,1)`-form `η` with values in `V` which
have common smooth primitives: sections `g i` of `V`, smooth on `U i`, with `c i j = g j - g i` on
`U i ∩ U j` and `η = ∂bar (g i)` on `U i`. -/
def cechDolbeault :
    Submodule ℝ (cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U ×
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
    refine ⟨a • g, fun i ↦ (hg i).const_smul_section, fun i j x hi hj ↦ ?_, fun i x hx ↦ ?_⟩
    · -- Real scalars act on cocycles through `ℂ`.
      have hac : (a • c).val i j ⟨x, hi, hj⟩ = a • c.val i j ⟨x, hi, hj⟩ := by
        rw [← Complex.coe_smul a c, ← Complex.coe_smul a]
        simp [-Complex.coe_smul]
      simpa [hc i j x hi hj, smul_sub] using hac
    · simp [hη i x hx, isRealCauchyRiemannOperator_dbarSection.smul_const a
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

/-- If a cocycle corresponds to `∂bar f` for a global smooth section `f`, then it is a coboundary:
its smooth primitives become holomorphic after subtracting `f`. -/
private theorem exists_d₀₁_eq_of_mem_cechDolbeault_dbarSmoothL
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} {f : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯}
    (h : (c, dbarSmoothL F V f) ∈ cechDolbeault F V U) :
    ∃ a, d₀₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U a = c := by
  obtain ⟨g, hg, hc, hη⟩ := mem_cechDolbeault_iff.1 h
  have hhol (i : ι) : ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω (T% (g i - ⇑f)) (U i) := by
    refine MDifferentiableOn.contMDiffOn (fun x hx ↦ ?_) (U i).isOpen
    have hgx := ((hg i).mdifferentiableOn (by simp)).mdifferentiableAt ((U i).isOpen.mem_nhds hx)
    have hfx := (f.contMDiff x).mdifferentiableAt (by simp)
    refine ((dbarSection_eq_zero_iff (mdifferentiableAt_sub_section hgx hfx)).1
      ?_).mdifferentiableWithinAt
    rw [isRealCauchyRiemannOperator_dbarSection.sub hgx hfx, ← hη i x hx,
      ContMDiffSection.dbarSmoothL_apply, sub_self]
  refine ⟨fun i ↦ holomorphicSectionSheaf.ofContMDiff (fun x : U i ↦ (g i - ⇑f) x) fun x ↦
    (contMDiffAt_mk_subtype_iff _ (g i - ⇑f) (fun _ ↦ rfl) x).2
      ((hhol i).contMDiffAt ((U i).isOpen.mem_nhds x.property)), ?_⟩
  funext i j
  refine holomorphicSectionSheaf.ext fun x ↦ ?_
  rw [d₀₁_apply, holomorphicSectionSheaf.sub_apply, holomorphicSectionSheaf.map_apply,
    holomorphicSectionSheaf.map_apply]
  simp only [holomorphicSectionSheaf.ofContMDiff_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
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

/-! ### Finiteness of `H¹` from finiteness of the cokernel -/

variable (F V) in
/-- **`H¹(X, 𝒪(V))` is finite-dimensional if the cokernel of `∂bar` is.** On a Hausdorff
σ-compact Riemann surface, if the smooth `V`-valued `(0,1)`-forms modulo `∂bar` of smooth sections
are finite-dimensional over `ℝ`, then the first Čech cohomology of the sheaf of holomorphic sections
of `V` is finite-dimensional over `ℂ`. -/
theorem finite_cechCohomology_one_of_finite_quotient_range_dbarSmoothL [T2Space X]
    [SigmaCompactSpace X]
    [Module.Finite ℝ (smoothZeroOneSections F V ⧸ (dbarSmoothL F V).range)] :
    Module.Finite ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) 1).obj
      (holomorphicSectionSheaf 𝓘(ℂ) F V).obj) := by
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := Module.finrank ℝ
    (smoothZeroOneSections F V ⧸ (dbarSmoothL F V).range)) fun s hs ↦ ?_).trans_lt
      Cardinal.natCast_lt_aleph0)
  -- Represent the independent classes in `s` on one cover, and pass to corresponding forms.
  obtain ⟨W, c, hc⟩ := exists_forall_toCechCohomology_toHomology_eq fun k : s ↦ k.val
  choose η hη using fun k ↦ W.isOpenCover.exists_mem_cechDolbeault (c k)
  have hli : LinearIndependent ℝ fun k ↦ (dbarSmoothL F V).range.mkQ (η k) := by
    refine Fintype.linearIndependent_iff.2 fun a ha k ↦ ?_
    simp_rw [← map_smul] at ha
    rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
    have hmem : (∑ k, a k • c k, ∑ k, a k • η k) ∈ cechDolbeault F V W.opens := by
      simp_rw [prod_mk_sum, ← Prod.smul_mk]
      exact sum_mem fun k _ ↦ Submodule.smul_mem _ (a k) (hη k)
    have h := (toCechCohomology_toHomology_eq_zero_iff _ W.isOpenCover _).2
      ((W.isOpenCover.exists_d₀₁_eq_iff_mem_range_dbarSmoothL hmem).2 ha)
    -- Real scalars act on cocycles through `ℂ`.
    have hac (k : s) : a k • c k = (a k : ℂ) • c k := (Complex.coe_smul (a k) (c k)).symm
    simp only [hac, map_sum, map_smul, hc] at h
    exact Complex.ofReal_eq_zero.1 (Fintype.linearIndependent_iff.1 hs _ h k)
  simpa using hli.fintype_card_le_finrank

end TauCeti
