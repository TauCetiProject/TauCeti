/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.PartitionOfUnity.CechSplitting
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Topology.Sheaves.Cech.Cocycle.Class

/-!
# Čech cocycles of holomorphic sections and the cokernel of `∂bar`

Let `V` be a holomorphic vector bundle of finite rank over a Riemann surface `X`. This file compares
Čech one-cocycles of the sheaf `𝒪(V)` of holomorphic sections with smooth `V`-valued `(0,1)`-forms
modulo the image of `∂bar` on smooth sections.

Let `U` be an open cover of `X`. A smooth partition of unity writes a cocycle `c` of `𝒪(V)` for `U`
as `c i j = g j - g i` with `g i` a smooth section of `V` over `U i`. Since `c i j` is holomorphic,
`∂bar (g i)` and `∂bar (g j)` agree on `U i ∩ U j`, so the `∂bar (g i)` glue to a global smooth
`(0,1)`-form `η`. The pairs `(c, η)` obtained in this way form the real subspace
`TauCeti.cechDolbeault F V U`. In such a pair, `c` is a coboundary exactly when `η = ∂bar f` for a
global smooth section `f`.

So the classes of finitely many cocycles are linearly independent over `ℝ` as soon as the classes of
the corresponding forms are, and conversely. As finitely many classes in `H¹(X, 𝒪(V))` are
represented on one cover, `H¹(X, 𝒪(V))` is finite-dimensional whenever the cokernel of `∂bar` is.

This is the injective half of the Dolbeault isomorphism `H¹(X, 𝒪(V)) ≃ coker ∂bar`; surjectivity,
which needs the local solvability of `∂bar g = η`, is not proved here.

## Main definitions

* `TauCeti.cechDolbeault F V U`: the pairs of a Čech one-cocycle of `𝒪(V)` for `U` and a smooth
  `(0,1)`-form with common smooth primitives.

## Main results

* `TauCeti.exists_mem_cechDolbeault`: on a Hausdorff σ-compact surface every cocycle corresponds to
  some form.
* `TauCeti.exists_d₀₁_eq_iff_mem_range_dbarSmoothL`: of a cocycle and a form which correspond, the
  first is a coboundary exactly when the second is `∂bar` of a smooth section.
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

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type v} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- A section which is smooth on an open set is real differentiable at each of its points. -/
private theorem mdifferentiableAt_of_contMDiffOn {W : Opens (TopCat.of X)} {σ : Π x, V x}
    (hσ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% σ) W) {x : X} (hx : x ∈ W) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (T% σ) x :=
  (hσ.contMDiffAt (W.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

variable [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

local instance instVectorBundleRealCechDolbeault : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

/-- A holomorphic section over an open set, extended by zero, is smooth over `ℝ` on that set. -/
private theorem contMDiffOn_extendSectionByZero {W : Opens (TopCat.of X)}
    (s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op W)) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% (extendSectionByZero s)) W := fun x hx ↦ by
  have h := ((holomorphicSectionSheaf.contMDiff_mk_iff_extendSection _).1
    (holomorphicSectionSheaf.contMDiff s) ⟨x, hx⟩).of_le (m := ∞) (by simp)
  simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
    (h.restrictScalars ℝ).contMDiffWithinAt

variable [IsManifold 𝓘(ℂ) ∞ X] [FiniteDimensional ℂ F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]

local instance instContMDiffVectorBundleRealCechDolbeault :
    ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ))

/-- `∂bar` of a holomorphic section over an open set, extended by zero, vanishes on that set. -/
private theorem dbarSection_extendSectionByZero {W : Opens (TopCat.of X)}
    (s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op W)) {x : X} (hx : x ∈ W) :
    dbarSection ℂ F (extendSectionByZero s) x = 0 :=
  (dbarSection_eq_zero_iff
    (mdifferentiableAt_of_contMDiffOn (contMDiffOn_extendSectionByZero s) hx)).2
    (((holomorphicSectionSheaf.contMDiff_mk_iff_extendSection _).1
      (holomorphicSectionSheaf.contMDiff s) ⟨x, hx⟩).mdifferentiableAt (by simp))

/-- `∂bar` commutes with differences of sections real differentiable at a point. -/
private theorem dbarSection_sub {σ τ : Π x, V x} {x : X}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (T% σ) x)
    (hτ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (T% τ) x) :
    dbarSection ℂ F (σ - τ) x = dbarSection ℂ F σ x - dbarSection ℂ F τ x := by
  have hD := isRealCauchyRiemannOperator_dbarSection (E := ℂ) (F := F) (V := V)
  rw [sub_eq_add_neg, hD.add hσ (mdifferentiableAt_neg_section hτ), hD.neg hτ, sub_eq_add_neg]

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
    · simpa using dbarSmoothL_apply (F := F) (V := V) 0 x
  add_mem' := by
    rintro ⟨c, η⟩ ⟨c', η'⟩ ⟨g, hg, hc, hη⟩ ⟨g', hg', hc', hη'⟩
    refine ⟨g + g', fun i ↦ (hg i).add_section (hg' i), fun i j x hi hj ↦ ?_, fun i x hx ↦ ?_⟩
    · simp [hc i j x hi hj, hc' i j x hi hj, add_sub_add_comm]
    · simp [hη i x hx, hη' i x hx, isRealCauchyRiemannOperator_dbarSection.add
        (mdifferentiableAt_of_contMDiffOn (hg i) hx) (mdifferentiableAt_of_contMDiffOn (hg' i) hx)]
  smul_mem' := by
    rintro a ⟨c, η⟩ ⟨g, hg, hc, hη⟩
    refine ⟨a • g, fun i ↦ (hg i).const_smul_section, fun i j x hi hj ↦ ?_, fun i x hx ↦ ?_⟩
    · -- Real scalars act on cocycles, and on the fibres of `V`, through `ℂ`.
      exact (holomorphicSectionSheaf.smul_apply (a : ℂ) (c.val i j) ⟨x, hi, hj⟩).trans
        ((congrArg ((a : ℂ) • ·) (hc i j x hi hj)).trans (smul_sub _ _ _))
    · simp [hη i x hx, isRealCauchyRiemannOperator_dbarSection.smul_const a
        (mdifferentiableAt_of_contMDiffOn (hg i) hx)]

/-- A cocycle `c` and a form `η` correspond when there are sections `g i`, smooth on `U i`, with
`c i j = g j - g i` on `U i ∩ U j` and `η = ∂bar (g i)` on `U i`. -/
theorem mem_cechDolbeault_iff {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U}
    {η : smoothZeroOneSections F V} :
    (c, η) ∈ cechDolbeault F V U ↔ ∃ g : ι → Π x, V x,
      (∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% (g i)) (U i)) ∧
      (∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), c.val i j ⟨x, hi, hj⟩ = g j x - g i x) ∧
      ∀ i, ∀ x ∈ U i, η.val x = dbarSection ℂ F (g i) x :=
  Iff.rfl

/-- **Every cocycle corresponds to a form.** On a Hausdorff σ-compact Riemann surface, for every
Čech one-cocycle `c` of holomorphic sections of `V` there are a smooth `(0,1)`-form `η` and smooth
sections `g i` over the members of the cover with `c i j = g j - g i` and `η = ∂bar (g i)`. -/
theorem exists_mem_cechDolbeault [T2Space X] [SigmaCompactSpace X] (hU : IsOpenCover U)
    (c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U) :
    ∃ η, (c, η) ∈ cechDolbeault F V U := by
  have hD := isRealCauchyRiemannOperator_dbarSection (E := ℂ) (F := F) (V := V)
  have hcu {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
      extendSectionByZero (c.val i j) x = c.val i j ⟨x, hi, hj⟩ :=
    extendSectionByZero_of_mem _ (⟨hi, hj⟩ : x ∈ U i ⊓ U j)
  obtain ⟨g, hg, hcg⟩ := exists_contMDiffOn_section_eq_sub_of_cocycle (I := 𝓘(ℝ, ℂ)) (n := ⊤)
    (fun i ↦ (U i).isOpen) hU.iSup_set_eq_univ
    (ξ := fun i j ↦ extendSectionByZero (c.val i j))
    (fun i j ↦ contMDiffOn_extendSectionByZero _) fun i j k x hx ↦ by
      rw [hcu hx.1.1 hx.1.2, hcu hx.1.2 hx.2, hcu hx.1.1 hx.2]
      exact holomorphicSectionSheaf.cocycle_apply_add c i j k x hx.1.1 hx.1.2 hx.2
  -- Near a point of `U i ∩ U j`, `g j = g i + c i j` and `∂bar (c i j) = 0`.
  have hglue {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
      dbarSection ℂ F (g j) x = dbarSection ℂ F (g i) x := by
    have hx : x ∈ U i ⊓ U j := ⟨hi, hj⟩
    have hgi := mdifferentiableAt_of_contMDiffOn (hg i) hi
    have hs := mdifferentiableAt_of_contMDiffOn (contMDiffOn_extendSectionByZero (c.val i j)) hx
    rw [hD.apply_eq_of_eventuallyEq (σ' := g i + extendSectionByZero (c.val i j))
      (mdifferentiableAt_add_section hgi hs), hD.add hgi hs, dbarSection_extendSectionByZero _ hx,
      add_zero]
    filter_upwards [(U i ⊓ U j).isOpen.mem_nhds hx] with y hy
    rw [Pi.add_apply, hcg i j y hy, add_sub_cancel]
  have hsmooth (k : ι) : ContMDiffCovariantDerivativeOn F ∞ (dbarSection ℂ F (V := V)) (U k) :=
    (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl).mono_of_isOpen_of_eventuallyEq
      (fun _ _ _ _ _ hσ' h ↦ hD.apply_eq_of_eventuallyEq hσ' h) (U k).isOpen (subset_univ _)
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
  have hD := isRealCauchyRiemannOperator_dbarSection (E := ℂ) (F := F) (V := V)
  obtain ⟨g, hg, hc, hη⟩ := mem_cechDolbeault_iff.1 h
  have hga {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) :
      g j x - a j ⟨x, hj⟩ = g i x - a i ⟨x, hi⟩ := by
    have h := hc i j x hi hj
    rw [← ha, d₀₁_apply, holomorphicSectionSheaf.sub_apply, holomorphicSectionSheaf.map_apply,
      holomorphicSectionSheaf.map_apply] at h
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact h.symm
  choose i hi using hU.exists_mem
  have hloc (x : X) : ∀ᶠ y in 𝓝 x,
      g (i y) y - a (i y) ⟨y, hi y⟩ = (g (i x) - extendSectionByZero (a (i x))) y := by
    filter_upwards [(U (i x)).isOpen.mem_nhds (hi x)] with y hy
    rw [Pi.sub_apply, extendSectionByZero_of_mem _ hy, hga hy (hi y)]
  have hsmooth (x : X) := ((hg (i x)).sub_section
    (contMDiffOn_extendSectionByZero (a (i x)))).contMDiffAt ((U (i x)).isOpen.mem_nhds (hi x))
  obtain ⟨f, hf⟩ : ∃ f : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, ∀ x, f x = g (i x) x - a (i x) ⟨x, hi x⟩ :=
    ⟨⟨fun x ↦ g (i x) x - a (i x) ⟨x, hi x⟩, fun x ↦ (hsmooth x).congr_of_eventuallyEq
      ((hloc x).mono fun y hy ↦ congrArg (TotalSpace.mk' F y) hy)⟩, fun _ ↦ rfl⟩
  refine ⟨f, Subtype.ext (ContMDiffSection.ext fun x ↦ ?_)⟩
  rw [dbarSmoothL_apply, hη (i x) x (hi x), hD.apply_eq_of_eventuallyEq
    ((hsmooth x).mdifferentiableAt (by simp)) ((hloc x).mono fun y hy ↦ (hf y).trans hy),
    dbarSection_sub (mdifferentiableAt_of_contMDiffOn (hg (i x)) (hi x))
      (mdifferentiableAt_of_contMDiffOn (contMDiffOn_extendSectionByZero (a (i x))) (hi x)),
    dbarSection_extendSectionByZero _ (hi x), sub_zero]

/-- If a cocycle corresponds to `∂bar f` for a global smooth section `f`, then it is a coboundary:
its smooth primitives become holomorphic after subtracting `f`. -/
private theorem exists_d₀₁_eq_of_mem_cechDolbeault_dbarSmoothL
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} {f : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯}
    (h : (c, dbarSmoothL F V f) ∈ cechDolbeault F V U) :
    ∃ a, d₀₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U a = c := by
  obtain ⟨g, hg, hc, hη⟩ := mem_cechDolbeault_iff.1 h
  have hhol (i : ι) : ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω (T% (g i - ⇑f)) (U i) := by
    refine MDifferentiableOn.contMDiffOn (fun x hx ↦ ?_) (U i).isOpen
    have hgx := mdifferentiableAt_of_contMDiffOn (hg i) hx
    have hfx := (f.contMDiff x).mdifferentiableAt (by simp)
    refine ((dbarSection_eq_zero_iff (mdifferentiableAt_sub_section hgx hfx)).1
      ?_).mdifferentiableWithinAt
    rw [dbarSection_sub hgx hfx, ← hη i x hx, dbarSmoothL_apply, sub_self]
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
theorem exists_d₀₁_eq_iff_mem_range_dbarSmoothL (hU : IsOpenCover U)
    {c : cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U} {η : smoothZeroOneSections F V}
    (h : (c, η) ∈ cechDolbeault F V U) :
    (∃ a, d₀₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj U a = c) ↔ η ∈ (dbarSmoothL F V).range :=
  ⟨fun ⟨_, ha⟩ ↦ mem_range_dbarSmoothL_of_d₀₁_eq hU h ha,
    fun ⟨_, hf⟩ ↦ exists_d₀₁_eq_of_mem_cechDolbeault_dbarSmoothL (hf ▸ h)⟩

/-! ### Finiteness of `H¹` from finiteness of the cokernel -/

variable (F V) in
/-- **`H¹(X, 𝒪(V))` is no larger than the cokernel of `∂bar`.** On a Hausdorff σ-compact Riemann
surface, if the smooth `V`-valued `(0,1)`-forms modulo `∂bar` of smooth sections are
finite-dimensional over `ℝ`, then the first Čech cohomology of the sheaf of holomorphic sections of
`V` is finite-dimensional over `ℂ`. -/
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
  choose η hη using fun k ↦ exists_mem_cechDolbeault W.isOpenCover (c k)
  have hli : LinearIndependent ℝ fun k ↦ (dbarSmoothL F V).range.mkQ (η k) := by
    refine Fintype.linearIndependent_iff.2 fun a ha k ↦ ?_
    simp_rw [← map_smul] at ha
    rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
    have hmem : (∑ k, (a k : ℂ) • c k, ∑ k, a k • η k) ∈ cechDolbeault F V W.opens := by
      rw [prod_mk_sum]
      exact sum_mem fun k _ ↦ Submodule.smul_mem _ (a k) (hη k)
    have h := (toCechCohomology_toHomology_eq_zero_iff _ W.isOpenCover _).2
      ((exists_d₀₁_eq_iff_mem_range_dbarSmoothL W.isOpenCover hmem).2 ha)
    simp only [map_sum, map_smul, hc] at h
    exact Complex.ofReal_eq_zero.1 (Fintype.linearIndependent_iff.1 hs _ h k)
  simpa using hli.fintype_card_le_finrank

end TauCeti
