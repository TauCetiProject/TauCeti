/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Green

/-!
# The Hodge decomposition, harmonic projection and Green operator of functions

Let `M` be a compact oriented manifold of dimension `m` without boundary, with a smooth
Riemannian metric. This file proves the Hodge decomposition in degree zero and builds the harmonic
projection and the Green operator of the Hodge Laplacian `Δ = d*d` on smooth functions. The
intermediate degrees are treated in `TauCeti.Geometry.Manifold.DeRham.Harmonic.Green`, and the top
degree in `TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree`.

**The Hodge decomposition.** In positive dimension every smooth function is a harmonic function
plus a coexact function,

`f = h + d*b`, `h` locally constant, `b` a smooth one-form

(`TauCeti.harmonicForms_sup_coexactForms_eq_top_zero`). The two summands are independent
(`TauCeti.disjoint_closedForms_coexactForms`), and there are no exact functions, so this is the
degree-zero case of `TauCeti.harmonicForms_sup_exactForms_sup_coexactForms_eq_top`. In dimension
zero `Δ = 0`, every function is harmonic and none but `0` is coexact. So in every dimension the
harmonic and the coexact functions are complementary subspaces
(`TauCeti.isCompl_harmonicForms_coexactForms_zero`). The decomposition uses no elliptic theory
beyond the Hodge theorem in the top degree
(`TauCeti.harmonicForms.toDeRhamCohomology_bijective_top`). The top form `⋆f` is closed, so it is
a harmonic top form `h'` plus an exact form `dα`. Applying the Hodge star again gives
`f = ⋆h' - ⋆dα`, where `⋆h'` is a harmonic function and `⋆dα = ± d*(⋆α)` is coexact
(`TauCeti.SmoothForm.hodgeStar_mextDeriv`).

**The harmonic projection.** The **harmonic projection** `H : Ω⁰(M) → ℋ⁰(M)`
(`TauCeti.harmonicProjectionZero`) is the projection onto the harmonic functions along the coexact
functions: `H f` is the unique harmonic function with `f - H f` coexact
(`TauCeti.harmonicProjectionZero_eq_iff`), and `H` vanishes exactly on the coexact functions
(`TauCeti.ker_harmonicProjectionZero`). A coexact function is orthogonal to the closed, in
particular to the harmonic, functions, so `H` is the orthogonal projection onto the harmonic
functions for the pairing `∫_M ⟨f, g⟩ vol`
(`TauCeti.integralTopForm_inner_sub_harmonicProjectionZero_eq_zero`).

**The Poisson equation.** A coexact function `d*β` is `Δg = d*dg` for a function `g`
(`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionZero`). Indeed, by the Hodge decomposition
in degree one (`TauCeti.harmonicForms_sup_exactForms_sup_coexactForms_eq_top`, or the Hodge
theorem in the top degree when `m = 1`), `β` is a coclosed one-form plus an exact form `dg`, so
`d*β = d*dg`.

**The Green operator.** Hence `Δ` restricts to a linear automorphism of the functions with zero
harmonic projection, and the **Green operator** `G` (`TauCeti.greenOperatorZero`) is its inverse
applied to `f - H f`: `G f` is the unique function with `H (G f) = 0` and `Δ (G f) = f - H f`
(`TauCeti.greenOperatorZero_eq_iff`). In dimension at least two it intertwines the exterior
derivative and the codifferential with the Green operator of one-forms: `G (df) = d (G f)` and
`G (d*β) = d* (G β)`
(`TauCeti.greenOperator_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero`,
`TauCeti.greenOperatorZero_codifferential`).

## Main definitions

* `TauCeti.harmonicProjectionZero`: the harmonic projection of smooth functions.
* `TauCeti.greenOperatorZero`: the Green operator of the Hodge Laplacian on smooth functions.

## Main results

* `TauCeti.harmonicForms_sup_coexactForms_eq_top_zero`: every smooth function is harmonic plus
  coexact.
* `TauCeti.isCompl_harmonicForms_coexactForms_zero`: the harmonic and the coexact functions are
  complementary.
* `TauCeti.harmonicProjectionZero_eq_iff`, `TauCeti.sub_harmonicProjectionZero_mem_coexactForms`:
  `H f` is the harmonic function differing from `f` by a coexact function.
* `TauCeti.integralTopForm_inner_sub_harmonicProjectionZero_eq_zero`: `f - H f` is orthogonal to
  the harmonic functions.
* `TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionZero`: the Poisson equation `Δg = f` is
  solvable exactly when `f` is coexact.
* `TauCeti.hodgeLaplacian_greenOperatorZero`, `TauCeti.harmonicProjectionZero_greenOperatorZero`,
  `TauCeti.greenOperatorZero_eq_iff`: `Δ (G f) = f - H f` and `H (G f) = 0`, which characterize
  `G f`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.8 (the Hodge decomposition) and §6.10 (the Green operator).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m l : ℕ}

/-! ### The Hodge decomposition -/

/-- **The Hodge decomposition of functions.** On a compact oriented manifold of positive dimension
without boundary, with a smooth Riemannian metric, every smooth function is the sum of a harmonic
function and a coexact function `d*b`. -/
theorem harmonicForms_sup_coexactForms_eq_top_zero (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + (l + 1) = m) : harmonicForms o hl ⊔ coexactForms o hl = ⊤ := by
  obtain rfl : m = l + 1 := by omega
  refine eq_top_iff.2 fun f _ ↦ ?_
  have hm : l + 1 + 0 = l + 1 := rfl
  -- The top form `⋆f` is closed, since there are no nonzero forms above the top degree.
  have hτ : SmoothForm.hodgeStar o hl f ∈ closedForms I M (l + 1) :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero I _).2 <| SmoothForm.eq_zero_of_finrank_lt
      (by simpa using (o.card_eq.symm.trans (Fintype.card_fin _)).le) _
  -- By the Hodge theorem in the top degree, `⋆f = h' - dα` with `h'` harmonic.
  obtain ⟨h', hh'⟩ := (harmonicForms.toDeRhamCohomology_bijective_top o hm).2
    (deRhamCohomology.mk I (l + 1) ⟨_, hτ⟩)
  rw [harmonicForms.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_mk_iff,
    exactForms_succ] at hh'
  obtain ⟨α, hα⟩ := hh'
  -- Applying `⋆` once more, `f = ⋆h' - ⋆dα`.
  have hf : f = SmoothForm.hodgeStar o hm h' - SmoothForm.hodgeStar o hm (mextDerivₗ I l α) := by
    rw [hα, map_sub, sub_sub_cancel, SmoothForm.hodgeStar_hodgeStar, zero_mul, pow_zero,
      one_smul]
  rw [hf, SmoothForm.hodgeStar_mextDeriv o (show l + (0 + 1) = l + 1 by omega)
    (show 0 + 1 + l = l + 1 by omega) hm]
  exact sub_mem (Submodule.mem_sup_left (hodgeStar_mem_harmonicForms o hm hl h'.property))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _
      ((mem_coexactForms_add_one o hl _).2 ⟨_, rfl⟩)))

/-- **The harmonic and the coexact functions are complementary**: on a compact oriented
Riemannian manifold without boundary, every smooth function is uniquely a harmonic function plus a
coexact function. In dimension zero every function is harmonic. -/
theorem isCompl_harmonicForms_coexactForms_zero (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) : IsCompl (harmonicForms o hl) (coexactForms o hl) := by
  rcases l with _ | l
  · -- In dimension zero `Δ = 0`, and there are no nonzero coexact functions.
    have h : harmonicForms o hl = ⊤ :=
      eq_top_iff.2 fun f _ ↦
        (mem_harmonicForms o hl f).2 (SmoothForm.hodgeLaplacian_zero_zero o hl f)
    rw [h, coexactForms_zero]
    exact isCompl_top_bot
  · exact ⟨(disjoint_closedForms_coexactForms o hl).mono_left (harmonicForms_le_closedForms o hl),
      codisjoint_iff.2 (harmonicForms_sup_coexactForms_eq_top_zero o hl)⟩

/-! ### The harmonic projection -/

/-- **The harmonic projection** of smooth functions on a compact oriented Riemannian manifold
without boundary: the projection onto the harmonic functions along the coexact functions. It is the
orthogonal projection onto the harmonic functions
(`TauCeti.integralTopForm_inner_sub_harmonicProjectionZero_eq_zero`). -/
def harmonicProjectionZero (o : Manifold.Orientation I M (Fin m)) (hl : 0 + l = m) :
    SmoothForm I M ℝ 0 →ₗ[ℝ] harmonicForms o hl :=
  Submodule.projectionOnto _ _ (isCompl_harmonicForms_coexactForms_zero o hl)

variable (o : Manifold.Orientation I M (Fin m)) (hl : 0 + l = m)

/-- **The harmonic projection vanishes exactly on the coexact functions.** -/
theorem harmonicProjectionZero_eq_zero_iff {f : SmoothForm I M ℝ 0} :
    harmonicProjectionZero o hl f = 0 ↔ f ∈ coexactForms o hl :=
  Submodule.projectionOnto_apply_eq_zero_iff _

/-- The kernel of the harmonic projection is the space of coexact functions. -/
theorem ker_harmonicProjectionZero :
    LinearMap.ker (harmonicProjectionZero o hl) = coexactForms o hl :=
  Submodule.ker_projectionOnto _

/-- **The harmonic projection is the identity on harmonic functions.** -/
@[simp]
theorem harmonicProjectionZero_coe (α : harmonicForms o hl) :
    harmonicProjectionZero o hl α = α :=
  Submodule.projectionOnto_apply_left _ α

/-- **The harmonic projection fixes harmonic functions**, read as smooth functions. -/
theorem coe_harmonicProjectionZero_of_mem {f : SmoothForm I M ℝ 0} (hf : f ∈ harmonicForms o hl) :
    (harmonicProjectionZero o hl f : SmoothForm I M ℝ 0) = f :=
  congrArg Subtype.val (harmonicProjectionZero_coe o hl ⟨f, hf⟩)

/-- The harmonic projection is onto the harmonic functions. -/
theorem harmonicProjectionZero_surjective : Function.Surjective (harmonicProjectionZero o hl) :=
  Submodule.projectionOnto_surjective _

/-- **A function differs from its harmonic projection by a coexact function.** -/
theorem sub_harmonicProjectionZero_mem_coexactForms (f : SmoothForm I M ℝ 0) :
    f - harmonicProjectionZero o hl f ∈ coexactForms o hl :=
  Submodule.sub_projection_mem _ f

/-- **Characterization of the harmonic projection**: `H f` is the harmonic function `η` such that
`f - η` is coexact. -/
theorem harmonicProjectionZero_eq_iff {f : SmoothForm I M ℝ 0} {η : harmonicForms o hl} :
    harmonicProjectionZero o hl f = η ↔ f - η ∈ coexactForms o hl := by
  refine ⟨fun h ↦ h ▸ sub_harmonicProjectionZero_mem_coexactForms o hl f, fun h ↦ ?_⟩
  rw [← sub_add_cancel f (η : SmoothForm I M ℝ 0), map_add,
    (harmonicProjectionZero_eq_zero_iff o hl).2 h, harmonicProjectionZero_coe, zero_add]

/-- **Functions with the same harmonic projection** are those differing by a coexact function. -/
theorem harmonicProjectionZero_eq_harmonicProjectionZero_iff {f g : SmoothForm I M ℝ 0} :
    harmonicProjectionZero o hl f = harmonicProjectionZero o hl g ↔ f - g ∈ coexactForms o hl := by
  rw [← sub_eq_zero, ← map_sub, harmonicProjectionZero_eq_zero_iff]

/-- **Harmonic projections are harmonic**: `Δ (H f) = 0`. -/
@[simp]
theorem hodgeLaplacian_harmonicProjectionZero (f : SmoothForm I M ℝ 0) :
    SmoothForm.hodgeLaplacian o hl (harmonicProjectionZero o hl f) = 0 :=
  (mem_harmonicForms o hl _).1 (Submodule.coe_mem _)

/-- **Harmonic projections are locally constant**: `d (H f) = 0`. -/
@[simp]
theorem mextDerivₗ_harmonicProjectionZero (f : SmoothForm I M ℝ 0) :
    mextDerivₗ I 0 (harmonicProjectionZero o hl f : SmoothForm I M ℝ 0) = 0 :=
  (mem_closedForms_iff_mextDerivₗ_eq_zero I _).1
    (harmonicForms_le_closedForms o hl (Submodule.coe_mem _))

/-- **Coexact functions have zero harmonic projection.** -/
@[simp]
theorem harmonicProjectionZero_codifferential (hl : 0 + (l + 1) = m) (hl' : 0 + 1 + l = m)
    (β : SmoothForm I M ℝ (0 + 1)) :
    harmonicProjectionZero o hl (SmoothForm.codifferential o hl' β) = 0 :=
  (harmonicProjectionZero_eq_zero_iff o hl).2 ((mem_coexactForms_add_one o hl _).2 ⟨β, rfl⟩)

/-- **Hodge Laplacians have zero harmonic projection**: `H (Δ g) = H (d* (dg)) = 0`. -/
@[simp]
theorem harmonicProjectionZero_hodgeLaplacian (g : SmoothForm I M ℝ 0) :
    harmonicProjectionZero o hl (SmoothForm.hodgeLaplacian o hl g) = 0 := by
  rcases l with _ | l
  · rw [SmoothForm.hodgeLaplacian_zero_zero, map_zero]
  · rw [SmoothForm.hodgeLaplacian_zero_add_one o hl (by omega),
      harmonicProjectionZero_codifferential]

/-- The remainder `f - H f` has zero harmonic projection. -/
@[simp]
theorem harmonicProjectionZero_sub_harmonicProjectionZero (f : SmoothForm I M ℝ 0) :
    harmonicProjectionZero o hl (f - harmonicProjectionZero o hl f) = 0 := by
  rw [LinearMap.map_sub, harmonicProjectionZero_coe, sub_self]

/-- **`f - H f` is orthogonal to the harmonic functions**: for every smooth function `f` and
harmonic function `η`, `∫_M ⟨f - H f, η⟩ vol = 0`. So the harmonic projection is the orthogonal
projection onto the harmonic functions. -/
theorem integralTopForm_inner_sub_harmonicProjectionZero_eq_zero (f : SmoothForm I M ℝ 0)
    (η : harmonicForms o hl) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0
      ((f - harmonicProjectionZero o hl f : SmoothForm I M ℝ 0).val x)
      ((η : SmoothForm I M ℝ 0).val x) • riemannianVolumeForm o x) = 0 := by
  rcases l with _ | l
  · -- In dimension zero there are no nonzero coexact functions, so `f = H f`.
    have h := sub_harmonicProjectionZero_mem_coexactForms o hl f
    rw [coexactForms_zero, Submodule.mem_bot] at h
    simp only [h, ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.map_zero₂, zero_smul]
    exact integralTopForm_zero o
  · -- `f - H f = d*β` is orthogonal to the closed function `η`.
    obtain ⟨β, hβ⟩ :=
      (mem_coexactForms_add_one o hl _).1 (sub_harmonicProjectionZero_mem_coexactForms o hl f)
    rw [← hβ]
    refine (congrArg (integralTopForm o) (funext fun x ↦ ?_)).trans
      (SmoothForm.integralTopForm_inner_codifferential_eq_zero_of_mextDeriv_eq_zero o
        (by omega : 0 + 1 + l = m)
        ((mem_closedForms_iff_mextDerivₗ_eq_zero I _).1
          (harmonicForms_le_closedForms o hl η.property)) β
        (.inl (by simp [compactlySupportedForms_eq_top])))
    rw [alternatingFormInner_comm]

end General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m l : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hl : 0 + l = m)

/-! ### The Poisson equation -/

/-- A one-form is a coclosed form plus an exact form `dg`, by the Hodge decomposition in degree
one, or by the Hodge theorem in the top degree when `m = 1`. -/
private theorem exists_codifferential_sub_mextDerivₗ_eq_zero (hl : 0 + 1 + l = m)
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (0 + 1)) :
    ∃ g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
      SmoothForm.codifferential o hl (β - mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 g) = 0 := by
  rcases l with _ | l
  · -- In dimension one, the top form `β` is a harmonic, hence coclosed, form `h` plus `dg`.
    obtain rfl : m = 0 + 1 := hl.symm
    obtain ⟨h, hh⟩ := (harmonicForms.toDeRhamCohomology_bijective_top o hl).2
      (deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (0 + 1) ⟨β, mem_closedForms_top o le_rfl β⟩)
    rw [harmonicForms.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_mk_iff,
      exactForms_succ] at hh
    obtain ⟨g, hg⟩ := hh
    refine ⟨-g, ?_⟩
    rw [map_neg, sub_neg_eq_add, hg, add_sub_cancel]
    exact codifferential_eq_zero_of_mem_harmonicForms o hl h.property
  · -- Otherwise `β = h + dg + d*γ` by the Hodge decomposition in the intermediate degree one.
    obtain ⟨hd, hhd, c, hc, rfl⟩ := Submodule.mem_sup.1
      ((harmonicForms_sup_exactForms_sup_coexactForms_eq_top o hl).ge
        (Submodule.mem_top (x := β)))
    obtain ⟨h, hh, d, hd, rfl⟩ := Submodule.mem_sup.1 hhd
    obtain ⟨g, rfl⟩ := (exactForms_succ _ 0).le hd
    refine ⟨g, ?_⟩
    rw [add_right_comm, add_sub_cancel_right, map_add,
      codifferential_eq_zero_of_mem_harmonicForms o hl hh,
      codifferential_eq_zero_of_mem_coexactForms o hl hc, add_zero]

/-- **Solvability of the Poisson equation for functions.** On a compact oriented Riemannian
manifold without boundary, a smooth function is the Hodge Laplacian `Δg = d*dg` of a smooth
function exactly when its harmonic projection vanishes, that is when it is coexact. -/
theorem range_hodgeLaplacian_eq_ker_harmonicProjectionZero :
    LinearMap.range (SmoothForm.hodgeLaplacian o hl) =
      LinearMap.ker (harmonicProjectionZero o hl) := by
  refine le_antisymm ?_ fun f hf ↦ ?_
  · rintro _ ⟨g, rfl⟩
    exact harmonicProjectionZero_hodgeLaplacian o hl g
  rw [LinearMap.mem_ker, harmonicProjectionZero_eq_zero_iff] at hf
  rcases l with _ | l
  · -- In dimension zero the only coexact function is `0 = Δ 0`.
    rw [coexactForms_zero, Submodule.mem_bot] at hf
    exact ⟨0, by rw [map_zero, hf]⟩
  · -- `f = d*β` and `β - dg` is coclosed, so `f = d*dg = Δg`.
    have hl' : 0 + 1 + l = m := by omega
    obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl f).1 hf
    obtain ⟨g, hg⟩ := exists_codifferential_sub_mextDerivₗ_eq_zero o hl' β
    rw [map_sub, sub_eq_zero] at hg
    exact ⟨g, by rw [SmoothForm.hodgeLaplacian_zero_add_one o hl hl', ← hg]⟩

/-- **The Poisson equation for functions**: for every smooth function `f` there is a smooth
function `g` with `Δg = f - H f`. -/
theorem exists_hodgeLaplacian_eq_sub_harmonicProjectionZero
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    ∃ g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
      SmoothForm.hodgeLaplacian o hl g = f - harmonicProjectionZero o hl f :=
  (range_hodgeLaplacian_eq_ker_harmonicProjectionZero o hl).ge
    (harmonicProjectionZero_sub_harmonicProjectionZero o hl f)

/-- **A function with zero harmonic projection and zero Hodge Laplacian vanishes**: such a function
is harmonic, hence equal to its harmonic projection. -/
theorem eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjectionZero_eq_zero
    {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hΔ : SmoothForm.hodgeLaplacian o hl g = 0) (hH : harmonicProjectionZero o hl g = 0) :
    g = 0 := by
  rw [← coe_harmonicProjectionZero_of_mem o hl ((mem_harmonicForms o hl g).2 hΔ), hH,
    Submodule.coe_zero]

/-! ### The Green operator -/

/-- **The Green operator** of the Hodge Laplacian on smooth functions of a compact oriented
Riemannian manifold without boundary: `G f` is the unique smooth function with zero harmonic
projection and `Δ (G f) = f - H f` (`TauCeti.greenOperatorZero_eq_iff`). It is the Green operator
`LinearMap.greenOperator` of `Δ` relative to the harmonic projection. -/
def greenOperatorZero :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 →ₗ[ℝ] SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 :=
  (SmoothForm.hodgeLaplacian o hl).greenOperator (harmonicProjectionZero o hl)
    (fun _ ↦ coe_harmonicProjectionZero_of_mem o hl)
    (Submodule.ext fun f ↦ LinearMap.mem_ker.trans (mem_harmonicForms o hl f).symm)
    (range_hodgeLaplacian_eq_ker_harmonicProjectionZero o hl)

/-- **The Green operator inverts the Hodge Laplacian up to the harmonic part**:
`Δ (G f) = f - H f`. -/
@[simp]
theorem hodgeLaplacian_greenOperatorZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.hodgeLaplacian o hl (greenOperatorZero o hl f) =
      f - harmonicProjectionZero o hl f :=
  LinearMap.apply_greenOperator _ _ _ _ _ f

/-- **The Green operator takes values orthogonal to the harmonic functions**: `H (G f) = 0`. -/
@[simp]
theorem harmonicProjectionZero_greenOperatorZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl (greenOperatorZero o hl f) = 0 :=
  LinearMap.apply_greenOperator_eq_zero _ _ _ _ _ f

/-- **The Hodge decomposition `f = H f + Δ (G f)` of a function.** -/
theorem harmonicProjectionZero_add_hodgeLaplacian_greenOperatorZero
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl f + SmoothForm.hodgeLaplacian o hl (greenOperatorZero o hl f) =
      f := by
  rw [hodgeLaplacian_greenOperatorZero, add_sub_cancel]

/-- **Characterization of the Green operator**: `G f` is the unique smooth function `g` with zero
harmonic projection and `Δg = f - H f`. -/
theorem greenOperatorZero_eq_iff {f g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    greenOperatorZero o hl f = g ↔
      harmonicProjectionZero o hl g = 0 ∧
        SmoothForm.hodgeLaplacian o hl g = f - harmonicProjectionZero o hl f :=
  LinearMap.greenOperator_eq_iff _ _ _ _ _

/-- **The Green operator inverts the Hodge Laplacian on the complement of the harmonic
functions**: `G (Δ g) = g - H g`. -/
@[simp]
theorem greenOperatorZero_hodgeLaplacian (g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    greenOperatorZero o hl (SmoothForm.hodgeLaplacian o hl g) = g - harmonicProjectionZero o hl g :=
  LinearMap.greenOperator_apply_apply _ _ _ _ _ g

/-- **The Green operator vanishes exactly on the harmonic functions.** -/
theorem greenOperatorZero_eq_zero_iff {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    greenOperatorZero o hl f = 0 ↔ f ∈ harmonicForms o hl :=
  LinearMap.greenOperator_eq_zero_iff _ _ _ _ _

/-- The Green operator kills harmonic functions. -/
@[simp]
theorem greenOperatorZero_coe (α : harmonicForms o hl) :
    greenOperatorZero o hl (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) = 0 :=
  (greenOperatorZero_eq_zero_iff o hl).2 α.property

/-- The kernel of the Green operator is the space of harmonic functions. -/
theorem ker_greenOperatorZero : LinearMap.ker (greenOperatorZero o hl) = harmonicForms o hl :=
  LinearMap.ker_greenOperator _ _ _ _ _

/-- The range of the Green operator is the kernel of the harmonic projection, the coexact
functions. -/
theorem range_greenOperatorZero :
    LinearMap.range (greenOperatorZero o hl) = LinearMap.ker (harmonicProjectionZero o hl) :=
  LinearMap.range_greenOperator _ _ _ _ _

section DegreeOne

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- **The Green operator commutes with the exterior derivative out of degree zero**:
`G (df) = d (G f)` for a function `f`, when one is an intermediate degree. -/
theorem greenOperator_mextDerivₗ_eq_mextDerivₗ_greenOperatorZero (hl : 0 + (l + 1 + 1) = m)
    (hj : 0 + 1 + 1 + l = m) (hj' : 0 + 1 + (l + 1) = m)
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    greenOperator o hj hj' (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 f) =
      mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 (greenOperatorZero o hl f) := by
  refine (greenOperator_eq_iff o hj hj').2 ⟨harmonicProjection_mextDerivₗ o hj hj' _, ?_⟩
  -- `Δ (d G f) = d (Δ G f) = d (f - H f) = df`, since harmonic functions are locally constant.
  rw [SmoothForm.hodgeLaplacian_mextDerivₗ o hj' hl]
  simp

/-- **The Green operator commutes with the codifferential into degree zero**:
`G (d*β) = d* (G β)` for a one-form `β`, when one is an intermediate degree. -/
theorem greenOperatorZero_codifferential (hl : 0 + (l + 1 + 1) = m) (hj : 0 + 1 + 1 + l = m)
    (hj' : 0 + 1 + (l + 1) = m) (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (0 + 1)) :
    greenOperatorZero o hl (SmoothForm.codifferential o hj' β) =
      SmoothForm.codifferential o hj' (greenOperator o hj hj' β) := by
  refine (greenOperatorZero_eq_iff o hl).2 ⟨harmonicProjectionZero_codifferential o hl hj' _, ?_⟩
  -- `Δ (d* G β) = d* (Δ G β) = d* (β - H β) = d*β`, since harmonic forms are coclosed.
  have hH : SmoothForm.codifferential o hj' (harmonicProjection o hj hj' β) = 0 :=
    codifferential_eq_zero_of_mem_harmonicForms o hj' (Submodule.coe_mem _)
  rw [SmoothForm.hodgeLaplacian_codifferential o hj' hl]
  simp [hH]

end DegreeOne

end TauCeti
