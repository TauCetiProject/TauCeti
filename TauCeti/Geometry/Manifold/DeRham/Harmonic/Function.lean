/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree

/-!
# The harmonic projection and the Green operator of functions

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, of positive
dimension `m = k + 1`. The harmonic projection and the Green operator of
`TauCeti.Geometry.Manifold.DeRham.Harmonic.Green` and
`TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree` are built in the positive degrees. This file
builds them on smooth functions, where the Hodge Laplacian is `Δ = d*d`.

**The harmonic projection.** By the Hodge decomposition of functions
(`TauCeti.harmonicForms_sup_coexactForms_eq_top_zero`), the harmonic functions, which are the
locally constant ones, and the coexact functions `d*β` are complementary subspaces
(`TauCeti.isCompl_harmonicForms_coexactForms_zero`). The **harmonic projection**
`H : C^∞(M) → ℋ⁰(M)` (`TauCeti.harmonicProjectionZero`) is the projection onto the harmonic
functions along the coexact ones, so `H f` is the unique harmonic function with `f - H f` coexact
(`TauCeti.harmonicProjectionZero_eq_iff`), and `H` vanishes exactly on the coexact functions
(`TauCeti.ker_harmonicProjectionZero`).

**The Poisson equation.** A coexact function `d*β` is `Δg = d*dg` for a smooth function `g`
(`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionZero`). The Hodge star turns this into the
Poisson equation for top forms: `⋆d*β = -d⋆β` is an exact top form, so it is `Δγ` for a top form
`γ` (`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionTop`), and since `⋆` commutes with `Δ`
(`TauCeti.SmoothForm.hodgeStar_hodgeLaplacian`), `d*β = ⋆⋆d*β = Δ(⋆γ)`.

**The Green operator.** Hence `Δ` restricts to a linear automorphism of the coexact functions,
and the **Green operator** `G` (`TauCeti.greenOperatorZero`) is its inverse applied to `f - H f`:
`G f` is the unique smooth function with `H (G f) = 0` and `Δ (G f) = f - H f`
(`TauCeti.greenOperatorZero_eq_iff`).

**The `L²` classes.** The `L²` realization of `Δ = d*d` on functions is `(d_w)† d_w`, for the weak
exterior derivative `d_w` (`TauCeti.L2Form.weakExtDeriv`), and its kernel consists of the weakly
closed functions (`TauCeti.L2Form.ker_adjointComp_weakExtDeriv`). A smooth function is weakly
closed exactly when it is harmonic
(`TauCeti.toL2Form_mem_ker_weakExtDeriv_iff_mem_harmonicForms`), and coexact functions are
orthogonal to the weakly closed ones. So the `L²` class of `H f` is the orthogonal projection of the
class of `f` onto the weakly closed functions (`TauCeti.toL2Form_harmonicProjectionZero`), and the
class of `G f` is orthogonal to them and is sent by `(d_w)† d_w` to the class of `f - H f`
(`TauCeti.toL2Form_greenOperatorZero_mem_orthogonal_ker_weakExtDeriv`,
`TauCeti.toL2Form_greenOperatorZero_mem_graph_adjointComp_weakExtDeriv`).

## Main definitions

* `TauCeti.harmonicProjectionZero`: the harmonic projection of smooth functions.
* `TauCeti.greenOperatorZero`: the Green operator of the Hodge Laplacian on smooth functions.

## Main results

* `TauCeti.harmonicProjectionZero_eq_iff`, `TauCeti.sub_harmonicProjectionZero_mem_coexactForms`:
  `H f` is the harmonic function with `f - H f` coexact.
* `TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionZero`: the Poisson equation `Δg = f` is
  solvable exactly when `f` is coexact.
* `TauCeti.hodgeLaplacian_greenOperatorZero`, `TauCeti.harmonicProjectionZero_greenOperatorZero`,
  `TauCeti.greenOperatorZero_eq_iff`: `Δ (G f) = f - H f` and `H (G f) = 0`, which characterize
  `G f`.
* `TauCeti.toL2Form_harmonicProjectionZero`: the `L²` class of `H f` is the orthogonal projection
  of the class of `f` onto the weakly closed functions.
* `TauCeti.toL2Form_greenOperatorZero_mem_orthogonal_ker_weakExtDeriv`,
  `TauCeti.toL2Form_greenOperatorZero_mem_graph_adjointComp_weakExtDeriv`: the `L²` class of `G f`
  is the `L²` solution of `Δ w = f - H f` orthogonal to the harmonic functions.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.8–6.10 (the Hodge decomposition and the Green operator).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m k : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hl : 0 + (k + 1) = m)

/-! ### The harmonic projection -/

/-- **The harmonic projection** of smooth functions on a compact oriented Riemannian manifold of
positive dimension without boundary: the projection onto the harmonic functions along the coexact
functions. -/
def harmonicProjectionZero : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 →ₗ[ℝ] harmonicForms o hl :=
  (harmonicForms o hl).projectionOnto _ (isCompl_harmonicForms_coexactForms_zero o hl)

/-- **A function differs from its harmonic projection by a coexact function.** -/
theorem sub_harmonicProjectionZero_mem_coexactForms
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    f - harmonicProjectionZero o hl f ∈ coexactForms o hl := by
  rw [harmonicProjectionZero, Submodule.coe_projectionOnto_apply]
  exact Submodule.sub_projection_mem _ f

/-- **The harmonic projection is the identity on harmonic functions.** -/
@[simp]
theorem harmonicProjectionZero_coe (α : harmonicForms o hl) :
    harmonicProjectionZero o hl α = α :=
  Submodule.projectionOnto_apply_left _ α

/-- **The harmonic projection fixes harmonic functions**, read as smooth functions. -/
theorem coe_harmonicProjectionZero_of_mem {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hf : f ∈ harmonicForms o hl) :
    (harmonicProjectionZero o hl f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) = f :=
  congrArg Subtype.val (harmonicProjectionZero_coe o hl ⟨f, hf⟩)

/-- **Characterization of the harmonic projection**: `H f` is the harmonic function `η` such that
`f - η` is coexact. -/
theorem harmonicProjectionZero_eq_iff {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    {η : harmonicForms o hl} :
    harmonicProjectionZero o hl f = η ↔ f - η ∈ coexactForms o hl := by
  refine ⟨fun h ↦ h ▸ sub_harmonicProjectionZero_mem_coexactForms o hl f, fun h ↦ ?_⟩
  -- `H f - η` is harmonic and, as the difference of `f - η` and `f - H f`, coexact.
  refine Subtype.ext (sub_eq_zero.1 (Submodule.disjoint_def.1
    (isCompl_harmonicForms_coexactForms_zero o hl).disjoint _
    (sub_mem (harmonicProjectionZero o hl f).property η.property) ?_))
  simpa using sub_mem h (sub_harmonicProjectionZero_mem_coexactForms o hl f)

/-- **The harmonic projection vanishes exactly on the coexact functions.** -/
theorem harmonicProjectionZero_eq_zero_iff {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    harmonicProjectionZero o hl f = 0 ↔ f ∈ coexactForms o hl :=
  Submodule.projectionOnto_apply_eq_zero_iff _

/-- The kernel of the harmonic projection is the space of coexact functions. -/
theorem ker_harmonicProjectionZero :
    LinearMap.ker (harmonicProjectionZero o hl) = coexactForms o hl :=
  Submodule.ker_projectionOnto _

/-- The harmonic projection is onto the harmonic functions. -/
theorem harmonicProjectionZero_surjective : Function.Surjective (harmonicProjectionZero o hl) :=
  Submodule.projectionOnto_surjective _

/-- The remainder `f - H f` has zero harmonic projection. -/
@[simp]
theorem harmonicProjectionZero_sub_harmonicProjectionZero
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl (f - harmonicProjectionZero o hl f) = 0 := by
  rw [LinearMap.map_sub, harmonicProjectionZero_coe, sub_self]

/-- **Harmonic projections are harmonic**: `Δ (H f) = 0`. -/
@[simp]
theorem hodgeLaplacian_harmonicProjectionZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    SmoothForm.hodgeLaplacian o hl (harmonicProjectionZero o hl f) = 0 :=
  (mem_harmonicForms o hl _).1 (Submodule.coe_mem _)

/-- **Coexact functions have zero harmonic projection.** -/
@[simp]
theorem harmonicProjectionZero_codifferential (hl' : 0 + 1 + k = m)
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) :
    harmonicProjectionZero o hl (SmoothForm.codifferential o hl' β) = 0 :=
  (harmonicProjectionZero_eq_zero_iff o hl).2 ((mem_coexactForms_add_one o hl _).2 ⟨β, rfl⟩)

/-- **Hodge Laplacians have zero harmonic projection**: `H (Δ g) = H (d*(dg)) = 0`. -/
@[simp]
theorem harmonicProjectionZero_hodgeLaplacian (g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl (SmoothForm.hodgeLaplacian o hl g) = 0 := by
  rw [SmoothForm.hodgeLaplacian_zero_add_one o hl (by omega),
    harmonicProjectionZero_codifferential]

/-! ### The Poisson equation -/

/-- **Solvability of the Poisson equation for functions.** On a compact oriented Riemannian
manifold of positive dimension without boundary, a smooth function is the Hodge Laplacian
`Δg = d*dg` of a smooth function exactly when its harmonic projection vanishes, that is when it is
coexact. -/
theorem range_hodgeLaplacian_eq_ker_harmonicProjectionZero :
    LinearMap.range (SmoothForm.hodgeLaplacian o hl) =
      LinearMap.ker (harmonicProjectionZero o hl) := by
  refine le_antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨g, rfl⟩
    exact harmonicProjectionZero_hodgeLaplacian o hl g
  have hk : k + 1 + 0 = m := by omega
  have hl' : 0 + 1 + k = m := by omega
  -- `c = d*β`, and `⋆c = -d⋆β` is an exact top form, so `⋆c = Δγ` for a top form `γ`.
  obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl c).1
    ((harmonicProjectionZero_eq_zero_iff o hl).1 hc)
  have hex : SmoothForm.hodgeStar o hl (SmoothForm.codifferential o hl' β) ∈
      LinearMap.ker (harmonicProjectionTop o hk) := by
    rw [ker_harmonicProjectionTop, SmoothForm.hodgeStar_codifferential o hl' hl]
    exact Submodule.smul_mem _ _ ((exactForms_succ _ k).ge ⟨_, rfl⟩)
  obtain ⟨γ, hγ⟩ := (range_hodgeLaplacian_eq_ker_harmonicProjectionTop o hk).ge hex
  -- Then `d*β = ⋆⋆d*β = ⋆Δγ = Δ⋆γ`.
  refine ⟨SmoothForm.hodgeStar o hk γ, ?_⟩
  rw [← SmoothForm.hodgeStar_hodgeLaplacian o hk hl, hγ, SmoothForm.hodgeStar_hodgeStar, zero_mul,
    pow_zero, one_smul]

/-! ### The Green operator -/

/-- **The Green operator** of the Hodge Laplacian on smooth functions of a compact oriented
Riemannian manifold of positive dimension without boundary: `G f` is the unique smooth function
with zero harmonic projection and `Δ (G f) = f - H f` (`TauCeti.greenOperatorZero_eq_iff`). It is
the Green operator `LinearMap.greenOperator` of `Δ` relative to the harmonic projection. -/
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
    SmoothForm.hodgeLaplacian o hl (greenOperatorZero o hl f) = f - harmonicProjectionZero o hl f :=
  LinearMap.apply_greenOperator _ _ _ _ _ f

/-- **The Green operator takes coexact values**: `H (G f) = 0`. -/
@[simp]
theorem harmonicProjectionZero_greenOperatorZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicProjectionZero o hl (greenOperatorZero o hl f) = 0 :=
  LinearMap.apply_greenOperator_eq_zero _ _ _ _ _ f

/-- **Characterization of the Green operator**: `G f` is the unique smooth function `g` with zero
harmonic projection and `Δg = f - H f`. -/
theorem greenOperatorZero_eq_iff {f g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    greenOperatorZero o hl f = g ↔
      harmonicProjectionZero o hl g = 0 ∧
        SmoothForm.hodgeLaplacian o hl g = f - harmonicProjectionZero o hl f :=
  LinearMap.greenOperator_eq_iff _ _ _ _ _

/-- **The Green operator inverts the Hodge Laplacian on the coexact functions**:
`G (Δ g) = g - H g`. -/
@[simp]
theorem greenOperatorZero_hodgeLaplacian (g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    greenOperatorZero o hl (SmoothForm.hodgeLaplacian o hl g) = g - harmonicProjectionZero o hl g :=
  LinearMap.greenOperator_apply_apply _ _ _ _ _ g

/-- **The Green operator vanishes exactly on the harmonic functions.** -/
theorem greenOperatorZero_eq_zero_iff {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} :
    greenOperatorZero o hl f = 0 ↔ f ∈ harmonicForms o hl :=
  LinearMap.greenOperator_eq_zero_iff _ _ _ _ _

/-- The kernel of the Green operator is the space of harmonic functions. -/
theorem ker_greenOperatorZero : LinearMap.ker (greenOperatorZero o hl) = harmonicForms o hl :=
  LinearMap.ker_greenOperator _ _ _ _ _

/-- The Green operator kills harmonic functions. -/
@[simp]
theorem greenOperatorZero_coe (α : harmonicForms o hl) :
    greenOperatorZero o hl (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) = 0 :=
  (greenOperatorZero_eq_zero_iff o hl).2 α.property

/-- The range of the Green operator is the kernel of the harmonic projection, the coexact
functions. -/
theorem range_greenOperatorZero :
    LinearMap.range (greenOperatorZero o hl) = LinearMap.ker (harmonicProjectionZero o hl) :=
  LinearMap.range_greenOperator _ _ _ _ _

/-! ### The `L²` classes of the harmonic projection and the Green operator -/

section L2

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] (hl' : 0 + 1 + k = m)

/-- The `L²` space of forms needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceFunction :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- **The `L²` harmonic functions are the smooth harmonic functions**: the `L²` class of a smooth
function is weakly closed exactly when the function is harmonic. -/
theorem toL2Form_mem_ker_weakExtDeriv_iff_mem_harmonicForms
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) ∈
      (L2Form.weakExtDeriv o hl').ker ↔ f ∈ harmonicForms o hl := by
  rw [L2Form.toL2Form_mem_ker_weakExtDeriv_iff, mem_harmonicForms_zero_iff, Subtype.ext_iff,
    compactlySupportedForms.coe_mextDerivₗ, compactlySupportedForms.coe_ofCompactSpace,
    ZeroMemClass.coe_zero]

/-- **The `L²` class of a coexact function is orthogonal to the weakly closed functions.** -/
theorem toL2Form_mem_orthogonal_ker_weakExtDeriv_of_mem_coexactForms
    {f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} (hf : f ∈ coexactForms o hl) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) ∈
      (L2Form.weakExtDeriv o hl').kerᗮ := by
  obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl f).1 hf
  rw [← compactlySupportedForms.codifferential_ofCompactSpace]
  exact L2Form.toL2Form_codifferential_mem_orthogonal_ker_weakExtDeriv o hl' _

/-- **The harmonic projection is the orthogonal projection onto the `L²` harmonic functions**: the
`L²` class of `H f` is the orthogonal projection of the class of `f` onto the weakly closed
functions, the kernel of the Hodge Laplacian `(d_w)† d_w` on `L²` functions
(`TauCeti.L2Form.ker_adjointComp_weakExtDeriv`). -/
theorem toL2Form_harmonicProjectionZero (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
          (harmonicProjectionZero o hl f)) =
      (L2Form.weakExtDeriv o hl').ker.starProjection
        (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f)) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    ((toL2Form_mem_ker_weakExtDeriv_iff_mem_harmonicForms o hl hl' _).2 (Submodule.coe_mem _))
    ?_).symm
  rw [← compactlySupportedForms.toL2Form_ofCompactSpace_sub]
  exact toL2Form_mem_orthogonal_ker_weakExtDeriv_of_mem_coexactForms o hl hl'
    (sub_harmonicProjectionZero_mem_coexactForms o hl f)

/-- **The `L²` class of `G f` is orthogonal to the `L²` harmonic functions**, since `G f` has zero
harmonic projection, so it is coexact. -/
theorem toL2Form_greenOperatorZero_mem_orthogonal_ker_weakExtDeriv
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
          (greenOperatorZero o hl f)) ∈
      (L2Form.weakExtDeriv o hl').kerᗮ :=
  toL2Form_mem_orthogonal_ker_weakExtDeriv_of_mem_coexactForms o hl hl'
    ((harmonicProjectionZero_eq_zero_iff o hl).1 (harmonicProjectionZero_greenOperatorZero o hl f))

/-- **The `L²` Hodge Laplacian of the class of `G f` is the class of `f - H f`.** The `L²` class of
`G f` lies in the domain of the Hodge Laplacian `(d_w)† d_w` on `L²` functions, which sends it to
the class of `f` minus the class of its harmonic projection. -/
theorem toL2Form_greenOperatorZero_mem_graph_adjointComp_weakExtDeriv
    (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
          (greenOperatorZero o hl f)),
      compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) -
        compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M 0
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
            (harmonicProjectionZero o hl f))) ∈
      (L2Form.weakExtDeriv o hl').adjointComp.graph := by
  have hΔ : compactlySupportedForms.hodgeLaplacian o hl
      (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
        (greenOperatorZero o hl f)) =
      compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0
        (f - harmonicProjectionZero o hl f) :=
    Subtype.ext (by simp)
  rw [← compactlySupportedForms.toL2Form_ofCompactSpace_sub, ← hΔ]
  exact L2Form.toL2Form_mem_graph_adjointComp_weakExtDeriv_zero o hl' hl _

end L2

end TauCeti
