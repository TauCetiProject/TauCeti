/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Symplectic.AlmostComplex
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# Smooth almost complex structures on manifolds

This file lifts the pointwise linear algebra of `TauCeti.AlmostComplexStructure` to smooth
manifolds. A smooth almost complex structure is a smooth section of the endomorphism bundle of the
tangent bundle whose square is fiberwise minus the identity. Its value at each point is a pointwise
almost complex structure on that tangent space.

The smoothness is part of the structure itself, while relations to a symplectic form are not fields
of it. Tameness and compatibility with a smooth two-form are `TauCeti.SmoothTwoForm.Tames` and
`TauCeti.SmoothTwoForm.Compatible` in `TauCeti.Geometry.Symplectic.Manifold.TwoForm`. For a
fiberwise nondegenerate form, `TauCeti.SmoothTwoForm.IsNondegenerate.tames_iff` and
`TauCeti.SmoothTwoForm.IsNondegenerate.compatible_iff` reduce them to the pointwise
`TauCeti.SymplecticForm.Tames` and `TauCeti.SymplecticForm.Compatible` for the tangent-fiber
structures produced by `almostComplexStructureAt`. Manifold-valued `J`-holomorphic maps
(`TauCeti.Geometry.Symplectic.Manifold.JHolomorphic`) are stated with this definition.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure`: a smooth tangent-bundle endomorphism squaring to `-1`.
* `TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt`: the pointwise almost complex
  structure on a tangent space, with model-space complex-linearity bridge
  `TauCeti.SmoothAlmostComplexStructure.isComplexLinearMap_almostComplexStructureAt_model_iff`.
* `TauCeti.SmoothAlmostComplexStructure.finrank_eq_two_mul_finrank_fin_fun`: on a nonempty manifold
  of real dimension `2m`, the space `ℂᵐ` is a complex model of the tangent spaces.
* `TauCeti.SmoothAlmostComplexStructure.exists_linearEquiv_I_smul`: on a manifold of real
  dimension `2m`, every tangent space with `J` is isomorphic to `ℂᵐ` with multiplication by `i`.
* `TauCeti.SmoothAlmostComplexStructure.tangentEquiv`: the structure as a fibrewise continuous
  linear automorphism of the tangent spaces, a `C^n` section of the endomorphism bundle by
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_tangentEquiv`, with inverse the automorphism of
  `-J` (`TauCeti.SmoothAlmostComplexStructure.neg_tangentEquiv`).
* `TauCeti.trans_symm_apply_map_of_intertwine`: the change between two real frames of tangent
  spaces at equal points that intertwine a model map `j` with the same maps of the tangent spaces
  commutes with `j`, and `TauCeti.map_trans_symm_eq_of_map_eq`: if both frames carry a subspace
  of the model onto the same subspaces of the tangent spaces, the change preserves it.
* `TauCeti.SmoothAlmostComplexStructure.trans_symm_I_smul`: the change between two real frames of
  a tangent space that carry multiplication by `i` to `J` is complex linear.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_apply`: applying the structure to a `C^n` vector
  field along a `C^n` map gives a `C^n` vector field along that map.
* `TauCeti.SmoothAlmostComplexStructure.mdifferentiableAt_apply`: the pointwise differentiable
  counterpart.
* `TauCeti.SmoothAlmostComplexStructure.neg`: the negative of a smooth almost complex structure.
* `TauCeti.SmoothAlmostComplexStructure.const`: a continuous endomorphism of a real normed space
  squaring to `-1` gives the constant smooth almost complex structure on that model manifold.
* `TauCeti.SmoothAlmostComplexStructure.contDiff_toEndomorphism`: on a self-modelled normed space,
  the endomorphism section is `C^∞` in the normed-space sense.
* `TauCeti.AlmostComplexStructure.constSmooth`: a pointwise almost complex structure on a
  finite-dimensional real normed space gives the constant smooth almost complex structure on that
  model manifold.
* `TauCeti.SmoothAlmostComplexStructure.product`: the standard smooth almost complex structure on
  `V × V`, sending `(v, w)` to `(-w, v)`.
* `TauCeti.SmoothAlmostComplexStructure.product_eq_constSmooth`: for finite-dimensional `V` it is
  the constant structure of `TauCeti.AlmostComplexStructure.product V`.
* `TauCeti.SmoothAlmostComplexStructure.ofTangentCoordChangeISMul`: multiplication by `i` on the
  tangent spaces of a manifold modelled on a complex normed space, as a smooth almost complex
  structure, when the tangent coordinate changes commute with multiplication by `i`. The almost
  complex structures of a complex manifold and of a Riemann surface with boundary are built from
  it.

The definition follows McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.2.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- **The change between two intertwining frames commutes with the model map.** If real frames `φ`
and `ψ` of the tangent spaces at equal points `a = b` intertwine a map `j` of the model with the
same family `K` of maps of the tangent spaces, then so does their change of frame `ψ⁻¹ ∘ φ`. -/
theorem trans_symm_apply_map_of_intertwine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : M} (hab : a = b) {φ : G ≃L[ℝ] TangentSpace I a} {ψ : G ≃L[ℝ] TangentSpace I b}
    {j : G → G} {K : ∀ x : M, TangentSpace I x → TangentSpace I x}
    (hφ : ∀ v, φ (j v) = K a (φ v)) (hψ : ∀ v, ψ (j v) = K b (ψ v)) (x : G) :
    φ.trans ψ.symm (j x) = j (φ.trans ψ.symm x) := by
  subst hab
  apply ψ.injective
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply, hφ, hψ,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]

omit [IsManifold I ∞ M] in
/-- **The change between two frames carrying a subspace onto the same subspaces preserves it.** If
real frames `φ` and `ψ` of the tangent spaces at equal points `a = b` carry a subspace `L₀` of the
model onto the same family `V` of subspaces of the tangent spaces, then their change of frame
`ψ⁻¹ ∘ φ` carries `L₀` onto itself. -/
theorem map_trans_symm_eq_of_map_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : M} (hab : a = b) {φ : G ≃L[ℝ] TangentSpace I a} {ψ : G ≃L[ℝ] TangentSpace I b}
    {L₀ : Submodule ℝ G} {V : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hφ : L₀.map (φ : G →ₗ[ℝ] TangentSpace I a) = V a)
    (hψ : L₀.map (ψ : G →ₗ[ℝ] TangentSpace I b) = V b) :
    L₀.map ((φ.trans ψ.symm : G ≃L[ℝ] G) : G →ₗ[ℝ] G) = L₀ := by
  subst hab
  rw [ContinuousLinearEquiv.map_coe_trans, hφ]
  exact (Submodule.map_symm_eq_iff ψ.toLinearEquiv).2 hψ

/-- A smooth almost complex structure on a manifold is a smooth tangent-bundle endomorphism
whose square is fiberwise minus the identity.

The endomorphism is bundled as a smooth section of `End(TM)`. Tameness, compatibility with a
symplectic form, and integrability are deliberately not fields of this structure. -/
structure SmoothAlmostComplexStructure (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth section of the tangent endomorphism bundle. -/
  toEndomorphism :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
  /-- The defining identity `J² = -1` on every tangent fiber. -/
  square_neg : ∀ x, (toEndomorphism x).comp (toEndomorphism x) = -ContinuousLinearMap.id ℝ _

namespace SmoothAlmostComplexStructure

variable {J K : SmoothAlmostComplexStructure I M}

/-- The underlying smooth endomorphism section determines a smooth almost complex structure. -/
theorem toEndomorphism_injective :
    Function.Injective
      (toEndomorphism : SmoothAlmostComplexStructure I M →
        ContMDiffSection I (E →L[ℝ] E) ∞
          (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)) := by
  rintro ⟨J, hJ⟩ ⟨K, hK⟩ h
  subst h
  rfl

/-- A smooth almost complex structure is applied as `J x v`, evaluating its endomorphism of the
tangent space at `x` on the tangent vector `v`. -/
instance : CoeFun (SmoothAlmostComplexStructure I M) fun _ =>
    (x : M) → TangentSpace I x → TangentSpace I x :=
  ⟨fun J x ↦ J.toEndomorphism x⟩

/-- A smooth almost complex structure takes the same values at equal points `a = b`. The vector
`v` is read in both tangent spaces `TangentSpace I a` and `TangentSpace I b`, which are
definitionally the model space `E`. -/
theorem apply_congr (J : SmoothAlmostComplexStructure I M) {a b : M} (h : a = b) (v : E) :
    J a v = J b v := by
  subst h
  rfl

/-- The value of a smooth almost complex structure at a point, as a pointwise
`AlmostComplexStructure` on that tangent space. -/
def almostComplexStructureAt (J : SmoothAlmostComplexStructure I M) (x : M) :
    AlmostComplexStructure (TangentSpace I x) where
  toLinearMap := (J.toEndomorphism x).toLinearMap
  square_neg := by
    ext v
    have h := congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A v)
      (J.square_neg x)
    simpa using h

@[simp]
lemma almostComplexStructureAt_toLinearMap (J : SmoothAlmostComplexStructure I M) (x : M) :
    (J.almostComplexStructureAt x).toLinearMap = (J.toEndomorphism x).toLinearMap :=
  (rfl)

/-- Evaluating the pointwise almost complex structure agrees with evaluating the smooth one. -/
-- This is not a `simp` lemma: `simp` already rewrites the left-hand side through
-- `almostComplexStructureAt_toLinearMap`.
lemma almostComplexStructureAt_apply (J : SmoothAlmostComplexStructure I M) (x : M)
    (v : TangentSpace I x) :
    J.almostComplexStructureAt x v = J x v :=
  (rfl)

/-- On a finite-dimensional model, the pointwise almost complex structure at `x`, as a continuous
linear map, is the endomorphism of the smooth structure at `x`. -/
lemma toContinuousLinearMap_almostComplexStructureAt [FiniteDimensional ℝ E]
    (J : SmoothAlmostComplexStructure I M) (x : M) :
    (J.almostComplexStructureAt x).toLinearMap.toContinuousLinearMap = J.toEndomorphism x :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [LinearMap.coe_toContinuousLinearMap']
    exact J.almostComplexStructureAt_apply x v

/-- The real dimension of a manifold with a smooth almost complex structure is twice the complex
dimension of `ℂᵐ`, where `m` is half the real dimension. So `ℂᵐ` is a complex model of the tangent
spaces. The point `x` only shows that the manifold is nonempty. -/
theorem finrank_eq_two_mul_finrank_fin_fun (J : SmoothAlmostComplexStructure I M) (x : M) :
    Module.finrank ℝ E = 2 * Module.finrank ℂ (Fin (Module.finrank ℝ E / 2) → ℂ) :=
  (J.almostComplexStructureAt x).finrank_eq_two_mul_finrank_fin_fun

/-- **Every tangent space is a copy of `ℂᵐ`.** On a manifold of real dimension `2m` with a smooth
almost complex structure `J`, a real linear isomorphism `ℂᵐ ≃ T_x M` carries multiplication by `i`
to `J x`. -/
theorem exists_linearEquiv_I_smul [FiniteDimensional ℝ E] (J : SmoothAlmostComplexStructure I M)
    (x : M) :
    ∃ φ : (Fin (Module.finrank ℝ E / 2) → ℂ) ≃ₗ[ℝ] TangentSpace I x,
      ∀ w, φ (Complex.I • w) = J x (φ w) :=
  (J.almostComplexStructureAt x).exists_linearEquiv_I_smul (J.finrank_eq_two_mul_finrank_fin_fun x)

/-- On self-modelled normed spaces, `IsComplexLinearMap` between `almostComplexStructureAt` values
is pointwise intertwining of `toEndomorphism` on the model spaces (bridging `TangentSpace 𝓘(ℝ, V) x`
and `V`, where `rw` cannot match `.toLinearMap` at `implicit` transparency). -/
theorem isComplexLinearMap_almostComplexStructureAt_model_iff
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, V) V) (J₂ : SmoothAlmostComplexStructure 𝓘(ℝ, W) W)
    (v : V) (w : W) (L : V →ₗ[ℝ] W) :
    IsComplexLinearMap (J₁.almostComplexStructureAt v) (J₂.almostComplexStructureAt w) L ↔
      ∀ u : V, L ((J₁.toEndomorphism v : V →L[ℝ] V) u) =
        (J₂.toEndomorphism w : W →L[ℝ] W) (L u) := by
  let K₁ : AlmostComplexStructure V := J₁.almostComplexStructureAt v
  let K₂ : AlmostComplexStructure W := J₂.almostComplexStructureAt w
  have hK₁ : K₁.toLinearMap = (J₁.toEndomorphism v : V →L[ℝ] V).toLinearMap :=
    J₁.almostComplexStructureAt_toLinearMap v
  have hK₂ : K₂.toLinearMap = (J₂.toEndomorphism w : W →L[ℝ] W).toLinearMap :=
    J₂.almostComplexStructureAt_toLinearMap w
  -- Replace `TangentSpace`-typed structures with `K₁, K₂` so `simp` sees model-space types.
  change IsComplexLinearMap K₁ K₂ L ↔ _
  simp only [isComplexLinearMap_iff_apply, hK₁, hK₂]
  rfl

/-- Applying a smooth almost complex structure twice gives the negative tangent vector. -/
@[simp]
lemma apply_apply (J : SmoothAlmostComplexStructure I M) (x : M) (v : TangentSpace I x) :
    J x (J x v) = -v :=
  (J.almostComplexStructureAt x).apply_apply v

/-- A smooth almost complex structure is fiberwise injective. -/
lemma injective (J : SmoothAlmostComplexStructure I M) (x : M) : Function.Injective (J x) :=
  (J.almostComplexStructureAt x).injective

/-- A smooth almost complex structure is fiberwise surjective. -/
lemma surjective (J : SmoothAlmostComplexStructure I M) (x : M) : Function.Surjective (J x) :=
  (J.almostComplexStructureAt x).surjective

/-- Two smooth almost complex structures agreeing on every tangent vector are equal. -/
@[ext]
lemma ext (h : ∀ (x : M) (v : TangentSpace I x), J x v = K x v) : J = K := by
  apply toEndomorphism_injective
  ext x v
  exact h x v

/-- Two smooth almost complex structures with the same pointwise almost complex structures are
equal. -/
lemma ext_almostComplexStructureAt
    (h : ∀ x, J.almostComplexStructureAt x = K.almostComplexStructureAt x) : J = K :=
  ext fun x v => congrArg (fun A : AlmostComplexStructure (TangentSpace I x) => A v) (h x)

/-- A smooth almost complex structure as a fibrewise continuous linear automorphism of the
tangent spaces, with inverse `-J`. -/
def tangentEquiv (J : SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I x :=
  ContinuousLinearEquiv.ofContinuousLinearMap (J.toEndomorphism x) (-J.toEndomorphism x)
    (ContinuousLinearMap.ext fun v ↦ by simp)
    (ContinuousLinearMap.ext fun v ↦ by simp)

@[simp]
theorem tangentEquiv_apply (J : SmoothAlmostComplexStructure I M) (x : M) (v : TangentSpace I x) :
    J.tangentEquiv x v = J x v :=
  (rfl)

@[simp]
theorem tangentEquiv_symm_apply (J : SmoothAlmostComplexStructure I M) (x : M)
    (v : TangentSpace I x) : (J.tangentEquiv x).symm v = -J x v :=
  (rfl)

/-- As a continuous linear map, the tangent automorphism of `J` at `x` is `J` at `x`. -/
@[simp]
theorem tangentEquiv_toContinuousLinearMap (J : SmoothAlmostComplexStructure I M) (x : M) :
    (J.tangentEquiv x).toContinuousLinearMap = J.toEndomorphism x :=
  (rfl)

/-- As a linear equivalence, the tangent automorphism of `J` at `x` is the linear equivalence of the
pointwise almost complex structure. -/
@[simp]
theorem tangentEquiv_toLinearEquiv (J : SmoothAlmostComplexStructure I M) (x : M) :
    (J.tangentEquiv x).toLinearEquiv = (J.almostComplexStructureAt x).linearEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The tangent automorphisms `J` form a `C^n` section of the endomorphism bundle. -/
theorem contMDiff_tangentEquiv {n : ℕ∞ω} [ENat.LEInfty n] (J : SmoothAlmostComplexStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ (⟨x, (J.tangentEquiv x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y))) := by
  simp_rw [tangentEquiv_toContinuousLinearMap]
  exact J.toEndomorphism.contMDiff.of_le ENat.LEInfty.out

/-- **The change between two complex frames is complex linear.** Let `φ` and `φ'` be real-linear
isomorphisms from a complex normed space `G` to the tangent space at `x` which carry
multiplication by `i` to `J`. Then the change of frame `φ'⁻¹ ∘ φ` commutes with multiplication by
`i`. -/
theorem trans_symm_I_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {x : M}
    {φ φ' : G ≃L[ℝ] TangentSpace I x} (hφ : ∀ v, φ (Complex.I • v) = J x (φ v))
    (hφ' : ∀ v, φ' (Complex.I • v) = J x (φ' v)) (v : G) :
    φ.trans φ'.symm (Complex.I • v) = Complex.I • φ.trans φ'.symm v :=
  trans_symm_apply_map_of_intertwine (K := fun y ↦ J y) rfl hφ hφ' v

/-- The endomorphism field of a smooth almost complex structure is differentiable at each point. -/
theorem mdifferentiableAt_toEndomorphism (J : SmoothAlmostComplexStructure I M) (x : M) :
    MDiffAt (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J.toEndomorphism y)) x :=
  J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)

section ContMDiffApply

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Applying a smooth almost complex structure along a `C^n` map `b` to a `C^n` vector field along
`b` gives a `C^n` vector field along `b`. Taking `b = id` this says that `J` preserves `C^n`
vector fields on `M`. -/
lemma contMDiff_apply {n : ℕ∞ω} [ENat.LEInfty n] (J : SmoothAlmostComplexStructure I M)
    {b : N → M} {V : ∀ y : N, TangentSpace I (b y)}
    (hV : ContMDiff I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (V y))) :
    ContMDiff I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (J (b y) (V y))) :=
  ((J.toEndomorphism.contMDiff.of_le ENat.LEInfty.out).comp
    ((contMDiff_proj (TangentSpace I)).comp hV)).clm_bundle_apply hV

/-- Applying a smooth almost complex structure to a vector field along a map `b`, differentiable at
`y₀` as a map into the tangent bundle, gives a vector field along `b` differentiable at `y₀`.
Taking `b = id` this says that `J` preserves vector fields differentiable at a point. -/
lemma mdifferentiableAt_apply (J : SmoothAlmostComplexStructure I M) {b : N → M} {y₀ : N}
    {V : ∀ y : N, TangentSpace I (b y)}
    (hV : MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (V y)) y₀) :
    MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (J (b y) (V y))) y₀ :=
  ((J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)).comp y₀
    ((mdifferentiableAt_totalSpace_iff _ _).1 hV).1).clm_bundle_apply hV

/-- A family of smooth almost complex structures which equals a fixed `J` near `y₀`, read along a
map `b` which is `C^n` at `y₀`, is `C^n` at `y₀` as a section of the tangent endomorphism bundle
along `b`. -/
lemma contMDiffAt_toEndomorphism_of_eventuallyEq {n : ℕ∞ω} [ENat.LEInfty n]
    {J' : N → SmoothAlmostComplexStructure I M} {b : N → M} {y₀ : N}
    (hb : ContMDiffAt I' I n b y₀) (hJ' : ∀ᶠ y in nhds y₀, J' y = J) :
    ContMDiffAt I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b y) ((J' y).toEndomorphism (b y))) y₀ :=
  (((J.toEndomorphism.contMDiff (b y₀)).of_le ENat.LEInfty.out).comp y₀ hb).congr_of_eventuallyEq
    (hJ'.mono fun y hy ↦ by simp only [hy, Function.comp_apply])

end ContMDiffApply

/-- Negating a smooth almost complex structure gives another smooth almost complex structure. -/
def neg (J : SmoothAlmostComplexStructure I M) : SmoothAlmostComplexStructure I M where
  toEndomorphism := -J.toEndomorphism
  square_neg := by
    intro x
    ext v
    simp

instance : Neg (SmoothAlmostComplexStructure I M) :=
  ⟨neg⟩

@[simp]
lemma neg_toEndomorphism (J : SmoothAlmostComplexStructure I M) :
    (-J).toEndomorphism = -J.toEndomorphism :=
  (rfl)

/-- Evaluating a negated smooth almost complex structure negates its value. -/
-- This is not a `simp` lemma: `simp` already rewrites the left-hand side through
-- `neg_toEndomorphism`.
lemma neg_apply (J : SmoothAlmostComplexStructure I M) (x : M) (v : TangentSpace I x) :
    (-J) x v = -J x v :=
  (rfl)

@[simp]
lemma neg_neg (J : SmoothAlmostComplexStructure I M) : -(-J) = J := by
  ext x v
  simp

/-- The pointwise structure of a negated smooth almost complex structure is the negation of the
pointwise structure. -/
@[simp]
lemma neg_almostComplexStructureAt (J : SmoothAlmostComplexStructure I M) (x : M) :
    (-J).almostComplexStructureAt x = -J.almostComplexStructureAt x := by
  ext v
  simp

/-- The tangent automorphisms of `-J` are the inverses of those of `J`. -/
@[simp]
lemma neg_tangentEquiv (J : SmoothAlmostComplexStructure I M) (x : M) :
    (-J).tangentEquiv x = (J.tangentEquiv x).symm := by
  ext v
  simp

/-- A continuous endomorphism of a normed space squaring to `-1` defines a constant smooth almost
complex structure on the corresponding model manifold. -/
def const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Jc : V →L[ℝ] V) (hJc : ∀ v, Jc (Jc v) = -v) :
    SmoothAlmostComplexStructure (modelWithCornersSelf ℝ V) V where
  toEndomorphism :=
    ⟨fun _ ↦ Jc, by
      intro x
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      simpa [inCoordinates_tangent_bundle_core_model_space] using
        (contMDiffAt_const (x := x) (c := Jc))⟩
  square_neg := by
    intro x
    ext v
    -- After the composition and the negated identity are unfolded, the goal is `hJc v`: the
    -- additive group instance on `TangentSpace 𝓘(ℝ, V) x` is the one of `V` itself.
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.coe_id', id_eq]
    exact hJc v

/-- The endomorphism section of a constant smooth almost complex structure has its defining value
in every fiber. -/
@[simp]
lemma const_toEndomorphism_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Jc : V →L[ℝ] V) (hJc : ∀ v, Jc (Jc v) = -v) (x : V) :
    (const Jc hJc).toEndomorphism x = Jc :=
  (rfl)

/-- Evaluating a constant smooth almost complex structure applies its defining endomorphism. -/
-- This is not a `simp` lemma: `simp` already rewrites the left-hand side through
-- `const_toEndomorphism_apply`.
lemma const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Jc : V →L[ℝ] V) (hJc : ∀ v, Jc (Jc v) = -v) (x v : V) :
    const Jc hJc x v = Jc v :=
  congrArg (fun A : V →L[ℝ] V ↦ A v) (const_toEndomorphism_apply Jc hJc x)

/-- On a self-modelled normed space, the endomorphism field of a `SmoothAlmostComplexStructure` is
smooth in the normed-space sense. -/
theorem contDiff_toEndomorphism {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, V) V) :
    ContDiff ℝ (E := V) (F := V →L[ℝ] V) ∞ (fun x ↦ J.toEndomorphism x) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  have h : ContDiffAt ℝ ∞ (fun x₁ ↦ ContinuousLinearMap.inCoordinates V (TangentSpace 𝓘(ℝ, V))
      V (TangentSpace 𝓘(ℝ, V)) x x₁ x x₁ (J.toEndomorphism x₁)) x :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_hom_bundle _).1 (J.toEndomorphism.contMDiff x)).2
  exact (funext fun x₁ ↦ inCoordinates_tangent_bundle_core_model_space (I := 𝓘(ℝ, V))
    (I' := 𝓘(ℝ, V)) x x₁ x x₁ (J.toEndomorphism x₁)) ▸ h

end SmoothAlmostComplexStructure

namespace AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A pointwise almost complex structure on a finite-dimensional normed vector space defines a
constant smooth almost complex structure on the corresponding model manifold. -/
def constSmooth (J : AlmostComplexStructure V) :
    SmoothAlmostComplexStructure (modelWithCornersSelf ℝ V) V :=
  SmoothAlmostComplexStructure.const (LinearMap.toContinuousLinearMap J.toLinearMap)
    J.apply_apply

@[simp]
lemma constSmooth_apply (J : AlmostComplexStructure V) (x v : V) :
    J.constSmooth x v = J v :=
  congrArg (fun A : V →L[ℝ] V ↦ A v)
    (SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ x)

/-- The constant smooth almost complex structure of `J` is the constant structure of the
continuous linear map underlying `J`. -/
lemma constSmooth_eq_const (J : AlmostComplexStructure V) :
    J.constSmooth = SmoothAlmostComplexStructure.const
      (LinearMap.toContinuousLinearMap J.toLinearMap) J.apply_apply :=
  (rfl)

/-- Under the canonical identification of a self-model tangent fiber with the model space,
evaluating a constant smooth almost complex structure is evaluating its defining linear map. -/
@[simp]
lemma fromTangentSpace_constSmooth_apply (J : AlmostComplexStructure V) (x : V)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    NormedSpace.fromTangentSpace x (J.constSmooth x v) =
      J (NormedSpace.fromTangentSpace x v) := by
  exact congrArg
    (fun A : V →L[ℝ] V ↦ A (NormedSpace.fromTangentSpace x v))
    (SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ x)

/-- A constant smooth almost complex structure acts on the tangent vector corresponding to a
vector of the model space as its defining linear map. -/
@[simp]
lemma constSmooth_apply_fromTangentSpace_symm (J : AlmostComplexStructure V) (x v : V) :
    J.constSmooth x ((NormedSpace.fromTangentSpace x).symm v) =
      (NormedSpace.fromTangentSpace x).symm (J v) := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  rw [fromTangentSpace_constSmooth_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

@[simp]
lemma constSmooth_almostComplexStructureAt (J : AlmostComplexStructure V) (x : V) :
    J.constSmooth.almostComplexStructureAt x = J := by
  ext v
  exact constSmooth_apply J x v

end AlmostComplexStructure

namespace SmoothAlmostComplexStructure

/-- The standard smooth almost complex structure on `V × V`, sending `(v, w)` to `(-w, v)`. -/
noncomputable def product (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SmoothAlmostComplexStructure (modelWithCornersSelf ℝ (V × V)) (V × V) :=
  const ((-ContinuousLinearMap.snd ℝ V V).prod (ContinuousLinearMap.fst ℝ V V))
    fun v => by ext <;> simp

@[simp]
lemma product_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x v : V × V) :
    product V x v = (-v.2, v.1) :=
  congrArg (fun A : (V × V) →L[ℝ] (V × V) ↦ A v)
    (const_toEndomorphism_apply _ _ x)

@[simp]
lemma product_almostComplexStructureAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V × V) :
    (product V).almostComplexStructureAt x = AlmostComplexStructure.product V := by
  ext v
  exact product_apply x v

/-- On a finite-dimensional space `V`, the standard smooth almost complex structure on `V × V` is
the constant structure made from the pointwise structure `AlmostComplexStructure.product V`. -/
lemma product_eq_constSmooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : product V = (AlmostComplexStructure.product V).constSmooth :=
  ext fun x v ↦ (product_apply x v).trans
    (AlmostComplexStructure.constSmooth_apply (AlmostComplexStructure.product V) x v).symm

end SmoothAlmostComplexStructure

/-! ### Multiplication by `i` on a manifold modelled on a complex normed space -/

namespace SmoothAlmostComplexStructure

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (N : Type*) [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

/-- In the tangent coordinates of the chart at `x₀`, multiplication by `i` on the tangent spaces
is multiplication by `i`, on the whole chart domain, when the tangent coordinate changes commute
with multiplication by `i`. -/
private theorem inTangentCoordinates_I_smul_id
    (h : ∀ {x y z : N}, z ∈ (chartAt H' x).source ∩ (chartAt H' y).source → ∀ v : E',
      tangentCoordChange I' x y z (Complex.I • v) = Complex.I • tangentCoordChange I' x y z v)
    {x₀ x : N} (hx : x ∈ (chartAt H' x₀).source) :
    inTangentCoordinates I' I' id id
        (fun x : N ↦ (Complex.I • ContinuousLinearMap.id ℝ E' :
          TangentSpace I' x →L[ℝ] TangentSpace I' x)) x₀ x =
      Complex.I • ContinuousLinearMap.id ℝ E' := by
  refine (inTangentCoordinates_eq (I := I') (I' := I') id id _ hx hx).trans
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have hx' : x ∈ (extChartAt I' x₀).source ∩ (extChartAt I' x).source ∩
      (extChartAt I' x₀).source := by
    simp [hx]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  exact (h ⟨mem_chart_source H' x, hx⟩ _).trans
    (congrArg (Complex.I • ·)
      ((tangentCoordChange_comp hx').trans (tangentCoordChange_self (by simp [hx]))))

/-- Multiplication by `i` on the tangent spaces of a manifold `N` modelled on a complex normed
space `E'`, as a smooth almost complex structure, when the tangent coordinate changes of `N`
commute with multiplication by `i`. -/
def ofTangentCoordChangeISMul
    (h : ∀ {x y z : N}, z ∈ (chartAt H' x).source ∩ (chartAt H' y).source → ∀ v : E',
      tangentCoordChange I' x y z (Complex.I • v) = Complex.I • tangentCoordChange I' x y z v) :
    SmoothAlmostComplexStructure I' N where
  toEndomorphism :=
    ⟨fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ E', fun x₀ ↦ by
      -- In the tangent coordinates at `x₀`, the section is constantly multiplication by `I` near
      -- `x₀`, since the tangent coordinate changes commute with multiplication by `I`.
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, (contMDiffAt_const (c := Complex.I • ContinuousLinearMap.id ℝ E'))
        |>.congr_of_eventuallyEq ?_⟩
      filter_upwards [(chartAt H' x₀).open_source.mem_nhds (mem_chart_source H' x₀)] with x hx
      exact inTangentCoordinates_I_smul_id I' N h hx⟩
  square_neg x := ContinuousLinearMap.ext fun v ↦ by
    simp only [ContinuousLinearMap.comp_apply]
    -- The tangent space at `x` is the model space `E'`, where `I • I • w = -w`.
    have h (w : E') : Complex.I • Complex.I • w = -w := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    exact h v

variable {I' N}
variable (h : ∀ {x y z : N}, z ∈ (chartAt H' x).source ∩ (chartAt H' y).source → ∀ v : E',
  tangentCoordChange I' x y z (Complex.I • v) = Complex.I • tangentCoordChange I' x y z v)

/-- The almost complex structure `ofTangentCoordChangeISMul` is multiplication by `i` on every
tangent space. -/
@[simp]
theorem ofTangentCoordChangeISMul_apply (x : N) (v : E') :
    ofTangentCoordChangeISMul I' N h x v = Complex.I • v :=
  (rfl)

/-- The almost complex structure `ofTangentCoordChangeISMul` is multiplication by `i` on every
tangent space, as an endomorphism. -/
theorem toEndomorphism_ofTangentCoordChangeISMul (x : N) :
    (ofTangentCoordChangeISMul I' N h).toEndomorphism x =
      (Complex.I • ContinuousLinearMap.id ℝ E' : TangentSpace I' x →L[ℝ] TangentSpace I' x) :=
  ContinuousLinearMap.ext fun v ↦ ofTangentCoordChangeISMul_apply h x v

/-- In the tangent coordinates of the chart at any point `x₀`, the almost complex structure
`ofTangentCoordChangeISMul` is multiplication by `i` on the whole chart domain. -/
theorem inTangentCoordinates_ofTangentCoordChangeISMul {x₀ x : N}
    (hx : x ∈ (chartAt H' x₀).source) :
    inTangentCoordinates I' I' id id
        (fun x ↦ (ofTangentCoordChangeISMul I' N h).toEndomorphism x) x₀ x =
      Complex.I • ContinuousLinearMap.id ℝ E' :=
  inTangentCoordinates_I_smul_id I' N h hx

end SmoothAlmostComplexStructure

end TauCeti

end
