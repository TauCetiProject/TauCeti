/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# The reduced classes of an exact Hamiltonian space

Let a Lie group `G` act smoothly on a manifold `M`, and let `σ = dθ` be the exterior derivative of
a `G`-invariant one-form `θ`, with moment map `μ : M → 𝔤*` for the fundamental vector fields,
`ι_{ξ_M} σ = d μ_ξ`. The standard examples are `ℂ^d` with a torus acting by rotations and the
primitive `θ = ½ Σⱼ (xⱼ dyⱼ - yⱼ dxⱼ)` of `Σⱼ dxⱼ ∧ dyⱼ`, the starting point of Delzant's
construction of symplectic toric manifolds, and cotangent bundles with a cotangent-lifted action
and the primitive `-λ` of `-dλ`.

Since `θ` is invariant, Cartan's formula gives `0 = L_{ξ_M} θ = ι_{ξ_M} σ + d (θ(ξ_M))`, so
`d (μ_ξ + θ(ξ_M)) = 0`. On a preconnected manifold the moment map therefore differs from the map
`x ↦ -θ(ξ_M x)` by a constant `κ ∈ 𝔤*`,

`μ_ξ + θ(ξ_M) = κ(ξ)`

(`TauCeti.SmoothTwoForm.IsMomentMap.apply_add_apply_fundamentalVectorField_eq`). For the rotations
of `ℂ^d` with the moment map `μ_j = ½ |z_j|² + λ_j` of Delzant's construction, `κ` is the vector
`λ` of support numbers of the polytope.

This file computes the reduced classes of such a space. Let `ι : P → M` be a smooth
`G`-equivariant map into the level `μ⁻¹(c)`, such as a presentation of that level, with `G` acting
freely and properly on `P`, and let `ω` be a reduced form on `P ⧸ G`, characterized by
`π^* ω = ι^* σ` for the orbit projection `π`. The pulled-back primitive `ι^* θ` is `G`-invariant
and pairs each fundamental vector field `ξ_P` with the constant `κ(ξ) - c(ξ)`. So `ι^* θ` differs
from any `G`-invariant one-form `α` with the same values `α(ξ_P) = -(c - κ)(ξ)` by a basic form,
which descends to a one-form `γ` on `P ⧸ G`. If `F` is the two-form on `P ⧸ G` with `π^* F = d α`,
then

`ω = F + d γ`

(`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_mextDerivₗ_of_mextDeriv_eq`). For a connection
form `A` of the principal bundle `P → P ⧸ G`, read on `P` as `A_P` with `A_P(ξ_P) = -ξ`, and a
covector `c - κ` fixed by the coadjoint action, as is every covector of a torus, the pairing
`α = ⟨c - κ, A_P⟩` is such a one-form, with `d α = ⟨c - κ, F_A⟩`. The level primitive then splits
as `ι^* θ = π^* γ + ⟨c - κ, A_P⟩`, a basic part and a connection part, and the reduced class is a
curvature class:

`[ω] = [⟨c - κ, F_A⟩]`

(`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_of_mextDeriv_eq_of_isConnectionForm`).
This is the exact case of the Duistermaat–Heckman variation
`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm`, which compares
the reduced classes at two values for any closed invariant `σ`: for an exact space the class at a
single value is already determined, as `c - κ` paired with the curvature class. The signs are
those of the conventions `ι_{ξ_M} σ = d μ_ξ` and `A_P(ξ_P) = -ξ`, the latter being
`A(ξ^right) = ξ` for the principal right action `p · g = g⁻¹ • p`. Neither nondegeneracy of `σ`
nor compactness of `P` is used.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.apply_add_apply_fundamentalVectorField_eq`: for an invariant
  primitive `θ` of `σ` on a preconnected manifold, `μ_ξ + θ(ξ_M)` is constant.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_mextDerivₗ_of_mextDeriv_eq`,
  `TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_of_mextDeriv_eq`: `ω = F + d γ` and
  `[ω] = [F]` for the descended exterior derivative `F` of an invariant one-form `α` with
  `α(ξ_P) = -(c - κ)(ξ)`.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_mextDerivₗ_of_mextDeriv_eq_of_isConnectionForm`,
  `TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_of_mextDeriv_eq_of_isConnectionForm`:
  the same with `F` the descended curvature pairing `⟨c - κ, F_A⟩` of a connection form.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 23, 29 and 30.3.
-/

public section

noncomputable section

open Set ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {θ : SmoothForm J M ℝ 1}

/-! ### The moment map of an invariant primitive -/

section Primitive

variable [T2Space G] [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M]

/-- **The moment map of an exact action differs from the contracted primitive by a constant.** Let
`σ = dθ` for a `G`-invariant one-form `θ`, with moment map `μ` for the fundamental vector fields.
On a preconnected manifold, `μ_ξ + θ(ξ_M)` takes the same value at any two points. -/
theorem apply_add_apply_fundamentalVectorField_eq [PreconnectedSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (ξ : GroupLieAlgebra I G) (x y : M) :
    μ x ξ + θ.val x ![fundamentalVectorField J ξ x] =
      μ y ξ + θ.val y ![fundamentalVectorField J ξ y] := by
  have hXs : ContMDiff J J.tangent ∞
      (fun z ↦ (⟨z, fundamentalVectorField J ξ z⟩ : TangentBundle J M)) :=
    contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp) ξ
  -- The contraction `θ(ξ_M)` is a smooth function, the `0`-form `ι_{ξ_M} θ`.
  have hf : ContMDiff J 𝓘(ℝ) ∞ fun z ↦ θ.val z ![fundamentalVectorField J ξ z] := by
    have hι := θ.isSmoothForm.interior hXs
    rw [RoughForm.eq_ofFunction (RoughForm.interior _ θ.val),
      isSmoothForm_ofFunction_iff] at hι
    refine hι.congr fun z ↦ ?_
    rw [RoughForm.interior_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  -- `μ_ξ + θ(ξ_M)` has zero differential, so it is constant on the preconnected `M`.
  have hsum : MDifferentiable J 𝓘(ℝ)
      ((fun z ↦ μ z ξ) + fun z ↦ θ.val z ![fundamentalVectorField J ξ z]) :=
    fun z ↦ (h.mdifferentiableAt ξ z).add (hf.mdifferentiable (by simp) z)
  refine MDifferentiable.apply_eq_of_mfderiv_eq_zero hsum (fun z ↦ ?_) x y
  ext v
  -- Cartan's formula: `0 = L_{ξ_M} θ (v) = dθ(ξ_M, v) + d(θ(ξ_M))(v)`, and `dθ(ξ_M, v) = dμ_ξ(v)`.
  have hc := mlieDerivForm_apply_eq_mextDeriv_add (V := fundamentalVectorField J ξ)
    (fun _ ↦ rfl) (θ.mdifferentiableAt z) (hXs.mdifferentiable (by simp) z) v
  rw [mlieDerivForm_fundamentalVectorField_eq_zero hθinv ξ, hθ] at hc
  have hμ := h.eval₂_apply ξ z v
  rw [InfinitesimalAction.fundamental_apply, SmoothBundleForm.eval₂_apply] at hμ
  rw [mvfderiv_apply_eq_mfderiv_apply] at hμ
  rw [Pi.zero_apply, zero_apply, mvfderiv_apply_eq_mfderiv_apply] at hc
  rw [mfderiv_add (h.mdifferentiableAt ξ z) (hf.mdifferentiable (by simp) z)]
  exact (add_apply _ _ v).trans (hμ ▸ hc.symm)

/-- **The constant of an exact action.** Let `σ = dθ` for a `G`-invariant one-form `θ`, with moment
map `μ` for the fundamental vector fields. On a preconnected manifold there is a covector `κ ∈ 𝔤*`
with `μ_ξ + θ(ξ_M) = κ(ξ)` at every point. -/
theorem exists_apply_add_apply_fundamentalVectorField_eq [PreconnectedSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ) :
    ∃ κ : Module.Dual ℝ (GroupLieAlgebra I G),
      ∀ x ξ, μ x ξ + θ.val x ![fundamentalVectorField J ξ x] = κ ξ := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  -- The value at a base point `x₀`, which is linear in `ξ` since `ξ ↦ ξ_M(x₀)` is.
  refine ⟨μ x₀ +
    { toFun := fun ξ ↦ θ.val x₀ ![fundamentalVectorField J ξ x₀]
      map_add' := fun a b ↦ by
        rw [fundamentalVectorField_add, Pi.add_apply]
        exact (θ.val x₀).toAlternatingMap.map_vecCons_add ![] _ _
      map_smul' := fun r a ↦ by
        rw [fundamentalVectorField_smul, Pi.smul_apply]
        exact (θ.val x₀).toAlternatingMap.map_vecCons_smul ![] r _ },
    fun x ξ ↦ ?_⟩
  rw [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact apply_add_apply_fundamentalVectorField_eq h hθ hθinv ξ x x₀

end Primitive

/-! ### The reduced class -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P] [ProperSMul G P] [IsCancelSMul G P]
  {ι : P → M} {c κ : Module.Dual ℝ (GroupLieAlgebra I G)}

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [ContMDiffSMul I J ∞ G M] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [ProperSMul G P] [IsCancelSMul G P] in
/-- **The pulled-back primitive on a level.** Along a smooth `G`-equivariant map `ι` into the level
`μ⁻¹(c)`, the pullback `ι^* θ` of a primitive with `μ_ξ + θ(ξ_M) = κ(ξ)` pairs every fundamental
vector field `ξ_P` with `-(c - κ)(ξ)`. -/
private theorem mpullback_apply_fundamentalVectorField (hι : ContMDiff I' J ∞ ι)
    (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ) (p : P)
    (ξ : GroupLieAlgebra I G) :
    (SmoothForm.mpullback ι hι θ).val p ![fundamentalVectorField I' ξ p] = -(c - κ) ξ := by
  rw [SmoothForm.mpullback_apply_one, mfderiv_fundamentalVectorField_of_map_smul
    (hι.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) p).mdifferentiableAt
      (by simp)) (fun g ↦ hιG g p) ξ]
  have h := hκ p ξ
  rw [hμ p] at h
  simp only [LinearMap.sub_apply]
  linarith

/-- **The reduced form of an exact space is a descended exterior derivative plus an exact form.**
Let `σ = dθ` for a `G`-invariant one-form `θ`, and let `μ` be a map with `μ_ξ + θ(ξ_M) = κ(ξ)`
along `ι`, such as a moment map on a preconnected manifold
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_apply_add_apply_fundamentalVectorField_eq`). Let `G`
act freely and properly on `P`, let `ι : P → M` be a smooth `G`-equivariant map into the level
`μ⁻¹(c)`, and let `ω` be a two-form on `P ⧸ G` with `π^* ω = ι^* σ`. If `F` is the two-form on
`P ⧸ G` with `π^* F = d α` for a `G`-invariant one-form `α` on `P` pairing every fundamental vector
field `ξ_P` with `-(c - κ)(ξ)`, then `ω = F + d γ` for a one-form `γ` on `P ⧸ G`. -/
theorem exists_eq_add_mextDerivₗ_of_mextDeriv_eq (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (hι : ContMDiff I' J ∞ ι) (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ)
    {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c - κ) ξ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ωᵣ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        SmoothForm.mpullback ι hι σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F = mextDerivₗ I' 1 α →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 1,
        ωᵣ = F + mextDerivₗ _ 1 γ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ωᵣ F hω hF
  -- `d (ι^* θ) = ι^* dθ = ι^* σ = π^* ω`.
  have hdη : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
      (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        mextDerivₗ I' 1 (SmoothForm.mpullback ι hι θ) := by
    rw [hω, SmoothForm.mextDerivₗ_mpullback]
    congr 1
    exact Subtype.ext ((mextDerivₗ_apply J 1 θ).trans hθ).symm
  -- `ι^* θ` is invariant, as `θ` is and `ι` is equivariant.
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := M) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I') (G := G) (M := P) (n := ∞)
  -- `ι^* θ - α` is basic and descends to `γ`, with `ω = F + d γ`.
  obtain ⟨γ, -, hγ⟩ := exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ hαinv
    (fun g ↦ Subtype.ext <| by
      rw [SmoothForm.coe_mpullback]
      exact SmoothForm.mpullback_smul_mpullback_of_map_smul hι (hιG g)
        (by simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val (hθinv g)))
    (fun p ξ ↦ (hα p ξ).trans (LinearMap.neg_apply (c - κ) ξ).symm)
    (fun p ξ ↦ (mpullback_apply_fundamentalVectorField hι hιG hμ hκ p ξ).trans
      (LinearMap.neg_apply (c - κ) ξ).symm) hF hdη
  exact ⟨γ, hγ⟩

/-- **The reduced class of an exact space is a descended exterior derivative class.** In the
setting of `TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_mextDerivₗ_of_mextDeriv_eq`, the de
Rham classes of the reduced form and of the descended exterior derivative agree: `[ω] = [F]`. -/
theorem deRhamCohomology_mk_eq_of_mextDeriv_eq (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (hι : ContMDiff I' J ∞ ι) (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ)
    {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c - κ) ξ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ωᵣ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2}
      (hωc : ωᵣ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        SmoothForm.mpullback ι hι σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F = mextDerivₗ I' 1 α →
      deRhamCohomology.mk _ 2 ⟨ωᵣ, hωc⟩ = deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ωᵣ F hωc hFc hω hF
  obtain ⟨γ, hγ⟩ :=
    exists_eq_add_mextDerivₗ_of_mextDeriv_eq hθ hθinv hι hιG hμ hκ hαinv hα hω hF
  -- The difference of the two sides is the class of the exact form `d γ`.
  rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff]
  simp only [Submodule.coe_sub, hγ, add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ γ

section ConnectionForm

variable {A : letI := orbitRelQuotientChartedSpace I G I' P
  letI := orbitRelFiberBundle I G I' P
  haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
  SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G P))
    E 1} {β : E →L[ℝ] E →L[ℝ] E}

/-- **The reduced form of an exact space by the curvature of a connection.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_mextDerivₗ_of_mextDeriv_eq`, let `A` be a
connection form of the principal bundle of orbits `P → P ⧸ G`, read on `P` as `A_P`, and suppose
`c - κ` is fixed by the coadjoint action, as for every covector of a torus. If `F` is the two-form
on `P ⧸ G` whose pullback is the pairing `⟨c - κ, F_A⟩` of `c - κ` with the curvature of `A_P`,
then `ω = F + d γ` for a one-form `γ` on `P ⧸ G`. -/
theorem exists_eq_add_mextDerivₗ_of_mextDeriv_eq_of_isConnectionForm
    (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (hι : ContMDiff I' J ∞ ι) (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ)
    (hA : letI := orbitRelQuotientChartedSpace I G I' P
      letI := orbitRelFiberBundle I G I' P
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c - κ) = c - κ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ωᵣ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        SmoothForm.mpullback ι hι σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c - κ))
          (gaugeCurvature β (orbitConnectionForm A)) →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 1,
        ωᵣ = F + mextDerivₗ _ 1 γ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ωᵣ F hω hF
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hc] at hF
  -- The pairing `⟨c - κ, A_P⟩` is invariant and pairs `ξ_P` with `-(c - κ)(ξ)`.
  exact exists_eq_add_mextDerivₗ_of_mextDeriv_eq hθ hθinv hι hιG hμ hκ
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hc g))
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA (c - κ)) hω hF

/-- **The reduced class of an exact space is a curvature class.** In the setting of
`exists_eq_add_mextDerivₗ_of_mextDeriv_eq_of_isConnectionForm`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`, the de Rham class of the reduced form is `[ω] = [F]`, where
`F` descends the curvature pairing `⟨c - κ, F_A⟩`. -/
theorem deRhamCohomology_mk_eq_of_mextDeriv_eq_of_isConnectionForm
    (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (hι : ContMDiff I' J ∞ ι) (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ)
    (hA : letI := orbitRelQuotientChartedSpace I G I' P
      letI := orbitRelFiberBundle I G I' P
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c - κ) = c - κ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ωᵣ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2}
      (hωc : ωᵣ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        SmoothForm.mpullback ι hι σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c - κ))
          (gaugeCurvature β (orbitConnectionForm A)) →
      deRhamCohomology.mk _ 2 ⟨ωᵣ, hωc⟩ = deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ωᵣ F hωc hFc hω hF
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hc] at hF
  exact deRhamCohomology_mk_eq_of_mextDeriv_eq hθ hθinv hι hιG hμ hκ
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hc g))
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA (c - κ)) hωc hFc hω hF

end ConnectionForm

end IsMomentMap

end SmoothTwoForm

end TauCeti
