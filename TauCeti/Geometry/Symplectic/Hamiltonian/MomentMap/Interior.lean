/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConnectedLevel
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Free
import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
import TauCeti.Geometry.Manifold.GroupAction.IdentityPrinciple
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Hessian
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.MomentMap
import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Semidefinite
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The torus acts freely over the interior of the moment polytope

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic
toric manifold; the results below only use `dim M ≤ 2 dim G`. This file proves that `G` acts
freely at every point `x` whose image `μ(x)` lies in the interior of the moment polytope `conv μ(M)`
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range`).

Since locally free points of a symplectic toric manifold are free
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_isotropy_eq_bot`), it suffices to show
that a point `x` with nonzero isotropy algebra `𝔥 = 𝔤_x` maps to the boundary. Effectiveness is
used only to pass from locally free to free; the boundary argument, and
`TauCeti.SmoothTwoForm.IsMomentMap.isotropy_eq_bot_of_mem_interior_convexHull_range`, do not need
it. Such a point is a global minimum of a component `μ^ξ` for some nonzero `ξ ∈ 𝔥`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_ne_zero_isMinOn_of_isotropy_ne_bot`):

* **The linearized isotropy action.** Every `ξ ∈ 𝔥` acts on `T_x M` by the generator `A_ξ` of
  `t ↦ d(exp (t ξ))_x` (`TauCeti.isotropyLinearization`). These operators are skew-adjoint for
  `σ_x`, complex linear for the value at `x` of a `G`-invariant compatible almost complex
  structure (`exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap` in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), and pairwise commuting, since `G` is
  commutative. They vanish on the orbit tangent space `W = 𝔤 · x`, which is fixed by the
  stabilizer, and `W` is isotropic with `dim W = dim G - dim 𝔥`, so
  `dim T_x M = 2 (dim W + dim 𝔥)`.
* **A semidefinite Hessian.** The linear algebra of
  `TauCeti.SymplecticForm.exists_ne_zero_forall_apply_apply_nonneg` gives `ξ ≠ 0` in `𝔥` with
  `σ_x(A_ξ v, v) ≥ 0`. This is the Hessian of `μ^ξ` at its critical point `x`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_ne_zero_forall_criticalHessian_nonneg`), so the Morse
  index of `μ^ξ` there is zero.
* **Local minima are global.** The Morse–Bott component `μ^ξ` has even indices and convexity
  charts, so its local minimum `x` is a global minimum
  (`TauCeti.SmoothTwoForm.IsMomentMap.isMinOn_of_manifoldMorseIndex_eq_zero`).

Then `μ(x)` minimizes the nonzero linear functional `ν ↦ ν(ξ)` on `μ(M)`, hence on its convex hull,
so it is not an interior point.

For an effective action the same linear algebra gives more. If `A_ξ = 0`, every `exp (t ξ)` fixes
`x` with derivative the identity, so it acts trivially and `ξ = 0`
(`TauCeti.injective_isotropyLinearization`). For an injective `A` the semidefinite members span
`𝔥` (`TauCeti.SymplecticForm.span_setOf_forall_apply_apply_nonneg_eq_top`), so the `ξ` such that
`μ^ξ` attains its minimum at `x` span the isotropy algebra
(`TauCeti.SmoothTwoForm.IsMomentMap.span_setOf_isMinOn_eq_isotropy`). This identifies `𝔤_x` with
the annihilator of the face of the moment polytope over `x`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Face`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_ne_zero_forall_criticalHessian_nonneg`: at a point with nonzero isotropy algebra some
  nonzero component of the moment map has a positive semidefinite Hessian.
* `exists_ne_zero_isMinOn_of_isotropy_ne_bot`: a point with nonzero isotropy algebra is a global
  minimum of some nonzero component of the moment map.
* `span_setOf_isMinOn_eq_isotropy`: for an effective action, the components of the moment map
  minimized at `x` span the isotropy algebra `𝔤_x`.
* `isotropy_eq_bot_of_mem_interior_convexHull_range`: over the interior of the moment polytope the
  action is locally free.
* `stabilizer_eq_bot_of_mem_interior_convexHull_range`: for an effective action, over the interior
  of the moment polytope the action is free.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. **14** (1982),
  1–15.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–29.
-/

public section

noncomputable section

open Filter Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- The linear algebra of the isotropy algebra at `x`: the linearized isotropy action `ξ ↦ A_ξ` on
`T_x M` takes values in `sp(T_x M, σ_x)`, has pairwise commuting values that are complex linear for
a compatible complex structure, and vanishes on the isotropic orbit tangent space `W = 𝔤 · x`,
whose dimension satisfies `dim M ≤ 2 (dim W + dim 𝔤_x)`. -/
private theorem exists_isotropy_linearAlgebra
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    ∃ (A : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x →ₗ[ℝ]
        Module.End ℝ (TangentSpace 𝓘(ℝ, E') x))
      (J : AlmostComplexStructure (TangentSpace 𝓘(ℝ, E') x)),
      (hσ.isNondegenerate.symplecticFormAt x).Compatible J ∧
      (∀ ξ η, Commute (A ξ) (A η)) ∧
      (∀ ξ, A ξ ∈ skewAdjointLieSubalgebra (hσ.isNondegenerate.symplecticFormAt x).toBilinForm) ∧
      (∀ ξ, IsComplexLinearMap J J (A ξ)) ∧
      (hσ.isNondegenerate.symplecticFormAt x).IsIsotropic
        ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) ∧
      (∀ ξ, ∀ w ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x, A ξ w = 0) ∧
      finrank ℝ (TangentSpace 𝓘(ℝ, E') x) ≤
        2 * (finrank ℝ ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) +
          finrank ℝ ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)) ∧
      ∀ ξ v, A ξ v = isotropyLinearization 𝓘(ℝ, E') x ξ v := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have hσG := SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) hG
  -- The linearized isotropy action `A : 𝔤_x → sp(T_x M, σ_x)`, `A_ξ = d/dt|₀ d(exp (t ξ))_x`.
  have hσx : ∀ g ∈ MulAction.stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ := fun g _ ↦ hG g
  let A : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x →ₗ[ℝ]
      Module.End ℝ (TangentSpace 𝓘(ℝ, E') x) :=
    (skewAdjointLieSubalgebra
      (hσ.isNondegenerate.symplecticFormAt x).toBilinForm).toSubmodule.subtype.comp
        (hσ.isNondegenerate.isotropySkewAdjoint hσx)
  have hAv (ξ : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)
      (v : TangentSpace 𝓘(ℝ, E') x) : A ξ v = isotropyLinearization 𝓘(ℝ, E') x ξ v :=
    hσ.isNondegenerate.coe_isotropySkewAdjoint_apply hσx ξ v
  have hAeq (ξ : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) :
      A ξ = ((isotropyLinearization 𝓘(ℝ, E') x ξ : E' →ₗ[ℝ] E') :
        Module.End ℝ (TangentSpace 𝓘(ℝ, E') x)) :=
    hσ.isNondegenerate.coe_isotropySkewAdjoint hσx ξ
  -- They lie in `sp(T_x M, σ_x)` and are complex linear for a compatible complex structure `J`.
  obtain ⟨J, hJ, hA⟩ :=
    hσ.isNondegenerate.exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap
      (I := I) hσG x
  refine ⟨A, J, hJ, fun ξ η ↦ ?_, fun ξ ↦ (hσ.isNondegenerate.isotropySkewAdjoint hσx ξ).property,
    fun ξ ↦ hAeq ξ ▸ (hA ξ).2, ?_, fun ξ w hw ↦ ?_, ?_, hAv⟩
  · rw [hAeq, hAeq]
    exact (commute_isotropyLinearization ξ η).map ContinuousLinearMap.toLinearMapRingHom
  -- The orbit tangent space is isotropic, of dimension `dim G - dim 𝔤_x`.
  · exact h.isIsotropic_orbitTangent hσ.isNondegenerate
      (h.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x) (x := x)
  · obtain ⟨ζ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hw
    rw [hAv, InfinitesimalAction.fundamental_apply]
    exact isotropyLinearization_apply_fundamentalVectorField ξ ζ
  · have :=
      (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).finrank_orbitTangent_add_finrank_isotropy x
    rw [finrank_tangentSpace (I := I) (1 : G)] at this
    rw [finrank_tangentSpace (I := 𝓘(ℝ, E')) x]
    omega

omit [IsTopologicalGroup G] [CompactSpace G] [CompactSpace M] [PreconnectedSpace M] in
/-- At a point `x` with `ξ ∈ 𝔤_x`, the Hessian of the component `μ^ξ` is the quadratic form
`v ↦ σ_x(A_ξ v, v)` of the linearized isotropy action. -/
private theorem criticalHessian_eq_symplecticFormAt
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic) {x : M} (ξ : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)
    (v : TangentSpace 𝓘(ℝ, E') x) :
    criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y ξ) x v v =
      hσ.isNondegenerate.symplecticFormAt x (isotropyLinearization 𝓘(ℝ, E') x ξ v) v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  rw [h.criticalHessian_apply_eq_eval₂_isotropyLinearization hσ.isNondegenerate]
  exact (hσ.isNondegenerate.symplecticFormAt_apply x _ v).symm

/-- A component `μ^ξ` with `ξ ∈ 𝔤_x` whose Hessian at its critical point `x` is positive
semidefinite has Morse index zero there, so `x` is a global minimum of it. -/
private theorem isMinOn_of_forall_criticalHessian_nonneg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {x : M} {ξ : GroupLieAlgebra I G}
    (hξx : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)
    (hξ : ∀ v, 0 ≤ criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y ξ) x v v) :
    IsMinOn (fun y ↦ μ y ξ) univ x := by
  have h0 : manifoldMorseIndex 𝓘(ℝ, E') (fun y ↦ μ y ξ) x = 0 := by
    rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
    refine (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 fun v ↦ ?_
    rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply]
    exact hξ v
  exact h.isMinOn_of_manifoldMorseIndex_eq_zero hσ.isNondegenerate
    (SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) hG)
    ((h.mem_criticalPoints_iff_mem_isotropy (hσ.isNondegenerate.nondegenerate_bilinFormAt x) _).2
      hξx) h0

/-- **A point with nonzero isotropy algebra has a semidefinite Hessian.** Let a compact commutative
Lie group `G` act smoothly on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the isotropy algebra `𝔤_x` is
nonzero, then there is a nonzero `ξ ∈ 𝔤_x` such that the Hessian of the component `μ^ξ` at its
critical point `x` is positive semidefinite. -/
theorem exists_ne_zero_forall_criticalHessian_nonneg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hx : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x ≠ ⊥) :
    ∃ ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x, ξ ≠ 0 ∧
      ∀ v, 0 ≤ criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y ξ) x v v := by
  obtain ⟨A, J, hJ, hcomm, hskew, hAJ, hW, hAW, hdim', hAv⟩ :=
    exists_isotropy_linearAlgebra h hσ hG hdim x
  have : Nontrivial ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) :=
    Submodule.nontrivial_iff_ne_bot.2 fun h0 ↦ hx ((LieSubalgebra.toSubmodule_eq_bot _).1 h0)
  obtain ⟨ξ, hξ0, hξ⟩ :=
    SymplecticForm.exists_ne_zero_forall_apply_apply_nonneg hJ A hcomm hskew hAJ hW hAW hdim'
  refine ⟨ξ, ξ.property, fun h' ↦ hξ0 (Subtype.ext h'), fun v ↦ ?_⟩
  rw [criticalHessian_eq_symplecticFormAt h hσ ξ v, ← hAv]
  exact hξ v

/-- **A point with nonzero isotropy algebra is a minimum of a moment map component.** Let a compact
commutative Lie group `G` act smoothly on a compact connected symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the isotropy
algebra `𝔤_x` is nonzero, then there is a nonzero `ξ ∈ 𝔤_x` such that the component `μ^ξ` attains
its minimum at `x`. -/
theorem exists_ne_zero_isMinOn_of_isotropy_ne_bot
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hx : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x ≠ ⊥) :
    ∃ ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x, ξ ≠ 0 ∧
      IsMinOn (fun y ↦ μ y ξ) univ x := by
  obtain ⟨ξ, hξx, hξ0, hξ⟩ := h.exists_ne_zero_forall_criticalHessian_nonneg hσ hG hdim hx
  exact ⟨ξ, hξx, hξ0, isMinOn_of_forall_criticalHessian_nonneg h hσ hG hξx hξ⟩

/-- **The components minimized at a point span its isotropy algebra.** Let a compact commutative
Lie group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. Then for every
`x ∈ M` the elements `ξ` such that the component `μ^ξ` attains its minimum at `x` span the
isotropy algebra `𝔤_x`. -/
theorem span_setOf_isMinOn_eq_isotropy [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    Submodule.span ℝ {ξ | IsMinOn (fun y ↦ μ y ξ) univ x} =
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  refine le_antisymm (Submodule.span_le.2 fun ξ hξ ↦ ?_) ?_
  -- A minimum of `μ^ξ` is a critical point, so `ξ ∈ 𝔤_x`.
  · exact (h.mem_criticalPoints_iff_mem_isotropy (hσ.isNondegenerate.nondegenerate_bilinFormAt x)
      ξ).1 (IsLocalMin.mem_criticalPoints (hξ.isLocalMin univ_mem)
        BoundarylessManifold.isInteriorPoint)
  -- For an effective action the linearized isotropy action is injective, so its semidefinite
  -- members span `𝔤_x`, and each of them is minimized at `x`.
  obtain ⟨A, J, hJ, hcomm, hskew, hAJ, hW, hAW, hdim', hAv⟩ :=
    exists_isotropy_linearAlgebra h hσ hG hdim x
  have hA : Function.Injective A := fun ξ η hξη ↦ injective_isotropyLinearization 𝓘(ℝ, E') I x
    (ContinuousLinearMap.ext fun v ↦ (hAv ξ v).symm.trans ((congrArg (· v) hξη).trans (hAv η v)))
  have hspan := SymplecticForm.span_setOf_forall_apply_apply_nonneg_eq_top hJ hA hcomm hskew hAJ
    hW hAW hdim'
  rw [← Submodule.map_subtype_top
    ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule, ← hspan,
    Submodule.map_span]
  refine Submodule.span_mono (Set.image_subset_iff.2 fun ξ hξ ↦ ?_)
  rw [Set.mem_preimage, Submodule.subtype_apply, Set.mem_ofPred_eq]
  refine isMinOn_of_forall_criticalHessian_nonneg h hσ hG ξ.property fun v ↦ ?_
  rw [criticalHessian_eq_symplecticFormAt h hσ ξ v, ← hAv]
  exact hξ v

/-- **The action is locally free over the interior of the moment polytope.** Let a compact
commutative Lie group `G` act smoothly on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If `μ(x)`, read in the
continuous dual `𝔤*`, is an interior point of the moment polytope `conv μ(M)`, then the isotropy
algebra `𝔤_x` is trivial. -/
theorem isotropy_eq_bot_of_mem_interior_convexHull_range
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))) :
    (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥ := by
  by_contra hne
  obtain ⟨ξ, -, hξ0, hmin⟩ := h.exists_ne_zero_isMinOn_of_isotropy_ne_bot hσ hG hdim hne
  set f : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  -- `ξ : GroupLieAlgebra I G` is a tangent vector at `1`, a vector of `E` by definition, and
  -- evaluation at it is a linear functional on `𝔤*` that `μ(x)` minimizes on the moment image.
  set φ : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (show E from ξ)
  have hφ (y : M) : φ (f y) = μ y ξ :=
    (ContinuousLinearMap.apply_apply _ _).trans
      (congrFun (LinearMap.coe_toContinuousLinearMap' (μ y)) ξ)
  have hhull : convexHull ℝ (range f) ⊆ {ν | φ (f x) ≤ φ ν} :=
    convexHull_min (range_subset_iff.2 fun y ↦ by
      simpa only [mem_ofPred_eq, hφ] using isMinOn_univ_iff.1 hmin y)
      (convex_halfSpace_ge φ.isLinear _)
  -- So `φ` has a local minimum at the interior point `f x`, and its derivative `φ` vanishes.
  have hloc : IsLocalMin φ (f x) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hx) hhull
  have hφ0 : φ = 0 := hloc.hasFDerivAt_eq_zero φ.hasFDerivAt
  have hξE : (show E from ξ) ≠ 0 := hξ0
  obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (V := E) hξE
  exact hψ (congrArg (fun L : StrongDual ℝ E →L[ℝ] ℝ ↦ L ψ) hφ0)

/-- **The torus acts freely over the interior of the moment polytope.** Let a compact commutative
Lie group `G`, such as a torus, act smoothly and effectively on a compact connected symplectic
manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with
`dim M ≤ 2 dim G`. If `μ(x)`, read in the continuous dual `𝔤*`, is an interior point of the moment
polytope `conv μ(M)`, then the stabilizer of `x` is trivial. -/
theorem stabilizer_eq_bot_of_mem_interior_convexHull_range [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))) :
    MulAction.stabilizer G x = ⊥ :=
  h.stabilizer_eq_bot_of_isotropy_eq_bot hσ hG hdim
    (h.isotropy_eq_bot_of_mem_interior_convexHull_range hσ hG hdim hx)

end TauCeti.SmoothTwoForm.IsMomentMap
