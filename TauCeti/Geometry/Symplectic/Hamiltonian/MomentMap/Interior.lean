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
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.MomentMap
import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Semidefinite
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# The torus acts freely over the interior of the moment polytope

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic
toric manifold; the results below only use `dim M ≤ 2 dim G`. This file proves that `G` acts
freely at every point `x` whose image `μ(x)` lies in the interior of the moment polytope `conv μ(M)`
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range`), and
only there
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_iff_mem_interior_convexHull_range`).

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
  `TauCeti.SymplecticForm.exists_ne_zero_forall_apply_apply_nonneg`, applied to `ξ ↦ -A_ξ`, gives
  `ξ ≠ 0` in `𝔥` with `-σ_x(A_ξ v, v) ≥ 0`. This is the Hessian of `μ^ξ` at its critical point `x`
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
`𝔥` (`TauCeti.SymplecticForm.span_setOf_forall_apply_apply_nonneg`), so the `ξ` such that
`μ^ξ` attains its minimum at `x` span the isotropy algebra
(`TauCeti.SmoothTwoForm.IsMomentMap.span_setOf_isMinOn_eq_isotropy`). This identifies `𝔤_x` with
the annihilator of the two-sided directions of the moment polytope at `μ(x)`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Face`.

Conversely, a point `x` over the boundary of the moment polytope has nonzero isotropy algebra
(`TauCeti.SmoothTwoForm.IsMomentMap.isotropy_ne_bot_of_notMem_interior_convexHull_range`). A
supporting hyperplane of `conv μ(M)` at `μ(x)` is a level set of the evaluation at some nonzero
`ξ ∈ 𝔤`, since `𝔤` is finite-dimensional, so the component `μ^ξ` is maximal at `x`. Then `x` is a
critical point of `μ^ξ`, that is `ξ_M(x) = 0`. This direction uses neither compactness nor
`dim M ≤ 2 dim G`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_ne_zero_forall_criticalHessian_nonneg`: at a point with nonzero isotropy algebra some
  nonzero component of the moment map has a positive semidefinite Hessian.
* `span_setOf_forall_criticalHessian_nonneg`: if the linearized isotropy action at `x` is
  injective, the members of `𝔤_x` with a positive semidefinite Hessian span `𝔤_x`.
* `isMinOn_of_forall_criticalHessian_nonneg`: a component `μ^ξ`, `ξ ∈ 𝔤_x`, with a positive
  semidefinite Hessian at `x` attains its minimum at `x`.
* `exists_ne_zero_isMinOn_of_isotropy_ne_bot`: a point with nonzero isotropy algebra is a global
  minimum of some nonzero component of the moment map.
* `span_setOf_isMinOn_eq_isotropy`: for an effective action, the components of the moment map
  minimized at `x` span the isotropy algebra `𝔤_x`.
* `isotropy_eq_bot_of_mem_interior_convexHull_range`: over the interior of the moment polytope the
  action is locally free.
* `stabilizer_eq_bot_of_mem_interior_convexHull_range`: for an effective action, over the interior
  of the moment polytope the action is free.
* `eventually_stabilizer_eq_bot_of_mem_interior_convexHull_range`: for an effective action, the
  action is free near every point over the interior of the moment polytope.
* `isotropy_ne_bot_of_notMem_interior_convexHull_range`: over the boundary of the moment polytope
  the isotropy algebra is nonzero.
* `isotropy_eq_bot_iff_mem_interior_convexHull_range`,
  `stabilizer_eq_bot_iff_mem_interior_convexHull_range`: the action is locally free, and for an
  effective action free, exactly over the interior of the moment polytope.
* `convexHull_range_subset_closure_interior`: for an effective action, the moment polytope lies in
  the closure of its interior.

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

/-- **The linear algebra of the isotropy action.** On a compact connected symplectic manifold
without boundary with a smooth symplectic action of a compact commutative Lie group, with moment
map `μ` and `dim M ≤ 2 dim G`, the negated linearized isotropy action
`A : 𝔤_x → sp(T_x M, σ_x)`, `A_ξ = L_{-ξ}`, at `x` satisfies the hypotheses of
`TauCeti.SymplecticForm.exists_ne_zero_forall_apply_apply_nonneg`, with the orbit tangent space as
the fixed isotropic subspace, and `σ_x(A_ξ v, v)` is the Hessian of `μ^ξ` at its critical point
`x`. -/
private theorem exists_isotropyLinearization_data
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    ∃ (A : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x →ₗ[ℝ]
        Module.End ℝ (TangentSpace 𝓘(ℝ, E') x))
      (J : AlmostComplexStructure (TangentSpace 𝓘(ℝ, E') x))
      (W : Submodule ℝ (TangentSpace 𝓘(ℝ, E') x)),
      (∀ ξ v, A ξ v = isotropyLinearization 𝓘(ℝ, E') x (-ξ) v) ∧
      (∀ (ξ : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) v,
        criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y ξ) x v v =
          hσ.isNondegenerate.symplecticFormAt x (A ξ v) v) ∧
      (hσ.isNondegenerate.symplecticFormAt x).Compatible J ∧
      (∀ ξ η, Commute (A ξ) (A η)) ∧
      (∀ ξ, A ξ ∈ skewAdjointLieSubalgebra (hσ.isNondegenerate.symplecticFormAt x).toBilinForm) ∧
      (∀ ξ, IsComplexLinearMap J J (A ξ)) ∧
      (hσ.isNondegenerate.symplecticFormAt x).IsIsotropic W ∧ (∀ ξ, ∀ w ∈ W, A ξ w = 0) ∧
      finrank ℝ (TangentSpace 𝓘(ℝ, E') x) ≤
        2 * (finrank ℝ W + finrank ℝ ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x))
    := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have hσG := SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) hG
  set a := InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M with ha
  -- The negated linearized isotropy action `A : 𝔤_x → sp(T_x M, σ_x)`,
  -- `A_ξ = d/dt|₀ d(exp (-t ξ))_x`.
  have hσx : ∀ g ∈ MulAction.stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ := fun g _ ↦ hG g
  let A : a.isotropy x →ₗ[ℝ] Module.End ℝ (TangentSpace 𝓘(ℝ, E') x) :=
    (skewAdjointLieSubalgebra
      (hσ.isNondegenerate.symplecticFormAt x).toBilinForm).toSubmodule.subtype.comp
        ((hσ.isNondegenerate.isotropySkewAdjoint hσx).comp (-LinearMap.id))
  have hAv (ξ : a.isotropy x) (v : TangentSpace 𝓘(ℝ, E') x) :
      A ξ v = isotropyLinearization 𝓘(ℝ, E') x (-ξ) v :=
    hσ.isNondegenerate.coe_isotropySkewAdjoint_apply hσx (-ξ) v
  have hAeq (ξ : a.isotropy x) :
      A ξ = ((isotropyLinearization 𝓘(ℝ, E') x (-ξ) : E' →ₗ[ℝ] E') :
        Module.End ℝ (TangentSpace 𝓘(ℝ, E') x)) :=
    hσ.isNondegenerate.coe_isotropySkewAdjoint hσx (-ξ)
  -- They lie in `sp(T_x M, σ_x)` and are complex linear for a compatible complex structure `J`.
  obtain ⟨J, hJ, hA⟩ :=
    hσ.isNondegenerate.exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap
      (I := I) hσG x
  refine ⟨A, J, a.orbitTangent x, hAv, fun ξ v ↦ ?_, hJ, fun ξ η ↦ ?_,
    fun ξ ↦ (hσ.isNondegenerate.isotropySkewAdjoint hσx (-ξ)).property,
    fun ξ ↦ hAeq ξ ▸ (hA (-ξ)).2, ?_, fun ξ w hw ↦ ?_, ?_⟩
  -- The Hessian of `μ^ξ` at `x` is `-σ_x(L_ξ v, w) = σ_x(A_ξ v, w)`.
  · rw [h.criticalHessian_apply_eq_eval₂_isotropyLinearization hσ.isNondegenerate,
      hσ.isNondegenerate.symplecticFormAt_apply, hAv, map_neg]
    exact (SmoothBundleForm.eval₂_neg_left ..).symm
  · rw [hAeq, hAeq]
    exact (commute_isotropyLinearization (-ξ) (-η)).map ContinuousLinearMap.toLinearMapRingHom
  -- The orbit tangent space is isotropic, of dimension `dim G - dim 𝔤_x`, and killed by `A`.
  · exact h.isIsotropic_orbitTangent hσ.isNondegenerate
      (h.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x) (x := x)
  · obtain ⟨ζ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hw
    rw [hAv, map_neg]
    refine neg_eq_zero.2 ?_
    rw [ha, InfinitesimalAction.fundamental_apply]
    exact isotropyLinearization_apply_fundamentalVectorField ξ ζ
  · have := a.finrank_orbitTangent_add_finrank_isotropy x
    rw [finrank_tangentSpace (I := I) (1 : G), ha] at this
    rw [finrank_tangentSpace (I := 𝓘(ℝ, E')) x, ha]
    omega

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
  obtain ⟨A, J, W, -, hH, hJ, hcomm, hskew, hAJ, hW, hAW, hdim'⟩ :=
    exists_isotropyLinearization_data h hσ hG hdim x
  have : Nontrivial ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) :=
    Submodule.nontrivial_iff_ne_bot.2 fun h0 ↦ hx ((LieSubalgebra.toSubmodule_eq_bot _).1 h0)
  obtain ⟨ξ, hξ0, hξ⟩ :=
    SymplecticForm.exists_ne_zero_forall_apply_apply_nonneg hJ A hcomm hskew hAJ hW hAW hdim'
  exact ⟨ξ, ξ.property, fun h' ↦ hξ0 (Subtype.ext h'), fun v ↦ (hH ξ v).symm ▸ hξ v⟩

/-- **The isotropy algebra is spanned by its members with semidefinite Hessians.** Let a compact
commutative Lie group `G` act smoothly on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the linearized
isotropy action of `𝔤_x` on `T_x M` is injective, then the `ξ ∈ 𝔤_x` for which the Hessian of
`μ^ξ` at its critical point `x` is positive semidefinite span `𝔤_x`. -/
theorem span_setOf_forall_criticalHessian_nonneg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hinj : Function.Injective (isotropyLinearization (I := I) (G := G) 𝓘(ℝ, E') x)) :
    Submodule.span ℝ {ξ : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x |
      ∀ v, 0 ≤ criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y ξ) x v v} = ⊤ := by
  obtain ⟨A, J, W, hAv, hH, hJ, hcomm, hskew, hAJ, hW, hAW, hdim'⟩ :=
    exists_isotropyLinearization_data h hσ hG hdim x
  have hA : Function.Injective A := fun ξ η hξη ↦ neg_injective <| hinj <|
    ContinuousLinearMap.ext fun v ↦
      (hAv ξ v).symm.trans ((LinearMap.congr_fun hξη v).trans (hAv η v))
  simpa only [hH] using
    SymplecticForm.span_setOf_forall_apply_apply_nonneg hJ hA hcomm hskew hAJ hW hAW hdim'

/-- **A component with a semidefinite Hessian is minimized at its critical point.** Let a compact
commutative Lie group `G` act smoothly on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`. If `ξ` lies in the isotropy algebra `𝔤_x` and the
Hessian of the component `μ^ξ` at its critical point `x` is positive semidefinite, then `μ^ξ`
attains its minimum at `x`. -/
theorem isMinOn_of_forall_criticalHessian_nonneg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {x : M} {ξ : GroupLieAlgebra I G}
    (hξx : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)
    (hξ : ∀ v, 0 ≤ criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y ξ) x v v) :
    IsMinOn (fun y ↦ μ y ξ) univ x := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  -- A positive semidefinite Hessian has Morse index zero, so the local minimum `x` of the
  -- Morse–Bott function `μ^ξ` is a global minimum.
  have h0 : manifoldMorseIndex 𝓘(ℝ, E') (fun y ↦ μ y ξ) x = 0 := by
    rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
    refine (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 fun v ↦ ?_
    rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply]
    exact hξ v
  exact h.isMinOn_of_manifoldMorseIndex_eq_zero hσ.isNondegenerate
    (SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) hG)
    ((h.mem_criticalPoints_iff_mem_isotropy (hσ.isNondegenerate.nondegenerate_bilinFormAt x) _).2
      hξx) h0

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
  exact ⟨ξ, hξx, hξ0, h.isMinOn_of_forall_criticalHessian_nonneg hσ hG hξx hξ⟩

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
  · exact h.mem_isotropy_of_isLocalMin (hσ.isNondegenerate.nondegenerate_bilinFormAt x)
      (hξ.isLocalMin univ_mem) BoundarylessManifold.isInteriorPoint
  -- For an effective action the linearized isotropy action is injective, so its members with a
  -- semidefinite Hessian span `𝔤_x`, and each of them is minimized at `x`.
  have hspan := h.span_setOf_forall_criticalHessian_nonneg hσ hG hdim
    (injective_isotropyLinearization 𝓘(ℝ, E') I x)
  rw [← Submodule.map_subtype_top
    ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule, ← hspan,
    Submodule.map_span]
  exact Submodule.span_mono (Set.image_subset_iff.2 fun ξ hξ ↦
    h.isMinOn_of_forall_criticalHessian_nonneg hσ hG ξ.property hξ)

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

/-- **The torus acts freely near every point over the interior of the moment polytope.** Under the
hypotheses of `stabilizer_eq_bot_of_mem_interior_convexHull_range`, the stabilizer is trivial at
every point near `x`, since the points of `M` over the open interior of `conv μ(M)` form an open
set. -/
theorem eventually_stabilizer_eq_bot_of_mem_interior_convexHull_range [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))) :
    ∀ᶠ y in 𝓝 x, MulAction.stabilizer G y = ⊥ :=
  Filter.mem_of_superset
    (h.contMDiff_toContinuousLinearMap.continuous.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hx)) fun _ hy ↦
      h.stabilizer_eq_bot_of_mem_interior_convexHull_range hσ hG hdim hy

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] in
/-- **Points over the boundary of the moment polytope have nonzero isotropy.** Let a commutative
Lie group `G` act smoothly on a symplectic manifold `(M, σ)` without boundary, with moment map
`μ`. If `μ(x)`, read in the continuous dual `𝔤*`, is not an interior
point of the moment polytope `conv μ(M)`, then the isotropy algebra `𝔤_x` is nonzero: some nonzero
`ξ` has `μ^ξ` maximal at `x`, so `x` is a critical point of `μ^ξ` and `ξ_M(x) = 0`. -/
theorem isotropy_ne_bot_of_notMem_interior_convexHull_range
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic) {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∉
      interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))) :
    (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x ≠ ⊥ := by
  have hf (y : M) (ξ : GroupLieAlgebra I G) :
      (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ξ = μ y ξ :=
    congrFun (LinearMap.coe_toContinuousLinearMap' (μ y)) ξ
  obtain ⟨l, hl0, hl⟩ := Convex.exists_strongDual_ne_zero_forall_le_of_notMem_interior
    (convex_convexHull ℝ _) ⟨_, subset_convexHull ℝ _ (mem_range_self x)⟩ hx
  -- Since `𝔤` is finite-dimensional, the functional `l` on `𝔤*` is evaluation at some `ξ ∈ 𝔤`.
  set ξ : GroupLieAlgebra I G := (TauCeti.inclusionInDoubleDualEquiv ℝ E).symm l
  have hξ (ν : StrongDual ℝ E) : l ν = ν ξ :=
    (TauCeti.apply_inclusionInDoubleDualEquiv_symm l ν).symm
  have hξ0 : ξ ≠ 0 := (TauCeti.inclusionInDoubleDualEquiv ℝ E).symm.map_ne_zero_iff.2 hl0
  -- The component `μ^ξ` attains its maximum at `x`, so `x` is a critical point of it.
  have hmax : IsLocalMax (fun y ↦ μ y ξ) x := Filter.Eventually.of_forall fun y ↦ by
    have := hl _ (subset_convexHull ℝ _ (mem_range_self y))
    rwa [hξ, hξ, hf, hf] at this
  have hmem : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x :=
    (h.mem_criticalPoints_iff_mem_isotropy (hσ.isNondegenerate.nondegenerate_bilinFormAt x) _).1
      (hmax.mem_criticalPoints BoundarylessManifold.isInteriorPoint)
  intro hbot
  rw [hbot, LieSubalgebra.mem_bot] at hmem
  exact hξ0 hmem

/-- **The action is locally free exactly over the interior of the moment polytope.** Let a compact
commutative Lie group `G` act smoothly on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. The isotropy algebra
`𝔤_x` is trivial exactly when `μ(x)`, read in the continuous dual `𝔤*`, is an interior point of the
moment polytope `conv μ(M)`. -/
theorem isotropy_eq_bot_iff_mem_interior_convexHull_range
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} :
    (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥ ↔
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
        interior (convexHull ℝ
          (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))) :=
  ⟨fun hx ↦ by_contra fun hint ↦ h.isotropy_ne_bot_of_notMem_interior_convexHull_range hσ hint hx,
    h.isotropy_eq_bot_of_mem_interior_convexHull_range hσ hG hdim⟩

/-- **The torus acts freely exactly over the interior of the moment polytope.** Let a compact
commutative Lie group `G`, such as a torus, act smoothly and effectively on a compact connected
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with
`dim M ≤ 2 dim G`. The stabilizer of `x` is trivial exactly when `μ(x)`, read in the continuous
dual `𝔤*`, is an interior point of the moment polytope `conv μ(M)`. -/
theorem stabilizer_eq_bot_iff_mem_interior_convexHull_range [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} :
    MulAction.stabilizer G x = ⊥ ↔
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
        interior (convexHull ℝ
          (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))) := by
  rw [h.stabilizer_eq_bot_iff_isotropy_eq_bot hσ hG hdim]
  exact h.isotropy_eq_bot_iff_mem_interior_convexHull_range hσ hG hdim

/-- **The interior of the moment polytope is dense in it.** Let a compact commutative Lie group
`G`, such as a torus, act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. Then
the moment polytope `Δ = conv μ(M)` lies in the closure of its interior. -/
theorem convexHull_range_subset_closure_interior [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) :
    convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⊆
      closure (interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))) := by
  obtain ⟨U, -, hUd, hU⟩ := h.exists_isOpen_dense_forall_stabilizer_eq_bot hσ hG hdim
  refine convexHull_min ?_ (convex_convexHull ℝ _).interior.closure
  rintro _ ⟨y, rfl⟩
  refine closure_mono ?_ (mem_closure_image (f := fun y ↦
    (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))
      h.contMDiff_toContinuousLinearMap.continuous.continuousAt (hUd y))
  rintro _ ⟨z, hz, rfl⟩
  exact (h.stabilizer_eq_bot_iff_mem_interior_convexHull_range hσ hG hdim).1 (hU z hz)

end TauCeti.SmoothTwoForm.IsMomentMap
