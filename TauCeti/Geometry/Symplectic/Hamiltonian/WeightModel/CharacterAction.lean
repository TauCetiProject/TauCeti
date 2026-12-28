/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Twist
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Orbit
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Twist

/-!
# The weight model as a Hamiltonian space of a group acting through characters

Let `G` be a commutative Lie group with Lie algebra `𝔤`, and let `χ_k : G → S¹`, `k ∈ ι`, be
continuous characters with real weights `α_k ∈ 𝔤*`, `χ_k (exp ξ) = e^{i α_k(ξ)}`. Then `G` acts on
`ℂ^ι = EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` by multiplying the coordinate `z_k = q_k + i p_k`
by `χ_k(g)` (`TauCeti.characterRotationAction`), that is by the rotation
`weightRotation (arg ∘ χ g)`. This file makes it a Hamiltonian `G`-space:

* **A smooth linear action.** The rotations by unit complex numbers compose by multiplication
  (`TauCeti.weightRotation_arg_mul`), so this is a linear action of `G`
  (`TauCeti.characterRotationAction`), and it is jointly smooth when `G` is finite-dimensional
  (`TauCeti.contMDiffSMul_characterRotationAction`), since continuous characters are smooth.
* **The exponential acts by the weights.** `exp ξ` acts by the rotation by the angles `α_k(ξ)`
  (`TauCeti.mulInvariantExp_smul_eq_weightRotation`), so the fundamental vector field of `ξ` is
  the infinitesimal rotation `weightGenerator (α ξ)`
  (`TauCeti.fundamentalLinearMap_eq_weightGenerator`).
* **The moment map.** The action is by rotations, which preserve the standard symplectic form, so
  it is a Hamiltonian torus action whose moment map is the quadratic moment map of a linear
  symplectic action (`TauCeti.hamiltonianTorusData_linearActionMomentMap_of_smul_eq_weightRotation`,
  an instance of `TauCeti.SymplecticForm.hamiltonianTorusData_linearActionMomentMap`). That moment
  map is the
  moment map of the weight model, `μ(q, p) = -½ Σ_k (q_k² + p_k²) α_k` (`TauCeti.weightMomentMap`)
  (`TauCeti.linearActionMomentMap_apply_eq_weightMomentMap_apply`,
  `TauCeti.toContinuousLinearMap_linearActionMomentMap`).
* **Its automorphisms are moment twists.** If the weights map `𝔤` onto `ℝ^ι`, then every smooth
  map over an open set of `𝔤*` which commutes with `G`, preserves `μ` and preserves the standard
  form is, near every point, the moment twist `x ↦ exp (k (μ x)) • x` (`TauCeti.momentTwist`) by
  the gradient `k = ∇F` of a smooth function of the moment map
  (`TauCeti.exists_hasFDerivAt_eq_momentTwist_linearActionMomentMap`). This holds also at the points
  with vanishing coordinates, whose stabilizers are nontrivial.

The open `G`-invariant subsets of this space are the local models of a symplectic toric manifold
near its orbits: near a fixed point, in the weight normal form
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`), `G` acts by exactly such rotations,
and near an orbit over the relative interior of a face of the moment polytope the model is the
invariant set where the coordinates of the facets not containing that face do not vanish. Since
this space is itself a manifold with a Hamiltonian action of `G`, whose equivariant moment map is
part of the Hamiltonian torus data above, it is a candidate for the orbit comparison theorem
`exists_partialDiffeomorph_apply_eq_of_symplecticSlice`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`. That theorem has further hypotheses, not checked
here: among them, `G` is compact (for instance a torus), both forms are closed and nondegenerate,
the two points have equal moment values, and their stabilizers and symplectic slice
representations match. Two local isomorphisms of toric
manifolds over a face then differ by one of the automorphisms classified here, as in the
uniqueness half of Delzant's classification.

## Main definitions

* `TauCeti.characterRotationAction χ`: the action of `G` on `ℂ^ι` through the characters `χ`.

## Main results

* `TauCeti.stdSymplecticForm_smul_characterRotationAction`: the action through characters
  preserves the standard symplectic form.
* `TauCeti.contMDiffSMul_characterRotationAction`: the action through characters is smooth.
* `TauCeti.mulInvariantExp_smul_eq_weightRotation`: `exp ξ` acts by the rotation by `α(ξ)`.
* `TauCeti.fundamentalLinearMap_eq_weightGenerator`: the fundamental vector fields are the
  infinitesimal rotations by the weights; `TauCeti.apply_fundamentalLinearMap_eq_weightGenerator`
  reads them in such coordinates on any linear representation.
* `TauCeti.linearActionMomentMap_apply_eq_weightMomentMap_apply`: its moment map is the moment map
  `weightMomentMap α` of the weight model;
  `TauCeti.linearActionMomentMap_apply_eq_weightMomentMap_apply_of_continuousLinearMap` reads the
  quadratic moment map of any symplectic representation in such coordinates.
* `TauCeti.hamiltonianTorusData_linearActionMomentMap_of_smul_eq_weightRotation`: for commutative
  `G`, it is a Hamiltonian torus action whose moment map is the quadratic moment map of the
  action.
* `TauCeti.exists_hasFDerivAt_eq_momentTwist_linearActionMomentMap`: its automorphisms over open
  sets of `𝔤*` are, near every point, moment twists by gradients.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (local models over the faces of the
  polytope).
-/

public section

noncomputable section

open Complex
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι : Type*} [Fintype ι]

/-! ### The action of a group through characters -/

section Action

variable {G : Type*} [Group G] {F : Type*} [FunLike F G Circle] [MonoidHomClass F G Circle]
  (χ : ι → F)

/-- The action of a group `G` on `ℂ^ι` through characters `χ_k : G → S¹`: `g` multiplies
the coordinate `z_k = q_k + i p_k` by `χ_k(g)`, that is
`g • z = weightRotation (fun k ↦ arg (χ_k g)) z`. It is linear, and it is not an instance since it
depends on the characters. -/
@[instance_reducible]
def characterRotationAction : DistribMulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  smul g z := weightRotation (fun k ↦ arg (χ k g : ℂ)) z
  one_smul z := by
    -- Unfold the action to the rotation defining it.
    change weightRotation _ z = z
    rw [funext fun k ↦ congrArg (fun u : Circle ↦ arg (u : ℂ)) (map_one (χ k)), Circle.coe_one,
      arg_one]
    exact congrArg (· z) (weightRotation_zero (ι := ι))
  mul_smul g h z := by
    -- Unfold the action to the rotations defining it.
    change weightRotation _ z = weightRotation _ (weightRotation _ z)
    rw [funext fun k ↦ congrArg (fun u : Circle ↦ arg (u : ℂ)) (map_mul (χ k) g h)]
    exact congrArg (· z) (weightRotation_arg_mul (fun k ↦ χ k g) fun k ↦ χ k h)
  smul_zero g := map_zero _
  smul_add g z w := map_add _ z w

/-- Through the characters `χ`, `g` acts by the rotation `zₖ ↦ χₖ(g) zₖ`. -/
theorem characterRotationAction_smul_def (g : G) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    letI := characterRotationAction χ
    g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z :=
  (rfl)

/-- The action through characters preserves the standard symplectic form, since it acts by
rotations. -/
theorem stdSymplecticForm_smul_characterRotationAction (g : G)
    (u w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    letI := characterRotationAction χ
    stdSymplecticForm (g • u) (g • w) = stdSymplecticForm u w := by
  rw [characterRotationAction_smul_def, characterRotationAction_smul_def]
  exact stdSymplecticForm_weightRotation _ u w

/-- The action through characters is real-linear. -/
theorem smulCommClass_characterRotationAction :
    letI := characterRotationAction χ
    SMulCommClass G ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  letI := characterRotationAction χ
  ⟨fun g r z ↦ by
    rw [characterRotationAction_smul_def, characterRotationAction_smul_def, map_smul]⟩

attribute [local instance] finrank_real_complex_fact'

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] [ContinuousMapClass F G Circle]

/-- **The action through characters is smooth.** For a finite-dimensional Lie group `G`, the
action of `G` on `ℂ^ι` through continuous characters is jointly smooth, since continuous characters
of Lie groups are smooth. -/
theorem contMDiffSMul_characterRotationAction :
    letI := characterRotationAction χ
    ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ G
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := by
  let := characterRotationAction χ
  -- The characters, read in `ℂ`, are smooth.
  -- Elaborated after the charted space of `Circle` is fixed; as a plain term, unification picks
  -- the sphere's instance first and fails.
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle ↦ (u : ℂ) := by
    exact contMDiff_coe_sphere
  have hχ (k : ι) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g : G ↦ (χ k g : ℂ) :=
    hcoe.comp (Lie.contMDiff_of_continuous_monoidHom (I' := 𝓡 1) (χ k) (map_continuous (χ k)))
  have hre (k : ι) : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) 𝓘(ℝ) ∞
      fun p : G × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ (χ k p.1 : ℂ).re :=
    reCLM.contDiff.contMDiff.comp ((hχ k).comp contMDiff_fst)
  have him (k : ι) : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) 𝓘(ℝ) ∞
      fun p : G × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ (χ k p.1 : ℂ).im :=
    imCLM.contDiff.contMDiff.comp ((hχ k).comp contMDiff_fst)
  -- The coordinates `q_k`, `p_k` of the point are smooth.
  have hq (k : ι) : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) 𝓘(ℝ) ∞
      fun p : G × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ p.2.1 k :=
    ((PiLp.proj 2 (fun _ : ι ↦ ℝ) k).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι))).contMDiff.comp contMDiff_snd
  have hp (k : ι) : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) 𝓘(ℝ) ∞
      fun p : G × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ p.2.2 k :=
    ((PiLp.proj 2 (fun _ : ι ↦ ℝ) k).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι))).contMDiff.comp contMDiff_snd
  have htoLp := (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.contDiff.contMDiff (n := ∞)
  refine ⟨?_⟩
  -- In coordinates, `g` multiplies `z_k = q_k + i p_k` by `χ_k(g)`.
  simp only [characterRotationAction_smul_def, weightRotation_arg_apply]
  refine ContMDiff.prodMk_space (htoLp.comp (contMDiff_pi_module_iff.2 fun k ↦ ?_))
    (htoLp.comp (contMDiff_pi_module_iff.2 fun k ↦ ?_))
  · exact ((hre k).mul (hq k)).sub ((him k).mul (hp k))
  · exact ((him k).mul (hq k)).add ((hre k).mul (hp k))

end Action

/-! ### The exponential acts by the weights -/

section Exponential

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G] [T2Space G]
  [BoundarylessManifold I G]
  [MulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] {F : Type*} [FunLike F G Circle]
  {χ : ι → F} {α : ι → StrongDual ℝ E}

/-- **The exponential acts by the weights.** If `G` acts on `ℂ^ι` through characters `χ_k` with
real weights `α_k`, `χ_k (exp ξ) = e^{i α_k(ξ)}`, then `exp ξ` acts by the rotation by the angles
`α_k(ξ)`. -/
theorem mulInvariantExp_smul_eq_weightRotation
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z)
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (ξ : GroupLieAlgebra I G) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    mulInvariantExp (I := I) ξ • z = weightRotation (fun k ↦ α k ξ) z := by
  rw [hχ]
  simp only [hα]
  rw [weightRotation_arg_circleExp]

end Exponential

/-! ### The weight model as a Hamiltonian space -/

section Hamiltonian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G] [T2Space G]
  [BoundarylessManifold I G]
  [DistribMulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass G ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) 1 G
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] {F : Type*} [FunLike F G Circle] {χ : ι → F}
  {α : ι → StrongDual ℝ E}

omit [DistribMulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass G ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) 1 G
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] in
/-- **The fundamental vector fields in weight coordinates.** Let `G` act linearly with class `C¹` on
`V`, and let `L : V → ℂ^ι` be a continuous linear map carrying the action of `g` to the rotation
`zₖ ↦ χₖ(g) zₖ` through characters with real weights `α_k`. Then `L` sends the fundamental vector
field `ξ_V` at `v` to the generator `weightGenerator (α ξ)` of the rotation by the angles `α_k(ξ)`
at `L v`. -/
theorem apply_fundamentalLinearMap_eq_weightGenerator
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]
    (L : V →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (hLχ : ∀ (g : G) v, L (g • v) = weightRotation (fun k ↦ arg (χ k g : ℂ)) (L v))
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (ξ : GroupLieAlgebra I G) (v : V) :
    L (fundamentalLinearMap I G V ξ v) = weightGenerator (fun k ↦ α k ξ) (L v) := by
  have h := mfderiv_fundamentalVectorField_eq_weightGenerator (I' := 𝓘(ℝ, V))
    L.mdifferentiableAt (ContMDiffSMul.mdifferentiableAt_smul_const (n := 1) one_ne_zero v 1)
    hα (fun g ↦ hLχ g v) ξ
  rw [L.mfderiv_eq] at h
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField, NormedSpace.fromTangentSpace_apply]
  exact h

/-- **The fundamental vector fields are the infinitesimal rotations by the weights.** If `G` acts on
`ℂ^ι` through characters `χ_k` with real weights `α_k`, then `ξ ∈ 𝔤` acts infinitesimally by the
generator `weightGenerator (α ξ)` of the rotation by the angles `α_k(ξ)`. -/
theorem fundamentalLinearMap_eq_weightGenerator
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z)
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (ξ : GroupLieAlgebra I G) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    fundamentalLinearMap I G _ ξ z = weightGenerator (fun k ↦ α k ξ) z :=
  apply_fundamentalLinearMap_eq_weightGenerator (ContinuousLinearMap.id ℝ _) hχ hα ξ z

omit [DistribMulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass G ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) 1 G
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] in
/-- **The quadratic moment map in weight coordinates.** Let `G` act linearly with class `C¹` on a
symplectic space `(V, ω_V)`, and let `L : V → ℂ^ι` be a continuous linear map carrying `ω_V` to the
standard symplectic form and the action of `g` to the rotation `zₖ ↦ χₖ(g) zₖ` through characters
with real weights `α_k`. Then the quadratic moment map `μ_V(v)(ξ) = ½ ω_V(ξ_V v, v)` of `V` is the
moment map of the weight model at `L v`, `-½ Σ_k |(L v)_k|² α_k`. -/
theorem linearActionMomentMap_apply_eq_weightMomentMap_apply_of_continuousLinearMap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 G V] {ωV : SymplecticForm V}
    (L : V →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (hL : ∀ u w, stdSymplecticForm (L u) (L w) = ωV u w)
    (hLχ : ∀ (g : G) v, L (g • v) = weightRotation (fun k ↦ arg (χ k g : ℂ)) (L v))
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (v : V) (ξ : GroupLieAlgebra I G) :
    SymplecticForm.linearActionMomentMap I G ωV v ξ = weightMomentMap α (L v) ξ := by
  rw [SymplecticForm.linearActionMomentMap_apply, ← hL,
    apply_fundamentalLinearMap_eq_weightGenerator L hLχ hα, stdSymplecticForm_euclideanSpace_apply,
    weightMomentMap_apply α (L v) ξ, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [weightGenerator_apply_fst, weightGenerator_apply_snd]
  ring

/-- **The moment map of the action through characters is the moment map of the weight model.** The
quadratic moment map `μ(z)(ξ) = ½ ω(ξ_V z, z)` of the linear action of `G` on `(ℂ^ι, ω)` through
characters with real weights `α_k` is `weightMomentMap α`, `-½ Σ_k (q_k² + p_k²) α_k`. -/
theorem linearActionMomentMap_apply_eq_weightMomentMap_apply
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z)
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (ξ : GroupLieAlgebra I G) :
    SymplecticForm.linearActionMomentMap I G stdSymplecticForm z ξ = weightMomentMap α z ξ :=
  linearActionMomentMap_apply_eq_weightMomentMap_apply_of_continuousLinearMap
    (ContinuousLinearMap.id ℝ _) (fun _ _ ↦ rfl) hχ hα z ξ

variable [FiniteDimensional ℝ E] in
/-- **The moment map of the action through characters is the moment map of the weight model**, as
a continuous linear functional: the quadratic moment map of the linear action of `G` on `(ℂ^ι, ω)`
through characters with real weights `α_k` is `weightMomentMap α` at every point. -/
theorem toContinuousLinearMap_linearActionMomentMap
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z)
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E)
      (SymplecticForm.linearActionMomentMap I G stdSymplecticForm z) = weightMomentMap α z :=
  ContinuousLinearMap.ext (linearActionMomentMap_apply_eq_weightMomentMap_apply hχ hα z)

end Hamiltonian

/-! ### The action through characters is a Hamiltonian torus action -/

section HamiltonianTorus

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [DistribMulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass G ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ G
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] {F : Type*} [FunLike F G Circle] {χ : ι → F}

/-- **The action through characters is a Hamiltonian torus action.** If a commutative Lie group
`G` acts on `ℂ^ι` through characters, then it preserves the standard symplectic form, since it acts
by rotations, and its quadratic moment map is the moment map of Hamiltonian torus data for the
standard form. Under real weights `α_k`, this moment map is `weightMomentMap α`
(`TauCeti.toContinuousLinearMap_linearActionMomentMap`). -/
theorem hamiltonianTorusData_linearActionMomentMap_of_smul_eq_weightRotation
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z) :
    stdSymplecticForm.constSmooth.HamiltonianTorusData
      (SymplecticForm.linearActionMomentMap I G
        (stdSymplecticForm : SymplecticForm (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) := by
  refine SymplecticForm.hamiltonianTorusData_linearActionMomentMap _ fun g u w ↦ ?_
  rw [hχ, hχ, stdSymplecticForm_weightRotation]

end HamiltonianTorus

/-! ### Automorphisms of the weight model are moment twists -/

section Twist

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  [DistribMulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass G ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ G
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] {F : Type*} [FunLike F G Circle] {χ : ι → F}
  {α : ι → StrongDual ℝ E}

variable {U : Set (StrongDual ℝ E)}
  {Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- **Automorphisms of the weight model are moment twists by gradients.** Let `G` act on `ℂ^ι`
through characters `χ_k` with real weights `α_k`, `χ_k (exp ξ) = e^{i α_k(ξ)}`, which map `𝔤` onto
`ℝ^ι`, so that its moment map is `μ = weightMomentMap α`. Let `Φ` be a smooth map, on the points
whose moment value lies in an open set `U ⊆ 𝔤*`, which commutes with the action of `G`, preserves
`μ` and preserves the standard symplectic form. Then near every such point `x₀` there are an open
set `V ∋ μ x₀` and a smooth function `F` on `V` with differential `dF_c = (b ↦ b (k c))` for a
smooth `k : 𝔤* → 𝔤`, such that `Φ` is the moment twist `x ↦ exp (k (μ x)) • x` at every `x` with
`μ x ∈ V`. -/
theorem exists_hasFDerivAt_eq_momentTwist_linearActionMomentMap
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z)
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (hαs : Function.Surjective (LinearMap.pi fun j ↦ (α j : E →ₗ[ℝ] ℝ))) (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ (weightMomentMap α ⁻¹' U))
    (hΦG : ∀ (g : G), ∀ x ∈ weightMomentMap α ⁻¹' U, Φ (g • x) = g • Φ x)
    (hμ : ∀ x ∈ weightMomentMap α ⁻¹' U, weightMomentMap α (Φ x) = weightMomentMap α x)
    (hsympl : ∀ x ∈ weightMomentMap α ⁻¹' U, ∀ v w,
      stdSymplecticForm (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) = stdSymplecticForm v w)
    {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ weightMomentMap α ⁻¹' U) :
    ∃ (V : Set (StrongDual ℝ E)) (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), IsOpen V ∧
      weightMomentMap α x₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ k V ∧ ContDiffOn ℝ ∞ F V ∧
      (∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      ∀ x, weightMomentMap α x ∈ V →
        Φ x = momentTwist I G (SymplecticForm.linearActionMomentMap I G stdSymplecticForm) k x := by
  have hexp (ξ : E) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    mulInvariantExp_smul_eq_weightRotation hχ hα ξ z
  obtain ⟨V, k, F, hV, hx₀V, hVU, hk, hF, hkF, hΦk⟩ :=
    exists_hasFDerivAt_eq_weightRotation_weightMomentMap hαs hU hΦ
      (fun ξ x hx ↦ by rw [← hexp, ← hexp, hΦG _ x hx]) hμ hsympl hx₀
  refine ⟨V, k, F, hV, hx₀V, hVU, hk, hF, hkF, fun x hx ↦ ?_⟩
  rw [hΦk x hx, momentTwist_apply, toContinuousLinearMap_linearActionMomentMap hχ hα, hexp]

end Twist

end TauCeti
