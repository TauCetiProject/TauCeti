/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Slice
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Twist
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Analysis.Convex.FeasibleDirection
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Convex.Star
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Delzant
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Global
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Vertex
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm

/-!
# Automorphisms of a symplectic toric manifold over sets of moment values

Let a torus `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with moment map `μ : M → 𝔤*` and `dim M = 2 dim G`: a
symplectic toric manifold, with moment polytope `Δ = μ(M)`. A smooth map `Φ`, defined over an open
set `U` of moment values, which preserves `σ` and `μ` and commutes with the action, is near every
value `c = μ(x) ∈ U` a *moment twist* by a gradient: there are an open set `V ∋ c` and a smooth
function `F` on `V`, with gradient `k : 𝔤* → 𝔤`, such that

`Φ y = exp (k (μ y)) • y` whenever `μ y ∈ V`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_mem_hasFDerivAt_eqOn_momentTwist`). This holds
at every value of the polytope: over open star-convex subsets of its interior, where the action is
free (`exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range` in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`), at its vertices, where the action has a fixed point
(`exists_hasFDerivAt_eventually_eq_momentTwist_of_mem_fixedPoints` in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`), and over the relative interiors of all other faces, where the
stabilizers are proper nontrivial subtori. In the uniqueness half of Delzant's classification, two
local isomorphisms of toric manifolds over overlapping open sets differ by such an automorphism
over the overlap, and the overlaps meet the boundary of the polytope.

**The model near a vertex.** Let `p` be a fixed point, with value `v = μ(p)`. In the weight chart
at `p` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`) the torus acts on `ℂⁿ` by
rotating the coordinates by characters whose weights form a basis of `𝔤*`, the form is the
standard one and `μ = v + μ_α`. The automorphisms of this model are moment twists by gradients near
every point of `ℂⁿ`, including those with some vanishing coordinates
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_hasFDerivAt_eq_smul_of_weightChart`). Since the
fibres of `μ` are orbits and `M` is compact, the preimage of a small neighbourhood of `v` lies in
the chart. So the statement holds at every value close enough to the value of a fixed point.

**Moving a value towards a vertex.** For an arbitrary value `a = μ(x)`, choose a fixed point `p`
such that `a + δ • (a - v)` still lies in `Δ` for some `δ > 0`; such a fixed point exists as `a`
is a convex combination of the finitely many fixed-point values
(`TauCeti.exists_mem_exists_pos_add_smul_sub_mem_convexHull`). Near each of its points the
polytope is a translated cone, the local cone of Hilgert, Neeb and Plank
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.convexHull_range_eventuallyEq_vadd_localCone`), and
along the segment from `v` to `a` these cones agree, by convexity
(`Convex.vadd_eventuallyEq_of_vadd_eventuallyEq`). Hence near `a` the polytope is the translate,
by `a - s`, of the polytope near the point `s = v + t • (a - v)`, for every `0 < t ≤ 1`.

**Comparing the two values.** Take `t` small, so that `s` is close to `v`, and a point `x'` with
`μ(x') = s`. Shifting the moment map by the constant `a - s` gives a second symplectic toric
manifold structure on `M`, whose polytope near `a` agrees with that of `μ`. The local uniqueness
theorem (`exists_partialDiffeomorph_of_convexHull_range_eventuallyEq`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`) then gives a `G`-equivariant symplectic partial
diffeomorphism `Ψ` from a neighbourhood of the orbit of `x` onto a neighbourhood of the orbit of
`x'` with `μ ∘ Ψ = μ - (a - s)`. Conjugating `Φ` by `Ψ` gives an automorphism over a neighbourhood
of `s`, a moment twist by the model near the vertex, and conjugating back makes `Φ` a moment twist
near `a`.

**Over star-convex sets of values.** These local twists combine into a single one over every open
set `U` of values whose part `U ∩ int Δ` in the interior of `Δ` is star-convex, for instance every
convex open set, even when `U` meets the boundary of `Δ`
(`exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range`
in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`, like the next reference). Over
`U ∩ int Δ`, where the action is free, `Φ` is the twist by one gradient `∇F₀`
(`exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range`). On a ball around a
value of `U`, the local twist `∇F₁` differs from `∇F₀` over the interior by a constant `ℓ` with
`exp ℓ = 1`, since the kernel of `exp` is discrete; adding `⟨·, ℓ⟩` and a constant to `F₁` makes
it agree with `F₀` there. The interior is dense in `Δ`
(`TauCeti.SmoothTwoForm.IsMomentMap.closure_interior_convexHull_range`), so these normalized
potentials agree on `Δ` wherever two of them are defined, and a partition of unity glues them into
a smooth `F` on `U` (`IsClosed.exists_contDiffOn_eqOn_inter`). Near a value `a`, the convex set of
values of `Δ` in a ball around `a` has interior points, so it determines derivatives at `a`: `F`
has there the derivative of the local potential, and `Φ` is the twist by `∇F`.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_mem_hasFDerivAt_eqOn_momentTwist`:
  automorphisms of a symplectic toric manifold over an open set of moment values are, near every
  value, moment twists by gradients.
* `exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range`,
  in the same namespace: over an open set of values meeting the interior of the polytope in a
  star-convex set, they are a single moment twist by a gradient.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (automorphisms of the local models
  over the faces of the polytope, and uniqueness by gluing).
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180 (the local cones of a moment map).
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Pointwise

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] in
/-- If `a + d = b` in `𝔤*`, then the same holds read as continuous functionals. -/
private theorem toContinuousLinearMap_add_eq_of_add_eq
    {a b d : Module.Dual ℝ (GroupLieAlgebra I G)} (h : a + d = b) :
    (LinearMap.toContinuousLinearMap a : StrongDual ℝ E) +
      (LinearMap.toContinuousLinearMap d : StrongDual ℝ E) =
        (LinearMap.toContinuousLinearMap b : StrongDual ℝ E) :=
  (map_add (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)) a d).symm.trans
    (congrArg _ h)

variable (σ μ) in
/-- `Φ` is an automorphism over the set `U` of moment values: at every point whose moment value
lies in `U`, it is smooth, preserves `σ`, commutes with the action and preserves `μ`. -/
private def IsAutomorphismOver (U : Set (StrongDual ℝ E)) (Φ : M → M) : Prop :=
  ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U →
    ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ Φ y ∧
    (∀ v w : TangentSpace 𝓘(ℝ, E') y, SmoothBundleForm.eval₂ σ (Φ y)
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ y v) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ y w) =
        SmoothBundleForm.eval₂ σ y v w) ∧
    (∀ g : G, Φ (g • y) = g • Φ y) ∧ μ (Φ y) = μ y

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- An automorphism over `U` maps the points over `U` to points over `U`. -/
private theorem IsAutomorphismOver.mapsTo {U : Set (StrongDual ℝ E)} {Φ : M → M}
    (hΦ : IsAutomorphismOver σ μ U Φ) :
    MapsTo Φ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' U)
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' U) :=
  fun y hy ↦ by simpa only [mem_preimage, (hΦ y hy).2.2.2] using hy

variable (I G μ) in
/-- `Φ` is a moment twist by a gradient over the open set `V`: `Φ y = exp (k (μ y)) • y` whenever
`μ y ∈ V`, for a smooth `k` on `V` which is the gradient of a smooth function `F` on `V`. -/
private def IsGradientTwistOver (V : Set (StrongDual ℝ E)) (Φ : M → M) : Prop :=
  ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k V ∧ ContDiffOn ℝ ∞ F V ∧
    (∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
    EqOn Φ (momentTwist I G μ k) ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' V)

omit [TopologicalSpace M] in
/-- If `Φ y = exp (k (μ y - d)) • y` for the values `μ y` in a set `W` translated by `-d` into
the open set `V` on which `k = ∇F` is smooth, then `Φ` is a gradient twist over `W`. -/
private theorem isGradientTwistOver_of_sub {V W : Set (StrongDual ℝ E)} {d : StrongDual ℝ E}
    (hWV : W ⊆ (fun c ↦ c - d) ⁻¹' V) {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ}
    (hk : ContDiffOn ℝ ∞ k V) (hF : ContDiffOn ℝ ∞ F V)
    (hkF : ∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) {Φ : M → M}
    (hΦ : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W →
      Φ y = mulInvariantExp (I := I) (G := G)
        (k ((LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) - d) :
          GroupLieAlgebra I G) • y) :
    IsGradientTwistOver I G μ W Φ := by
  obtain ⟨hk', hF', hkF'⟩ := contDiffOn_and_hasFDerivAt_comp_sub hWV hk hF hkF
  exact ⟨fun c ↦ k (c - d), fun c ↦ F (c - d), hk', hF', hkF', fun y hy ↦ by
    rw [momentTwist_apply]; exact hΦ y hy⟩

/-! ### Transport along local isomorphisms -/

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **Conjugating an automorphism by a local isomorphism.** Let `Ψ` be a `G`-equivariant
symplectic partial diffeomorphism of `M` with invariant source, with `μ ∘ Ψ + d = μ` on its
source. Let `μ⁻¹ U₁` lie in its source and `μ⁻¹ U₂` in its target, with `U₂ + d ⊆ U₁`. Then for
every automorphism `Φ` over `U₁`, the conjugate `Ψ ∘ Φ ∘ Ψ⁻¹` is an automorphism over `U₂`. -/
private theorem isAutomorphismOver_conj (Ψ : PartialDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') M M ∞)
    (hΨg : ∀ g : G, ∀ z ∈ Ψ.source, g • z ∈ Ψ.source ∧ Ψ (g • z) = g • Ψ z)
    (hΨσ : σ.IsSymplecticMapOn σ Ψ Ψ.source) {d : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hΨμ : ∀ z ∈ Ψ.source, μ (Ψ z) + d = μ z) {U₁ U₂ : Set (StrongDual ℝ E)}
    (hU₁s : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' U₁ ⊆ Ψ.source)
    (hU₂t : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' U₂ ⊆ Ψ.target)
    (hU₂U₁ : ∀ c ∈ U₂, c + (LinearMap.toContinuousLinearMap d : StrongDual ℝ E) ∈ U₁)
    {Φ : M → M} (hΦ : IsAutomorphismOver σ μ U₁ Φ) :
    IsAutomorphismOver σ μ U₂ fun y ↦ Ψ (Φ (Ψ.symm y)) := by
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set D : StrongDual ℝ E := LinearMap.toContinuousLinearMap d
  have hμΨ (z : M) (hz : z ∈ Ψ.source) : μ' (Ψ z) = μ' z - D :=
    eq_sub_of_add_eq (toContinuousLinearMap_add_eq_of_add_eq (hΨμ z hz))
  have hsymm_src (y : M) (hy : y ∈ Ψ.target) : Ψ.symm y ∈ Ψ.source := Ψ.map_target hy
  have hsymm_inv (y : M) (hy : y ∈ Ψ.target) : Ψ (Ψ.symm y) = y := Ψ.right_inv hy
  have hμsymm (y : M) (hy : y ∈ Ψ.target) : μ' (Ψ.symm y) = μ' y + D := by
    rw [← hsymm_inv y hy, hμΨ _ (hsymm_src y hy), sub_add_cancel, hsymm_inv y hy]
  have hsymm_smul (g : G) (y : M) (hy : y ∈ Ψ.target) : Ψ.symm (g • y) = g • Ψ.symm y := by
    obtain ⟨hgs, hgΨ⟩ := hΨg g _ (hsymm_src y hy)
    rw [hsymm_inv y hy] at hgΨ
    rw [← hgΨ]
    exact Ψ.left_inv hgs
  -- `Φ` sends the points over `U₁` into the source of `Ψ`, and `Ψ⁻¹` the points over `U₂` there.
  have hΦs (z : M) (hz : μ' z ∈ U₁) : Φ z ∈ Ψ.source := hU₁s (hΦ.mapsTo hz)
  have hU₂U₁' (y : M) (hy : μ' y ∈ U₂) : μ' (Ψ.symm y) ∈ U₁ := by
    rw [hμsymm y (hU₂t hy)]
    exact hU₂U₁ _ hy
  have hcomp := (hΨσ.comp (isSymplecticMapOn_iff.2 fun z hz ↦ (hΦ z hz).2.1 :
      σ.IsSymplecticMapOn σ Φ (μ' ⁻¹' U₁)) (fun z hz ↦ hΦs z hz)
    (fun z hz ↦ Ψ.mdifferentiableAt (by simp) (hΦs z hz))
    (fun z hz ↦ (hΦ z hz).1.mdifferentiableAt (by simp))).comp
    ((PartialDiffeomorph.isSymplecticMapOn_symm Ψ hΨσ (by simp)).mono hU₂t) (fun y hy ↦ hU₂U₁' y hy)
    (fun y hy ↦ (Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hΦs _ (hU₂U₁' y hy)))).comp _
      (hΦ _ (hU₂U₁' y hy)).1 |>.mdifferentiableAt (by simp))
    (fun y hy ↦ Ψ.symm.mdifferentiableAt (by simp) (hU₂t hy))
  intro y hy
  have hyt := hU₂t hy
  have hz := hU₂U₁' y hy
  obtain ⟨h₁, -, h₃, h₄⟩ := hΦ _ hz
  refine ⟨((Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hΦs _ hz))).comp _ h₁).comp y
    (Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds hyt)), fun v w ↦ hcomp.apply hy v w,
    fun g ↦ ?_, ?_⟩
  · beta_reduce
    rw [hsymm_smul g y hyt, h₃, (hΨg g _ (hΦs _ hz)).2]
  · have hμ : μ' (Ψ (Φ (Ψ.symm y))) = μ' y := by
      rw [hμΨ _ (hΦs _ hz), show μ' (Φ (Ψ.symm y)) = μ' (Ψ.symm y) by simp only [μ', h₄],
        hμsymm y hyt, add_sub_cancel_right]
    exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective hμ

omit [FiniteDimensional ℝ E'] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- **Transporting the classification along a local isomorphism.** With `Ψ`, `d`, `U₁` and `U₂`
as in `isAutomorphismOver_conj`, if every automorphism over `U₂` is a gradient twist near a value
`c ∈ U₂`, then every automorphism over `U₁` is a gradient twist near `c + d`. -/
private theorem exists_isGradientTwistOver_of_partialDiffeomorph
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') M M ∞)
    (hΨg : ∀ g : G, ∀ z ∈ Ψ.source, g • z ∈ Ψ.source ∧ Ψ (g • z) = g • Ψ z)
    (hΨσ : σ.IsSymplecticMapOn σ Ψ Ψ.source) {d : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hΨμ : ∀ z ∈ Ψ.source, μ (Ψ z) + d = μ z) {U₁ U₂ : Set (StrongDual ℝ E)}
    (hU₁s : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' U₁ ⊆ Ψ.source)
    (hU₂t : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' U₂ ⊆ Ψ.target)
    (hU₂U₁ : ∀ c ∈ U₂, c + (LinearMap.toContinuousLinearMap d : StrongDual ℝ E) ∈ U₁)
    {c : StrongDual ℝ E}
    (hcls : ∀ Φ₂ : M → M, IsAutomorphismOver σ μ U₂ Φ₂ → ∃ V₂ : Set (StrongDual ℝ E),
      IsOpen V₂ ∧ c ∈ V₂ ∧ V₂ ⊆ U₂ ∧ IsGradientTwistOver I G μ V₂ Φ₂)
    {Φ : M → M} (hΦ : IsAutomorphismOver σ μ U₁ Φ) :
    ∃ V : Set (StrongDual ℝ E), IsOpen V ∧
      c + (LinearMap.toContinuousLinearMap d : StrongDual ℝ E) ∈ V ∧ V ⊆ U₁ ∧
      IsGradientTwistOver I G μ V Φ := by
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set D : StrongDual ℝ E := LinearMap.toContinuousLinearMap d
  have hμΨ (z : M) (hz : z ∈ Ψ.source) : μ' (Ψ z) = μ' z - D :=
    eq_sub_of_add_eq (toContinuousLinearMap_add_eq_of_add_eq (hΨμ z hz))
  obtain ⟨V₂, hV₂, hcV₂, hV₂U₂, k, F, hk, hF, hkF, hEq⟩ :=
    hcls _ (isAutomorphismOver_conj Ψ hΨg hΨσ hΨμ hU₁s hU₂t hU₂U₁ hΦ)
  have hVU (c' : StrongDual ℝ E) (hc' : c' - D ∈ V₂) : c' ∈ U₁ := by
    simpa using hU₂U₁ _ (hV₂U₂ hc')
  refine ⟨(fun c' ↦ c' - D) ⁻¹' V₂, hV₂.preimage (by fun_prop), by simpa using hcV₂,
    fun c' hc' ↦ hVU c' hc', isGradientTwistOver_of_sub subset_rfl hk hF hkF fun y hy ↦ ?_⟩
  -- Read at `Ψ y`, the twist of the conjugate gives the twist of `Φ` at `y`.
  have hys := hU₁s (hVU _ hy)
  have hΦys : Φ y ∈ Ψ.source := hU₁s (hΦ.mapsTo (hVU _ hy))
  have hΨy : μ' (Ψ y) ∈ V₂ := by rw [hμΨ y hys]; exact hy
  have key := hEq hΨy
  rw [momentTwist_apply] at key
  -- Beta-reduce the conjugate and fold `μ'`, so that `hμΨ` can rewrite the moment value.
  change Ψ (Φ (Ψ.symm (Ψ y))) = mulInvariantExp (I := I) (G := G) (k (μ' (Ψ y))) • Ψ y at key
  have hl : Ψ.symm (Ψ y) = y := Ψ.left_inv hys
  rw [hl, hμΨ y hys, ← (hΨg _ y hys).2] at key
  exact Ψ.toPartialEquiv.injOn hΦys (hΨg _ y hys).1 key

variable [CompactSpace G] [PreconnectedSpace G] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [FaithfulSMul G M]

/-! ### The polytope along a segment from a fixed-point value -/

/-- **The polytope near a value is a translate of the polytope near values closer to a vertex.**
On a symplectic toric manifold there is a fixed point `p` such that, with `v = μ p` and
`a = μ x`, the translate `(1 - t) • (a - v) +ᵥ Δ` of the moment polytope `Δ` agrees with `Δ`
near `a` for every `0 < t ≤ 1`. -/
private theorem exists_mem_fixedPoints_forall_vadd_eventuallyEq (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) :
    ∃ p ∈ MulAction.fixedPoints G M, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (1 - t) • ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) -
          (LinearMap.toContinuousLinearMap (μ p) : StrongDual ℝ E)) +ᵥ
        convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))
        =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)]
        convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set L : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] StrongDual ℝ E :=
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hΔ : convexHull ℝ (range μ') = range μ' :=
    (h.toIsMomentMap.convex_range_toContinuousLinearMap hσ h.mpullback_smul).convexHull_eq
  -- `μ x` is a convex combination of the fixed-point values.
  have hxP : μ' x ∈ convexHull ℝ (μ' '' MulAction.fixedPoints G M) := by
    have h₁ := mem_image_of_mem L (h.toIsMomentMap.range_subset_convexHull_image_fixedPoints
      hσ.isNondegenerate (mem_range_self x))
    rwa [LinearMap.image_convexHull, image_image] at h₁
  obtain ⟨_, ⟨p, hp, rfl⟩, ε, hε, hεP⟩ :=
    TauCeti.exists_mem_exists_pos_add_smul_sub_mem_convexHull hxP
  refine ⟨p, hp, fun t ht ht₁ ↦ ?_⟩
  have hpΔ : μ' p ∈ convexHull ℝ (range μ') := subset_convexHull ℝ _ (mem_range_self p)
  -- The point `μ p + t • (μ x - μ p)` of the segment is a value `μ y`.
  obtain ⟨y, hy⟩ : μ' p + t • (μ' x - μ' p) ∈ range μ' := by
    rw [← hΔ]
    exact (convex_convexHull ℝ _).add_smul_sub_mem hpΔ (subset_convexHull ℝ _ (mem_range_self x))
      ⟨ht.le, ht₁⟩
  have hcone (z : M) (ν) (hν : ν ∈ localCone 𝓘(ℝ, E') μ z) (r : ℝ) (hr : 0 ≤ r) :
      r • ν ∈ localCone 𝓘(ℝ, E') μ z :=
    smul_mem_localCone hν hr
  have hs := h.convexHull_range_eventuallyEq_vadd_localCone hσ hdim y
  -- Rewrite the base point `μ y` of `hs` as the point of the segment.
  simp only [μ'] at hy
  rw [hy] at hs
  exact Convex.vadd_eventuallyEq_of_vadd_eventuallyEq (convex_convexHull ℝ _) hpΔ hε
    (convexHull_mono (image_subset_range _ _) hεP) ht ht₁ (hcone x) (hcone y)
    (h.convexHull_range_eventuallyEq_vadd_localCone hσ hdim x) hs

/-! ### Automorphisms over moment values near a fixed point -/

omit [PreconnectedSpace G] in
/-- **Automorphisms near the value of a fixed point are moment twists.** For a fixed point `p` of
a symplectic toric manifold there is an open set `W ∋ μ p` such that every automorphism over an
open set `U ⊆ W` of moment values is, near every value `μ x ∈ U`, a moment twist by a gradient. -/
private theorem exists_isOpen_forall_isGradientTwistOver_of_mem_fixedPoints
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {p : M} (hp : p ∈ MulAction.fixedPoints G M) :
    ∃ W : Set (StrongDual ℝ E), IsOpen W ∧
      (LinearMap.toContinuousLinearMap (μ p) : StrongDual ℝ E) ∈ W ∧
      ∀ U ⊆ W, IsOpen U → ∀ Φ : M → M, IsAutomorphismOver σ μ U Φ → ∀ x : M,
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
        ∃ V : Set (StrongDual ℝ E), IsOpen V ∧
          (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ V ∧ V ⊆ U ∧
          IsGradientTwistOver I G μ V Φ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨n, χ, α, chart, -, hχ, -, hpc, hcp, -, -, hequiv, hform, hgen, hμc⟩ :=
    h.toIsMomentMap.exists_weightModelChart hσ h.mpullback_smul (MulAction.mem_fixedPoints.1 hp)
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set v := μ' p
  have hrot (ξ : GroupLieAlgebra I G) (y : M) (hy : y ∈ chart.source) :
      mulInvariantExp (I := I) ξ • y ∈ chart.source ∧ chart (mulInvariantExp (I := I) ξ • y) =
        weightRotation (fun k ↦ α k ξ) (chart y) := by
    refine ⟨(hequiv _ y hy).1, (hequiv _ y hy).2.trans ?_⟩
    simp only [hχ, weightRotation_arg_circleExp]
  have hμc' (y : M) (hy : y ∈ chart.source) : μ' y = v + weightMomentMap α (chart y) :=
    ContinuousLinearMap.ext fun ξ ↦ hμc y hy ξ
  have hα := (bijective_pi_of_mfderiv_eq hgen hpc hdim).2
  -- The preimage of a small neighbourhood `W₀` of `v` lies in the chart, and `μ_α⁻¹ U₀` lies in
  -- its image.
  obtain ⟨W₀, hW₀, hvW₀, hW₀s⟩ := h.exists_isOpen_preimage_subset_of_smul_mem hσ hdim
    chart.open_source (fun g y hy ↦ (hequiv g y hy).1) hpc
  obtain ⟨U₀, hU₀, h0U₀, hU₀t⟩ := exists_isOpen_preimage_weightMomentMap_subset (𝔱 := E) hα
    (chart.open_target.mem_nhds (hcp ▸ chart.map_source hpc))
  refine ⟨W₀ ∩ (fun c ↦ c - v) ⁻¹' U₀, hW₀.inter (hU₀.preimage (by fun_prop)),
    ⟨hvW₀, show v - v ∈ U₀ by rwa [sub_self]⟩, fun U hUW hU Φ hΦ x hxU ↦ ?_⟩
  have hsrc (y : M) (hy : μ' y ∈ U) : y ∈ chart.source := hW₀s (hUW hy).1
  have hval (y : M) (hy : μ' y ∈ U) : weightMomentMap α (chart y) = μ' y - v := by
    rw [hμc' y (hsrc y hy), add_sub_cancel_left]
  obtain ⟨Vα, k, F, hVα, hxVα, -, hk, hF, hkF, hΦk⟩ :=
    IsMomentMap.exists_hasFDerivAt_eq_smul_of_weightChart (E := E) (U := (fun c ↦ v + c) ⁻¹' U)
      (Φ := Φ) hα hrot hμc' hform (hU.preimage (by fun_prop))
      (fun z hz ↦ hU₀t (by simpa using (hUW hz).2)) (fun y hy hyU ↦ by
        rw [mem_preimage, ← hμc' y hy] at hyU
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hΦ y hyU
        refine ⟨hsrc _ ?_, h₁, h₂, h₃, h₄⟩
        simpa only [μ', h₄] using hyU) (z₀ := chart x) (by simpa [hval x hxU] using hxU)
  refine ⟨U ∩ (fun c ↦ c - v) ⁻¹' Vα, hU.inter (hVα.preimage (by fun_prop)),
    ⟨hxU, by simpa [hval x hxU] using hxVα⟩, inter_subset_left, ?_⟩
  refine isGradientTwistOver_of_sub inter_subset_right hk hF hkF fun y hy ↦ ?_
  rw [← hval y hy.1]
  exact hΦk y (hsrc y hy.1) (by simpa [hval y hy.1] using hy.2)

/-- **A local isomorphism towards a fixed point.** For every point `x` of a symplectic toric
manifold there is a fixed point `p` such that every open set `W ∋ μ p` contains the value of a
point `x'` for which there is a `G`-equivariant symplectic partial diffeomorphism `Ψ` of `M`, with
invariant source containing `x`, such that `Ψ x = x'` and `μ ∘ Ψ + (μ x - μ x') = μ`. -/
private theorem exists_mem_fixedPoints_forall_exists_partialDiffeomorph
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    (x : M) :
    ∃ p ∈ MulAction.fixedPoints G M, ∀ W : Set (StrongDual ℝ E), IsOpen W →
      (LinearMap.toContinuousLinearMap (μ p) : StrongDual ℝ E) ∈ W →
      ∃ x' : M, (LinearMap.toContinuousLinearMap (μ x') : StrongDual ℝ E) ∈ W ∧
        ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') M M ∞, x ∈ Ψ.source ∧ Ψ x = x' ∧
          (∀ g : G, ∀ z ∈ Ψ.source, g • z ∈ Ψ.source ∧ Ψ (g • z) = g • Ψ z) ∧
          σ.IsSymplecticMapOn σ Ψ Ψ.source ∧ ∀ z ∈ Ψ.source, μ (Ψ z) + (μ x - μ x') = μ z := by
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  obtain ⟨p, hp, hgerm⟩ := exists_mem_fixedPoints_forall_vadd_eventuallyEq h hσ hdim x
  refine ⟨p, hp, fun W hW hpW ↦ ?_⟩
  -- A point `s = μ p + t • (μ x - μ p)` of the segment in `W`, and a point `x'` over it.
  have hlim : Tendsto (fun t : ℝ ↦ μ' p + t • (μ' x - μ' p)) (𝓝[>] 0) (𝓝 (μ' p)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) (μ' p)
      (by simp [μ'])).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htW, ht⟩ := ((hlim.eventually (hW.mem_nhds hpW)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨x', hx'⟩ : μ' p + t • (μ' x - μ' p) ∈ range μ' :=
    (h.toIsMomentMap.convex_range_toContinuousLinearMap hσ h.mpullback_smul).add_smul_sub_mem
      (mem_range_self p) (mem_range_self x) ⟨ht.1.le, ht.2⟩
  -- Shifting `μ` by `d = μ x - μ x'` makes the polytopes agree near `μ x`.
  set d := μ x - μ x'
  have hxd : μ' x' + (LinearMap.toContinuousLinearMap d : StrongDual ℝ E) = μ' x :=
    toContinuousLinearMap_add_eq_of_add_eq (show μ x' + d = μ x by simp [d])
  have hD : (LinearMap.toContinuousLinearMap d : StrongDual ℝ E) = (1 - t) • (μ' x - μ' p) := by
    rw [eq_sub_of_add_eq' hxd, hx']
    module
  have hconv : convexHull ℝ (range μ') =ᶠ[𝓝 (μ' x)]
      convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y + d) : StrongDual ℝ E)) := by
    have hr : (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y + d) : StrongDual ℝ E)) =
        (LinearMap.toContinuousLinearMap d : StrongDual ℝ E) +ᵥ range μ' := by
      rw [← image_vadd, ← range_comp]
      congr 1
      funext y
      exact (toContinuousLinearMap_add_eq_of_add_eq (a := μ y) (d := d) rfl).symm.trans
        (add_comm _ _)
    rw [hr, convexHull_vadd, hD]
    exact (hgerm t ht.1 ht.2).symm
  obtain ⟨Ψ, hxΨ, hΨx, hΨg, hΨσ, hΨμ⟩ :=
    h.exists_partialDiffeomorph_of_convexHull_range_eventuallyEq hσ hdim (h.add_const d) hσ hdim
      (show μ x = μ x' + d by simp [d]) hconv
  exact ⟨x', show μ' x' ∈ W by rw [hx']; exact htW, Ψ, hxΨ, hΨx, hΨg,
    isSymplecticMapOn_iff.2 fun z hz v w ↦ hΨσ z hz v w,
    hΨμ⟩

/-! ### Automorphisms over a neighbourhood of any moment value -/

/-- **Automorphisms of a symplectic toric manifold are moment twists by gradients near every
value.** Let a torus `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ` and `dim M = 2 dim G`. Let `Φ` be
smooth, preserve `σ` and `μ` and commute with the action at the points whose moment value lies in
an open set `U` of `𝔤*`. Then for every `x` with `μ x ∈ U` there are an open set `V ⊆ U`
containing `μ x` and a smooth function `F` on `V`, with differential `dF_c = (b ↦ b (k c))` for a
smooth `k : 𝔤* → 𝔤`, such that `Φ y = exp (k (μ y)) • y` whenever `μ y ∈ V`. The value `μ x` may
lie on any face of the moment polytope, where the stabilizers are nontrivial. -/
theorem exists_mem_hasFDerivAt_eqOn_momentTwist (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {U : Set (StrongDual ℝ E)}
    (hU : IsOpen U) {Φ : M → M}
    (hΦ : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U →
      ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ Φ y)
    (hΦσ : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U →
      ∀ v w : TangentSpace 𝓘(ℝ, E') y, SmoothBundleForm.eval₂ σ (Φ y)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ y v) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ y w) =
          SmoothBundleForm.eval₂ σ y v w)
    (hΦg : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U →
      ∀ g : G, Φ (g • y) = g • Φ y)
    (hμΦ : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U → μ (Φ y) = μ y)
    {x : M} (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U) :
    ∃ V : Set (StrongDual ℝ E), IsOpen V ∧
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ V ∧ V ⊆ U ∧
      ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k V ∧
        ContDiffOn ℝ ∞ F V ∧
        (∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
        EqOn Φ (momentTwist I G μ k)
          ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' V) := by
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hΦU : IsAutomorphismOver σ μ U Φ := fun y hy ↦ ⟨hΦ y hy, hΦσ y hy, hΦg y hy, hμΦ y hy⟩
  obtain ⟨p, hp, hP⟩ := exists_mem_fixedPoints_forall_exists_partialDiffeomorph h hσ hdim x
  obtain ⟨W, hW, hpW, hWcls⟩ :=
    exists_isOpen_forall_isGradientTwistOver_of_mem_fixedPoints h hσ hdim hp
  obtain ⟨x', hx'W, Ψ, hxΨ, -, hΨg, hΨσ, hΨμ⟩ := hP W hW hpW
  set d := μ x - μ x'
  have hxd : μ' x' + (LinearMap.toContinuousLinearMap d : StrongDual ℝ E) = μ' x :=
    toContinuousLinearMap_add_eq_of_add_eq (show μ x' + d = μ x by simp [d])
  -- Full preimages inside the source and the target of `Ψ`.
  obtain ⟨U₁, hU₁, hxU₁, hU₁s, hU₁t⟩ := exists_isOpen_preimage_subset_source_target h hσ hdim
    (h.add_const d) hσ hdim Ψ hΨg hΨμ hxΨ
  set U₂ := W ∩ (fun c ↦ c + (LinearMap.toContinuousLinearMap d : StrongDual ℝ E)) ⁻¹' (U ∩ U₁)
  have hU₂ : IsOpen U₂ := hW.inter ((hU.inter hU₁).preimage (by fun_prop))
  have hx'U₂ : μ' x' ∈ U₂ := by
    refine ⟨hx'W, ?_⟩
    rw [mem_preimage, hxd]
    exact ⟨hx, hxU₁⟩
  -- Automorphisms over `U₂` are gradient twists near `μ x'`, so `Φ` is one near `μ x`.
  obtain ⟨V, hV, hxV, hVU, k, F, hk, hF, hkF, hEq⟩ :=
    exists_isGradientTwistOver_of_partialDiffeomorph (U₁ := U ∩ U₁) (U₂ := U₂) Ψ hΨg hΨσ hΨμ
      (fun y hy ↦ hU₁s hy.2)
      (fun y hy ↦ hU₁t <| by
        rw [mem_preimage, ← toContinuousLinearMap_add_eq_of_add_eq (a := μ y) (d := d) rfl]
        exact hy.2.2)
      (fun c hc ↦ hc.2) (fun Φ₂ hΦ₂ ↦ hWcls U₂ (fun c hc ↦ hc.1) hU₂ Φ₂ hΦ₂ x' hx'U₂)
      (fun y hy ↦ hΦU y hy.1)
  have hxV' : μ' x ∈ V := hxd ▸ hxV
  exact ⟨V, hV, hxV', fun c hc ↦ (hVU hc).1, k, F, hk, hF, hkF, hEq⟩

/-! ### Automorphisms over star-convex sets of values -/

omit [PreconnectedSpace G] in
/-- **Two twists giving the same map over the interior differ by a period.** If the twists by
`k₀` and `k₁`, continuous on a preconnected set `D` of values in the interior of the moment
polytope, both give `Φ` over `D`, then `k₀ = k₁ + ℓ` on `D` for a constant `ℓ` with
`exp ℓ = 1`: the action is free over `D`, and the kernel of `exp` is discrete. -/
private theorem exists_mulInvariantExp_eq_one_eqOn_add (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {D : Set (StrongDual ℝ E)}
    (hD : IsPreconnected D) (hDΔ : D ⊆ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))))
    {k₀ k₁ : StrongDual ℝ E → E} (hk₀ : ContinuousOn k₀ D) (hk₁ : ContinuousOn k₁ D) {Φ : M → M}
    (hΦk₀ : EqOn Φ (momentTwist I G μ k₀)
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' D))
    (hΦk₁ : EqOn Φ (momentTwist I G μ k₁)
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' D))
    {a₀ : StrongDual ℝ E} (ha₀ : a₀ ∈ D) :
    ∃ ℓ : E, mulInvariantExp (I := I) (G := G) (ℓ : GroupLieAlgebra I G) = 1 ∧
      ∀ c ∈ D, k₀ c = k₁ c + ℓ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  -- At a point `y` over `D`, `exp (k₁ (μ y))⁻¹ * exp (k₀ (μ y))` fixes `y`, so it is `1`.
  have hker (c : StrongDual ℝ E) (hc : c ∈ D) :
      k₀ c - k₁ c ∈ (mulInvariantExpAddMonoidHom I G).ker := by
    obtain ⟨y, rfl⟩ : c ∈ range μ' :=
      (h.toIsMomentMap.convex_range_toContinuousLinearMap hσ h.mpullback_smul).convexHull_eq ▸
        interior_subset (hDΔ hc)
    have h₀ := hΦk₀ (show μ' y ∈ D from hc)
    have h₁ := hΦk₁ (show μ' y ∈ D from hc)
    rw [momentTwist_apply] at h₀ h₁
    have hmem : (mulInvariantExp (I := I) (G := G) (k₁ (μ' y) : GroupLieAlgebra I G))⁻¹ *
        mulInvariantExp (I := I) (G := G) (k₀ (μ' y) : GroupLieAlgebra I G) ∈
          MulAction.stabilizer G y := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← h₀, h₁, inv_smul_smul]
    rw [h.toIsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range hσ h.mpullback_smul
      hdim.le (hDΔ hc), Subgroup.mem_bot, inv_mul_eq_one] at hmem
    exact (AddMonoidHom.sub_mem_ker_iff _).2 (by simp [hmem])
  -- So `k₀ - k₁` is a continuous map into a discrete set on the preconnected set `D`.
  have hconst (c : StrongDual ℝ E) (hc : c ∈ D) : k₀ c - k₁ c = k₀ a₀ - k₁ a₀ :=
    hD.constant_of_mapsTo (SetLike.isDiscrete_iff_discreteTopology.mpr
        (discreteTopology_ker_mulInvariantExpAddMonoidHom (I := I) (G := G)))
      (hk₀.sub hk₁) (fun c hc ↦ SetLike.mem_coe.2 (hker c hc)) hc ha₀
  refine ⟨k₀ a₀ - k₁ a₀, ?_, fun c hc ↦ by rw [← hconst c hc, add_sub_cancel]⟩
  exact mem_ker_mulInvariantExpAddMonoidHom.1 (hker a₀ ha₀)

/-- **Normalizing a local twist against a twist over the interior.** Let `Φ` be an automorphism
over an open set `U` of moment values which is the twist by `k₀ = ∇F₀` over the part of `U` in the
interior of the moment polytope. Then on a ball around every value `μ x ∈ U`, `Φ` is the twist by
the gradient `k = ∇F` of a smooth `F` agreeing with `F₀` on the part of the ball in the interior of
the polytope. -/
private theorem exists_ball_eqOn_momentTwist_of_eqOn_interior (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {U : Set (StrongDual ℝ E)}
    (hU : IsOpen U) {Φ : M → M} (hΦU : IsAutomorphismOver σ μ U Φ)
    {k₀ : StrongDual ℝ E → E} {F₀ : StrongDual ℝ E → ℝ}
    (hk₀ : ContDiffOn ℝ ∞ k₀ (U ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))))
    (hF₀ : ∀ c ∈ U ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))),
      HasFDerivAt F₀ (NormedSpace.inclusionInDoubleDual ℝ E (k₀ c)) c)
    (hΦk₀ : EqOn Φ (momentTwist I G μ k₀)
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' (U ∩ interior
        (convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))))))
    {x : M} (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U) :
    ∃ ε > 0, Metric.ball (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ε ⊆ U ∧
      ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ),
        ContDiffOn ℝ ∞ F (Metric.ball (LinearMap.toContinuousLinearMap (μ x)) ε) ∧
        (∀ c ∈ Metric.ball (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ε,
          HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
        EqOn Φ (momentTwist I G μ k) ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
          StrongDual ℝ E)) ⁻¹' Metric.ball (LinearMap.toContinuousLinearMap (μ x)) ε) ∧
        EqOn F F₀ (Metric.ball (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ε ∩
          interior (convexHull ℝ
            (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set Δ := convexHull ℝ (range μ')
  -- Near `μ x`, `Φ` is the twist by a gradient `k₁ = ∇F₁` on an open set `V`.
  obtain ⟨V, hV, hxV, hVU, k₁, F₁, hk₁, hF₁s, hF₁, hΦk₁⟩ :=
    h.exists_mem_hasFDerivAt_eqOn_momentTwist hσ hdim hU (fun y hy ↦ (hΦU y hy).1)
      (fun y hy ↦ (hΦU y hy).2.1) (fun y hy ↦ (hΦU y hy).2.2.1) (fun y hy ↦ (hΦU y hy).2.2.2) hx
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV _ hxV
  set D := Metric.ball (μ' x) ε ∩ interior Δ
  have hDU {c : StrongDual ℝ E} (hc : c ∈ D) : c ∈ U ∩ interior Δ := ⟨hVU (hεV hc.1), hc.2⟩
  have hDc : IsPreconnected D :=
    ((convex_ball _ _).inter (convex_convexHull ℝ _).interior).isPreconnected
  -- The ball meets the interior, since `μ x` lies in the polytope, the closure of its interior.
  obtain ⟨a₀, ha₀⟩ : D.Nonempty := by
    refine mem_closure_iff_nhds.1 ?_ _ (Metric.ball_mem_nhds _ hε)
    rw [h.toIsMomentMap.closure_interior_convexHull_range hσ h.mpullback_smul hdim]
    exact subset_convexHull ℝ _ (mem_range_self x)
  -- On `D`, `k₀ = k₁ + ℓ` with `exp ℓ = 1`.
  obtain ⟨ℓ, hexpℓ, hk₀₁⟩ := exists_mulInvariantExp_eq_one_eqOn_add h hσ hdim hDc
    (fun _ hc ↦ hc.2) (hk₀.continuousOn.mono fun _ hc ↦ hDU hc)
    (hk₁.continuousOn.mono fun _ hc ↦ hεV hc.1) (hΦk₀.mono fun _ hy ↦ hDU hy)
    (hΦk₁.mono fun _ hy ↦ hεV hy.1) ha₀
  -- `F₁ + ⟨·, ℓ⟩` has gradient `k₁ + ℓ = k₀` on `D`, so it differs from `F₀` by a constant `κ`.
  set L := NormedSpace.inclusionInDoubleDual ℝ E ℓ
  have hF₁L (c : StrongDual ℝ E) (hc : c ∈ V) : HasFDerivAt (fun c ↦ F₁ c + L c)
      (NormedSpace.inclusionInDoubleDual ℝ E (k₁ c + ℓ)) c := by
    rw [map_add]
    exact (hF₁ c hc).add L.hasFDerivAt
  obtain ⟨κ, hκ⟩ := (Metric.isOpen_ball.inter isOpen_interior).exists_eq_add_of_fderiv_eq hDc
    (fun c hc ↦ (hF₀ c (hDU hc)).differentiableAt.differentiableWithinAt)
    (fun c hc ↦ (hF₁L c (hεV hc.1)).differentiableAt.differentiableWithinAt)
    (fun c hc ↦ by rw [(hF₀ c (hDU hc)).fderiv, (hF₁L c (hεV hc.1)).fderiv, hk₀₁ c hc])
  refine ⟨ε, hε, fun _ hc ↦ hVU (hεV hc), fun c ↦ k₁ c + ℓ, fun c ↦ F₁ c + L c + κ,
    ((hF₁s.mono hεV).add L.contDiff.contDiffOn).add contDiffOn_const,
    fun c hc ↦ (hF₁L c (hεV hc)).add_const κ, fun y hy ↦ ?_, fun c hc ↦ (hκ hc).symm⟩
  -- Twisting by `k₁ + ℓ` is twisting by `k₁`, since `exp ℓ = 1`; the sum in `E` is the sum in
  -- the Lie algebra `𝔤 = E`.
  have hadd : mulInvariantExp (I := I) (G := G) ((k₁ (μ' y) + ℓ : E) : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (k₁ (μ' y) : GroupLieAlgebra I G) :=
    (GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) _ _).trans (by rw [hexpℓ, mul_one])
  rw [hΦk₁ (hεV hy), momentTwist_apply, momentTwist_apply, hadd]

/-- **Gluing the normalized local twists.** Let `Φ` be an automorphism over an open set `U` of
moment values which is the twist by `k₀ = ∇F₀` over the part of `U` in the interior of the moment
polytope `Δ`. Then there is a smooth `F` on `U` such that around every value `a ∈ U ∩ μ(M)`, on a
ball `B`, `Φ` is the twist by the gradient `k = ∇F'` of a function `F'` equal to `F` on `B ∩ Δ`. -/
private theorem exists_contDiffOn_forall_exists_ball_eqOn_momentTwist
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U) {Φ : M → M} (hΦU : IsAutomorphismOver σ μ U Φ)
    {k₀ : StrongDual ℝ E → E} {F₀ : StrongDual ℝ E → ℝ}
    (hk₀ : ContDiffOn ℝ ∞ k₀ (U ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))))
    (hF₀ : ∀ c ∈ U ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))),
      HasFDerivAt F₀ (NormedSpace.inclusionInDoubleDual ℝ E (k₀ c)) c)
    (hΦk₀ : EqOn Φ (momentTwist I G μ k₀)
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' (U ∩ interior
        (convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))))) :
    ∃ F : StrongDual ℝ E → ℝ, ContDiffOn ℝ ∞ F U ∧
      ∀ a ∈ U ∩ range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E),
        ∃ ε > 0, Metric.ball a ε ⊆ U ∧ ∃ (k : StrongDual ℝ E → E) (F' : StrongDual ℝ E → ℝ),
          (∀ c ∈ Metric.ball a ε, HasFDerivAt F' (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
          EqOn Φ (momentTwist I G μ k)
            ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
              Metric.ball a ε) ∧
          EqOn F F' (Metric.ball a ε ∩ convexHull ℝ
            (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set Δ := convexHull ℝ (range μ')
  have hrange : Δ = range μ' :=
    (h.toIsMomentMap.convex_range_toContinuousLinearMap hσ h.mpullback_smul).convexHull_eq
  have hloc (a : StrongDual ℝ E) (ha : a ∈ U ∩ range μ') : ∃ ε > 0, Metric.ball a ε ⊆ U ∧
      ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ F (Metric.ball a ε) ∧
        (∀ c ∈ Metric.ball a ε, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
        EqOn Φ (momentTwist I G μ k) (μ' ⁻¹' Metric.ball a ε) ∧
        EqOn F F₀ (Metric.ball a ε ∩ interior Δ) := by
    obtain ⟨x, rfl⟩ := ha.2
    exact exists_ball_eqOn_momentTwist_of_eqOn_interior h hσ hdim hU hΦU hk₀ hF₀ hΦk₀ ha.1
  choose! ε hε hεU k₁ F₁ hF₁ hk₁ hΦk₁ hF₁₀ using hloc
  -- Two of these potentials agree at the values in `μ(M)` where both are defined: they agree with
  -- `F₀` on the interior, which is dense in the polytope.
  have hagree (a : StrongDual ℝ E) (ha : a ∈ U ∩ range μ') (b : StrongDual ℝ E)
      (hb : b ∈ U ∩ range μ') (hab : b ∈ Metric.ball a (ε a)) : F₁ a b = F₁ b b := by
    have hbb : b ∈ Metric.ball b (ε b) := Metric.mem_ball_self (hε b hb)
    refine EqOn.of_subset_closure (s := Metric.ball a (ε a) ∩ Metric.ball b (ε b) ∩ interior Δ)
      (t := insert b (Metric.ball a (ε a) ∩ Metric.ball b (ε b) ∩ interior Δ))
      (fun c hc ↦ (hF₁₀ a ha ⟨hc.1.1, hc.2⟩).trans (hF₁₀ b hb ⟨hc.1.2, hc.2⟩).symm)
      ((hF₁ a ha).continuousOn.mono (insert_subset hab fun c hc ↦ hc.1.1))
      ((hF₁ b hb).continuousOn.mono (insert_subset hbb fun c hc ↦ hc.1.2))
      (subset_insert _ _) (insert_subset ?_ subset_closure) (mem_insert b _)
    refine (Metric.isOpen_ball.inter Metric.isOpen_ball).inter_closure ⟨⟨hab, hbb⟩, ?_⟩
    rw [h.toIsMomentMap.closure_interior_convexHull_range hσ h.mpullback_smul hdim]
    exact subset_convexHull ℝ _ hb.2
  -- Glue the potentials with a partition of unity, prescribing the value `F₁ a a` at each
  -- `a ∈ U ∩ μ(M)`, where `μ(M)` is closed. Then `F = F₁ a` at the values in `μ(M)` near `a`.
  obtain ⟨F, hFs, hFg⟩ := IsClosed.exists_contDiffOn_eqOn_inter (n := ⊤) (g := fun a ↦ F₁ a a)
    (isCompact_range h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous).isClosed hU
    fun a ha ↦ ⟨Metric.ball a (ε a), Metric.ball_mem_nhds a (hε a ha), F₁ a, hF₁ a ha,
      fun b hb ↦ hagree a ha b ⟨hεU a ha hb.2, hb.1⟩ hb.2⟩
  refine ⟨F, hFs, fun a ha ↦ ⟨ε a, hε a ha, hεU a ha, k₁ a, F₁ a, hk₁ a ha, hΦk₁ a ha,
    fun b hb ↦ ?_⟩⟩
  have hbμ : b ∈ range μ' := hrange ▸ hb.2
  exact (hFg ⟨hεU a ha hb.1, hbμ⟩).trans (hagree a ha b ⟨hεU a ha hb.1, hbμ⟩ hb.1).symm

/-- **Automorphisms of a symplectic toric manifold over star-convex sets of values are moment
twists by gradients.** Let a torus `G` act smoothly and effectively on a compact connected
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ` and
`dim M = 2 dim G`. Let `U` be an open set of moment values whose part `U ∩ int Δ` in the interior
of the moment polytope `Δ = conv μ(M)` is star-convex; for instance `U` may be any convex open
set, and it may meet the boundary of `Δ`. Let `Φ` be smooth, preserve `σ` and `μ` and commute with
the action at the points whose moment value lies in `U`. Then there are smooth `k : 𝔤* → 𝔤` and
`F` on `U` with `dF_c = (b ↦ b (k c))` such that `Φ x = exp (k (μ x)) • x` whenever `μ x ∈ U`. -/
theorem exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {U : Set (StrongDual ℝ E)} (hU : IsOpen U) {c₀ : StrongDual ℝ E}
    (hUc : StarConvex ℝ c₀ (U ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))))) {Φ : M → M}
    (hΦ : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U →
      ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ Φ y)
    (hΦσ : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U →
      ∀ v w : TangentSpace 𝓘(ℝ, E') y, SmoothBundleForm.eval₂ σ (Φ y)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ y v) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ y w) =
          SmoothBundleForm.eval₂ σ y v w)
    (hΦg : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U →
      ∀ g : G, Φ (g • y) = g • Φ y)
    (hμΦ : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ U → μ (Φ y) = μ y) :
    ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k U ∧
      ContDiffOn ℝ ∞ F U ∧
      (∀ c ∈ U, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      EqOn Φ (momentTwist I G μ k)
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' U) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set Δ := convexHull ℝ (range μ')
  -- Over the part of `U` in the interior, `Φ` is the twist by one gradient `k₀ = ∇F₀`, and the
  -- local twists near the values in `μ(M)`, normalized against it, glue to a potential `F`.
  obtain ⟨k₀, F₀, hk₀, -, hF₀, hΦk₀⟩ :=
    h.exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range hσ hdim
      (hU.inter isOpen_interior) hUc inter_subset_right (fun y hy ↦ hΦ y hy.1)
      (fun y hy ↦ hΦσ y hy.1) (fun y hy ↦ hΦg y hy.1) (fun y hy ↦ hμΦ y hy.1)
  obtain ⟨F, hFs, hF⟩ := exists_contDiffOn_forall_exists_ball_eqOn_momentTwist h hσ hdim hU
    (fun y hy ↦ ⟨hΦ y hy, hΦσ y hy, hΦg y hy, hμΦ y hy⟩) hk₀ hF₀ hΦk₀
  have hk : ContDiffOn ℝ ∞ (fun c ↦ (inclusionInDoubleDualEquiv ℝ E).symm (fderiv ℝ F c)) U := by
    have := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hFs).2
    exact (inclusionInDoubleDualEquiv ℝ E).symm.comp_contDiffOn_iff.2 this
  refine ⟨fun c ↦ (inclusionInDoubleDualEquiv ℝ E).symm (fderiv ℝ F c), F, hk, hFs,
    fun c hc ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← inclusionInDoubleDualEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact ((hFs.differentiableOn (by simp) c hc).differentiableAt (hU.mem_nhds hc)).hasFDerivAt
  -- At `a = μ y`, `F` agrees with the potential `F'` of a local twist on the convex set `B ∩ Δ`,
  -- which has interior points and contains `a`, so it determines derivatives at `a`.
  set a := μ' y
  have haΔ : a ∈ Δ := subset_convexHull ℝ _ (mem_range_self y)
  obtain ⟨ε, hε, -, k, F', hF', hΦk, hFF'⟩ := hF a ⟨hy, mem_range_self y⟩
  have haa : a ∈ Metric.ball a ε := Metric.mem_ball_self hε
  have hu : UniqueDiffWithinAt ℝ (Metric.ball a ε ∩ Δ) a := by
    refine uniqueDiffWithinAt_convex ((convex_ball _ _).inter (convex_convexHull ℝ _)) ?_
      (subset_closure ⟨haa, haΔ⟩)
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    refine mem_closure_iff_nhds.1 ?_ _ (Metric.ball_mem_nhds a hε)
    rwa [h.toIsMomentMap.closure_interior_convexHull_range hσ h.mpullback_smul hdim]
  -- On `B ∩ Δ`, `F` has the derivative of `F'`, which is `k a` read in the double dual.
  have hFa : fderiv ℝ F a = NormedSpace.inclusionInDoubleDual ℝ E (k a) :=
    hu.eq ((hFs.differentiableOn (by simp) a hy).differentiableAt
      (hU.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
      ((hF' a haa).hasFDerivWithinAt.congr hFF' (hFF' ⟨haa, haΔ⟩))
  have hka : (inclusionInDoubleDualEquiv ℝ E).symm (fderiv ℝ F a) = k a := by
    simp [hFa, ← inclusionInDoubleDualEquiv_apply]
  rw [hΦk haa, momentTwist_apply, momentTwist_apply, hka]

end TauCeti.SmoothTwoForm.HamiltonianTorusData
