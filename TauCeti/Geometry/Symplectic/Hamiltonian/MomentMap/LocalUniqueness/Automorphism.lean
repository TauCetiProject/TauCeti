/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Slice
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Twist
import TauCeti.Analysis.Calculus.ContDiff.Gluing
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Analysis.Convex.FeasibleDirection
import TauCeti.Analysis.Convex.Star
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.SimplyConnected
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Interior
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Global
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Vertex
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm

/-!
# Automorphisms of a symplectic toric manifold over neighbourhoods of moment values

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

**One twist over a whole set.** If `W` is open and `W ∩ interior Δ` is star-convex, the local
twists combine to one twist by the gradient of a smooth function on all of `W`
(`exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range`, in the
namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`). Over `W ∩ interior Δ`, `Φ` is the twist
of one gradient `∇F₀`. Near each value `a ∈ W ∩ Δ`, `Φ` is the twist of a gradient `∇F_a`; at the
interior points near `a` the two twists move every point by the same element, as the action is
free there, so `∇F₀ - ∇F_a` is a continuous map into the discrete kernel of `exp`, hence a
constant `d`. Then `F_a + ⟨·, d⟩` (the linear function `c ↦ c d`) plus a constant equals `F₀` at
these interior points. Since the action is free on a dense set, the interior of `Δ` is dense in
`Δ`, so the normalized local potentials agree with each other on `Δ`, and a partition of unity
glues them into one smooth function on `W` whose gradient on `Δ` is that of the local potentials
(`TauCeti.exists_contDiffOn_eqOn_fderiv_eqOn_of_eqOn_interior`).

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

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_mem_hasFDerivAt_eqOn_momentTwist`:
  automorphisms of a symplectic toric manifold over an open set of moment values are, near every
  value, moment twists by gradients.
* `exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range`, in the
  namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`: over an open set meeting the interior of
  the polytope in a star-convex set, they are moment twists by one gradient on the whole set.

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

/-! ### Automorphisms over sets meeting the interior of the polytope in a star-convex set -/

/-- Over a preconnected set `S` of interior values of the moment polytope, where the action is
free, two continuous maps `k₀` and `k` with the same moment twist differ by a constant `d` with
`exp d = 1`. -/
private theorem exists_eqOn_add_of_eqOn_momentTwist (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {S : Set (StrongDual ℝ E)}
    (hS : IsPreconnected S) (hSΔ : S ⊆ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))))
    {k₀ k : StrongDual ℝ E → E} (hk₀ : ContinuousOn k₀ S) (hk : ContinuousOn k S)
    (hEq : EqOn (momentTwist I G μ k₀) (momentTwist I G μ k)
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' S))
    {c₁ : StrongDual ℝ E} (hc₁ : c₁ ∈ S) :
    ∃ d : E, mulInvariantExp (I := I) (G := G) (d : GroupLieAlgebra I G) = 1 ∧
      EqOn k₀ (fun c ↦ k c + d) S := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hΔ : convexHull ℝ (range μ') = range μ' :=
    (h.toIsMomentMap.convex_range_toContinuousLinearMap hσ h.mpullback_smul).convexHull_eq
  -- The action is free over `S`, so the two twists move each point by the same element.
  have hexp (c : StrongDual ℝ E) (hc : c ∈ S) :
      mulInvariantExp (I := I) (G := G) (k₀ c : GroupLieAlgebra I G) =
        mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) := by
    obtain ⟨y, rfl⟩ : c ∈ range μ' := hΔ ▸ interior_subset (hSΔ hc)
    have hy := hEq hc
    rw [momentTwist_apply, momentTwist_apply] at hy
    have hmem : (mulInvariantExp (I := I) (G := G) (k (μ' y) : GroupLieAlgebra I G))⁻¹ *
        mulInvariantExp (I := I) (G := G) (k₀ (μ' y) : GroupLieAlgebra I G) ∈
          MulAction.stabilizer G y := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hy, inv_smul_smul]
    rwa [h.toIsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range hσ h.mpullback_smul
      hdim.le (hSΔ hc), Subgroup.mem_bot, inv_mul_eq_one, eq_comm] at hmem
  -- So `k₀ - k` is a continuous map from `S` into the kernel of `exp`, hence constant.
  have hadd (v w : E) : mulInvariantExp (I := I) (G := G) ((v + w : E) : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G) *
        mulInvariantExp (I := I) (G := G) (w : GroupLieAlgebra I G) :=
    GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) v w
  have hd : mulInvariantExp (I := I) (G := G) ((k₀ c₁ - k c₁ : E) : GroupLieAlgebra I G) = 1 := by
    rw [sub_eq_add_neg, hadd, hexp c₁ hc₁, ← hadd, add_neg_cancel]
    exact mulInvariantExp_zero (I := I) (G := G)
  refine ⟨k₀ c₁ - k c₁, hd,
    (isCoveringMap_mulInvariantExp (I := I) (G := G)).eqOn_of_comp_eqOn hS hk₀
      (hk.add continuousOn_const) (fun c hc ↦ ?_) hc₁ (by simp)⟩
  simp only [comp_apply, hadd, hd, mul_one, hexp c hc]

/-- Near a value `a ∈ W` of the moment map, an automorphism over `W` which is the twist of
`k₀ = ∇F₀` over the interior points of `W` is the twist of a gradient `∇F` on a ball around `a`,
where `F = F₀` at the interior points of the ball. -/
private theorem exists_ball_eqOn_momentTwist_eqOn (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {W : Set (StrongDual ℝ E)}
    (hW : IsOpen W) {Φ : M → M} (hΦW : IsAutomorphismOver σ μ W Φ) {k₀ : StrongDual ℝ E → E}
    {F₀ : StrongDual ℝ E → ℝ}
    (hk₀ : ContinuousOn k₀ (W ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))))
    (hF₀ : ∀ c ∈ W ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))),
      HasFDerivAt F₀ (NormedSpace.inclusionInDoubleDual ℝ E (k₀ c)) c)
    (hEq₀ : EqOn Φ (momentTwist I G μ k₀)
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' (W ∩ interior
        (convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))))))
    {a : StrongDual ℝ E} (ha : a ∈ W)
    (haΔ : a ∈ closure (interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))))
    (hax : a ∈ range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :
    ∃ r > 0, Metric.ball a r ⊆ W ∧ ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ),
      ContDiffOn ℝ ∞ F (Metric.ball a r) ∧
      (∀ c ∈ Metric.ball a r, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      EqOn Φ (momentTwist I G μ k)
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
          Metric.ball a r) ∧
      EqOn F F₀ (Metric.ball a r ∩ interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))) := by
  obtain ⟨x, rfl⟩ := hax
  obtain ⟨V, hV, hxV, hVW, k, F, hk, hF, hkF, hEq⟩ :=
    h.exists_mem_hasFDerivAt_eqOn_momentTwist hσ hdim hW (fun y hy ↦ (hΦW y hy).1)
      (fun y hy ↦ (hΦW y hy).2.1) (fun y hy ↦ (hΦW y hy).2.2.1) (fun y hy ↦ (hΦW y hy).2.2.2) ha
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV _ hxV
  set S := Metric.ball (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) r ∩
    interior (convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)))
  have hSc : Convex ℝ S := (convex_ball _ _).inter (convex_convexHull ℝ _).interior
  have hSW : S ⊆ W ∩ interior _ := fun c hc ↦ ⟨hVW (hrV hc.1), hc.2⟩
  obtain ⟨c₁, hc₁⟩ := mem_closure_iff_nhds.1 haΔ _ (Metric.ball_mem_nhds _ hr)
  -- Over `S`, `k₀ = k + d` for a constant `d` with `exp d = 1`.
  obtain ⟨d, hd, hkd⟩ := exists_eqOn_add_of_eqOn_momentTwist h hσ hdim hSc.isPreconnected
    inter_subset_right (hk₀.mono hSW) (hk.continuousOn.mono fun c (hc : c ∈ S) ↦ hrV hc.1)
    (fun y hy ↦ (hEq₀ (hSW hy)).symm.trans (hEq (hrV hy.1))) hc₁
  have hexpd (v : E) : mulInvariantExp (I := I) (G := G) ((v + d : E) : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G) :=
    (GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) v d).trans (by rw [hd, mul_one])
  -- Adjust `F` by the linear function `c ↦ c d` and a constant, so that it equals `F₀` on `S`.
  set L := NormedSpace.inclusionInDoubleDual ℝ E d
  set F' : StrongDual ℝ E → ℝ := fun c ↦ F c + L c + (F₀ c₁ - (F c₁ + L c₁))
  have hF' (c : StrongDual ℝ E)
      (hc : c ∈ Metric.ball (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) r) :
      HasFDerivAt F' (NormedSpace.inclusionInDoubleDual ℝ E (k c + d)) c := by
    rw [map_add]
    exact ((hkF c (hrV hc)).add L.hasFDerivAt).add_const _
  refine ⟨r, hr, fun c hc ↦ hVW (hrV hc), fun c ↦ k c + d, F',
    ((hF.mono hrV).add L.contDiff.contDiffOn).add contDiffOn_const, hF', fun y hy ↦ ?_,
    (Metric.isOpen_ball.inter isOpen_interior).eqOn_of_fderiv_eq hSc.isPreconnected
      (fun c hc ↦ (hF' c hc.1).differentiableAt.differentiableWithinAt)
      (fun c hc ↦ (hF₀ c (hSW hc)).differentiableAt.differentiableWithinAt)
      (fun c hc ↦ by rw [(hF' c hc.1).fderiv, (hF₀ c (hSW hc)).fderiv, hkd hc]) hc₁
      (by simp only [F']; ring)⟩
  rw [hEq (hrV hy), momentTwist_apply, momentTwist_apply, hexpd]

/-- **Automorphisms of a symplectic toric manifold over a set meeting the interior of the polytope
in a star-convex set are moment twists by gradients.** Let a torus `G` act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ` and `dim M = 2 dim G`, and let `W` be an open set of `𝔤*` whose intersection
with the interior of the moment polytope `Δ = conv μ(M)` is star-convex. The set `W` may meet the
boundary of `Δ`, where the stabilizers are nontrivial. Let `Φ` be smooth, preserve `σ` and `μ` and
commute with the action at the points whose moment value lies in `W`. Then there are smooth
`k : 𝔤* → 𝔤` and `F` on `W` with `dF_c = (b ↦ b (k c))` such that `Φ x = exp (k (μ x)) • x`
whenever `μ x ∈ W`.

Over `W ∩ interior Δ` this is
`exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range`. Near each value on the
boundary, `Φ` is the twist of a gradient `∇F_a` by
`exists_mem_hasFDerivAt_eqOn_momentTwist`; normalizing `F_a` to agree with the interior potential
at the interior points makes the local potentials agree on `Δ`, since the interior is dense in
`Δ`, and a partition of unity glues them into one potential on `W`. -/
theorem exists_hasFDerivAt_eqOn_momentTwist_of_starConvex_inter_interior_convexHull_range
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {W : Set (StrongDual ℝ E)} (hW : IsOpen W) {c₀ : StrongDual ℝ E}
    (hWc : StarConvex ℝ c₀ (W ∩ interior (convexHull ℝ
      (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))))) {Φ : M → M}
    (hΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ W →
      ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ Φ x)
    (hΦσ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ W →
      ∀ v w : TangentSpace 𝓘(ℝ, E') x, SmoothBundleForm.eval₂ σ (Φ x)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ x v) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') Φ x w) =
          SmoothBundleForm.eval₂ σ x v w)
    (hΦg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ W →
      ∀ g : G, Φ (g • x) = g • Φ x)
    (hμΦ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ W → μ (Φ x) = μ x) :
    ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k W ∧
      ContDiffOn ℝ ∞ F W ∧
      (∀ c ∈ W, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) ∧
      EqOn Φ (momentTwist I G μ k)
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' W) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set Δ := convexHull ℝ (range μ')
  have hΔ : Δ = range μ' :=
    (h.toIsMomentMap.convex_range_toContinuousLinearMap hσ h.mpullback_smul).convexHull_eq
  have hdense : Δ ⊆ closure (interior Δ) :=
    h.toIsMomentMap.convexHull_range_subset_closure_interior hσ h.mpullback_smul hdim.le
  -- Over `W ∩ interior Δ`, `Φ` is the twist of one gradient `k₀ = ∇F₀`.
  obtain ⟨k₀, F₀, hk₀, -, hF₀, hEq₀⟩ :=
    exists_hasFDerivAt_eqOn_momentTwist_of_subset_interior_convexHull_range h hσ hdim
      (hW.inter isOpen_interior) hWc inter_subset_right (fun x hx ↦ hΦ x hx.1)
      (fun x hx ↦ hΦσ x hx.1) (fun x hx ↦ hΦg x hx.1) (fun x hx ↦ hμΦ x hx.1)
  -- Near each value in `W ∩ Δ`, it is the twist of a gradient `k a = ∇(F a)` with `F a = F₀`
  -- at the interior points, and these local potentials glue to a potential `Fg` on `W`.
  choose! r hr hrW k F hF hkF hEq hFF₀ using fun a (ha : a ∈ W ∩ Δ) ↦
    exists_ball_eqOn_momentTwist_eqOn h hσ hdim hW
      (fun y hy ↦ ⟨hΦ y hy, hΦσ y hy, hΦg y hy, hμΦ y hy⟩) hk₀.continuousOn hF₀ hEq₀ ha.1
      (hdense ha.2) (hΔ ▸ ha.2)
  obtain ⟨Fg, hFg, hdFg⟩ := exists_contDiffOn_eqOn_fderiv_eqOn_of_eqOn_interior (n := ⊤)
    (by simp) hW
    (hΔ ▸ (isCompact_range h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous).isClosed)
    hdense (fun _ _ ↦ Metric.isOpen_ball) (fun a ha ↦ Metric.mem_ball_self (hr a ha)) hrW hF hFF₀
  refine ⟨fun c ↦ (inclusionInDoubleDualEquiv ℝ E).symm (fderiv ℝ Fg c), Fg,
    ContDiff.comp_contDiffOn (g := (inclusionInDoubleDualEquiv ℝ E).symm)
      (ContinuousLinearEquiv.contDiff _) (hFg.fderiv_of_isOpen hW (m := ∞) (by simp)), hFg,
    fun c hc ↦ ?_, fun y (hy : μ' y ∈ W) ↦ ?_⟩
  · rw [← inclusionInDoubleDualEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact ((hFg.differentiableOn (by simp)) c hc).differentiableAt (hW.mem_nhds hc) |>.hasFDerivAt
  · have ha : μ' y ∈ W ∩ Δ := ⟨hy, hΔ ▸ mem_range_self y⟩
    have hy' : μ' y ∈ Metric.ball (μ' y) (r (μ' y)) := Metric.mem_ball_self (hr _ ha)
    rw [hEq _ ha hy', momentTwist_apply, momentTwist_apply, (hdFg _ ha).2 ⟨hy', ha.2⟩,
      (hkF _ ha _ hy').fderiv, ← inclusionInDoubleDualEquiv_apply,
      ContinuousLinearEquiv.symm_apply_apply]

end TauCeti.SmoothTwoForm.HamiltonianTorusData
