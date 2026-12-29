/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
public import TauCeti.Analysis.Sobolev.GraphStep.ScalarField
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The coordinate norm on Banach-valued Sobolev spaces and the Hilbert space `W^{k,2}`

Let `Ω` be an open set in a finite-dimensional real normed space `E`, let `b` be a basis of `E`
indexed by a finite linearly ordered type, and let `X` be a real Banach space. The graph
`(TauCeti.sobolevGraph μ Ω p X k).Carrier` realizes `W^{k,p}(Ω; X)`, and its weak partial
derivatives `∂ᵅu`, `|α| ≤ k`, in the coordinates of `b` form the map
`TauCeti.sobolevGraphCoordinatesL b k`, each multi-index listed once as a nondecreasing word.

This file equips `W^{k,p}(Ω; X)` with the usual coordinate norm

`‖u‖ = (∑_{|α| ≤ k} ‖∂ᵅu‖ₚ ^ p) ^ (1 / p)`

(the maximum of the `‖∂ᵅu‖ₚ` for `p = ∞`), the `ℓᵖ` norm of the tuple of weak partial
derivatives. The space with this norm is the type synonym
`TauCeti.SobolevCoordinateSpace μ Ω p X b k` of the graph: the coordinates
`TauCeti.SobolevCoordinateSpace.toPiLp` form a linear isometry into the finite `ℓᵖ` product
`PiLp p` of copies of `Lᵖ(Ω; X)`, whose range is closed. So the coordinate norm is complete, and
the identity `TauCeti.SobolevCoordinateSpace.ofGraph` from the graph is a continuous linear
equivalence: the coordinate norm is equivalent to the graph norm. The `ℓᵖ` sum of the coordinate
norms is also equivalent to their plain sum (`TauCeti.SobolevCoordinateSpace.norm_ofGraph_le_sum`,
`TauCeti.SobolevCoordinateSpace.sum_norm_le_card_mul_norm_ofGraph`).

The space has the scalar field of the fibre. If `X` is also a normed space over a field `𝕜`
containing `ℝ`, compatibly with its real structure (`IsScalarTower ℝ 𝕜 X`), then weak
differentiation in real directions commutes with multiplication by scalars in `𝕜`. So the space
with the coordinate norm is a normed space over `𝕜`, the coordinate map
`TauCeti.SobolevCoordinateSpace.toPiLp 𝕜 b k` is `𝕜`-linear, and `ofGraph` is linear for the
structure `TauCeti.sobolevGraphNormedSpace` of the graph
(`TauCeti.SobolevCoordinateSpace.ofGraph_smul`).

For `p = 2` and a Hilbert space `X` over `𝕜 = ℝ` or `ℂ`, pulling back the inner product of
`PiLp 2` gives the `𝕜`-valued inner product `⟪u, v⟫ = ∑_{|α| ≤ k} ⟪∂ᵅu, ∂ᵅv⟫_{L²}`. Its norm is
the square sum `‖u‖ ^ 2 = ∑_{|α| ≤ k} ‖∂ᵅu‖₂ ^ 2`
(`TauCeti.SobolevCoordinateSpace.norm_ofGraph_sq`), so `W^{k,2}(Ω; X)` is a Hilbert space over `𝕜`
for an inner product inducing its topology. In particular `W^{k,2}(Ω; ℂ)` is a complex Hilbert
space. The graph norm itself measures the highest derivative by operator norms of multilinear maps,
so for `k ≥ 2` it is in general not induced by an inner product, even for `X = ℝ`.

## Main declarations

* `TauCeti.SobolevCoordinateSpace`: the Sobolev space `W^{k,p}(Ω; X)` with the coordinate norm in
  the basis `b`.
* `TauCeti.SobolevCoordinateSpace.toPiLp`: the weak partial derivatives, a linear isometry over
  the scalar field of `X` into `PiLp p`, with closed range
  (`TauCeti.SobolevCoordinateSpace.isClosed_range_toPiLp`).
* `TauCeti.SobolevCoordinateSpace.ofGraph`: the continuous linear equivalence with the graph.
* `TauCeti.SobolevCoordinateSpace.norm_ofGraph`, `TauCeti.SobolevCoordinateSpace.norm_ofGraph_top`:
  the coordinate norm.
* `TauCeti.SobolevCoordinateSpace.inner_ofGraph`, `TauCeti.SobolevCoordinateSpace.norm_ofGraph_sq`:
  the inner product and the square-sum norm for `p = 2`.

## Implementation notes

The norm depends on the basis `b`, so `b` is a parameter of the type synonym. The norm is induced
from `PiLp p` through the coordinate map by `NormedAddCommGroup.induced`; the coordinate map is
injective because it is antilipschitz for the graph norm
(`TauCeti.antilipschitz_sobolevGraphCoordinatesL`). The inner product is pulled back
along the resulting isometry by `InnerProductSpace.ofLinearIsometry`, which keeps this norm.

The scalar action is a single instance for all scalar fields `𝕜` of `X`, the case `𝕜 = ℝ` included.
The element `c • u` is chosen by the condition that its image under the additive coordinate map
`TauCeti.SobolevCoordinateSpace.toPiLpAddHom` is `c` times that of `u`; that it satisfies this
condition is the theorem `TauCeti.SobolevCoordinateSpace.toPiLpAddHom_smul`, not a definitional
unfolding. The additive map does not involve `𝕜`, so the condition depends on the scalar action only
through the coordinatewise action on `Lᵖ(Ω; X)`. Hence for a complex space `X` with its underlying
real structure, the real and the complex action are chosen by the same condition, and restricting
the complex structure of the Sobolev space to `ℝ` gives the real instance by definition. On the
graph itself, `TauCeti.sobolevGraphNormedSpace` is not an instance, because the graph carries its
own real structure.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E} {ι : Type*}

variable [OpensMeasurableSpace E] (μ Ω p X) in
/-- The Sobolev space `W^{k,p}(Ω; X)` with the coordinate norm in the basis `b`: the `ℓᵖ` norm of
the `Lᵖ` norms of its weak partial derivatives `∂ᵅu`, `|α| ≤ k`, in the coordinates of `b`. As a
type it is the iterated weak-derivative graph `(TauCeti.sobolevGraph μ Ω p X k).Carrier`; the two
norms are equivalent (`TauCeti.SobolevCoordinateSpace.ofGraph`). -/
def SobolevCoordinateSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (_b : Module.Basis ι ℝ E) (k : ℕ) : Type (max u v) :=
  (sobolevGraph μ Ω p X k).Carrier

namespace SobolevCoordinateSpace

variable [LinearOrder ι]

section Coordinates

variable [OpensMeasurableSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type v} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] (b : Module.Basis ι ℝ E) (k : ℕ)

instance : AddCommGroup (SobolevCoordinateSpace μ Ω p X b k) :=
  inferInstanceAs (AddCommGroup (sobolevGraph μ Ω p X k).Carrier)

/-- The identity from the graph, as an additive equivalence. -/
private def ofGraphAdd :
    (sobolevGraph μ Ω p X k).Carrier ≃+ SobolevCoordinateSpace μ Ω p X b k :=
  AddEquiv.refl _

/-- The weak partial derivatives of an element of the graph, as a continuous linear map into
`PiLp p`. -/
private def graphToPiLp : (sobolevGraph μ Ω p X k).Carrier →L[ℝ]
    PiLp p (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
      Lp X p (μ.restrict Ω)) :=
  (PiLp.continuousLinearEquiv p ℝ (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
    Lp X p (μ.restrict Ω))).symm.toContinuousLinearMap.comp (sobolevGraphCoordinatesL b k)

/-- Each coordinate of `graphToPiLp` is a weak partial derivative. -/
private theorem graphToPiLp_apply (u : (sobolevGraph μ Ω p X k).Carrier) :
    graphToPiLp b k u = WithLp.toLp p (sobolevGraphCoordinatesL b k u) := by
  rw [graphToPiLp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv]

/-- The weak partial derivatives `∂ᵅu`, `|α| ≤ k`, in the coordinates of `b`, as a tuple in the
finite `ℓᵖ` product of copies of `Lᵖ(Ω; X)`. This additive map induces the scalar action and the
norm of the space; `TauCeti.SobolevCoordinateSpace.toPiLp` is the resulting linear isometry. -/
def toPiLpAddHom : SobolevCoordinateSpace μ Ω p X b k →+
    PiLp p (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
      Lp X p (μ.restrict Ω)) :=
  (graphToPiLp (μ := μ) (Ω := Ω) (p := p) (X := X) b k).toLinearMap.toAddMonoidHom.comp
    (ofGraphAdd b k).symm.toAddMonoidHom

/-- On the graph, `TauCeti.SobolevCoordinateSpace.toPiLpAddHom` is `graphToPiLp`. -/
private theorem toPiLpAddHom_ofGraphAdd (u : (sobolevGraph μ Ω p X k).Carrier) :
    toPiLpAddHom b k (ofGraphAdd b k u) = graphToPiLp b k u :=
  congrArg (graphToPiLp b k) ((ofGraphAdd b k).symm_apply_apply u)

end Coordinates

section Banach

variable [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type v} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] (𝕜 : Type*) [NormedField 𝕜] [Algebra ℝ 𝕜] [NormedSpace 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] (b : Module.Basis ι ℝ E) (k : ℕ)

/-- The weak partial derivatives determine an element of the graph. -/
theorem toPiLpAddHom_injective [Finite ι] :
    Function.Injective (toPiLpAddHom (μ := μ) (Ω := Ω) (p := p) (X := X) b k) := by
  have := Fintype.ofFinite ι
  exact ((PiLp.continuousLinearEquiv p ℝ _).symm.injective.comp
    (antilipschitz_sobolevGraphCoordinatesL b).injective).comp (ofGraphAdd b k).symm.injective

variable {𝕜} in
/-- Multiplying the weak partial derivatives by `c` gives the weak partial derivatives of an
element of the graph. -/
private theorem toPiLpAddHom_ofGraphAdd_smul [Finite ι] (c : 𝕜)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    haveI := Module.Finite.of_basis b
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    toPiLpAddHom b k (ofGraphAdd b k (c • u)) = c • toPiLpAddHom b k (ofGraphAdd b k u) := by
  have := Module.Finite.of_basis b
  rw [toPiLpAddHom_ofGraphAdd, toPiLpAddHom_ofGraphAdd, graphToPiLp_apply, graphToPiLp_apply,
    sobolevGraphCoordinatesL_smul, WithLp.toLp_smul]

/-- The scalar field `𝕜` of `X` acts on the Sobolev space through the weak partial derivatives:
`c • u` is the element with weak partial derivatives `c • ∂ᵅu`. This is the action of
`TauCeti.sobolevGraphNormedSpace` on the graph (`TauCeti.SobolevCoordinateSpace.ofGraph_smul`). -/
instance [Finite ι] : SMul 𝕜 (SobolevCoordinateSpace μ Ω p X b k) :=
  ⟨fun c u => Classical.choose (p := fun v => toPiLpAddHom b k v = c • toPiLpAddHom b k u) <| by
    obtain ⟨u, rfl⟩ := (ofGraphAdd b k).surjective u
    exact ⟨_, toPiLpAddHom_ofGraphAdd_smul b k c u⟩⟩

variable {𝕜} in
/-- The weak partial derivatives of `c • u` are `c • ∂ᵅu`. -/
@[simp]
theorem toPiLpAddHom_smul [Finite ι] (c : 𝕜) (u : SobolevCoordinateSpace μ Ω p X b k) :
    toPiLpAddHom b k (c • u) = c • toPiLpAddHom b k u :=
  Classical.choose_spec (p := fun v => toPiLpAddHom b k v = c • toPiLpAddHom b k u) _

instance [Finite ι] : Module 𝕜 (SobolevCoordinateSpace μ Ω p X b k) :=
  (toPiLpAddHom_injective b k).module 𝕜 (toPiLpAddHom b k) (toPiLpAddHom_smul b k)

/-- The real scalar multiplication is the restriction of the `𝕜`-scalar multiplication. -/
instance [Finite ι] : IsScalarTower ℝ 𝕜 (SobolevCoordinateSpace μ Ω p X b k) :=
  ⟨fun r c u => toPiLpAddHom_injective b k <| by simp only [toPiLpAddHom_smul, smul_assoc]⟩

/-- The weak partial derivatives, as a linear map over the scalar field `𝕜` of `X`. -/
private def toPiLpₗ [Finite ι] : SobolevCoordinateSpace μ Ω p X b k →ₗ[𝕜]
    PiLp p (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
      Lp X p (μ.restrict Ω)) where
  __ := toPiLpAddHom b k
  map_smul' := toPiLpAddHom_smul b k

/-- The identity from the graph, as a linear equivalence. -/
private def ofGraphₗ [Finite ι] :
    (sobolevGraph μ Ω p X k).Carrier ≃ₗ[ℝ] SobolevCoordinateSpace μ Ω p X b k :=
  (ofGraphAdd b k).toLinearEquiv fun c u => toPiLpAddHom_injective b k <| by
    rw [toPiLpAddHom_smul, toPiLpAddHom_ofGraphAdd, toPiLpAddHom_ofGraphAdd, map_smul]

variable [Fintype ι]

instance : NormedAddCommGroup (SobolevCoordinateSpace μ Ω p X b k) :=
  NormedAddCommGroup.induced _ _ (toPiLpAddHom b k) (toPiLpAddHom_injective b k)

/-- The norm is that of the tuple of weak partial derivatives. -/
@[simp]
theorem norm_toPiLpAddHom (u : SobolevCoordinateSpace μ Ω p X b k) :
    ‖toPiLpAddHom b k u‖ = ‖u‖ :=
  (rfl)

/-- The coordinate norm is homogeneous over the scalar field of `X`. -/
instance : NormedSpace 𝕜 (SobolevCoordinateSpace μ Ω p X b k) where
  norm_smul_le := by
    exact (NormedSpace.induced 𝕜 (SobolevCoordinateSpace μ Ω p X b k) _
      (toPiLpₗ 𝕜 b k)).norm_smul_le

/-- **The coordinate map.** The weak partial derivatives `∂ᵅu`, `|α| ≤ k`, in the coordinates of
`b`, as a linear isometry into the finite `ℓᵖ` product of copies of `Lᵖ(Ω; X)`. It is linear over
the scalar field `𝕜` of `X`. -/
def toPiLp : SobolevCoordinateSpace μ Ω p X b k →ₗᵢ[𝕜]
    PiLp p (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
      Lp X p (μ.restrict Ω)) where
  toLinearMap := toPiLpₗ 𝕜 b k
  norm_map' := norm_toPiLpAddHom b k

/-- The coordinate isometry and the additive coordinate map have the same values. -/
theorem toPiLp_eq_toPiLpAddHom (u : SobolevCoordinateSpace μ Ω p X b k) :
    toPiLp 𝕜 b k u = toPiLpAddHom b k u :=
  (rfl)

/-- On the graph, `TauCeti.SobolevCoordinateSpace.toPiLp` is `graphToPiLp`. -/
private theorem toPiLp_ofGraphₗ (u : (sobolevGraph μ Ω p X k).Carrier) :
    toPiLp 𝕜 b k (ofGraphₗ b k u) = graphToPiLp b k u :=
  toPiLpAddHom_ofGraphAdd b k u

/-- **The coordinate map has closed range.** -/
theorem isClosed_range_toPiLp : IsClosed (Set.range (toPiLp (μ := μ) (Ω := Ω) (p := p)
    (X := X) 𝕜 b k)) := by
  have h : Set.range (toPiLp (μ := μ) (Ω := Ω) (p := p) (X := X) 𝕜 b k) =
      (PiLp.continuousLinearEquiv p ℝ (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
        Lp X p (μ.restrict Ω))).symm '' Set.range (sobolevGraphCoordinatesL b k) := by
    rw [← Set.range_comp, ← (ofGraphₗ b k).surjective.range_comp]
    refine congrArg Set.range (funext fun u => ?_)
    rw [Function.comp_apply, toPiLp_ofGraphₗ, graphToPiLp_apply, Function.comp_apply,
      PiLp.coe_symm_continuousLinearEquiv]
  rw [h, ContinuousLinearEquiv.image_symm_eq_preimage]
  exact (isClosed_range_sobolevGraphCoordinatesL b k).preimage (ContinuousLinearEquiv.continuous _)

/-- The Sobolev space with the coordinate norm is complete. -/
instance : CompleteSpace (SobolevCoordinateSpace μ Ω p X b k) := by
  rw [completeSpace_iff_isComplete_range
    (toPiLp (μ := μ) (Ω := Ω) (p := p) (X := X) ℝ b k).isometry.isUniformInducing]
  exact (isClosed_range_toPiLp ℝ b k).isComplete

/-- **Equivalence of the coordinate norm with the graph norm.** The identity of
`W^{k,p}(Ω; X)`, from the graph norm to the coordinate norm in the basis `b`, is a continuous
linear equivalence. -/
def ofGraph : (sobolevGraph μ Ω p X k).Carrier ≃L[ℝ] SobolevCoordinateSpace μ Ω p X b k :=
  (ofGraphₗ b k).toContinuousLinearEquivOfBounds ‖graphToPiLp (μ := μ) (Ω := Ω) (p := p)
      (X := X) b k‖
    ((∑ n : Fin (k + 1), (‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ * Fintype.card ι) ^ (n : ℕ)) *
      Fintype.card (Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}))
    (fun u => by
      rw [← (toPiLp ℝ b k).norm_map (ofGraphₗ b k u), toPiLp_ofGraphₗ]
      exact (graphToPiLp b k).le_opNorm u)
    (fun u => by
      obtain ⟨u, rfl⟩ := (ofGraphₗ b k).surjective u
      rw [LinearEquiv.symm_apply_apply, mul_assoc]
      refine (norm_le_mul_sum_norm_sobolevGraphCoordinatesL_apply b u).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h := PiLp.sum_norm_le_card_mul_norm (toPiLp ℝ b k (ofGraphₗ b k u))
      rwa [(toPiLp ℝ b k).norm_map (ofGraphₗ b k u), toPiLp_ofGraphₗ, graphToPiLp_apply] at h)

/-- `ofGraph` is `ofGraphₗ` as a map. -/
private theorem ofGraph_apply (u : (sobolevGraph μ Ω p X k).Carrier) :
    ofGraph b k u = ofGraphₗ b k u :=
  rfl

variable {𝕜} in
/-- The identity from the graph is linear over the scalar field `𝕜` of `X`, for the structure
`TauCeti.sobolevGraphNormedSpace` on the graph. That structure needs `E` to be finite-dimensional,
which the finite basis `b` provides. -/
@[simp]
theorem ofGraph_smul (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier) :
    haveI := Module.Finite.of_basis b
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    ofGraph b k (c • u) = c • ofGraph b k u :=
  toPiLpAddHom_injective b k <|
    (toPiLpAddHom_ofGraphAdd_smul b k c u).trans (toPiLpAddHom_smul b k c _).symm

variable {𝕜} in
/-- The inverse identity to the graph is linear over the scalar field `𝕜` of `X`, for the
structure `TauCeti.sobolevGraphNormedSpace` on the graph. -/
@[simp]
theorem ofGraph_symm_smul (c : 𝕜) (u : SobolevCoordinateSpace μ Ω p X b k) :
    haveI := Module.Finite.of_basis b
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    (ofGraph b k).symm (c • u) = c • (ofGraph b k).symm u := by
  apply (ofGraph b k).injective
  simp only [ofGraph_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- The tuple `toPiLpAddHom b k (ofGraph b k u)` consists of the weak partial derivatives of `u`. -/
@[simp]
theorem toPiLpAddHom_ofGraph (u : (sobolevGraph μ Ω p X k).Carrier) :
    toPiLpAddHom b k (ofGraph b k u) = WithLp.toLp p (sobolevGraphCoordinatesL b k u) :=
  (toPiLpAddHom_ofGraphAdd b k u).trans (graphToPiLp_apply b k u)

/-- The coordinates of `ofGraph b k u` are the weak partial derivatives of `u`. -/
@[simp]
theorem toPiLp_ofGraph (u : (sobolevGraph μ Ω p X k).Carrier) :
    toPiLp 𝕜 b k (ofGraph b k u) = WithLp.toLp p (sobolevGraphCoordinatesL b k u) := by
  rw [ofGraph_apply, toPiLp_ofGraphₗ, graphToPiLp_apply]

/-- The coordinates of an element are the weak partial derivatives of the corresponding element of
the graph. -/
theorem toPiLp_apply (u : SobolevCoordinateSpace μ Ω p X b k)
    (a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}) :
    toPiLp 𝕜 b k u a = sobolevGraphCoordinatesL b k ((ofGraph b k).symm u) a := by
  obtain ⟨u, rfl⟩ := (ofGraph b k).surjective u
  rw [toPiLp_ofGraph, ContinuousLinearEquiv.symm_apply_apply, PiLp.toLp_apply]

/-- **The coordinate norm.** For `p < ∞`, the norm of `ofGraph b k u` is
`(∑_{|α| ≤ k} ‖∂ᵅu‖ₚ ^ p) ^ (1 / p)`. -/
theorem norm_ofGraph (hp : p ≠ ⊤) (u : (sobolevGraph μ Ω p X k).Carrier) :
    ‖ofGraph b k u‖ =
      (∑ a, ‖sobolevGraphCoordinatesL b k u a‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [← (toPiLp ℝ b k).norm_map (ofGraph b k u), toPiLp_ofGraph, PiLp.norm_eq_sum
    (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp)]

/-- The `ℓᵖ` sum of the coordinate norms is at most their plain sum. -/
theorem norm_ofGraph_le_sum (u : (sobolevGraph μ Ω p X k).Carrier) :
    ‖ofGraph b k u‖ ≤ ∑ a, ‖sobolevGraphCoordinatesL b k u a‖ := by
  rw [← (toPiLp ℝ b k).norm_map (ofGraph b k u), toPiLp_ofGraph]
  exact PiLp.norm_le_sum_norm _

/-- The plain sum of the coordinate norms is at most the number of coordinates times their `ℓᵖ`
sum. -/
theorem sum_norm_le_card_mul_norm_ofGraph (u : (sobolevGraph μ Ω p X k).Carrier) :
    ∑ a, ‖sobolevGraphCoordinatesL b k u a‖ ≤
      Fintype.card (Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}) * ‖ofGraph b k u‖ := by
  rw [← (toPiLp ℝ b k).norm_map (ofGraph b k u), toPiLp_ofGraph]
  exact PiLp.sum_norm_le_card_mul_norm (WithLp.toLp p (sobolevGraphCoordinatesL b k u))

end Banach

section Top

variable [BorelSpace E] [Fintype ι] {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] (b : Module.Basis ι ℝ E) (k : ℕ)

/-- **The coordinate norm for `p = ∞`.** The norm of `ofGraph b k u` is the largest of the
`L^∞` norms of the weak partial derivatives `∂ᵅu`, `|α| ≤ k`. -/
theorem norm_ofGraph_top (u : (sobolevGraph μ Ω ∞ X k).Carrier) :
    ‖ofGraph b k u‖ = ⨆ a, ‖sobolevGraphCoordinatesL b k u a‖ := by
  rw [← (toPiLp ℝ b k).norm_map (ofGraph b k u), toPiLp_ofGraph, PiLp.norm_eq_ciSup]

end Top

section Hilbert

variable [BorelSpace E] [Fintype ι] {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] (b : Module.Basis ι ℝ E) (k : ℕ)

/-- **The square-sum norm.** The squared norm of `ofGraph b k u` in `W^{k,2}(Ω; X)` is the sum of
the squared `L²` norms of the weak partial derivatives `∂ᵅu`, `|α| ≤ k`. -/
theorem norm_ofGraph_sq (u : (sobolevGraph μ Ω 2 X k).Carrier) :
    ‖ofGraph b k u‖ ^ 2 = ∑ a, ‖sobolevGraphCoordinatesL b k u a‖ ^ 2 := by
  rw [← (toPiLp ℝ b k).norm_map (ofGraph b k u), toPiLp_ofGraph, PiLp.norm_sq_eq_of_L2]

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X]

/-- **`W^{k,2}(Ω; X)` is a Hilbert space** over the scalar field `𝕜` of the Hilbert space `X`. The
inner product of `PiLp 2` pulled back along the weak partial derivatives,
`⟪u, v⟫ = ∑_{|α| ≤ k} ⟪∂ᵅu, ∂ᵅv⟫_{L²}`, induces the coordinate norm. -/
instance : InnerProductSpace 𝕜 (SobolevCoordinateSpace μ Ω 2 X b k) :=
  .ofLinearIsometry (toPiLp 𝕜 b k)

/-- **The inner product of `W^{k,2}(Ω; X)`** is the sum of the `L²` inner products of the weak
partial derivatives. -/
theorem inner_ofGraph (u v : (sobolevGraph μ Ω 2 X k).Carrier) :
    inner 𝕜 (ofGraph b k u) (ofGraph b k v) =
      ∑ a, inner 𝕜 (sobolevGraphCoordinatesL b k u a) (sobolevGraphCoordinatesL b k v a) := by
  rw [← (toPiLp 𝕜 b k).inner_map_map, toPiLp_ofGraph, toPiLp_ofGraph, PiLp.inner_apply]

end Hilbert

end SobolevCoordinateSpace

end TauCeti
