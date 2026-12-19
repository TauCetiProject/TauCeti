/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.VertexBasis
public import TauCeti.RepresentationTheory.Automorphic.Regularization
import TauCeti.LinearAlgebra.Basis.IndexEquiv

/-!
# Vertex sums for determinant splitting of Arthur families

Intersect two closed dual chambers after translating the second by a generic `δ`. A vertex
`x` selects the faces containing `x` and `x - δ` in their relative interiors. The two lists
of active coroots together form a basis. Thus the reciprocal denominator of that basis
incorporates the determinant for the two complementary spans, by
`Module.Basis.arthurTheta_map_prodEquivOfIsCompl`.

`TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_mul_eq_sum_arthurVertexSum` expands
the regularized product off the walls into these vertex sums. For chambers with disjoint
interiors the coefficient vanishes. On the diagonal the unique vertex gives the reciprocal
of the original denominator, with no change of Haar normalization.

`TauCeti.arthurVertexSum_eq_zero` works for any simple polyhedron whose normals admit
no strictly positive form. Expand one evaluation in the basis at each vertex and pair
the resulting terms along the bounded edges. The change in covolume exactly accounts
for the change in edge direction. The chosen evaluation annihilates the unbounded edge
directions.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.6 and (17.14), pp. 100–101.
-/

public noncomputable section

open Finset MeasureTheory Module

section Denominators

variable {ι E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Field K] [Algebra ℝ K]

namespace TauCeti

variable [Finite ι] {v : ι → E} {d : ι → ℝ}

local notation "𝒜" => activeSet (Dual.eval ℝ E ∘ v) d
local notation "𝒱" => Set.extremePoints ℝ (polyhedron (Dual.eval ℝ E ∘ v) d)

variable (h : ∀ x : Set.extremePoints ℝ (polyhedron (Dual.eval ℝ E ∘ v) d),
  LinearIndepOn ℝ v (activeSet (Dual.eval ℝ E ∘ v) d x))
  (μ : Measure E) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (ξ : E →ₗ[ℝ] K)

/-- The sum of reciprocal Arthur denominators of the active normal bases at all vertices
of `d i ≤ x (v i)`. The hypothesis `h` expresses simplicity of this presentation. -/
def arthurVertexSum : K :=
  haveI := (finite_extremePoints_polyhedron (f := Dual.eval ℝ E ∘ v) (c := d)).fintype
  haveI := fun x : 𝒱 ↦ Fintype.ofFinite (𝒜 x)
  ∑ x : 𝒱, ((dualVertexBasis x (h x)).arthurTheta μ ξ)⁻¹

/-- The vertex sum as a finite sum over extreme points. -/
theorem arthurVertexSum_def :
    haveI := (finite_extremePoints_polyhedron (f := Dual.eval ℝ E ∘ v) (c := d)).fintype
    haveI := fun x : 𝒱 ↦ Fintype.ofFinite (𝒜 x)
    arthurVertexSum h μ ξ = ∑ x : 𝒱, ((dualVertexBasis x (h x)).arthurTheta μ ξ)⁻¹ := (rfl)

/-- **Vanishing of the vertex sum.** If the recession cone has no direction strictly
positive on all normals, the sum of reciprocal Arthur denominators is zero at every
parameter off the normal hyperplanes. The polyhedron may be empty or unbounded. -/
theorem arthurVertexSum_eq_zero (hpos : ¬∃ x : Dual ℝ E, ∀ i, 0 < x (v i))
    (hξ : ∀ i, ξ (v i) ≠ 0) : arthurVertexSum h μ ξ = 0 := by
  classical
  let := Fintype.ofFinite ι
  -- One normal kills every ray. Otherwise add a witness for each strict inequality.
  have hex : ∃ k, ∀ x : Dual ℝ E, (∀ i, 0 ≤ x (v i)) → x (v k) = 0 := by
    by_contra! hc
    choose x hx hn using hc
    refine hpos ⟨∑ i, x i, fun i ↦ ?_⟩
    rw [LinearMap.sum_apply]
    exact sum_pos' (fun j _ ↦ hx j i) ⟨i, mem_univ _, (hx i i).lt_of_ne (hn i).symm⟩
  obtain ⟨k, hk⟩ := hex
  let := (finite_extremePoints_polyhedron (f := Dual.eval ℝ E ∘ v) (c := d)).fintype
  let := fun x : 𝒱 ↦ Fintype.ofFinite (𝒜 x)
  let B (x : 𝒱) := dualVertexBasis x (h x)
  let F (u : Σ x : 𝒱, ↥(𝒜 x)) :=
    algebraMap ℝ K ((B u.1).coord u.2 (v k)) / (B u.1).arthurThetaReduced μ u.2 ξ
  have hsum : ξ (v k) * arthurVertexSum h μ ξ = ∑ u, F u := by
    rw [arthurVertexSum_def, mul_sum, Fintype.sum_sigma]
    exact sum_congr rfl fun x _ ↦ (B x).mul_inv_arthurTheta_eq_sum μ ξ
      (fun i ↦ by simpa only [B, dualVertexBasis_apply] using hξ i) _
  rw [← mul_right_inj' (hξ k), mul_zero, hsum]
  obtain ⟨τ, hτ, hdir⟩ := exists_involutive_edgeReversal h
  refine sum_ninvolution τ (fun u ↦ ?_) (fun u hu he ↦ ?_) (fun u ↦ mem_univ _) hτ
  · rcases hdir u with ⟨he, hr⟩ | ⟨_, hn, e, he, hm⟩
    · rw [he]
      simp only [F, B, hk _ hr, map_zero, zero_div, add_zero]
    have hh := (B u.1).coord_div_arthurThetaReduced_eq_neg μ ξ (B (τ u).1) u.2 e
      (fun i hi ↦ by simp only [B, dualVertexBasis_apply, hm i hi])
      (by simpa only [B, dualVertexBasis_apply, he] using hn) (v k)
    rw [he] at hh
    exact eq_neg_iff_add_eq_zero.mp hh
  · rcases hdir u with ⟨_, hr⟩ | ⟨_, hn, _⟩
    · exact hu (by simp only [F, B, hk _ hr, map_zero, zero_div])
    rw [he, Basis.coord_apply, dualVertexBasis_repr_self, Finsupp.single_eq_same] at hn
    exact (not_lt_of_ge zero_le_one hn).elim

end TauCeti

open TauCeti

/-- **Diagonal coefficient.** Two translates of the same dual chamber intersect in a
translate of that chamber. If the active presentation is simple, the vertex sum is exactly
the original reciprocal denominator, even at singular parameters. -/
theorem Module.Basis.arthurVertexSum_self [Fintype ι] (b : Basis ι ℝ E) {d : ι ⊕ ι → ℝ}
    (h : ∀ x : Set.extremePoints ℝ (polyhedron (Dual.eval ℝ E ∘ Sum.elim b b) d),
      LinearIndepOn ℝ (Sum.elim b b) (activeSet (Dual.eval ℝ E ∘ Sum.elim b b) d x))
    (μ : Measure E) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (ξ : E →ₗ[ℝ] K) :
    arthurVertexSum h μ ξ = (b.arthurTheta μ ξ)⁻¹ := by
  classical
  let f := Dual.eval ℝ E ∘ Sum.elim b b
  let x := b.constr ℝ fun i ↦ max (d (.inl i)) (d (.inr i))
  have hx (i) : x (b i) = max (d (.inl i)) (d (.inr i)) := b.constr_basis _ _ _
  have hv : x ∈ Set.extremePoints ℝ (polyhedron f d) := by
    apply mem_extremePoints_polyhedron_iff.mpr
    constructor
    · apply mem_polyhedron.mpr
      rintro (i | i) <;> simp [f, hx]
    · intro w hw
      apply b.ext
      intro i
      rcases le_total (d (.inl i)) (d (.inr i)) with hl | hr
      · exact hw (.inr i) (mem_activeSet.mpr ((hx i).trans (max_eq_right hl)))
      · exact hw (.inl i) (mem_activeSet.mpr ((hx i).trans (max_eq_left hr)))
  let y : Set.extremePoints ℝ (polyhedron f d) := ⟨x, hv⟩
  let a := dualVertexBasis y (h y)
  let g (k : activeSet f d x) := Sum.elim id id k.val
  have hg (k) : a k = b (g k) := by
    rw [dualVertexBasis_apply]
    rcases k with ⟨i | i, _⟩ <;> rfl
  let := Fintype.ofFinite (activeSet f d x)
  have hb : Function.Bijective g := by
    refine a.bijective_of_injective b fun i j he ↦ a.injective ?_
    rw [hg, hg, he]
  let := (finite_extremePoints_polyhedron (f := f) (c := d)).fintype
  rw [arthurVertexSum_def, Fintype.sum_eq_single y]
  · exact congrArg Inv.inv (a.arthurTheta_eq_of_sameRay μ ξ b (Equiv.ofBijective g hb)
      (fun i ↦ by rw [hg]; exact SameRay.refl _))
  · intro z hne
    exfalso
    apply hne
    apply Subtype.ext
    apply (dualVertexBasis z (h z)).ext
    intro j
    rw [dualVertexBasis_apply]
    have ha : z.val (Sum.elim b b j.val) = d j := mem_activeSet.mp j.property
    have hle (i) : x (b i) ≤ z.val (b i) := by
      rw [hx]
      exact max_le (mem_polyhedron.mp z.property.1 (.inl i))
        (mem_polyhedron.mp z.property.1 (.inr i))
    refine le_antisymm (ha.le.trans (mem_polyhedron.mp hv.1 j)) ?_
    rcases j with ⟨i | i, _⟩ <;> exact hle i

end Denominators

namespace TauCeti.ArthurFamily.IsCorootFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P F : Type*} {ι : P → Type*} [Fintype P] [∀ p, Fintype (ι p)] {V : Submodule ℝ E}
  {b : ∀ p, Basis (ι p) ℝ V} {τ : Equiv.Perm (Σ p, ι p)}

/-- **Vertex expansion of the product off the walls.** For a chamber system with disjoint
open chambers and a translation making all pairwise intersections simple, the coefficient
of `c p x * d q x` is the sum over vertices of the intersection for `p, q`. This is the
expansion before collecting terms with the same two faces in determinant splitting.
The translation hypothesis can be obtained from
`TauCeti.exists_dual_forall_linearIndepOn_activeSet`. -/
theorem regularizedSum_mul_eq_sum_arthurVertexSum [NormedRing F] [NormedAlgebra ℂ F]
    {c d : P → StrongDual ℝ E → F} (hc : IsCorootFamily b τ c) (hd : IsCorootFamily b τ d)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hsep : Pairwise fun p q ↦ Disjoint {y : Dual ℝ V | ∀ i, 0 < y (b p i)}
      {y : Dual ℝ V | ∀ j, 0 < y (b q j)})
    (δ : Dual ℝ V)
    (h : ∀ p q, ∀ y : Set.extremePoints ℝ (polyhedron
      (Dual.eval ℝ V ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q))),
      LinearIndepOn ℝ (Sum.elim (b p) (b q))
        (activeSet (Dual.eval ℝ V ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q)) y))
    (x : StrongDual ℝ E) (hx : ∀ p i, x (b p i) ≠ 0) :
    (hc.mul hd).regularizedSum μ x =
      ∑ p, ∑ q, arthurVertexSum (h p q) μ (V.imaginaryRestriction x) • (c p x * d q x) := by
  rw [(hc.mul hd).regularizedSum_eq μ x hx]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_eq_single p]
  · rw [(b p).arthurVertexSum_self]
  intro q hqp
  rw [arthurVertexSum_eq_zero, zero_smul]
  · rintro ⟨y, hy⟩
    exact (Set.disjoint_left.mp (hsep hqp.symm)) (a := y)
      (fun i ↦ hy (.inl i)) (fun j ↦ hy (.inr j))
  · rintro (i | j) <;> simp [hx]

end TauCeti.ArthurFamily.IsCorootFamily
