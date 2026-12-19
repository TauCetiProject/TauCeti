/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.VertexBasis
public import TauCeti.RepresentationTheory.Automorphic.Regularization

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

open Finset MeasureTheory Module ZLattice

section Denominators

variable {ι κ E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Field K] [Algebra ℝ K]

namespace Module.Basis

variable [Fintype ι] (b : Basis ι ℝ E) (μ : Measure E) [μ.IsAddLeftInvariant]
  [IsFiniteMeasureOnCompacts μ] (ξ : E →ₗ[ℝ] K) [DecidableEq ι]

/-- Exchanging one coroot for a vector on the other side of the span of the remaining
coroots negates the ratio of the corresponding coordinate to the reduced denominator.
There is no regularity condition on the spectral parameter in this identity. -/
theorem coord_div_arthurThetaReduced_eq_neg [Fintype κ] [DecidableEq κ] (a : Basis κ ℝ E)
    (i : ι) (e : ι ≃ κ) (he : ∀ j, j ≠ i → a (e j) = b j) (hn : b.coord i (a (e i)) < 0)
    (z : E) :
    algebraMap ℝ K (b.coord i z) / b.arthurThetaReduced μ i ξ =
      -(algebraMap ℝ K (a.coord (e i) z) / a.arthurThetaReduced μ (e i) ξ) := by
  let c := a.reindex e.symm
  suffices algebraMap ℝ K (b.coord i z) / b.arthurThetaReduced μ i ξ =
      -(algebraMap ℝ K (c.coord i z) / c.arthurThetaReduced μ i ξ) by
    simpa only [c, coord_apply, repr_reindex_apply, arthurThetaReduced_reindex,
      Equiv.symm_symm] using this
  have hm (j : ι) (hj : j ≠ i) : c j = b j := by simp [c, he j hj]
  -- Cramer's rule uses the same updated determinant for both coordinates.
  have hdet (a : Basis ι ℝ E) (x : E) :
      b.det a * a.coord i x = b.det (Function.update a i x) := by
    have ha : Basis.mk a.linearIndependent a.span_eq.ge = a := by
      ext j
      rw [Basis.mk_apply]
    have ht := b.det_smul_mk_coord_eq_det_update a.linearIndependent a.span_eq.ge i
    rw [ha] at ht
    exact DFunLike.congr_fun ht x
  have hc (x : E) : b.det c * c.coord i x = b.coord i x := by
    have hup : Function.update c i x = Function.update b i x := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      simp [hj, hm j hj]
    rw [hdet, hup, ← hdet, det_self, one_mul]
  have hs : b.det c < 0 := by
    have hr : b.coord i (c i) < 0 := by simpa only [c, reindex_apply, Equiv.symm_symm] using hn
    rw [← hc] at hr
    simpa [coord_apply] using hr
  have hp : ∏ j ∈ univ.erase i, ξ (c j) = ∏ j ∈ univ.erase i, ξ (b j) :=
    prod_congr rfl fun j hj ↦ congrArg ξ (hm j (mem_erase.mp hj).1)
  simp only [arthurThetaReduced_eq_prod_div_covolume, div_div_eq_mul_div]
  rw [hp, covolume_span_eq_abs_det_mul b c, abs_of_neg hs, ← hc]
  simp only [map_mul, map_neg, neg_mul, mul_neg, neg_div, neg_neg]
  ring

/-- Expand an evaluation against the reciprocal denominator into contributions from the
individual coroots. Each contribution uses the denominator with that coroot deleted. -/
theorem mul_inv_arthurTheta_eq_sum (hξ : ∀ i, ξ (b i) ≠ 0) (z : E) :
    ξ z * (b.arthurTheta μ ξ)⁻¹ =
      ∑ i, algebraMap ℝ K (b.coord i z) / b.arthurThetaReduced μ i ξ := by
  have hz := congrArg ξ (b.sum_repr z)
  rw [map_sum] at hz
  conv_lhs => rw [← hz, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Algebra.smul_def, coord_apply, b.arthurTheta_eq_mul_arthurThetaReduced μ i,
    ← div_eq_mul_inv, mul_comm (ξ (b i)), mul_div_mul_right _ _ (hξ i)]

end Module.Basis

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
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun i j he ↦ a.injective ?_, ?_⟩
    · rw [hg, hg, he]
    · rw [← finrank_eq_card_basis a, ← finrank_eq_card_basis b]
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
