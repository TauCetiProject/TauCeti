/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Glue
public import TauCeti.LowDimTopology.Bordered.Grading.Reverse
public import TauCeti.LowDimTopology.Heegaard.MaslovIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# The Maslov index and the grading of domains of a glued diagram

Let `H₁` be a bordered Heegaard diagram with boundary the pointed matched circle `Z`, `H₂` one with
boundary `-Z`, and `H₁ ∪ H₂` the closed diagram obtained by gluing them along their boundaries
(`TauCeti.BorderedHeegaardRegionSystem.glue`). A domain `D` of `H₁ ∪ H₂` restricts to a domain `D₁`
of `H₁` and a domain `D₂` of `H₂` (`TauCeti.BorderedHeegaardRegionSystem.glueDomainEquiv`). This
file shows that the combinatorial Maslov index `μ(D) = e(D) + n_x(D) + n_y(D)` of the closed
diagram is the sum of the corresponding quantities of `D₁` and `D₂`, and that the gradings of the
two pieces multiply to `λ^(-μ(D))`. This is the identity of gradings of domains behind the
comparison of gradings in the pairing theorem `CF̂(H₁ ∪ H₂) ≃ CFA(H₁) ⊠ CFD(H₂)` of Lipshitz,
Ozsváth and Thurston, where the generator `x₁ × x₂` of `CF̂(H₁ ∪ H₂)` corresponds to the generator
`x₁ ⊗ x₂` of the box tensor product.

**Point measures.** The intersection points of `H₁ ∪ H₂` are those of `H₁` and of `H₂`, with the
same four corners, so the point measure of `D` at a point of `H₁` is that of `D₁`
(`TauCeti.BorderedHeegaardRegionSystem.glue_pointMeasure_inl`), and the point measure of a glued
generator splits as `n_x(D) = n_{x₁}(D₁) + n_{x₂}(D₂)`
(`TauCeti.BorderedHeegaardRegionSystem.glue_generatorPointMeasure`).

**Euler characteristics.** The Euler characteristics of the regions are not determined by the
incidence data and are an explicit argument of the Euler measure. A glued region is assembled from
regions of `H₁` and of `H₂`, joined along the arcs of the boundary circle beside which they lie:
the `n` arcs between consecutive points of `Z`, the two outer intervals of `∂Σ - z` making up the
arc through the basepoint. Joining two surfaces along an arc lowers the Euler characteristic by
one, so the Euler characteristic of a glued region is the sum of those of its pieces minus the
number of arcs along which they are joined
(`TauCeti.BorderedHeegaardRegionSystem.glueEulerChar`).

**Euler measures.** In `H₁` each end of an `α`-arc on the boundary is a corner of the regions on
either side, contributing `m_{D₁}(i) / 2` at the boundary point `i`, and likewise in `H₂`. In the
glued diagram the `α`-arcs close up into smooth `α`-circles and these corners disappear, while the
Euler characteristics drop by the multiplicities along the gluing arcs. Both corrections are the
sum of the multiplicities of `D` along the boundary circle, so they cancel and the Euler measure is
additive, `e(D) = e(D₁) + e(D₂)` (`TauCeti.BorderedHeegaardRegionSystem.glue_eulerMeasure`).
Consequently `μ(D) = (e(D₁) + n_{x₁}(D₁) + n_{y₁}(D₁)) + (e(D₂) + n_{x₂}(D₂) + n_{y₂}(D₂))`
(`TauCeti.BorderedHeegaardRegionSystem.glue_maslovIndex`).

**Gradings.** The type `A` grading `g'(D₁) = (-e(D₁) - n_{x₁}(D₁) - n_{y₁}(D₁), ∂^∂ D₁)` of `D₁`
and the type `D` grading `R(g'(D₂))` of `D₂` lie in the grading group of `Z`. Their boundaries
cancel, since `D₁` and `D₂` agree across the boundary circle and so have opposite border classes,
and the linking correction `L(∂^∂ D₁, -∂^∂ D₁)` of their product vanishes, since `∂^∂ D₁` has total
sum zero. Hence `g'(D₁) R(g'(D₂)) = (-μ(D), 0)`
(`domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex`, in the namespace
`TauCeti.BorderedHeegaardRegionSystem`), which is `λ^(-k)` when `μ(D) = k`.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.glueEulerChar`: the Euler characteristics of the regions of
  the glued diagram, given those of the regions of the two pieces.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.glue_generatorPointMeasure`: the point measure of a glued
  generator is the sum of the point measures of the two generators cut out of it.
* `TauCeti.BorderedHeegaardRegionSystem.glue_eulerMeasure`: the Euler measure is additive under
  gluing.
* `TauCeti.BorderedHeegaardRegionSystem.glue_maslovIndex`: the Maslov index of a glued domain.
* `TauCeti.BorderedHeegaardRegionSystem.domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex`
  and its form `domainGrading_mul_typeDDomainGrading_eq_lambda_zpow`: the type `A` grading of
  `D₁` times the type `D` grading of `D₂` is `λ^(-μ(D))`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 10
  (gradings, and the gradings in the pairing theorem).
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), 955–1097, [arXiv:math/0502404](https://arxiv.org/abs/math/0502404), Section 4 (the Euler
  measure and the index formula).
-/

public section

open Finset

namespace TauCeti

namespace BorderedHeegaardRegionSystem

open BorderedHeegaardIntersectionSystem (glueLeft glueRight)

variable {g₁ g₂ n : ℕ} {Arc AlphaCircle₁ AlphaCircle₂ Point₁ Point₂ Region₁ Region₂ : Type*}
  {H₁ : BorderedHeegaardRegionSystem g₁ n Arc AlphaCircle₁ Point₁ Region₁}
  {H₂ : BorderedHeegaardRegionSystem g₂ n Arc AlphaCircle₂ Point₂ Region₂}
  [Fintype Point₁] [Fintype Point₂]
  {e : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc ≃ Fin (g₁ + g₂)} {hopp : IsOppositeBoundary H₁ H₂}
  {h₁ : H₁.IsPointCovered} {h₂ : H₂.IsPointCovered}

/-! ### Point measures -/

/-- At an intersection point of `H₁`, the point measure of a glued domain is that of its
restriction to `H₁`: the four corners at the point are the glued regions of the corners in
`H₁`. -/
theorem glue_pointMeasure_inl (D : GlueRegion H₁ H₂ → ℤ) (p : Point₁) :
    (glue H₁ H₂ e hopp h₁ h₂).pointMeasure D (.inl p) =
      H₁.pointMeasure (D ∘ glueRegionLeft H₁ H₂) p := by
  have hl := glueAlphaLeftNode_glueNodeLeft (H₁ := H₁) (H₂ := H₂) (.inl p)
  have hr := glueAlphaRightNode_glueNodeLeft (H₁ := H₁) (H₂ := H₂) (.inl p)
  rw [glueNodeLeft_inl] at hl hr
  simp [HeegaardRegionSystem.pointMeasure_apply, glueAlphaLeftNode_glueAlphaNext_symm hopp,
    glueAlphaRightNode_glueAlphaNext_symm hopp, glueAlphaNodeNext_symm_inl_inl, hl, hr]

/-- At an intersection point of `H₂`, the point measure of a glued domain is that of its
restriction to `H₂`. -/
theorem glue_pointMeasure_inr (D : GlueRegion H₁ H₂ → ℤ) (p : Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).pointMeasure D (.inr p) =
      H₂.pointMeasure (D ∘ glueRegionRight H₁ H₂) p := by
  have hl := glueAlphaLeftNode_glueNodeRight (H₁ := H₁) (H₂ := H₂) (.inl p)
  have hr := glueAlphaRightNode_glueNodeRight (H₁ := H₁) (H₂ := H₂) (.inl p)
  rw [glueNodeRight_inl] at hl hr
  simp [HeegaardRegionSystem.pointMeasure_apply, glueAlphaLeftNode_glueAlphaNext_symm hopp,
    glueAlphaRightNode_glueAlphaNext_symm hopp, glueAlphaNodeNext_symm_inl_inr, hl, hr]

/-- **The point measure of a glued generator.** The point measure of a domain of `H₁ ∪ H₂` at a
generator `x` is the sum of the point measures of its restrictions at the generators of `H₁` and
of `H₂` cut out of `x`. -/
theorem glue_generatorPointMeasure (x : (glue H₁ H₂ e hopp h₁ h₂).Generator)
    (D : GlueRegion H₁ H₂ → ℤ) :
    (glue H₁ H₂ e hopp h₁ h₂).generatorPointMeasure x D =
      H₁.generatorPointMeasure (glueLeft e x) (D ∘ glueRegionLeft H₁ H₂) +
        H₂.generatorPointMeasure (glueRight e x) (D ∘ glueRegionRight H₁ H₂) := by
  rw [HeegaardRegionSystem.generatorPointMeasure_eq_sum_generatorChain, Fintype.sum_sum_type,
    H₁.generatorPointMeasure_eq_sum_generatorChain, H₂.generatorPointMeasure_eq_sum_generatorChain]
  simp only [glue_generatorChain_inl, glue_generatorChain_inr, glue_pointMeasure_inl,
    glue_pointMeasure_inr]

/-! ### Euler characteristics and Euler measures -/

section EulerMeasure

variable (H₁ H₂) [Fintype Region₁] [Fintype Region₂]

omit [Fintype Point₁] [Fintype Point₂] in
/-- The Euler characteristics of the regions of the glued diagram `H₁ ∪ H₂`, for Euler
characteristics `χ₁` and `χ₂` of the regions of `H₁` and of `H₂`. A glued region is assembled from
the regions of `H₁` and of `H₂` it contains, joined along the arcs of the boundary circle beside
which they lie, and joining along an arc lowers the Euler characteristic by one. The arcs are
those beside the intervals `i < n` of `∂Σ₁ - z`, the interval `0` standing for the arc through the
basepoint, which also contains the interval `n`. -/
noncomputable def glueEulerChar (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (ρ : GlueRegion H₁ H₂) : ℤ :=
  ∑ r with glueRegionLeft H₁ H₂ r = ρ, χ₁ r + ∑ r with glueRegionRight H₁ H₂ r = ρ, χ₂ r -
    #{i : Fin n | glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc) = ρ}

omit [Fintype Point₁] [Fintype Point₂] in
theorem glueEulerChar_apply (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (ρ : GlueRegion H₁ H₂) :
    glueEulerChar H₁ H₂ χ₁ χ₂ ρ =
      ∑ r with glueRegionLeft H₁ H₂ r = ρ, χ₁ r + ∑ r with glueRegionRight H₁ H₂ r = ρ, χ₂ r -
        #{i : Fin n | glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc) = ρ} :=
  (rfl)

omit [Fintype Point₁] [Fintype Point₂] in
/-- **The Euler characteristic term of a glued domain.** Pairing the Euler characteristics of the
glued regions with a glued domain gives the pairings of its two restrictions, minus its
multiplicities along the arcs of the gluing. -/
theorem sum_glueEulerChar_mul (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (D : GlueRegion H₁ H₂ → ℤ) :
    ∑ ρ, (glueEulerChar H₁ H₂ χ₁ χ₂ ρ : ℚ) * D ρ =
      ∑ r, (χ₁ r : ℚ) * D (glueRegionLeft H₁ H₂ r) +
        ∑ r, (χ₂ r : ℚ) * D (glueRegionRight H₁ H₂ r) -
          ∑ i : Fin n, (D (glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc)) : ℚ) := by
  -- The sums over the fibres of the two gluing maps, weighted by the values of `D` on the
  -- fibres, regroup into sums over the regions of `H₁` and of `H₂`.
  have h₁ : ∑ ρ, (∑ r with glueRegionLeft H₁ H₂ r = ρ, (χ₁ r : ℚ)) * D ρ =
      ∑ r, (χ₁ r : ℚ) * D (glueRegionLeft H₁ H₂ r) := by
    rw [← sum_fiberwise univ (glueRegionLeft H₁ H₂) fun r =>
      (χ₁ r : ℚ) * D (glueRegionLeft H₁ H₂ r)]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2]
  have h₂ : ∑ ρ, (∑ r with glueRegionRight H₁ H₂ r = ρ, (χ₂ r : ℚ)) * D ρ =
      ∑ r, (χ₂ r : ℚ) * D (glueRegionRight H₁ H₂ r) := by
    rw [← sum_fiberwise univ (glueRegionRight H₁ H₂) fun r =>
      (χ₂ r : ℚ) * D (glueRegionRight H₁ H₂ r)]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2]
  have hcount : ∑ ρ, (#{i : Fin n | glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc) = ρ} : ℚ) *
      D ρ = ∑ i : Fin n, (D (glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc)) : ℚ) := by
    simpa only [nsmul_eq_mul] using sum_card_filter_nsmul_eq_sum_comp (s := univ) (t := univ)
      (g := fun i : Fin n => glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc))
      (fun _ _ => mem_univ _) fun ρ => (D ρ : ℚ)
  simp only [glueEulerChar_apply, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_natCast,
    sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, h₁, h₂, hcount]

omit [Fintype Point₁] [Fintype Point₂] [Fintype Region₁] [Fintype Region₂] in
/-- The multiplicities of a glued domain along the arcs of the gluing, read in `H₂`: the interval
`i` of `∂Σ₁` is the interval `n - i` of `∂Σ₂`, and the two outer intervals of each diagram lie in
the region of its basepoint. -/
private theorem sum_apply_glueRegionRight_borderRegion_castSucc (D : GlueRegion H₁ H₂ → ℤ) :
    ∑ i : Fin n, (D (glueRegionRight H₁ H₂ (H₂.borderRegion i.castSucc)) : ℚ) =
      ∑ i : Fin n, (D (glueRegionLeft H₁ H₂ (H₁.borderRegion i.castSucc)) : ℚ) := by
  have hrev : ∑ i, (D (glueRegionRight H₁ H₂ (H₂.borderRegion i)) : ℚ) =
      ∑ i, (D (glueRegionLeft H₁ H₂ (H₁.borderRegion i)) : ℚ) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp [glueRegionLeft_borderRegion]
  have hlast : D (glueRegionRight H₁ H₂ (H₂.borderRegion (Fin.last n))) =
      D (glueRegionLeft H₁ H₂ (H₁.borderRegion (Fin.last n))) := by
    rw [H₁.borderRegion_last, H₂.borderRegion_last, glueRegionLeft_borderRegion_zero]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hlast] at hrev
  linarith

variable {H₁ H₂} [DecidableEq Region₁] [DecidableEq Region₂]

/-- **The Euler measure is additive under gluing.** For the Euler characteristics of the glued
regions given by those of the pieces, the Euler measure of a domain of `H₁ ∪ H₂` is the sum of the
Euler measures of its restrictions to `H₁` and to `H₂`. The corners of the pieces at the ends of
their `α`-arcs, which disappear in the glued diagram, account exactly for the arcs along which the
regions are joined. -/
theorem glue_eulerMeasure (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (D : GlueRegion H₁ H₂ → ℤ) :
    (glue H₁ H₂ e hopp h₁ h₂).eulerMeasure (glueEulerChar H₁ H₂ χ₁ χ₂) D =
      H₁.eulerMeasure χ₁ (D ∘ glueRegionLeft H₁ H₂) +
        H₂.eulerMeasure χ₂ (D ∘ glueRegionRight H₁ H₂) := by
  have := sum_apply_glueRegionRight_borderRegion_castSucc H₁ H₂ D
  rw [HeegaardRegionSystem.eulerMeasure_eq_sub_sum_pointMeasure, sum_glueEulerChar_mul,
    Fintype.sum_sum_type, eulerMeasure_eq_sub_sum_pointMeasure,
    eulerMeasure_eq_sub_sum_pointMeasure, sum_borderPointMultiplicity,
    sum_borderPointMultiplicity]
  simp only [glue_pointMeasure_inl, glue_pointMeasure_inr, Function.comp_apply]
  linarith

/-- **The Maslov index of a glued domain.** For the Euler characteristics of the glued regions given
by those of the pieces, the Maslov index `μ(D) = e(D) + n_x(D) + n_y(D)` of a domain of `H₁ ∪ H₂`
is the sum of the corresponding quantities `e + n_x + n_y` of its restrictions to `H₁` and to `H₂`,
at the generators cut out of `x` and `y`. -/
theorem glue_maslovIndex (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ)
    (x y : (glue H₁ H₂ e hopp h₁ h₂).Generator) (D : GlueRegion H₁ H₂ → ℤ) :
    (glue H₁ H₂ e hopp h₁ h₂).maslovIndex (glueEulerChar H₁ H₂ χ₁ χ₂) x y D =
      (H₁.eulerMeasure χ₁ (D ∘ glueRegionLeft H₁ H₂) +
          H₁.generatorPointMeasure (glueLeft e x) (D ∘ glueRegionLeft H₁ H₂) +
          H₁.generatorPointMeasure (glueLeft e y) (D ∘ glueRegionLeft H₁ H₂)) +
        (H₂.eulerMeasure χ₂ (D ∘ glueRegionRight H₁ H₂) +
          H₂.generatorPointMeasure (glueRight e x) (D ∘ glueRegionRight H₁ H₂) +
          H₂.generatorPointMeasure (glueRight e y) (D ∘ glueRegionRight H₁ H₂)) := by
  rw [HeegaardRegionSystem.maslovIndex_apply, glue_eulerMeasure, glue_generatorPointMeasure,
    glue_generatorPointMeasure]
  ring

/-! ### Gradings -/

/-- **The gradings of the two pieces of a glued domain.** The type `A` grading `g'(D₁)` of the
restriction of a domain `D` of `H₁ ∪ H₂` to `H₁` times the type `D` grading `R(g'(D₂))` of its
restriction to `H₂` is `(-μ(D), 0)`, for the Euler characteristics of the glued regions given by
those of the pieces: the border classes cancel, and so does the linking term of the product. This is
the grading identity behind the pairing theorem `CF̂(H₁ ∪ H₂) ≃ CFA(H₁) ⊠ CFD(H₂)`. -/
theorem domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex (χ₁ : Region₁ → ℤ)
    (χ₂ : Region₂ → ℤ) (x y : (glue H₁ H₂ e hopp h₁ h₂).Generator) (D : GlueRegion H₁ H₂ → ℤ) :
    H₁.domainGrading χ₁ (glueLeft e x) (glueLeft e y) (D ∘ glueRegionLeft H₁ H₂) *
        H₂.typeDDomainGrading χ₂ (glueRight e x) (glueRight e y) (D ∘ glueRegionRight H₁ H₂) =
      StrandGradingGroup.mk
        (-(glue H₁ H₂ e hopp h₁ h₂).maslovIndex (glueEulerChar H₁ H₂ χ₁ χ₂) x y D) 0 := by
  -- The restrictions agree across the boundary, so their border classes are opposite.
  have hb : ∀ i, H₁.borderClass (D ∘ glueRegionLeft H₁ H₂) i =
      -H₂.borderClass (D ∘ glueRegionRight H₁ H₂) i.rev :=
    (forall_apply_borderRegion_eq_apply_borderRegion_rev_iff (D₁ := D ∘ glueRegionLeft H₁ H₂)
      (D₂ := D ∘ glueRegionRight H₁ H₂) |>.mp fun i =>
        congrArg D (glueRegionLeft_borderRegion H₁ H₂ i)).2
  have hbd : (H₂.typeDDomainGrading χ₂ (glueRight e x) (glueRight e y)
      (D ∘ glueRegionRight H₁ H₂)).boundary = -H₁.borderClass (D ∘ glueRegionLeft H₁ H₂) := by
    ext i
    simp [hb i]
  -- The border class has total sum zero, so the linking term `L(β, -β) = -L(β, β)` vanishes.
  have hsum : ∑ i, (H₁.borderClass (D ∘ glueRegionLeft H₁ H₂) i : ℚ) = 0 := by
    exact_mod_cast H₁.sum_borderClass _
  ext
  · simp only [StrandGradingGroup.mul_maslov, domainGrading_maslov, typeDDomainGrading_maslov,
      domainGrading_boundary, StrandGradingGroup.mk_maslov, glue_maslovIndex, hbd, map_neg,
      StrandGradingGroup.linking_self, hsum]
    ring
  · simp [hb]

/-- **The gradings of the two pieces of a glued domain of Maslov index `k`.** When the Maslov index
of a domain of `H₁ ∪ H₂` is the integer `k`, the type `A` grading of its restriction to `H₁` times
the type `D` grading of its restriction to `H₂` is `λ^(-k)`. -/
theorem domainGrading_mul_typeDDomainGrading_eq_lambda_zpow (χ₁ : Region₁ → ℤ)
    (χ₂ : Region₂ → ℤ) {x y : (glue H₁ H₂ e hopp h₁ h₂).Generator} {D : GlueRegion H₁ H₂ → ℤ}
    {k : ℤ} (hk : (glue H₁ H₂ e hopp h₁ h₂).maslovIndex (glueEulerChar H₁ H₂ χ₁ χ₂) x y D = k) :
    H₁.domainGrading χ₁ (glueLeft e x) (glueLeft e y) (D ∘ glueRegionLeft H₁ H₂) *
        H₂.typeDDomainGrading χ₂ (glueRight e x) (glueRight e y) (D ∘ glueRegionRight H₁ H₂) =
      StrandGradingGroup.lambda ^ (-k) := by
  rw [domainGrading_mul_typeDDomainGrading_eq_mk_glue_maslovIndex, hk,
    StrandGradingGroup.lambda_zpow, Int.cast_neg]

end EulerMeasure

end BorderedHeegaardRegionSystem

end TauCeti
