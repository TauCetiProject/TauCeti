/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.NormalCone
import TauCeti.Analysis.Convex.Subdifferential.Sum

/-!
# The subdifferential sum rule under the relative-interior qualification

Let `E` be a finite-dimensional real normed space and let `f g : E → EReal` have convex real
epigraphs. If the relative interiors `intrinsicInterior ℝ` of their effective domains
`{x | f x ≠ ⊤}` and `{x | g x ≠ ⊤}` meet, then `∂(f + g)(x) = ∂f(x) + ∂g(x)` at every `x`, both
for the evaluation pairing with `StrongDual ℝ E` and, on an inner product space, for the inner
product. No lower semicontinuity is needed, and no hypothesis on the value `⊥`: if `f` takes the
value `⊥` somewhere, then so does `f + g`, so `∂f` and `∂(f + g)` are empty at every point and
both sides are empty (likewise for `g`).

The inclusion `⊇` holds for all functions (`TauCeti.subdifferential_add_subdifferential_subset`).
For `⊆` the relative-interior rule is reduced to the continuity rule
`TauCeti.subdifferential_add_of_continuousAt`. Fix `x` in both domains and a point `x₀` of both
relative interiors, let `V_f` and `V_g` be the directions of the affine spans of the domains, and
fix continuous linear projections `P_f`, `P_g` onto them. The functions
`F y = f (x + P_f (y - x))` and `G y = g (x + P_g (y - x))` are convex, agree with `f` and `g` on
`x + V_f` and `x + V_g`, and are continuous at `x₀`, since a convex function is continuous,
relative to the affine span of its domain, on the relative interior. As `f` is `⊤` off `x + V_f`
and `g` off `x + V_g`, `f + g` is the sum of `F + G` and the indicator of `x + (V_f ⊓ V_g)`. Two
applications of the continuity rule split a subgradient of `f + g` at `x` into subgradients of
`F`, of `G` and of the indicator; the last vanishes on `V_f ⊓ V_g`, hence is a sum of functionals
vanishing on `V_f` and on `V_g`, which are absorbed into the subgradients of `F` and `G` to give
subgradients of `f` and `g`.

## Main results

* `TauCeti.continuousWithinAt_affineSpan_of_mem_intrinsicInterior`: a convex function is
  continuous, relative to the affine span of its domain, at every point of the relative interior
  of its domain.
* `Submodule.exists_add_eq_of_forall_mem_inf`: in finite dimension, a continuous linear functional
  vanishing on `V ⊓ W` is the sum of functionals vanishing on `V` and on `W`.
* `TauCeti.subdifferential_topDualPairing_add_of_intrinsicInterior`: the sum rule for the
  evaluation pairing.
* `TauCeti.subdifferential_add_of_intrinsicInterior`: the sum rule for the inner product.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Grundlehren 306, Springer, 1993, Chapter X, Theorem 2.3.2, p. 62 (stated for the conjugate of a
  sum, from which the rule follows by Fenchel–Young).
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 23.8.

The proof is adapted from `CKMA/Analysis/Convex/Duality/SumIntrinsic.lean` of B. Braams,
`lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>).
-/

public section

open Set Filter Topology
open scoped Pointwise

section Annihilator

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In finite dimension, a continuous linear functional `β` vanishing on `V ⊓ W` is the sum
`ν + μ` of a continuous linear functional `ν` vanishing on `V` and one `μ` vanishing on `W`: the
annihilator of an intersection is the sum of the annihilators. -/
theorem Submodule.exists_add_eq_of_forall_mem_inf {V W : Submodule 𝕜 E} {β : StrongDual 𝕜 E}
    (hβ : ∀ a ∈ V ⊓ W, β a = 0) :
    ∃ ν μ : StrongDual 𝕜 E, (∀ a ∈ V, ν a = 0) ∧ (∀ a ∈ W, μ a = 0) ∧ ν + μ = β := by
  have hmem : (β : E →ₗ[𝕜] 𝕜) ∈ (V ⊓ W).dualAnnihilator := (mem_dualAnnihilator _).2 hβ
  rw [Subspace.dualAnnihilator_inf_eq, mem_sup] at hmem
  obtain ⟨ν, hν, μ, hμ, hsum⟩ := hmem
  refine ⟨LinearMap.toContinuousLinearMap ν, LinearMap.toContinuousLinearMap μ,
    (mem_dualAnnihilator _).1 hν, (mem_dualAnnihilator _).1 hμ, ?_⟩
  ext a
  simpa using LinearMap.congr_fun hsum a

end Annihilator

namespace TauCeti

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal}

/-- **Continuity on the relative interior.** A function `f : E → EReal` with convex real epigraph
on a finite-dimensional real normed space is continuous, relative to the affine span of its
effective domain, at every point of the relative interior of that domain. If `f` takes the value
`⊥` somewhere, then it is `⊥` on the whole relative interior. -/
theorem continuousWithinAt_affineSpan_of_mem_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x : E}
    (hx : x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) :
    ContinuousWithinAt f (affineSpan ℝ {x | f x ≠ ⊤}) x := by
  set D := {x | f x ≠ ⊤}
  -- The relative interior is a neighbourhood of `x` within the affine span.
  have hnhds : intrinsicInterior ℝ D ∈ 𝓝[affineSpan ℝ D] x := by
    obtain ⟨t, ht, hteq⟩ :=
      isOpen_induced_iff.1 (isOpen_preimage_val_intrinsicInterior (𝕜 := ℝ) (s := D))
    refine mem_nhdsWithin.2 ⟨t, ht, ?_, fun y ⟨hyt, hyA⟩ ↦ ?_⟩
    · have h : (⟨x, intrinsicInterior_subset_affineSpan hx⟩ : affineSpan ℝ D) ∈ (↑) ⁻¹' t := by
        rw [hteq]
        exact hx
      exact h
    · have h : (⟨y, hyA⟩ : affineSpan ℝ D) ∈ (↑) ⁻¹' intrinsicInterior ℝ D := by
        rw [← hteq]
        exact hyt
      exact h
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hnhds
  by_cases hbot : ∀ y, f y ≠ ⊥
  · -- On the relative interior `f` is the real convex function `(f ·).toReal`, continuous there.
    exact (continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
      ((convexOn_toReal hf hbot).continuousOn_intrinsicInterior x hx)).congr
      (fun y hy ↦ (EReal.coe_toReal (intrinsicInterior_subset hy) (hbot y)).symm)
      (EReal.coe_toReal (intrinsicInterior_subset hx) (hbot x)).symm
  -- Otherwise `f z = ⊥` for some `z`, and every point of the relative interior lies inside a
  -- segment of the domain starting at `z`, so `f` is `⊥` on the relative interior.
  obtain ⟨z, hz⟩ := not_forall_not.1 hbot
  have hri (y : E) (hy : y ∈ intrinsicInterior ℝ D) : f y = ⊥ := by
    obtain ⟨w, hw, a, b, ha, hb, hab, rfl⟩ :=
      exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hy (y := z) (by simp [D, hz])
    exact hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hz hw ha hb.le hab
  exact continuousWithinAt_const.congr hri (hri x hx)

end Continuity

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is `⊤` off `x + V` and `A` fixes `x + V` pointwise, then a subgradient of `f ∘ A` at
`x` plus a functional vanishing on `V` is a subgradient of `f` at `x`. -/
private lemma add_mem_subdifferential_of_comp {f : E → EReal} {x : E} {V : Submodule ℝ E}
    (hV : ∀ y, f y ≠ ⊤ → y - x ∈ V) {A : E → E} (hA : ∀ y, y - x ∈ V → A y = y)
    {α ν : StrongDual ℝ E} (hα : α ∈ subdifferential (topDualPairing ℝ E).flip (f ∘ A) x)
    (hν : ∀ v ∈ V, ν v = 0) :
    α + ν ∈ subdifferential (topDualPairing ℝ E).flip f x := by
  have hAx : A x = x := hA x (by simp)
  obtain ⟨h₁, h₂, h₃⟩ := (mem_subdifferential_iff _).1 hα
  rw [Function.comp_apply, hAx] at h₁ h₂
  refine (mem_subdifferential_iff _).2 ⟨h₁, h₂, fun y ↦ ?_⟩
  by_cases hy : f y = ⊤
  · rw [hy]
    exact le_top
  have hyV := hV y hy
  have h := h₃ y
  rw [Function.comp_apply, Function.comp_apply, hAx, hA y hyV] at h
  simp only [LinearMap.flip_apply, topDualPairing_apply, add_apply,
    hν _ hyV, add_zero] at h ⊢
  exact h

/-- If `F` and `G` never take the value `⊥` and agree with `f` and `g` on `x + V` and `x + W`, and
`f` and `g` are `⊤` off these, then `f + g` is `F + G` plus the indicator of `x + (V ⊓ W)`. -/
private lemma add_eq_constraintIndicator_add {f g F G : E → EReal} {x : E} {V W : Submodule ℝ E}
    (hFb : ∀ y, F y ≠ ⊥) (hGb : ∀ y, G y ≠ ⊥)
    (hV : ∀ y, f y ≠ ⊤ → y - x ∈ V) (hW : ∀ y, g y ≠ ⊤ → y - x ∈ W)
    (hF : ∀ y, y - x ∈ V → F y = f y) (hG : ∀ y, y - x ∈ W → G y = g y) :
    f + g = constraintIndicator {y | y - x ∈ V ⊓ W} + (F + G) := by
  -- `f` and `g` are not `⊥` anywhere: off their domains they are `⊤`, on them `F` and `G`.
  have hbf (y : E) : f y ≠ ⊥ := fun h ↦ hFb y ((hF y (hV y (by simp [h]))).trans h)
  have hbg (y : E) : g y ≠ ⊥ := fun h ↦ hGb y ((hG y (hW y (by simp [h]))).trans h)
  funext y
  simp only [Pi.add_apply]
  by_cases hy : y - x ∈ V ⊓ W
  · rw [constraintIndicator_of_mem (C := {y | y - x ∈ V ⊓ W}) hy, zero_add, hF y hy.1, hG y hy.2]
  rw [constraintIndicator_of_notMem (C := {y | y - x ∈ V ⊓ W}) hy,
    EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hFb y, hGb y⟩)]
  rcases not_and_or.1 hy with hyf | hyg
  · rw [not_imp_comm.1 (hV y) hyf, EReal.top_add_of_ne_bot (hbg y)]
  · rw [not_imp_comm.1 (hW y) hyg, EReal.add_top_of_ne_bot (hbf y)]

variable [FiniteDimensional ℝ E]

/-- The localization `y ↦ f (x + p (y - x))` of a convex function `f` at a point `x` of its
domain, for a continuous linear projection `p` onto the direction `V` of the affine span of the
domain, around a point `x₀` of the relative interior of the domain: `f` is `⊤` off `x + V`; the
localization is convex, continuous and finite at `x₀`, and agrees with `f` on `x + V`; and its
subgradients at `x`, corrected by functionals vanishing on `V`, are subgradients of `f`. -/
private lemma localization {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x x₀ : E}
    (hx : f x ≠ ⊤) (hx₀ : x₀ ∈ intrinsicInterior ℝ {y | f y ≠ ⊤})
    (p : E →L[ℝ] (affineSpan ℝ {y | f y ≠ ⊤}).direction)
    (hp : ∀ v : (affineSpan ℝ {y | f y ≠ ⊤}).direction, p v = v) :
    (∀ y, f y ≠ ⊤ → y - x ∈ (affineSpan ℝ {y | f y ≠ ⊤}).direction) ∧
      Convex ℝ {q : E × ℝ | f (x + p (q.1 - x)) ≤ q.2} ∧
      ContinuousAt (fun y ↦ f (x + p (y - x))) x₀ ∧ f (x + p (x₀ - x)) ≠ ⊤ ∧
      (∀ y, y - x ∈ (affineSpan ℝ {y | f y ≠ ⊤}).direction → f (x + p (y - x)) = f y) ∧
      ∀ α ∈ subdifferential (topDualPairing ℝ E).flip (fun y ↦ f (x + p (y - x))) x,
        ∀ ν : StrongDual ℝ E, (∀ v ∈ (affineSpan ℝ {y | f y ≠ ⊤}).direction, ν v = 0) →
        α + ν ∈ subdifferential (topDualPairing ℝ E).flip f x := by
  have hDV (y : E) (hy : f y ≠ ⊤) : y - x ∈ (affineSpan ℝ {y | f y ≠ ⊤}).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy) (subset_affineSpan ℝ _ hx)
  -- The affine retraction `A y = x + p (y - x)` of `E` onto `x + V`.
  let A : E →ᵃ[ℝ] E :=
    { toFun := fun y ↦ x + p (y - x)
      linear := (affineSpan ℝ {y | f y ≠ ⊤}).direction.subtypeL.comp p
      map_vadd' := fun y v ↦ by
        simp only [vadd_eq_add, add_sub_assoc, map_add, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtypeL,
          Submodule.coe_subtype, Submodule.coe_add]
        abel }
  -- The localization is `f ∘ A`, by definition of `A`.
  have hAy (y : E) : x + p (y - x) = A y := rfl
  have hFA : (fun y ↦ f (x + p (y - x))) = f ∘ A := rfl
  have hA (y : E) (hy : y - x ∈ (affineSpan ℝ {y | f y ≠ ⊤}).direction) : A y = y := by
    rw [AffineMap.coe_mk, hp ⟨y - x, hy⟩, add_sub_cancel]
  have hAx₀ : A x₀ = x₀ := hA x₀ (hDV x₀ (intrinsicInterior_subset hx₀))
  have hmem (y : E) : A y ∈ affineSpan ℝ {y | f y ≠ ⊤} := by
    rw [AffineMap.coe_mk, add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (p (y - x)).property (subset_affineSpan ℝ _ hx)
  rw [hFA]
  refine ⟨hDV, hf.affine_preimage (A.prodMap (AffineMap.id ℝ ℝ)), ?_,
    by rw [hAy, hAx₀]; exact intrinsicInterior_subset hx₀, fun y hy ↦ by rw [hAy, hA y hy],
    fun α hα ν hν ↦ add_mem_subdifferential_of_comp hDV hA hα hν⟩
  exact (continuousWithinAt_univ _ _).1 <|
    (continuousWithinAt_affineSpan_of_mem_intrinsicInterior hf hx₀).comp_of_eq
      A.continuous_of_finiteDimensional.continuousWithinAt (fun y _ ↦ hmem y) hAx₀

/-- **The sum rule under the relative-interior qualification**, for the evaluation pairing. Let
`f g : E → EReal` have convex real epigraphs on a finite-dimensional real normed space. If the
relative interiors of their effective domains meet, then at every `x` the subdifferential of
`f + g` is the sum of the subdifferentials of `f` and `g`. -/
theorem subdifferential_topDualPairing_add_of_intrinsicInterior {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hri : (intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ {x | g x ≠ ⊤}).Nonempty)
    (x : E) :
    subdifferential (topDualPairing ℝ E).flip (f + g) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        subdifferential (topDualPairing ℝ E).flip g x := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) (subdifferential_add_subdifferential_subset _ f g x)
  set B := (topDualPairing ℝ E).flip
  -- A subgradient of `f + g` forces `f` and `g` to be never `⊥` and finite at `x`.
  have hbot := apply_ne_bot_of_mem_subdifferential B hξ
  have hbf (y : E) : f y ≠ ⊥ := (EReal.add_ne_bot_iff.1 (hbot y)).1
  have hbg (y : E) : g y ≠ ⊥ := (EReal.add_ne_bot_iff.1 (hbot y)).2
  have hsum := ne_top_of_mem_subdifferential B hξ
  have hfx : f x ≠ ⊤ := fun h ↦ hsum (by rw [Pi.add_apply, h, EReal.top_add_of_ne_bot (hbg x)])
  have hgx : g x ≠ ⊤ := fun h ↦ hsum (by rw [Pi.add_apply, h, EReal.add_top_of_ne_bot (hbf x)])
  obtain ⟨x₀, hx₀f, hx₀g⟩ := hri
  set Vf := (affineSpan ℝ {y | f y ≠ ⊤}).direction
  set Vg := (affineSpan ℝ {y | g y ≠ ⊤}).direction
  obtain ⟨pf, hpf⟩ := Submodule.ClosedComplemented.of_finiteDimensional Vf
  obtain ⟨pg, hpg⟩ := Submodule.ClosedComplemented.of_finiteDimensional Vg
  obtain ⟨hVf, hFc, hFcont, hFx₀, hFeq, hFsub⟩ := localization hf hfx hx₀f pf hpf
  obtain ⟨hVg, hGc, hGcont, hGx₀, hGeq, hGsub⟩ := localization hg hgx hx₀g pg hpg
  set F := fun y ↦ f (x + pf (y - x))
  set G := fun y ↦ g (x + pg (y - x))
  have hFb (y : E) : F y ≠ ⊥ := hbf _
  have hGb (y : E) : G y ≠ ⊥ := hbg _
  -- `f + g` is `F + G` plus the indicator of `C = x + (V_f ⊓ V_g)`.
  set C := {y | y - x ∈ Vf ⊓ Vg}
  have hC : Convex ℝ C :=
    (Vf ⊓ Vg).convex.affine_preimage (AffineEquiv.vaddConst ℝ x).symm.toAffineMap
  have hx₀C : x₀ ∈ C :=
    ⟨hVf x₀ (intrinsicInterior_subset hx₀f), hVg x₀ (intrinsicInterior_subset hx₀g)⟩
  have hxC : x ∈ C := by simp [C]
  -- Two applications of the continuity rule.
  have hFGcont : ContinuousAt (F + G) x₀ :=
    (EReal.continuousAt_add (Or.inl hFx₀) (Or.inr hGx₀)).comp (hFcont.prodMk hGcont)
  rw [add_eq_constraintIndicator_add hFb hGb hVf hVg hFeq hGeq,
    subdifferential_add_of_continuousAt (convex_epigraph_constraintIndicator hC)
    (convex_epigraph_add hFc hGc hGb) (by simp [hx₀C]) (EReal.add_ne_top hFx₀ hGx₀) hFGcont,
    subdifferential_constraintIndicator hxC] at hξ
  obtain ⟨β, hβ, α, hα, rfl⟩ := hξ
  rw [subdifferential_add_of_continuousAt (f := F) (g := G) hFc hGc hFx₀ hGx₀ hGcont] at hα
  obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := hα
  -- The normal functional `β` vanishes on `V_f ⊓ V_g`, so it splits along `V_f` and `V_g`.
  have hβW (v : E) (hv : v ∈ Vf ⊓ Vg) : β v = 0 := by
    have h₁ := (mem_normalCone_iff.1 hβ) (x + v) (by simpa [C] using hv)
    have h₂ := (mem_normalCone_iff.1 hβ) (x + -v) (by simpa [C] using neg_mem hv)
    simp only [add_sub_cancel_left, map_neg, neg_nonpos] at h₁ h₂
    linarith
  obtain ⟨νf, νg, hνf, hνg, rfl⟩ := Submodule.exists_add_eq_of_forall_mem_inf hβW
  exact ⟨α₁ + νf, hFsub α₁ hα₁ νf hνf, α₂ + νg, hGsub α₂ hα₂ νg hνg,
    (add_add_add_comm _ _ _ _).trans (add_comm _ _)⟩

end Normed

section InnerProduct

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The sum rule under the relative-interior qualification.** Let `f g : E → EReal` have convex
real epigraphs on a finite-dimensional real inner product space. If the relative interiors of
their effective domains meet, then at every `x` the subdifferential of `f + g` for the inner
product is the sum of the subdifferentials of `f` and `g`. -/
theorem subdifferential_add_of_intrinsicInterior {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hri : (intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ {x | g x ≠ ⊤}).Nonempty)
    (x : E) :
    subdifferential (innerₗ E) (f + g) x =
      subdifferential (innerₗ E) f x + subdifferential (innerₗ E) g x := by
  have h := subdifferential_topDualPairing_add_of_intrinsicInterior hf hg hri x
  rw [subdifferential_topDualPairing_flip_eq_image_toDual,
    subdifferential_topDualPairing_flip_eq_image_toDual,
    subdifferential_topDualPairing_flip_eq_image_toDual, ← image_add] at h
  exact (toDual ℝ E).injective.image_injective h

end InnerProduct

end TauCeti
