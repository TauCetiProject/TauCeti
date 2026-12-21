/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
-- Proof-only: exchange of two integrals of a continuous function.
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Change of variables and Fubini for means over compact quotients

Let `H` be a normal subgroup of a topological group `G` with compact quotient. The mean
`Subgroup.quotientMean` over `G ⧸ H` of a function on `G` invariant under `H` behaves like an
integral over the compact group `G ⧸ H`. This file treats means over two quotients: they can be
exchanged, they can be computed after a continuous homomorphism that is surjective on the quotients,
and the mean over a product is an iterated mean. All results have additive versions, which compute
for instance the mean of a periodic function of an adelic matrix block by block.

## Main results

* `Subgroup.quotientMean_quotientMean_swap`: two means of a continuous function of two variables
  can be taken in either order.
* `Subgroup.quotientMean_comp_of_surjective`: for a continuous homomorphism `π` with `π(H) ⊆ H₁`
  that is surjective on the quotients, the mean of `F ∘ π` over `G ⧸ H` is the mean of `F` over
  `G₁ ⧸ H₁`.
* `Subgroup.quotientMean_prod`: the mean over `(G₁ × G₂) ⧸ (H₁ × H₂)` is the iterated mean.

## Provenance

The change of variables and the iterated mean are `New.quotMean_comp` and `New.quotMean_quotMean`
in `src/Lib/Adelic/QuotientMeasure/Basic.lean` of leanprover-community/riemann-hypothesis at
revision `bc0e48a9c6` (Apache 2.0), which descends from grh-lean
(https://github.com/lsernau/grh-lean). There the groups are abelian, the functions are complex
valued and one factor is second countable; the proofs here, by averaging over translations, need
none of this.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace Subgroup

variable {G G₁ G₂ E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  (H : Subgroup G) [H.Normal] [CompactSpace (G ⧸ H)]
  (H₁ : Subgroup G₁) [H₁.Normal] [CompactSpace (G₁ ⧸ H₁)]
  (H₂ : Subgroup G₂) [H₂.Normal] [CompactSpace (G₂ ⧸ H₂)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Exchange of two means.** For a continuous function `F` on `G₁ × G₂` invariant under right
multiplication by `H₁` in the first and by `H₂` in the second variable, the means over `G₁ ⧸ H₁`
and `G₂ ⧸ H₂` can be taken in either order. -/
@[to_additive /-- **Exchange of two means.** For a continuous function `F` on `G₁ × G₂` invariant
under addition of elements of `H₁` in the first and of `H₂` in the second variable, the means over
`G₁ ⧸ H₁` and `G₂ ⧸ H₂` can be taken in either order. -/]
theorem quotientMean_quotientMean_swap {F : G₁ → G₂ → E}
    (hF₁ : ∀ x y, ∀ h ∈ H₁, F (x * h) y = F x y) (hF₂ : ∀ x y, ∀ h ∈ H₂, F x (y * h) = F x y)
    (hc : Continuous (Function.uncurry F)) :
    H₁.quotientMean (fun x ↦ H₂.quotientMean (F x)) =
      H₂.quotientMean fun y ↦ H₁.quotientMean fun x ↦ F x y := by
  let : MeasurableSpace (G₁ ⧸ H₁) := borel _
  have : BorelSpace (G₁ ⧸ H₁) := ⟨rfl⟩
  let : MeasurableSpace (G₂ ⧸ H₂) := borel _
  have : BorelSpace (G₂ ⧸ H₂) := ⟨rfl⟩
  simp only [quotientMean_eq_integral_out H₁ (haarMeasure ⊤),
    quotientMean_eq_integral_out H₂ (haarMeasure ⊤)]
  refine integral_integral_swap_of_hasCompactSupport
    (f := fun (p : G₁ ⧸ H₁) (q : G₂ ⧸ H₂) ↦ F p.out q.out) ?_ (.of_compactSpace _)
  rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap
    QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  refine hc.congr fun ⟨x, y⟩ ↦ ?_
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H₁ x
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H₂ y
  simp only [Function.comp_apply, Prod.map_apply, Function.uncurry_apply_pair, hh, hk,
    hF₁ _ _ h h.property, hF₂ _ _ k k.property]

/-- **Change of variables for the mean over a compact quotient.** Let `π : G → G₁` be a continuous
homomorphism with `π(H) ⊆ H₁` whose induced map `G ⧸ H → G₁ ⧸ H₁` is surjective. For a continuous
function `F` on `G₁` invariant under right multiplication by `H₁`, the mean over `G ⧸ H` of `F ∘ π`
is the mean over `G₁ ⧸ H₁` of `F`. -/
@[to_additive /-- **Change of variables for the mean over a compact quotient.** Let `π : G → G₁` be
a continuous homomorphism with `π(H) ⊆ H₁` whose induced map `G ⧸ H → G₁ ⧸ H₁` is surjective. For a
continuous function `F` on `G₁` invariant under addition of elements of `H₁`, the mean over `G ⧸ H`
of `F ∘ π` is the mean over `G₁ ⧸ H₁` of `F`. -/]
theorem quotientMean_comp_of_surjective {π : G →* G₁} (hπ : Continuous π)
    (hH : H ≤ H₁.comap π) (hsurj : Function.Surjective (QuotientGroup.map H H₁ π hH)) {F : G₁ → E}
    (hF : ∀ x, ∀ h ∈ H₁, F (x * h) = F x) (hc : Continuous F) :
    H.quotientMean (fun x ↦ F (π x)) = H₁.quotientMean F := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [quotientMean_of_not_completeSpace _ hE]
  have hFπ (a : G₁) (x h : G) (hh : h ∈ H) : F (a * π (x * h)) = F (a * π x) := by
    rw [map_mul, ← mul_assoc, hF _ _ (hH hh)]
  -- the mean of `F ∘ π` is that of its translates; average over the translations
  have h (a : G₁) : H.quotientMean (fun x ↦ F (a * π x)) = H.quotientMean fun x ↦ F (π x) := by
    -- write `a = π g * k` with `k ∈ H₁`; the factor `k` can be moved past `π x` and dropped
    obtain ⟨q, hq⟩ := hsurj a
    induction q using QuotientGroup.induction_on with | H g => ?_
    rw [QuotientGroup.map_mk, QuotientGroup.eq] at hq
    have hk (x : G) : F (a * π x) = F (π g * π x) := by
      simpa only [mul_inv_cancel_left] using
        QuotientGroup.apply_mul_mul_right_of_normal hF (π x) (π g) _ hq
    simpa only [hk, map_mul] using H.quotientMean_comp_mul_left
      (F := fun x ↦ F (π x)) (fun x k hk ↦ by simpa using hFπ 1 x k hk) g
  calc H.quotientMean (fun x ↦ F (π x))
      = H₁.quotientMean fun a ↦ H.quotientMean fun x ↦ F (a * π x) := by
        simp only [h, quotientMean_const]
    _ = H.quotientMean fun x ↦ H₁.quotientMean fun a ↦ F (a * π x) :=
        quotientMean_quotientMean_swap H₁ H
          (fun a x ↦ QuotientGroup.apply_mul_mul_right_of_normal hF (π x) a) hFπ (by fun_prop)
    _ = H₁.quotientMean F := by
        simp only [H₁.quotientMean_comp_mul_right hF, quotientMean_const]

/-- **Fubini for the mean over a compact quotient.** For a continuous function `F` on `G₁ × G₂`
invariant under right multiplication by `H₁ × H₂`, the mean of `F` over `(G₁ × G₂) ⧸ (H₁ × H₂)` is
the iterated mean, over `G₂ ⧸ H₂` and then over `G₁ ⧸ H₁`. -/
@[to_additive quotientMean_prod /-- **Fubini for the mean over a compact quotient.** For a
continuous function `F` on `G₁ × G₂` invariant under addition of elements of `H₁ × H₂`, the mean of
`F` over `(G₁ × G₂) ⧸ (H₁ × H₂)` is the iterated mean, over `G₂ ⧸ H₂` and then over `G₁ ⧸ H₁`. -/]
theorem quotientMean_prod {F : G₁ × G₂ → E} (hF : ∀ x, ∀ h ∈ H₁.prod H₂, F (x * h) = F x)
    (hc : Continuous F) :
    (H₁.prod H₂).quotientMean F =
      H₁.quotientMean fun x ↦ H₂.quotientMean fun y ↦ F (x, y) := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [quotientMean_of_not_completeSpace _ hE]
  have hF₁ (y : G₂) (x h : G₁) (hh : h ∈ H₁) : F (x * h, y) = F (x, y) := by
    simpa using hF (x, y) (h, 1) ⟨hh, one_mem _⟩
  have hF₂ (x : G₁) (y h : G₂) (hh : h ∈ H₂) : F (x, y * h) = F (x, y) := by
    simpa using hF (x, y) (1, h) ⟨one_mem _, hh⟩
  -- average over the first variable: the mean over `y` and `z` of `F (z.1, y * z.2)`
  have h₂ (z : G₁ × G₂) :
      H₂.quotientMean (fun y ↦ F (z.1, y * z.2)) = H₂.quotientMean fun y ↦ F (z.1, y) :=
    H₂.quotientMean_comp_mul_right (F := fun y ↦ F (z.1, y)) (hF₂ z.1) z.2
  have hP (y : G₂) : (H₁.prod H₂).quotientMean (fun z ↦ F (z.1, y * z.2)) =
      (H₁.prod H₂).quotientMean F := by
    simpa only [Prod.mul_def, one_mul] using
      (H₁.prod H₂).quotientMean_comp_mul_left hF (1, y)
  have hcont : Continuous fun x ↦ H₂.quotientMean fun y ↦ F (x, y) :=
    H₂.continuous_quotientMean (F := fun x y ↦ F (x, y)) (fun x ↦ hF₂ x) hc
  calc (H₁.prod H₂).quotientMean F
      = H₂.quotientMean fun y ↦ (H₁.prod H₂).quotientMean fun z ↦ F (z.1, y * z.2) := by
        simp only [hP, quotientMean_const]
    _ = (H₁.prod H₂).quotientMean fun z ↦ H₂.quotientMean fun y ↦ F (z.1, y * z.2) :=
        quotientMean_quotientMean_swap H₂ (H₁.prod H₂)
          (fun y z ↦ QuotientGroup.apply_mul_mul_right_of_normal (g := fun y ↦ F (z.1, y))
            (hF₂ z.1) z.2 y)
          (fun y z k hk ↦ by
            rw [Prod.fst_mul, Prod.snd_mul, ← mul_assoc]
            exact hF (z.1, y * z.2) k hk) (by fun_prop)
    _ = (H₁.prod H₂).quotientMean fun z ↦ H₂.quotientMean fun y ↦ F (z.1, y) := by simp only [h₂]
    _ = H₁.quotientMean fun x ↦ H₂.quotientMean fun y ↦ F (x, y) :=
        quotientMean_comp_of_surjective (H₁.prod H₂) H₁ (π := MonoidHom.fst G₁ G₂) continuous_fst
          (fun _ h ↦ h.1) (QuotientGroup.map_surjective_of_surjective _ _ _
            (QuotientGroup.mk_surjective.comp Prod.fst_surjective) _)
          (fun x h hh ↦ by simp only [hF₁ _ x h hh]) hcont

end Subgroup
