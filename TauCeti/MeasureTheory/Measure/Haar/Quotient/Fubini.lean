/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
-- Proof-only: exchange of two integrals of a continuous function.
import Mathlib.MeasureTheory.Integral.Prod
-- Proof-only: uniqueness of Haar measures on a compact group.
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Change of variables and Fubini for means over compact quotients

Let `H` be a normal subgroup of a topological group `G` with compact quotient. The mean
`Subgroup.quotientMean` over `G ⧸ H` of a function on `G` invariant under `H` behaves like an
integral over the compact group `G ⧸ H`. This file treats means over two quotients: they can be
exchanged, they can be computed after a continuous surjective homomorphism, and the mean over a
product is an iterated mean. All results have additive versions, which compute for instance the
mean of a periodic function of an adelic matrix block by block.

## Main results

* `Subgroup.quotientMean_comp_mul_right`: the mean of `x ↦ F (x a)` is the mean of `F`.
* `Subgroup.quotientMean_quotientMean_swap`: two means of a continuous function of two variables
  can be taken in either order.
* `Subgroup.quotientMean_comp_of_surjective`: for a continuous surjective homomorphism `π` with
  `π(H) ⊆ H₁`, the mean of `F ∘ π` over `G ⧸ H` is the mean of `F` over `G₁ ⧸ H₁`.
* `Subgroup.compactSpace_quotient_prod`: `(G₁ × G₂) ⧸ (H₁ × H₂)` is compact.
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

/-- The mean over `G ⧸ H` of a function with values in a space that is not complete is `0`, since
the Bochner integral is `0` there. -/
@[to_additive /-- The mean over `G ⧸ H` of a function with values in a space that is not complete
is `0`, since the Bochner integral is `0` there. -/]
theorem quotientMean_of_not_completeSpace (hE : ¬CompleteSpace E) (F : G → E) :
    H.quotientMean F = 0 := by
  simp [quotientMean_def, integral_eq_setToFun, setToFun, hE]

/-- **Right translation invariance of the mean.** For `F` invariant under right multiplication by
`H`, the mean over `G ⧸ H` of `x ↦ F (x * a)` is the mean of `F`. -/
@[to_additive /-- **Right translation invariance of the mean.** For `F` invariant under addition of
elements of `H`, the mean over `G ⧸ H` of `x ↦ F (x + a)` is the mean of `F`. -/]
theorem quotientMean_comp_mul_right {F : G → E} (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) (a : G) :
    H.quotientMean (fun x ↦ F (x * a)) = H.quotientMean F := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hF' (x h : G) (hh : h ∈ H) : F (x * h * a) = F (x * a) := by
    rw [← hF (x * a) (a⁻¹ * h * a) (by simpa using ‹H.Normal›.conj_mem h hh a⁻¹)]
    congr 1
    simp only [mul_assoc, mul_inv_cancel_left]
  -- the right translates of the Haar probability measure are Haar probability measures
  have hmap : (haarMeasure ⊤ : Measure (G ⧸ H)).map (· * (a : G ⧸ H)) = haarMeasure ⊤ :=
    isHaarMeasure_eq_of_isProbabilityMeasure _ _
  rw [quotientMean_eq_integral_lift H (haarMeasure ⊤) hF',
    quotientMean_eq_integral_lift H (haarMeasure ⊤) hF]
  conv_rhs => rw [← hmap, (measurableEmbedding_mulRight (a : G ⧸ H)).integral_map]
  congr with q
  induction q using QuotientGroup.induction_on with | H x => ?_
  rw [QuotientGroup.liftPeriodic_mk, ← QuotientGroup.mk_mul, QuotientGroup.liftPeriodic_mk]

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
surjective homomorphism with `π(H) ⊆ H₁`. For a continuous function `F` on `G₁` invariant under
right multiplication by `H₁`, the mean over `G ⧸ H` of `F ∘ π` is the mean over `G₁ ⧸ H₁` of
`F`. -/
@[to_additive /-- **Change of variables for the mean over a compact quotient.** Let `π : G → G₁` be
a continuous surjective homomorphism with `π(H) ⊆ H₁`. For a continuous function `F` on `G₁`
invariant under addition of elements of `H₁`, the mean over `G ⧸ H` of `F ∘ π` is the mean over
`G₁ ⧸ H₁` of `F`. -/]
theorem quotientMean_comp_of_surjective {π : G →* G₁} (hπ : Continuous π)
    (hsurj : Function.Surjective π) (hH : H ≤ H₁.comap π) {F : G₁ → E}
    (hF : ∀ x, ∀ h ∈ H₁, F (x * h) = F x) (hc : Continuous F) :
    H.quotientMean (fun x ↦ F (π x)) = H₁.quotientMean F := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [quotientMean_of_not_completeSpace _ hE]
  have hFπ (a : G₁) (x h : G) (hh : h ∈ H) : F (a * π (x * h)) = F (a * π x) := by
    rw [map_mul, ← mul_assoc, hF _ _ (hH hh)]
  -- the mean of `F ∘ π` is that of its translates; average over the translations
  have h (a : G₁) : H.quotientMean (fun x ↦ F (a * π x)) = H.quotientMean fun x ↦ F (π x) := by
    obtain ⟨g, rfl⟩ := hsurj a
    simpa only [map_mul] using H.quotientMean_comp_mul_left
      (F := fun x ↦ F (π x)) (fun x k hk ↦ by simpa using hFπ 1 x k hk) g
  calc H.quotientMean (fun x ↦ F (π x))
      = H₁.quotientMean fun a ↦ H.quotientMean fun x ↦ F (a * π x) := by
        simp only [h, quotientMean_const]
    _ = H.quotientMean fun x ↦ H₁.quotientMean fun a ↦ F (a * π x) :=
        quotientMean_quotientMean_swap H₁ H (fun a x k hk ↦ by
          rw [mul_assoc, ← hF (a * π x) ((π x)⁻¹ * k * π x)
            (by simpa using ‹H₁.Normal›.conj_mem k hk (π x)⁻¹)]
          simp only [mul_assoc, mul_inv_cancel_left]) hFπ (by fun_prop)
    _ = H₁.quotientMean F := by
        simp only [H₁.quotientMean_comp_mul_right hF, quotientMean_const]

/-- The quotient of a product by a product of subgroups with compact quotients is compact. -/
@[to_additive compactSpace_quotient_prod /-- The quotient of a product by a product of additive
subgroups with compact quotients is compact. -/]
instance compactSpace_quotient_prod : CompactSpace ((G₁ × G₂) ⧸ H₁.prod H₂) := by
  -- it is the continuous image of the product of the quotients
  refine (QuotientGroup.prodMulEquiv H₁ H₂).symm.surjective.compactSpace <|
    (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk)
      |>.continuous_comp_iff.1 <| QuotientGroup.continuous_mk.congr fun ⟨x, y⟩ ↦ ?_
  rw [Function.comp_apply, MulEquiv.eq_symm_apply, QuotientGroup.prodMulEquiv_apply]
  simp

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
        quotientMean_quotientMean_swap H₂ (H₁.prod H₂) (fun y z k hk ↦ by
          rw [mul_assoc, ← hF₂ z.1 (y * z.2) (z.2⁻¹ * k * z.2)
            (by simpa using ‹H₂.Normal›.conj_mem k hk z.2⁻¹)]
          simp only [mul_assoc, mul_inv_cancel_left]) (fun y z k hk ↦ by
          rw [Prod.fst_mul, Prod.snd_mul, ← mul_assoc]
          exact hF (z.1, y * z.2) k hk) (by fun_prop)
    _ = (H₁.prod H₂).quotientMean fun z ↦ H₂.quotientMean fun y ↦ F (z.1, y) := by simp only [h₂]
    _ = H₁.quotientMean fun x ↦ H₂.quotientMean fun y ↦ F (x, y) :=
        quotientMean_comp_of_surjective (H₁.prod H₂) H₁ (π := MonoidHom.fst G₁ G₂) continuous_fst
          Prod.fst_surjective (fun _ h ↦ h.1) (fun x h hh ↦ by simp only [hF₁ _ x h hh]) hcont

end Subgroup
