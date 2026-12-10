/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.BoxNorm

/-!
# Permuting the coordinates of a box

Permuting the coordinates, their measures, and the vertex labels together preserves the mixed
box inner product. In particular it preserves the box norm. This lets an argument that splits
off the first coordinate be applied to any coordinate, as in the repeated Cauchy–Schwarz proof
of the Gowers–Cauchy–Schwarz inequality.

The statements allow dependent coordinate spaces and arbitrary σ-finite measures. They also
cover non-integrable functions, since the coordinate change is a measurable equivalence.

## References

* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B, Lemma B.2.
-/

public section

open MeasureTheory Finset TauCeti.DiscreteCube

namespace TauCeti.MeasureTheory

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

/-- Relabelling coordinates, measures and vertices together preserves the box inner product.
The function `F` is on the product with permuted coordinates; its pullback to the original
product sends `x` to `fun i ↦ x (σ i)` and a vertex `ω` to `ω ∘ σ`. -/
theorem boxInner_perm (σ : Equiv.Perm (Fin k))
    (F : (Fin k → Bool) → (∀ i, X (σ i)) → ℂ) :
    boxInner μ (fun ω x ↦ F (ω ∘ σ) (fun i ↦ x (σ i))) =
      boxInner (fun i ↦ μ (σ i)) F := by
  let e := (MeasurableEquiv.piCongrLeft X σ).symm
  have he := (measurePreserving_piCongrLeft μ σ).symm
  have he_apply (x : ∀ i, X i) : e x = fun i ↦ x (σ i) := by
    ext i
    -- The measurable equivalence has the same underlying equivalence as `Equiv.piCongrLeft`.
    exact Equiv.piCongrLeft_symm_apply X σ x i
  have hprod (x₀ x₁ : ∀ i, X i) :
      (∏ ω, conjPow ω (F (ω ∘ σ) (fun i ↦ select ω x₀ x₁ (σ i)))) =
        ∏ ω, conjPow ω (F ω (select ω (e x₀) (e x₁))) := by
    let c := (Equiv.piCongrLeft (fun _ : Fin k ↦ Bool) σ).symm
    have hc (ω : Fin k → Bool) : c ω = ω ∘ σ := by
      ext i
      exact Equiv.piCongrLeft_symm_apply (fun _ ↦ Bool) σ ω i
    calc
      _ = ∏ ω, conjPow (c ω) (F (c ω) (select (c ω) (e x₀) (e x₁))) := by
        apply Finset.prod_congr rfl
        intro ω _
        simp only [hc, conjPow_comp_equiv, he_apply, select_comp]
      _ = _ := c.prod_comp (fun ω ↦ conjPow ω (F ω (select ω (e x₀) (e x₁))))
  simp only [boxInner_def, hprod]
  exact (he.prod he).integral_comp (e.prodCongr e).measurableEmbedding
    (fun x ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))

/-- Permuting the coordinate spaces and their measures preserves the box norm. No
integrability or positive-dimension hypothesis is needed. -/
theorem boxNorm_perm (σ : Equiv.Perm (Fin k)) (F : (∀ i, X (σ i)) → ℂ) :
    boxNorm μ (fun x ↦ F (fun i ↦ x (σ i))) = boxNorm (fun i ↦ μ (σ i)) F := by
  simp only [boxNorm_def, boxInner_perm μ σ (fun _ ↦ F)]

end TauCeti.MeasureTheory
