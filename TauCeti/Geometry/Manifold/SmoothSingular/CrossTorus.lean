/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.CrossLoop
public import TauCeti.Geometry.Manifold.SmoothSingular.Torus
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Periods on products with a torus

Let `T = ℝ / pℤ × ℝ / qℤ` be a torus, with its class `[T] = [ℝ / pℤ] × [ℝ / qℤ]` and its closed area
form `ds ∧ dt` (`AddCircle.wedgeTimeForm`). For a closed `n`-form `α` on a manifold `M` and
`y ∈ Hₙ(M; ℤ)`, this file computes the period of the product form on the cross product:

`⟨[pr₁^* α ∧ pr₂^* (ds ∧ dt)], y × [T]⟩ = ⟨[α], y⟩ p q`

(`TauCeti.closedFormHomologyPeriod_wedge_wedgeTimeForm_singularHomologyCrossBilinear`).

By associativity of the homology cross product
(`TopCat.singularHomologyMap_prodAssoc_singularHomologyCrossBilinear`) and of the wedge product,
this is the period of `(α ∧ ds) ∧ dt` on `(y × [ℝ / pℤ]) × [ℝ / qℤ]`, which is computed one circle
at a time (`AddCircle.`
`closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_fundamentalClass`).

## References

* A. Hatcher, *Algebraic Topology*, Section 3.B (the homology cross product).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18 (the de Rham homomorphism).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
/-- The reassociation `(M × ℝ/p) × ℝ/q → M × (ℝ/p × ℝ/q)` is smooth. -/
private theorem contMDiff_prodAssoc (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    ContMDiff ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod (𝓘(ℝ).prod 𝓘(ℝ))) ∞
      (Homeomorph.prodAssoc M (AddCircle p) (AddCircle q)) :=
  (contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Reassociating `pr₁^* α ∧ pr₂^* (pr₁^* β ∧ pr₂^* γ)` gives
`pr₁^* (pr₁^* α ∧ pr₂^* β) ∧ pr₂^* γ`. -/
private theorem mpullback_prodAssoc_wedge {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
    {n : ℕ} (α : SmoothForm I M ℝ n) (β : SmoothForm 𝓘(ℝ) (AddCircle p) ℝ 1)
    (γ : SmoothForm 𝓘(ℝ) (AddCircle q) ℝ 1) :
    SmoothForm.mpullback _ (contMDiff_prodAssoc (I := I) (M := M) p q)
        (SmoothForm.wedge (l := 1 + 1) (SmoothForm.mpullback Prod.fst contMDiff_fst α)
          (SmoothForm.mpullback Prod.snd contMDiff_snd
            (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst β)
              (SmoothForm.mpullback Prod.snd contMDiff_snd γ)))) =
      (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst
          (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst α)
            (SmoothForm.mpullback Prod.snd contMDiff_snd β)))
        (SmoothForm.mpullback Prod.snd contMDiff_snd γ) :
        SmoothForm ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((M × AddCircle p) × AddCircle q) ℝ (n + 1 + 1)) := by
  simp only [SmoothForm.mpullback_wedge, SmoothForm.mpullback_mpullback]
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  -- The degrees `n + 1 + 1` and `n + (1 + 1)` are definitionally equal, so the reindexing in the
  -- associativity law is the identity.
  exact (SmoothForm.wedge_assoc_apply (k := n) (l := 1) (m := 1) _ _ _ x v).symm

/-- **The period of a product form on the product with a torus.** For a closed `n`-form `α` on `M`,
a class `y ∈ Hₙ(M; ℤ)` and the torus `T = ℝ / pℤ × ℝ / qℤ` with its area form `ds ∧ dt`, the period
of `pr₁^* α ∧ pr₂^* (ds ∧ dt)` on `y × [T]` is the period of `α` on `y` times the area `p q`. -/
theorem closedFormHomologyPeriod_wedge_wedgeTimeForm_singularHomologyCrossBilinear
    (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] {n : ℕ} (α : closedForms I M n)
    (y : ((singularChains ℤ).obj (TopCat.of M)).homology n) :
    closedFormHomologyPeriod
        ⟨_, SmoothForm.wedge_mpullback_fst_snd_mem_closedForms
          (SmoothForm.mem_closedForms_iff_isClosed.1 α.property)
          (SmoothForm.mem_closedForms_iff_isClosed.1 (AddCircle.wedgeTimeForm p q).property)⟩
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M)
          (TopCat.of (AddCircle p × AddCircle q)) n 2 (n + 2) rfl y
          (addCircleProdFundamentalClass p q)) =
      closedFormHomologyPeriod α y * (p * q) := by
  rw [addCircleProdFundamentalClass_def,
    ← TopCat.singularHomologyMap_prodAssoc_singularHomologyCrossBilinear ℤ (p := n)
      (pq := n + 1) (qr := 2) (n := n + 2) rfl rfl rfl rfl,
    ← closedFormHomologyPeriod_mpullback (contMDiff_prodAssoc p q)]
  have h₁ := AddCircle.closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_fundamentalClass
    p α ⟨AddCircle.timeForm p, SmoothForm.mem_closedForms_iff_isClosed.2
      (AddCircle.isClosed_timeForm p)⟩ y
  have h₂ := AddCircle.closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_fundamentalClass
    q ⟨_, SmoothForm.wedge_mpullback_fst_snd_mem_closedForms
          (SmoothForm.mem_closedForms_iff_isClosed.1 α.property) (AddCircle.isClosed_timeForm p)⟩
    ⟨AddCircle.timeForm q, SmoothForm.mem_closedForms_iff_isClosed.2
      (AddCircle.isClosed_timeForm q)⟩
    (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of (AddCircle p)) n 1 (n + 1) rfl
      y (AddCircle.fundamentalClass p))
  rw [h₁, AddCircle.integralTopForm_timeForm, AddCircle.integralTopForm_timeForm, mul_assoc] at h₂
  refine Eq.trans (congrArg (fun φ ↦ closedFormHomologyPeriod φ _) (Subtype.ext ?_)) h₂
  rw [closedForms.coe_mpullback]
  simp only [AddCircle.coe_wedgeTimeForm]
  exact mpullback_prodAssoc_wedge α.val _ _

end TauCeti
