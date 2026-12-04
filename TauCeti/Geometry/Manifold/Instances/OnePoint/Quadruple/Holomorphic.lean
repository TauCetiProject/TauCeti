/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.PSLAction
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Quadruple.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Triple.Normalization
import TauCeti.Topology.Constructions.Pi

/-!
# The cross ratio of four moving points of the Riemann sphere is holomorphic

If four pairwise distinct points of the Riemann sphere `OnePoint ℂ` depend `C^n`, for instance
holomorphically, on a parameter in a complex manifold, then so does their cross ratio
`OnePoint.crossRatio`, as a map into the Riemann sphere (`OnePoint.contMDiffAt_crossRatio`,
`OnePoint.contMDiff_crossRatio`). In particular the cross ratio is holomorphic on the open subset
of `(OnePoint ℂ)⁴` of ordered quadruples of distinct points (`OnePoint.contMDiffOn_crossRatio`).
This is the holomorphic version of the cross-ratio coordinate on the moduli space `M(0, 4)` of
four ordered distinct points (`OnePoint.crossRatioHomeomorph`), the coordinate in which families
of four-pointed spheres are compared.

Only distinctness at the base parameter is assumed: four points that are distinct at `x₀` and
continuous there stay distinct nearby. The cross ratio is the image of the fourth point under the
inverse of the Möbius transformation `g` carrying `0`, `1`, `∞` to the first three points
(`OnePoint.crossRatio_eq_fst_distinctQuadruplesHomeomorph_inv_smul`). That transformation depends
`C^n` on the three points as a map into the complex Lie group `PSL(2, ℂ)`
(`OnePoint.contMDiffAt_pslHomeomorphDistinctTriples_symm`), inversion is analytic on `PSL(2, ℂ)`,
and the Möbius action is jointly analytic (`OnePoint.instContMDiffSMulPSL`).

## Main results

* `OnePoint.contMDiffAt_crossRatio`: the cross ratio of four points depending `C^n` on a parameter
  at `x₀`, and distinct there, is `C^n` at `x₀`.
* `OnePoint.contMDiff_crossRatio`: the global version.
* `OnePoint.contMDiffOn_crossRatio`: the cross ratio is holomorphic on the ordered quadruples of
  distinct points of the Riemann sphere.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix D.1 (the cross ratio coordinate on the moduli space
  of four marked points on the sphere).
-/

public section

open Filter Function Topology
open scoped ContDiff Manifold MatrixGroups

namespace OnePoint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The cross ratio of four points that depend `C^n` on a parameter and are distinct everywhere is
`C^n` at each parameter. -/
private theorem contMDiffAt_crossRatio_of_forall {p : M → Fin 4 → OnePoint ℂ}
    (hp : ∀ x, Injective (p x)) {x₀ : M} (hpx : ∀ i, ContMDiffAt I 𝓘(ℂ) n (fun x ↦ p x i) x₀) :
    ContMDiffAt I 𝓘(ℂ) n (fun x ↦ crossRatio (p x 0) (p x 1) (p x 2) (p x 3)) x₀ := by
  simp_rw [fun x ↦ crossRatio_eq_fst_distinctQuadruplesHomeomorph_inv_smul
    (⟨p x, mem_distinctQuadruples.2 (hp x)⟩ : distinctQuadruples ℂ),
    fst_distinctQuadruplesHomeomorph]
  have hg := contMDiffAt_pslHomeomorphDistinctTriples_symm
    (p := fun x ↦ (firstTriple (⟨p x, mem_distinctQuadruples.2 (hp x)⟩ : distinctQuadruples ℂ) :
      Fin 3 → OnePoint ℂ))
    (fun x ↦ (firstTriple _).property) (fun i ↦ by simpa using hpx (Fin.castSucc i))
    (zeroOneInftyDistinctTriples ℂ)
  have hinv : ContMDiff 𝓘(ℂ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
      𝓘(ℂ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) n fun g : PSL(2, ℂ) ↦ g⁻¹ :=
    (contMDiff_inv _ ω).of_le le_top
  exact (hinv.contMDiffAt.comp x₀ hg).smul (hpx 3)

/-- **The cross ratio of four moving points of the Riemann sphere is holomorphic.** If four points
of the Riemann sphere depend `C^n` on a parameter in a complex manifold at `x₀`, and are pairwise
distinct at `x₀`, then their cross ratio is `C^n` at `x₀`; for `n = ω` it is holomorphic at
`x₀`. -/
theorem contMDiffAt_crossRatio {p : M → Fin 4 → OnePoint ℂ} {x₀ : M} (hp : Injective (p x₀))
    (hpx : ∀ i, ContMDiffAt I 𝓘(ℂ) n (fun x ↦ p x i) x₀) :
    ContMDiffAt I 𝓘(ℂ) n (fun x ↦ crossRatio (p x 0) (p x 1) (p x 2) (p x 3)) x₀ := by
  -- Near `x₀` the points stay distinct, so `p` agrees there with a family `q` distinct everywhere.
  have hev : ∀ᶠ x in 𝓝 x₀, Injective (p x) :=
    (continuousAt_pi.2 fun i ↦ (hpx i).continuousAt).preimage_mem_nhds
      (TauCeti.isOpen_setOf_injective.mem_nhds hp)
  obtain ⟨q, hq, hpq⟩ : ∃ q : M → Fin 4 → OnePoint ℂ, (∀ x, Injective (q x)) ∧ q =ᶠ[𝓝 x₀] p := by
    classical
    refine ⟨fun x ↦ if Injective (p x) then p x else p x₀, fun x ↦ ?_, hev.mono fun x hx ↦ ?_⟩
    · by_cases hx : Injective (p x) <;> simp [hx, hp]
    · simp [hx]
  have hqx (i : Fin 4) : ContMDiffAt I 𝓘(ℂ) n (fun x ↦ q x i) x₀ :=
    (hpx i).congr_of_eventuallyEq (hpq.mono fun x hx ↦ congrFun hx i)
  exact (contMDiffAt_crossRatio_of_forall hq hqx).congr_of_eventuallyEq
    (hpq.mono fun x hx ↦ by simp only [hx])

/-- **The cross ratio of four moving points of the Riemann sphere is holomorphic.** If four
pairwise distinct points of the Riemann sphere depend `C^n` on a parameter in a complex manifold,
then so does their cross ratio; for `n = ω` it is holomorphic. -/
theorem contMDiff_crossRatio {p : M → Fin 4 → OnePoint ℂ} (hp : ∀ x, Injective (p x))
    (hpx : ∀ i, ContMDiff I 𝓘(ℂ) n fun x ↦ p x i) :
    ContMDiff I 𝓘(ℂ) n fun x ↦ crossRatio (p x 0) (p x 1) (p x 2) (p x 3) :=
  fun x₀ ↦ contMDiffAt_crossRatio (hp x₀) fun i ↦ hpx i x₀

/-- **The cross ratio is holomorphic on the ordered quadruples of distinct points of the Riemann
sphere**, the open subset of the product manifold `(OnePoint ℂ)⁴` on which the points are
distinct. -/
theorem contMDiffOn_crossRatio :
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin 4 ↦ 𝓘(ℂ)) 𝓘(ℂ) ω
      (fun p : Fin 4 → OnePoint ℂ ↦ crossRatio (p 0) (p 1) (p 2) (p 3)) {p | Injective p} :=
  fun _ hp ↦ (contMDiffAt_crossRatio hp fun _ ↦
    contMDiffAt_apply (Mi := fun _ : Fin 4 ↦ OnePoint ℂ) (Ii := fun _ ↦ 𝓘(ℂ))).contMDiffWithinAt
end OnePoint
