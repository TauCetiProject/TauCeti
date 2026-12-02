/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.HomologyAction
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.Prod

/-!
# Diffeomorphisms preserving a product form

On a product `M × N` of manifolds carrying two-forms `σ` and `τ`, this file describes the
diffeomorphisms preserving the product form `pr₁*σ + pr₂*τ` (`TauCeti.SmoothTwoForm.prod`).

* **Product maps.** The determination of the factors of a product form by the form
  (`TauCeti.SmoothTwoForm.prod_inj`, for nonempty factors) shows that a product `f × g` of
  diffeomorphisms preserves `pr₁*σ + pr₂*τ` exactly when `f` preserves `σ` and `g` preserves `τ`
  (`TauCeti.SmoothTwoForm.prodCongr_mem_diffeomorphStabilizer_prod_iff`): pulling back along
  `f × g` gives the product form of the pullbacks.
* **The factor swap.** Exchanging the factors pulls `pr₁*τ + pr₂*σ` on `N × M` back to
  `pr₁*σ + pr₂*τ` on `M × N` (`TauCeti.SmoothTwoForm.mpullback_prodComm_prod`). So on `M × M` the
  swap `(x, y) ↦ (y, x)` preserves `pr₁*σ + pr₂*σ`
  (`TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`): when both factors carry
  the same area form (e.g. `a • ω_FS` on each sphere of `S² × S²`), the swap is a
  symplectomorphism exchanging the two rulings.
* **The homologically trivial part.** For a compact connected oriented manifold `M` of
  positive dimension `n`, the swap acts nontrivially on `Hₙ(M × M; ℤ)`, so the diffeomorphisms
  preserving `pr₁*σ + pr₂*σ` and acting trivially on `Hₙ(M × M; ℤ)` form a proper subgroup of
  all diffeomorphisms preserving it
  (`HomologicalOrientation.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self`).
  For an equal-area form on `S² × S²` this is the proper inclusion of Gromov's group `G₀` in the
  symplectomorphism group.

## Main results

* `TauCeti.SmoothTwoForm.prodCongr_mem_diffeomorphStabilizer_prod_iff`: a product of
  diffeomorphisms preserves the product form exactly when each factor preserves its form.
* `TauCeti.SmoothTwoForm.mpullback_prodComm_prod`,
  `TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`: the factor swap exchanges
  the two factors of a product form, and preserves the product of a form with itself.
* `HomologicalOrientation.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self`: the
  diffeomorphisms preserving `pr₁*σ + pr₂*σ` and acting trivially on `Hₙ(M × M; ℤ)` form a proper
  subgroup of the stabilizer.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52** (2012), §9.5 (the symplectomorphisms of `S² × S²`).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §2.4 (the symplectomorphism group of `S² × S²`).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **Product maps preserving a product form.** On a product of nonempty manifolds, the product
`f × g` of diffeomorphisms preserves `pr₁*σ + pr₂*τ` exactly when `f` preserves `σ` and `g`
preserves `τ`. -/
theorem prodCongr_mem_diffeomorphStabilizer_prod_iff [Nonempty M] [Nonempty N]
    {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N} {f : M ≃ₘ⟮I, I⟯ M} {g : N ≃ₘ⟮J, J⟯ N} :
    f.prodCongr g ∈ SmoothForm.diffeomorphStabilizer (prod σ τ) ↔
      f ∈ SmoothForm.diffeomorphStabilizer σ ∧ g ∈ SmoothForm.diffeomorphStabilizer τ := by
  -- Pulling back along `f × g` gives the product form of the pullbacks.
  have h : SmoothForm.mpullback (f.prodCongr g) (f.prodCongr g).contMDiff (prod σ τ) =
      prod (SmoothForm.mpullback f f.contMDiff σ) (SmoothForm.mpullback g g.contMDiff τ) :=
    mpullback_prodMap_prod f.contMDiff g.contMDiff σ τ
  rw [SmoothForm.mem_diffeomorphStabilizer, h, prod_inj, SmoothForm.mem_diffeomorphStabilizer,
    SmoothForm.mem_diffeomorphStabilizer]

/-- **Exchanging the factors of a product form.** The swap `M × N → N × M` pulls the product form
`pr₁*τ + pr₂*σ` on `N × M` back to the product form `pr₁*σ + pr₂*τ` on `M × N`. -/
theorem mpullback_prodComm_prod (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    SmoothForm.mpullback (Diffeomorph.prodComm I J M N ∞)
        (Diffeomorph.prodComm I J M N ∞).contMDiff (prod τ σ) =
      prod σ τ := by
  simp only [prod_def, map_add, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
    Diffeomorph.coe_prodComm, Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  exact add_comm _ _

/-- **The factor swap preserves the square of a form.** On `M × M`, the swap `(x, y) ↦ (y, x)`
preserves the product form `pr₁*σ + pr₂*σ`. -/
theorem prodComm_mem_diffeomorphStabilizer_prod_self (σ : SmoothTwoForm I M) :
    Diffeomorph.prodComm I I M M ∞ ∈ SmoothForm.diffeomorphStabilizer (prod σ σ) :=
  SmoothForm.mem_diffeomorphStabilizer.mpr (mpullback_prodComm_prod σ σ)

end TauCeti.SmoothTwoForm

namespace TauCeti.HomologicalOrientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [ConnectedSpace M] {n : ℕ}

/-- **The homologically trivial stabilizer of `pr₁*σ + pr₂*σ` is a proper subgroup.** For a
compact connected oriented manifold `M` of positive dimension `n` and every two-form `σ` on `M`,
the diffeomorphisms preserving `pr₁*σ + pr₂*σ` and acting trivially on `Hₙ(M × M; ℤ)` form a proper
subgroup of all diffeomorphisms preserving `pr₁*σ + pr₂*σ`: the factor swap preserves the form but
acts nontrivially on homology. For an equal-area form on `S² × S²` and `n = 2`, this says that
Gromov's group `G₀` is a proper subgroup of the symplectomorphism group. -/
theorem homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self
    (o : HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n) (hn0 : n ≠ 0)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    (σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) n <
      SmoothForm.diffeomorphStabilizer (σ.prod σ) :=
  IsConcreteLE.lt_iff_le_and_exists.2
    ⟨SmoothForm.homologicallyTrivialStabilizer_le_diffeomorphStabilizer, _,
      SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self σ,
      o.prodComm_notMem_homologicallyTrivialStabilizer hn hn0 _⟩

end TauCeti.HomologicalOrientation
