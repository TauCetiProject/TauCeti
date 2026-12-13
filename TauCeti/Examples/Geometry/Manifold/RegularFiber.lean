/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberProduct.Manifold
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.Immersion.Curve

/-!
# Examples: regular fibres and transverse fibre products

These examples test the regular-fibre theorem `TauCeti.exists_regularFiber_smoothEmbedding` and
the transverse fibre-product theorem
`TauCeti.exists_isManifold_transverseFiberProduct_isSmoothEmbedding` on explicit maps.

* For the coordinate projection `Prod.fst : E × F → E`, every value is regular, and the tangent
  image of the regular fibre is the coordinate kernel `{0} × F`
  (`TauCeti.RegularFiberExamples.range_mfderiv_coe_regularFiber_fst`). Its model has dimension
  `dim F`, so a construction of dimension `dim (E × F)` would fail the tangent-kernel statement.
* For `(x, y) ↦ x² - y²` the origin is not a regular point
  (`TauCeti.RegularFiberExamples.not_isRegularPoint_sq_sub_sq_zero`), and the level over `0`,
  the two crossing lines `y = x` and `y = -x`, admits no atlas, on any real normed space, for which
  its inclusion into `ℝ × ℝ` is an immersion
  (`TauCeti.RegularFiberExamples.not_isImmersion_coe_sq_sub_sq_eq_zero`). So the regularity
  hypothesis of the regular-fibre theorem cannot be dropped.
* For `f = g = (x ↦ x²) : ℝ → ℝ` the pair `(0, 0)` violates transversality
  (`TauCeti.RegularFiberExamples.not_transverse_sq_sq_zero`), and the fibre product
  `{x² = y²}`, again the two crossing lines, admits no such atlas
  (`TauCeti.RegularFiberExamples.not_isImmersion_coe_sq_eq_sq`). So the transversality hypothesis
  of the fibre-product theorem cannot be dropped.

The obstruction to an immersed structure on the crossing lines is
`TauCeti.RegularFiberExamples.not_isImmersion_coe_of_crossing`. Both lines through the origin are
smooth curves in any such structure, by the smooth lifting property of immersions
(`ContMDiffAt.iff_comp_isImmersionAt`), so their velocities lie in the image of the differential of
the inclusion at the origin
(`Manifold.IsImmersionAt.range_le_range_mfderiv_of_hasMFDerivAt_comp`). That differential is
therefore surjective as well as injective, and the model has dimension two. Invariance of domain
(`Continuous.isOpenEmbedding_of_injective`) then makes the crossing lines open in the plane,
which they are not.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer (2013), Corollary 5.14
  (regular level sets) and Theorem 6.30 (transverse preimages).
-/

public section

open Function Module Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.RegularFiberExamples

section Projection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The tangent image of the regular fibre of the coordinate projection `E × F → E` over `c`,
with its regular-fibre atlas, is the coordinate kernel `{0} × F` at every point. -/
theorem range_mfderiv_coe_regularFiber_fst (c : E) :
    letI := regularFiberChartedSpace le_rfl
      (contDiff_fst (𝕜 := ℝ) (E := E) (F := F) (n := 1)).contMDiff
      BoundarylessManifold.isInteriorPoint (isRegularValue_fst (F := F) c)
    ∀ z : {p : E × F // p.1 = c},
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ (E × F) - finrank ℝ E) → ℝ) 𝓘(ℝ, E × F)
          (Subtype.val : {p : E × F // p.1 = c} → E × F) z).range =
        LinearMap.ker (LinearMap.fst ℝ E F) := by
  intro z
  rw [range_mfderiv_coe_regularFiber le_rfl _ _ _ z, mfderiv_eq_fderiv, fderiv_fst]
  -- The left side is the kernel of `fst` conjugated by `NormedSpace.fromTangentSpace`, a
  -- submodule of the tangent space at `z`; the right side is a submodule of `E × F`. The two
  -- types and their module instances agree only by definition, and the tangent identifications
  -- are the identity on vectors, so rewriting with `ContinuousLinearMap.coe_fst` or
  -- `LinearMap.mem_ker` fails on the type mismatch, and the equality closes by unfolding.
  rfl

/-- The model of the regular fibre of the coordinate projection `E × F → E` has the dimension of
`F`. -/
theorem finrank_sub_finrank_fst : finrank ℝ (E × F) - finrank ℝ E = finrank ℝ F := by
  rw [Module.finrank_prod]
  omega

end Projection

section Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}

/-- **Crossing lines are not an immersed submanifold.** Let a subset of `ℝ × ℝ` contain the
diagonal `y = x` and the antidiagonal `y = -x` but no point `(t, 0)` with `t ≠ 0`. For no atlas
on it, modelled on a real normed space, is its inclusion a `C^n` immersion, `n ≠ 0`, into
`ℝ × ℝ` with its product structure. No compatibility of the charts is assumed. -/
theorem not_isImmersion_coe_of_crossing {P : ℝ × ℝ → Prop} (hdiag : ∀ t, P (t, t))
    (hanti : ∀ t, P (t, -t)) (haxis : ∀ t ≠ 0, ¬ P (t, 0)) [ChartedSpace E {p // P p}]
    (hn : n ≠ 0) :
    ¬ Manifold.IsImmersion 𝓘(ℝ, E) (𝓘(ℝ).prod 𝓘(ℝ)) n (Subtype.val : {p // P p} → ℝ × ℝ) := by
  intro hi
  -- The two lines are curves in the subset, both passing through the origin.
  let γ₁ : ℝ → {p // P p} := fun t ↦ ⟨(t, t), hdiag t⟩
  let γ₂ : ℝ → {p // P p} := fun t ↦ ⟨(t, -t), hanti t⟩
  have hγ₂ : γ₂ 0 = γ₁ 0 := Subtype.ext (by simp [γ₁, γ₂])
  -- Lifting both curves, the differential of the inclusion at the origin `γ₁ 0 = γ₂ 0` hits
  -- their velocities `(1, 1)` and `(1, -1)`.
  obtain ⟨u₁, hu₁⟩ := (hi.isImmersionAt (γ₁ 0)).range_le_range_mfderiv_of_hasMFDerivAt_comp hn
    (γ := γ₁) (by fun_prop) (contMDiff_id.prodMk contMDiff_id).contMDiffAt
    ((hasMFDerivAt_id 0).prodMk (hasMFDerivAt_id 0))
    (LinearMap.mem_range_self _ (1 : ℝ))
  obtain ⟨u₂, hu₂⟩ := (hi.isImmersionAt (γ₂ 0)).range_le_range_mfderiv_of_hasMFDerivAt_comp hn
    (γ := γ₂) (by fun_prop) (contMDiff_id.prodMk contDiff_neg.contMDiff).contMDiffAt
    ((hasMFDerivAt_id 0).prodMk (-ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasMFDerivAt)
    (LinearMap.mem_range_self _ (1 : ℝ))
  rw [hγ₂] at hu₂
  -- Hence the differential `L` of the inclusion at the origin is onto `ℝ × ℝ`.
  let L : E →L[ℝ] ℝ × ℝ := mfderiv 𝓘(ℝ, E) (𝓘(ℝ).prod 𝓘(ℝ)) Subtype.val (γ₁ 0)
  -- `hu₁` and `hu₂` give the values `(1, 1)` and `(1, -1)` of the product derivatives at `1`, but
  -- in the tangent space of `ℝ × ℝ` at the origin, which is `ℝ × ℝ` only by definition. `simp`
  -- and `rw` with `ContinuousLinearMap.prod_apply` fail across this identification, whose module
  -- instances are distinct, so the values are read off by unfolding. The same identification
  -- presents `u₁` and `u₂` as vectors of `E`.
  obtain ⟨v₁, hL₁⟩ : ∃ v : E, L v = (1, 1) := ⟨u₁, hu₁⟩
  obtain ⟨v₂, hL₂⟩ : ∃ v : E, L v = (1, -1) := ⟨u₂, hu₂⟩
  have hsurj : Surjective L := by
    rintro ⟨a, b⟩
    refine ⟨((a + b) / 2) • v₁ + ((a - b) / 2) • v₂, ?_⟩
    rw [map_add, map_smul, map_smul, hL₁, hL₂]
    ext <;> simp <;> ring
  -- With injectivity, the model has the dimension of the plane.
  have hdim : finrank ℝ E = finrank ℝ (ℝ × ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hi.mfderiv_injective hn _, hsurj⟩).finrank_eq
  -- By invariance of domain the subset is open in the plane, so it contains a point `(t, 0)`
  -- with `t ≠ 0`.
  have hopen : IsOpen {p : ℝ × ℝ | P p} := by
    simpa using (continuous_subtypeVal.isOpenEmbedding_of_injective
      (N := ℝ × ℝ) (F := ℝ × ℝ) Subtype.val_injective hdim).isOpen_range
  have htend : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝[≠] 0) (𝓝 (0, 0)) :=
    ((continuous_id.prodMk continuous_const).tendsto' 0 (0, 0) rfl).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((htend.eventually (hopen.mem_nhds (by simpa using hdiag 0))).and
    self_mem_nhdsWithin).exists
  exact haxis t ht0 ht

/-- The origin is not a regular point of `(x, y) ↦ x² - y²`: its differential there vanishes. -/
theorem not_isRegularPoint_sq_sub_sq_zero :
    ¬ IsRegularPoint (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) 0 := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 2).fun_sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 2)).congr_fderiv ?_
    ext <;> simp
  -- Read the product structure on `ℝ × ℝ` as the model-space structure.
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, isRegularPoint_iff_surjective_fderiv,
    hd.fderiv]
  intro h
  obtain ⟨v, hv⟩ := h 1
  simp at hv

/-- The level `x² - y² = 0`, the two crossing lines, admits no atlas, on any real normed space,
for which its inclusion into `ℝ × ℝ` is a `C^n` immersion, `n ≠ 0`. -/
theorem not_isImmersion_coe_sq_sub_sq_eq_zero
    [ChartedSpace E {p : ℝ × ℝ // p.1 ^ 2 - p.2 ^ 2 = 0}] (hn : n ≠ 0) :
    ¬ Manifold.IsImmersion 𝓘(ℝ, E) (𝓘(ℝ).prod 𝓘(ℝ)) n
      (Subtype.val : {p : ℝ × ℝ // p.1 ^ 2 - p.2 ^ 2 = 0} → ℝ × ℝ) :=
  not_isImmersion_coe_of_crossing (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ht h ↦ ht (by simpa using h)) hn

/-- The pair `(0, 0)` is not transverse for `f = g = (x ↦ x²)`: both differentials vanish at `0`,
so their images do not span the tangent space of `ℝ`. -/
theorem not_transverse_sq_sq_zero :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) 0).range ⊔
      (((tangentSpaceCast 𝓘(ℝ) ((fun x : ℝ ↦ x ^ 2) 0)
        ((fun x : ℝ ↦ x ^ 2) 0)).toContinuousLinearMap).comp
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) 0)).range ≠ ⊤ := by
  have h0 : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).pow 2).congr_fderiv (by ext; simp)
  have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) 0 = 0 := h0.hasMFDerivAt.mfderiv
  rw [hd, ContinuousLinearMap.comp_zero, ContinuousLinearMap.toLinearMap_zero,
    LinearMap.range_zero, sup_bot_eq]
  exact bot_ne_top (α := Submodule ℝ ℝ)

/-- The fibre product `{x² = y²}` of `x ↦ x²` with itself, the two crossing lines, admits no
atlas, on any real normed space, for which its inclusion into `ℝ × ℝ` is a `C^n` immersion,
`n ≠ 0`. -/
theorem not_isImmersion_coe_sq_eq_sq [ChartedSpace E {p : ℝ × ℝ // p.1 ^ 2 = p.2 ^ 2}]
    (hn : n ≠ 0) :
    ¬ Manifold.IsImmersion 𝓘(ℝ, E) (𝓘(ℝ).prod 𝓘(ℝ)) n
      (Subtype.val : {p : ℝ × ℝ // p.1 ^ 2 = p.2 ^ 2} → ℝ × ℝ) :=
  not_isImmersion_coe_of_crossing (fun _ ↦ rfl) (fun _ ↦ by ring)
    (fun _ ht h ↦ ht (by simpa using h)) hn

end Crossing

end TauCeti.RegularFiberExamples
