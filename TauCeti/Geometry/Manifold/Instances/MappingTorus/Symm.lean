/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Lift
public import TauCeti.Topology.MappingTorus.Symm

/-!
# Reversing time on the smooth mapping torus

For a diffeomorphism `φ` of a manifold `M`, the smooth mapping torus
`Y_φ = (ℝ × M) / ((t + 1, x) ∼ (t, φ x))` (`TauCeti.SmoothMappingTorus`) and the mapping torus
`Y_{φ⁻¹}` of the inverse are exchanged by reversing the real coordinate: `[t, x] ↦ [1 - t, x]`
is well defined, since `[1 - (t + 1), x] = [1 - t, φ x]` in `Y_{φ⁻¹}`. This is the **time
reversal** `TauCeti.SmoothMappingTorus.symmMap φ`. It is smooth
(`TauCeti.SmoothMappingTorus.contMDiff_symmMap`), and under the homeomorphisms of the smooth
mapping tori with the topological ones (`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`), it is
the reversal `[x, t] ↦ [x, 1 - t]` of the topological mapping torus of `φ⁻¹`
(`TauCeti.MappingTorus.symmHomeomorph`;
`TauCeti.SmoothMappingTorus.homeomorphMappingTorus_symmMap`).

Reversing the time of a section of `Y_φ` over the circle gives a section of `Y_{φ⁻¹}`, so the time
reversal relates the spaces of sections, and the classes of the tori they sweep out, for `φ` and for
`φ⁻¹`.

## Main definitions

* `TauCeti.SmoothMappingTorus.symmMap φ`: the time reversal `Y_φ → Y_{φ⁻¹}`, `[t, x] ↦ [1 - t, x]`.

## Main results

* `TauCeti.SmoothMappingTorus.symmMap_mk`: the time reversal sends `[t, x]` to `[1 - t, x]`.
* `TauCeti.SmoothMappingTorus.proj_symmMap`: it covers the reflection of the circle.
* `TauCeti.SmoothMappingTorus.mfderiv_symmMap_mfderiv_mk`: its differential carries the
  differential of the fibre inclusion over `t` to that of the fibre inclusion over `1 - t`.
* `TauCeti.SmoothMappingTorus.continuous_symmMap`, `TauCeti.SmoothMappingTorus.contMDiff_symmMap`:
  it is continuous and smooth.
* `TauCeti.SmoothMappingTorus.homeomorphMappingTorus_symmMap`: it is the reversal of the
  topological mapping torus.
* `TauCeti.SmoothMappingTorus.symmMap_injective`: it is injective.
-/

public noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

open Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} (φ : M ≃ₘ^n⟮I, I⟯ M)

/-- **The time reversal** `Y_φ → Y_{φ⁻¹}` of mapping tori, `[t, x] ↦ [1 - t, x]`. It is well
defined because `[1 - (t + 1), x] = [1 - t, φ x]` in the mapping torus of `φ⁻¹`. -/
def symmMap : SmoothMappingTorus φ → SmoothMappingTorus φ.symm :=
  lift φ (fun t x ↦ mk φ.symm (1 - t) x) fun t x ↦ by
    rw [show 1 - t = 1 - (t + 1) + 1 by ring, mk_add_one, Diffeomorph.symm_apply_apply]

/-- The time reversal sends `[t, x]` to `[1 - t, x]`. -/
@[simp]
theorem symmMap_mk (t : ℝ) (x : M) : symmMap φ (mk φ t x) = mk φ.symm (1 - t) x :=
  lift_mk φ _ t x

/-- On `ℝ × M`, the time reversal is `(t, x) ↦ (1 - t, x)` followed by the quotient map of
`Y_{φ⁻¹}`. -/
theorem symmMap_comp_uncurry_mk :
    symmMap φ ∘ uncurry (mk φ) = uncurry (mk φ.symm) ∘ Prod.map (fun t ↦ 1 - t) id :=
  lift_comp_uncurry_mk φ _

/-- The time reversal covers the reflection `θ ↦ -θ` of the circle. -/
@[simp]
theorem proj_symmMap (z : SmoothMappingTorus φ) : proj φ.symm (symmMap φ z) = -proj φ z := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  rw [uncurry_apply_pair, symmMap_mk, proj_mk, proj_mk, AddCircle.coe_sub, AddCircle.coe_period,
    zero_sub]

/-- The time reversal is continuous. -/
theorem continuous_symmMap : Continuous (symmMap φ) :=
  (continuous_lift_iff φ _).2 <| (continuous_uncurry_mk φ.symm).comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd)

/-- The time reversal is smooth. -/
theorem contMDiff_symmMap [T2Space M] [LocallyCompactSpace M] [IsManifold I n M] :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n (symmMap φ) :=
  (contMDiff_lift_iff φ _ le_rfl).2 <| (contMDiff_uncurry_mk φ.symm).comp
    ((contDiff_const.sub contDiff_id).contMDiff.prodMap contMDiff_id)

/-- The time reversal carries the fibre inclusion `x ↦ [t, x]` of `Y_φ` to the fibre inclusion
`x ↦ [1 - t, x]` of `Y_{φ⁻¹}`, and so their differentials:
`d(symmMap) ∘ d(ι_t) = d(ι'_(1 - t))`. -/
theorem mfderiv_symmMap_mfderiv_mk [T2Space M] [LocallyCompactSpace M] [IsManifold I n M]
    (hn : n ≠ 0) (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (symmMap φ) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v) =
      mfderiv I (𝓘(ℝ).prod I) (mk φ.symm (1 - t)) x v := by
  have h : symmMap φ ∘ mk φ t = mk φ.symm (1 - t) := funext fun y ↦ symmMap_mk φ t y
  rw [← h]
  exact (mfderiv_comp_apply_of_eq x ((contMDiff_symmMap φ _).mdifferentiableAt hn)
    ((contMDiff_mk φ t x).mdifferentiableAt hn) rfl v).symm

/-- **The time reversal is the reversal of the topological mapping torus.** Through the
homeomorphisms of the smooth mapping tori of `φ` and `φ⁻¹` with the topological mapping tori of
`φ⁻¹` and `φ`, the time reversal `[t, x] ↦ [1 - t, x]` is the reversal `[x, t] ↦ [x, 1 - t]`
(`TauCeti.MappingTorus.symmHomeomorph`). -/
theorem homeomorphMappingTorus_symmMap (z : SmoothMappingTorus φ) :
    homeomorphMappingTorus φ.symm (symmMap φ z) =
      MappingTorus.symmHomeomorph φ.toHomeomorph.symm (homeomorphMappingTorus φ z) := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  rw [uncurry_apply_pair, symmMap_mk, homeomorphMappingTorus_mk, homeomorphMappingTorus_mk,
    MappingTorus.symmHomeomorph_mk]
  simp only [Diffeomorph.symm_toHomeomorph, Homeomorph.symm_symm]

/-- The time reversal is injective. -/
theorem symmMap_injective : Injective (symmMap φ) := fun z z' hz ↦
  (homeomorphMappingTorus φ).injective
    ((MappingTorus.symmHomeomorph φ.toHomeomorph.symm).injective (by
      rw [← homeomorphMappingTorus_symmMap, ← homeomorphMappingTorus_symmMap, hz]))

end SmoothMappingTorus

end TauCeti
