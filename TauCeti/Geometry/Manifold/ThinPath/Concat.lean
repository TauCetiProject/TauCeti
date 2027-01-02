/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.ThinPath.Map
import TauCeti.Topology.Homotopy.ConcatProjIcc
import TauCeti.Topology.UnitInterval.ProjIcc

/-!
# Concatenating smooth paths and thin families of paths

Mathlib's concatenation `Path.trans` runs through each of two paths at double speed. It need not be
smooth at the junction, even if both paths are. It is smooth if both paths rest there, that is, if
the first path is constant near its end and the second one near its start; what the paths do at
their outer ends does not matter.

The same holds for families of paths, and thinness is preserved as well: if `F` and `G` are thin
maps on `N × [0, 1]`, and near every parameter `q : N` the paths `F (q, ·)` and `G (q, ·)` rest at
the junction, then running through `F` and then through `G` gives a thin map. The time for which
they rest may depend on `q`.

## Main results

* `TauCeti.IsThinMap.ite_projIcc_snd`: the concatenation of two thin families of paths is thin.
* `ContMDiff.path_trans`: the concatenation of two smooth paths resting at the junction is smooth.
-/

public section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {F G : N × unitInterval → M}

private theorem IsThinMap.isThinMapAt_projIcc_snd (hF : IsThinMap (J.prod (𝓡∂ 1)) I F) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) {p : N × unitInterval}
    (hp : ∀ᶠ r : N × unitInterval in 𝓝 p, a r.2 ∈ Icc (0 : ℝ) 1) :
    IsThinMapAt (J.prod (𝓡∂ 1)) I (fun r ↦ F (r.1, projIcc 0 1 zero_le_one (a r.2))) p := by
  have h : ContMDiffAt (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (fun r : N × unitInterval ↦ a r.2) p :=
    (ha.contMDiff_comp_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
  exact (hF.isThinMapAt _).comp_contMDiffAt
    (f := fun r : N × unitInterval ↦ (r.1, projIcc 0 1 zero_le_one (a r.2)))
    (contMDiffAt_fst.prodMk (((contMDiffOn_projIcc _ hp.self_of_nhds).comp p
      h.contMDiffWithinAt fun _ hr ↦ hr).contMDiffAt hp))

/-- **Concatenation of thin families of paths.** Let `F` and `G` be thin maps on `N × [0, 1]` such
that `F` ends where `G` starts. Suppose that near every parameter `q` the paths of `F` rest near
their end and the paths of `G` rest near their start, for a time which may depend on `q`. Then
running through `F` and then through `G`, each at double speed, gives a thin map. -/
theorem IsThinMap.ite_projIcc_snd (hF : IsThinMap (J.prod (𝓡∂ 1)) I F)
    (hG : IsThinMap (J.prod (𝓡∂ 1)) I G) (hF₁ : ∀ q, ∀ᶠ r in 𝓝 (q, 1), F r = F (r.1, 1))
    (hG₀ : ∀ q, ∀ᶠ r in 𝓝 (q, 0), G r = G (r.1, 0)) (hFG : ∀ q, F (q, 1) = G (q, 0)) :
    IsThinMap (J.prod (𝓡∂ 1)) I fun p : N × unitInterval ↦
      if (p.2 : ℝ) ≤ 1 / 2 then F (p.1, projIcc 0 1 zero_le_one (2 * p.2))
      else G (p.1, projIcc 0 1 zero_le_one (2 * p.2 - 1)) := by
  have hcoe : Continuous fun p : N × unitInterval ↦ (p.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  -- Near the junction both maps rest at their common value there.
  have hmid (p : N × unitInterval) (hp : (p.2 : ℝ) = 1 / 2) :
      (∀ᶠ r in 𝓝 p, F (r.1, projIcc 0 1 zero_le_one (2 * r.2)) = F (r.1, 1)) ∧
        ∀ᶠ r in 𝓝 p, G (r.1, projIcc 0 1 zero_le_one (2 * r.2 - 1)) = F (r.1, 1) := by
    obtain ⟨q, t⟩ := p
    obtain rfl : t = unitInterval.half := Subtype.ext (by simpa using hp)
    have hfst := (continuous_fst (X := N) (Y := unitInterval)).tendsto (q, unitInterval.half)
    have hsnd := (continuous_snd (X := N) (Y := unitInterval)).tendsto (q, unitInterval.half)
    exact ⟨(hfst.prodMk_nhds
        (unitInterval.tendsto_projIcc_two_mul_half.comp hsnd)).eventually (hF₁ q),
      ((hfst.prodMk_nhds (unitInterval.tendsto_projIcc_two_mul_sub_one_half.comp hsnd)).eventually
        (hG₀ q)).mono fun r hr ↦ hr.trans (hFG r.1).symm⟩
  refine IsThinMap.ite_le hcoe (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    fun p hp ↦ (hmid p hp).1.mp ((hmid p hp).2.mono fun _ hG hF ↦ hF.trans hG.symm)
  · rcases hp.lt_or_eq with hp | hp
    · exact hF.isThinMapAt_projIcc_snd (a := fun t ↦ 2 * t) (by fun_prop)
        ((hcoe.continuousAt.eventually_lt_const hp).mono fun r hr ↦
          ⟨by linarith [r.2.property.1], by linarith⟩)
    · exact ((hF.isThinMapAt _).comp_contMDiffAt (f := fun r : N × unitInterval ↦ (r.1, 1))
        (contMDiffAt_fst.prodMk contMDiffAt_const)).congr_of_eventuallyEq (hmid p hp).1
  · exact hG.isThinMapAt_projIcc_snd (a := fun t ↦ 2 * t - 1) (by fun_prop)
      ((hcoe.continuousAt.eventually_const_lt hp).mono fun r hr ↦
        ⟨by linarith, by linarith [r.2.property.2]⟩)

end Family

/-- **Concatenation of smooth paths.** The concatenation of two smooth paths is smooth if the first
one rests near its end and the second one near its start. -/
theorem _root_.ContMDiff.path_trans {x y z : M} {γ : Path x y} {γ' : Path y z}
    (hγ : ContMDiff (𝓡∂ 1) I ∞ γ) (hγ' : ContMDiff (𝓡∂ 1) I ∞ γ') (h₁ : ∀ᶠ t in 𝓝 1, γ t = y)
    (h₀ : ∀ᶠ t in 𝓝 0, γ' t = y) : ContMDiff (𝓡∂ 1) I ∞ (γ.trans γ') := by
  -- Regard the paths as families of paths which are constant in a parameter in `[0, 1]`.
  have hthin {w w' : M} {η : Path w w'} (hη : ContMDiff (𝓡∂ 1) I ∞ η) :
      IsThinMap ((𝓡∂ 1).prod (𝓡∂ 1)) I fun p : unitInterval × unitInterval ↦ η p.2 :=
    (hη.isThinMap_of_finrank_le_one (by simp)).comp_contMDiff contMDiff_snd
  have h := ((hthin hγ).ite_projIcc_snd (hthin hγ')
    (fun q ↦ ((continuous_snd.tendsto (q, 1)).eventually h₁).mono
      fun _ hr ↦ hr.trans γ.target.symm)
    (fun q ↦ ((continuous_snd.tendsto (q, 0)).eventually h₀).mono
      fun _ hr ↦ hr.trans γ'.source.symm)
    fun _ ↦ γ.target.trans γ'.source.symm).contMDiff
  rw [funext (γ.trans_apply_projIcc γ')]
  exact h.comp (contMDiff_const (c := (0 : unitInterval)).prodMk contMDiff_id)

end TauCeti
