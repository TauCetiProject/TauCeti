/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.TranslateLimit
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Reflection
import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

/-!
# Uniform exponential decay at the ends of converging Floer cylinders

Let `(V, ω)` be a finite-dimensional symplectic vector space and `B` a compact subset. Let `w_i` be
Floer cylinders in `B` for data with the positive end data `(J, H)` beyond `R_i + S`, all with the
same end `x` at `+∞`, and suppose that the translates `w_i(s + R_i, t)` converge in `C¹`, locally
uniformly, to a Floer cylinder `v` that also has the end `x`. So no trajectory breaks off between
`v` and `x`. If the one-periodic orbits of `H` in `B` are nondegenerate, the `w_i` then converge to
`x` at an exponential rate in `s - R_i` that does not depend on `i`
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoLocallyUniformly_atTop`). The
reflection `z ↦ -z` gives the statement at the negative end
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoLocallyUniformly_atBot`).

The translates are Floer half-cylinders of `(J, H)` over `(S, ∞)`. Since they share the end of their
limit, they have small energy and stay near `x` beyond a height that does not depend on `i`
(`TauCeti.SymplecticForm.`
`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end`), and the uniform
estimate for half-cylinders applies (`TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`).

For a single cylinder, see `TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay`. When
the ends of `v` and of the `w_i` differ, they are joined by a chain of connecting trajectories
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Proposition 1.21 on exponential decay, and Section 3.3 on gluing.
-/

public section

open Filter Function Set
open scoped NNReal Topology Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V} {S : ℝ} {ι : Type*} {l : Filter ι}
  [l.IsCountablyGenerated] {R : ι → ℝ} {w : ι → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x : ℝ → V}
  {H : ℝ → V → ℝ}
  {J : ℝ → V → AlmostComplexStructure V} {L : ℝ≥0}
  {J₀ : ℝ × ℝ → V → AlmostComplexStructure V} {Ks₀ Kt₀ : ℝ × ℝ → V → ℝ}
  {J' : ι → ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ι → ℝ × ℝ → V → ℝ}
  {Je Je' : ℝ → V → AlmostComplexStructure V} {He He' : ℝ → V → ℝ} {u₀ u₀' : ℝ × ℝ → V}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hB : IsCompact B) (hJt : ∀ t, ∀ x ∈ B, ω.Tames (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))

include hH hHper hJ hJper hB hJt hL hnd

/-- **Uniform exponential decay at `+∞`.** Let `H` be smooth and one-periodic, with globally
Lipschitz suspended Hamiltonian vector field, and let `J` be smooth, one-periodic and tamed by `ω`
on the compact set `B`, in which all one-periodic orbits of `H` are nondegenerate. Let `w_i` be
Floer cylinders in `B` of finite energy, all with the end `x` at `+∞`, for data with the positive
end data `(J, H)` beyond `R_i + S`. Suppose that their translates `w_i(· + R_i, ·)` converge in `C¹`
on compact sets to a Floer cylinder `v` in `B` of finite energy with the same end `x` at `+∞`, for
data with the positive end data `(J, H)` beyond `S`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, eventually in `i`, for `s ≥ R_i + ρ` and
`t ∈ [0, 1]`, the sum of the distances of `w_i(s, t)` and `dw_i(s, t)` to the value and the
derivative of the stationary cylinder at `x` is at most `C e^{-κ (s - R_i)}`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoLocallyUniformly_atTop
    (hcyl₀ : IsCylindricalNearEnds J₀ Ks₀ Kt₀ Je J He H S u₀)
    (hcyl' : ∀ i, IsCylindricalNearEnds (J' i) (Ks' i) (Kt' i) Je' J He' H (R i + S) u₀')
    (hw : ∀ i, ∃ E, w i ∈ ω.floerCylinderSet (J' i) (Ks' i) (Kt' i) B E)
    (hwx : ∀ i, TendstoUniformly (fun s t ↦ w i (s, t)) x atTop)
    (hv : ∃ E, v ∈ ω.floerCylinderSet J₀ Ks₀ Kt₀ B E)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atTop)
    (hlim : TendstoLocallyUniformly (fun i z ↦ w i (z + (R i, 0))) v l)
    (hdlim : TendstoLocallyUniformly (fun i z ↦ fderiv ℝ (w i) (z + (R i, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ i in l, ∀ s, R i + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w i (s, t) - x t‖ + ‖fderiv ℝ (w i) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * (s - R i))) := by
  obtain ⟨E, hv⟩ := hv
  choose E' hw using hw
  have hvc := isFloerHalfCylinder_of_mem_floerCylinderSet hcyl₀ hv hvx
  -- The translates by `R_i` are half-cylinders over `(S, ∞)`.
  have hwc (i : ι) : ω.IsFloerHalfCylinder H J B (E' i) S x fun z ↦ w i (z + (R i, 0)) := by
    simpa only [add_sub_cancel_left] using (isFloerHalfCylinder_of_mem_floerCylinderSet (hcyl' i)
      (hw i) (hwx i)).comp_add_right (R i)
  have hH1 : ContDiff ℝ 1 (uncurry H) := hH.of_le (by simp)
  have hH3 : ContDiff ℝ 3 (uncurry H) := hH.of_le (by simp)
  have hJ2 := (hJ.of_le (m := 2) (by simp)).contDiffOn (s := univ)
  have hx := hvc.end_hasDerivAt hH1 hHper hJ.continuous hB hJt hJper
  have hxB := hvc.end_mem hB.isClosed
  have hthin := eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end
    hH3 hHper isOpen_univ hJ2 hJper hB (subset_univ _) hJt hL hnd hvc.end_periodic hx hxB
    (hvx.tendsto_at 0) (hvc.tendsto_hamiltonianAction hH1 hHper hJ.continuous hB hJt hJper)
    (l := l) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) (fun i ↦ (hwc i).contDiffOn_nat 3)
    (fun i ↦ (hwc i).periodic) (fun i ↦ (hwc i).mem)
    (fun i z hz ↦ (hwc i).isComplexLinearMap z ⟨hz.1, mem_univ _⟩)
    (.of_forall fun i ↦
      (hwc i).tendsto_hamiltonianAction hH1 hHper hJ.continuous hB hJt hJper)
    (.of_forall fun s ↦ by simpa only [add_zero] using hlim.tendsto_at (s, 0))
    (.of_forall fun s ↦ by
      simpa only [Prod.mk_add_mk, add_zero] using
        ω.tendsto_hamiltonianAction_comp_add hH.continuous (s := s)
          (.of_forall fun i ↦ (contDiff_of_mem_floerCylinderSet (hw i)).contDiffOn)
          (contDiff_of_mem_floerCylinderSet hv) hlim hdlim)
  obtain ⟨C, κ, hκ, ρ, hρ, h⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end hH3 hHper
      isOpen_univ hJ2 hJper hB (subset_univ _) hJt hx (by simpa using hvc.end_periodic 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL (hH.of_le (by simp)) hx
        (hnd x hvc.end_periodic hx hxB)) (.of_forall fun _ ↦ le_rfl)
      (fun i ↦ ((hwc i).contDiffOn_nat 3).mono fun z hz ↦ ⟨hz, mem_univ _⟩)
      (fun i ↦ (hwc i).periodic) (fun i z hz ↦ (hwc i).mem z.1 hz z.2)
      (fun i z hz ↦ (hwc i).isComplexLinearMap z ⟨hz, mem_univ _⟩) hthin
  refine ⟨C, κ, hκ, ρ, hρ, h.mono fun i hi s hs t ht ↦ ?_⟩
  simpa [fderiv_comp_add_right] using hi (s - R i) (by linarith) t ht

/-- **Uniform exponential decay at `-∞`.** The counterpart of
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoLocallyUniformly_atTop` (in the
namespace `TauCeti.SymplecticForm`) at the negative end, for data with `K_s` and `K_t` of period one
in `t`. Let `w_i` be Floer cylinders with the end `x` at `-∞`, for data with the negative end data
`(J, H)` below `-(R_i + S)`, whose translates `w_i(· - R_i, ·)` converge in `C¹` on compact sets to
a Floer cylinder `v` with the same end `x` at `-∞`, for data with the negative end data `(J, H)`
below `-S`. Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, eventually in `i`, for
`s ≤ -R_i - ρ` and `t ∈ [0, 1]`, the distance of `w_i`, in values and derivatives, to the stationary
cylinder at `x` is at most `C e^{κ (s + R_i)}`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoLocallyUniformly_atBot
    (hcyl₀ : IsCylindricalNearEnds J₀ Ks₀ Kt₀ J Je H He S u₀)
    (hKs₀ : ∀ s t, Ks₀ (s, t + 1) = Ks₀ (s, t)) (hKt₀ : ∀ s t, Kt₀ (s, t + 1) = Kt₀ (s, t))
    (hcyl' : ∀ i, IsCylindricalNearEnds (J' i) (Ks' i) (Kt' i) J Je' H He' (R i + S) u₀')
    (hKs' : ∀ i s t, Ks' i (s, t + 1) = Ks' i (s, t))
    (hKt' : ∀ i s t, Kt' i (s, t + 1) = Kt' i (s, t))
    (hw : ∀ i, ∃ E, w i ∈ ω.floerCylinderSet (J' i) (Ks' i) (Kt' i) B E)
    (hwx : ∀ i, TendstoUniformly (fun s t ↦ w i (s, t)) x atBot)
    (hv : ∃ E, v ∈ ω.floerCylinderSet J₀ Ks₀ Kt₀ B E)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hlim : TendstoLocallyUniformly (fun i z ↦ w i (z - (R i, 0))) v l)
    (hdlim : TendstoLocallyUniformly (fun i z ↦ fderiv ℝ (w i) (z - (R i, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ i in l, ∀ s ≤ -R i - ρ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w i (s, t) - x t‖ + ‖fderiv ℝ (w i) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (κ * (s + R i)) := by
  have hd (f : ℝ × ℝ → V) (ζ : ℝ × ℝ) : fderiv ℝ (fun ζ ↦ f (-ζ)) ζ = -fderiv ℝ f (-ζ) :=
    fderiv_comp_neg f ζ
  obtain ⟨hlim', hdlim'⟩ := hlim.comp_neg_add_and_fderiv_of_comp_sub hdlim
  -- The reflected cylinders have the reversed negative end as their positive end.
  obtain ⟨C, κ, hκ, ρ, hρ, h⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoLocallyUniformly_atTop
      (J := fun t ↦ J (-t)) (w := fun i ζ ↦ w i (-ζ)) (v := fun ζ ↦ v (-ζ)) (R := R)
      hH.uncurry_neg_comp_neg ((Periodic.comp_neg hHper).comp Neg.neg)
      (hJ.comp (contDiff_fst.neg.prodMk contDiff_snd)) (Periodic.comp_neg hJper) hB
      (fun t ↦ hJt (-t)) (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL)
      (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL _
        (hH.of_le (by simp)) hHper hnd) hcyl₀.comp_neg (fun i ↦ (hcyl' i).comp_neg)
      (fun i ↦ (hw i).imp fun E hE ↦ comp_neg_mem_floerCylinderSet (hKs' i) (hKt' i) hE)
      (fun i ↦ tendstoUniformly_atBot_iff_atTop_comp_neg.1 (hwx i))
      (hv.imp fun E hE ↦ comp_neg_mem_floerCylinderSet hKs₀ hKt₀ hE)
      (tendstoUniformly_atBot_iff_atTop_comp_neg.1 hvx) hlim' hdlim'
  refine ⟨C, κ, hκ, ρ, hρ, h.mono fun i hi s hs t ht ↦ ?_⟩
  -- The point `(s, t)` is the reflection of `(-s, 1 - t)`, up to a period.
  obtain ⟨E, hE⟩ := hv
  obtain ⟨E', hE'⟩ := hw i
  have hwp : Periodic (w i) (0, 1) := fun ⟨s, t⟩ ↦ by
    simpa using periodic_of_mem_floerCylinderSet hE' s t
  have hz : -((-s, 1 - t) : ℝ × ℝ) + (0, 1) = (s, t) := by ext <;> simp
  have hxp := periodic_of_tendsto_of_mem_floerCylinderSet hE hvx.tendsto_at
  have ht' : -(1 - t) + 1 = t := by ring
  have hw₁ : w i (-(-s, 1 - t)) = w i (s, t) := by rw [← hz, hwp]
  have hw₂ : fderiv ℝ (w i) (-(-s, 1 - t)) = fderiv ℝ (w i) (s, t) := by
    rw [← hz, ← fderiv_comp_add_right, funext hwp]
  have hx₁ : x (-(1 - t)) = x t := by rw [← hxp, ht']
  have hH₁ : H (-(1 - t)) = H t := by rw [← hHper, ht']
  have hb := hi (-s) (by linarith) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsm (y : V) : (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-y) =
      -(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y := by ext <;> simp
  rw [hd, hw₁, hw₂, hx₁, ω.hamiltonianVectorField_reverse, hH₁, Pi.neg_apply, hsm, neg_sub_neg,
    norm_sub_rev (_ : ℝ × ℝ →L[ℝ] V)] at hb
  refine hb.trans_eq ?_
  ring_nf

end TauCeti.SymplecticForm
