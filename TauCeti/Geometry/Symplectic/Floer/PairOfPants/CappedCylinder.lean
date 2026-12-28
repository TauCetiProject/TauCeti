/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Geometry.Manifold.ContMDiff.Prod

/-!
# The pair of pants capped at `1` as a Floer cylinder

Plumbing the negative PSS plane with Hamiltonian `H_1` into the input end at `1` of the pair of
pants `ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the
perturbation one-form `K = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_1) H 1 L` of the
capping family (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.Perturbation`). It is smooth
on the capped domain `ℂ ∖ {0}`, a cylinder with remaining input at `0` and output at `∞`.
This file puts it on the standard cylinder `ℝ × ℝ/ℤ`, where, like a continuation datum
from `H_0` to `H_∞`, it is `H_0(t) dt` and `H_∞(t) dt` on the two ends; the unit property of the
pair-of-pants product compares the capping family with continuation maps in these coordinates.

The end lift `φ_0(z) = exp (-2πz) / 2` of the end at `0` maps the cylinder `ℂ / iℤ` onto
`ℂ ∖ {0}`. The end lift at `∞` is centred at `0` too, so in the cylinder coordinate `z = s + i t`
of `φ_0` the end at `∞` is the translate `z ↦ z + log 4 / (2π)` of its own end coordinate
(`TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift_zero_eq_inf_add`). The pullback of `K`
along `φ_0` has components `TauCeti.Floer.cappedCylinderComponent H L v` along a tangent vector `v`
of the cylinder, and:

* it is `H_0(t) dt` for `s ≥ 2` (`TauCeti.Floer.cappedCylinderComponent_of_two_le`, and for
  large `s` together with structures `J_0(t)`,
  `TauCeti.Floer.eventually_atTop_cappedCylinderComponent_eq`) and `H_∞(t) dt` for `s ≤ -3`
  (`TauCeti.Floer.cappedCylinderComponent_of_le_neg_three`, and for large `-s` together with
  structures `J_∞(t)`, `TauCeti.Floer.eventually_cappedCylinderComponent_eq`),
  whatever the neck length `L ≥ 2`; the capping Hamiltonian `H_1` only enters on the preimage of
  the end at `1`, a disc in the cylinder about the point that `φ_0` sends to the capped puncture
  `1`;
* it has period one in `t` (`TauCeti.Floer.periodic_cappedCylinderComponent`);
* for `L > 4` and period-one `C^n` Hamiltonians it is `C^n` jointly in the cylinder point and the
  target point (`TauCeti.Floer.contMDiff_cappedCylinderComponent`, for a manifold target, and
  `TauCeti.Floer.contDiff_uncurry_cappedCylinderComponent`, for a vector space target), and
  jointly in the neck length as well
  (`TauCeti.Floer.contMDiffAt_cappedCylinderComponent_family`,
  `TauCeti.Floer.contDiffOn_cappedCylinderComponent_family`).

The curvature bounds, energy identities and action bounds of the capped cylinder are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Energy` (for a manifold target) and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Action` (for a symplectic vector
space target).

Capping the input at `0` instead leaves the cylinder `ℂ ∖ {1}`, whose remaining end at `1` is
centred at `1` while the output end is centred at `0`; the two end coordinates then differ by more
than a translation, and that family is not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
-/

public noncomputable section

open Set Real Manifold Function
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*} {Hb : Puncture → ℝ → M → ℝ} {L : ℝ}

/-- **The pair of pants capped at `1`, on the cylinder.** The component along a tangent vector
`v` of the cylinder, at the point `z = (s, t)` and the target point `x`, of the pullback along the
end lift `φ_0` of the end at `0` of the perturbation obtained by plumbing the negative plane with
Hamiltonian `Hb 1` into the input end at `1` of the pair of pants with Hamiltonians `Hb`, along a
neck of length `L`. Its `ds` and `dt` components are `cappedCylinderComponent Hb L 1` and
`cappedCylinderComponent Hb L Complex.I`. -/
def cappedCylinderComponent (Hb : Puncture → ℝ → M → ℝ) (L : ℝ) (v : ℂ) (z : ℝ × ℝ) (x : M) :
    ℝ :=
  plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
    (zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z)) x
    (deriv zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) * v)

theorem cappedCylinderComponent_def (Hb : Puncture → ℝ → M → ℝ) (L : ℝ) (v : ℂ) (z : ℝ × ℝ)
    (x : M) :
    cappedCylinderComponent Hb L v z x =
      plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z)) x
        (deriv zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) * v) :=
  (rfl)

/-- Where the signed longitudinal coordinate of the end at `1` is not positive, the capped datum is
the datum of the receiving pair of pants. -/
private theorem plumbedPerturbation_single_inf_one_of_re_endCoord_nonpos (hL : 2 ≤ L) {w : ℂ}
    (hw : (one.endCoord w).re ≤ 0) (x : M) :
    plumbedPerturbation (Pi.single inf (Hb one)) Hb one L w x = pairOfPantsPerturbation Hb w x :=
  plumbedPerturbation_of_re_endCoord_le (by simp) (by simp) (by linarith) x

/-- On the part `±s ≥ 1` of an end other than `1`, the longitudinal coordinate of the end at `1` is
not positive. -/
private theorem re_endCoord_one_cylindricalEndLift_nonpos {q : Puncture} (hq : q ≠ one) {w : ℂ}
    (hw : 1 ≤ q.endSign * w.re) : (one.endCoord (q.cylindricalEndLift w)).re ≤ 0 := by
  simpa using endSign_mul_re_endCoord_nonpos hq (w := q.cylindricalEndLift w)
    (by rw [re_endCoord_cylindricalEndLift]; linarith)

/-- The end lift of the end at `0` maps the cylinder into `ℂ ∖ {0}`: every image point is the
capped puncture `1` or a point of the pair of pants. -/
private theorem cylindricalEndLift_zero_eq_endCenter_one_or (w : ℂ) :
    zero.cylindricalEndLift w = one.endCenter ∨
      zero.cylindricalEndLift w ≠ 0 ∧ zero.cylindricalEndLift w ≠ 1 := by
  have h₀ := zero.cylindricalEndLift_sub_endCenter_ne_zero w
  rw [endCenter_zero, sub_zero] at h₀
  exact eq_endCenter_one_or_of_ne_zero h₀

/-- **The input end.** For `s ≥ 2`, the capped datum on the cylinder is `Hb 0 (t) dt`. -/
theorem cappedCylinderComponent_of_two_le (hHb : Periodic (Hb zero) 1) (hL : 2 ≤ L)
    {z : ℝ × ℝ} (hz : 2 ≤ z.1) (v : ℂ) (x : M) :
    cappedCylinderComponent Hb L v z x = v.im * Hb zero z.2 x := by
  set w := Complex.equivRealProdCLM.symm z
  have hw : w.re = z.1 := by simp [w, Complex.equivRealProdCLM_symm_apply]
  have hone : (one.endCoord (zero.cylindricalEndLift w)).re ≤ 0 :=
    re_endCoord_one_cylindricalEndLift_nonpos (by simp)
      (by rw [endSign_zero, one_mul, hw]; linarith)
  rw [cappedCylinderComponent_def, plumbedPerturbation_single_inf_one_of_re_endCoord_nonpos hL hone,
    pairOfPantsPerturbation_cylindricalEndLift hHb (by simpa [hw] using hz)]
  simp [w, Complex.equivRealProdCLM_symm_apply]

/-- **The output end.** For `s ≤ -3`, the capped datum on the cylinder is `Hb ∞ (t) dt`. -/
theorem cappedCylinderComponent_of_le_neg_three (hHb : Periodic (Hb inf) 1) (hL : 2 ≤ L)
    {z : ℝ × ℝ} (hz : z.1 ≤ -3) (v : ℂ) (x : M) :
    cappedCylinderComponent Hb L v z x = v.im * Hb inf z.2 x := by
  -- In the end coordinate of `∞`, the point `z` of the cylinder is `z + c`, and `c < 1`.
  set c : ℝ := Real.log 4 / (2 * π)
  set w := Complex.equivRealProdCLM.symm z + (c : ℂ)
  have hc : c < 1 := by
    rw [div_lt_one (by positivity)]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith [Real.two_le_pi]
  have hw : w.re = z.1 + c := by simp [w, Complex.equivRealProdCLM_symm_apply]
  have hlift : zero.cylindricalEndLift = fun z ↦ inf.cylindricalEndLift (z + (c : ℂ)) :=
    funext cylindricalEndLift_zero_eq_inf_add
  have hderiv : deriv zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) =
      deriv inf.cylindricalEndLift w := by
    rw [hlift, deriv_comp_add_const]
  have hone : (one.endCoord (inf.cylindricalEndLift w)).re ≤ 0 :=
    re_endCoord_one_cylindricalEndLift_nonpos (by simp) (by rw [endSign_inf, hw]; linarith)
  rw [cappedCylinderComponent_def, hderiv, congrFun hlift,
    plumbedPerturbation_single_inf_one_of_re_endCoord_nonpos hL hone,
    pairOfPantsPerturbation_cylindricalEndLift hHb (by rw [endSign_inf, hw]; linarith)]
  simp [w, Complex.equivRealProdCLM_symm_apply]

open Filter in
/-- For large `-s`, the capped data on the cylinder are the cylindrical data `(J_∞, 0, H_∞)`, for
any family `J(s, t)`, such as almost complex structures, that is `J_∞(t)` for large `-s`. -/
theorem eventually_cappedCylinderComponent_eq {α : Type*} {J : ℝ × ℝ → α} {Jm : ℝ → α}
    (hHb : Periodic (Hb inf) 1) (hL : 2 ≤ L) (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t) :
    ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t ∧ cappedCylinderComponent Hb L 1 (s, t) = 0 ∧
      cappedCylinderComponent Hb L Complex.I (s, t) = Hb inf t := by
  filter_upwards [hJm, eventually_le_atBot (-3)] with s hs hs₃ t
  refine ⟨hs t, funext fun y ↦ ?_, funext fun y ↦ ?_⟩ <;>
    simp [cappedCylinderComponent_of_le_neg_three hHb hL (z := (s, t)) hs₃]

open Filter in
/-- For large `s`, the capped data on the cylinder are the cylindrical data `(J_0, 0, H_0)`, for
any family `J(s, t)`, such as almost complex structures, that is `J_0(t)` for large `s`. -/
theorem eventually_atTop_cappedCylinderComponent_eq {α : Type*} {J : ℝ × ℝ → α} {Jm : ℝ → α}
    (hHb : Periodic (Hb zero) 1) (hL : 2 ≤ L) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t) :
    ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t ∧ cappedCylinderComponent Hb L 1 (s, t) = 0 ∧
      cappedCylinderComponent Hb L Complex.I (s, t) = Hb zero t := by
  filter_upwards [hJm, eventually_ge_atTop 2] with s hs hs₂ t
  refine ⟨hs t, funext fun y ↦ ?_, funext fun y ↦ ?_⟩ <;>
    simp [cappedCylinderComponent_of_two_le hHb hL (z := (s, t)) hs₂]

/-- **Periodicity.** The capped datum on the cylinder has period one in the angular coordinate
`t`. -/
theorem periodic_cappedCylinderComponent (Hb : Puncture → ℝ → M → ℝ) (L : ℝ) (v : ℂ) (s : ℝ) :
    Periodic (fun t ↦ cappedCylinderComponent Hb L v (s, t)) 1 := by
  intro t
  have h : zero.cylindricalEndLift (Complex.equivRealProdCLM.symm (s, t + 1)) =
      zero.cylindricalEndLift (Complex.equivRealProdCLM.symm (s, t)) := by
    simpa [Complex.equivRealProdCLM_symm_apply] using zero.periodic_cylindricalEndLift s t
  funext x
  beta_reduce
  rw [cappedCylinderComponent_def, cappedCylinderComponent_def, deriv_cylindricalEndLift,
    deriv_cylindricalEndLift, h]

/-- The capped datum on the cylinder is the pullback along the end chart of `0` of the capped
datum on `ℂ ∖ {0}`, in real coordinates. -/
theorem perturbationPullback_endChart_zero_plumbedPerturbation (Hb : Puncture → ℝ → M → ℝ)
    (L : ℝ) (v : ℝ × ℝ) :
    perturbationPullback (endChart zero)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) v =
      cappedCylinderComponent Hb L (Complex.equivRealProdCLM.symm v) := by
  rw [perturbationPullback_endChart_eq_cylindricalEndLift]
  funext z x
  rw [cappedCylinderComponent_def]

/-- The `ds` component of the pullback along the end chart of `0` of the capped datum on
`ℂ ∖ {0}` is the `ds` component of the capped datum on the cylinder. -/
@[simp]
theorem perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineReal
    (Hb : Puncture → ℝ → M → ℝ) (L : ℝ) :
    perturbationPullback (endChart zero)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal =
      cappedCylinderComponent Hb L 1 := by
  rw [perturbationPullback_endChart_zero_plumbedPerturbation]
  simp [stdComplexLineReal_eq, Complex.equivRealProdCLM_symm_apply]

/-- The `dt` component of the pullback along the end chart of `0` of the capped datum on
`ℂ ∖ {0}` is the `dt` component of the capped datum on the cylinder. -/
@[simp]
theorem perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineImag
    (Hb : Puncture → ℝ → M → ℝ) (L : ℝ) :
    perturbationPullback (endChart zero)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag =
      cappedCylinderComponent Hb L Complex.I := by
  rw [perturbationPullback_endChart_zero_plumbedPerturbation]
  simp [stdComplexLineImag_eq, Complex.equivRealProdCLM_symm_apply]

section Smooth

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- **The capped datum on the cylinder is smooth in the neck length.** For period-one Hamiltonians
`Hb` of class `C^n` on `ℝ × M`, every component of the capped datum on the cylinder is `C^n` jointly
in the neck length, the cylinder point and the target point, at every neck length `L > 4`. -/
theorem contMDiffAt_cappedCylinderComponent_family {n : ℕ∞} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Hb r))) (hL : 4 < L) (v : ℂ)
    (z : ℝ × ℝ) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ, ℝ) n
      (fun p : ℝ × ((ℝ × ℝ) × M) ↦ cappedCylinderComponent Hb p.1 v p.2.1 p.2.2) (L, (z, x)) := by
  have hlift : ContDiff ℝ n
      (fun z : ℝ × ℝ ↦ zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z)) :=
    ((zero.contDiff_cylindricalEndLift n).restrict_scalars ℝ).comp
      Complex.equivRealProdCLM.symm.contDiff
  have hderiv : ContDiff ℝ n
      (fun z : ℝ × ℝ ↦ deriv zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z) * v) := by
    simp only [deriv_cylindricalEndLift]
    exact ((contDiff_const.mul (hlift.sub contDiff_const)).neg).mul contDiff_const
  -- The end lift maps the cylinder into `ℂ ∖ {0}`, where the capped datum is smooth.
  have hK := contMDiffAt_plumbedPerturbation_single_inf_family (q := one) (by simp) hHb hHbs hL
    (cylindricalEndLift_zero_eq_endCenter_one_or (Complex.equivRealProdCLM.symm z)) x
  have hg : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod I)) n
      (fun p : ℝ × ((ℝ × ℝ) × M) ↦
        (p.1, (zero.cylindricalEndLift (Complex.equivRealProdCLM.symm p.2.1), p.2.2)))
      (L, (z, x)) :=
    (contMDiff_fst.prodMk ((hlift.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))).contMDiffAt
  exact (hK.comp (L, (z, x)) hg).clm_apply
    (hderiv.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).contMDiffAt

/-- **The capped datum on the cylinder is smooth.** For period-one Hamiltonians `Hb` of class
`C^n` on `ℝ × M` and neck length `L > 4`, every component of the capped datum on the cylinder is
`C^n` jointly in the cylinder point and the target point. -/
theorem contMDiff_cappedCylinderComponent {n : ℕ∞} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (Hb r))) (hL : 4 < L) (v : ℂ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (cappedCylinderComponent Hb L v)) :=
  fun ⟨z, x⟩ ↦ (contMDiffAt_cappedCylinderComponent_family hHb hHbs hL v z x).comp
    (z, x) (contMDiffAt_const.prodMk contMDiffAt_id)

end Smooth

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Hb : Puncture → ℝ → V → ℝ}

/-- **The capped datum on the cylinder is smooth**, for a vector space target. For period-one
Hamiltonians `Hb` of class `C^n` on `ℝ × V` and neck length `L > 4`, every component of the capped
datum on the cylinder is `C^n` jointly in the cylinder point and the target point. -/
theorem contDiff_uncurry_cappedCylinderComponent {n : ℕ∞} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ n (uncurry (Hb r))) (hL : 4 < L) (v : ℂ) :
    ContDiff ℝ n (uncurry (cappedCylinderComponent Hb L v)) :=
  (contMDiff_prod_modelWithCornersSelf_iff.1 (contMDiff_cappedCylinderComponent hHb
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hL v)).contDiff

/-- **The capped datum on the cylinder is smooth in the neck length**, for a vector space target.
For period-one Hamiltonians `Hb` of class `C^n` on `ℝ × V`, every component of the capped datum on
the cylinder is `C^n` jointly in the neck length, the cylinder point and the target point, on the
neck lengths `L > 4`. -/
theorem contDiffOn_cappedCylinderComponent_family {n : ℕ∞} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ n (uncurry (Hb r))) (v : ℂ) :
    ContDiffOn ℝ n (fun p : ℝ × ((ℝ × ℝ) × V) ↦ cappedCylinderComponent Hb p.1 v p.2.1 p.2.2)
      (Ioi 4 ×ˢ univ) := by
  rintro ⟨L, z, x⟩ ⟨hL, -⟩
  have h := contMDiffAt_cappedCylinderComponent_family hHb
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hL v z x
  -- Read the product of the self-models through the self-model of the product.
  have hg : ContMDiff 𝓘(ℝ, ℝ × ((ℝ × ℝ) × V)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, V))) n
      fun p : ℝ × ((ℝ × ℝ) × V) ↦ (p.1, (p.2.1, p.2.2)) :=
    contDiff_fst.contMDiff.prodMk
      ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk (contDiff_snd.comp contDiff_snd).contMDiff)
  exact (h.comp (L, (z, x)) hg.contMDiffAt).contDiffAt.contDiffWithinAt

end VectorSpace

end TauCeti.Floer
