/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.End
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization

/-!
# Gluing a continuation cylinder into an end of the pair of pants

Pair-of-pants products for two choices of end Hamiltonians are compared by gluing continuation
cylinders to the ends of the pair of pants `S = ℂ ∖ {0, 1}`. On the end `q` the pair-of-pants
perturbation with continuation necks `TauCeti.Floer.pairOfPantsContinuationPerturbation G H L` is,
read in the positive end chart `φ'_q`, the continuation datum `C'_q(s - L_q, t) dt` from the end
Hamiltonian `G'_q` to `H'_q` translated by the neck position `L_q`
(`floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff_eq_comp`, in the
namespace `TauCeti.SymplecticForm`).
As `L_q → ∞` the pair of pants breaks into a pair of pants `u` whose end `q` carries `G_q`, and a
continuation cylinder `v` from `G'_q` to `H'_q`. This file proves the linear part of gluing them
back.

Let `u` solve the Floer equation of the datum `K` with inner and outer Hamiltonian `G_q` on the end
`q` (and continuation necks at the positions `L_r` on the other ends) beyond some height of `q`,
and let `v` be a continuation cylinder of `C'_q`, with `U = u ∘ φ'_q` and `v` converging to the same
orbit `x` of `G'_q` as `s → ∞` and `s → -∞`, exponentially in `C¹`. For a gluing parameter `R`, put
the neck of `q` at `2R`, and let `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`) be the
pre-glued pair of pants, which is `u` below the height `R - 1` and `v(s - 2R, t)` beyond `R + 1`.

* Below the height `2R` of the end `q` the datum with its neck at `2R` is `K`
  (`TauCeti.Floer.pairOfPantsContinuationPerturbation_update_of_le`), so the neck of `w_R` lies in
  the region of the datum of `u`; beyond `R + 1` the map `w_R` and the datum are the translates of
  the continuation cylinder and its datum. So the coefficient field of the linearized operator
  along `w_R` is glued from those of `D_u` and of the rotated operator of `D_v`
  (`exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued`, in the
  namespace `TauCeti.SymplecticForm`), an instance of the gluing estimate for data moving with the
  neck (`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate`).
* If `D_u` and `D_v` have bounded right inverses, then so does the linearized operator `D_{w_R}`
  of the datum with the neck at `2R`, for every large `R`, with a bound independent of `R`
  (`exists_eventually_exists_rightInverse_continuationNecks_preglueEnd`, in the namespace
  `TauCeti.SymplecticForm`). The same holds on `W^{1,p}`, `2 ≤ p < ∞`, for the realizations
  `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and
  `D_v : W^{1,p}(ℝ × S¹) → Lᵖ`
  (`exists_eventually_exists_rightInverse_floerConformalW1pOperator_continuationNecks_preglueEnd`,
  in the namespace `TauCeti.SymplecticForm`); for `p > 2` these are the right inverses that the
  Newton iteration of gluing takes as its hypothesis
  (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing`).
* If `D_u` and `D_v` are Fredholm, then so is `D_{w_R}` for every large `R`, and
  `ind D_{w_R} = ind D_u + ind D_v`
  (`eventually_isFredholm_and_index_floerConformalSobolevOperator_continuationNecks_preglueEnd`, in
  the namespace `TauCeti.SymplecticForm`).
* If `D_u` and `D_v` have bounded right inverses and finite-dimensional kernels, then for every
  large `R` the kernel of `D_{w_R}` is finite-dimensional and
  `dim ker D_{w_R} = dim ker D_u + dim ker D_v`
  (`eventually_finiteDimensional_and_finrank_ker_continuationNecks_preglueEnd`, in the namespace
  `TauCeti.SymplecticForm`). The kernel itself is glued from those of `D_u` and `D_v` in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Kernel`.

Along a fixed map, under its hypotheses (among them `ω`-tame structures, compatible along the
map), the index of the datum with continuation necks does not depend on the inner Hamiltonians, the
neck positions or the structures
(`index_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_eq`, in the namespace
`TauCeti.SymplecticForm`). This file does not check those hypotheses along `w_R`; the last
statement is the step of moving the index of a pair of pants from the end Hamiltonian `G_q` to
`H_q` by the index of a continuation cylinder.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of the pair of pants and the
  compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The datum with a continuation neck at `2R`, read in the end chart.** At the point `φ'_q(ζ)`
of the end `q` with `ζ.1 ≥ 2`, where the structures are `J_q(t)`, the coefficient field on
conformal jets of the pair-of-pants perturbation with its neck on `q` at `2R`, along a map `f`
differentiable there, composed with the jet coefficient of the transfer, differs from the rotated
coefficient field on jets of the translated continuation datum `C'_q(s - 2R, t) dt` along
`f ∘ φ'_q` by at most `(1 + ‖J‖)² ‖dJ‖` times the Floer operator of that datum. -/
private theorem norm_floerConformalJetCoeff_comp_sub_le_of_continuationNecks
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} {q : Puncture} (hG : Periodic (G q) 1)
    (hH : Periodic (H q) 1) (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    (L : Puncture → ℝ) (R : ℝ) {Jq : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJ : J (positiveEndChart q ζ) = Jq ζ.2) {f : ℝ × ℝ → V}
    (hf : DifferentiableAt ℝ f (positiveEndChart q ζ)) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y Complex.I) f (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        (endModelRotation q (fun t ↦ Jq t (f (positiveEndChart q (ζ.1, t)))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ continuationHomotopy (positiveEndHamiltonian G q)
              (positiveEndHamiltonian H q) (p.1 - 2 * R, p.2)) (f ∘ positiveEndChart q) ζ)‖ ≤
      (1 + ‖(Jq ζ.2 (f (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Jq ζ.2 y).toLinearMap.toContinuousLinearMap)
          (f (positiveEndChart q ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ continuationHomotopy (positiveEndHamiltonian G q)
            (positiveEndHamiltonian H q) (p.1 - 2 * R, p.2)) (f ∘ positiveEndChart q) ζ‖ := by
  have h :=
    ω.norm_floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff_sub_le
      (L := update L q (2 * R)) (J := J) (β := fun _ ↦ 1) hG hH hGs hHs hζ hf rfl
      (fderiv_const_apply _)
  simp only [update_self] at h
  exact ω.norm_sub_endModelRotation_comp_floerJetCoeff_le_of_chart hJ h

/-- **The linearized operator along a pair of pants glued to a continuation cylinder is glued.** Let
`G_q`, `H_q` be jointly `C²` period-one Hamiltonians, `L` neck positions, and `K` the pair-of-pants
perturbation with continuation necks with no continuation on the end `q`: inner and outer
Hamiltonian `G_q` there, and the necks `L_r` from `G_r` to `H_r` on the other ends. Let `u`, `C¹` on
`S`, solve the Floer equation of `K` for structures `J`, which are `J_q(t)` there, beyond the height
`T₀ ≥ 2` of the end `q`, and let `v` be a `C¹` continuation cylinder of the continuation datum
`C'_q` from `G'_q` to `H'_q` with the structures `J_q(t)`, of period one in `t`, with bounded
coefficients. Suppose that `U = u ∘ φ'_q` converges to an orbit `x` of `G'_q` in `C¹` at the
exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`.

Then the coefficient fields of `D_u` and of the rotated operator `N` of `D_v` are essentially
bounded and converge to the end model of `x` along the end `q` and at `s = -∞`, and there is a
bound `B` such that, for every `δ > 0` and every large `R`, the coefficient field of the linearized
operator of the pair-of-pants perturbation with its neck on `q` at `2R` along
`w_R = preglueEnd q x u v R` is essentially bounded by `B`, within `δ` of that of `D_u` below the
height `R` of the end `q`, and, read in the end chart, within `δ` of the translate `N(s - 2R, t)`
beyond it: the hypotheses of the linear gluing theorems at the end `q`. -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (L : Puncture → ℝ) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u (positiveEndChart q ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal)) :
    MemLp (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ))
        ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian G q t)) (x t))
          (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v
            ζ))
      (fun t ↦ endModelCoeff q (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian G q t)) (x t))
          (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
              (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R) (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0)
              (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
              v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  have hGs' : ∀ t, ContDiff ℝ 2 (G q t) := fun t ↦ (hGs q).comp (contDiff_const.prodMk contDiff_id)
  have hHs' : ∀ t, ContDiff ℝ 2 (H q t) := fun t ↦ (hHs q).comp (contDiff_const.prodMk contDiff_id)
  refine exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_translate ω hG q
    (hGs q) hJq hJqp hJ hT₀ hJeq ?_
    (fun R z hz y ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs _ hz y 1)
    (fun R z hz y ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs _ hz y
      Complex.I) ?_
    (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)))
    (fun p hp ↦ funext fun y ↦ continuationHomotopy_of_nonpos hp y)
    (fun R f ζ hζ hf ↦ norm_floerConformalJetCoeff_comp_sub_le_of_continuationNecks ω (hG q) (hH q)
      hGs' hHs' L R (hT₀.trans hζ) (hJeq ζ hζ) hf)
    hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  · -- Beyond the collar of `q` the datum `K` is the pair-of-pants perturbation of `G`.
    intro ζ hζ
    have hw : 2 ≤ q.endSign *
        (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q ζ))).re := by
      rw [endSign_mul_re_endCoord_positiveEndChart]
      linarith
    have h (y : V) := pairOfPantsContinuationPerturbation_update_self_of_two_le (G := G) (H := H)
      hw L y
    exact ⟨funext fun y ↦ congrArg (· 1) (h y), funext fun y ↦ congrArg (· Complex.I) (h y)⟩
  · -- Below the height `2R` of `q` the datum with its neck at `2R` is `K`.
    intro R z _ hz
    rw [fst_positiveEndCoord] at hz
    have h (y : V) := pairOfPantsContinuationPerturbation_update_of_le (G := G) (H := H) hz.le L y
    exact ⟨funext fun y ↦ congrArg (· 1) (h y), funext fun y ↦ congrArg (· Complex.I) (h y)⟩

/-- **Uniformly bounded right inverses along a pair of pants glued to a continuation cylinder.**
Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued`, suppose
that the linearized operators `D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight, for the datum
with no continuation on the end `q`, and `D_v : W^{1,2}(ℝ × S¹) → L²` of the continuation datum
have bounded right inverses. Then there is a constant `C₁` such that for every large gluing
parameter `R` the linearized operator of the pair-of-pants perturbation with its neck on `q` at
`2R`, along the pre-glued pair of pants `w_R = preglueEnd q x u v R`, has a right inverse of norm
at most `C₁`. -/
theorem exists_eventually_exists_rightInverse_continuationNecks_preglueEnd
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (L : Puncture → ℝ) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u (positiveEndChart q ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v).comp
        Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued
      ω hG hH hGs hHs L q hJq hJqp hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
      hdvx' hM
  exact exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued ω q hJq
    (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)))
    hv hvB hM hMG hNG
    (Ks' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y Complex.I) (w := preglueEnd q x u v)
    hglued hQu hQv

/-- **Uniformly bounded right inverses on `W^{1,p}` along a pair of pants glued to a continuation
cylinder.** Let `2 ≤ p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_continuationNecks_preglueEnd`, with the linearized operators
`D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric, for the datum with no continuation
on the end `q`, and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` of the continuation datum having bounded right
inverses, there is a constant `C₁` such that for every large gluing parameter `R` the linearized
operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the pair-of-pants perturbation with its neck
on `q` at `2R`, along the pre-glued pair of pants `w_R = preglueEnd q x u v R`, has a right inverse
of norm at most `C₁`. For `p > 2` these are the right inverses that the Newton iteration of
`exists_eventually_exists_floerOperator_eq_zero_continuationNecks_preglueEnd` takes as its
hypothesis. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_continuationNecks_preglueEnd
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (L : Puncture → ℝ) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u (positiveEndChart q ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v).comp
        Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued
      ω hG hH hGs hHs L q hJq hJqp hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
      hdvx' hM
  exact exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_glued ω q hp hpt hJq
    (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)))
    hv hvB hM hMG hNG
    (Ks' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y Complex.I) (w := preglueEnd q x u v)
    hglued hQu hQv

/-- **The index of a pair of pants glued to a continuation cylinder is additive.** Under the
hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued`, suppose
that the linearized operators `D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight, for the datum
with no continuation on the end `q`, and `D_v : W^{1,2}(ℝ × S¹) → L²` of the continuation datum
from `G'_q` to `H'_q` are Fredholm. Then for every large gluing parameter `R` the linearized
operator `D_{w_R}` of the pair-of-pants perturbation with its neck on `q` at `2R`, along the
pre-glued pair of pants `w_R = preglueEnd q x u v R`, is Fredholm, and
`ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_continuationNecks_preglueEnd
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (L : Puncture → ℝ) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u (positiveEndChart q ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    (hDu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
        v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R)).index =
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
              (Complex.equivRealProdCLM.symm z) y Complex.I) u).index +
            (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0)
              (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
              v).index := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued
      ω hG hH hGs hHs L q hJq hJqp hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
      hdvx' hM
  exact eventually_isFredholm_and_index_floerConformalSobolevOperator_of_glued ω q hJq
    (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)))
    hv hvB hM hMG hNG
    (Ks' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y Complex.I) (w := preglueEnd q x u v)
    hglued hDu hDv

/-- **The kernel along a pair of pants glued to a continuation cylinder.** Under the hypotheses of
`exists_eventually_exists_rightInverse_continuationNecks_preglueEnd`, suppose moreover that the
kernels of `D_u`, for the datum with no continuation on the end `q`, and of `D_v`, for the
continuation datum, are finite-dimensional, as they are along regular pieces. Then for every large
gluing parameter `R` the kernel of the linearized operator `D_{w_R}` of the pair-of-pants
perturbation with its neck on `q` at `2R`, along the pre-glued pair of pants
`w_R = preglueEnd q x u v R`, is finite-dimensional, and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_continuationNecks_preglueEnd
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (L : Puncture → ℝ) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u (positiveEndChart q ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v).comp
        Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
              cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
                (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
              (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
                v).ker := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued
      ω hG hH hGs hHs L q hJq hJqp hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
      hdvx' hM
  exact eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_of_glued ω q hJq
    (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)))
    hv hvB hM hMG hNG
    (Ks' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y Complex.I) (w := preglueEnd q x u v)
    hglued hQu hQv

end TauCeti.SymplecticForm
