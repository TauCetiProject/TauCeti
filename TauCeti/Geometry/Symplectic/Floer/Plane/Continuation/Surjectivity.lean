/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.GluedSolution
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Convergence

/-!
# PSS planes with a continuation neck converging to a broken configuration are glued solutions

PSS planes for two end Hamiltonians `G` and `H` are compared through the one-dimensional moduli
spaces of planes with a continuation neck: solutions on the positive PSS plane `ℂ`, in the real
coordinates `ℝ × ℝ ≃ ℂ`, of the Floer equation of the datum
`K_R = TauCeti.Floer.PSSPlane.continuationPerturbation G H (2R)`, which is the perturbation of the
plane given by `G` up to the height `2R` of the end and that given by `H` beyond `2R + 1`. As
`R → ∞` they break into a PSS plane `u` of `G`, asymptotic to an orbit `x` of `G`, and a
continuation cylinder `v` from `x` to an orbit `x₊` of `H`. The surjectivity of gluing at this end
(`TauCeti.Floer.PSSPlane.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation`)
says that solutions `w_k` of `K_(R_k)` whose differences from the pre-glued planes
`w_(R_k) = TauCeti.Floer.PSSPlane.preglueEnd x u v R_k` have orthonormal jets tending to zero in
`Lᵖ(ℂ, ρ ds dt)` are eventually the solutions that the gluing construction attaches to small
kernel elements. This file derives that convergence of the jets from the convergence of the `w_k`
to the broken configuration, so that such solutions are glued solutions
(`TauCeti.Floer.PSSPlane.Continuation.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`).

* **The end is a cylinder of `G` and then of `H`.** Read in the end lift `φ` of the plane, beyond
  the height where the structures are those `J_e(t)` of the end, a solution of `K_R` solves the
  Floer equation of `G(t) dt` below the height `2R` and that of `H(t) dt` beyond `2R + 1`, since
  there `K_R` is the perturbation of the plane given by `G`, respectively `H`
  (`TauCeti.Floer.PSSPlane.continuationPerturbation_of_le`,
  `TauCeti.Floer.PSSPlane.continuationPerturbation_of_add_one_le`).
* **Thin necks.** So the neck between `u` and `v` and the end beyond `v` are uniformly
  exponentially thin, once the `w_k` converge to `u` and their translates to `v` in `C¹`, locally
  uniformly, and the actions of their loops tend to that of `x₊`
  (`TauCeti.Floer.PSSPlane.`
  `exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`).
* **Convergence of the jets.** The thin necks give the convergence of the orthonormal jets of
  `w_k - w_(R_k)` to zero in `Lᵖ(ℂ, ρ ds dt)`, which does not involve the Floer data
  (`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`).

The convergence of `u` and `v` to their asymptotic orbits is taken in the combined form
`‖u - x‖ + ‖du - dt ⊗ X_G(x)‖ ≤ C e^{-κ s}` of the thin-neck theorem, and the uniformly bounded
right inverses along the pre-glued planes are a hypothesis, as in the surjectivity of gluing.

**Regular pieces.** If `u` and `v` are regular, that is, the linearized operators
`D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses,
then so do those along the pre-glued planes, with a bound independent of `R`
(`TauCeti.Floer.PSSPlane.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation`). So PSS
planes with a continuation neck converging to a broken configuration of regular pieces are
eventually glued solutions, with no hypothesis on the operators along the pre-glued planes
(`TauCeti.Floer.PSSPlane.Continuation.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular`).

The target is a symplectic vector space, and the end lift is that of the positive plane.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_continuation`: near a broken
  configuration, the orthonormal jets of the differences from the pre-glued planes tend to zero in
  `Lᵖ(ℂ, ρ ds dt)`.

In the namespace `TauCeti.Floer.PSSPlane.Continuation`:

* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`:
  PSS planes with a continuation neck converging to a broken configuration are eventually glued
  solutions.
* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular`:
  the same for regular `u` and `v`, with the right inverses along the pre-glued planes
  constructed instead of assumed.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS maps and their compatibility with continuation.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ}

/-- Where the datum with the continuation neck at `L` is the perturbation of the plane given by a
`C¹` Hamiltonian `K`, beyond the height `max r 2` of the end, beyond which the structures are those
`J_e(t)` of the end, a solution of its Floer equation reads in the end lift `φ` of the positive
plane as a Floer cylinder of `K(t) dt`. -/
private theorem isComplexLinearMap_comp_realChart_of_floerOperator_continuationPerturbation
    (ω : SymplecticForm V) {K : ℝ → V → ℝ} (hK : Periodic K 1) (hKs : ContDiff ℝ 1 (uncurry K))
    {L : ℝ} {ζ : ℝ × ℝ} (hζ : max r 2 < ζ.1)
    (hKeq : positive.continuationPerturbation G H L
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) =
      positive.perturbation K
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {w : ℝ × ℝ → V} (hw : Differentiable ℝ w)
    (hF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H L (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H L (Complex.equivRealProdCLM.symm z) y
        Complex.I) w z = 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Je ζ.2 ((w ∘ realChart positive.cylindricalEndLift) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ K z.2) (w ∘ realChart positive.cylindricalEndLift)
        ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  have h := (ω.floerOperator_eq_zero_iff J
    (fun z y ↦ positive.perturbation K (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ positive.perturbation K (Complex.equivRealProdCLM.symm z) y Complex.I) w
    (realChart positive.cylindricalEndLift ζ)).1
    ((ω.floerOperator_congr_data w rfl (funext fun y ↦ by rw [hKeq])
      (funext fun y ↦ by rw [hKeq])).symm.trans (hF _))
  rw [hJeq ζ ((le_max_left r 2).trans_lt hζ)] at h
  exact isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift (T₀ := 2)
    (fun _ y _ hw ↦ perturbation_eq_smul_endAngularForm hw y) hK
    (by rw [endSign_positive, one_mul]; exact ((le_max_right r 2).trans_lt hζ).le) (hw _)
    ((hKs.differentiable one_ne_zero).comp ((differentiable_const _).prodMk differentiable_id) _) h

/-- **Near a broken configuration, the orthonormal jets of PSS planes with a continuation neck
tend to zero.** Let `G`, `H`, `J_e`, `W`, `K`, `J`, `r`, `x` and `x₊` be as in the surjectivity of
gluing from convergence,
`TauCeti.Floer.PSSPlane.Continuation.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`
below. Let `u` be a `C¹` map on the plane and `v` a `C¹` cylinder of period one in `t` such that
in `C¹`, at the rate `C e^{-κ |s|}`, the reading of `u` in the end lift `φ` converges to `x` as
`s → ∞` and `v` converges to `x` as `s → -∞` and to `x₊` as `s → ∞`. Let `R_k → ∞` and `w_k` be
`C³` solutions on the plane of the Floer equation of the data `K_(R_k)` with the continuation neck
at `2 R_k`, whose readings in `φ` beyond a height `R₁` lie in `K`, such that `w_k → u` in `C¹`
locally uniformly, the translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally
uniformly, and for all large `k` the actions of the loops of the readings of `w_k` tend to
`A_H(x₊)` as `s → ∞`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_(R_k)`, for the pre-glued planes
`w_(R_k) = preglueEnd x u v R_k`, eventually lie in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ`
of the plane, and their `Lᵖ` norms tend to zero. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 3 (uncurry G)) (hHs : ContDiff ℝ 3 (uncurry H))
    {ΛG ΛH : ℝ≥0} (hΛG : LipschitzWith ΛG (ω.timeDependentHamiltonianSuspension G))
    (hΛH : LipschitzWith ΛH (ω.timeDependentHamiltonianSuspension H)) {K : Set V} (hK : IsCompact K)
    (hndG : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (G t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow G hΛG 0 1) (y 0))
    (hndH : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hΛH 0 1) (y 0))
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJe : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : Periodic Je 1) (hKW : univ ×ˢ K ⊆ W) (hJet : ∀ t, ∀ y ∈ K, ω.Tames (Je t y))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
        C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
        C * exp (-(κ * s)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwF : ∀ k z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
        (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z = 0)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (w k ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwu : TendstoLocallyUniformly w u l)
    (hdwu : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0)))
      (fderiv ℝ v) l) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))) p
        (areaMeasure univ cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))) p
        (areaMeasure univ cylindricalWeight)) l (𝓝 0) := by
  have hφ : ContDiff ℝ 1 (realChart positive.cylindricalEndLift) :=
    contDiff_realChart positive.contDiff_cylindricalEndLift
  -- Beyond the height `max R₁ (max r 2)`, the readings of the `w_k` lie in `K` and are Floer
  -- cylinders of `G` below the neck at `2 R_k` and of `H` beyond `2 R_k + 1`.
  have hlt {ζ : ℝ × ℝ} (hζ : max R₁ (max r 2) < ζ.1) := (le_max_right R₁ (max r 2)).trans_lt hζ
  have hre (ζ : ℝ × ℝ) : positive.endSign *
      (positive.endCoord (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift
        ζ))).re = ζ.1 := by
    rw [re_endCoord_realChart_cylindricalEndLift, endSign_positive, one_mul]
  -- The convergence of `u` and `v` to their orbits gives that of their loops and actions.
  obtain ⟨hux₀, hAux⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hGs.continuous (hu.comp hφ) hx (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) hux
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hGs.continuous hv hx (Real.tendsto_const_mul_exp_mul_atBot C hκ) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le hHs.continuous
      hv hxp (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) hvxp
  -- The neck and the end of the `w_k` are uniformly exponentially thin.
  obtain ⟨C', κ', hκ', ρ, hρ, hwx, hwxp⟩ :=
    exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
      hGs hG hW hJe hJeper hKW hJet hΛG hndG hHs hH hW hJe hJeper hKW hJet hΛH hndH hK hx hxper
      hxK hxp hxpper hxpK hu hv hux₀ hAux hAvx hvxp₀ hAvxp
      hR hw (R₁ := max R₁ (max r 2)) (S₀ := 1)
      (fun k ζ hζ _ ↦ hwK k ζ ((le_max_left R₁ (max r 2)).trans_lt hζ))
      (fun k ζ hζ _ ↦ hwK k ζ ((le_max_left R₁ (max r 2)).trans_lt hζ))
      (fun k ζ hζ hζ' ↦ isComplexLinearMap_comp_realChart_of_floerOperator_continuationPerturbation
        ω hG (hGs.of_le (by norm_num)) (hlt hζ) (funext fun y ↦
          continuationPerturbation_of_le (by rw [hre]; linarith) y) hJeq
        ((hw k).differentiable (by norm_num)) (hwF k))
      (fun k ζ hζ hζ' ↦ isComplexLinearMap_comp_realChart_of_floerOperator_continuationPerturbation
        ω hH (hHs.of_le (by norm_num)) (hlt hζ) (funext fun y ↦
          continuationPerturbation_of_add_one_le (by rw [hre]; linarith) y) hJeq
        ((hw k).differentiable (by norm_num)) (hwF k))
      hAwxp hwu hdwu hwv hdwv
  -- With the smaller rate and the larger constant, the orthonormal jets of `w_k - w_(R_k)` tend
  -- to zero in `Lᵖ`; the jet convergence asks for `deriv y t`, which is `X_{H_t}(y t)` along an
  -- orbit `y`.
  have hC : C ≤ max (max C C') 0 := le_max_of_le_left (le_max_left _ _)
  have hC' : C' ≤ max (max C C') 0 := le_max_of_le_left (le_max_right _ _)
  have hC₁ : 0 ≤ max (max C C') 0 := le_max_right _ 0
  exact eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd
    (C := max (max C C') 0) (κ := min κ κ') (T₁ := ρ) hpt (lt_min hκ hκ') hR
    ((ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hGs.of_le (by norm_num))
      hx).of_le (by norm_num)) hxper hu hv hvp
    (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu hwv hdwv
    ((hux.and (eventually_ge_atTop 0)).mono fun s hs t ht ↦ (hx t).deriv ▸
      (hs.1 t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC₁ (min_le_left _ _) hs.2))
    ((hvx.and (eventually_le_atBot 0)).mono fun s hs t ht ↦ (hx t).deriv ▸
      (hs.1 t ht).trans (mul_exp_mul_le_mul_exp_mul hC hC₁ (min_le_left _ _) hs.2))
    ((hvxp.and (eventually_ge_atTop 0)).mono fun s hs t ht ↦ (hxp t).deriv ▸
      (hs.1 t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC₁ (min_le_left _ _) hs.2))
    (hwx.mono fun k hk s hs t ht ↦ (hx t).deriv ▸
      (hk s hs t ht).trans
        (mul_exp_neg_mul_le_mul_exp_neg_mul hC' hC₁ (min_le_right _ _) (by linarith)))
    (hwxp.mono fun k hk s hs t ht ↦ (hxp t).deriv ▸
      (hk s hs t ht).trans
        (mul_exp_neg_mul_le_mul_exp_neg_mul hC' hC₁ (min_le_right _ _) (by linarith)))

namespace Continuation

/-- **PSS planes with a continuation neck converging to a broken configuration are glued
solutions.** Let `2 < p < ∞`. Let `G` and `H` be `C³` Hamiltonians of period one in time whose
Hamiltonian vector fields have globally Lipschitz suspensions, `J_e(t)` a family of almost complex
structures of period one, `C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a compact set `K` in
which every one-periodic orbit of `G` and of `H` is nondegenerate, and `J` structures on the plane
equal to `J_e(t)` at `φ(s, t)` for `s > r`, where `φ` is the end lift of the positive plane. Let
`x` be a one-periodic orbit of `G` and `x₊` one of `H`, both in `K`. Let `u` be a `C²` solution on
the plane of the Floer equation of the perturbation of the plane given by `G`, and `v` a `C²`
continuation cylinder from `G` to `H` of period one in `t`, such that in `C¹`, at the rate
`C e^{-κ |s|}`, the reading of `u` in `φ` converges to `x` as `s → ∞` and `v` converges to `x` as
`s → -∞` and to `x₊` as `s → ∞`. Let the remaining hypotheses of the surjectivity of gluing
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation`
hold, among them right inverses of norm at most `C₁` of the linearized operators along the
pre-glued planes `w_R = preglueEnd x u v R` of the data `K_R` with the continuation neck at `2R`.

Let `R_k → ∞` and `w_k` be `C³` solutions on the plane of the Floer equation of `K_(R_k)`, whose
readings in `φ` beyond a height `R₁` lie in `K`, such that `w_k → u` in `C¹` locally uniformly, the
translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly, and for all large `k`
the actions of the loops of the readings of `w_k` tend to `A_H(x₊)` as `s → ∞`.

Then there is `δ > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_(w_(R_k))` of
`K_(R_k)` along the pre-glued plane, of norm at most `C₁`. The class `ξ ∈ W^{1,p}(ℂ)` of the
orthonormal jet of `w_k - w_(R_k)` has norm at most `ε`, its kernel component
`ξ - Q (D_(w_(R_k)) ξ)` has norm at most `ε`, `w_(R_k) + ξ` solves the Floer equation of `K_(R_k)`
in the orthonormal frame, and `ξ` is the only such solution of norm at most `δ` with that kernel
component. For `ε ≤ δ / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `δ / 2`. -/
theorem exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 3 (uncurry G)) (hHs : ContDiff ℝ 3 (uncurry H))
    {ΛG ΛH : ℝ≥0} (hΛG : LipschitzWith ΛG (ω.timeDependentHamiltonianSuspension G))
    (hΛH : LipschitzWith ΛH (ω.timeDependentHamiltonianSuspension H)) {K : Set V} (hK : IsCompact K)
    (hndG : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (G t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow G hΛG 0 1) (y 0))
    (hndH : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hΛH 0 1) (y 0))
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJe : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : Periodic Je 1) (hKW : univ ×ˢ K ⊆ W) (hJet : ∀ t, ∀ y ∈ K, ω.Tames (Je t y))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
        C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
        C * exp (-(κ * s)))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJ1 : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    {CJ : ℝ} {KJ LG MJ NG : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith MJ (J' z))
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ LG) (hG'L : ∀ R z, LipschitzWith NG (G' R z)) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwF : ∀ k z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
        (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z = 0)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (w k ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwu : TendstoLocallyUniformly w u l)
    (hdwu : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0)))
      (fderiv ℝ v) l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p,
        (ω.floerConformalW1pOperator univ cylindricalWeight p
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V univ cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight))
              =ᵐ[(areaMeasure univ cylindricalWeight)]
            orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V univ cylindricalWeight p, ‖η‖ ≤ δ →
            (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
                (J z (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueEnd x u v (R k)) ξ) →
            η = ξ := by
  -- The orthonormal jets of `w_k - w_(R_k)` tend to zero in `Lᵖ`.
  obtain ⟨hwj, hwlim⟩ :=
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_continuation ω hG hH hGs
      hHs hΛG hΛH hK hndG hndH hW hJe hJeper hKW hJet hJeq hx hxper hxK hxp hxpper hxpK
      (hu.of_le one_le_two) (hv.of_le one_le_two) hvp hκ hux hvx hvxp hpt hR hw hwF hwK hAwxp hwu
      hdwu hwv hdwv
  -- The separate `C⁰` and `C¹` bounds of the surjectivity of gluing.
  refine exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_continuation
    ω hG hH (hGs.of_le (by norm_num)) (hHs.of_le (by norm_num)) hJeq hx hxper hu huF hv hvp hvF hκ
    (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
    (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
    (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
    (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
    huB hvB hp hpt hJ1 hJC hJ hJ'K hJ'L hG' hG'K hG'L hQ hR (fun k ↦ (hw k).of_le (by norm_num))
    hwF hwj hwlim

/-- **PSS planes with a continuation neck converging to a broken configuration are glued
solutions, for regular pieces.** Under the hypotheses of
`TauCeti.Floer.PSSPlane.Continuation.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`, with
essentially bounded coefficients of the linearized operators along `u` and `v`, suppose instead of
uniformly bounded right inverses along the pre-glued planes `w_R = preglueEnd x u v R` that `u` and
`v` are regular: the linearized operators `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of the plane
perturbation of `G` in the cylindrical metric and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` of the
continuation cylinder have bounded right inverses.

Let `R_k → ∞` and `w_k` be solutions of the Floer equation of the data `K_(R_k)` with the
continuation neck at `2R_k`, converging to the broken configuration `(u, v)` as in that theorem.
Then there are `C₁` and `δ > 0` such that for every `ε > 0` and every large `k` the following holds
for some right inverse `Q` of `D_(w_(R_k))` of norm at most `C₁`. The class `ξ ∈ W^{1,p}(ℂ)` of the
orthonormal jet of `w_k - w_(R_k)` has norm at most `ε`, its kernel component
`ξ - Q (D_(w_(R_k)) ξ)` has norm at most `ε`, `w_(R_k) + ξ` solves the Floer equation of `K_(R_k)`
in the orthonormal frame, and `ξ` is the only such solution of norm at most `δ` with that kernel
component: `w_k` is eventually a glued solution.

The right inverses along `w_R` are those of `TauCeti.Floer.PSSPlane.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation`; the end
structures `J_e(t)` are `C¹` because `J` is and agrees with them far out on the end. This is the
surjectivity counterpart of `TauCeti.Floer.PSSPlane.`
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation_of_regular`. -/
theorem exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 3 (uncurry G)) (hHs : ContDiff ℝ 3 (uncurry H))
    {ΛG ΛH : ℝ≥0} (hΛG : LipschitzWith ΛG (ω.timeDependentHamiltonianSuspension G))
    (hΛH : LipschitzWith ΛH (ω.timeDependentHamiltonianSuspension H)) {K : Set V} (hK : IsCompact K)
    (hndG : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (G t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow G hΛG 0 1) (y 0))
    (hndH : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hΛH 0 1) (y 0))
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJe : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : Periodic Je 1) (hKW : univ ×ˢ K ⊆ W) (hJet : ∀ t, ∀ y ∈ K, ω.Tames (Je t y))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
        C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
        C * exp (-(κ * s)))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJ1 : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    {CJ : ℝ} {KJ LG MJ NG : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith MJ (J' z))
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ LG) (hG'L : ∀ R z, LipschitzWith NG (G' R z))
    {Qu : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v).comp Qv = ContinuousLinearMap.id ℝ _)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwF : ∀ k z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
        (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z = 0)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (w k ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwu : TendstoLocallyUniformly w u l)
    (hdwu : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0)))
      (fderiv ℝ v) l) :
    ∃ C₁ δ : ℝ, 0 < δ ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p,
        (ω.floerConformalW1pOperator univ cylindricalWeight p
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V univ cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight))
              =ᵐ[(areaMeasure univ cylindricalWeight)]
            orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V univ cylindricalWeight p, ‖η‖ ≤ δ →
            (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
                (J z (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.continuationPerturbation G H (2 * (R k))
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueEnd x u v (R k)) ξ) →
            η = ξ := by
  have hJeq' (ζ : ℝ × ℝ) (hζ : max (r + 1) 2 ≤ ζ.1) :=
    hJeq ζ (by linarith [le_max_left (r + 1) 2])
  -- The regular pieces give uniformly bounded right inverses along the pre-glued planes; the end
  -- family `J_e` is as regular as `J`, since it is `J` beyond the height `r`.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation ω hG hH
      (hGs.of_le (by norm_num)) (hHs.of_le (by norm_num))
      (contDiff_uncurry_endStructure_of_eq hJeq hJ1) hJ1 (le_max_right (r + 1) 2) hJeq' hx hxper
      (hu.of_le one_le_two) (fun ζ _ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _))
      (hv.of_le one_le_two) hvp hvF hvBv hκ
      (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
      (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
      (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
      (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
      hM hp.le hpt hQu hQv
  exact ⟨C₁,
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto
    ω hG hH hGs hHs hΛG hΛH hK hndG hndH hW hJe hJeper hKW hJet hJeq hx hxper hxK hxp hxpper hxpK hu
    huF hv hvp hvF hκ hux hvx hvxp huB hvB hp hpt hJ1 hJC hJ hJ'K hJ'L hG' hG'K hG'L hQ hR hw hwF
    hwK hAwxp hwu hdwu hwv hdwv⟩

end Continuation

end TauCeti.Floer.PSSPlane
