/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Surjectivity
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport

/-!
# PSS planes converging to a broken PSS plane are glued solutions

Let `w_k` be Floer planes on the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, for
Floer data `(J, K_s, K_t)` which far out on the end, read in the end lift
`φ(s, t) = exp (2π (s + i t))` (`TauCeti.Floer.PSSPlane.cylindricalEndLift`), are a family
`J_e(t)` of almost complex structures and the perturbation of the plane given by a Hamiltonian `H`
(`TauCeti.Floer.PSSPlane.perturbation`). Suppose that the `w_k` converge to a plane `u` broken at
an orbit `x` of `H` into a Floer cylinder `v` from `x` to an orbit `x₊`, with gluing parameters
`R_k → ∞`: `w_k → u` in `C¹` locally uniformly, the translates `w_k(φ(s + 2R_k, t))` converge to `v`
in `C¹` locally uniformly, and no energy is lost at the end, where the loops of `w_k` have actions
tending to `A_H(x₊)`. Suppose finally that `u` and `v` converge exponentially in `C¹` to their
asymptotic orbits, as Floer solutions with nondegenerate asymptotic orbits do. This is how a
sequence of Floer planes converges to a PSS plane with a Floer cylinder broken off its end, the
boundary points of the one-dimensional moduli spaces of PSS planes.

**The a priori estimate.** For `1 ≤ p < ∞` the orthonormal jets of the differences
`w_k - w_{R_k}`, for the pre-glued planes `w_{R_k} = TauCeti.Floer.PSSPlane.preglueEnd x u v R_k`,
eventually lie in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ` of the plane, and their `Lᵖ`
norms tend to zero (`TauCeti.Floer.PSSPlane.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`). The estimate is
stated for maps whose readings `w_k ∘ φ` solve, beyond a height, the Floer equation of a
Hamiltonian `H₋` below the neck at `2 R_k` and that of `H₊` beyond it, so that it also covers PSS
planes with a continuation neck, where `v` is a continuation cylinder from `H₋` to `H₊`
(`TauCeti.Floer.PSSPlane.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_continuation`).
It combines two steps.

* **Thin necks.** The neck between `u` and `v` and the end beyond `v` are uniformly
  exponentially thin, once the limits of `u` and `v` at their ends are known at `t = 0` and in
  action, which the exponential convergence gives
  (`TauCeti.Floer.PSSPlane.`
  `exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`).
* **Convergence of the jets.** With one constant and one rate for these bounds and for the
  convergence of `u` and `v`, the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`
  (`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`).

**Surjectivity of gluing.** Beyond the height where the data `(J, K_s, K_t)` are those of the end,
the readings of Floer planes solve the Floer equation `∂_s v + J_e(t) (∂_t v - X_{H_t}(v)) = 0` of
the cylinder (`TauCeti.Floer.PSSPlane.`
`isComplexLinearMap_perturbedFDeriv_comp_realChart_of_floerOperator_eq_zero`), so the a priori
estimate applies with `H₋ = H₊ = H`. With right inverses of the linearized operators along `w_R`
bounded uniformly in `R`, the surjectivity of gluing for PSS planes (`TauCeti.Floer.PSSPlane.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`) then says
that the `w_k` are eventually the solutions that the gluing construction attaches to small kernel
elements (`TauCeti.Floer.PSSPlane.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`).

**Regular pieces.** For the data `(J, K_s, K_t)` of the PSS plane itself, with `K_s`, `K_t` the
perturbation of the plane given by `H`, the uniformly bounded right inverses hold when `u` and `v`
are regular: if `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded
right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`
(`TauCeti.Floer.PSSPlane.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`).
So Floer planes converging to a PSS plane with a Floer cylinder broken off its end, both regular,
are eventually glued solutions, with no hypothesis on the operators along the pre-glued planes
(`TauCeti.Floer.PSSPlane.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular`).
Its counterpart for existence is that the gluing construction produces solutions near the pre-glued
planes of regular pieces
(`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`).

These are the PSS-plane counterparts of the theorems for pairs of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Limit`. The target is a symplectic vector
space, and the end lift is that of the positive plane.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`: the orthonormal
  jets of `w_k - w_{R_k}` tend to zero in `Lᵖ(ℂ, ρ ds dt)`.
* `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`:
  Floer planes converging to a broken PSS plane are eventually glued solutions.
* `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular`:
  the same when `u` and `v` are regular, without a hypothesis on the operators along `w_R`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **The a priori estimate for Floer planes converging to a broken PSS plane.** Let `H₋`, `H₊` be
`C³` Hamiltonians of period one in time whose Hamiltonian vector fields have globally Lipschitz
suspensions, and `J_e(t)` a family of almost complex structures of period one, `C²` on an open set
`W ⊇ ℝ × K` and tamed by `ω` on a compact set `K` in which every one-periodic orbit of `H₋` and of
`H₊` is nondegenerate. Let `x` be a one-periodic orbit of `H₋` and `x₊` one of `H₊`, both in `K`.
Let `u` be a `C¹` map on the plane and `v` a `C¹` cylinder of period one in `t` such that in `C¹`,
at the rate `C e^{-κ |s|}`, the reading of `u` in the end lift `φ` of the positive plane converges
to `x` as `s → ∞` and `v` converges to `x` as `s → -∞` and to `x₊` as `s → ∞`. Let `R_k → ∞` and
`w_k` be `C³` maps on the plane whose readings `w_k ∘ φ` lie in `K` beyond a height `R₁` and there
solve the Floer equation of `(J_e, H₋)` at the heights `s < 2 R_k - S₀` and that of `(J_e, H₊)` at
the heights `s > 2 R_k + S₀`, such that `w_k → u` in `C¹` locally uniformly, the translates
`w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly, and for all large `k` the actions
of the loops of the readings of `w_k` tend to `A_{H₊}(x₊)` as `s → ∞`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the pre-glued planes
`w_{R_k} = preglueEnd x u v R_k`, eventually lie in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ`
of the plane, and their `Lᵖ` norms tend to zero. Unlike
`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`, no
bound on the neck and the end of `w_k` is assumed: it follows from the convergence and the actions
at the end. Floer planes of the data of a PSS plane are the case `H₋ = H₊`, and those of a PSS plane
with a continuation neck at `2 R_k` the case `S₀ = 1`
(`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_continuation`); the equations
of the readings follow from those of the planes by
`isComplexLinearMap_perturbedFDeriv_comp_realChart_of_floerOperator_eq_zero`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto
    (ω : SymplecticForm V) {Hm Hp : ℝ → V → ℝ} (hHm : Periodic Hm 1)
    (hHp : Periodic Hp 1) (hHms : ContDiff ℝ 3 (uncurry Hm)) (hHps : ContDiff ℝ 3 (uncurry Hp))
    {Λm Λp : ℝ≥0} (hΛm : LipschitzWith Λm (ω.timeDependentHamiltonianSuspension Hm))
    (hΛp : LipschitzWith Λp (ω.timeDependentHamiltonianSuspension Hp)) {K : Set V}
    (hK : IsCompact K)
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hΛm 0 1) (y 0))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hΛp 0 1) (y 0))
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJe : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : Periodic Je 1) (hKW : univ ×ˢ K ⊆ W) (hJet : ∀ t, ∀ y ∈ K, ω.Tames (Je t y))
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
        C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
        C * exp (-(κ * s)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k)) {R₁ S₀ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hwFm : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ζ.1 < 2 * R k - S₀ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Je ζ.2 ((w k ∘ realChart positive.cylindricalEndLift) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2)
          (w k ∘ realChart positive.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwFp : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → 2 * R k + S₀ < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Je ζ.2 ((w k ∘ realChart positive.cylindricalEndLift) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2)
          (w k ∘ realChart positive.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hp
        (fun t ↦ (w k ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hp xp)))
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
  -- The convergence of `u` and `v` to their orbits gives that of their loops and actions.
  obtain ⟨hux₀, hAux⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHms.continuous (hu.comp hφ) hx (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) hux
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHms.continuous hv hx (Real.tendsto_const_mul_exp_mul_atBot C hκ) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le hHps.continuous
      hv hxp (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) hvxp
  -- The neck and the end of the `w_k` are uniformly exponentially thin.
  obtain ⟨C', κ', hκ', ρ, hρ, hwx, hwxp⟩ :=
    exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
      hHms hHm hW hJe hJeper hKW hJet hΛm hndm hHps hHp hW hJe hJeper hKW hJet hΛp hndp hK hx hxper
      hxK hxp hxpper hxpK hu hv hux₀ hAux hAvx hvxp₀ hAvxp hR hw (fun k ζ hζ _ ↦ hwK k ζ hζ)
      (fun k ζ hζ _ ↦ hwK k ζ hζ) hwFm hwFp hAwxp hwu hdwu hwv hdwv
  -- With the smaller rate and the larger constant, the orthonormal jets of `w_k - w_{R_k}` tend
  -- to zero in `Lᵖ`; the jet convergence asks for `deriv y t`, which is `X_{H_t}(y t)` along an
  -- orbit `y`.
  have hC : C ≤ max (max C C') 0 := le_max_of_le_left (le_max_left _ _)
  have hC' : C' ≤ max (max C C') 0 := le_max_of_le_left (le_max_right _ _)
  have hC₁ : 0 ≤ max (max C C') 0 := le_max_right _ 0
  exact eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd
    (C := max (max C C') 0) (κ := min κ κ') (T₁ := ρ) hpt (lt_min hκ hκ') hR
    ((ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHms.of_le (by norm_num))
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

/-- **Floer planes converging to a broken PSS plane are glued solutions.** Let `2 < p < ∞`. Let `H`
be a `C³` Hamiltonian of period one in time whose Hamiltonian vector field has a globally Lipschitz
suspension, `J_e(t)` a family of almost complex structures of period one, `C²` on an open set
`W ⊇ ℝ × K` and tamed by `ω` on a compact set `K` in which every one-periodic orbit of `H` is
nondegenerate, and `(J, K_s, K_t)` Floer data on the plane equal at `φ(s, t)`, for `s > r`, to
`J_e(t)` and the perturbation of the plane given by `H`, where `φ` is the end lift of the positive
plane. Let `x` and `x₊` be one-periodic orbits of `H` in `K`. Let `u` be a `C²` solution on the
plane of the Floer equation of `(J, K_s, K_t)` and `v` a `C²` Floer cylinder of `(J_e, H)` of period
one in `t`, such that in `C¹`, at the rate `C e^{-κ |s|}`, the reading of `u` in `φ` converges to
`x` as `s → ∞` and `v` converges to `x` as `s → -∞` and to `x₊` as `s → ∞`. Let the remaining
hypotheses of the surjectivity of gluing
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd` hold, among
them right inverses of norm at most `C₁` of the linearized operators `D_{w_R}` along the pre-glued
planes `w_R = preglueEnd x u v R`, for every large `R`.

Let `R_k → ∞` and `w_k` be `C³` solutions on the plane of the Floer equation of `(J, K_s, K_t)`,
whose readings in `φ` beyond a height `R₁` lie in `K`, such that `w_k → u` in `C¹` locally
uniformly, the translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly, and for
all large `k` the actions of the loops of the readings of `w_k` tend to `A_H(x₊)` as `s → ∞`.

Then there is `δ > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of `D_{w_{R_k}}` of norm at most `C₁`. The class
`ξ ∈ W^{1,p}(ℂ)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel
component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation in
the orthonormal frame, and `ξ` is the only such solution of norm at most `δ` with that kernel
component. For `ε ≤ δ / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `δ / 2`. -/
theorem
    exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    {ΛH : ℝ≥0} (hΛH : LipschitzWith ΛH (ω.timeDependentHamiltonianSuspension H))
    {K : Set V} (hK : IsCompact K)
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hΛH 0 1) (y 0))
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJe : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : Periodic Je 1) (hKW : univ ×ˢ K ⊆ W) (hJet : ∀ t, ∀ y ∈ K, ω.Tames (Je t y))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKst : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
        C * exp (-(κ * s)))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hGc : Continuous (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwF : ∀ k z,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w k) z = 0)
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
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V univ cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight))
              =ᵐ[areaMeasure univ cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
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
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                  (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd x u v (R k)) ξ) →
            η = ξ := by
  -- Beyond the height `max R₁ (max r 2)`, the readings of the `w_k` lie in `K` and are Floer
  -- cylinders of `H`.
  have hlt {ζ : ℝ × ℝ} (hζ : max R₁ (max r 2) < ζ.1) := (le_max_right R₁ (max r 2)).trans_lt hζ
  have hr {ζ : ℝ × ℝ} (hζ : max R₁ (max r 2) < ζ.1) := (le_max_left r 2).trans_lt (hlt hζ)
  have hwF' (k : ι) (ζ : ℝ × ℝ) (hζ : max R₁ (max r 2) < ζ.1) :=
    isComplexLinearMap_perturbedFDeriv_comp_realChart_of_floerOperator_eq_zero hH
      (hHs.of_le (by norm_num)) ((le_max_right r 2).trans_lt (hlt hζ)).le (hJeq ζ (hr hζ))
      (hKst ζ (hr hζ)).1 (hKst ζ (hr hζ)).2 ((hw k).differentiable (by norm_num) _) (hwF k _)
  -- So the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`.
  obtain ⟨hwj, hwlim⟩ :=
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto ω hH hH hHs hHs
      hΛH hΛH hK hnd hnd hW hJe hJeper hKW hJet hx hxper hxK hxp hxpper hxpK (hu.of_le one_le_two)
      (hv.of_le one_le_two) hvp hκ hux hvx hvxp hpt hR hw (R₁ := max R₁ (max r 2)) (S₀ := 0)
      (fun k ζ hζ ↦ hwK k ζ ((le_max_left R₁ (max r 2)).trans_lt hζ))
      (fun k ζ hζ _ ↦ hwF' k ζ hζ) (fun k ζ hζ _ ↦ hwF' k ζ hζ) hAwxp hwu hdwu hwv hdwv
  -- The end family `J_e` is continuous, since it is `J` far out on the end.
  have hJec := (contDiff_uncurry_endStructure_of_eq hJeq (contDiff_zero.2 hJc)).continuous
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  have hval {a b c : ℝ} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c := by linarith
  have hder {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c := by linarith
  exact exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd ω hH
    (hHs.of_le (by norm_num)) hJeq hKst hJec hx hxper hu huF hv hvp hvF hκ
    (hux.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
    (hux.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _))
    (hvx.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
    (hvx.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _))
    huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ hR
    (fun k ↦ (hw k).of_le (by norm_num)) hwF hwj hwlim

/-- **Floer planes converging to a broken PSS plane are glued solutions, for regular pieces.** Let
the Floer data be those of the PSS plane: structures `J` on the plane, of class `C¹` jointly in the
domain point and the target point, equal at `φ(s, t)`, for `s > r`, to the family `J_e(t)` of the
end, and the perturbation of the plane given by `H`. Under the hypotheses of
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`
on `H`, `J_e`, `K`, the broken plane `(u, v)` and the planes `w_k`, with essentially bounded
coefficients of the linearized operators along `u` and `v`, suppose instead of uniformly bounded
right inverses along the pre-glued planes `w_R = preglueEnd x u v R` that `u` and `v` are regular:
the linearized operators `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` of the cylindrical metric and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses.

Then there are `C₁` and `δ > 0` such that for every `ε > 0` and every large `k` the following holds
for some right inverse `Q` of `D_{w_{R_k}}` of norm at most `C₁`. The class `ξ ∈ W^{1,p}(ℂ)` of the
orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation in the
orthonormal frame, and `ξ` is the only such solution of norm at most `δ` with that kernel component.
For `ε ≤ δ / 2`, `w_k` is thus the solution that the gluing construction attaches to a kernel
element of norm at most `δ / 2`. The right inverses along `w_R` are those of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`. -/
theorem
    exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    {ΛH : ℝ≥0} (hΛH : LipschitzWith ΛH (ω.timeDependentHamiltonianSuspension H))
    {K : Set V} (hK : IsCompact K)
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hΛH 0 1) (y 0))
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJe : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : Periodic Je 1) (hKW : univ ×ˢ K ⊆ W) (hJet : ∀ t, ∀ y ∈ K, ω.Tames (Je t y))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
        C * exp (-(κ * s)))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {Bv : ℝ} (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₁ : ContDiff ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z)
        (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    {Qu : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwF : ∀ k z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z = 0)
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
            (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V univ cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight))
              =ᵐ[areaMeasure univ cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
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
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z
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
                  (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
                  z
                  (preglueEnd x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueEnd x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueEnd x u v (R k)) ξ) →
            η = ξ := by
  -- The end family `J_e` is as regular as `J`, and `J` is `J_e` beyond the height `max (r + 1) 2`.
  have hJe₁ := contDiff_uncurry_endStructure_of_eq hJeq hJ₁
  have hJeq' (ζ : ℝ × ℝ) (hζ : max (r + 1) 2 ≤ ζ.1) :=
    hJeq ζ (by linarith [le_max_left (r + 1) 2])
  -- The perturbation of the plane is `C²` jointly in the domain point and the target point.
  have hKs₂ : ContDiff ℝ 2
      (uncurry fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1) :=
    contDiff_uncurry_perturbation hH (hHs.of_le (by norm_num)) 1
  have hKt₂ : ContDiff ℝ 2
      (uncurry fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) :=
    contDiff_uncurry_perturbation hH (hHs.of_le (by norm_num)) Complex.I
  -- So the continuity hypotheses of the surjectivity of gluing follow from the regularity of the
  -- data.
  have hρ := hasBoundedGeometry_cylindricalWeight
  have hGc : Continuous (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I))) := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder isOpen_univ hJ₁.contDiffOn hKs₂.contDiffOn
        hKt₂.contDiffOn).continuousOn
  obtain ⟨hJ'c, hG'c⟩ := ω.continuous_fderiv_structure_and_floerConformalZerothOrder
    continuous_cylindricalWeight (fun z ↦ isWeight_cylindricalWeight.pos z (mem_univ _)) hJ₁ hKs₂
    hKt₂ hJ hG
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  have hval {a b c : ℝ} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c := by linarith
  have hder {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c := by linarith
  -- The regular pieces give uniformly bounded right inverses along the pre-glued planes.
  obtain ⟨C₁, hQ⟩ := exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd ω
    hH (hHs.of_le (by norm_num)) hJe₁ hJ₁ (le_max_right (r + 1) 2) hJeq' hx hxper
    (hu.of_le one_le_two) (fun ζ _ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _))
    (hv.of_le one_le_two) hvp hvF hvBv hκ
    (hux.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
    (hux.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _))
    (hvx.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
    (hvx.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _)) hM hp.le hpt hQu hQv
  exact ⟨C₁,
    exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto
      ω hH hHs hΛH hK hnd hW hJe hJeper hKW hJet hJeq (fun _ _ ↦ ⟨rfl, rfl⟩) hx hxper hxK hxp
      hxpper hxpK hu huF hv hvp hvF hκ hux hvx hvxp huB hvB hp hpt hJ₁.continuous hGc hJ'c hG'c
      hJC hJ hJ'K hJ'L hG hG'K hG'L
      (fun z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hKs₂ z y)
      (fun z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hKt₂ z y) hQ hR hw
      hwF hwK hAwxp hwu hdwu hwv hdwv⟩

end TauCeti.Floer.PSSPlane
