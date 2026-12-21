/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.ThinNeck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds

/-!
# Thin necks near a sphere with moving input ends broken at an end

A sphere with moving input ends has input ends at the centers `c i`, of nonzero scales `a i`, and
an output end at `∞`. In real coordinates it is the plane minus the centers,
`U = TauCeti.Floer.movingEndsDomain c`, and its ends `e : Option ι` are read in the charts
`ψ_e = TauCeti.Floer.movingEndChart c a e`: the positive end chart `φ'_∞` of the output end
(`e = none`) and `ψ_i = A_i ∘ φ'_0`, `A_i(w) = c_i + a_i w`, of the input end `i`. The members of
the associativity family of the pair-of-pants product live on such spheres, and its
one-dimensional moduli spaces break off Floer cylinders at the four ends.

Let maps `w_k`, `C³` on `U`, converge to a configuration broken at the end `e₀` at an orbit `x`
into a Floer cylinder `v` from `x` to `x₊`, with gluing parameters `R_k → ∞`: `w_k → u` in `C¹`,
locally uniformly on `U`, and the translates `w_k(ψ_{e₀}(s + 2R_k, t))` converge to `v` in `C¹`,
locally uniformly. Suppose that the readings `w_k ∘ ψ_e` solve the Floer equations of the end
data beyond a height `R₁` with values in a compact set `K` on which every one-periodic orbit of the
end Hamiltonians is nondegenerate, and that no energy is lost at the ends: the actions of the loops
converge to those of the asymptotic orbits.

This file proves that one choice of constants `C`, `κ > 0` and `ρ ≥ 0` then gives, for all large
`k`, the bounds `C e^{-κ (R_k - |s - R_k|)}` on the neck of the end `e₀`, `C e^{-κ (s - 2 R_k)}`
beyond it, and `C e^{-κ s}` on every other end
(in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`).
These are the exponential neck and end bounds which the convergence of the orthonormal jets of
`w_k - w_{R_k}` near a sphere with moving input ends takes as hypotheses, in the namespace
`TauCeti.Floer`, at the output end
(`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`) and at an
input end
(`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds`).
It is the counterpart on a sphere with moving input ends of the bounds near a broken pair of pants,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.

When the discs `|w - c i| < |a i| / 2` are pairwise disjoint and lie in the disc
`|w| ≤ 2 exp (2π)`, as along the associativity family, every chart `ψ_e` maps the half-plane
`s > 1` into `U` (`TauCeti.Floer.movingEndChart_mem_of_one_lt`), is smooth
(`TauCeti.Floer.contDiff_movingEndChart`) and has period one in `t`
(`TauCeti.Floer.movingEndChart_add_one`). The theorem is the reading in these charts of the bounds
for maps converging to a broken configuration read in any end charts,
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto` of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.ThinNeck`: the end `e₀` has a thin neck and
a thin end beyond it (`eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`), and
the other ends are thin (`eventually_eventually_forall_norm_comp_sub_le_and_integral_le`), and the
decay of half-cylinders of small energy near a nondegenerate orbit turns the thinness into the
exponential bounds. Its counterpart from thin necks and ends, rather than from convergence, is
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin` of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.APriori`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
-/

public section

open Filter Set Function Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- **Uniform neck and end bounds near a sphere with moving input ends broken at an end.** Let
`c a : ι → ℂ`, for a finite type `ι`, be the centers and nonzero scales of the input ends of a
sphere with moving input ends, with pairwise disjoint discs `|w - c i| < |a i| / 2` in the disc
`|w| ≤ 2 exp (2π)`, on the plane `U` minus the centers, and read every end `e` in its chart
`ψ_e = TauCeti.Floer.movingEndChart c a e`. Let `H_e` be `C³` Hamiltonians and `J_e(t, y)` almost
complex structures of period one, `C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a compact set
`K`, with the suspension of every `X_{H_e}` globally Lipschitz and every one-periodic orbit of every
`H_e` in `K` nondegenerate. Let `x`, `x₊` be one-periodic orbits of `H_{e₀}` in `K` and `y_e` one of
`H_e` in `K` for every end `e ≠ e₀`. Let `u` be a `C¹` map on `U` whose readings `u ∘ ψ_e` converge
to `x` and to the `y_e` at `t = 0` and in action, and `v` a `C¹` map whose loops have actions
tending to `A_H(x)` as `s → -∞` and to `A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`. Let `w_k` be
maps `C³` on `U` whose readings `w_k ∘ ψ_e` beyond the height `R₁` lie in `K` and solve the Floer
equations of `(J_e, H_e)`, with actions tending to `A_H(x₊)` along `e₀` and to `A_H(y_e)` along
every other end `e`, and `R_k → ∞`, such that `w_k → u` in `C¹` locally uniformly on `U` and the
translates `w_k(ψ_{e₀}(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`
of the end `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on the end `e₀`, and
`C e^{-κ s}` to that over `y_e` for `s ≥ ρ` on every end `e ≠ e₀`. -/
theorem
    exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {ι : Type*} [Finite ι] {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {ι' : Type*} {l : Filter ι'} [l.IsCountablyGenerated] {H : Option ι → ℝ → V → ℝ}
    {J : Option ι → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ e, ContDiff ℝ 3 (uncurry (H e))) (hHper : ∀ e, Periodic (H e) 1) (hW : IsOpen W)
    (hJ : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ e, Periodic (J e) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ e t, ∀ y ∈ K, ω.Tames (J e t y)) {L : Option ι → ℝ≥0}
    (hL : ∀ e, LipschitzWith (L e) (ω.timeDependentHamiltonianSuspension (H e)))
    (hnd : ∀ e, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H e t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H e) (hL e) 0 1) (y 0))
    (e₀ : Option ι) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H e₀ t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H e₀ t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Option ι → ℝ → V}
    (hy : ∀ e ≠ e₀, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hyper : ∀ e ≠ e₀, Periodic (y e) 1) (hyK : ∀ e ≠ e₀, ∀ t, y e t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (movingEndsDomain c)) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ (u ∘ movingEndChart c a e₀) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto
      (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ (u ∘ movingEndChart c a e₀) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) x)))
    (huy : ∀ e ≠ e₀, Tendsto (fun s ↦ (u ∘ movingEndChart c a e) (s, 0)) atTop (𝓝 (y e 0)))
    (hAuy : ∀ e ≠ e₀, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (u ∘ movingEndChart c a e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (H e₀) x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) xp)))
    {w : ι' → ℝ × ℝ → V} {R : ι' → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c))
    {R₁ : ℝ} (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ movingEndChart c a e) ζ ∈ K)
    (hwF : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J e ζ.2 ((w k ∘ movingEndChart c a e) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ movingEndChart c a e) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ (w k ∘ movingEndChart c a e₀) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) xp)))
    (hAwy : ∀ e ≠ e₀, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (w k ∘ movingEndChart c a e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ movingEndChart c a e₀) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ movingEndChart c a e₀) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e₀) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e₀) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e₀) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e₀) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - 2 * R k)))) ∧
      (∀ e ≠ e₀, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤ C * Real.exp (-(κ * s))) :=
  have hψU {e : Option ι} {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
      movingEndChart c a e ζ ∈ movingEndsDomain c :=
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hζ
  exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    (E := {e | e ≠ e₀}) (Set.toFinite _) (isOpen_movingEndsDomain c)
    (contDiff_movingEndChart c a e₀) (fun _ ↦ hψU) (movingEndChart_add_one c a e₀)
    (fun e _ ↦ contDiff_movingEndChart c a e) (fun _ _ _ ↦ hψU)
    (fun e _ ↦ movingEndChart_add_one c a e) (fun e _ ↦ hH e) (fun e _ ↦ hHper e) hW
    (fun e _ ↦ hJ e) (fun e _ ↦ hJper e) hK hKW (fun e _ ↦ hJt e) (fun e _ ↦ hL e)
    (fun e _ ↦ hnd e) hx hxper hxK hxp hxpper hxpK hy hyper hyK hu hv hux hAux huy hAuy hAvx hvxp
    hAvxp hR hw (hwK e₀) (hwF e₀) (fun e _ ↦ hwK e) (fun e _ ↦ hwF e) hAwxp hAwy hwu hdwu hwv hdwv

end TauCeti.SymplecticForm
