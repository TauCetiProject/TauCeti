/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Topology.Separation.Basic

/-!
# Exponential convergence at the ends of spheres with moving input ends in a manifold

A sphere with moving input ends is the plane minus the centres `c i` of its input ends, with
nonzero scales `a i`, read through their end lifts `z ↦ c i + a i φ₀(z)`, and an output end at `∞`,
read through `φ_∞`. It is the domain of the associativity family of the pair-of-pants product. On
a closed manifold `M`, a finite-energy Floer solution along one of these ends converges to a
`1`-periodic orbit when the orbits of the end Hamiltonian are nondegenerate
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds.Closed`). This file shows that, at
a nondegenerate orbit lying in a symplectic chart and for almost complex structures that are
cylindrical on the end, the convergence is exponentially fast in `C¹`, as it is at the ends of a
pair of pants (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold`).

The chart is a smooth partial diffeomorphism `φ` from `M` onto an open subset of a
finite-dimensional inner product space `V` with a constant symplectic form `ω₀`, pulling `ω₀` back
to `ω` on a compact set `B ⊆ φ.source` that contains the end, and reading the end Hamiltonian as a
Hamiltonian `F` on `V` and the end structures as a `C²` family `J'` on `V`. If every `1`-periodic
orbit of `F` in `φ(B)` is nondegenerate, then for an input end of centre `c` and scale `a`

`‖φ(u(c + a φ₀(s + i t))) - y(t)‖ + ‖d(φ ∘ u ∘ (c + a φ₀))(s, t) - dt ⊗ X_{F(t)}(y(t))‖`

is at most `C exp (-κ s)` for a `1`-periodic orbit `y` of `F`, some `κ > 0` and `C`, all large `s`
and all `t`; at the output end the same holds for `u(φ_∞(-s + i t))`. These are the asymptotic
conditions under which the ends of a member of the associativity family lie in the exponentially
weighted spaces of its linearized operator, read in the chart, and can be pre-glued to Floer
cylinders.

**Proof.** Every end is the end of a puncture `q` of the pair of pants read through an affine map
`A(w) = c + a w`: `q = 0` and `A(w) = c i + a i w` on the input end `i`
(`TauCeti.Floer.realChart_add_mul_endChart_zero`), and `q = ∞` and `A = id` on the output end. Read
through `A`, a solution `u` on an open set containing the end is a solution `u ∘ A` on the part
`s > T` of the end of `q`, for the datum `w ↦ K(A w) ∘ (a ·)`
(`TauCeti.Floer.mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul`,
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`), whose energy
there is that of `u` on the image
(`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_realChart_add_mul`). The exponential
decay at an end of a pair of pants, which only uses the solution along the end
(`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen`),
then applies to `u ∘ A`. Far out, every end lies in the plane minus the centres and any finite set
(`TauCeti.Floer.exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff`), and the rates of the
finitely many ends combine into one (`TauCeti.exists_pos_eventually_forall_le_mul_exp`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart`: the end
  of a puncture `q` read through an affine map `A(w) = c + a w`, `a ≠ 0`, converges exponentially
  in `C¹` to a nondegenerate orbit.
* `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_cylindricalEndLift`
  and `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_inf`: the same along an
  input end, respectively the output end, of a sphere with moving input ends.
* `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_movingEnds`: on a sphere with
  moving input ends minus a finite set, one exponential rate and one constant serve for all the
  ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on exponential decay at nondegenerate ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving input ends and the associativity of the pair-of-pants
  product.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped NNReal Manifold
open TauCeti.Complex (realChart realChart_zero_add_one_mul)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {u : ℝ × ℝ → M}
  {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V}

/-- **An end read through an affine map converges exponentially in `C¹`.** Let `A(w) = c + a w`,
`a ≠ 0`, let the datum `w ↦ K(A w) ∘ (a ·)` be `H(t) dt` beyond `T` on the end of the puncture `q`,
for a `1`-periodic `C¹` Hamiltonian `H`, and let `A` send the part `s > T` of the positive end chart
of `q` into an open set `U`. Let `u` be `C³` on `U`, solving the Floer equation
`(du - X_K)^{0,1} = 0` there with finite energy on `U`. Suppose that beyond `T` the end read through
`A` lies in a compact set `B` and the structure is cylindrical,
`J(A(φ_q(±s, t))) = J_q(t, u(A(φ_q(±s, t))))` with `J_q(t, y)` tamed by `ω` on `B`. Let `φ` be a
smooth partial diffeomorphism from `M` to `V` with `B ⊆ φ.source`, pulling `ω₀` back to `ω` on `B`,
which reads `H` as a `1`-periodic `C³` Hamiltonian `F` on `V` (`H(t) = F(t) ∘ φ` near `B`) and `J_q`
as a `1`-periodic family `J'` on `V`, `C²` on an open set `W ⊇ ℝ × φ(B)`. If the suspended
Hamiltonian vector field of `F` is globally Lipschitz and every `1`-periodic orbit of `F` in `φ(B)`
starts at a nondegenerate fixed point of the time-one map, then, read in the chart, the end
converges exponentially fast in `C¹` to the stationary cylinder of a `1`-periodic orbit `y` of
`F`: for some `κ > 0` and `C`, eventually

`‖φ(u(A(φ_q(±s, t)))) - y(t)‖ + ‖d(φ ∘ u ∘ A ∘ φ_q)(±s, t) - dt ⊗ X_{F(t)}(y(t))‖ ≤ C exp (-κ s)`

for every `t`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, T < ζ.1 → u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, T < s →
      J (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t))) =
        Jq t (u (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t)))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {H' : ℝ → V → ℝ} (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 3 (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0)) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t)))) - y t‖ +
            ‖fderiv ℝ (φ ∘ u ∘ realChart (fun w ↦ c + a * w) ∘ endChart q) (q.endSign * s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' t) (y t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  set A := realChart fun w ↦ c + a * w
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  -- Read through `A`, the solution is a solution on the part `s > T` of the end of `q`.
  obtain ⟨hmaps, hd, hcomp⟩ :=
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul ha hHd hKH hU hUq
      (by norm_num) hu
  refine exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen
    hω (K := fun w x ↦ (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a)) (H := fun _ ↦ H)
    (H' := fun _ ↦ H') (u := u ∘ A) (J := fun z ↦ J (A z)) q hKH hH hHs (isOpen_endRegion q T) hcomp
    (fun z hz ↦ ?_) ?_ le_rfl (fun ζ hζ ↦ positiveEndChart_mem_endRegion q hζ) hB huB hJ hJt φ
    hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  · -- On the end the reading solves the Floer equation for the datum read through `A`.
    obtain ⟨hvz, hK1, hKI⟩ := hd _ (mem_image_of_mem _ hz)
    have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w) z
    exact isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul hvz
      (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI) (hfloer _ (hmaps hz))
  · -- The reading has the energy of `u` on its image, at most that on `U`.
    rw [setLIntegral_floerEnergyDensity_comp_realChart_add_mul ha
      (isOpen_endRegion q T).measurableSet hd]
    exact ne_top_of_le_ne_top hE (lintegral_mono_set hmaps.image_subset)

/-- **An input end of a sphere with moving input ends converges exponentially in `C¹`.** Let the
datum `K` be `H(t) dt` beyond `T₀` on the input end with centre `c` and scale `a ≠ 0`, read through
its end lift `z ↦ c + a φ₀(z)`, for a `1`-periodic `C¹` Hamiltonian `H`. Let `u` be `C³` on an open
set `U` containing the part `s > T` of that end, solving the Floer equation `(du - X_K)^{0,1} = 0`
on `U` with finite energy there. Suppose that beyond `T` the end lies in a compact set `B` and the
structure is cylindrical, `J(c + a φ₀(s + i t)) = J_in(t, u(c + a φ₀(s + i t)))` with `J_in(t, y)`
tamed by `ω` on `B`, and that `B` lies in the source of a symplectic chart `φ` reading `H` and
`J_in` as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart`. If every
`1`-periodic orbit of the Hamiltonian `F` read in the chart in `φ(B)` is nondegenerate, then there
are a `1`-periodic orbit `y` of `F`, `κ > 0` and `C` such that, eventually,

`‖φ(u(c + a φ₀(s + i t))) - y(t)‖ + ‖d(φ ∘ u ∘ (c + a φ₀))(s, t) - dt ⊗ X_{F(t)}(y(t))‖`

is at most `C exp (-κ s)` for every `t`. -/
theorem
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_cylindricalEndLift
    (hω : ω.IsNondegenerate) {c a : ℂ} (ha : a ≠ 0) {T₀ : ℝ} {H : ℝ → M → ℝ}
    (hKH : ∀ z x v, T₀ ≤ z.re →
      K (c + a * Puncture.zero.cylindricalEndLift z) x
          (a * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H z.im x)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ ∈ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      u (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ) ∈ B)
    {Jin : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, T < s →
      J (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t)) =
        Jin t (u (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jin t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {H' : ℝ → V → ℝ} (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 3 (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jin t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0)) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t))) - y t‖ +
            ‖fderiv ℝ (φ ∘ u ∘ realChart fun z ↦ c + a * Puncture.zero.cylindricalEndLift z)
                (s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' t) (y t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  set T' := max (max T₀ T) 1
  have hT₀ : T₀ ≤ T' := (le_max_left T₀ T).trans (le_max_left _ 1)
  have hT : T ≤ T' := (le_max_right T₀ T).trans (le_max_left _ 1)
  -- The end lift `z ↦ c + a φ₀(z)` is the end chart of `0` moved by `w ↦ c + a w`.
  have hA : (realChart fun w ↦ c + a * w) ∘ endChart .zero =
      realChart fun z ↦ c + a * Puncture.zero.cylindricalEndLift z :=
    funext (realChart_add_mul_endChart_zero c a)
  obtain ⟨y, hyper, hy, κ, hκ, C, hdecay⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart hω
      (q := .zero) ha (T := T')
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm (fun z x v hz ↦ hKH z x v (by simpa using hz))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        (hT₀.trans hw) x)
      hH hHs hU
      (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hUT ζ (hT.trans_lt hζ))
      hu hfloer hE hB
      (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact huB ζ (hT.trans_lt hζ))
      (fun s t hs ↦ by
        rw [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero]
        exact hJ s t (hT.trans_lt hs))
      hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  refine ⟨y, hyper, hy, κ, hκ, C, hdecay.mono fun s hs t ↦ ?_⟩
  have h := hs t
  rwa [hA, Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero] at h

/-- **The output end of a sphere with moving input ends converges exponentially in `C¹`.** Let the
datum `K` be `H(t) dt` beyond `T₀` on the output end, read through its end lift `φ_∞`, for a
`1`-periodic `C¹` Hamiltonian `H`. Let `u` be `C³` on an open set `U` containing the part `s > T` of
the output end, solving the Floer equation `(du - X_K)^{0,1} = 0` on `U` with finite energy there.
Suppose that beyond `T` the end lies in a compact set `B` and the structure is cylindrical,
`J(φ_∞(-s + i t)) = J_out(t, u(φ_∞(-s + i t)))` with `J_out(t, y)` tamed by `ω` on `B`, and that
`B` lies in the source of a symplectic chart `φ` reading `H` and `J_out` as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart`. If every
`1`-periodic orbit of the Hamiltonian `F` read in the chart in `φ(B)` is nondegenerate, then there
are a `1`-periodic orbit `y` of `F`, `κ > 0` and `C` such that, eventually,

`‖φ(u(φ_∞(-s + i t))) - y(t)‖ + ‖d(φ ∘ u ∘ φ_∞)(-s, t) - dt ⊗ X_{F(t)}(y(t))‖ ≤ C exp (-κ s)`

for every `t`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_inf
    (hω : ω.IsNondegenerate) {T₀ : ℝ} {H : ℝ → M → ℝ}
    (hKH : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * H z.im x)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ} (hUT : ∀ s t, T < s → endChart .inf (-s, t) ∈ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {B : Set M} (hB : IsCompact B) (huB : ∀ s t, T < s → u (endChart .inf (-s, t)) ∈ B)
    {Jout : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, T < s → J (endChart .inf (-s, t)) = Jout t (u (endChart .inf (-s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jout t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {H' : ℝ → V → ℝ} (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 3 (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jout t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0)) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (endChart .inf (-s, t))) - y t‖ +
            ‖fderiv ℝ (φ ∘ u ∘ endChart .inf) (-s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' t) (y t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  set T' := max (max T₀ T) 1
  have hT₀ : T₀ ≤ T' := (le_max_left T₀ T).trans (le_max_left _ 1)
  have hT : T ≤ T' := (le_max_right T₀ T).trans (le_max_left _ 1)
  -- The output end is the end of `∞` read through the identity `w ↦ 0 + 1 w`.
  have hA : (realChart fun w ↦ 0 + 1 * w) ∘ endChart .inf = endChart .inf :=
    funext fun z ↦ realChart_zero_add_one_mul _
  have hpos (s t : ℝ) : positiveEndChart .inf (s, t) = endChart .inf (-s, -t) := by
    rw [positiveEndChart_mk, Puncture.endSign_inf, neg_one_mul, neg_one_mul]
  obtain ⟨y, hyper, hy, κ, hκ, C, hdecay⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart hω
      (q := .inf) (c := 0) (a := 1) one_ne_zero (T := T')
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm
        (fun z x v hz ↦ by
          simpa using hKH z x v (by simp only [Puncture.endSign_inf] at hz; linarith))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        (hT₀.trans hw) x)
      hH hHs hU
      (fun ⟨s, t⟩ hζ ↦ by
        rw [realChart_zero_add_one_mul, hpos]
        exact hUT _ _ (hT.trans_lt hζ))
      hu hfloer hE hB
      (fun ⟨s, t⟩ hζ ↦ by
        rw [realChart_zero_add_one_mul, hpos]
        exact huB _ _ (hT.trans_lt hζ))
      (fun s t hs ↦ by
        rw [realChart_zero_add_one_mul, Puncture.endSign_inf, neg_one_mul]
        exact hJ s t (hT.trans_lt hs))
      hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  refine ⟨y, hyper, hy, κ, hκ, C, hdecay.mono fun s hs t ↦ ?_⟩
  have h := hs t
  rwa [hA, Puncture.endSign_inf, neg_one_mul, realChart_zero_add_one_mul] at h

/-- **One exponential `C¹` rate for all the ends of a sphere with moving input ends.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold `M`, and let `K` and `J` be a perturbation
datum and structures on a sphere with finitely many input ends of centres `c i` and nonzero scales
`a i` and its output end at `∞`: beyond `T₀` on the input end `i`, read through its end lift
`z ↦ c i + a i φ₀(z)`, `K` is `H_i(t) dt`, and beyond `T₀` on the output end, read through `φ_∞`,
`K` is `H_∞(t) dt`, for `1`-periodic `C¹` Hamiltonians `H_i` and `H_∞`. Let `Z` be a finite set,
such as the bubbling points of a limit of Floer solutions, and let `u` be `C³` on the plane minus
the centres and `Z`, solving the Floer equation `(du - X_K)^{0,1} = 0` there with finite energy.
Index the ends by `Option ι`, with `none` the output end. Suppose that beyond some height `T` each
end `e` lies in a compact set `B_e` and the structure is cylindrical, equal to `J_e(t, ·)` along it
with `J_e(t, y)` tamed by `ω` on `B_e`, and that `B_e` lies in the source of a symplectic chart
`φ_e` reading the Hamiltonian of the end as a `1`-periodic `C³` Hamiltonian `F_e` on `V` and `J_e`
as a `1`-periodic family `J'_e`, `C²` on an open set `W_e ⊇ ℝ × φ_e(B_e)`. If the suspended
Hamiltonian vector field of each `F_e` is globally Lipschitz and every `1`-periodic orbit of `F_e`
in `φ_e(B_e)` starts at a nondegenerate fixed point of the time-one map, then there are
`1`-periodic orbits `y_e` of the `F_e`, a rate `κ > 0` and a constant `C` such that for all large
`s`, every input end `j`, with end lift `A_j = c_j + a_j φ₀`, and every `t`,

`‖φ_j(u(A_j(s + i t))) - y_j(t)‖ + ‖d(φ_j ∘ u ∘ A_j)(s, t) - dt ⊗ X_{F_j(t)}(y_j(t))‖`

is at most `C exp (-κ s)`, and so is

`‖φ_∞(u(φ_∞(-s + i t))) - y_∞(t)‖ + ‖d(φ_∞ ∘ u ∘ φ_∞)(-s, t) - dt ⊗ X_{F_∞(t)}(y_∞(t))‖`

at the output end, where the inner `φ_∞` is the end lift and the outer one the chart. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_movingEnds {ι : Type*}
    [Finite ι] (hω : ω.IsNondegenerate) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0) {T₀ : ℝ}
    {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
    (hKH : ∀ i z x v, T₀ ≤ z.re →
      K (c i + a i * Puncture.zero.cylindricalEndLift z) x
          (a i * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKH' : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hout))
    {Z : Finset (ℝ × ℝ)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z,
      ENNReal.ofReal (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {T : ℝ} {B : Option ι → Set M} (hB : ∀ e, IsCompact (B e))
    (huB : ∀ i (ζ : ℝ × ℝ), T < ζ.1 →
      u (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) ζ) ∈ B (some i))
    (huB' : ∀ s t, T < s → u (endChart .inf (-s, t)) ∈ B none)
    {Je : Option ι → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ i s t, T < s →
      J (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t)) =
        Je (some i) t
          (u (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t))))
    (hJ' : ∀ s t, T < s → J (endChart .inf (-s, t)) = Je none t (u (endChart .inf (-s, t))))
    (hJt : ∀ e t, ∀ y ∈ B e, (hω.symplecticFormAt y).Tames (Je e t y))
    (φ : Option ι → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ e, B e ⊆ (φ e).source)
    (hφ : ∀ e, ∀ y ∈ B e, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ e) y v) (mvfderiv I (φ e) y w))
    {H' : Option ι → ℝ → V → ℝ} (hHH' : ∀ e t, ∀ y ∈ B e, e.elim Hout H t =ᶠ[𝓝 y] H' e t ∘ φ e)
    (hH' : ∀ e, ContDiff ℝ 3 (uncurry (H' e))) (hH'per : ∀ e, Periodic (H' e) 1)
    {J' : Option ι → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ e t, ∀ y ∈ B e,
      IsComplexLinearMap (Je e t y) (J' e t (φ e y)) (mvfderiv I (φ e) y).toLinearMap)
    {W : Option ι → Set (ℝ × V)} (hW : ∀ e, IsOpen (W e))
    (hJ'' : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' e p.1 p.2).toLinearMap.toContinuousLinearMap) (W e))
    (hJ'per : ∀ e, Periodic (J' e) 1) (hBW : ∀ e, univ ×ˢ (φ e '' B e) ⊆ W e)
    {L : Option ι → ℝ≥0}
    (hL : ∀ e, LipschitzWith (L e) (ω₀.timeDependentHamiltonianSuspension (H' e)))
    (hnd : ∀ e (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' e t) (x t)) t) →
      (∀ t, x t ∈ φ e '' B e) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' e) (hL e) 0 1) (x 0)) :
    ∃ y : Option ι → ℝ → V, (∀ e, Periodic (y e) 1 ∧
        ∀ t, HasDerivAt (y e) (ω₀.hamiltonianVectorField (H' e t) (y e t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop,
        (∀ i t,
          ‖φ (some i) (u (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z)
              (s, t))) - y (some i) t‖ +
            ‖fderiv ℝ (φ (some i) ∘ u ∘
                realChart fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' (some i) t) (y (some i) t))‖ ≤
            C * Real.exp (-(κ * s))) ∧
        ∀ t, ‖φ none (u (endChart .inf (-s, t))) - y none t‖ +
            ‖fderiv ℝ (φ none ∘ u ∘ endChart .inf) (-s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' none t) (y none t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  have hS : IsOpen ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z) :=
    (isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed
  -- Far out, every end lies in the plane minus the centres and `Z`.
  choose b hb using fun i ↦
    exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .zero (ha i) c Z
  obtain ⟨b', hb'⟩ :=
    exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .inf (c' := 0) one_ne_zero c Z
  choose yi hyiper hyi κi hκi Ci hCi using fun i ↦
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_cylindricalEndLift
      hω (ha i) (hKH i) (hH i) (hHs i) hS (T := max T (b i))
      (fun ζ hζ ↦ by
        simpa only [realChart_add_mul_positiveEndChart_zero] using
          hb i ζ ((le_max_right T (b i)).trans_lt hζ))
      hu hfloer hE (hB (some i)) (fun ζ hζ ↦ huB i ζ ((le_max_left T (b i)).trans_lt hζ))
      (fun s t hs ↦ hJ i s t ((le_max_left T (b i)).trans_lt hs)) (hJt (some i)) (φ (some i))
      (hBφ (some i)) (hφ (some i)) (hHH' (some i)) (hH' (some i)) (hH'per (some i))
      (hJJ' (some i)) (hW (some i)) (hJ'' (some i)) (hJ'per (some i)) (hBW (some i)) (hL (some i))
      (hnd (some i))
  obtain ⟨yo, hyoper, hyo, κo, hκo, Co, hCo⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_inf hω hKH' hHout
      hHouts hS (T := max T b')
      (fun s t hs ↦ by
        simpa only [realChart_zero_add_one_mul, positiveEndChart_mk, Puncture.endSign_inf,
          neg_one_mul, neg_neg] using hb' (s, -t) ((le_max_right T b').trans_lt hs))
      hu hfloer hE (hB none) (fun s t hs ↦ huB' s t ((le_max_left T b').trans_lt hs))
      (fun s t hs ↦ hJ' s t ((le_max_left T b').trans_lt hs)) (hJt none) (φ none) (hBφ none)
      (hφ none) (hHH' none) (hH' none) (hH'per none) (hJJ' none) (hW none) (hJ'' none)
      (hJ'per none) (hBW none) (hL none) (hnd none)
  -- The finitely many rates combine into one.
  obtain ⟨κ, hκ, C, hC⟩ := exists_pos_eventually_forall_le_mul_exp (ι := Option ι)
    (f := fun e s t ↦ e.elim
      (‖φ none (u (endChart .inf (-s, t))) - yo t‖ +
        ‖fderiv ℝ (φ none ∘ u ∘ endChart .inf) (-s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (ω₀.hamiltonianVectorField (H' none t) (yo t))‖)
      fun i ↦
        ‖φ (some i) (u (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z)
            (s, t))) - yi i t‖ +
          ‖fderiv ℝ (φ (some i) ∘ u ∘
              realChart fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω₀.hamiltonianVectorField (H' (some i) t) (yi i t))‖)
    fun e ↦ e.rec ⟨κo, hκo, Co, hCo⟩ fun i ↦ ⟨κi i, hκi i, Ci i, hCi i⟩
  exact ⟨fun e ↦ e.elim yo yi, fun e ↦ e.rec ⟨hyoper, hyo⟩ fun i ↦ ⟨hyiper i, hyi i⟩, κ, hκ, C,
    hC.mono fun s hs ↦ ⟨fun i t ↦ hs (some i) t, fun t ↦ hs none t⟩⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

end
