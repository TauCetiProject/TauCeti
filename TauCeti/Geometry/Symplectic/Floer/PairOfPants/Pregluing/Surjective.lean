/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Cokernel
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Fredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit

/-!
# The linearized operator along the pre-glued pair of pants is onto

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let
`v` be a Floer cylinder breaking off its end `q` at a one-periodic orbit `x_q`, running from `x_q`
at `s = -∞` to an orbit `y` at `s = +∞`. Gluing the broken configuration `(u, v)` starts from the
pre-glued pair of pants `w_R = preglueEnd q x_q u v R` (`TauCeti.Floer.preglueEnd`): it is `u` away
from the end `q` and up to the height `R - 1` on it, and the translate `v(s - 2R, t)` beyond the
height `R + 1`. Its end `q` is therefore the far end of `v`. This file proves that the realization
`D_{w_R} : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator along `w_R`, for the
cylindrical weight, is onto for every large gluing parameter `R`, when `u` and `v` are regular in
the sense of injectivity estimates for their formal adjoints and the orbits at the ends of `w_R`
are nondegenerate
(`TauCeti.SymplecticForm.eventually_surjective_floerConformalSobolevOperator_preglueEnd`).

The vanishing of the cokernel for long necks is known: the orthogonal complement of the range of
`D_{w_R}` is zero
(in the namespace `TauCeti.SymplecticForm`,
`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot`).
What remains is that the range is closed, which holds because `D_{w_R}` is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_preglueEnd`). This is the
Fredholm theorem of the pair of pants
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_pairOfPants`) applied to `w_R`,
whose hypotheses on the three ends come from
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing`:

* **The equation far out on the ends.** On an end `p ≠ q`, near points of positive longitudinal
  coordinate, `w_R` is `u` (`TauCeti.Floer.preglueEnd_eventuallyEq_of_ne`), so it solves the Floer
  equation where `u` does. On the end `q`, beyond the height `R + 1`, `w_R` read in the positive end
  chart is the translated cylinder (`TauCeti.Floer.preglueEnd_comp_positiveEndChart_eventuallyEq`),
  which solves the translation-invariant equation of the end, and a map whose end solves this
  equation solves the Floer equation of the pair of pants
  (`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_iff`). Together:
  `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_preglueEnd`.
* **The asymptotic orbits.** The end loops of `w_R` converge to those of `u` on the ends `p ≠ q`
  and to the orbit `y` at the far end of `v` on the end `q`
  (`TauCeti.Floer.tendstoUniformlyOn_preglueEnd_positiveEndChart`), and the slice defects tend to
  zero likewise (`TauCeti.Floer.tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart`).

Along the way, the coefficient field of `D_{w_R}` on conformal jets is essentially bounded
(`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_preglueEnd`), which the vanishing of the
cokernel takes as a hypothesis.

The bound on a right inverse of `D_{w_R}` uniform in `R`, which the Newton iteration of the gluing
theorem needs, is not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

section CoefficientBound

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The coefficient field along the pre-glued pair of pants is essentially bounded.** Under the
hypotheses of `isComplexLinearMap_perturbedFDeriv_preglueEnd` on every end, for `C²` end
Hamiltonians, a `C¹` loop `x_q` and data `J` `C¹` and `K_s`, `K_t` `C²` on `S × V`, if the loops of
`u` converge uniformly on the ends `p ≠ q` to loops `x_p` and those of `v` to a loop `y` as
`s → ∞`, all continuous on `[0, 1]`, with slice defects tending uniformly to zero, then for
`R > 1` the coefficient field of the linearized Floer operator on conformal jets along the
pre-glued pair of pants `w_R = preglueEnd q x_q u v R` is essentially bounded on `S`. -/
theorem memLp_floerConformalJetCoeff_preglueEnd (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (q : Puncture) {x : Puncture → ℝ → V}
    (hxc : ∀ p ≠ q, ContinuousOn (x p) (Icc 0 1)) (hxq : ContDiff ℝ 1 (x q))
    (hxp : Periodic (x q) 1) {y : ℝ → V} (hy : ContinuousOn y (Icc 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ∀ p, ContDiff ℝ 1 fun p' : ℝ × V ↦ (Je p p'.1 p'.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ p (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart p ζ) = Je p ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ p, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord p z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ p ≠ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ p ≠ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (x p) atTop
      (Icc 0 1))
    (hδ : ∀ p ≠ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (u ∘ positiveEndChart p)
        (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {R : ℝ} (hR : 1 < R) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q (x q) u v R)) ∞
        (volume.restrict thricePuncturedSphereReal) := by
  have hHd (p : Puncture) (t : ℝ) : Differentiable ℝ (H p t) :=
    ((hHs p).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  -- The limit loops of `w_R` are those of `u` on the ends `p ≠ q`, and `y` on the end `q`.
  have hxc' : ∀ p, ContinuousOn (update x q y p) (Icc 0 1) :=
    (forall_update_iff x fun _ xp ↦ ContinuousOn xp (Icc 0 1)).2 ⟨hy, hxc⟩
  exact ω.memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn hH hHs hxc' hJe
    (R₁ := max R₁ (R + 2)) (fun p ζ hζ ↦ hJeq p ζ ((le_max_left _ _).trans hζ))
    (fun p z hz hzR ↦ hK p z hz ((le_max_left _ _).trans hzR)) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _)
    (fun z hz ↦ (contDiffOn_preglueEnd (n := 1) hxq hxp hu hv hvp hR.le).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    (fun p z hz hzR ↦ ω.isComplexLinearMap_perturbedFDeriv_preglueEnd (hH q) (hHd q) (hJeq q)
      (hK q) hxq hxp hu hF hv hvp hvF hR p hz hzR)
    (fun p ↦ tendstoUniformlyOn_preglueEnd_positiveEndChart hxp hvp (hux p) hvy hR)
    (fun p ↦ tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart hxp hvp
      (fun p t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (hδ p) hδv hR)

end CoefficientBound

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The linearized operator along the pre-glued pair of pants is Fredholm.** Let `F` be a
finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, and let
`H_q` be jointly `C³` period-one Hamiltonians on the ends of `S = ℂ ∖ {0, 1}`. Let `(J, K_s, K_t)`
be Floer data on `S`, `J` `C¹` and compatible with `ω` and `K_s`, `K_t` `C²` on `S × F`, which
beyond a height `R₁` on each end `p` are the structures `J_p(t)` of a `C²` family and the
pair-of-pants perturbation of `H`. Let `u` be `C¹` on `S` and solve the Floer equation beyond `R₁`
on the ends `p ≠ q`, with loops converging there to nondegenerate orbits `x_p` and slice defects
tending to zero. Let `v` be a `C¹` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period one in
`t`, whose loops converge to a nondegenerate orbit `y` as `s → ∞` with slice defects tending to
zero, and let `x_q` be a `C¹` loop of period one. Then for every `R > 1` the realization
`D_{w_R} : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator along the pre-glued pair of
pants `w_R = preglueEnd q x_q u v R` is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_preglueEnd (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q)))
    {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    (q : Puncture) {x : Puncture → ℝ → F}
    (hx : ∀ p ≠ q, ∀ t, HasDerivAt (x p)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H p t) (x p t)) t)
    (hxq : ContDiff ℝ 1 (x q)) (hxp : ∀ p, Periodic (x p) 1)
    (hnd : ∀ p ≠ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hX p) 0 1) (x p 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hyp : Periodic y 1)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (y 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ p, ContDiff ℝ 2 fun p' : ℝ × F ↦ (Je p p'.1 p'.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ p (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart p ζ) = Je p ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ p, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord p z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u v : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ p ≠ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ p ≠ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (x p) atTop
      (Icc 0 1))
    (hδ : ∀ p ≠ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (u ∘ positiveEndChart p)
        (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {R : ℝ} (hR : 1 < R) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q (x q) u v R)).IsFredholm := by
  have hHd (p : Puncture) (t : ℝ) : Differentiable ℝ (H p t) :=
    ((hHs p).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  -- The orbits at the ends of `w_R` are the `x_p` on the ends `p ≠ q`, and `y` on the end `q`.
  set x' := update x q y
  have hx' : ∀ p t, HasDerivAt (x' p)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H p t) (x' p t)) t :=
    (forall_update_iff x fun p xp ↦ ∀ t, HasDerivAt xp
      (ω.hamiltonianVectorField (positiveEndHamiltonian H p t) (xp t)) t).2 ⟨hy, hx⟩
  have hx's (p : Puncture) : ContDiff ℝ 3 (x' p) :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
      (contDiff_uncurry_positiveEndHamiltonian (hHs p)) (hx' p)
  have hxp' : ∀ p, Periodic (x' p) 1 :=
    (forall_update_iff x fun _ xp ↦ Periodic xp 1).2 ⟨hyp, fun p _ ↦ hxp p⟩
  have hnd' : ∀ p, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hX p) 0 1) (x' p 0) :=
    (forall_update_iff x fun p xp ↦ IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hX p) 0 1) (xp 0)).2
      ⟨hndy, hnd⟩
  -- The end structures are values of `J` on `S`, hence compatible.
  have hJec (p : Puncture) (t : ℝ) (y : F) : ω.Compatible (Je p t y) := by
    have h := hJc _ (positiveEndChart_mem_thricePuncturedSphereReal (q := p) (z := (max R₁ 1, t))
      (zero_lt_one.trans_le (le_max_right R₁ 1))) y
    rwa [hJeq p (max R₁ 1, t) (le_max_left _ _)] at h
  exact ω.isFredholm_floerConformalSobolevOperator_pairOfPants hω hH hHs hX hx' hxp' hnd'
    (fun p ↦ (hJe p).of_le one_le_two) (fun p t ↦ hJec p t _)
    (fun p ↦ (hJe p).comp (contDiff_id.prodMk ((hx's p).of_le (by norm_num))))
    (R₁ := max R₁ (R + 2)) (fun p ζ hζ ↦ hJeq p ζ ((le_max_left _ _).trans hζ))
    (fun p z hz hzR ↦ hK p z hz ((le_max_left _ _).trans hzR)) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _)
    (fun z hz ↦ (contDiffOn_preglueEnd (n := 1) hxq (hxp q) hu hv hvp hR.le).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)) (fun z hz ↦ hJc z hz _)
    (fun p z hz hzR ↦ ω.isComplexLinearMap_perturbedFDeriv_preglueEnd (hH q) (hHd q) (hJeq q)
      (hK q) hxq (hxp q) hu hF hv hvp hvF hR p hz hzR)
    (fun p ↦ tendstoUniformlyOn_preglueEnd_positiveEndChart (hxp q) hvp (hux p) hvy hR)
    (fun p ↦ tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart (hxp q) hvp
      (fun p t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (hδ p) hδv hR)

/-- **The linearized operator along the pre-glued pair of pants is onto for long necks.** Let `F`
be a finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, and
let `H_q` be jointly `C³` period-one Hamiltonians on the ends of `S = ℂ ∖ {0, 1}`. Let
`(J, K_s, K_t)` be Floer data on `S`, `J` `C³` and compatible with `ω` and `K_s`, `K_t` `C⁴` on
`S × F`, which beyond a height `R₁` on each end `p` are the structures `J_p(t)` of a `C²` family
and the pair-of-pants perturbation of `H`. Let `u` be `C³` on `S` and solve the Floer equation
beyond `R₁` on every end, with loops converging on the ends `p ≠ q` to nondegenerate orbits `x_p`
and slice defects tending to zero, and converging in `C¹` at the exponential rate `κ` to an orbit
`x_q` on the end `q`. Let `v` be a `C³` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period one
in `t`, converging in `C¹` at the rate `κ` to `x_q` as `s → -∞` and with loops converging to a
nondegenerate orbit `y` as `s → ∞`, with slice defects tending to zero. Suppose that the formal
adjoints `D^*_u` and `D^*_v` satisfy the injectivity estimates of
`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot`. Then for every large
gluing parameter `R` the realization `D_{w_R} : W^{1,2}_0(S, F) → L²(S, F)` of the linearized
Floer operator along the pre-glued pair of pants `w_R = preglueEnd q x_q u v R` is onto. -/
theorem eventually_surjective_floerConformalSobolevOperator_preglueEnd (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q)))
    {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    (q : Puncture) {x : Puncture → ℝ → F}
    (hx : ∀ p t, HasDerivAt (x p)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H p t) (x p t)) t)
    (hxp : ∀ p, Periodic (x p) 1)
    (hnd : ∀ p ≠ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H p) (hX p) 0 1) (x p 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hyp : Periodic y 1)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (y 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ω.Compatible (J z y))
    (hJe : ∀ p, ContDiff ℝ 2 fun p' : ℝ × F ↦ (Je p p'.1 p'.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ p (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart p ζ) = Je p ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 4 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 4 (uncurry Kt) (z, y))
    (hK : ∀ p, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord p z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u v : ℝ × ℝ → F} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hF : ∀ p, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ p ≠ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (x p) atTop
      (Icc 0 1))
    (hδ : ∀ p ≠ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H p t)) (u ∘ positiveEndChart p)
        (s, t)) 0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) v (s, t)) 0 atTop
        (Icc 0 1))
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x q t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x q t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → F →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → F →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q (x q) u v R)) := by
  -- `L²(S, F)` is a real Hilbert space for the real part of the inner product of `F`.
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  -- Beyond the height `max R₁ 1` of the end `q`, `u` solves the pair-of-pants equation.
  have hFq (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] F) := by
    have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q)
      (zero_lt_one.trans_le ((le_max_right _ _).trans hζ))
    have hc : R₁ ≤ (positiveEndCoord q (positiveEndChart q ζ)).1 := by
      rw [fst_positiveEndCoord_positiveEndChart]; exact (le_max_left _ _).trans hζ
    obtain ⟨hKs, hKt⟩ := hK q _ hS hc
    rw [← ω.perturbedFDeriv_congr u hKs hKt]
    exact hF q _ hS hc
  -- The cokernel of `D_{w_R}` vanishes for long necks.
  have hperp := eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot ω hH
    hHs q (fun p ↦ contDiff_positiveEndChart p 2)
    (fun p ζ _ ↦ (fst_positiveEndCoord_positiveEndChart p ζ).ge) rfl (R₁ := max R₁ 1) hJ (hJe q)
    (fun ζ hζ ↦ hJeq q ζ ((le_max_left _ _).trans hζ)) hKs hKt
    (fun z hz hzR ↦ hK q z hz ((le_max_left _ _).trans hzR)) (hx q) (hxp q) hu hFq hv hvp hvF hκ
    hux' hdux' hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hperp, eventually_gt_atTop 1] with R hR hR1
  have hx₁ (p : Puncture) : ContDiff ℝ 1 (x p) :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0)
      (contDiff_uncurry_positiveEndHamiltonian ((hHs p).of_le (by norm_num))) (hx p)
  have hy₁ : Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  -- `D_{w_R}` has an essentially bounded coefficient field and is Fredholm, so its range is
  -- closed, and its orthogonal complement is zero.
  have hM := ω.memLp_floerConformalJetCoeff_preglueEnd hH (fun p ↦ (hHs p).of_le (by norm_num))
    q (fun p _ ↦ (hx₁ p).continuous.continuousOn) (hx₁ q) (hxp q) hy₁.continuousOn
    (fun z hz y ↦ (hJ z hz y).of_le (by norm_num))
    (fun p ↦ (hJe p).of_le one_le_two) hJeq (fun z hz y ↦ (hKs z hz y).of_le (by norm_num))
    (fun z hz y ↦ (hKt z hz y).of_le (by norm_num)) hK (hu.of_le (by norm_num))
    (fun p _ ↦ hF p) hux hδ (hv.of_le (by norm_num)) hvp hvF hvy hδv hR1
  have hD := ω.isFredholm_floerConformalSobolevOperator_preglueEnd hω hH hHs hX q
    (fun p _ ↦ hx p) (hx₁ q) hxp hnd hy hyp hndy (fun z hz y ↦ (hJ z hz y).of_le (by norm_num))
    hJc hJe hJeq
    (fun z hz y ↦ (hKs z hz y).of_le (by norm_num)) (fun z hz y ↦ (hKt z hz y).of_le (by norm_num))
    hK (hu.of_le (by norm_num)) (fun p _ ↦ hF p) hux hδ (hv.of_le (by norm_num)) hvp hvF hvy
    hδv hR1
  have := hD.isClosed_range.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 (hR hM))

end Fredholm

end TauCeti.SymplecticForm
