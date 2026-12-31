/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder.Correction
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Geometry.Symplectic.Hamiltonian.OrbitRotation

/-!
# The index at the end member of the input-exchange family capped at `0`

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}`. This file computes the index of the linearized Floer
operator at the end member `c = 1` of the family.

The positive end chart `φ'_1` of the input end at `1` is a conformal band chart of the capped
surface (`TauCeti.Floer.cappedBandChart`), and the member `K_1` read through it is the datum
`TauCeti.Floer.cappedCylinderComponent (exchangeEndData H) L` of the pair of pants with exchanged
inputs capped at `1`
(`TauCeti.Floer.perturbationPullback_positiveEndChart_one_cappedExchangePerturbation_one`),
because the exchange `w ↦ 1 - w` carries the member `1` to the capping family at `1`
(`TauCeti.Floer.cappedCylinderComponent_exchangeEndData`). This datum is `H_1(t) dt` near `+∞`
and `H_∞(t + 1/2) dt` near `-∞`. So along a map `u` which solves the Floer equation of `K_1` on the
capped surface off a compact set, whose reading `u ∘ φ'_1` on the cylinder converges at `-∞` to a
nondegenerate orbit `x₋` of `H_∞(t + 1/2)` and at `+∞` to a nondegenerate orbit `x₊` of `H_1`, for
almost complex structures cylindrical in the reading through `φ'_1`:

* the realization `D_u : W^{1,2}_0(ℂ ∖ {1}, F) → L²(ℂ ∖ {1}, F)` of the linearized Floer operator,
  for the cylindrical weight of the capped surface, is Fredholm
  (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchange_one`);
* its index is the index along `u ∘ φ'_1` of the linearized operator of the continuation datum
  `TauCeti.Floer.continuationHomotopy`, from `H_∞(t + 1/2)` to `H_1`, for any compatible almost
  complex structures of that datum
  (`index_floerConformalSobolevOperator_cappedExchange_one_eq_continuationHomotopy`, in the
  namespace `TauCeti.SymplecticForm`);
* this index is `CZ(H_1, x₊) - CZ(H_∞(· + 1/2), x₋)`, the difference of the Conley–Zehnder indices
  of the two orbits
  (`index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub`, in the
  same namespace).

Read through `φ'_1`, the output end is rotated by half a period, so the orbit `x₋` is the rotation
`t ↦ y(t + 1/2)` of an orbit `y` of `H_∞` itself. Rotating the time origin changes neither the
nondegeneracy nor the Conley–Zehnder index of an orbit
(`TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right`,
`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_add_right`), so the index is also
`CZ(H_1, x₊) - CZ(H_∞, y)`, in terms of the orbits of the end Hamiltonians themselves, by
`index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub_of_rotation`
in the same namespace.

These follow by reading the operator on the cylinder through `φ'_1`, which only needs the Floer
equation off a compact set
(`index_floerConformalSobolevOperator_cappedCylindricalWeight_eq_of_isCompact`, in the namespace
`TauCeti.SymplecticForm`), where
the index theorems of the capped cylinder datum apply
(`index_floerSobolevOperator_cappedCylinderComponent_eq_continuationHomotopy` and
`index_floerSobolevOperator_cappedCylinderComponent_eq_orbitConleyZehnderIndex_sub`, in the
namespace `TauCeti.SymplecticForm`). The hypotheses on the output end are stated in the reading
through `φ'_1`: since `φ_1(z) = 1 + φ_∞(z + log 4 / 2π + i/2)`, near `-∞` this reading is the end
lift of the output end recentred at `1`, translated by `log 4 / 2π` along the cylinder and by half a
period around it. The comparison of the index between members of the family
(`index_floerConformalSobolevOperator_cappedExchangePerturbation_eq_of_translate`, in the same
namespace) works with maps that solve the Floer equation only far out on the ends, such as the
reading of a solution of another member through a cut-off translation, which the index at `c = 1`
computed here allows. That comparison states its output end hypotheses through the recentred chart
`1 + φ'_∞`; once those are translated into the reading through `φ'_1`, the value at `c = 1`
combined with that comparison gives the index at every member of the family.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the index of the linearized operator and on
  continuation maps.
-/

public section

open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Manifold
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti

namespace SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
  (hHinf : ContDiff ℝ 3 (uncurry fun t ↦ H inf (t + 1 / 2)))
  (hHone : ContDiff ℝ 3 (uncurry (H one))) {L : ℝ} (hL : 4 < L) {Km Kp : ℝ≥0}
  (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension fun t ↦ H inf (t + 1 / 2)))
  (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension (H one))) {xm xp : ℝ → F}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H inf (t + 1 / 2)) (xm t)) t)
  (hxmper : Periodic xm 1)
  (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F)
    (ω.timeDependentHamiltonianFlow (fun t ↦ H inf (t + 1 / 2)) hXm 0 1) (xm 0))
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H one t) (xp t)) t)
  (hxpper : Periodic xp 1)
  (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H one) hXp 0 1) (xp 0))
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {J : ℝ × ℝ → F → AlmostComplexStructure F}
  (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦
    (J (positiveEndChart one p.1) p.2).toLinearMap.toContinuousLinearMap)
  (hJc : ∀ ζ y, ω.Compatible (J (positiveEndChart one ζ) y)) {R : ℝ}
  (hJRp : ∀ s t, R ≤ s → J (positiveEndChart one (s, t)) = Jp t)
  (hJRm : ∀ s t, s ≤ -R → J (positiveEndChart one (s, t)) = Jm t)
  {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 (u ∘ positiveEndChart one))
  (huxm : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) xm atBot (Icc 0 1))
  (hδm : TendstoUniformlyOn (fun s t ↦ sliceDefect
    (fun t ↦ ω.hamiltonianVectorField (H inf (t + 1 / 2))) (u ∘ positiveEndChart one) (s, t)) 0
      atBot (Icc 0 1))
  (huxp : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) xp atTop (Icc 0 1))
  (hδp : TendstoUniformlyOn (fun s t ↦ sliceDefect
    (fun t ↦ ω.hamiltonianVectorField (H one t)) (u ∘ positiveEndChart one) (s, t)) 0 atTop
      (Icc 0 1))
  (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I) u)
    ∞ (volume.restrict cappedDomain))
  (hJu : ContinuousOn (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) cappedDomain)
  {B : ℝ} (hJB : ∀ z ∈ cappedDomain, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
  (hud : ∀ z ∈ cappedDomain, DifferentiableAt ℝ u z)
  {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ cappedDomain)
  (hF : ∀ z ∈ cappedDomain \ K,
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I) u
      z = 0)
  (hFK : ContinuousOn (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I) u) K)
  (hJK : ContinuousOn
    (fun z ↦ fderiv ℝ (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (u z)) K)

include hHinf hHone hXm hXp hxm hndm hxp hndp hδm hδp in
/-- The hypotheses on the two ends, restated for the end data `exchangeEndData H` of the pair of
pants with exchanged inputs, whose datum at `∞` is `H_∞(t + 1/2)` and whose datum at `0` is
`H_1`. -/
private theorem exchangeEndData_end_hypotheses :
    ContDiff ℝ 3 (uncurry (exchangeEndData H inf)) ∧
      ContDiff ℝ 3 (uncurry (exchangeEndData H zero)) ∧
      ∃ (hXm' : LipschitzWith Km (ω.timeDependentHamiltonianSuspension (exchangeEndData H inf)))
        (hXp' : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension (exchangeEndData H zero))),
        (∀ t, HasDerivAt xm (ω.hamiltonianVectorField (exchangeEndData H inf t) (xm t)) t) ∧
        IsNondegenerateFixedPt 𝓘(ℝ, F)
          (ω.timeDependentHamiltonianFlow (exchangeEndData H inf) hXm' 0 1) (xm 0) ∧
        (∀ t, HasDerivAt xp (ω.hamiltonianVectorField (exchangeEndData H zero t) (xp t)) t) ∧
        IsNondegenerateFixedPt 𝓘(ℝ, F)
          (ω.timeDependentHamiltonianFlow (exchangeEndData H zero) hXp' 0 1) (xp 0) ∧
        TendstoUniformlyOn (fun s t ↦ sliceDefect
          (fun t ↦ ω.hamiltonianVectorField (exchangeEndData H inf t)) (u ∘ positiveEndChart one)
            (s, t)) 0 atBot (Icc 0 1) ∧
        TendstoUniformlyOn (fun s t ↦ sliceDefect
          (fun t ↦ ω.hamiltonianVectorField (exchangeEndData H zero t)) (u ∘ positiveEndChart one)
            (s, t)) 0 atTop (Icc 0 1) := by
  rw [exchangeEndData_inf, exchangeEndData_zero]
  exact ⟨hHinf, hHone, hXm, hXp, hxm, hndm, hxp, hndp, hδm, hδp⟩

include hH hHs hL hM hJu hJB hud hK hKU hF hFK hJK in
/-- The Fredholm property and the index of the linearized operator of the member `1` on the capped
surface are those of the operator on the cylinder of the capped datum of the exchanged
Hamiltonians, along `u ∘ φ'_1`: the member read through `φ'_1` is that datum, and its components
are `C²` in the target point at every point of the capped surface. The index statement assumes
the operator on the cylinder Fredholm. -/
private theorem isFredholm_iff_and_index_eq_cappedCylinderComponent_exchangeEndData :
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).IsFredholm ↔
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (cappedCylinderComponent (exchangeEndData H) L 1)
        (cappedCylinderComponent (exchangeEndData H) L Complex.I)
        (u ∘ positiveEndChart one)).IsFredholm) ∧
      ((ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (cappedCylinderComponent (exchangeEndData H) L 1)
        (cappedCylinderComponent (exchangeEndData H) L Complex.I)
        (u ∘ positiveEndChart one)).IsFredholm →
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x
            Complex.I) u).index =
        (ω.floerSobolevOperator 2
          (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
          (cappedCylinderComponent (exchangeEndData H) L 1)
          (cappedCylinderComponent (exchangeEndData H) L Complex.I)
          (u ∘ positiveEndChart one)).index) := by
  -- Off the puncture `1` the components of the member are `C²` jointly, hence in the target point.
  have hKv (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ cappedDomain) :
      ContDiff ℝ 2 fun x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x v :=
    contDiff_iff_contDiffAt.2 fun x ↦
      (contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL 1 (mem_cappedDomain.1 hz) x v).comp
        x (contDiffAt_const.prodMk contDiffAt_id)
  -- Read through `φ'_1`, the member is the capped datum of the exchanged Hamiltonians.
  have hpull (v : ℝ × ℝ) (w : ℂ) (hv : Complex.equivRealProdCLM.symm v = w) :=
    hv ▸ perturbationPullback_positiveEndChart_one_cappedExchangePerturbation_one (hH inf)
      (by linarith) v
  rw [← hpull stdComplexLineReal 1
      (by simp [stdComplexLineReal_eq, Complex.equivRealProdCLM_symm_apply]),
    ← hpull stdComplexLineImag Complex.I
      (by simp [stdComplexLineImag_eq, Complex.equivRealProdCLM_symm_apply])]
  exact ⟨ω.isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff_of_isCompact hM hJu
      hJB (hKv 1) (hKv Complex.I) hud hK hKU hF hFK hJK,
    ω.index_floerConformalSobolevOperator_cappedCylindricalWeight_eq_of_isCompact hM hJu hJB
      (hKv 1) (hKv Complex.I) hud hK hKU hF hFK hJK⟩

include hω hH hHs hHinf hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm
  hδm huxp hδp in
/-- The operator on the cylinder of the capped datum of the exchanged Hamiltonians along `u ∘ φ'_1`
is Fredholm. -/
private theorem isFredholm_floerSobolevOperator_cappedCylinderComponent_exchangeEndData :
    (ω.floerSobolevOperator 2
      (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent (exchangeEndData H) L 1)
      (cappedCylinderComponent (exchangeEndData H) L Complex.I)
      (u ∘ positiveEndChart one)).IsFredholm := by
  obtain ⟨hHinf', hHzero', hXm', hXp', hxm', hndm', hxp', hndp', hδm', hδp'⟩ :=
    exchangeEndData_end_hypotheses ω hHinf hHone hXm hXp hxm hndm hxp hndp hδm hδp
  exact ω.isFredholm_floerSobolevOperator_cappedCylinderComponent hω (periodic_exchangeEndData hH)
    (contDiff_uncurry_exchangeEndData hHs) hHinf' hHzero' hL hXm' hXp' hxm' hxmper hndm' hxp'
    hxpper hndp' (J := fun ζ ↦ J (positiveEndChart one ζ)) hJ hJc hJRp hJRm hu huxm hδm' huxp hδp'

include hω hH hHs hHinf hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm
  hδm huxp hδp hM hJu hJB hud hK hKU hF hFK hJK in
/-- **The end member of the input-exchange family capped at `0` is Fredholm.** Let `F` be a
finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, let `H_q`
be jointly `C²` Hamiltonians of period one in `t`, with `H_1` and `H_∞(t + 1/2)` jointly `C³` and
their suspended vector fields globally Lipschitz, and let `L > 4`. Let `u` solve the Floer equation
of `J` and of the member `K_1` of the input-exchange family capped at `0` on the capped surface
`ℂ ∖ {1}` off a compact subset `K`, with `u` differentiable and `J` continuous and bounded along `u`
on the whole capped surface, its Floer operator and the target derivative of `J` along `u`
continuous on `K`, and with an essentially bounded coefficient field on conformal jets for the
cylindrical weight `ρ` of the capped surface. Read through the positive end chart `φ'_1` of the
input end at `1`, let `J` be `C¹` and `ω`-compatible, equal to `Jp_t` for `s ≥ R` and to `Jm_t`
for `s ≤ -R`, and let `u` be `C¹` with loops converging uniformly to a one-periodic orbit `xm` of
`H_∞(t + 1/2)` at `-∞` and to a one-periodic orbit `xp` of `H_1` at `+∞`, starting at
nondegenerate fixed points of the time-one maps, with slice defects tending uniformly to zero at
the corresponding ends. Then the realization
`D_u : W^{1,2}_0(ℂ ∖ {1}, F) → L²(ℂ ∖ {1}, F)` of the linearized Floer operator of `(J, K_1)` is
Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_cappedExchange_one :
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm := by
  exact (isFredholm_iff_and_index_eq_cappedCylinderComponent_exchangeEndData ω hH hHs hL hM hJu
    hJB hud hK hKU hF hFK hJK).1.2 <|
    isFredholm_floerSobolevOperator_cappedCylinderComponent_exchangeEndData ω hω hH hHs hHinf hHone
      hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm hδm huxp hδp

include hω hH hHs hHinf hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm
  hδm huxp hδp hM hJu hJB hud hK hKU hF hFK hJK in
/-- **The end member of the input-exchange family capped at `0` has the index of the continuation
cylinders.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchange_one`, let `J'₋` and
`J'₊` be `C¹` families of `ω`-compatible almost complex structures. Then the index of the
realization `D_u : W^{1,2}_0(ℂ ∖ {1}, F) → L²(ℂ ∖ {1}, F)` of the linearized Floer operator of
`(J, K_1)` is the index along `u ∘ φ'_1` of the linearized Floer operator of the continuation datum
`TauCeti.Floer.continuationHomotopy`, which is `H_∞(t + 1/2)` near `-∞` and `H_1` near `+∞`, with
the almost complex structures `TauCeti.Floer.continuationAlmostComplex h₀ J'₋ J'₊`. In particular
it does not depend on the neck length `L`, on the Hamiltonian `H_0` of the capped end or on `J`. -/
theorem index_floerConformalSobolevOperator_cappedExchange_one_eq_continuationHomotopy
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {Jm' Jp' : ℝ → F → AlmostComplexStructure F} {hJmt : ∀ t x, ω.Tames (Jm' t x)}
    {hJpt : ∀ t x, ω.Tames (Jp' t x)}
    (hJm' : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jm' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp' : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jp' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmc : ∀ t x, ω.Compatible (Jm' t x)) (hJpc : ∀ t x, ω.Compatible (Jp' t x)) :
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index =
      (ω.floerSobolevOperator 2
        (fun w y ↦ (continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt w y).toLinearMap
          |>.toContinuousLinearMap)
        (fun _ _ ↦ 0) (continuationHomotopy (fun t ↦ H inf (t + 1 / 2)) (H one))
        (u ∘ positiveEndChart one)).index := by
  obtain ⟨hHinf', hHzero', hXm', hXp', hxm', hndm', hxp', hndp', hδm', hδp'⟩ :=
    exchangeEndData_end_hypotheses ω hHinf hHone hXm hXp hxm hndm hxp hndp hδm hδp
  have h := ω.index_floerSobolevOperator_cappedCylinderComponent_eq_continuationHomotopy hω
    (periodic_exchangeEndData hH) (contDiff_uncurry_exchangeEndData hHs) hHinf' hHzero' hL hXm'
    hXp' hxm' hxmper hndm' hxp' hxpper hndp' (J := fun ζ ↦ J (positiveEndChart one ζ)) hJ hJc hJRp
    hJRm h₀ (hJmt := hJmt) (hJpt := hJpt) hJm' hJp' hJmc hJpc hu huxm hδm' huxp hδp'
  rw [exchangeEndData_inf, exchangeEndData_zero] at h
  rw [(isFredholm_iff_and_index_eq_cappedCylinderComponent_exchangeEndData ω hH hHs hL hM hJu hJB
    hud hK hKU hF hFK hJK).2
      (isFredholm_floerSobolevOperator_cappedCylinderComponent_exchangeEndData ω hω hH hHs hHinf
        hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm hδm huxp hδp), h]

include hω hH hHs hHinf hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm
  hδm huxp hδp hM hJu hJB hud hK hKU hF hFK hJK in
/-- **The index at the end member of the input-exchange family capped at `0`.** Under the hypotheses
of `TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchange_one`, the
realization `D_u : W^{1,2}_0(ℂ ∖ {1}, F) → L²(ℂ ∖ {1}, F)` of the linearized Floer operator of
`(J, K_1)` has index `CZ(H_1, xp) - CZ(H_∞(· + 1/2), xm)`, the difference of the Conley–Zehnder
indices (`TauCeti.SymplecticForm.orbitConleyZehnderIndex`) of the orbit at the input end at `1`
and of the orbit at the output end read through `φ'_1`. -/
theorem index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub :
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hHone.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex (hHinf.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) := by
  obtain ⟨hHinf', hHzero', hXm', hXp', hxm', hndm', hxp', hndp', hδm', hδp'⟩ :=
    exchangeEndData_end_hypotheses ω hHinf hHone hXm hXp hxm hndm hxp hndp hδm hδp
  have h := ω.index_floerSobolevOperator_cappedCylinderComponent_eq_orbitConleyZehnderIndex_sub hω
    (periodic_exchangeEndData hH) (contDiff_uncurry_exchangeEndData hHs) hHinf' hHzero' hL hXm'
    hXp' hxm' hxmper hndm' hxp' hxpper hndp' (J := fun ζ ↦ J (positiveEndChart one ζ)) hJ hJc hJRp
    hJRm hu huxm hδm' huxp hδp'
  rw [(isFredholm_iff_and_index_eq_cappedCylinderComponent_exchangeEndData ω hH hHs hL hM hJu hJB
    hud hK hKU hF hFK hJK).2
      (isFredholm_floerSobolevOperator_cappedCylinderComponent_exchangeEndData ω hω hH hHs hHinf
        hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm hδm huxp hδp), h,
    ω.orbitConleyZehnderIndex_congr _ _ _ _
      (fun t ↦ congrArg (fun G ↦ ω.hamiltonianVectorField (G t)) (exchangeEndData_zero H)) rfl,
    ω.orbitConleyZehnderIndex_congr _ _ _ _
      (fun t ↦ congrArg (fun G ↦ ω.hamiltonianVectorField (G t)) (exchangeEndData_inf H)) rfl]

include hω hH hHs hHone hL hXp hxp hxpper hndp hJ hJc hJRp hJRm hu huxp hδp hM hJu hJB hud hK hKU hF
  hFK hJK in
/-- **The index at the end member of the input-exchange family capped at `0`, in terms of the orbit
of `H_∞`.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchange_one` on the input
end, let `H_∞` be jointly `C³` with a globally Lipschitz suspended vector field, and let `y` be a
one-periodic orbit of `H_∞` starting at a nondegenerate fixed point of its time-one map. Suppose
that, read through `φ'_1`, the loops of `u` converge uniformly at `-∞` to the rotation
`t ↦ y(t + 1/2)` of `y` by half a period, with slice defects for `H_∞(t + 1/2)` tending uniformly to
zero. Then the realization `D_u : W^{1,2}_0(ℂ ∖ {1}, F) → L²(ℂ ∖ {1}, F)` of the linearized Floer
operator of `(J, K_1)` has index `CZ(H_1, xp) - CZ(H_∞, y)`. -/
theorem
index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub_of_rotation
    (hH₃ : ContDiff ℝ 3 (uncurry (H inf))) {Ky : ℝ≥0}
    (hXy : LipschitzWith Ky (ω.timeDependentHamiltonianSuspension (H inf))) {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H inf t) (y t)) t) (hyper : Periodic y 1)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H inf) hXy 0 1) (y 0))
    (huy : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (fun t ↦ y (t + 1 / 2))
      atBot (Icc 0 1))
    (hδy : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H inf (t + 1 / 2))) (u ∘ positiveEndChart one) (s, t)) 0
        atBot (Icc 0 1)) :
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hHone.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex (hH₃.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  -- The rotated orbit `t ↦ y(t + 1/2)` of `H_∞(t + 1/2)` is nondegenerate.
  have hXm := ω.lipschitzWith_timeDependentHamiltonianSuspension_comp_add_right hXy (1 / 2)
  have hxm (t : ℝ) : HasDerivAt (fun t ↦ y (t + 1 / 2))
      (ω.hamiltonianVectorField (H inf (t + 1 / 2)) (y (t + 1 / 2))) t :=
    (hy (t + 1 / 2)).comp_add_const t (1 / 2)
  have hndm : IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (fun t ↦ H inf (t + 1 / 2)) hXm 0 1) (y (0 + 1 / 2)) := by
    rw [zero_add]
    exact ω.isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right hXy hXm
      (hH₃.of_le (by norm_num)) (hH inf) hyper hy hndy
  rw [index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub ω hω hH
    hHs (hH₃.uncurry_comp_add_right _) hHone hL hXm hXp hxm
    (hyper.add_const (1 / 2)) hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huy hδy huxp hδp hM hJu hJB
    hud hK hKU hF hFK hJK]
  -- Rotating the time origin by half a period does not change the index of the orbit.
  congr 1
  exact ω.orbitConleyZehnderIndex_comp_add_right (hH₃.of_le (by norm_num)) (hH inf)
    (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) hyper (1 / 2)

end SymplecticForm

end TauCeti
