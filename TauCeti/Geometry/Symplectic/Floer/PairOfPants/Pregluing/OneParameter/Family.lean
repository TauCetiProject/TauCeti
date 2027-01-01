/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Family
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Parameter
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev

/-!
# Gluing broken pairs of pants in families of Floer data

Let `(J_λ, K_λ)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates
`ℝ × ℝ ≃ ℂ`, depending on a parameter `λ` in an open set `O` of a Banach space `P`, and varying with
`λ` over a compact subset of `S` only, as for a homotopy between two choices of data with the same
cylindrical ends. Let `(a, u)` be a solution of the family: `u` solves the Floer equation of the
data at `a`. Suppose that the end `q` of `u` converges exponentially to a one-periodic orbit `x`,
and let `v` be a Floer cylinder breaking off that end at `x`. This file glues `v` to `u` in the
family, for maps into a finite-dimensional symplectic vector space `(V, ω)`.

Suppose that `(a, u)` is a regular and isolated point of the family, so that the extended operator
`(η, μ) ↦ D_{a,u} η + S μ` (`TauCeti.SymplecticForm.floerConformalExtendedOperator`), with the
derivative `S` of the Floer operator in the parameter, is invertible, and that `v` is regular of
index one. For a path of data, `P = ℝ`, the operator `D_{a,u}` then has index `-1` and is not onto,
so gluing for the fixed data at `a` does not apply. When the parameter may move, `v` can be glued to
`u`, and the broken solution `(a, u, v)` is a limit of solutions of the family, one for each large
gluing parameter. In the construction of a chain homotopy between the pair-of-pants products of two
choices of data, such broken solutions are ends of the one-dimensional spaces of solutions over a
path of data.

* **Uniform invertibility.** Along the pre-glued pairs of pants `w_R = preglueEnd q x u v R`, the
  extended operator together with the end constraint `TauCeti.Floer.endConstraint` has an inverse
  bounded independently of the gluing parameter `R`
  (`exists_eventually_exists_inverse_floerConformalExtendedOperator_preglueEnd_prod_endConstraint`).
  The derivative `S` is supported over a compact set, away from the neck, and there `w_R = u`.
* **Gluing.** For every large `R` there is a unique pair of a section `ξ_R` satisfying the end
  constraint and a parameter `λ_R`, in balls of radius independent of `R` around `0` and `a`, such
  that `w_R + ξ_R` solves the Floer equation of the data at `λ_R`. Moreover `‖ξ_R‖` and
  `‖λ_R - a‖` are `O(e^{-κ R})`, and `w_R + ξ_R` is a classical solution on `S`, as smooth as the
  data (`exists_eventually_exists_endConstraint_eq_zero_ae_floerConformalFamilyField_preglueEnd`).

Both are in the namespace `TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily`. Since `ξ_R → 0`,
the glued maps break at the end of the family into `u` and `v`, by
`TauCeti.Floer.tendstoLocallyUniformlyOn_preglueEnd_add_continuousValue` and
`TauCeti.Floer.tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart`, while the
parameters `λ_R` converge to `a`.

For a single choice of data, where `D_u` itself is invertible, this is the gluing theorem of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Basic`. The proof is the
Newton step of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Parameter`, in which the
map and the parameter are corrected together.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing for families of data and the independence of the pair-of-pants
  product of the data.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on gluing for one-parameter families of data.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily

open Floer Real

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {H : Puncture → ℝ → V → ℝ}
  {q : Puncture} {Z : Set (ℝ × ℝ)} {O : Set P} {a : P} {n : ℕ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
  {Ks Kt : P → ℝ × ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ B Bv : ℝ} {p : ℝ≥0∞}

/-- The compact set over which the data of a family on the pair of pants vary has bounded height on
the end `q`. So for large `R` the pre-glued pairs of pants agree with `u`, with their derivatives,
over this set. -/
private theorem exists_forall_lt_and_preglueEnd_eq
    (h : IsCompactlyVaryingFloerFamily ω thricePuncturedSphereReal cylindricalWeight Z O a n
      (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt) :
    ∃ T : ℝ, (∀ z ∈ Z, (positiveEndCoord q z).1 < T) ∧ ∀ R, T + 1 ≤ R → ∀ z ∈ Z,
      preglueEnd q x u v R z = u z ∧ fderiv ℝ (preglueEnd q x u v R) z = fderiv ℝ u z := by
  have hne (z) (hz : z ∈ Z) := Puncture.ne_endCenter
    (mem_thricePuncturedSphereReal_iff.1 (h.subset hz)) q
  obtain ⟨T, hT⟩ := h.isCompact.exists_bound_of_continuousOn
    fun z hz ↦ (continuousAt_fst_positiveEndCoord q (hne z hz)).continuousWithinAt
  have hT' (z) (hz : z ∈ Z) : (positiveEndCoord q z).1 < T + 1 :=
    ((le_abs_self _).trans (hT z hz)).trans_lt (lt_add_one T)
  refine ⟨T + 1, hT', fun R hR z hz ↦ ?_⟩
  have he := preglueEnd_eventuallyEq_of_lt (x := x) (u := u) (v := v) (hne z hz)
    ((hT' z hz).trans_le (by linarith : T + 1 ≤ R - 1))
  exact ⟨he.eq_of_nhds, he.fderiv_eq⟩

/-- The parameter derivative of a family on the pair of pants, along a `C¹` map, vanishes on the end
`q` beyond the height of the compact set over which the data vary. -/
private theorem floerConformalParameterOperator_ae_eq_zero_of_le [Fact (1 ≤ p)]
    (h : IsCompactlyVaryingFloerFamily ω thricePuncturedSphereReal cylindricalWeight Z O a n
      (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) {T : ℝ}
    (hT : ∀ z ∈ Z, (positiveEndCoord q z).1 < T) (σ : P) :
    ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight, T ≤ (positiveEndCoord q z).1 →
      ω.floerConformalParameterOperator thricePuncturedSphereReal cylindricalWeight p
        (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt u a σ z = 0 := by
  filter_upwards [ω.coeFn_floerConformalParameterOperator
    (h.memLp_inv_sqrt_smul_floerParameterDeriv isWeight_cylindricalWeight h.base_mem hu p) σ,
    ae_areaMeasure_mem isOpen_thricePuncturedSphereReal.measurableSet] with z hz hzU hzT
  rw [hz, h.floerParameterDeriv_eq_zero h.base_mem hzU fun hZ ↦ (hT z hZ).not_ge hzT, zero_apply,
    smul_zero]

variable [CompleteSpace P] [Fact (1 ≤ p)]
  (h : IsCompactlyVaryingFloerFamily ω thricePuncturedSphereReal cylindricalWeight Z O a n
    (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt)
  (hH : ∀ q, Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
  (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJep : Periodic Je 1) (hR₁ : 2 ≤ R₁)
  (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J a (positiveEndChart q ζ) = Je ζ.2)
  (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
    Ks a z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
      Kt a z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
  (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
  (huF : ∀ z ∈ thricePuncturedSphereReal, ω.floerOperator
    (fun z y ↦ (J a z y).toLinearMap.toContinuousLinearMap) (Ks a) (Kt a) u z = 0)
  (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
  (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0) (hκ : 0 < κ)
  (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
  (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (-(κ * s)))
  (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
  (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (κ * s))
  (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
  (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv) (hp : 2 < p) (hpt : p ≠ ∞)
  (hbij : Bijective (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight p
    (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt u a))
  {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
  (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
  (hdim : Module.finrank ℝ (ω.floerSobolevOperator p
    (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) v).ker = 1)
  (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) p StripSobolev.stripMeasure)
  {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (fderiv ℝ v z₀ (1, 0)) ≠ 0)

include h hH hHs hJe hJep hR₁ hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvBv hp hpt
  hbij hQv hdim hj hl

/-- **The extended operator along the pre-glued pair of pants, with the end constraint, is uniformly
invertible.** Let the data `(J_λ, K_λ)` on `S` be a family that varies over a compact set, and let
the data at `a` agree beyond the height `R₁` of the end `q` with the data `Je`,
`positiveEndHamiltonian H q` of the end. Let `u` be a `C¹` Floer pair of pants for the data at `a`,
with bounded derivative, and `v` a `C³` Floer cylinder of period one, converging to the orbit `x` in
`C¹` at the exponential rate `κ > 0` at the end `q` and at `-∞`, and let the jet of `∂s v` be in
`Lᵖ`, `2 < p < ∞`. Suppose that the extended operator of the family at `(a, u)` is bijective, and
that `D_v` has a bounded right inverse and a one-dimensional kernel. Let `z₀` be a point and `l` a
functional with `l (∂s v z₀) ≠ 0`. Then for every large gluing parameter `R` the extended operator
at `(a, w_R)`, `w_R = preglueEnd q x u v R`, together with the end constraint of `l` at `z₀`, is
invertible, with an inverse of norm at most a constant independent of `R`. -/
theorem
    exists_eventually_exists_inverse_floerConformalExtendedOperator_preglueEnd_prod_endConstraint :
    ∃ A, ∀ᶠ R in atTop, ∃ I : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) ×
        ℝ →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p × P,
      ((ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight p
        (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R) a).prod ((endConstraint q p z₀ l R).comp (fst ℝ _ P))).comp I =
            ContinuousLinearMap.id ℝ _ ∧
      I.comp ((ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight p
        (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R) a).prod ((endConstraint q p z₀ l R).comp (fst ℝ _ P))) =
            ContinuousLinearMap.id ℝ _ ∧ ‖I‖ ≤ A := by
  obtain ⟨hJ1, hKs2, hKt2⟩ := (h.of_le n.zero_le).contDiffOn_apply h.base_mem
  rw [Nat.cast_zero, zero_add] at hJ1 hKs2 hKt2
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  -- The infinitesimal translation of `v` lies in the kernel of `D_v`, and crosses the level of `l`.
  obtain ⟨ζ, hζ, hζv⟩ := ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hp hpt
    (contDiff_uncurry_positiveEndHamiltonian hHs)
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe hv hvp hvF
    (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q
      (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJe hv1 hvBv).2.2 hj
  have hS (z) (hz : z ∈ thricePuncturedSphereReal) (y : V) :=
    prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz) (univ_mem (f := 𝓝 y))
  have hmem {ζ : ℝ × ℝ} (hζ : R₁ ≤ ζ.1) : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  obtain ⟨T, hT, hTu⟩ := h.exists_forall_lt_and_preglueEnd_eq (q := q) (x := x) (u := u) (v := v)
  have hM := h.memLp_top_floerConformalJetCoeff isWeight_cylindricalWeight h.base_mem hu
    fun z hz ↦ (((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z).le_opNorm (0, 1)).trans
      (by simpa using huB z hz)
  have hker := LinearMap.ker_eq_bot.2 hbij.1
  obtain ⟨Q, hQ⟩ : ∃ Q : _ →L[ℝ] _, (ω.floerConformalExtendedOperator thricePuncturedSphereReal
      cylindricalWeight p (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt u a).comp
        Q = ContinuousLinearMap.id ℝ _ :=
    ⟨(ContinuousLinearEquiv.ofBijective _ hker (LinearMap.range_eq_top.2 hbij.2)).symm,
      ContinuousLinearMap.ext fun y ↦ ContinuousLinearEquiv.ofBijective_apply_symm_apply _ hker _ y⟩
  rw [floerConformalExtendedOperator_def] at hker hQ
  obtain ⟨A, hA⟩ :=
    exists_eventually_exists_inverse_coprod_floerConformalW1pOperator_preglueEnd_prod_endConstraint
      ω hH q hHs hJe hJep (fun z hz y ↦ hJ1.contDiffAt (hS z hz y)) hR₁ hJeq
      (fun z hz y ↦ hKs2.contDiffAt (hS z hz y)) (fun z hz y ↦ hKt2.contDiffAt (hS z hz y))
      (fun ζ hζ ↦ hK _ (hmem hζ) (by rwa [fst_positiveEndCoord_positiveEndChart])) hx hxp hu
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff (J a) (Ks a) (Kt a) u _).1 (huF _ (hmem hζ))) hv1
      hvp hvF hvBv hκ hux hdux hvx hdvx hp hpt hM
      (h.floerConformalParameterOperator_ae_eq_zero_of_le hu hT) hQ hker hQv hdim
      (LinearMap.mem_ker.1 hζ) (z₀ := z₀) (l := l) (by rwa [hζv])
  refine ⟨A, ?_⟩
  filter_upwards [hA, eventually_ge_atTop (T + 1)] with R hR hRT
  rwa [floerConformalExtendedOperator_def, h.floerConformalParameterOperator_congr
    isOpen_thricePuncturedSphereReal.measurableSet h.base_mem (hTu R hRT)]

/-- **Gluing a broken pair of pants in a family of Floer data.** Let the data `(J_λ, K_λ)` on `S`,
`λ ∈ O`, be a family that varies over a compact set, with `J` of class `C^(n+1)` and `K` of class
`C^(n+2)`, and let `(a, u)` and `v` be as in
`exists_eventually_exists_inverse_floerConformalExtendedOperator_preglueEnd_prod_endConstraint`: a
solution of the family at which the extended operator is bijective, and a regular Floer cylinder of
index one which breaks off the end `q`. Let the structure and the zeroth-order term of the data at
`a` have Lipschitz derivatives in the target point, and let `v` have bounded derivative.

Then there are constants `C'` and `r > 0`, sections `ξ_R ∈ W^{1,p}_0(S)` and parameters `λ_R`, such
that the closed ball of radius `r` around `a` lies in `O`, and such that for every large gluing
parameter `R` the section `ξ_R` satisfies the end constraint of `l` at `z₀`, and `‖ξ_R‖` and
`‖λ_R - a‖` are at most `C' e^{-κ R}` and at most `r`. The pair `(ξ_R, λ_R)` is the unique pair
`(η, c)` with `η` satisfying the end constraint, `‖η‖ ≤ r` and `‖c - a‖ ≤ r`, for which `w_R + η`,
with `w_R = preglueEnd q x u v R`, solves the Floer equation of the data at `c` in jet form almost
everywhere on `S`. Moreover `w_R + ξ_R` is of class `C^(n+1)` on `S` and solves the Floer equation
of the data at `λ_R` at every point of `S`. -/
theorem exists_eventually_exists_endConstraint_eq_zero_ae_floerConformalFamilyField_preglueEnd
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {M N : ℝ≥0}
    (hJ : ∀ z, Differentiable ℝ fun y ↦ (J a z y).toLinearMap.toContinuousLinearMap)
    (hJL : ∀ z, LipschitzWith M
      (fderiv ℝ fun y ↦ (J a z y).toLinearMap.toContinuousLinearMap))
    (hG : ∀ z, Differentiable ℝ (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J a z y).toLinearMap.toContinuousLinearMap) (Ks a) (Kt a) z))
    (hGL : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J a z y).toLinearMap.toContinuousLinearMap) (Ks a) (Kt a) z)))
    (hKt : ∀ z, Differentiable ℝ (ω.hamiltonianVectorField (Kt a z))) :
    ∃ (C' r : ℝ) (ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p) (c : ℝ → P),
      0 < r ∧ Metric.closedBall a r ⊆ O ∧ ∀ᶠ R in atTop, endConstraint q p z₀ l R (ξ R) = 0 ∧
        ‖ξ R‖ ≤ C' * exp (-(κ * R)) ∧ ‖c R - a‖ ≤ C' * exp (-(κ * R)) ∧
        ‖ξ R‖ ≤ r ∧ ‖c R - a‖ ≤ r ∧
        (∀ (η : W1p V thricePuncturedSphereReal cylindricalWeight p) (c' : P),
          endConstraint q p z₀ l R η = 0 → ‖η‖ ≤ r → ‖c' - a‖ ≤ r →
          ((∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
            ω.floerConformalFamilyField hasBoundedGeometry_cylindricalWeight
              (fun c z y ↦ (J c z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v R) (η, c') z = 0) ↔ η = ξ R ∧ c' = c R)) ∧
        ContDiffOn ℝ (n + 1) (fun z ↦ preglueEnd q x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
            thricePuncturedSphereReal ∧
        ∀ z ∈ thricePuncturedSphereReal,
          ω.floerOperator (fun z y ↦ (J (c R) z y).toLinearMap.toContinuousLinearMap) (Ks (c R))
            (Kt (c R)) (fun z ↦ preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) z = 0 := by
  obtain ⟨A, hA⟩ :=
    h.exists_eventually_exists_inverse_floerConformalExtendedOperator_preglueEnd_prod_endConstraint
    hH hHs hJe hJep hR₁ hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvBv hp hpt hbij
    hQv hdim hj hl
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  obtain ⟨B', hB'⟩ := Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le
    hx hxp (hu.differentiableOn one_ne_zero) (hv1.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  obtain ⟨CF, hCF⟩ := exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    ω (hH q) hHs hJe.continuous hJeq hK hx hxp hu huF hv1 hvp hvF hκ hux hdux hvx hdvx p
  have hx2 : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
    (contDiff_uncurry_positiveEndHamiltonian hHs) hx
  have hw {R : ℝ} := contDiffOn_preglueEnd (q := q) (R := R) (hx2.of_le one_le_two) hxp hu hv1 hvp
  obtain ⟨T, -, hTu⟩ := h.exists_forall_lt_and_preglueEnd_eq (q := q) (x := x) (u := u) (v := v)
  -- The Newton step compares `w_R` with `u`, which solves the equation at `a`.
  obtain ⟨r, hr, hrO, hN⟩ := h.exists_pos_forall_exists_ae_floerConformalFamilyField_eq_zero
    (w₀ := u) (B := max B B') hasBoundedGeometry_cylindricalWeight
    finite_compl_thricePuncturedSphereReal hp hpt hJ hJL hG hGL hKt hu
    (fun z hz ↦ ((((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z).le_opNorm (0, 1)).trans
      (by simpa using huB z hz)).trans (le_max_left _ _))
    ((memLp_congr_ae ((ae_areaMeasure_mem isOpen_thricePuncturedSphereReal.measurableSet).mono
      fun z hz ↦ by rw [huF z hz, smul_zero])).2 MemLp.zero') ℝ A
  have hexp := (tendsto_const_mul_exp_neg_mul_atTop (2 * A * CF) hκ).eventually (ge_mem_nhds hr)
  have hsol := ((hA.and hB').and ((hCF.and hexp).and (eventually_ge_atTop (T + 1) |>.and
    (eventually_ge_atTop 1)))).mono
    fun R ⟨⟨⟨I, hI₁, hI₂, hIA⟩, hBR⟩, ⟨⟨hFm, hFn⟩, hRr⟩, hRT, hR⟩ ↦ by
      exact hN _ (hw hR) (fun z hz ↦ (hBR z hz).trans (le_max_right _ _)) hFm (hTu R hRT)
        (endConstraint q p z₀ l R) I hI₁ hI₂ hIA _ hFn (by rwa [← mul_assoc])
  obtain ⟨ξ, hξ⟩ := Filter.skolem.1 hsol
  obtain ⟨c, hc⟩ := Filter.skolem.1 hξ
  refine ⟨2 * A * CF, r, ξ, c, hr, hrO, ?_⟩
  filter_upwards [hc, hexp, eventually_ge_atTop 1] with R ⟨hξ0, hξn, hcn, huniq⟩ hRr hR
  rw [← mul_assoc] at hξn hcn
  obtain ⟨hξr, hcr⟩ := And.intro (hξn.trans hRr) (hcn.trans hRr)
  obtain ⟨hJn, hKsn, hKtn⟩ := h.contDiffOn_apply (hrO (mem_closedBall_iff_norm.2 hcr))
  have hsolv := (huniq (ξ R) (c R) hξ0 hξr hcr).2 ⟨rfl, rfl⟩
  simp only [floerConformalFamilyField_def, LinearMap.coe_toContinuousLinearMap'] at hsolv
  have hreg := contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
    (ℓ := (n + 1 : ℕ)) hasBoundedGeometry_cylindricalWeight hp hpt (by simp) (by exact_mod_cast hJn)
    (by exact_mod_cast hKsn) (by exact_mod_cast hKtn) (hw hR) hsolv
  exact ⟨hξ0, hξn, hcn, hξr, hcr, huniq, by exact_mod_cast hreg.1, hreg.2⟩

end TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily
