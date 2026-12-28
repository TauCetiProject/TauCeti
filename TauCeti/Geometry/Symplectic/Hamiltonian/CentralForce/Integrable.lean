/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable.EnergyMomentumMap

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Planar central forces are completely integrable

A particle of mass `m ≠ 0` in the plane, moving in a central potential `U`, has the energy
`H(q, p) = ‖p‖² / (2m) + U(‖q‖)` and the angular momentum `L(q, p) = q₁p₂ - q₂p₁`, written in an
orthonormal basis `b` of the plane `V`. Their **energy–momentum map** is
`F = (H, L) : V × V → ℝ²` (`TauCeti.centralForceEnergyMomentumMap`), the energy–momentum map
`TauCeti.energyMomentumMap` of `H` and `L` in the coordinates `TauCeti.energyMomentumCoord`. This
file determines where `H` and `L` are functionally independent, and concludes that `F` is a
completely integrable system.

Off the collision set `q = 0`, the point `(q, p)` is a critical point of `F` exactly when the
radial momentum vanishes, `⟪q, p⟫ = 0`, and `U'(‖q‖) = L² / (m ‖q‖³)`
(`TauCeti.isRegularPoint_centralForceEnergyMomentumMap_iff`). In terms of the effective potential
`U_ℓ(r) = ℓ² / (2 m r²) + U(r)` of the reduced radial motion, these are the points with `p_r = 0`
and `U_ℓ'(‖q‖) = 0` for `ℓ = L(q, p)`: the points of the circular orbits. At such a point the
Hamiltonian vector field of `H` is `L / (m ‖q‖²)` times that of `L`
(`TauCeti.stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian_eq_smul`), so circular
orbits are relative equilibria of the rotational symmetry; equivalently `dH = (L / (m ‖q‖²)) dL`
there (`TauCeti.fderiv_centralForceHamiltonian_eq_smul`), so the differential of `F` has rank one,
with image the line spanned by `(L / (m ‖q‖²), 1)`
(`TauCeti.range_fderiv_centralForceEnergyMomentumMap`). The critical values of `F` are the
pairs `(U_ℓ(r), ℓ)` with `r > 0` a critical point of `U_ℓ`
(`TauCeti.image_centralForceEnergyMomentumMap_setOf_not_isRegularPoint`).

On the punctured phase space `{(q, p) | q ≠ 0}` (`TauCeti.puncturedPhaseSpace`), the cotangent
bundle of the punctured plane, `H` and `L` Poisson-commute, and the points with `⟪q, p⟫ ≠ 0` are
dense and regular. So for every potential smooth on `(0, ∞)`, such as the Kepler potential, `F` is a
completely integrable system there (`TauCeti.isIntegrableSystem_centralForceEnergyMomentumMap`).

## Main declarations

* `TauCeti.centralForceEnergyMomentumMap`: the energy–momentum map `(H, L)`.
* `TauCeti.isRegularPoint_centralForceEnergyMomentumMap_iff`: `H` and `L` are independent at
  `(q, p)` with `q ≠ 0` unless `⟪q, p⟫ = 0` and `U'(‖q‖) = L² / (m ‖q‖³)`.
* `TauCeti.stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian_eq_smul`: on circular
  orbits `X_H = (L / (m ‖q‖²)) X_L`.
* `TauCeti.fderiv_centralForceHamiltonian_eq_smul`: on circular orbits `dH = (L / (m ‖q‖²)) dL`.
* `TauCeti.range_fderiv_centralForceEnergyMomentumMap`: at the critical points off the collision
  set the differential of `(H, L)` has image the line spanned by `(L / (m ‖q‖²), 1)`.
* `TauCeti.image_centralForceEnergyMomentumMap_setOf_not_isRegularPoint`: the critical values.
* `TauCeti.puncturedPhaseSpace`: the open set `{(q, p) | q ≠ 0}`.
* `TauCeti.contMDiff_centralForceHamiltonian_comp_subtypeVal`: a central-force Hamiltonian is as
  smooth on the punctured phase space as its potential is on `r > 0`.
* `TauCeti.coe_smul_puncturedPhaseSpace`: a group acting linearly on `V` acts on the punctured
  phase space by acting on positions and momenta alike, smoothly if it acts smoothly on `V`.
* `TauCeti.stdSymplecticForm_poissonBracket_comp_centralForceEnergyMomentumMap`: the functions
  `ℓ ∘ (H, L)` pairwise Poisson-commute.
* `TauCeti.poissonBracket_centralForceEnergyMomentumMap_comp_subtypeVal`: `H` and `L`
  Poisson-commute on every open set avoiding the collision set.
* `TauCeti.isIntegrableSystem_centralForceEnergyMomentumMap`: `(H, L)` is a completely integrable
  system on the punctured phase space.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8 and 49.
-/

public section

open Function Module Set
open scoped InnerProductSpace ContDiff Manifold Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V]

/-! ### The punctured phase space -/

variable (V) in
/-- The phase space `{(q, p) | q ≠ 0}` of a particle kept away from the centre of force: the
cotangent bundle `(V \ {0}) × V` of the punctured configuration space, as an open subset of
`V × V`. Singular central potentials such as the Kepler potential `-κ / ‖q‖` are smooth there. -/
def puncturedPhaseSpace : TopologicalSpace.Opens (V × V) :=
  ⟨{x | x.1 ≠ 0}, isOpen_ne_fun continuous_fst continuous_const⟩

@[simp]
theorem mem_puncturedPhaseSpace {x : V × V} : x ∈ puncturedPhaseSpace V ↔ x.1 ≠ 0 :=
  Iff.rfl

/-! ### Linear group actions on the punctured phase space -/

section PuncturedPhaseSpace

variable {G : Type*} [Group G] [DistribMulAction G V]

/-- A group acting linearly on `V` acts on the punctured phase space `{(q, p) | q ≠ 0}` by acting
on positions and momenta alike: for instance, a rotation keeps the particle away from the centre
of force. -/
instance : MulAction G (puncturedPhaseSpace V) where
  smul g x := ⟨g • (x : V × V), mem_puncturedPhaseSpace.2 <| by
    simpa [smul_ne_zero_iff_ne] using mem_puncturedPhaseSpace.1 x.property⟩
  one_smul x := Subtype.ext (one_smul G (x : V × V))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : V × V))

@[simp]
theorem coe_smul_puncturedPhaseSpace (g : G) (x : puncturedPhaseSpace V) :
    ((g • x : puncturedPhaseSpace V) : V × V) = g • (x : V × V) :=
  (rfl)

/-- A group acting continuously and linearly on `V` acts continuously on the punctured phase
space. -/
instance [TopologicalSpace G] [ContinuousSMul G V] : ContinuousSMul G (puncturedPhaseSpace V) :=
  ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

variable [NormedSpace ℝ V] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  {n : ℕ∞ω}

/-- A group acting smoothly and linearly on `V` acts smoothly on the punctured phase space. -/
instance [ContMDiffSMul I 𝓘(ℝ, V) n G V] :
    ContMDiffSMul I 𝓘(ℝ, V × V) n G (puncturedPhaseSpace V) where
  contMDiff_smul := by
    have hx : ContMDiff (I.prod 𝓘(ℝ, V × V)) 𝓘(ℝ, V × V) n
        fun p : G × puncturedPhaseSpace V ↦ (p.2 : V × V) :=
      contMDiff_subtypeVal.comp contMDiff_snd
    have hsmul := contMDiff_smul (I := I) (I' := 𝓘(ℝ, V)) (n := n) (G := G) (M := V)
    have hfst : ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ, V) n Prod.fst := contDiff_fst.contMDiff
    have hsnd : ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ, V) n Prod.snd := contDiff_snd.contMDiff
    exact (ContMDiff.subtypeVal_comp_iff (puncturedPhaseSpace V) _).1 <|
      (hsmul.comp (contMDiff_fst.prodMk (hfst.comp hx))).prodMk_space
        (hsmul.comp (contMDiff_fst.prodMk (hsnd.comp hx)))

/-- Each element of a group acting smoothly and linearly on `V` acts smoothly on the punctured
phase space. -/
instance [ContMDiffConstSMul 𝓘(ℝ, V) n G V] :
    ContMDiffConstSMul 𝓘(ℝ, V × V) n G (puncturedPhaseSpace V) := by
  refine ⟨fun g ↦ (ContMDiff.subtypeVal_comp_iff (puncturedPhaseSpace V) _).1 ?_⟩
  have hsmul := ContMDiffConstSMul.contMDiff_const_smul (I := 𝓘(ℝ, V)) (n := n) (M := V) g
  have hfst : ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ, V) n Prod.fst := contDiff_fst.contMDiff
  have hsnd : ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ, V) n Prod.snd := contDiff_snd.contMDiff
  exact (hsmul.comp (hfst.comp contMDiff_subtypeVal)).prodMk_space
    (hsmul.comp (hsnd.comp contMDiff_subtypeVal))

end PuncturedPhaseSpace

variable [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin 2) ℝ V)

/-- The **energy–momentum map** `(H, L)` of a particle of mass `m` in the central potential `U`
in the plane, where `H(q, p) = ‖p‖² / (2m) + U(‖q‖)` is the energy and `L = q₁p₂ - q₂p₁` is the
angular momentum in the coordinates of the orthonormal basis `b`. -/
noncomputable def centralForceEnergyMomentumMap (m : ℝ) (U : ℝ → ℝ) : V × V → Fin 2 → ℝ :=
  energyMomentumCoord ∘ energyMomentumMap (centralForceHamiltonian m U)
    fun x ↦ LinearMap.toSpanSingleton ℝ ℝ (angularMomentum (b 0) (b 1) x)

/-- The energy–momentum map of a planar central force is the energy–momentum map
`TauCeti.energyMomentumMap` of the energy and the angular momentum, in the coordinates
`TauCeti.energyMomentumCoord`. -/
theorem centralForceEnergyMomentumMap_def (m : ℝ) (U : ℝ → ℝ) :
    centralForceEnergyMomentumMap b m U =
      energyMomentumCoord ∘ energyMomentumMap (centralForceHamiltonian m U)
        fun x ↦ LinearMap.toSpanSingleton ℝ ℝ (angularMomentum (b 0) (b 1) x) :=
  (rfl)

@[simp]
theorem centralForceEnergyMomentumMap_zero (m : ℝ) (U : ℝ → ℝ) (x : V × V) :
    centralForceEnergyMomentumMap b m U x 0 = centralForceHamiltonian m U x := by
  simp [centralForceEnergyMomentumMap_def]

@[simp]
theorem centralForceEnergyMomentumMap_one (m : ℝ) (U : ℝ → ℝ) (x : V × V) :
    centralForceEnergyMomentumMap b m U x 1 = angularMomentum (b 0) (b 1) x := by
  simp [centralForceEnergyMomentumMap_def]

/-- Two states have the same image under the energy–momentum map exactly when they have the same
energy and the same angular momentum. -/
theorem centralForceEnergyMomentumMap_eq_iff {m : ℝ} {U : ℝ → ℝ} {x y : V × V} :
    centralForceEnergyMomentumMap b m U x = centralForceEnergyMomentumMap b m U y ↔
      centralForceHamiltonian m U x = centralForceHamiltonian m U y ∧
        angularMomentum (b 0) (b 1) x = angularMomentum (b 0) (b 1) y := by
  simp [centralForceEnergyMomentumMap_def]

/-- Away from the collision set, the derivative of the energy–momentum map has the two rows
`dH = ((U'(‖q‖) / ‖q‖) q, p / m)` and `dL = (⟪p, b₁⟫ b₀ - ⟪p, b₀⟫ b₁, ⟪q, b₀⟫ b₁ - ⟪q, b₁⟫ b₀)`,
written as pairs of partial gradients. -/
theorem hasFDerivAt_centralForceEnergyMomentumMap {m : ℝ} {U : ℝ → ℝ} {U' : ℝ} {x : V × V}
    (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) :
    HasFDerivAt (centralForceEnergyMomentumMap b m U)
      (ContinuousLinearMap.pi ![
        (innerSL ℝ ((U' / ‖x.1‖) • x.1)).coprod (innerSL ℝ (m⁻¹ • x.2)),
        (innerSL ℝ (⟪x.2, b 1⟫_ℝ • b 0 - ⟪x.2, b 0⟫_ℝ • b 1)).coprod
          (innerSL ℝ (⟪x.1, b 0⟫_ℝ • b 1 - ⟪x.1, b 1⟫_ℝ • b 0))]) x := by
  rw [centralForceEnergyMomentumMap_def]
  refine (hasFDerivAt_energyMomentumMap (Module.Basis.singleton Unit ℝ) energyMomentumCoord
    (hasFDerivAt_centralForceHamiltonian hU hq)
    fun _ ↦ by
      simp only [Module.Basis.singleton_apply, LinearMap.toSpanSingleton_apply_one]
      exact hasFDerivAt_angularMomentum (b 0) (b 1) x).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
  fin_cases i <;> simp

/-- On a circular orbit, where `⟪q, p⟫ = 0` and `U' = L² / (m ‖q‖³)`, the partial gradients of the
energy are those of the angular momentum multiplied by the angular velocity `L / (m ‖q‖²)`. -/
private theorem smul_eq_smul_of_circular {m U' : ℝ} {q p : V} (hq : q ≠ 0)
    (h0 : ⟪q, p⟫_ℝ = 0) (hU' : U' = angularMomentum (b 0) (b 1) (q, p) ^ 2 / (m * ‖q‖ ^ 3)) :
    (U' / ‖q‖) • q = (angularMomentum (b 0) (b 1) (q, p) / (m * ‖q‖ ^ 2)) •
        (⟪p, b 1⟫_ℝ • b 0 - ⟪p, b 0⟫_ℝ • b 1) ∧
      m⁻¹ • p = (angularMomentum (b 0) (b 1) (q, p) / (m * ‖q‖ ^ 2)) •
        (⟪q, b 0⟫_ℝ • b 1 - ⟪q, b 1⟫_ℝ • b 0) := by
  have hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 b.orthonormal
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hqq := b.real_inner_fin_two q q
  rw [real_inner_self_eq_norm_sq] at hqq
  have hqp := (b.real_inner_fin_two q p).symm.trans h0
  set L := angularMomentum (b 0) (b 1) (q, p) with hL
  rw [angularMomentum_apply] at hL
  -- In the plane, `p ⊥ q` forces `‖q‖² p = L (-q₁, q₀)`.
  have hp₀ : ‖q‖ ^ 2 * ⟪p, b 0⟫_ℝ = -⟪q, b 1⟫_ℝ * L := by
    rw [hL, hqq]; linear_combination ⟪q, b 0⟫_ℝ * hqp
  have hp₁ : ‖q‖ ^ 2 * ⟪p, b 1⟫_ℝ = ⟪q, b 0⟫_ℝ * L := by
    rw [hL, hqq]; linear_combination ⟪q, b 1⟫_ℝ * hqp
  constructor <;> refine InnerProductSpace.ext_inner_left_basis b.toBasis fun i ↦ ?_ <;>
    fin_cases i <;> simp [inner_smul_right, inner_sub_right, hb, real_inner_comm, hU'] <;>
    field_simp
  · linear_combination -L * m⁻¹ * hp₁
  · linear_combination L * m⁻¹ * hp₀
  · linear_combination m⁻¹ * hp₀
  · linear_combination m⁻¹ * hp₁

/-- The reverse direction of `isRegularPoint_centralForceEnergyMomentumMap_iff`: off the collision
set, a vanishing combination `s dH + t dL` forces `s = t = 0` unless `⟪q, p⟫ = 0` and
`U' = L² / (m ‖q‖³)`. -/
private theorem eq_zero_of_smul_add_smul_eq_zero {m U' : ℝ} (hm : m ≠ 0) {q p : V} (hq : q ≠ 0)
    (hnc : ¬(⟪q, p⟫_ℝ = 0 ∧ U' = angularMomentum (b 0) (b 1) (q, p) ^ 2 / (m * ‖q‖ ^ 3)))
    {s t : ℝ}
    (hst : s • (innerSL ℝ ((U' / ‖q‖) • q)).coprod (innerSL ℝ (m⁻¹ • p)) +
      t • (innerSL ℝ (⟪p, b 1⟫_ℝ • b 0 - ⟪p, b 0⟫_ℝ • b 1)).coprod
        (innerSL ℝ (⟪q, b 0⟫_ℝ • b 1 - ⟪q, b 1⟫_ℝ • b 0)) = 0) :
    s = 0 ∧ t = 0 := by
  have hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hqp := b.real_inner_fin_two q p
  have hqq := b.real_inner_fin_two q q
  rw [real_inner_self_eq_norm_sq] at hqq
  set L := angularMomentum (b 0) (b 1) (q, p) with hL
  rw [angularMomentum_apply] at hL
  set q₀ := ⟪q, b 0⟫_ℝ with hq₀
  set q₁ := ⟪q, b 1⟫_ℝ with hq₁
  set p₀ := ⟪p, b 0⟫_ℝ with hp₀
  set p₁ := ⟪p, b 1⟫_ℝ with hp₁
  set r := ‖q‖
  have e (v w : V) := DFunLike.congr_fun hst (v, w)
  have e₁ := e (b 0) 0
  have e₂ := e (b 1) 0
  have e₃ := e 0 (b 0)
  have e₄ := e 0 (b 1)
  simp [hb, ← hq₀, ← hq₁, ← hp₀, ← hp₁] at e₁ e₂ e₃ e₄
  field_simp at e₁ e₂ e₃ e₄
  rcases eq_or_ne s 0 with rfl | hs
  · -- With `s = 0`, the last two equations say `t q = 0`.
    have h : t ^ 2 * r ^ 2 * m = 0 := by
      rw [hqq]
      linear_combination (t * q₀) * e₄ - (t * q₁) * e₃
    exact ⟨rfl, pow_eq_zero_iff two_ne_zero |>.1 <| (mul_eq_zero.1 <|
      (mul_eq_zero.1 h).resolve_right hm).resolve_right (pow_ne_zero 2 hr)⟩
  · -- With `s ≠ 0`, the momentum is perpendicular to `q` and `s r U' = -t L`,
    -- `s L = -m t r²`, which together say `U'(r) = L² / (m r³)`.
    refine (hnc ⟨?_, ?_⟩).elim
    · have h : s * ⟪q, p⟫_ℝ = 0 := by
        rw [hqp]
        linear_combination q₀ * e₃ + q₁ * e₄
      exact (mul_eq_zero.1 h).resolve_left hs
    · have hA : s * r * U' + t * L = 0 := by
        refine (mul_eq_zero.1 (?_ : r * (s * r * U' + t * L) = 0)).resolve_left hr
        rw [hL]
        linear_combination q₀ * e₁ + q₁ * e₂ + s * U' * hqq
      have hB : s * L + m * t * r ^ 2 = 0 := by
        rw [hL]
        linear_combination q₀ * e₄ - q₁ * e₃ + m * t * hqq
      rw [eq_div_iff (mul_ne_zero hm (pow_ne_zero 3 hr))]
      have h : s ^ 2 * (U' * (m * r ^ 3) - L ^ 2) = 0 := by
        linear_combination m * r ^ 2 * s * hA - s * L * hB
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 hs))

/-- For a single momentum `j` on a normed space, read as `J(y) = (t ↦ t j(y))`, the
relation `s dH + dJ_t = 0` between the differentials of the components of the energy–momentum map
is `s dH + t dj = 0`. -/
private theorem smul_mvfderiv_add_mvfderiv_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H j : E → ℝ} {H' j' : E →L[ℝ] ℝ} {x : E} (hH : HasFDerivAt H H' x)
    (hj : HasFDerivAt j j' x) (s t : ℝ) :
    s • mvfderiv 𝓘(ℝ, E) H x +
      mvfderiv 𝓘(ℝ, E) (fun y ↦ LinearMap.toSpanSingleton ℝ ℝ (j y) t) x = 0 ↔
        s • H' + t • j' = 0 := by
  have hH' : mvfderiv 𝓘(ℝ, E) H x = H' := by
    rw [mvfderiv_eq_fderiv]
    exact hH.fderiv
  have hj' : mvfderiv 𝓘(ℝ, E) (fun y ↦ LinearMap.toSpanSingleton ℝ ℝ (j y) t) x = t • j' := by
    simp only [LinearMap.toSpanSingleton_apply]
    rw [mvfderiv_eq_fderiv]
    exact (hj.const_smul t).fderiv
  rw [hH', hj']
  -- The tangent space of `E` at `x` is `E`.
  exact Iff.rfl

/-- **The critical points of a planar central force.** At a point `(q, p)` off the collision set
`q = 0`, the differentials of the energy `H` and of the angular momentum `L` are linearly dependent
exactly when the radial momentum `⟪q, p⟫ / ‖q‖` vanishes and `U'(‖q‖) = L² / (m ‖q‖³)`. With the
effective potential `U_L(r) = L² / (2 m r²) + U(r)`, the second condition says that `‖q‖` is a
critical point of `U_L`: the point lies on a circular orbit, or is a rest point when `L = 0`.
Everywhere else `(H, L)` is a submersion. -/
theorem isRegularPoint_centralForceEnergyMomentumMap_iff {m : ℝ} (hm : m ≠ 0) {U : ℝ → ℝ}
    {U' : ℝ} {x : V × V} (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) :
    IsRegularPoint 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ) (centralForceEnergyMomentumMap b m U) x ↔
      ¬(⟪x.1, x.2⟫_ℝ = 0 ∧ U' = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3)) := by
  rw [centralForceEnergyMomentumMap_def, isRegularPoint_energyMomentumMap_iff]
  refine (forall₂_congr fun s t ↦ imp_congr_left (smul_mvfderiv_add_mvfderiv_eq_zero_iff
    (hasFDerivAt_centralForceHamiltonian hU hq) (hasFDerivAt_angularMomentum (b 0) (b 1) x)
    s t)).trans ?_
  obtain ⟨q, p⟩ := x
  dsimp only at hq hU ⊢
  refine ⟨fun h ⟨h0, hU'⟩ ↦ ?_, fun hnc s t hst ↦ ?_⟩
  · -- At a critical point `dH = (L / (m r²)) dL`.
    obtain ⟨hvq, hvp⟩ := smul_eq_smul_of_circular b hq h0 hU'
    obtain ⟨h1, -⟩ := h 1 (-(angularMomentum (b 0) (b 1) (q, p) / (m * ‖q‖ ^ 2))) <| by
      rw [hvq, hvp]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp
      ring
    exact one_ne_zero h1
  · exact eq_zero_of_smul_add_smul_eq_zero b hm hq hnc hst

/-- **Circular orbits are relative equilibria.** At a point `(q, p)` with `⟪q, p⟫ = 0` and
`U'(‖q‖) = L² / (m ‖q‖³)`, the Hamiltonian vector field of the energy is the Hamiltonian vector
field of the angular momentum, the infinitesimal rotation of the plane, multiplied by the angular
velocity `L / (m ‖q‖²)`: there the motion is tangent to the rotation of the circle of radius
`‖q‖`. -/
theorem stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian_eq_smul
    [FiniteDimensional ℝ V] {m : ℝ} {U : ℝ → ℝ} {U' : ℝ} {x : V × V}
    (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : U' = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3)) :
    (stdSymplecticForm (V := V)).hamiltonianVectorField (centralForceHamiltonian m U) x =
      (angularMomentum (b 0) (b 1) x / (m * ‖x.1‖ ^ 2)) •
        (stdSymplecticForm (V := V)).hamiltonianVectorField (angularMomentum (b 0) (b 1)) x := by
  obtain ⟨q, p⟩ := x
  obtain ⟨hvq, hvp⟩ := smul_eq_smul_of_circular b hq h0 hU'
  rw [stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian hU hq,
    stdSymplecticForm_hamiltonianVectorField_angularMomentum]
  dsimp only
  rw [hvq, hvp, Prod.smul_mk, ← smul_neg, neg_sub]

/-- **On circular orbits the energy is critical along the rotation.** At a point `(q, p)` with
`⟪q, p⟫ = 0` and `U'(‖q‖) = L² / (m ‖q‖³)`, the differential of the energy is the angular velocity
`Ω = L / (m ‖q‖²)` times the differential of the angular momentum, `dH = Ω dL`. -/
theorem fderiv_centralForceHamiltonian_eq_smul [FiniteDimensional ℝ V] {m : ℝ} {U : ℝ → ℝ}
    {U' : ℝ} {x : V × V} (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : U' = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3)) :
    fderiv ℝ (centralForceHamiltonian m U) x =
      (angularMomentum (b 0) (b 1) x / (m * ‖x.1‖ ^ 2)) •
        fderiv ℝ (angularMomentum (b 0) (b 1)) x := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [smul_apply, ← SymplecticForm.apply_hamiltonianVectorField (stdSymplecticForm (V := V)),
    ← SymplecticForm.apply_hamiltonianVectorField (stdSymplecticForm (V := V)),
    stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian_eq_smul b hU hq h0 hU']
  simp

/-- Away from the collision set, the differential of the energy–momentum map has the components
`dH` and `dL`. -/
theorem fderiv_centralForceEnergyMomentumMap_apply {m : ℝ} {U : ℝ → ℝ} {U' : ℝ} {x : V × V}
    (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) (v : V × V) :
    fderiv ℝ (centralForceEnergyMomentumMap b m U) x v =
      ![fderiv ℝ (centralForceHamiltonian m U) x v,
        fderiv ℝ (angularMomentum (b 0) (b 1)) x v] := by
  rw [(hasFDerivAt_centralForceEnergyMomentumMap b hU hq).fderiv,
    (hasFDerivAt_centralForceHamiltonian hU hq).fderiv, (hasFDerivAt_angularMomentum _ _ x).fderiv]
  ext i
  fin_cases i <;> simp

/-- On a circular orbit, the differential of the energy–momentum map sends `v` to
`dL(v) (Ω, 1)`, for the angular velocity `Ω = L / (m ‖q‖²)`. -/
theorem fderiv_centralForceEnergyMomentumMap_apply_eq_smul [FiniteDimensional ℝ V] {m : ℝ}
    {U : ℝ → ℝ} {U' : ℝ} {x : V × V} (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0)
    (h0 : ⟪x.1, x.2⟫_ℝ = 0) (hU' : U' = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3))
    (v : V × V) :
    fderiv ℝ (centralForceEnergyMomentumMap b m U) x v =
      fderiv ℝ (angularMomentum (b 0) (b 1)) x v •
        ![angularMomentum (b 0) (b 1) x / (m * ‖x.1‖ ^ 2), 1] := by
  rw [fderiv_centralForceEnergyMomentumMap_apply b hU hq,
    fderiv_centralForceHamiltonian_eq_smul b hU hq h0 hU']
  ext i
  fin_cases i <;> simp [mul_comm]

/-- The angular momentum changes at the rate `‖q‖²` when the momentum moves along the rotated
position `⟪q, b₀⟫ b₁ - ⟪q, b₁⟫ b₀`. -/
private theorem fderiv_angularMomentum_apply_rotation (x : V × V) :
    fderiv ℝ (angularMomentum (b 0) (b 1)) x
        (0, ⟪x.1, b 0⟫_ℝ • b 1 - ⟪x.1, b 1⟫_ℝ • b 0) = ‖x.1‖ ^ 2 := by
  have hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 b.orthonormal
  rw [← real_inner_self_eq_norm_sq, b.real_inner_fin_two x.1 x.1]
  simp [fderiv_angularMomentum_apply, angularMomentum_apply, inner_sub_right, inner_smul_right, hb,
    real_inner_comm]

/-- **The image of the differential on a circular orbit.** At a point `(q, p)` with
`⟪q, p⟫ = 0` and `U'(‖q‖) = L² / (m ‖q‖³)`, the differential of the energy–momentum map has image
the line spanned by `(Ω, 1)`, for the angular velocity `Ω = L / (m ‖q‖²)`. -/
theorem range_fderiv_centralForceEnergyMomentumMap [FiniteDimensional ℝ V] {m : ℝ} {U : ℝ → ℝ}
    {U' : ℝ} {x : V × V} (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : U' = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3)) :
    (fderiv ℝ (centralForceEnergyMomentumMap b m U) x).range =
      Submodule.span ℝ {![angularMomentum (b 0) (b 1) x / (m * ‖x.1‖ ^ 2), 1]} := by
  have hT := fderiv_centralForceEnergyMomentumMap_apply_eq_smul b hU hq h0 hU'
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨_, (hT v).symm⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨(‖x.1‖ ^ 2)⁻¹ • (0, ⟪x.1, b 0⟫_ℝ • b 1 - ⟪x.1, b 1⟫_ℝ • b 0), ?_⟩
    rw [ContinuousLinearMap.coe_coe, hT, map_smul, fderiv_angularMomentum_apply_rotation,
      smul_eq_mul, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hq)), one_smul]

/-- **The critical values of a planar central force.** The images under the energy–momentum map
of the critical points off the collision set are the pairs `(U_ℓ(r), ℓ)` of an effective energy
`U_ℓ(r) = ℓ² / (2 m r²) + U(r)` and an angular momentum `ℓ` such that `r > 0` is a critical point
of the effective potential, `U'(r) = ℓ² / (m r³)`. -/
theorem image_centralForceEnergyMomentumMap_setOf_not_isRegularPoint {m : ℝ} (hm : m ≠ 0)
    {U : ℝ → ℝ} (hU : DifferentiableOn ℝ U (Ioi 0)) :
    centralForceEnergyMomentumMap b m U '' {x | x.1 ≠ 0 ∧
        ¬IsRegularPoint 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ) (centralForceEnergyMomentumMap b m U) x} =
      {v | ∃ r > 0, deriv U r = v 1 ^ 2 / (m * r ^ 3) ∧ v 0 = v 1 ^ 2 / (2 * m * r ^ 2) + U r} := by
  have hU' {r : ℝ} (hr : 0 < r) : HasDerivAt U (deriv U r) r :=
    (hU.differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  ext v
  constructor
  · rintro ⟨⟨q, p⟩, ⟨hq, hx⟩, rfl⟩
    dsimp only at hq
    have hr : 0 < ‖q‖ := norm_pos_iff.2 hq
    rw [isRegularPoint_centralForceEnergyMomentumMap_iff b hm (hU' hr) hq, not_not] at hx
    obtain ⟨h0, hd⟩ := hx
    refine ⟨‖q‖, hr, by simpa using hd, ?_⟩
    -- With `p ⊥ q`, the bivector identity reads `L² = ‖q‖² ‖p‖²`.
    have hL := sq_angularMomentum b (q, p)
    dsimp only at hL
    rw [h0] at hL
    simp only [centralForceEnergyMomentumMap_zero, centralForceEnergyMomentumMap_one,
      centralForceHamiltonian_apply, hL]
    field_simp
    ring
  · rintro ⟨r, hr, hd, hv⟩
    have hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 b.orthonormal
    have hn (i : Fin 2) : ‖b i‖ = 1 := b.orthonormal.1 i
    -- The circular orbit of radius `r` through `r b₀`, with angular momentum `v 1`.
    have hq : r • b 0 ≠ 0 := smul_ne_zero hr.ne' (b.orthonormal.ne_zero 0)
    have hnq : ‖r • b 0‖ = r := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]
    have hL : angularMomentum (b 0) (b 1) (r • b 0, (v 1 / r) • b 1) = v 1 := by
      simp [inner_smul_left, hb]
      field_simp
    refine ⟨(r • b 0, (v 1 / r) • b 1), ⟨hq, ?_⟩, ?_⟩
    · rw [isRegularPoint_centralForceEnergyMomentumMap_iff b hm (hnq ▸ hU' hr) hq, not_not]
      refine ⟨by simp [inner_smul_left, inner_smul_right, hb], ?_⟩
      dsimp only
      rw [hL, hnq, hd]
    · funext i
      fin_cases i
      · simp only [Fin.zero_eta, centralForceEnergyMomentumMap_zero, centralForceHamiltonian_apply,
          hnq, norm_smul, hn, mul_one, Real.norm_eq_abs, hv]
        rw [abs_div, abs_of_pos hr, div_pow, sq_abs]
        field_simp
      · simpa using hL

/-- Away from the collision set, the energy–momentum map is `C^n` at `(q, p)` when the potential
is `C^n` at `‖q‖`. -/
theorem contDiffAt_centralForceEnergyMomentumMap {m : ℝ} {U : ℝ → ℝ} {n : WithTop ℕ∞} {x : V × V}
    (hU : ContDiffAt ℝ n U ‖x.1‖) (hq : x.1 ≠ 0) :
    ContDiffAt ℝ n (centralForceEnergyMomentumMap b m U) x := by
  rw [centralForceEnergyMomentumMap_def]
  exact (contDiffAt_energyMomentumMap_iff (Module.Basis.singleton Unit ℝ) energyMomentumCoord).2
    ⟨contDiffAt_centralForceHamiltonian hU hq,
      fun _ ↦ by
        simp only [Module.Basis.singleton_apply, LinearMap.toSpanSingleton_apply_one]
        exact (contDiff_angularMomentum (b 0) (b 1)).contDiffAt⟩

/-- A central-force Hamiltonian `‖p‖² / (2m) + U(‖q‖)` is `C^n` on the punctured phase space when
the potential `U` is `C^n` on `r > 0`. -/
theorem contMDiff_centralForceHamiltonian_comp_subtypeVal {m : ℝ} {U : ℝ → ℝ} {n : WithTop ℕ∞}
    (hU : ∀ r, 0 < r → ContDiffAt ℝ n U r) :
    ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ) n
      (centralForceHamiltonian m U ∘ (Subtype.val : puncturedPhaseSpace V → V × V)) := fun x ↦
  have hq := mem_puncturedPhaseSpace.1 x.property
  (contDiffAt_centralForceHamiltonian (hU _ (norm_pos_iff.2 hq)) hq).contMDiffAt.comp x
    (contMDiff_subtypeVal x)

/-- The points of the punctured phase space with nonzero radial momentum, `⟪q, p⟫ ≠ 0`, are
dense. -/
theorem dense_setOf_inner_ne_zero :
    Dense {x : puncturedPhaseSpace V | ⟪(x : V × V).1, (x : V × V).2⟫_ℝ ≠ 0} := by
  rintro ⟨⟨q, p⟩, hq⟩
  rcases ne_or_eq ⟪q, p⟫_ℝ 0 with h | h
  · exact subset_closure h
  -- When `⟪q, p⟫ = 0`, the points `(q, p + ε q)` with `ε ≠ 0` have `⟪q, p + ε q⟫ = ε ‖q‖² ≠ 0`.
  have hq' : q ≠ 0 := hq
  let g (ε : ℝ) : puncturedPhaseSpace V := ⟨(q, p + ε • q), hq⟩
  have hg : Filter.Tendsto g (𝓝[≠] 0) (𝓝 ⟨(q, p), hq⟩) := by
    have hc : Continuous g := (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const))).subtype_mk _
    simpa [g] using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  refine mem_closure_of_tendsto hg ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa [g, inner_add_right, inner_smul_right, h, hq'] using hε

/-- **The energy–momentum map is involutive.** For any two linear functionals `ℓ, ℓ'` on `ℝ²`,
the functions `ℓ ∘ (H, L)` and `ℓ' ∘ (H, L)` Poisson-commute at every point, since `{H, L} = 0`. -/
theorem stdSymplecticForm_poissonBracket_comp_centralForceEnergyMomentumMap
    [FiniteDimensional ℝ V] (m : ℝ) (U : ℝ → ℝ) (ℓ ℓ' : (Fin 2 → ℝ) →L[ℝ] ℝ) (x : V × V) :
    (stdSymplecticForm (V := V)).poissonBracket (ℓ ∘ centralForceEnergyMomentumMap b m U)
      (ℓ' ∘ centralForceEnergyMomentumMap b m U) x = 0 := by
  have h (ℓ : (Fin 2 → ℝ) →L[ℝ] ℝ) : ℓ ∘ centralForceEnergyMomentumMap b m U = fun y ↦
      ℓ (Pi.single 0 1) * centralForceHamiltonian m U y +
        ℓ (Pi.single 1 1) * angularMomentum (b 0) (b 1) y := by
    funext y
    simp only [centralForceEnergyMomentumMap_def, Function.comp_apply, map_energyMomentumCoord,
      energyMomentumMap_fst, energyMomentumMap_snd, LinearMap.toSpanSingleton_apply_one]
  rw [h, h, SymplecticForm.poissonBracket_comb,
    stdSymplecticForm_poissonBracket_centralForceHamiltonian_angularMomentum, mul_zero]

/-- The energy and the angular momentum Poisson-commute on every open set of `V × V`, with the
restriction of the standard symplectic form. -/
private theorem poissonBracket_centralForceHamiltonian_angularMomentum_comp_subtypeVal
    [FiniteDimensional ℝ V] {m : ℝ} {U : ℝ → ℝ} {W : TopologicalSpace.Opens (V × V)} (x : W) :
    SmoothTwoForm.poissonBracket
      (SmoothForm.mpullback (Subtype.val : W → V × V) contMDiff_subtypeVal
        (stdSymplecticForm (V := V)).constSmooth)
      (centralForceHamiltonian m U ∘ Subtype.val) (angularMomentum (b 0) (b 1) ∘ Subtype.val)
      x = 0 := by
  rw [SmoothTwoForm.poissonBracket_comp_subtype_val, SymplecticForm.poissonBracket_constSmooth]
  exact stdSymplecticForm_poissonBracket_centralForceHamiltonian_angularMomentum (b 0) (b 1)

/-- **The energy and the angular momentum Poisson-commute on open sets.** On every open set of
`V × V`, with the restriction of the standard symplectic form, the components of the
energy–momentum map Poisson-commute. -/
theorem poissonBracket_centralForceEnergyMomentumMap_comp_subtypeVal [FiniteDimensional ℝ V]
    {m : ℝ} {U : ℝ → ℝ} {W : TopologicalSpace.Opens (V × V)} (i j : Fin 2) (x : W) :
    SmoothTwoForm.poissonBracket
      (SmoothForm.mpullback (Subtype.val : W → V × V) contMDiff_subtypeVal
        (stdSymplecticForm (V := V)).constSmooth)
      (fun y ↦ (centralForceEnergyMomentumMap b m U ∘ Subtype.val) y i)
      (fun y ↦ (centralForceEnergyMomentumMap b m U ∘ Subtype.val) y j) x = 0 := by
  rw [centralForceEnergyMomentumMap_def, Function.comp_assoc, energyMomentumMap_comp]
  exact SmoothTwoForm.poissonBracket_energyMomentumMap_eq_zero (Module.Basis.singleton Unit ℝ)
    (fun _ ↦ by
      simp only [Function.comp_apply, Module.Basis.singleton_apply,
        LinearMap.toSpanSingleton_apply_one]
      exact ((contDiff_angularMomentum (n := 1) (b 0) (b 1)).contMDiff.comp
        contMDiff_subtypeVal).mdifferentiable one_ne_zero x)
    (fun _ ↦ by
      simp only [Function.comp_apply, Module.Basis.singleton_apply,
        LinearMap.toSpanSingleton_apply_one]
      exact poissonBracket_centralForceHamiltonian_angularMomentum_comp_subtypeVal b x)
    (fun _ _ ↦ by simp)
    ((LinearMap.proj i : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ energyMomentumCoord.toLinearMap)
    ((LinearMap.proj j : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ energyMomentumCoord.toLinearMap)

/-- **Planar central forces are completely integrable.** On the punctured phase space
`{(q, p) | q ≠ 0}` of the plane, with the restriction of the standard symplectic form, the energy
`H = ‖p‖² / (2m) + U(‖q‖)` of a potential `U` smooth on `(0, ∞)` and the angular momentum
`L = q₁p₂ - q₂p₁` form a completely integrable system. They Poisson-commute, and they are
independent away from the circular orbits, a nowhere dense set. -/
theorem isIntegrableSystem_centralForceEnergyMomentumMap [FiniteDimensional ℝ V] {m : ℝ}
    (hm : m ≠ 0) {U : ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U (Ioi 0)) :
    SmoothTwoForm.IsIntegrableSystem
      (SmoothForm.mpullback (Subtype.val : puncturedPhaseSpace V → V × V) contMDiff_subtypeVal
        (stdSymplecticForm (V := V)).constSmooth)
      (centralForceEnergyMomentumMap b m U ∘ Subtype.val) := by
  -- Points with nonzero radial momentum are regular, and they are dense.
  have hreg : Dense {x : puncturedPhaseSpace V | IsRegularPoint 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ)
      (centralForceEnergyMomentumMap b m U ∘ Subtype.val) x} := by
    refine dense_setOf_inner_ne_zero.mono fun x hx ↦ ?_
    have hr : 0 < ‖(x : V × V).1‖ := norm_pos_iff.2 x.property
    have hU' : HasDerivAt U (deriv U ‖(x : V × V).1‖) ‖(x : V × V).1‖ :=
      ((hU.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
    exact (isRegularPoint_centralForceEnergyMomentumMap_iff b hm hU' x.property).2
      (fun h ↦ hx h.1) |>.comp (isRegularPoint_subtype_val x)
  rw [centralForceEnergyMomentumMap_def, Function.comp_assoc, energyMomentumMap_comp] at hreg ⊢
  refine SmoothTwoForm.isIntegrableSystem_energyMomentumMap (Module.Basis.singleton Unit ℝ)
    energyMomentumCoord
    (contMDiff_centralForceHamiltonian_comp_subtypeVal fun r hr ↦ hU.contDiffAt (Ioi_mem_nhds hr))
    (fun _ ↦ by
      simp only [Function.comp_apply, Module.Basis.singleton_apply,
        LinearMap.toSpanSingleton_apply_one]
      exact (contDiff_angularMomentum (b 0) (b 1)).contMDiff.comp contMDiff_subtypeVal)
    (fun _ x ↦ by
      simp only [Function.comp_apply, Module.Basis.singleton_apply,
        LinearMap.toSpanSingleton_apply_one]
      exact poissonBracket_centralForceHamiltonian_angularMomentum_comp_subtypeVal b x)
    (fun _ _ x ↦ by simp) hreg ?_
  rw [Module.finrank_prod, Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin,
    Module.finrank_self]

end TauCeti
