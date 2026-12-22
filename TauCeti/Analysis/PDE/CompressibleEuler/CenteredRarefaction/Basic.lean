/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence

/-!
# Families of centered rarefaction waves

Write points of `ℝⁿ`, `n = m + 1`, as `(x¹, ϑ)` with `ϑ ∈ ℝᵐ` (`EuclideanSpace.consEquivL`), and let
`Λ = {0} × (2πℤ)ᵐ`, so that `ℝⁿ/Λ` is the cylinder `ℝ × (ℝ/2πℤ)ᵐ`. Let `U_r` be a smooth
`Λ`-periodic solution of the compressible Euler system on the slab `O = [0, t*) × ℝⁿ`. Its values
on the domain of dependence `𝒟₀ = D⁺_O({0} × {x¹ > 0})` depend only on the data on `{x¹ > 0}`, and
`C₀` is the characteristic boundary of `𝒟₀` in `{0 < t < t*}`.

A *family of centered rarefaction waves connected to* `U_r` is a `Λ`-periodic classical solution
`U′` on a set `W ⊆ (0, t*) × ℝⁿ ∖ 𝒟₀` with a chart
`X : [0, t*) × [0, u*] × (ℝ/2πℤ)ᵐ → [0, t*) × ℝⁿ/Λ`, such that

1. on `t > 0` the chart is a `Cᴺ` diffeomorphism onto `W/Λ` preserving `t`, `u′ = u ∘ X⁻¹` is an
   acoustical function of the acoustical field of `U′`, `{u′ = 0} = C₀`, and the null generator
   `L` of the fronts `{u′ = const}`, normalised by `L t = 1`, is `∂ₜ` in the coordinates
   `(t, u, ϑ)`;
2. the chart is continuous up to `t = 0`, where `X(0, u, ϑ) = (0, 0, ϑ)` for every `u`: all the
   fronts emanate from the surface `{t = 0, x¹ = 0}`;
3. `U′ ∘ X` extends to a `Cᴺ` map up to `t = 0`, and `U′ = U_r` on `C₀`;
4. the spacing `κ′ = 1 / |∇u′|` of the fronts satisfies `κ′ / t → 1` as `t → 0`.

Everything is stated for the lift of the chart to `ℝ × ℝ × ℝᵐ`, which is equivariant under the
translations by `Λ`. The lift is a bijection onto `W` exactly when the chart is a bijection onto
`W/Λ`, since the chart is equivariant for the identity of `Λ`. The equation of state is a general
one; the barotropic case is `BarotropicEquationOfState.toEquationOfState`.

The main declarations are:

* `TauCeti.CompressibleEuler.frontSpacing` and `TauCeti.CompressibleEuler.nullGenerator`: `κ′` and
  `L`;
* `TauCeti.CompressibleEuler.IsRarefactionFoliation`: conditions 1–3;
* `TauCeti.CompressibleEuler.IsCenteredRarefaction`: conditions 1–4;
* `TauCeti.CompressibleEuler.IsRarefactionFoliation.le_of_isCausalCurve` and
  `TauCeti.CompressibleEuler.IsRarefactionFoliation.lt_of_isCausalCurve`: along a causal curve in
  `W` the function `u′` is nondecreasing, so for `u₁ > u₂` the front `{u′ = u₁}` lies to the
  future of the front `{u′ = u₂}`.

See Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves II:
existence of solutions and applications to the Riemann problem* (arXiv:2305.06308),
Definition 2.13 and Remark 2.14.
-/

public section

open Set Filter Topology InnerProductSpace EuclideanSpace
open scoped ContDiff RealInnerProductSpace

namespace TauCeti.CompressibleEuler

/-! ### The spacing and the null generator of a family of fronts -/

section Fronts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spacing `1 / |∇u|` at `p` of the level sets of a function `u` on `W ⊆ ℝ × E`, where `∇u` is
the spatial gradient within `W`. -/
noncomputable def frontSpacing (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  ‖(fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖⁻¹

/-- The spacing is the inverse of the norm of the spatial differential. -/
theorem frontSpacing_def (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (p : ℝ × E) : frontSpacing W u p =
    ‖(fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖⁻¹ := (rfl)

/-- If the spatial differential of `u` at `p` is `w ↦ ⟪g, w⟫`, then the spacing is `‖g‖⁻¹`. -/
theorem frontSpacing_eq_inv_norm {W : Set (ℝ × E)} {u : ℝ × E → ℝ} {p : ℝ × E} {g : E}
    (hg : ∀ w, fderivWithin ℝ u W p (0, w) = ⟪g, w⟫) : frontSpacing W u p = ‖g‖⁻¹ := by
  rw [frontSpacing_def, ← innerSL_apply_norm (𝕜 := ℝ) g]
  congr 2
  ext w
  simpa using hg w

variable [CompleteSpace E]

/-- The null generator `L = ∂ₜ + v - c |∇u|⁻¹ ∇u` at `p` of the level sets of an acoustical
function `u` on `W` of the field `κ = (c, v)`, normalised by `L t = 1`. The spatial gradient `∇u`
within `W` is `(toDual ℝ E).symm (du ∘ ι)`. It is tangent to the level sets by
`IsAcousticalFunction.fderivWithin_apply_generator_eq_zero`. -/
noncomputable def nullGenerator (κ : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ)
    (p : ℝ × E) : ℝ × E :=
  let grad : E :=
    (toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E))
  (1, (κ p).2 - ((κ p).1 * ‖grad‖⁻¹) • grad)

/-- If the spatial differential of `u` at `p` is `w ↦ ⟪g, w⟫`, then the null generator is
`(1, v - c ‖g‖⁻¹ g)`. -/
theorem nullGenerator_eq {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ} {p : ℝ × E}
    {g : E} (hg : ∀ w, fderivWithin ℝ u W p (0, w) = ⟪g, w⟫) :
    nullGenerator κ W u p = (1, (κ p).2 - ((κ p).1 * ‖g‖⁻¹) • g) := by
  have h : (toDual ℝ E).symm
      ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)) = g := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext w
    simpa using hg w
  rw [nullGenerator, h]

/-- The null generator is tangent to the level sets of an acoustical function. -/
theorem IsAcousticalFunction.fderivWithin_apply_nullGenerator_eq_zero {κ : ℝ × E → ℝ × E}
    {W : Set (ℝ × E)} {u : ℝ × E → ℝ} (hu : IsAcousticalFunction κ W u) {p : ℝ × E} (hp : p ∈ W) :
    fderivWithin ℝ u W p (nullGenerator κ W u p) = 0 :=
  hu.fderivWithin_apply_generator_eq_zero hp

omit [CompleteSpace E] in
/-- If the differentials of `u` at `p` and of `u'` at `p'` are related by `du' = a du`, then the
spacings are related by `κ' = a⁻¹ κ` for `a > 0`. -/
theorem frontSpacing_of_fderivWithin_eq_smul {W W' : Set (ℝ × E)} {u u' : ℝ × E → ℝ}
    {p p' : ℝ × E} {a : ℝ} (ha : 0 < a) (h : fderivWithin ℝ u' W' p' = a • fderivWithin ℝ u W p) :
    frontSpacing W' u' p' = a⁻¹ * frontSpacing W u p := by
  rw [frontSpacing_def, frontSpacing_def, h, ContinuousLinearMap.smul_comp, norm_smul,
    Real.norm_of_nonneg ha.le, mul_inv]

/-- If the cones at `p` and `p'` agree and the differentials are related by `du' = a du`, `a > 0`,
then the null generators agree: they depend only on the direction of the gradient. -/
theorem nullGenerator_of_fderivWithin_eq_smul {κ κ' : ℝ × E → ℝ × E} {W W' : Set (ℝ × E)}
    {u u' : ℝ × E → ℝ} {p p' : ℝ × E} {a : ℝ} (ha : 0 < a) (hκ : κ' p' = κ p)
    (h : fderivWithin ℝ u' W' p' = a • fderivWithin ℝ u W p) :
    nullGenerator κ' W' u' p' = nullGenerator κ W u p := by
  have hg (w : E) : fderivWithin ℝ u W p (0, w) = ⟪(toDual ℝ E).symm
      ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)), w⟫ := by
    rw [InnerProductSpace.toDual_symm_apply]; simp
  have hg' (w : E) : fderivWithin ℝ u' W' p' (0, w) = ⟪a • (toDual ℝ E).symm
      ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)), w⟫ := by
    rw [h, real_inner_smul_left, ← hg, smul_apply, smul_eq_mul]
  rw [nullGenerator_eq hg, nullGenerator_eq hg', hκ, norm_smul, Real.norm_of_nonneg ha.le,
    smul_smul]
  congr 3
  field_simp

end Fronts

/-! ### Families of centered rarefaction waves -/

section Family

variable {m : ℕ}

/-- The translation `2π j`, `j ∈ ℤᵐ`, of the angular variables of the cylinder. -/
noncomputable def angularPeriod (j : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ 2 * Real.pi * j i

/-- The coordinates of an angular period. -/
@[simp]
theorem angularPeriod_apply (j : Fin m → ℤ) (i : Fin m) :
    angularPeriod j i = 2 * Real.pi * j i := (rfl)

/-- Integer multiples of angular periods are angular periods. -/
theorem natCast_smul_angularPeriod (k : ℕ) (j : Fin m → ℤ) :
    (k : ℝ) • angularPeriod j = angularPeriod (k • j) := by
  ext i
  simp
  ring

/-- The domain `𝒟₀ = D⁺_O({0} × {x¹ > 0})` on which the solution `U_r` on the slab
`O = [0, t*) × ℝⁿ` is determined by its data on the half-space `{x¹ > 0}`. -/
noncomputable def rightDomain (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  futureDomainOfDependence (e.acousticalCone Ur) (Ico 0 tstar ×ˢ univ) ({0} ×ˢ {x | 0 < x 0})

/-- The domain `𝒟₀` as a future domain of dependence. -/
theorem rightDomain_def (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    rightDomain e tstar Ur = futureDomainOfDependence (e.acousticalCone Ur)
      (Ico 0 tstar ×ˢ univ) ({0} ×ˢ {x | 0 < x 0}) := (rfl)

/-- The front `C₀`: the characteristic boundary of `𝒟₀` within `{t < t*}`. -/
noncomputable def rightFront (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  characteristicBoundary 0 (rightDomain e tstar Ur) ∩ {p | p.1 < tstar}

/-- The front `C₀` as a characteristic boundary. -/
theorem rightFront_def (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    rightFront e tstar Ur =
      characteristicBoundary 0 (rightDomain e tstar Ur) ∩ {p | p.1 < tstar} := (rfl)

/-- The hypotheses on the right state `U_r`: a smooth classical solution on the slab
`[0, t*) × ℝⁿ`, periodic under `Λ = {0} × (2πℤ)ᵐ`. -/
structure IsRightState (e : EquationOfState) (tstar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    Prop where
  /-- The right state is a classical solution on the slab. -/
  isSolution : e.IsSolution (Ico 0 tstar ×ˢ univ) Ur
  /-- The right state is smooth up to `t = 0`. -/
  contDiffOn : ContDiffOn ℝ ∞ Ur (Ico 0 tstar ×ˢ univ)
  /-- The right state is periodic in the angular variables. -/
  periodic : ∀ p ∈ Ico 0 tstar ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
    ∀ j, Ur (p + (0, consEquivL ℝ m (0, angularPeriod j))) = Ur p

/-- A family of rarefaction fronts emanating from the surface `{t = 0, x¹ = 0}` and connected to
the right state `U_r`: conditions 1–3 of the definition of a family of centered rarefaction waves.
The data are the solution `U′` on `W`, the lift `X` of the chart from the coordinates `(t, u, ϑ)`,
and its inverse `Y`, whose second component is the acoustical function `u′`. -/
structure IsRarefactionFoliation (e : EquationOfState) (N : ℕ∞) (tstar ustar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ)
    (W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))))
    (U' : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ)
    (X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1)))
    (Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : Prop where
  /-- The right state is a smooth periodic solution on `[0, t*) × ℝⁿ`. -/
  isRightState : IsRightState e tstar Ur
  /-- The time interval is not empty. -/
  tstar_pos : 0 < tstar
  /-- The range `[0, u*]` of the acoustical function is not trivial. -/
  ustar_pos : 0 < ustar
  /-- The wave is a classical solution on `W`. -/
  isSolution : e.IsSolution W U'
  /-- The wave lies in `{0 < t < t*}`, outside the domain `𝒟₀` of the right state. -/
  subset : W ⊆ (Ioo 0 tstar ×ˢ univ) \ rightDomain e tstar Ur
  /-- The wave is periodic in the angular variables. -/
  periodic : ∀ p ∈ W, ∀ j, U' (p + (0, consEquivL ℝ m (0, angularPeriod j))) = U' p
  /-- The chart commutes with the angular periods. -/
  chart_periodic : ∀ t ∈ Ico 0 tstar, ∀ u ∈ Icc 0 ustar, ∀ ϑ j,
    X (t, u, ϑ + angularPeriod j) = X (t, u, ϑ) + (0, consEquivL ℝ m (0, angularPeriod j))
  /-- The chart preserves the time. -/
  chart_fst : ∀ t ∈ Ico 0 tstar, ∀ u ∈ Icc 0 ustar, ∀ ϑ, (X (t, u, ϑ)).1 = t
  /-- The chart is of class `Cᴺ` for `t > 0`. -/
  contDiffOn_chart : ContDiffOn ℝ N X (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
  /-- The chart is a bijection from `{t > 0}` onto `W`. -/
  bijOn_chart : BijOn X (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) W
  /-- `Y` is the inverse of the chart. -/
  leftInvOn : LeftInvOn Y X (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
  /-- The inverse of the chart is of class `Cᴺ`. -/
  contDiffOn_symm : ContDiffOn ℝ N Y W
  /-- `u′ = u ∘ X⁻¹` is an acoustical function of the acoustical field of the wave. -/
  isAcousticalFunction : IsAcousticalFunction (e.acousticalCone U') W fun p ↦ (Y p).2.1
  /-- The front `{u′ = 0}` is the characteristic boundary `C₀` of the domain of the right state. -/
  setOf_eq_zero : {p ∈ W | (Y p).2.1 = 0} = rightFront e tstar Ur
  /-- In the coordinates `(t, u, ϑ)` the null generator `L` of the fronts is `∂ₜ`. -/
  hasDerivAt_chart : ∀ t ∈ Ioo 0 tstar, ∀ u ∈ Icc 0 ustar, ∀ ϑ,
    HasDerivAt (fun s ↦ X (s, u, ϑ))
      (nullGenerator (e.acousticalCone U') W (fun p ↦ (Y p).2.1) (X (t, u, ϑ))) t
  /-- The chart is continuous up to `t = 0`. -/
  continuousOn_chart : ContinuousOn X (Ico 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
  /-- All the fronts emanate from the surface `{t = 0, x¹ = 0}`. -/
  chart_zero : ∀ u ∈ Icc 0 ustar, ∀ ϑ, X (0, u, ϑ) = (0, consEquivL ℝ m (0, ϑ))
  /-- In the coordinates `(t, u, ϑ)` the wave extends to a `Cᴺ` map up to `t = 0`. -/
  exists_extension : ∃ V, ContDiffOn ℝ N V (Ico 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) ∧
    EqOn V (U' ∘ X) (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
  /-- The wave agrees with the right state on `C₀`. -/
  eqOn_rightFront : EqOn U' Ur (rightFront e tstar Ur)

/-- A family of centered rarefaction waves connected to the right state `U_r`: a family of
rarefaction fronts emanating from `{t = 0, x¹ = 0}` whose spacing satisfies `κ′ / t → 1` as
`t → 0` along each generator. -/
structure IsCenteredRarefaction (e : EquationOfState) (N : ℕ∞) (tstar ustar : ℝ)
    (Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ)
    (W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))))
    (U' : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ)
    (X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1)))
    (Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : Prop
    extends IsRarefactionFoliation e N tstar ustar Ur W U' X Y where
  /-- The family is centered: `κ′ / t → 1` as `t → 0`. -/
  tendsto_frontSpacing : ∀ u ∈ Icc 0 ustar, ∀ ϑ, Tendsto
    (fun t ↦ frontSpacing W (fun p ↦ (Y p).2.1) (X (t, u, ϑ)) / t) (𝓝[>] 0) (𝓝 1)

variable {e : EquationOfState} {N : ℕ∞} {tstar ustar : ℝ}
  {Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ}
  {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
  {U' : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ}
  {X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1))}
  {Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m)}

namespace IsRarefactionFoliation

/-- The front `C₀` is contained in `W`. -/
theorem rightFront_subset (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) :
    rightFront e tstar Ur ⊆ W := h.setOf_eq_zero ▸ sep_subset _ _

/-- The inverse of the chart maps `W` to the domain of the chart. -/
theorem mapsTo_symm (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) :
    MapsTo Y W (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := h.bijOn_chart.surjOn hp
  rwa [h.leftInvOn hq]

/-- `Y` is a right inverse of the chart on `W`. -/
theorem rightInvOn (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) :
    RightInvOn Y X W := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := h.bijOn_chart.surjOn hp
  rw [h.leftInvOn hq]

/-- The set `W` is invariant under the angular periods. -/
theorem add_angularPeriod_mem (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y)
    {p : ℝ × EuclideanSpace ℝ (Fin (m + 1))} (hp : p ∈ W) (j : Fin m → ℤ) :
    p + (0, consEquivL ℝ m (0, angularPeriod j)) ∈ W := by
  obtain ⟨⟨t, u, ϑ⟩, hq, rfl⟩ := h.bijOn_chart.surjOn hp
  rw [← h.chart_periodic t (Ioo_subset_Ico_self hq.1) u hq.2.1]
  exact h.bijOn_chart.mapsTo ⟨hq.1, hq.2.1, mem_univ _⟩

/-- **The function `u′` is nondecreasing along future causal curves** of the acoustical field of
the wave in `W`. -/
theorem le_of_isCausalCurve (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) {J : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))} (hx : IsCausalCurve (e.acousticalCone U') W J x)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ J) (h₂ : t₂ ∈ J) (h₁₂ : t₁ ≤ t₂) :
    (Y (t₁, x t₁)).2.1 ≤ (Y (t₂, x t₂)).2.1 :=
  hx.monotoneOn h.isAcousticalFunction h.isSolution.uniqueDiffOn h₁ h₂ h₁₂

/-- **For `u₁ > u₂` the front `{u′ = u₁}` lies to the future of the front `{u′ = u₂}`.** A causal
curve in `W` that meets both fronts meets `{u′ = u₂}` strictly before `{u′ = u₁}`. -/
theorem lt_of_isCausalCurve (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) {J : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))} (hx : IsCausalCurve (e.acousticalCone U') W J x)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ J) (h₂ : t₂ ∈ J)
    (h₁₂ : (Y (t₂, x t₂)).2.1 < (Y (t₁, x t₁)).2.1) : t₂ < t₁ :=
  lt_of_not_ge fun hle ↦ (h.le_of_isCausalCurve hx h₁ h₂ hle).not_gt h₁₂

end IsRarefactionFoliation

end Family

end TauCeti.CompressibleEuler
