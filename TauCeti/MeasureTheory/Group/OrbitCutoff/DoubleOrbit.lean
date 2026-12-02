/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CountDensity
import TauCeti.MeasureTheory.Measure.Count.Basic

/-!
# Replacing the cutoff in a double-orbit integral

Suppose a pair of discrete groups acts on a countable set of terms. Each term relates two
points in spaces with separate group actions. The product of the cutoffs at those two
points is itself a cutoff for the simultaneous action on points and terms. Thus the
integral of an invariant kernel is unchanged by replacing this product by any measurable
weight whose translates sum to one. The distributional form also preserves the integral
of the norm of a difference of kernels, as needed for estimates after cutting a Bessel
function.

The Bessel application is `New.Filling.hasSum_amplitudeSum_of_cutoff` in
[lsernau/grh-lean, `AmplitudeSums.lean` at `72fead1`][amplitude]. The argument here uses the
independence of orbit cutoffs via `MeasureTheory.IsOrbitCutoff.identDistrib_withDensity`.

[amplitude]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/AmplitudeSums.lean
-/

public section

open MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.IsOrbitCutoff

variable {Γ Λ X Z T : Type*} [Group Γ] [Group Λ] [Countable Γ] [Countable Λ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace T]
  [Countable T] [MeasurableSingletonClass T]
  [MulAction Γ X] [MulAction Λ Z] [MulAction (Γ × Λ) T]
  {μ : Measure X} [SFinite μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
  {β : X → ℝ≥0∞} {β' : Z → ℝ≥0∞}

/-- The product of two counting orbit cutoffs, evaluated at `x` and `q (x, t)`, can be exchanged
for any weight of orbit sum one on `(x, t)` without changing the law of an invariant kernel.
The map `q` sends the simultaneous action to the action of the second factor. -/
theorem identDistrib_withDensity_mul_comp_count {Y : Type*} [MeasurableSpace Y]
    (hβ : IsOrbitCutoff (count : Measure Γ) β) (hβ' : IsOrbitCutoff (count : Measure Λ) β')
    {q : X × T → Z} (hq : Measurable q)
    (hq_equiv : ∀ (g : Γ × Λ) (x : X) (t : T), q (g.1 • x, g • t) = g.2 • q (x, t))
    {w : X × T → ℝ≥0∞} (hw : Measurable w)
    (hw_sum : ∀ (x : X) (t : T), ∑' g : Γ × Λ, w (g.1 • x, g • t) = 1)
    {F : X × T → Y} (hF : Measurable F)
    (hF_inv : ∀ (g : Γ × Λ) (x : X) (t : T), F (g.1 • x, g • t) = F (x, t)) :
    IdentDistrib F F ((μ.prod count).withDensity fun p ↦ β p.1 * β' (q p))
      ((μ.prod count).withDensity w) := by
  let : MulAction (Γ × Λ) X := MulAction.compHom X (MonoidHom.fst Γ Λ)
  -- The action from the first projection on `X` and the term action on `T` combine diagonally.
  have hact (g : Γ × Λ) (p : X × T) : g • p = (g.1 • p.1, g • p.2) := rfl
  let : MeasurableInv (Γ × Λ) := ⟨measurable_of_countable Inv.inv⟩
  let : MeasurableSMul₂ (Γ × Λ) (X × T) := ⟨by
    refine measurable_from_prod_countable_right fun g ↦ ?_
    simp only [Function.uncurry_def, hact]
    exact ((measurable_const_smul g.1).comp measurable_fst).prodMk
      ((measurable_of_countable (g • ·)).comp measurable_snd)⟩
  let : SMulInvariantMeasure (Γ × Λ) (X × T) (μ.prod count) := ⟨by
    intro g s hs
    simp only [hact]
    exact ((MeasureTheory.measurePreserving_smul g.1 μ).prod
      (MulAction.toPerm g).measurePreserving_count).measure_preimage hs.nullMeasurableSet⟩
  have hprod : IsOrbitCutoff (count : Measure (Γ × Λ)) (fun p : X × T ↦ β p.1 * β' (q p)) := by
    refine isOrbitCutoff_count_iff.mpr ⟨(hβ.measurable.comp measurable_fst).mul
      (hβ'.measurable.comp hq), fun p ↦ ?_⟩
    simp only [hact, hq_equiv, tsum_prod', ENNReal.tsum_mul_left,
      (isOrbitCutoff_count_iff.mp hβ').2, mul_one, (isOrbitCutoff_count_iff.mp hβ).2]
  have hnew : IsOrbitCutoff (count : Measure (Γ × Λ)) w :=
    isOrbitCutoff_count_iff.mpr ⟨hw, fun p ↦ by simpa only [hact] using hw_sum p.1 p.2⟩
  exact hprod.identDistrib_withDensity hnew hF fun g p ↦ by
    simpa only [hact] using hF_inv g p.1 p.2

/-- The sum of the weighted integrals of an invariant kernel is unchanged by replacing the
product of the two counting cutoffs by a joint weight of orbit sum one. If the kernel is
integrable under the original weight, the series of integrals of the norm also converges to
its original value. -/
theorem hasSum_integral_withDensity_mul_comp_count {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hβ : IsOrbitCutoff (count : Measure Γ) β) (hβ' : IsOrbitCutoff (count : Measure Λ) β')
    {q : X × T → Z} (hq : Measurable q)
    (hq_equiv : ∀ (g : Γ × Λ) (x : X) (t : T), q (g.1 • x, g • t) = g.2 • q (x, t))
    {w : X × T → ℝ≥0∞} (hw : Measurable w)
    (hw_sum : ∀ (x : X) (t : T), ∑' g : Γ × Λ, w (g.1 • x, g • t) = 1)
    {F : X × T → E} (hF : Measurable F)
    (hF_inv : ∀ (g : Γ × Λ) (x : X) (t : T), F (g.1 • x, g • t) = F (x, t))
    (h_int : Integrable F ((μ.prod count).withDensity fun p ↦ β p.1 * β' (q p))) :
    HasSum (fun t : T ↦ ∫ x, F (x, t) ∂μ.withDensity (fun x ↦ w (x, t)))
      (∑' t : T, ∫ x, F (x, t) ∂μ.withDensity (fun x ↦ β x * β' (q (x, t)))) ∧
    HasSum (fun t : T ↦ ∫ x, ‖F (x, t)‖ ∂μ.withDensity (fun x ↦ w (x, t)))
      (∑' t : T, ∫ x, ‖F (x, t)‖ ∂μ.withDensity (fun x ↦ β x * β' (q (x, t)))) := by
  have h := hβ.identDistrib_withDensity_mul_comp_count hβ' hq hq_equiv hw hw_sum hF hF_inv
    (μ := μ)
  have h_int' := h.integrable_iff.mp h_int
  constructor
  · rw [(hasSum_integral_withDensity_prod_count h_int).tsum_eq, h.integral_eq]
    exact hasSum_integral_withDensity_prod_count h_int'
  · rw [(hasSum_integral_withDensity_prod_count h_int.norm).tsum_eq, h.norm.integral_eq]
    exact hasSum_integral_withDensity_prod_count h_int'.norm

/-- In a countable block of terms stable under `t ↦ u t v⁻¹`, replace the product of the cutoffs
at `x` and `t⁻¹ x` by any weight normalized for simultaneous translation of `x` and `t`.
The kernel on the two arguments must be invariant under left translation of each argument
by its corresponding subgroup. -/
theorem hasSum_integral_withDensity_doubleOrbit {G E : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Γ Λ : Subgroup G} [Countable Γ] [Countable Λ] [MeasurableSingletonClass Γ]
    [MeasurableSingletonClass Λ] {T : Set G} [Countable T] [MeasurableSingletonClass T]
    {μ : Measure G} [SFinite μ] [SMulInvariantMeasure Γ G μ] {β β' : G → ℝ≥0∞}
    (hβ : IsOrbitCutoff (count : Measure Γ) β) (hβ' : IsOrbitCutoff (count : Measure Λ) β')
    (hT : ∀ (u : Γ) (v : Λ) {t : G}, t ∈ T → (u : G) * t * (v : G)⁻¹ ∈ T)
    {w : G × T → ℝ≥0∞} (hw : Measurable w)
    (hw_sum : ∀ (x : G) (t : T), ∑' g : Γ × Λ,
      w (g.1 • x, ⟨(g.1 : G) * t * (g.2 : G)⁻¹, hT g.1 g.2 t.property⟩) = 1)
    {K : G × G → E} (hK : Measurable K)
    (hK_inv : ∀ (u : Γ) (v : Λ) (x y : G), K (u • x, v • y) = K (x, y))
    (h_int : Integrable (fun p : G × T ↦ K (p.1, (p.2 : G)⁻¹ * p.1))
      ((μ.prod count).withDensity fun p ↦ β p.1 * β' ((p.2 : G)⁻¹ * p.1))) :
    HasSum (fun t : T ↦ ∫ x, K (x, (t : G)⁻¹ * x) ∂μ.withDensity (fun x ↦ w (x, t)))
      (∑' t : T, ∫ x, K (x, (t : G)⁻¹ * x) ∂μ.withDensity (fun x ↦ β x * β' ((t : G)⁻¹ * x))) ∧
    HasSum (fun t : T ↦ ∫ x, ‖K (x, (t : G)⁻¹ * x)‖ ∂μ.withDensity (fun x ↦ w (x, t)))
      (∑' t : T, ∫ x, ‖K (x, (t : G)⁻¹ * x)‖
        ∂μ.withDensity (fun x ↦ β x * β' ((t : G)⁻¹ * x))) := by
  let : MulAction (Γ × Λ) T :=
    { smul := fun g t ↦ ⟨(g.1 : G) * t * (g.2 : G)⁻¹, hT g.1 g.2 t.property⟩
      one_smul := fun t ↦ Subtype.ext <| by
        -- Unfold the just-defined action and the projections of the product identity.
        change (1 : G) * (t : G) * (1 : G)⁻¹ = t
        simp
      mul_smul := fun g h t ↦ Subtype.ext <| by
        -- Read the action law in the ambient group rather than in the subtype.
        change ((g.1 : G) * h.1) * (t : G) * ((g.2 : G) * h.2)⁻¹ =
          (g.1 : G) * ((h.1 : G) * (t : G) * (h.2 : G)⁻¹) * (g.2 : G)⁻¹
        simp [mul_assoc] }
  have hact (g : Γ × Λ) (t : T) : (↑(g • t) : G) = (g.1 : G) * t * (g.2 : G)⁻¹ := rfl
  have hq : Measurable (fun p : G × T ↦ (p.2 : G)⁻¹ * p.1) :=
    measurable_from_prod_countable_left fun t ↦ measurable_const_mul ((t : G)⁻¹)
  have hequiv (g : Γ × Λ) (x : G) (t : T) : (↑(g • t) : G)⁻¹ * (g.1 • x) =
      g.2 • ((t : G)⁻¹ * x) := by
    simp [hact, Subgroup.smul_def, mul_assoc]
  have h_inv (g : Γ × Λ) (x : G) (t : T) :
      K (g.1 • x, (↑(g • t) : G)⁻¹ * (g.1 • x)) = K (x, (t : G)⁻¹ * x) := by
    rw [hequiv, hK_inv]
  exact hβ.hasSum_integral_withDensity_mul_comp_count hβ' hq hequiv hw hw_sum
    (hK.comp (measurable_fst.prodMk hq)) h_inv h_int

end MeasureTheory.IsOrbitCutoff
