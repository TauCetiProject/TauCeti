/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.End
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.LinearFamily
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.CylindricalEnds
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# Exponential charts along a cylinder in a unitary frame have uniform coefficients

Let `(M, σ)` be a closed symplectic manifold and `u` a smooth map of the cylinder `ℝ × S¹` into `M`,
read on the universal cover `ℝ × ℝ`, which converges with its first derivatives to one-periodic
orbits of Hamiltonians `H₀` as `s → -∞` and `H₁` as `s → ∞`. Let `χ` be a smooth unitary frame along
`u` which far out on both ends is a unitary frame near the orbit, evaluated along `u`
(`TauCeti.Floer.IsUnitaryCylinderFrame`, `TauCeti.Floer.IsUnitaryOrbitEnd`). This file shows that
the exponential chart `Φ z y = exp_{u z} (χ z y)` of a Riemannian metric on `M` has uniform
coefficients for the flat metric `ds² + dt²` of the cylinder (`TauCeti.SmoothTwoForm.IsFloerChart`).

The bounds on the coefficients are those for domains with finitely many cylindrical ends,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le`,
over the fundamental domain `0 ≤ t < 1`, which outside a compact set is covered by the ends
`(s, t) ↦ (s, t)` and `(s, t) ↦ (-s, t)`. Since all data have period one in `t`, they hold on all of
`ℝ × ℝ`.

## Main results

* `TauCeti.Floer.IsUnitaryCylinderFrame.exists_isFloerChart`: the exponential chart in a unitary
  frame along a cylinder has uniform coefficients.
* `TauCeti.Floer.IsUnitaryCylinderFrame.riemannianExpChart_add`: it has period one.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Section 3.5 and Appendix C.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open Bundle Complex Filter Function Metric Set TauCeti.ConformalSobolev TauCeti.Manifold
  TauCeti.SmoothTwoForm
open scoped ContDiff Manifold Topology

namespace TauCeti.Floer

-- The real inner product `Re ⟪·, ·⟫` of the model fibre.
attribute [local instance] InnerProductSpace.complexToReal

/-! ### The two ends of the cylinder -/

/-- The flat metric on the plane. -/
private theorem isWeight_one : IsWeight univ fun _ ↦ 1 :=
  ⟨isOpen_univ, continuousOn_const, fun _ _ ↦ one_pos⟩

/-- The chart `(s, t) ↦ (ε s, t)` of an end of the cylinder, as a linear map. -/
private def endChart (ε : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
private theorem endChart_apply (ε : ℝ) (ζ : ℝ × ℝ) : endChart ε ζ = (ε * ζ.1, ζ.2) := by
  simp [endChart]

/-- The maps `(s, t) ↦ (± s, t)` parametrise cylindrical ends of the plane with the flat metric. -/
private theorem isCylindricalEndChart_endChart {ε : ℝ} (hε : ε * ε = 1) :
    IsCylindricalEndChart univ (fun _ ↦ 1) (endChart ε) where
  contDiff := (endChart ε).contDiff
  mem _ _ := mem_univ _
  exists_localInverse ζ _ := by
    have hinv (w : ℝ × ℝ) : endChart ε (endChart ε w) = w := by simp [← mul_assoc, hε]
    have habs : |ε| ≤ 1 := by rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
    refine ⟨endChart ε, hinv ζ, .of_forall hinv, endChart ε, (endChart ε).hasFDerivAt, ?_⟩
    rintro e (rfl | rfl) <;> simp [habs]

/-- The sign of an end, `1` for `s → ∞` and `-1` for `s → -∞`. -/
private def endSign (b : Bool) : ℝ := cond b 1 (-1)

private theorem endSign_mul_self (b : Bool) : endSign b * endSign b = 1 := by
  cases b <;> simp [endSign]

/-- The fundamental domain `0 ≤ t < 1` is, for every `T`, the union of a compact set and the parts
`|s| > T` of the two ends. -/
private theorem exists_isCompact_strip_subset (T : ℝ) :
    ∃ A ⊆ (univ : Set (ℝ × ℝ)), IsCompact A ∧ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 ⊆
      A ∪ ⋃ b, endChart (endSign b) '' (Ioi T ×ˢ Ico 0 1) := by
  refine ⟨Icc (-T) T ×ˢ Icc 0 1, subset_univ _, isCompact_Icc.prod isCompact_Icc, fun z hz ↦ ?_⟩
  have hmem (b : Bool) (h : T < endSign b * z.1) :
      z ∈ ⋃ b, endChart (endSign b) '' (Ioi T ×ˢ Ico (0 : ℝ) 1) :=
    mem_iUnion.2 ⟨b, (endSign b * z.1, z.2), ⟨h, hz.2⟩, by
      rw [endChart_apply, ← mul_assoc, endSign_mul_self, one_mul]⟩
  rcases lt_or_ge T z.1 with h | h
  · exact .inr (hmem true (by simpa [endSign] using h))
  rcases lt_or_ge T (-z.1) with h' | h'
  · exact .inr (hmem false (by simpa [endSign] using h'))
  · exact .inl ⟨⟨by linarith, h⟩, Ico_subset_Icc_self hz.2⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {σ : SmoothTwoForm I M} {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {u : ℝ × ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}

/-! ### An end in its chart -/

section End

variable [BoundarylessManifold I M] {Ks Kt : ℝ × ℝ → M → ℝ} {H : ℝ → M → ℝ}
  {J' : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {x : ℝ → M}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E} {l : Filter ℝ} {ε : ℝ}

omit [T2Space M] [BoundarylessManifold I M] in
/-- Beyond some height of an end converging to an orbit, the perturbation is `H dt`, and the almost
complex structure and the frame are those of the orbit. -/
private theorem IsUnitaryOrbitEnd.exists_forall_endChart
    (h : IsUnitaryOrbitEnd σ J Ks Kt u χ l H J' x Θ Ψ) (hl : Tendsto (ε * ·) atTop l) :
    ∃ T, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 →
      (∀ v y, perturbationPullback (endChart ε) Ks Kt v ζ y = H ζ.2 y * v.2) ∧
      J (endChart ε ζ) = J' ζ.2 ∧
      ∀ v, χ (endChart ε ζ) v = Θ ζ.2 (u (endChart ε ζ)) v := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually (h.almostComplex_eq.and
    (h.perturbation_fst_eq_zero.and (h.perturbation_snd_eq.and h.frame_eq))))
  refine ⟨T, fun ζ hζ ↦ ?_⟩
  obtain ⟨hJ, hKs, hKt, hχ⟩ := hT ζ.1 hζ
  rw [endChart_apply]
  refine ⟨fun v y ↦ ?_, hJ ζ.2, hχ ζ.2⟩
  rw [perturbationPullback_apply, (endChart ε).fderiv, endChart_apply, endChart_apply, hKs, hKt,
    Pi.zero_apply, mul_zero, zero_add, mul_comm]

omit [T2Space M] [BoundarylessManifold I M] in
/-- On an end converging to an orbit the map converges with its first derivatives. -/
private theorem IsUnitaryOrbitEnd.exists_tendsto_mfderiv_endChart
    (h : IsUnitaryOrbitEnd σ J Ks Kt u χ l H J' x Θ Ψ) (hl : Tendsto (ε * ·) atTop l)
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) :
    ∃ η : TangentSpace I (x t), Tendsto
      (fun ζ ↦ (⟨u (endChart ε ζ), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart ε) ζ v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, η⟩) := by
  have hlim := tendsto_mk_add ℝ
    (tendsto_mk_const_smul (ε * v.1) (h.tendsto_curveVelocity_fst t ht))
    (tendsto_mk_const_smul v.2 (h.tendsto_curveVelocity_snd t ht))
  refine ⟨_, (hlim.comp (hl.prodMap tendsto_id)).congr fun ζ ↦ ?_⟩
  have hz := hu (ε * ζ.1, ζ.2)
  have hsplit : endChart ε v = (ε * v.1) • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    simp
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart ε) ζ v =
      (ε * v.1) • curveVelocity I (fun s ↦ u (s, ζ.2)) (ε * ζ.1) +
        v.2 • curveVelocity I (fun t ↦ u (ε * ζ.1, t)) ζ.2 := by
    rw [mfderiv_comp ζ (hu _) (endChart ε).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      (endChart ε).fderiv, curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t)) hz,
      curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t)) hz]
    let L : ℝ × ℝ →L[ℝ] TangentSpace I (u (ε * ζ.1, ζ.2)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (ε * ζ.1, ζ.2)
    have hL : L (endChart ε v) = (ε * v.1) • L (1, 0) + v.2 • L (0, 1) := by
      rw [hsplit, map_add, map_smul, map_smul]
    -- The left-hand side is `L (endChart ε v)`, up to how the tangent spaces are written.
    exact hL
  exact congrArg (TotalSpace.mk' E (u (ε * ζ.1, ζ.2))) hv.symm

end End

/-! ### Periodicity -/

/-- A property with period one in the second coordinate holds everywhere if it holds over the
fundamental domain `0 ≤ t < 1`. -/
private theorem forall_of_forall_strip {P : ℝ × ℝ → Prop} (hP : ∀ z, P (z + (0, 1)) ↔ P z)
    (h : ∀ z ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1, P z) (z : ℝ × ℝ) : P z := by
  have hper : Periodic (fun t ↦ P (z.1, t)) 1 := fun t ↦ by simpa using hP (z.1, t)
  exact (hper.apply_fract z.2).mp (h (z.1, Int.fract z.2)
    ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩)

variable (σ) in
/-- The bounds on the coefficients of the Floer equation in a chart `Φ` at the point `z`. -/
private def CoeffBound (J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y))
    (Ks Kt : ℝ × ℝ → M → ℝ) (Φ : ℝ × ℝ → F → M) (r C : ℝ) (z : ℝ × ℝ) : Prop :=
  InjOn (Φ z) (ball 0 r) ∧ ∀ v ∈ ball 0 r,
    (mfderiv 𝓘(ℝ, F) I (Φ z) v).IsInvertible ∧
    ContDiffAt ℝ 2 (fun v ↦ ((mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse ∘L
      (J z (Φ z v)).toLinearMap.toContinuousLinearMap ∘L
        mfderiv 𝓘(ℝ, F) I (Φ z) v : F →L[ℝ] F)) v ∧
    ContDiffAt ℝ 2 (fun v ↦ (√(1 : ℝ))⁻¹ • (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse
      (σ.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (fun w ↦ Φ w v) z)) v ∧ ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun v ↦ (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse ∘L
        (J z (Φ z v)).toLinearMap.toContinuousLinearMap ∘L
          mfderiv 𝓘(ℝ, F) I (Φ z) v) v‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (fun v ↦ (√(1 : ℝ))⁻¹ • (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse
        (σ.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (fun w ↦ Φ w v) z)) v‖ ≤ C

omit [T2Space M] in
/-- The bounds have the periods of the data and the chart. -/
private theorem coeffBound_add_iff {Ks Kt : ℝ × ℝ → M → ℝ} {Φ : ℝ × ℝ → F → M} {r C : ℝ}
    {c : ℝ × ℝ} (hJ : ∀ z, J (z + c) = J z) (hKs : ∀ z, Ks (z + c) = Ks z)
    (hKt : ∀ z, Kt (z + c) = Kt z) (hΦ : ∀ z, Φ (z + c) = Φ z) (z : ℝ × ℝ) :
    CoeffBound σ J Ks Kt Φ r C (z + c) ↔ CoeffBound σ J Ks Kt Φ r C z := by
  have h : CoeffBound σ J Ks Kt Φ r C (z + c) ↔ CoeffBound σ (fun w ↦ J (w + c))
      (fun w ↦ Ks (w + c)) (fun w ↦ Kt (w + c)) (fun w ↦ Φ (w + c)) r C z := by
    have hfl (v : F) := σ.floerOperator_comp_add_right
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (fun w ↦ Φ w v) c z
    unfold CoeffBound
    simp only [hfl]
  rw [h, funext hJ, funext hKs, funext hKt, funext hΦ]

namespace IsUnitaryCylinderFrame

omit [T2Space M] in
/-- The exponential chart in a unitary frame along a cylinder has period one. -/
theorem riemannianExpChart_add [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hχ : IsUnitaryCylinderFrame σ J u χ) (z : ℝ × ℝ) :
    riemannianExpChart I u (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) (z + (0, 1)) =
      riemannianExpChart I u (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) z := by
  funext y
  rw [riemannianExpChart_def, riemannianExpChart_def]
  exact congrArg (fun p : TangentBundle I M ↦ riemannianExp I M p.proj p.snd) (hχ.add_period z y)

section Ends

-- The data of the two ends, `true` for `s → ∞` and `false` for `s → -∞`.
variable {Ks Kt : ℝ × ℝ → M → ℝ} {H : Bool → ℝ → M → ℝ}
  {J' : Bool → ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {x : Bool → ℝ → M} {Θ : Bool → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y}
  {Ψ : Bool → ℝ → F →L[ℝ] E}
  (h : ∀ b, IsUnitaryOrbitEnd σ J Ks Kt u χ (cond b atTop atBot) (H b) (J' b) (x b) (Θ b) (Ψ b))

/-- The charts of the two ends run out along the two ends. -/
private theorem tendsto_endSign_mul (b : Bool) :
    Tendsto (endSign b * ·) atTop (cond b atTop atBot) := by
  cases b
  · simpa [endSign] using tendsto_neg_atTop_atBot
  · simpa [endSign] using! tendsto_id

omit [T2Space M] in
include h in
/-- Beyond a common height of the two ends the data are those of the orbits. -/
private theorem exists_forall_forall_endChart :
    ∃ T, ∀ (b : Bool) (ζ : ℝ × ℝ), T ≤ ζ.1 →
      (∀ v y, perturbationPullback (endChart (endSign b)) Ks Kt v ζ y = H b ζ.2 y * v.2) ∧
      J (endChart (endSign b) ζ) = J' b ζ.2 ∧
      ∀ v, χ (endChart (endSign b) ζ) v = Θ b ζ.2 (u (endChart (endSign b) ζ)) v := by
  choose T hT using fun b ↦ (h b).exists_forall_endChart (tendsto_endSign_mul b)
  exact ⟨max (T true) (T false), Bool.forall_bool.2
    ⟨fun ζ hζ ↦ hT false ζ ((le_max_right _ _).trans hζ),
      fun ζ hζ ↦ hT true ζ ((le_max_left _ _).trans hζ)⟩⟩

variable [FiniteDimensional ℂ F] [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (hχ : IsUnitaryCylinderFrame σ J u χ)
  (hχs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent (⊤ : ℕ∞)
    (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)))
  (hΘ : ∀ b t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 3
    (fun p : ℝ × M ↦ (⟨p.2, Θ b p.1 p.2 v⟩ : TangentBundle I M)) (t, x b t))
  (hΘi : ∀ b t, Injective (Θ b t (x b t)))

omit [T2Space M] [I.Boundaryless] [CompactSpace M] in
include hχ hχs h hΘ hΘi in
/-- A unitary frame along a cylinder is bounded above and below in a Riemannian metric. -/
private theorem exists_pos_forall_mul_norm_le :
    ∃ a > 0, ∃ b, ∀ z v, a * ‖v‖ ≤ ‖χ z v‖ ∧ ‖χ z v‖ ≤ b * ‖v‖ := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨T, hT⟩ := exists_forall_forall_endChart h
  have hu := hχ.contMDiff_map.mdifferentiable one_ne_zero
  obtain ⟨a, ha, b, hab⟩ := exists_pos_forall_mul_norm_le_norm_le_mul_norm_of_ends
    (F := fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) (x := x)
    exists_isCompact_strip_subset (fun z _ v ↦ hχs.continuous.continuousAt)
    (fun z _ ↦ (χ z).injective)
    (fun b t _ v ↦ (contMDiffAt_uncurry_of_forall_apply (E := fun y : M ↦ TangentSpace I y)
      (φ := fun q : ℝ × M ↦ Θ b q.1 q.2) (hΘ b t) v).continuousAt) (fun b t _ ↦ hΘi b t)
    (fun b ζ hζ ↦ (hT b ζ hζ).2.2) fun b t ht ↦ by
      obtain ⟨η, hη⟩ := (h b).exists_tendsto_mfderiv_endChart (tendsto_endSign_mul b) hu ht 0
      exact tendsto_base_of_tendsto_mk hη
  refine ⟨a, ha, b, forall_of_forall_strip (fun z ↦ forall_congr' fun v ↦ ?_) hab⟩
  have hp : ‖χ (z + (0, 1)) v‖ = ‖χ z v‖ :=
    congrArg (fun p : TangentBundle I M ↦ ‖p.snd‖) (hχ.add_period z v)
  simp only [hp]

variable (hσ : σ.IsNondegenerate)
  (hJ : ∀ q, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
    (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
        (J p.1 p.2).toLinearMap.toContinuousLinearMap) q)
  (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 3 (uncurry Ks))
  (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 3 (uncurry Kt))
  (hJp : ∀ z, J (z + (0, 1)) = J z) (hKsp : ∀ z, Ks (z + (0, 1)) = Ks z)
  (hKtp : ∀ z, Kt (z + (0, 1)) = Kt z)

include hχ hχs h hΘ hΘi hσ hJ hKs hKt hJp hKsp hKtp in
/-- The coefficients of the Floer equation in the exponential chart are bounded, uniformly over the
cylinder. -/
private theorem exists_pos_forall_coeffBound :
    let Φ := riemannianExpChart I u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
    ∃ r > 0, ∃ C, ∀ z, CoeffBound σ J Ks Kt Φ r C z ∧
      ∀ v ∈ ball (0 : F) r, χ z v ∈ expDomain I M (u z) := by
  intro Φ
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have h23 : (((2 : ℕ) : WithTop ℕ∞) + 1) = 3 := by norm_num
  obtain ⟨a, ha, b, hab⟩ := exists_pos_forall_mul_norm_le h hχ hχs hΘ hΘi
  obtain ⟨T, hT⟩ := exists_forall_forall_endChart h
  have hu := hχ.contMDiff_map.mdifferentiable one_ne_zero
  obtain ⟨r, hr, D, -, -, C, hC⟩ := hσ.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le
    (m := 2) (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks := Ks) (Kt := Kt)
    (h := H) (j := fun b t y ↦ (J' b t y).toLinearMap.toContinuousLinearMap) (x := x) (Θ := Θ)
    isWeight_one (fun b ↦ isCylindricalEndChart_endChart (endSign_mul_self b)) (subset_univ _)
    exists_isCompact_strip_subset ha (fun z _ ↦ hab z)
    (fun z _ v ↦ ((hχs.comp (contMDiff_id.prodMk contMDiff_const)) z).of_le (by simp))
    (fun z _ y ↦ hJ (z, y)) (fun z _ y ↦ h23 ▸ hKs (z, y)) (fun z _ y ↦ h23 ▸ hKt (z, y))
    (fun b ζ hζ ↦ (hT b ζ hζ).1) (fun b ζ hζ y ↦ by rw [(hT b ζ hζ).2.1])
    (fun b t _ v ↦ h23 ▸ hΘ b t v) (fun b ζ hζ ↦ (hT b ζ hζ).2.2)
    fun b t ht v ↦ (h b).exists_tendsto_mfderiv_endChart (tendsto_endSign_mul b) hu ht v
  refine ⟨r, hr, C, forall_of_forall_strip (fun z ↦ and_congr
    (coeffBound_add_iff hJp hKsp hKtp hχ.riemannianExpChart_add z) ?_) fun z hz ↦
      ⟨⟨(hC z hz).1, fun v hv ↦ ((hC z hz).2.2 v hv).2⟩, fun v hv ↦ ((hC z hz).2.2 v hv).1⟩⟩
  exact forall₂_congr fun v _ ↦ iff_of_eq <|
    congrArg (fun p : TangentBundle I M ↦ p.snd ∈ expDomain I M p.proj) (hχ.add_period z v)

end Ends

variable [FiniteDimensional ℂ F] [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {x₀ x₁ : ℝ → M}
  {Θ₀ Θ₁ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ₀ Ψ₁ : ℝ → F →L[ℝ] E}

/-- **Uniform coefficients in exponential charts along a cylinder.** Let `σ` be a nondegenerate
two-form on a closed Riemannian manifold `M`, and let `χ` be a smooth unitary frame along a map `u`
of the cylinder into `M`. Let `K` and `J` be smooth perturbation data of period one in `t`. Suppose
that the two ends of `u` converge in the frame (`TauCeti.Floer.IsUnitaryOrbitEnd`) to one-periodic
orbits `x₀` of `H₀` and `x₁` of `H₁`, for Hamiltonians of class `C²` and frames near the orbits
which are `C³` at the points of the orbits. Then for some radius `r` the exponential chart
`Φ z y = exp_{u z} (χ z y)` is a chart with uniform coefficients along `u` for the flat metric
`ds² + dt²` (`TauCeti.SmoothTwoForm.IsFloerChart`). The orbits need not be nondegenerate and `u`
need not solve an equation. -/
theorem exists_isFloerChart (hχ : IsUnitaryCylinderFrame σ J u χ)
    (hχs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)))
    (hσ : σ.IsNondegenerate)
    (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z y ↦ K (equivRealProdCLM.symm z) y v))
    (hKp : ∀ z, K (equivRealProdCLM.symm (z + (0, 1))) = K (equivRealProdCLM.symm z))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJp : ∀ z, J (z + (0, 1)) = J z)
    (h₀ : IsUnitaryOrbitEnd σ J (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u χ atBot H₀ J₀ x₀ Θ₀ Ψ₀)
    (h₁ : IsUnitaryOrbitEnd σ J (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u χ atTop H₁ J₁ x₁ Θ₁ Ψ₁)
    (hΘ₀ : ∀ t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 3
      (fun p : ℝ × M ↦ (⟨p.2, Θ₀ p.1 p.2 v⟩ : TangentBundle I M)) (t, x₀ t))
    (hΘ₁ : ∀ t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 3
      (fun p : ℝ × M ↦ (⟨p.2, Θ₁ p.1 p.2 v⟩ : TangentBundle I M)) (t, x₁ t))
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry H₁))
    (hx₀ : x₀ ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)
    (hx₁ : x₁ ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1) :
    ∃ r, IsFloerChart σ univ (fun _ ↦ 1) K J u
      (riemannianExpChart I u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) r := by
  have hinj {H : ℝ → M → ℝ} (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry H)) {x : ℝ → M}
      (hx : x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
      {J' : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
      {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E} (hΘ : σ.IsUnitaryOrbitFrame
        (fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) H (x 0) Θ Ψ) (t : ℝ) :
      Injective (Θ t (x t)) := by
    have hX := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      (hH.of_le (by rw [one_add_one_eq_two]))
    have hx' := (mem_periodicSolutions.1 hx).1
    exact timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hx' 0 t ▸
      hΘ.injective hX (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hx' 0 t)
  have hKp' (v : ℂ) (z : ℝ × ℝ) : (fun y ↦ K (equivRealProdCLM.symm (z + (0, 1))) y v) =
      fun y ↦ K (equivRealProdCLM.symm z) y v := by rw [hKp]
  -- The data of the two ends, as families indexed by the ends.
  have h : ∀ b, IsUnitaryOrbitEnd σ J (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) u χ (cond b atTop atBot) (cond b H₁ H₀)
      (cond b J₁ J₀) (cond b x₁ x₀) (cond b Θ₁ Θ₀) (cond b Ψ₁ Ψ₀) := Bool.forall_bool.2 ⟨h₀, h₁⟩
  have hΘ : ∀ b t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 3 (fun p : ℝ × M ↦
      (⟨p.2, (cond b Θ₁ Θ₀) p.1 p.2 v⟩ : TangentBundle I M)) (t, (cond b x₁ x₀) t) :=
    Bool.forall_bool.2 ⟨hΘ₀, hΘ₁⟩
  have hΘi : ∀ b t, Injective ((cond b Θ₁ Θ₀) t ((cond b x₁ x₀) t)) := Bool.forall_bool.2
    ⟨hinj hH₀ hx₀ h₀.isUnitaryOrbitFrame, hinj hH₁ hx₁ h₁.isUnitaryOrbitFrame⟩
  obtain ⟨a, ha, b, hab⟩ := exists_pos_forall_mul_norm_le h hχ hχs hΘ hΘi
  obtain ⟨r, hr, C, hC⟩ := exists_pos_forall_coeffBound h hχ hχs hΘ hΘi hσ
    (fun q ↦ (contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ q.2)
      (univ_mem (f := 𝓝 q.1))).of_le (by simp)) ((hK 1).of_le (by simp))
    ((hK Complex.I).of_le (by simp)) hJp (hKp' 1) (hKp' Complex.I)
  exact exists_isFloerChart_of_forall_norm_iteratedFDeriv_le isWeight_one hσ
    (fun z _ x v ↦ hK v (z, x)) hJ hχs.contMDiffOn (fun z _ ↦ hχ.apply_I_smul z) ha
    (fun z _ v ↦ (hab z v).1) ⟨r, hr, C, fun z _ ↦ ⟨(hC z).1.1, fun v hv ↦
      ⟨(hC z).2 v hv, (hC z).1.2 v hv⟩⟩⟩

end IsUnitaryCylinderFrame

end TauCeti.Floer
