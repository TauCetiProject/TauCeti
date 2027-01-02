/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.CylindricalEnds
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.HeightChart
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitaryFrame
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.LinearFamily

/-!
# Unitary exponential charts along a PSS plane with bounded coefficients

Let `(M, σ)` be a closed symplectic manifold and `u : ℂ → M` a map of a PSS plane which converges
with its first derivatives along the end to a contractible one-periodic orbit of a one-periodic
Hamiltonian `H`. This file shows that `u` has a unitary frame in whose exponential charts the
coefficients of the Floer equation, the structure `A` in the chart and the Floer operator `G` in the
chart rescaled to `ρ^{-1/2} G` by the cylindrical weight `ρ(w) = (1 + |w|²)⁻¹`, are `C^m` in the
fibre with derivatives in the fibre of order at most `m` bounded on the whole plane
(`TauCeti.Floer.PSSPlane.exists_unitary_frame_forall_norm_iteratedFDeriv_le`).

The frame is the one of
`TauCeti.Floer.PSSPlane.exists_contMDiff_unitary_frame_isUnitaryOrbitFrame`, which far out on the
end is a unitary frame near the orbit, evaluated along `u`. So one frame serves both the linearized
operator, which in it is Fredholm for a nondegenerate orbit and a solution `u` of the Floer equation
(`TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.Linearization`), and the nonlinear operator
on the Sobolev spaces of sections, whose coefficients in it have bounded derivatives.

The bounds are those for domains with finitely many cylindrical ends,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le`, for
the one end `TauCeti.Floer.PSSPlane.heightChart` of the plane.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Section 3.5 and Appendix C.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti.Manifold
open TauCeti.Complex (realChart)
open scoped ContDiff Manifold Topology

namespace TauCeti.Floer.PSSPlane

-- The real inner product `Re ⟪·, ·⟫` of the model fibre.
attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {σ : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {T₀ : ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Jₑ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {u : ℝ × ℝ → M}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1} {m : ℕ}
  {n : ℕ∞}

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A property of the end lift at the longitudinal coordinates `s` with `ε s ≥ T` is one of the
height chart at the heights at least `T`. -/
private theorem forall_heightChart (p : PSSPlane) {T : ℝ} {P : ℝ × ℝ → ℝ → Prop}
    (h : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → P (realChart p.cylindricalEndLift ζ) ζ.2)
    (ζ : ℝ × ℝ) (hζ : T ≤ ζ.1) : P (p.heightChart ζ) ζ.2 := by
  rw [heightChart_apply]
  exact h (p.endSign * ζ.1, ζ.2) (by rwa [← mul_assoc, endSign_mul_endSign, one_mul])

/-- The plane has one cylindrical end: for every height `T` it is the union of a compact set and the
part of the end of height more than `T`. -/
private theorem exists_isCompact_union_iUnion (p : PSSPlane) (T : ℝ) :
    ∃ A ⊆ (univ : Set (ℝ × ℝ)), IsCompact A ∧
      univ ⊆ A ∪ ⋃ _ : Unit, p.heightChart '' (Ioi T ×ˢ Ico 0 1) := by
  obtain ⟨A, hA, h⟩ := p.exists_isCompact_univ_subset_union_image_heightChart T
  exact ⟨A, subset_univ _, hA, by rwa [iUnion_const]⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- A frame along a map of the plane which far out on the end is `Θ_t(u)`, for a family `Θ` which is
regular and injective along the limit of `u`, is bounded above and below. -/
private theorem exists_pos_forall_mul_norm_le (p : PSSPlane)
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)} {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y}
    {y : ℝ → M} {T : ℝ}
    (hχ : Continuous fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hΘi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (Θ t (y t)))
    (hΘ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 0
      (fun q : ℝ × M ↦ (⟨q.2, Θ q.1 q.2 v⟩ : TangentBundle I M)) (t, y t))
    (hχΘ : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → ∀ v,
      χ (p.heightChart ζ) v = Θ ζ.2 (u (p.heightChart ζ)) v)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (u ∘ p.heightChart) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (y t))) :
    ∃ a > 0, ∃ b, ∀ z ∈ (univ : Set (ℝ × ℝ)), ∀ v, a * ‖v‖ ≤ ‖χ z v‖ ∧ ‖χ z v‖ ≤ b * ‖v‖ := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  exact exists_pos_forall_mul_norm_le_norm_le_mul_norm_of_ends
    (F := fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) (Θ := fun _ ↦ Θ) (x := fun _ ↦ y)
    p.exists_isCompact_union_iUnion (fun z _ v ↦ hχ.continuousAt) (fun z _ ↦ (χ z).injective)
    (fun _ t ht v ↦ (contMDiffAt_uncurry_of_forall_apply (E := fun y : M ↦ TangentSpace I y)
      (φ := fun q : ℝ × M ↦ Θ q.1 q.2) (hΘ t ht) v).continuousAt) (fun _ ↦ hΘi)
    (fun _ ↦ hχΘ) (fun _ ↦ hu)

/-- **Unitary exponential charts with bounded coefficients along a PSS plane.** Let `(M, σ)` be a
closed symplectic manifold with a Riemannian metric, `F` a complex inner product space of the real
dimension of `M`, and `m < n` with `4 ≤ n ≤ ∞`. Let `H` be a one-periodic Hamiltonian of class
`Cⁿ⁺²` with a contractible one-periodic orbit `x`. Let `J` be a `Cⁿ` family over the plane of almost
complex structures on `M` compatible with `σ`, and `K` a one-form of class `C^{m+1}` on the plane
with values in functions on `M`. Suppose that on the part `ε s ≥ T₀` of the end of the PSS plane,
in the end coordinates `s + i t`, `J` depends only on `t` and `K` is `H(t) dt`. Let `u` be a `Cⁿ`
map of the plane into `M` which converges along the end, with its first derivatives in the height
and the angle, to the orbit `x(t)`.

Then there are a height `T ≥ T₀`, a unitary frame `Θ` near the orbit and a `Cⁿ` frame `χ` along `u`,
unitary for `J` and `σ` and bounded above and below in the Riemannian metric, which beyond the
height `T` is `Θ_t(u)`, and there are a radius `r > 0`, an open neighbourhood `D` of the diagonal of
`M` and a constant `C` such that for every `z` the exponential chart `Φ z v = exp_{u z} (χ z v)` is
injective on the ball of radius `r`, takes every value `y` with `(u z, y) ∈ D`, has invertible
derivatives there, and the structure `J` and the Floer operator read in it, the latter rescaled by
the cylindrical weight, are `C^m` in the fibre there with derivatives in the fibre of order at most
`m` bounded by `C`. The orbit need not be nondegenerate and `u` need not solve an equation. -/
theorem exists_unitary_frame_forall_norm_iteratedFDeriv_le (p : PSSPlane) (hσ : σ.IsSymplectic)
    (hF : finrank ℝ F = finrank ℝ E) (hn : 4 ≤ n) (hm : (m : ℕ∞) < n) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry H))
    (hKH : ∀ w y, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w y = H (p.endCoord w).im y • p.endAngularForm w)
    (hJσ : ∀ z y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (J z y))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hJ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap))
    (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1)
      (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u)
    (hux : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, ∃ η : TangentSpace I (x.val t), Tendsto
      (fun ζ ↦ (⟨u (p.heightChart ζ), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ p.heightChart) ζ v⟩ :
        TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x.val t, η⟩)) :
    ∃ T, T₀ ≤ T ∧ ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z))
      (Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y) (Ψ : ℝ → F →L[ℝ] E),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      SmoothTwoForm.IsSymplecticFrame σ (imInnerSymplecticForm F) u χ ∧
      (∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v)) ∧
      σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) H
        (x.val 0) Θ Ψ ∧
      (∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → ∀ v, χ (realChart p.cylindricalEndLift ζ) v =
        Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v) ∧
      (∃ a > 0, ∃ b, ∀ z v, a * ‖v‖ ≤ ‖χ z v‖ ∧ ‖χ z v‖ ≤ b * ‖v‖) ∧
      let Φ := riemannianExpChart I u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
      ∃ r > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧ ∃ C,
        ∀ z, InjOn (Φ z) (Metric.ball 0 r) ∧
          (∀ y, (u z, y) ∈ D → ∃ v ∈ Metric.ball 0 r, Φ z v = y) ∧
          ∀ v ∈ Metric.ball 0 r, χ z v ∈ expDomain I M (u z) ∧
            (mfderiv 𝓘(ℝ, F) I (Φ z) v).IsInvertible ∧
            ContDiffAt ℝ m (fun v ↦ ((mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse ∘L
              (J z (Φ z v)).toLinearMap.toContinuousLinearMap ∘L
                mfderiv 𝓘(ℝ, F) I (Φ z) v : F →L[ℝ] F)) v ∧
            ContDiffAt ℝ m (fun v ↦ (√(cylindricalWeight z))⁻¹ •
              (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse
                (σ.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
                  (fun w ↦ Φ w v) z)) v ∧ ∀ k : ℕ, k ≤ m →
              ‖iteratedFDeriv ℝ k (fun v ↦ (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse ∘L
                (J z (Φ z v)).toLinearMap.toContinuousLinearMap ∘L
                  mfderiv 𝓘(ℝ, F) I (Φ z) v) v‖ ≤ C ∧
              ‖iteratedFDeriv ℝ k (fun v ↦ (√(cylindricalWeight z))⁻¹ •
                (mfderiv 𝓘(ℝ, F) I (Φ z) v).inverse
                  (σ.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
                    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
                    (fun w ↦ Φ w v) z)) v‖ ≤ C := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hmn : ((m : WithTop ℕ∞) + 1) ≤ n := mod_cast Order.add_one_le_of_lt hm
  have hul (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (u ∘ p.heightChart) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x.val t)) := by
    obtain ⟨η, hη⟩ := hux t ht 0
    exact ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp hη
  have hJe' := p.forall_heightChart (P := fun z t ↦ ∀ y, J z y = Jₑ t y) hJe
  -- The structure on the end is read off `J` at the height `T₀`.
  have hJₑ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (Jₑ q.1 q.2).toLinearMap.toContinuousLinearMap) :=
    (hJ.comp (((p.contDiff_heightChart.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)).congr fun q ↦ by
        rw [← hJe' (T₀, q.1) le_rfl q.2]; rfl
  obtain ⟨T, hT, χ, Θ, Ψ, hχ, hχσ, hχJ, hΘ, hΘs, hχe⟩ :=
    p.exists_contMDiff_unitary_frame_isUnitaryOrbitFrame (n := n) hσ hn hF hH hHs hJσ
      hJe hJₑ (fun z ↦ hJ _) hu (p.endLoopMap_eq_comp_heightChart u ▸ hul)
  have hχe' := p.forall_heightChart (P := fun z t ↦ ∀ v, χ z v = Θ t (u z) v) hχe
  have hχm (z : ℝ × ℝ) (v : F) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent (m + 1)
      (fun w ↦ (⟨u w, χ w v⟩ : TangentBundle I M)) z :=
    ((hχ.comp (contMDiff_id.prodMk contMDiff_const)) z).of_le hmn
  have hX := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hHs.of_le (by rw [one_add_one_eq_two]; exact le_add_self))
  have hΘi (t : ℝ) : Injective (Θ t (x.val t)) := by
    have hflow := timeDependentFlowOf_contractiblePeriodicSolutions_apply hX x 0 t
    exact hflow ▸ hΘ.injective hX (mem_timeDependentFlowDomain.2 <|
      IsCompleteVectorField.mem_flowDomain
        (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX) _ _)
  obtain ⟨a, ha, b, hab⟩ := p.exists_pos_forall_mul_norm_le hχ.continuous (fun t _ ↦ hΘi t)
    (fun t _ v ↦ (hΘs t v).of_le (by simp)) hχe' hul
  refine ⟨T, hT, χ, Θ, Ψ, hχ, hχσ, hχJ, hΘ, hχe, ⟨a, ha, b, fun z ↦ hab z (mem_univ z)⟩, ?_⟩
  simpa only [mem_univ, true_imp_iff] using
    hσ.isNondegenerate.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le (m := m)
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (Ks := fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (Kt := fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
      (θ := fun _ : Unit ↦ p.heightChart) (Θ := fun _ ↦ Θ) (x := fun _ t ↦ x.val t) (T₀ := T)
      (h := fun _ ↦ H) (j := fun _ t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap)
      isWeight_cylindricalWeight (fun _ ↦ p.isCylindricalEndChart_heightChart)
      p.exists_isCompact_union_iUnion ha hab
      (fun z _ ↦ hχm z) (fun z _ y ↦ (hJ _).of_le (mod_cast hm.le)) (fun z _ y ↦ hK 1 _)
      (fun z _ y ↦ hK Complex.I _)
      (fun _ ζ hζ ↦ p.perturbationPullback_heightChart_of_le hKH hH (hT.trans hζ))
      (fun _ ζ hζ y ↦ by rw [hJe' ζ (hT.trans hζ)])
      (fun _ t _ v ↦ (hΘs t v).of_le hmn) (fun _ ↦ hχe') (fun _ ↦ hux)

end TauCeti.Floer.PSSPlane
