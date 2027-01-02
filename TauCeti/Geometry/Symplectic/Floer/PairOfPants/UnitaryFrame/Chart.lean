/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Frame.Chart.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.UnitaryFrame.Orbit

/-!
# Unitary exponential charts along a pair of pants with bounded coefficients

Let `(M, σ)` be a closed symplectic manifold and `u : S → M` a map of the pair of pants
`S = ℂ ∖ {0, 1}` which converges with its first derivatives along every end `q` to a contractible
one-periodic orbit of a one-periodic Hamiltonian `H_q`. This file shows that `u` has a unitary frame
in whose exponential charts the coefficients of the Floer equation, the structure `A` in the chart
and the Floer operator `G` in the chart rescaled to `ρ^{-1/2} G` by the cylindrical weight `ρ`, are
`C^m` in the fibre with derivatives in the fibre of order at most `m` bounded on all of `S`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_forall_norm_iteratedFDeriv_le`).
In such a frame both the linearized operator, which it makes a complex linear operator plus a term
of order zero, and the nonlinear operator on the Sobolev spaces with cylindrical ends can be
studied.

The frame is the one of
`TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isUnitaryOrbitFrame`, which far out
on each end is a fixed unitary frame near the orbit, evaluated along `u`. The bounds are those of
`TauCeti.Floer.IsPairOfPantsFrame.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Section 3.5 and Appendix C.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, thesis, ETH Zürich
  (1995).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti.Floer TauCeti.ThricePuncturedSphere TauCeti.Manifold
open scoped ContDiff Manifold Topology

-- The real inner product `Re ⟪·, ·⟫` of the model fibre.
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

local notation "𝕀" => unitInterval

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {σ : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {m : ℕ} {n : ℕ∞}

/-- **Unitary exponential charts with bounded coefficients along a pair of pants.** Let `(M, σ)` be
a closed symplectic manifold with a Riemannian metric, `F` a complex inner product space of the
real dimension of `M`, and `m < n` with `4 ≤ n`, where `n` may be `∞`. Let `H_q` be one-periodic
Hamiltonians of class `Cⁿ⁺²` with contractible one-periodic orbits `x_q`, for the three ends `q` of
the pair of pants `S`. Let `J` be a `Cⁿ` family of almost complex structures on `S × M`, compatible
with `σ` along a `Cⁿ` map `u : S → M`, and `K` a one-form of class `C^{m+1}` on `S` with values in
functions on `M`. Suppose that beyond the height `T₀` of every end `q`, `J` is `J_q(t)` in the
positive end chart `φ'_q(s, t)`, for structures `J_q` compatible with `σ`, and `K` is `H_q(t) dt`
in the end coordinates `ζ_q = s + i t` of `q`, so `ε_q H_q(ε_q t) dt` in the positive end chart,
for the sign `ε_q = ±1` of the end. Suppose that along every end `u` converges with its first
derivatives in the positive end chart, `u` to the orbit `x_q(ε_q t)`.

Then there are a height `T ≥ T₀` and the `Cⁿ` frame `χ` along `u` of
`TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isUnitaryOrbitFrame`: unitary for `J`
and `σ`, with asymptotic frames along the orbits, and beyond the height `T` of every end `q` equal
to `Θ_q(t)(u)` for a unitary frame `Θ_q` near the orbit `x_q`, which is `Cⁿ` at the points of the
orbit. There are moreover a radius `r > 0`, an open neighbourhood `D` of the diagonal of `M` and a
constant `C` such that for every `z ∈ S` the exponential chart `Φ z y = exp_{u z} (χ z y)` is
injective on the ball of radius `r`, takes every value `y` with `(u z, y) ∈ D`, has invertible
derivatives there, and the structure `J` and the Floer operator read in it, the latter rescaled by
the cylindrical weight, are `C^m` in the fibre there with derivatives in the fibre of order at most
`m` bounded by `C`. -/
theorem SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_forall_norm_iteratedFDeriv_le
    (hσ : σ.IsSymplectic) (hF : finrank ℝ F = finrank ℝ E) (hn : 4 ≤ n) (hm : m < n)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry (H q)))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hJe : ∀ q s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y)
    (hJqω : ∀ q t y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (Jq q t y))
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
            (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJω : ∀ z ∈ thricePuncturedSphereReal,
      (hσ.isNondegenerate.symplecticFormAt (u z)).Compatible (J z (u z)))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1)
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, y))
    (hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hu : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ,
      ∃ η : TangentSpace I ((x q).val (q.endSign * t)), Tendsto
        (fun ζ ↦ (⟨u (positiveEndChart q ζ),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ v⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨(x q).val (q.endSign * t), η⟩)) :
    ∃ (T : ℝ) (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z))
      (ρ : ∀ q (t : 𝕀), F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t))
      (Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y) (Ψ : Puncture → ℝ → F →L[ℝ] E),
      T₀ ≤ T ∧
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
        (thricePuncturedSphereReal ×ˢ univ) ∧
      IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ ∧
      IsComplexPairOfPantsFrame J u (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) ∧
      (∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
        (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q)) ∧
      (∀ q t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent n
        (fun p : ℝ × M ↦ (⟨p.2, Θ q p.1 p.2 v⟩ : TangentBundle I M))
        (t, (x q).val (q.endSign * t))) ∧
      (∀ q s t, T ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
        Θ q t (u (positiveEndChart q (s, t))) v) ∧
      let Φ := riemannianExpChart I u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))
      ∃ r > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧ ∃ C,
        ∀ z ∈ thricePuncturedSphereReal, InjOn (Φ z) (Metric.ball 0 r) ∧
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
  have hmn : ((m : WithTop ℕ∞) + 1) ≤ n := mod_cast Order.add_one_le_of_lt hm
  have hmn' : (m : WithTop ℕ∞) ≤ n := mod_cast hm.le
  have hJu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun z ↦ TotalSpace.mk'
      (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (u z)
        (J z (u z)).toLinearMap.toContinuousLinearMap) thricePuncturedSphereReal := fun z hz ↦
    ((hJ z hz _).comp z (contMDiffAt_id.prodMk
      (hus.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)))).contMDiffWithinAt
  have hul (q : Puncture) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝[Icc 0 1] t)
        (𝓝 ((x q).val (q.endSign * t))) := by
    obtain ⟨η, hη⟩ := hu q t ht 0
    exact ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp hη
  -- The end structures `J_q` are read off `J` at a fixed height of the end.
  have hJq (q : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap) :=
    ((isCylindricalEndChart_positiveEndChart q).contMDiff_comp (n := n) hJ
      (zero_lt_one.trans_le (le_max_right T₀ 1))).congr fun p ↦ by
        rw [hJe q _ p.1 p.2 (le_max_left _ _)]
  obtain ⟨T, χ, ρ, Θ, Ψ, hT, hχs, hχ, hχJ, hΘu, hΘ, hχe⟩ :=
    hσ.exists_isPairOfPantsFrame_isUnitaryOrbitFrame hF hn hH hHs hJe hJq hJqω hJu hJω hul
  refine ⟨T, χ, ρ, Θ, Ψ, hT, hχs, hχ, hχJ, hΘu, hΘ, hχe, ?_⟩
  have hχm (z) (hz : z ∈ thricePuncturedSphereReal) (v : F) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent (m + 1)
        (fun w ↦ (⟨u w, χ w v⟩ : TangentBundle I M)) z :=
    ((hχs.contMDiffAt (prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz)
      univ_mem)).comp z (contMDiffAt_id.prodMk contMDiffAt_const)).of_le hmn
  exact hχ.exists_forall_norm_iteratedFDeriv_riemannianExpChart_le (m := m) (T₀ := T) (H' := H)
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (K := K) (Θ := Θ)
    (Jq := fun q t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
    (x := fun q t ↦ (x q).val (q.endSign * t)) hσ.isNondegenerate hχm
    (fun z hz y ↦ (hJ z hz y).of_le hmn') hK hH (fun q w y h ↦ hKH q w y (hT.trans h))
    (fun q s t y h ↦ by rw [hJe q s t y (hT.trans h)]) hu
    (fun q t _ v ↦ (hΘ q t v).of_le hmn) hχe

end TauCeti
