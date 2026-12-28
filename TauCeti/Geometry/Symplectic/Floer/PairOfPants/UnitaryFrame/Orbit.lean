/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Existence
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.UnitaryFrame
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Unitary frames along a pair of pants which are unitary orbit frames on the ends

Let `(M, σ)` be a closed symplectic manifold and `u : S → M` a map of the pair of pants
`S = ℂ ∖ {0, 1}` which converges along every end `q`, uniformly in the angle, to a one-periodic
orbit `x_q` of a one-periodic Hamiltonian `H_q`. Let `J` be compatible almost complex structures
on `S × M` which far out on the end `q` are `J_q(t)` in the positive end chart. The index theorem
for the linearized Floer operator along `u`
(`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`)
reads the operator in a unitary frame `χ` along `u` which far out on each end is `Θ_q(t)(u)` for a
unitary frame `Θ_q` near the orbit `x_q` (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). This file
proves that such a frame exists
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isUnitaryOrbitFrame`).

## The construction

* Near each orbit there is a unitary frame `Θ_q`, defined on a neighbourhood `W_q` of the graph of
  the orbit in `S¹ × M` (`TauCeti.SmoothTwoForm.IsSymplectic.exists_isUnitaryOrbitFrame`).
* Far out on the end `q` the point `(t, u(s, t))` lies in `W_q`, uniformly in the angle `t`, so
  `ψ_q(s, t) = Θ_q(t)(u(s, t))` is a unitary frame along the end, converging to the frame
  `Θ_q(t)(x_q(±t))` along the orbit.
* The frames `ψ_q` extend to a unitary frame along all of `u` which is `ψ_q` far out on the inputs
  and `ψ_∞ ∘ g(t)` on the output, for a loop `g` of unitary automorphisms
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isPairOfPantsFrame_unitary`).
* Composing `Θ_∞` with the loop `g` gives a unitary frame near the output orbit
  (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.comp_unitary_loop`), which far out is the frame along
  `u`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isUnitaryOrbitFrame`: the
  existence of unitary frames along `u` which are unitary orbit frames far out on the ends.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Appendix C, on unitary trivializations along surfaces with cylindrical ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, thesis, ETH Zürich
  (1995), on trivializations along surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti.Floer TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.Manifold
open scoped ContDiff Manifold Topology

-- The real inner product `Re ⟪·, ·⟫` of the model fibre.
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

local notation "𝕀" => unitInterval

/-! ### Unitary frames which are unitary orbit frames on the ends -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {n : ℕ∞}

/-- Near a one-periodic orbit `x` of `H_q` there is a unitary frame `Θ` for the end Hamiltonian
`±H_q(±t)` and the structures `J_q`, on an open neighbourhood `W` of the graph `t ↦ (t, x(±t))` of
the orbit in `S¹ × M`. -/
private theorem exists_isUnitaryOrbitFrame_positiveEndHamiltonian (hσ : σ.IsSymplectic)
    (hF : finrank ℝ F = finrank ℝ E) (hn : 4 ≤ n) (q : Puncture) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry (H q))) (hJqp : Periodic (Jq q) 1)
    (hJq : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJqω : ∀ t y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (Jq q t y))
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :
    ∃ W : Set (AddCircle (1 : ℝ) × M), IsOpen W ∧
      (∀ t : ℝ, ((t : AddCircle (1 : ℝ)), x.val (q.endSign * t)) ∈ W) ∧
      ∃ (Θ : AddCircle (1 : ℝ) → ∀ y, F →L[ℝ] TangentSpace I y) (Ψ : ℝ → F →L[ℝ] E),
        σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian H q) (x.val 0) (fun t ↦ Θ t) Ψ ∧
        ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I.tangent n
          (fun p : (AddCircle (1 : ℝ) × M) × F ↦ (⟨p.1.2, Θ p.1.1 p.1.2 p.2⟩ : TangentBundle I M))
          (W ×ˢ univ) ∧
        ∀ (t : ℝ) y, ((t : AddCircle (1 : ℝ)), y) ∈ W → (Θ t y).IsInvertible ∧
          (∀ v, Θ t y (Complex.I • v) = Jq q t y (Θ t y v)) ∧
          ∀ v w, σ.eval₂ y (Θ t y v) (Θ t y w) = (inner ℂ v w).im := by
  have h2 : (1 + 1 : WithTop ℕ∞) ≤ n + 2 := by rw [one_add_one_eq_two]; exact le_add_self
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, σ.hamiltonianVectorField (H q p.1) p.2⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      (hHs.of_le h2)
  have hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, σ.hamiltonianVectorField (positiveEndHamiltonian H q p.1) p.2⟩ :
        TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      ((contMDiff_uncurry_positiveEndHamiltonian hHs).of_le h2)
  have hfix : IsFixedPt (timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x.val 0) := by
    simpa using isFixedPt_timeDependentFlowOf_positiveEndHamiltonian (x := x) hX hX'
  obtain ⟨W, hW, hWx, hΘ⟩ := hσ.exists_isUnitaryOrbitFrame (F := F) hn
    (periodic_positiveEndHamiltonian hH) (contMDiff_uncurry_positiveEndHamiltonian hHs) hJqp hJq
    hJqω hF
    (mem_timeDependentFlowDomain_positiveEndHamiltonian hX' _) hfix
  refine ⟨W, hW, fun t ↦ ?_, hΘ⟩
  simpa only [timeDependentFlowOf_positiveEndHamiltonian_apply hX hX'] using hWx t

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Along the end `q`, the point `(t, u(s, t))` of `S¹ × M` converges to `(t, x(±t))` as `s → ∞`,
locally uniformly in `t`, if `u` converges to the orbit `x(±t)` at every angle `t ∈ [0, 1]`
within `[0, 1]`. -/
private theorem tendsto_coe_snd_positiveEndChart {q : Puncture}
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 (x.val (q.endSign * t)))) (t : ℝ) :
    Tendsto (fun ζ : ℝ × ℝ ↦ (((ζ.2 : ℝ) : AddCircle (1 : ℝ)), u (positiveEndChart q ζ)))
      (atTop ×ˢ 𝓝 t) (𝓝 ((t : AddCircle (1 : ℝ)), x.val (q.endSign * t))) :=
  ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
    (tendsto_prod_nhds_of_periodic_of_tendsto_nhdsWithin_Icc one_pos
      (f := u ∘ positiveEndChart q)
      (fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one])
      (periodic_comp_endSign_mul
        (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2) hu t)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Far out on the end `q`, the point `(t, u(s, t))` lies in a neighbourhood `W` of the graph of
the orbit `x(±t)` in `S¹ × M`, uniformly in the angle `t`. -/
private theorem eventually_forall_mem_of_tendsto {q : Puncture}
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 (x.val (q.endSign * t)))) {W : Set (AddCircle (1 : ℝ) × M)} (hW : IsOpen W)
    (hWx : ∀ t : ℝ, ((t : AddCircle (1 : ℝ)), x.val (q.endSign * t)) ∈ W) :
    ∀ᶠ T in atTop, ∀ z, T < (positiveEndCoord q z).1 →
      (((positiveEndCoord q z).2 : AddCircle (1 : ℝ)), u z) ∈ W := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    (eventually_forall_of_periodic_of_forall_eventually_prod_nhds one_pos
      (p := fun ζ ↦ ((ζ.2 : AddCircle (1 : ℝ)), u (positiveEndChart q ζ)) ∈ W)
      (fun s t ↦ by simp only [AddCircle.coe_add_period, positiveEndChart_add_one])
      fun t _ ↦ (tendsto_coe_snd_positiveEndChart hu t).eventually (hW.mem_nhds (hWx t)))
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop 0] with T hT hT0 z hz
  have h := hT₁ (positiveEndCoord q z).1 (hT.trans hz.le) (positiveEndCoord q z).2
  rwa [Prod.mk.eta, positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
    (hT0.trans_lt hz)] at h

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
/-- A frame `ψ` along `u` which far out on the end `q` is `Θ(t)(u)`, for a `Cⁿ` family `Θ` on a
neighbourhood `W` of the far points `(t, u(s, t))`, is `Cⁿ` there. -/
private theorem contMDiffOn_of_eq_orbitFrame {q : Puncture} {T : ℝ} (hT : 0 ≤ T)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    {W : Set (AddCircle (1 : ℝ) × M)} {Θ : AddCircle (1 : ℝ) → ∀ y, F →L[ℝ] TangentSpace I y}
    (hΘ : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (AddCircle (1 : ℝ) × M) × F ↦ (⟨p.1.2, Θ p.1.1 p.1.2 p.2⟩ : TangentBundle I M))
      (W ×ˢ univ))
    (hmem : ∀ z, T < (positiveEndCoord q z).1 →
      (((positiveEndCoord q z).2 : AddCircle (1 : ℝ)), u z) ∈ W)
    {ψ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hψ : ∀ z, T < (positiveEndCoord q z).1 → ∀ v,
      ψ z v = Θ ((positiveEndCoord q z).2 : AddCircle (1 : ℝ)) (u z) v) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, ψ p.1 p.2⟩ : TangentBundle I M))
      (endRegion q T ×ˢ univ) := by
  have hφ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) n
      (fun p : (ℝ × ℝ) × F ↦ ((((positiveEndCoord q p.1).2 : AddCircle (1 : ℝ)), u p.1), p.2))
      (endRegion q T ×ˢ univ) := fun p hp ↦ by
    have hz := mem_endRegion.1 hp.1
    have hS := mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (hT.trans_lt hz.2)
    refine ((ContMDiffAt.prodMk ?_ ?_).prodMk contMDiffAt_snd).contMDiffWithinAt
    · exact (contMDiffAt_coe_snd_positiveEndCoord q hz.1).comp p contMDiffAt_fst
    · exact (hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).comp p
        contMDiffAt_fst
  refine (hΘ.comp hφ fun p hp ↦ ⟨hmem p.1 (mem_endRegion.1 hp.1).2, mem_univ _⟩).congr
    fun p hp ↦ ?_
  simp only [comp_apply, hψ p.1 (mem_endRegion.1 hp.1).2]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
/-- A frame `ψ` along `u` which far out on the end `q` is `Θ(t)(u)`, for a continuous family `Θ` on
a neighbourhood `W` of the graph of the orbit `x(±t)`, converges along the end to `Θ(t)(x(±t))`. -/
private theorem tendsto_of_eq_orbitFrame {q : Puncture}
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 (x.val (q.endSign * t)))) {W : Set (AddCircle (1 : ℝ) × M)} (hW : IsOpen W)
    (hWx : ∀ t : ℝ, ((t : AddCircle (1 : ℝ)), x.val (q.endSign * t)) ∈ W)
    {Θ : AddCircle (1 : ℝ) → ∀ y, F →L[ℝ] TangentSpace I y}
    (hΘ : ContinuousOn
      (fun p : (AddCircle (1 : ℝ) × M) × F ↦ (⟨p.1.2, Θ p.1.1 p.1.2 p.2⟩ : TangentBundle I M))
      (W ×ˢ univ)) {T : ℝ} {ψ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hψ : ∀ z, T < (positiveEndCoord q z).1 → ∀ v,
      ψ z v = Θ ((positiveEndCoord q z).2 : AddCircle (1 : ℝ)) (u z) v) (t : ℝ) (v : F) :
    Tendsto (fun ζ ↦ (⟨u (positiveEndChart q ζ), ψ (positiveEndChart q ζ) v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨x.val (q.endSign * t), Θ t (x.val (q.endSign * t)) v⟩) := by
  refine Tendsto.congr' ?_ ((hΘ.continuousAt (prod_mem_nhds (hW.mem_nhds (hWx t))
    univ_mem)).tendsto.comp ((tendsto_coe_snd_positiveEndChart hu t).prodMk_nhds
      (tendsto_const_nhds (x := v))))
  filter_upwards [(eventually_gt_atTop T).prod_inl _] with ζ hζ
  obtain ⟨k, hk⟩ := exists_positiveEndCoord_positiveEndChart q ζ
  have h1 : T < (positiveEndCoord q (positiveEndChart q ζ)).1 := by simpa [hk] using hζ
  have hk' : (((ζ + (0, (k : ℝ))).2 : ℝ) : AddCircle (1 : ℝ)) = ζ.2 := by simp
  simp only [comp_apply, hψ _ h1, hk, hk']

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
/-- A frame `ρ` along the loop of an orbit `x` which is `Θ(±t)(x(t))`, for a continuous family `Θ`
of symplectic frames on a neighbourhood `W` of the graph of `t ↦ x(±t)`, is a symplectic frame. -/
private theorem isSymplecticFrame_of_eq_orbitFrame {q : Puncture}
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    {W : Set (AddCircle (1 : ℝ) × M)}
    (hWx : ∀ t : 𝕀, (((q.endSign * t : ℝ) : AddCircle (1 : ℝ)), orbitLoop x t) ∈ W)
    {Θ : AddCircle (1 : ℝ) → ∀ y, F →L[ℝ] TangentSpace I y}
    (hΘ : ContinuousOn
      (fun p : (AddCircle (1 : ℝ) × M) × F ↦ (⟨p.1.2, Θ p.1.1 p.1.2 p.2⟩ : TangentBundle I M))
      (W ×ˢ univ))
    (hΘσ : ∀ (t : ℝ) y, ((t : AddCircle (1 : ℝ)), y) ∈ W → ∀ v w,
      σ.eval₂ y (Θ t y v) (Θ t y w) = (inner ℂ v w).im)
    {ρ : ∀ t : 𝕀, F ≃L[ℝ] TangentSpace I (orbitLoop x t)}
    (hρ : ∀ t v, ρ t v = Θ ((q.endSign * t : ℝ) : AddCircle (1 : ℝ)) (orbitLoop x t) v) :
    SmoothTwoForm.IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop x) ρ := by
  refine ⟨?_, fun t v w ↦ ?_⟩
  · have hc : Continuous fun p : 𝕀 × F ↦ ((((q.endSign * p.1 : ℝ) : AddCircle (1 : ℝ)),
        orbitLoop x p.1), p.2) :=
      (((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))).prodMk
          ((orbitLoop x).continuous.comp continuous_fst)).prodMk continuous_snd
    refine (hΘ.comp_continuous hc fun p ↦ ⟨hWx p.1, mem_univ _⟩).congr fun p ↦ ?_
    simp only [comp_apply, hρ]
  · rw [hρ, hρ, imInnerSymplecticForm_apply]
    exact hΘσ _ _ (hWx t) v w

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The frames `Θ_q(t)(u)` far out on the ends, for unitary frames `Θ_q` on neighbourhoods `W_q` of
the graphs of the orbits, extend to a unitary frame `χ` along `u`, which far out is `Θ_q(t)(u)` on
the inputs and `Θ_∞(t)(u) ∘ g(t)` on the output, for a loop `g` of unitary automorphisms. -/
private theorem exists_isPairOfPantsFrame_eq_orbitFrame (hσ : σ.IsSymplectic)
    (hF : finrank ℝ F = finrank ℝ E)
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (u z)
        (J z (u z)).toLinearMap.toContinuousLinearMap) thricePuncturedSphereReal)
    (hJω : ∀ z ∈ thricePuncturedSphereReal,
      (hσ.isNondegenerate.symplecticFormAt (u z)).Compatible (J z (u z)))
    (hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hu : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ((x q).val (q.endSign * t))))
    {W : Puncture → Set (AddCircle (1 : ℝ) × M)} (hW : ∀ q, IsOpen (W q))
    (hWx : ∀ q (t : ℝ), ((t : AddCircle (1 : ℝ)), (x q).val (q.endSign * t)) ∈ W q)
    {Θ : Puncture → AddCircle (1 : ℝ) → ∀ y, F →L[ℝ] TangentSpace I y}
    (hΘ : ∀ q, ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (AddCircle (1 : ℝ) × M) × F ↦ (⟨p.1.2, Θ q p.1.1 p.1.2 p.2⟩ : TangentBundle I M))
      (W q ×ˢ univ))
    (hΘW : ∀ q (t : ℝ) y, ((t : AddCircle (1 : ℝ)), y) ∈ W q → (Θ q t y).IsInvertible ∧
      (∀ v, Θ q t y (Complex.I • v) = Jq q t y (Θ q t y v)) ∧
      ∀ v w, σ.eval₂ y (Θ q t y v) (Θ q t y w) = (inner ℂ v w).im)
    {T : ℝ} (hT : 0 ≤ T)
    (hJz : ∀ q z, T < (positiveEndCoord q z).1 → J z (u z) = Jq q (positiveEndCoord q z).2 (u z))
    (hmem : ∀ q z, T < (positiveEndCoord q z).1 →
      (((positiveEndCoord q z).2 : AddCircle (1 : ℝ)), u z) ∈ W q) :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z))
      (ρ : ∀ q (t : 𝕀), F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)) (g : ℝ → F ≃ₗᵢ[ℂ] F),
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
        (thricePuncturedSphereReal ×ˢ univ) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v, χ z (Complex.I • v) = J z (u z) (χ z v)) ∧
      IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ ∧
      (∀ v, ContDiff ℝ n fun t ↦ g t v) ∧ Periodic g 1 ∧
      (∀ q, q ≠ .inf → ∀ z, T + 1 ≤ (positiveEndCoord q z).1 → ∀ v,
        χ z v = Θ q ((positiveEndCoord q z).2 : AddCircle (1 : ℝ)) (u z) v) ∧
      ∀ z, T + 1 ≤ (positiveEndCoord .inf z).1 → ∀ v, χ z v =
        Θ .inf ((positiveEndCoord .inf z).2 : AddCircle (1 : ℝ)) (u z)
          (g (positiveEndCoord .inf z).2 v) := by
  classical
  -- The frames `ψ_q = Θ_q(t)(u)` along the ends, and `ρ_q` along the orbits.
  let e₀ : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hF
  let ψ (q : Puncture) (z : ℝ × ℝ) : F ≃L[ℝ] TangentSpace I (u z) :=
    if h : (Θ q ((positiveEndCoord q z).2 : AddCircle (1 : ℝ)) (u z)).IsInvertible then
      h.toContinuousLinearEquiv else e₀
  have hψ (q : Puncture) (z : ℝ × ℝ) (hz : T < (positiveEndCoord q z).1) (v : F) :
      ψ q z v = Θ q ((positiveEndCoord q z).2 : AddCircle (1 : ℝ)) (u z) v := by
    simp only [ψ, (hΘW q _ _ (hmem q z hz)).1, ↓reduceDIte,
      ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply]
  have hWρ (q : Puncture) (t : 𝕀) :
      (((q.endSign * t : ℝ) : AddCircle (1 : ℝ)), orbitLoop (x q) t) ∈ W q := by
    simpa only [endSign_mul_endSign_mul, orbitLoop_apply] using hWx q (q.endSign * t)
  let ρ (q : Puncture) (t : 𝕀) : F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t) :=
    if h : (Θ q ((q.endSign * t : ℝ) : AddCircle (1 : ℝ)) (orbitLoop (x q) t)).IsInvertible then
      h.toContinuousLinearEquiv else e₀
  have hρ (q : Puncture) (t : 𝕀) (v : F) :
      ρ q t v = Θ q ((q.endSign * t : ℝ) : AddCircle (1 : ℝ)) (orbitLoop (x q) t) v := by
    simp only [ρ, (hΘW q _ _ (hWρ q t)).1, ↓reduceDIte,
      ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply]
  -- The frames `ψ_q` converge to `ρ_q` along the ends.
  have hψin (q : Puncture) (hq : q ≠ .inf) (t : 𝕀) (v : F) :
      Tendsto (fun z ↦ (⟨u (endChart q z), ψ q (endChart q z) v⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨orbitLoop (x q) t, ρ q t v⟩) := by
    have h := Puncture.endSign_eq_one hq
    have h' := tendsto_of_eq_orbitFrame (hu q) (hW q) (hWx q) (hΘ q).continuousOn (hψ q)
      (q.endSign * t) v
    rwa [endSign_mul_endSign_mul, ← orbitLoop_apply, ← hρ q t v,
      positiveEndChart_of_endSign_eq_one h, h, one_mul] at h'
  have hψout (t : 𝕀) (v : F) :
      Tendsto (fun z ↦ (⟨u (endChart .inf z), ψ .inf (endChart .inf z) v⟩ : TangentBundle I M))
        (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨orbitLoop (x .inf) t, ρ .inf t v⟩) := by
    have h' := tendsto_of_eq_orbitFrame (hu .inf) (hW .inf) (hWx .inf) (hΘ .inf).continuousOn
      (hψ .inf) (Puncture.inf.endSign * t) v
    rw [endSign_mul_endSign_mul, ← orbitLoop_apply, ← hρ .inf t v] at h'
    have h : Tendsto (fun z : ℝ × ℝ ↦ (-z.1, -z.2)) (atBot ×ˢ 𝓝 (t : ℝ))
        (atTop ×ˢ 𝓝 (Puncture.inf.endSign * (t : ℝ))) :=
      tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto' _ _ (by simp))
    refine (h'.comp h).congr fun z ↦ ?_
    rw [comp_apply, show positiveEndChart .inf (-z.1, -z.2) = endChart .inf z by
      rw [positiveEndChart_inf, neg_neg, neg_neg]]
  -- The extension of the frames `ψ_q` to all of `u`.
  obtain ⟨χ, ρ', g, hχs, hχJ, hχf, -, -, hg, hg1, hχψ, hχg⟩ :=
    hσ.isNondegenerate.exists_isPairOfPantsFrame_unitary (J := fun z ↦ J z (u z)) hJω hJ
      hT (lt_add_one T) (fun q ↦ contMDiffOn_of_eq_orbitFrame hT hus (hΘ q) (hmem q) (hψ q))
      (fun q z hz v ↦ by simpa only [hψ q z hz, hJz q z hz] using (hΘW q _ _ (hmem q z hz)).2.1 v)
      (fun q z hz v w ↦ by simpa only [hψ q z hz] using (hΘW q _ _ (hmem q z hz)).2.2 v w)
      (fun q ↦ isSymplecticFrame_of_eq_orbitFrame (hWρ q) (hΘ q).continuousOn
        (fun t y h ↦ (hΘW q t y h).2.2) (hρ q)) hψin hψout
  refine ⟨χ, ρ', g, hχs, hχJ, hχf, hg, hg1, fun q hq z hz v ↦ ?_, fun z hz v ↦ ?_⟩
  · rw [hχψ q hq z hz, hψ q z ((lt_add_one T).trans_le hz)]
  · rw [hχg z hz, hψ _ z ((lt_add_one T).trans_le hz)]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
/-- A family `Θ` of frames, `Cⁿ` on an open subset `W` of `S¹ × M`, sends a `Cⁿ` family of vectors
`g(t)` to a map which is `Cⁿ` in `(t, y)` at the points over `W`. -/
private theorem contMDiffAt_orbitFrame_apply {W : Set (AddCircle (1 : ℝ) × M)} (hW : IsOpen W)
    {Θ : AddCircle (1 : ℝ) → ∀ y : M, F →L[ℝ] TangentSpace I y}
    (hΘ : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (AddCircle (1 : ℝ) × M) × F ↦ (⟨p.1.2, Θ p.1.1 p.1.2 p.2⟩ : TangentBundle I M))
      (W ×ˢ univ)) {g : ℝ → F} (hg : ContDiff ℝ n g) {t : ℝ} {y : M}
    (h : ((t : AddCircle (1 : ℝ)), y) ∈ W) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, Θ p.1 p.2 (g p.1)⟩ : TangentBundle I M)) (t, y) :=
  (hΘ.contMDiffAt (prod_mem_nhds (hW.mem_nhds h) univ_mem)).comp (t, y)
    ((((AddCircle.contMDiff_coe 1 n).comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (hg.contMDiff.comp contMDiff_fst)).contMDiffAt

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- Structures `J` which beyond the height `T₀` of the end `q` are `J_q(t)` in the positive end
chart are `J_q(t)` at every point whose end coordinates `(s, t)` satisfy `s > T`, for
`T ≥ max T₀ 0`. -/
private theorem apply_eq_of_lt_fst_positiveEndCoord {q : Puncture} {T : ℝ} {z : ℝ × ℝ} {y : M}
    (hJe : ∀ s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y) (hT₀ : T₀ ≤ T)
    (hT : 0 ≤ T) (hz : T < (positiveEndCoord q z).1) :
    J z y = Jq q (positiveEndCoord q z).2 y := by
  have h := hJe (positiveEndCoord q z).1 (positiveEndCoord q z).2 y (hT₀.trans hz.le)
  rwa [Prod.mk.eta, positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
    (hT.trans_lt hz)] at h

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- A frame along `u` which far out on the end `q` is `Θ(t)(u) ∘ g(t)` at the points of end
coordinates `(s, t)`, for a one-periodic `g`, is so in the positive end chart. -/
private theorem apply_positiveEndChart_eq {q : Puncture} {T : ℝ}
    {Θ : AddCircle (1 : ℝ) → ∀ y : M, F →L[ℝ] TangentSpace I y} {g : ℝ → F → F}
    (hg : Periodic g 1) {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχ : ∀ z, T ≤ (positiveEndCoord q z).1 → ∀ v,
      χ z v = Θ ((positiveEndCoord q z).2 : AddCircle (1 : ℝ)) (u z) (g (positiveEndCoord q z).2 v))
    {s t : ℝ} (hs : T ≤ s) (v : F) :
    χ (positiveEndChart q (s, t)) v = Θ t (u (positiveEndChart q (s, t))) (g t v) := by
  obtain ⟨k, hk⟩ := exists_positiveEndCoord_positiveEndChart q (s, t)
  have hkt : (((t + k : ℝ)) : AddCircle (1 : ℝ)) = t := by simp
  have hgk : g (t + k) = g t := by simpa using hg.int_mul k t
  rw [hχ _ (by simpa [hk] using hs), hk]
  simp only [Prod.snd_add, hkt, hgk]

/-- **Unitary frames along a pair of pants which are unitary orbit frames on the ends.** Let
`(M, σ)` be a closed symplectic manifold and `F` a complex inner product space of the real
dimension of `M`, and let `n ≥ 4`. Let `H_q` be one-periodic Hamiltonians of class `Cⁿ⁺²` and
`x_q` one-periodic orbits of `H_q`, for the three ends `q` of the pair of pants `S`. Let `J` be
almost complex structures, compatible with `σ` along a map `u : S → M` and forming a `Cⁿ` map
`z ↦ J z (u z)` on `S`, which beyond the height `T₀` of every end are a one-periodic `Cⁿ` family
`J_q(t)` of compatible structures in the positive end chart. Suppose that along every end `u`
converges to the orbit `x_q(±t)` as `s → ∞`, at every angle `t ∈ [0, 1]` within `[0, 1]`.

Then there are a height `T ≥ T₀` and a `Cⁿ` frame `χ` along `u`, complex linear for `J`, which is
a symplectic frame with asymptotic frames along the loops of the orbits
(`TauCeti.Floer.IsPairOfPantsFrame`), and which beyond the height `T` of every end `q` is
`Θ_q(t)(u)` for a unitary frame `Θ_q` near the orbit `x_q`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`), for the end Hamiltonian `±H_q(±t)` and the
structures `J_q`. The frame `Θ_q(t)(y)` is `Cⁿ` in `(t, y)` at the points `(t, x_q(±t))` of the
orbit. These are the frames in which the index theorem for the linearized Floer operator along `u`
reads the operator. -/
theorem SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isUnitaryOrbitFrame
    (hσ : σ.IsSymplectic) (hF : finrank ℝ F = finrank ℝ E) (hn : 4 ≤ n)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry (H q)))
    (hJe : ∀ q s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y)
    (hJq : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJqω : ∀ q t y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (Jq q t y))
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (u z)
        (J z (u z)).toLinearMap.toContinuousLinearMap) thricePuncturedSphereReal)
    (hJω : ∀ z ∈ thricePuncturedSphereReal,
      (hσ.isNondegenerate.symplecticFormAt (u z)).Compatible (J z (u z)))
    (hu : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ((x q).val (q.endSign * t)))) :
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
      ∀ q s t, T ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
        Θ q t (u (positiveEndChart q (s, t))) v := by
  have hn' : (4 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.2 hn
  -- The structures `J_q` are periodic, since the positive end charts are.
  have hJqp (q : Puncture) : Periodic (Jq q) 1 := fun t ↦ funext fun y ↦ by
    rw [← hJe q T₀ (t + 1) y le_rfl, ← hJe q T₀ t y le_rfl, positiveEndChart_add_one]
  -- A unitary frame `Θ'_q` near each orbit, on a neighbourhood `W_q` of its graph.
  choose W hW hWx Θ' Ψ' hΘ' hΘs hΘW using fun q ↦
    exists_isUnitaryOrbitFrame_positiveEndHamiltonian (F := F) hσ hF hn q (hH q) (hHs q)
      (hJqp q) (hJq q) (hJqω q) (x q)
  -- Far out on every end, the points `(t, u(s, t))` lie in `W_q`, and the frames `Θ'_q(t)(u)`
  -- extend to a frame along `u`, twisted by a unitary loop `g` on the output.
  obtain ⟨T, hTW, hT⟩ := ((eventually_all.2 fun q ↦ eventually_forall_mem_of_tendsto (hu q) (hW q)
    (hWx q)).and (eventually_ge_atTop (max T₀ 0))).exists
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal :=
    (Bundle.contMDiff_proj (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)).comp_contMDiffOn
      hJ
  have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
  have hJz (q z) (hz : T < (positiveEndCoord q z).1) :=
    apply_eq_of_lt_fst_positiveEndCoord (y := u z) (hJe q) ((le_max_left _ _).trans hT) hT0 hz
  obtain ⟨χ, ρ, g, hχs, hχJ, hχf, hg, hg1, hχψ, hχg⟩ :=
    exists_isPairOfPantsFrame_eq_orbitFrame hσ hF hJ hJω hus hu hW hWx hΘs hΘW hT0 hJz hTW
  -- On the output end, twist `Θ'_∞` by the loop `g` too.
  let Θ (q : Puncture) (t : ℝ) (y : M) : F →L[ℝ] TangentSpace I y :=
    if q = .inf then Θ' q t y ∘L (g t : F →L[ℂ] F).restrictScalars ℝ else Θ' q t y
  let Ψ (q : Puncture) (t : ℝ) : F →L[ℝ] E :=
    if q = .inf then Ψ' q t ∘L (g t : F →L[ℂ] F).restrictScalars ℝ else Ψ' q t
  refine ⟨T + 1, χ, ρ, Θ, Ψ,
    (le_max_left _ _).trans (hT.trans (le_add_of_nonneg_right zero_le_one)), hχs, hχf,
    ⟨fun v z hz ↦ ((hχs.contMDiffAt (prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz)
      univ_mem)).comp z (contMDiffAt_id.prodMk contMDiffAt_const)).of_le
        ((by norm_num : (1 : WithTop ℕ∞) ≤ 4).trans hn'),
      fun z _ ↦ ⟨χ z, rfl⟩, fun z hz v ↦ (hχJ z hz v).symm⟩, fun q ↦ ?_, fun q t v ↦ ?_,
    fun q s t hs v ↦ ?_⟩
  · by_cases hq : q = .inf
    · subst hq
      simpa only [Θ, Ψ, ↓reduceIte] using
        (hΘ' .inf).comp_unitary_loop (fun v ↦ (hg v).of_le hn') hg1
    · simpa only [Θ, Ψ, hq, ↓reduceIte] using hΘ' q
  · by_cases hq : q = .inf
    · subst hq
      simp only [Θ, ↓reduceIte]
      exact contMDiffAt_orbitFrame_apply (hW .inf) (hΘs .inf) (hg v) (hWx .inf t)
    · simpa only [Θ, hq, ↓reduceIte] using
        contMDiffAt_orbitFrame_apply (hW q) (hΘs q) (contDiff_const (c := v)) (hWx q t)
  · by_cases hq : q = .inf
    · subst hq
      simp only [Θ, ↓reduceIte]
      exact apply_positiveEndChart_eq
        (g := fun t v ↦ g t v) (fun t ↦ funext fun v ↦ congr($(hg1 t) v)) hχg hs v
    · simpa only [Θ, hq, ↓reduceIte] using
        apply_positiveEndChart_eq (g := fun _ v ↦ v) (fun _ ↦ rfl) (hχψ q hq) hs v

end TauCeti
