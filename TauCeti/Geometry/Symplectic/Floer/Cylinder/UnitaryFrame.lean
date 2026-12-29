/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cylinder.End
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Existence
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame.Cylinder
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Unitary frames along a cylinder which are unitary orbit frames on the ends

Let `(M, σ)` be a symplectic manifold and `u` a map of the cylinder `ℝ × S¹` into `M`, such as a
solution of the Floer equation, which converges as `s → -∞` and as `s → ∞` to one-periodic orbits
`x₀` and `x₁` of Hamiltonians `H₀` and `H₁`. Let `J` be compatible almost complex structures on
`(ℝ × S¹) × M` which far out on the ends are families `J₀(t)` and `J₁(t)`. The linearized Floer
operator along `u` becomes an operator on functions with values in a fixed complex inner product
space `F` in a unitary frame `χ z : F ≃ T_(u z) M`
(`TauCeti.Floer.IsUnitaryCylinderFrame`), and its behaviour on the ends is known if there
`χ(s, t) = Θ_t(u(s, t))` for a unitary frame `Θ` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). This file proves that such a frame exists. The orbits
need be neither contractible nor nondegenerate, and `u` need not solve an equation.

## The construction

* The bundle `u^* TM`, with the complex structures `J`, is a complex vector bundle over the
  cylinder. It is trivial, so there is a unitary frame along all of `u`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_unitary_frame_cylinder`).
* Near each orbit there is a unitary frame `Θ`, defined on a neighbourhood of the graph of the orbit
  in `S¹ × M` (`TauCeti.SmoothTwoForm.IsSymplectic.exists_isUnitaryOrbitFrame`). The points
  `(t, u(s, t))` lie in this neighbourhood far out on the end, uniformly in the angle `t`, so that
  `Θ_t(u(s, t))` is a unitary frame along the end.
* The global frame is changed on each end to `Θ_t(u(s, t)) ∘ g(t)`, for a loop `g` of unitary
  automorphisms of `F`
  (`TauCeti.SmoothTwoForm.exists_contMDiff_unitary_frame_cylinder_eq_comp_loop`), and `Θ_t ∘ g(t)`
  is another unitary frame near the orbit
  (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.comp_unitary_loop`).

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_isUnitaryCylinderFrame_isUnitaryOrbitFrame`: a unitary
  frame along a cylinder converging to periodic orbits which far out on both ends is a unitary frame
  near the orbit.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (trivializations along cylinders).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Appendix C, on unitary trivializations along surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti.Floer TauCeti.Manifold
open scoped ContDiff Manifold Topology

-- The real inner product `Re ⟪·, ·⟫` of the model fibre.
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {σ : SmoothTwoForm I M} {n : ℕ∞}

/-! ### The ends -/

section End

variable {f : ℝ × AddCircle (1 : ℝ) → M} {ε T : ℝ}

omit [FiniteDimensional ℂ F] in
/-- **The frame on an end read from a frame near the orbit.** Let `Θ` be a family of maps
`F → T_y M` over an open subset `W` of `S¹ × M` which is `Cⁿ` and unitary for `J'`. If
`(t, f(s, t)) ∈ W` and `J (s, t) = J' t` where `ε s > T`, the maps `Θ_t(f(s, t))` are there a `Cⁿ`
unitary frame along `f`. -/
private theorem exists_unitary_frame_eq_orbitFrame (hF : finrank ℝ F = finrank ℝ E)
    [FiniteDimensional ℝ F]
    {J : ℝ × AddCircle (1 : ℝ) → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    {J' : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    (hJJ' : ∀ s, T < ε * s → ∀ t : ℝ, J (s, t) = J' t)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n f) {W : Set (AddCircle (1 : ℝ) × M)}
    (hfW : ∀ y : ℝ × AddCircle (1 : ℝ), T < ε * y.1 → (y.2, f y) ∈ W)
    {Θ : AddCircle (1 : ℝ) → ∀ y, F →L[ℝ] TangentSpace I y}
    (hΘ : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I.tangent n
      (fun q : (AddCircle (1 : ℝ) × M) × F ↦ (⟨q.1.2, Θ q.1.1 q.1.2 q.2⟩ : TangentBundle I M))
      (W ×ˢ univ))
    (hΘW : ∀ (t : ℝ) y, ((t : AddCircle (1 : ℝ)), y) ∈ W → (Θ t y).IsInvertible ∧
      (∀ v, Θ t y (Complex.I • v) = J' t y (Θ t y v)) ∧
      ∀ v w, σ.eval₂ y (Θ t y v) (Θ t y w) = (inner ℂ v w).im) :
    ∃ ψ : ∀ y, F ≃L[ℝ] TangentSpace I (f y),
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × AddCircle (1 : ℝ)) × F ↦ (⟨f q.1, ψ q.1 q.2⟩ : TangentBundle I M))
        ({y | T < ε * y.1} ×ˢ univ) ∧
      (∀ y : ℝ × AddCircle (1 : ℝ), T < ε * y.1 → ∀ v,
        ψ y (Complex.I • v) = J y (f y) (ψ y v)) ∧
      (∀ y : ℝ × AddCircle (1 : ℝ), T < ε * y.1 → ∀ v w,
        σ.eval₂ (f y) (ψ y v) (ψ y w) = (inner ℂ v w).im) ∧
      ∀ y : ℝ × AddCircle (1 : ℝ), T < ε * y.1 → ∀ v, ψ y v = Θ y.2 (f y) v := by
  classical
  let ψ (y : ℝ × AddCircle (1 : ℝ)) : F ≃L[ℝ] TangentSpace I (f y) :=
    if h : (Θ y.2 (f y)).IsInvertible then h.toContinuousLinearEquiv
    else (ContinuousLinearEquiv.ofFinrankEq hF : F ≃L[ℝ] E)
  have hψ (y : ℝ × AddCircle (1 : ℝ)) (hy : T < ε * y.1) (v : F) : ψ y v = Θ y.2 (f y) v := by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective y.2
    have hi : (Θ y.2 (f y)).IsInvertible := ht ▸ (hΘW t _ (ht ▸ hfW y hy)).1
    simp only [ψ, hi, ↓reduceDIte, ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply]
  refine ⟨ψ, ?_, fun ⟨s, θ⟩ hy v ↦ ?_, fun ⟨s, θ⟩ hy v w ↦ ?_, hψ⟩
  rotate_left
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hψ _ hy, hψ _ hy, hJJ' s hy t]
    exact (hΘW t _ (hfW _ hy)).2.1 v
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hψ _ hy, hψ _ hy]
    exact (hΘW t _ (hfW _ hy)).2.2 v w
  have hc : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F)) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) n
      (fun q : (ℝ × AddCircle (1 : ℝ)) × F ↦ ((q.1.2, f q.1), q.2)) :=
    ((contMDiff_snd.comp contMDiff_fst).prodMk (hf.comp contMDiff_fst)).prodMk contMDiff_snd
  refine (hΘ.comp (hc.contMDiffOn (s := {y | T < ε * y.1} ×ˢ univ))
    fun q hq ↦ ⟨hfW q.1 hq.1, mem_univ _⟩).congr fun q hq ↦ ?_
  simp only [comp_apply, hψ q.1 hq.1]

omit [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- **Uniform convergence along an end.** If `f(s, t)` converges to a one-periodic curve `x` as
`s` runs along `l`, at every angle `t ∈ [0, 1]` within `[0, 1]`, then eventually `(t, f(s, t))` lies
in any given neighbourhood of the graph of `x` in `S¹ × M`, for all angles `t`. -/
private theorem eventually_forall_mem_of_tendsto {l : Filter ℝ} {x : ℝ → M} (hx : Periodic x 1)
    (hfx : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ f (z.1, z.2)) (l ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 (x t))) {W : Set (AddCircle (1 : ℝ) × M)} (hW : IsOpen W)
    (hxW : ∀ t : ℝ, ((t : AddCircle (1 : ℝ)), x t) ∈ W) :
    ∀ᶠ s in l, ∀ θ, (θ, f (s, θ)) ∈ W := by
  have hev := eventually_forall_of_periodic_of_forall_eventually_prod_nhds (l := l) one_pos
    (p := fun z : ℝ × ℝ ↦ ((z.2 : AddCircle (1 : ℝ)), f (z.1, z.2)) ∈ W)
    (fun s t ↦ by simp only [AddCircle.coe_add_period]) fun t _ ↦
      (((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
        (tendsto_prod_nhds_of_periodic_of_tendsto_nhdsWithin_Icc one_pos
          (fun s t ↦ by simp only [AddCircle.coe_add_period]) hx hfx t)).eventually
            (hW.mem_nhds (hxW t))
  filter_upwards [hev] with s hs θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact hs t

variable [T2Space M] [I.Boundaryless]

/-- **Making a unitary frame an orbit frame on one end.** Let `φ` be a `Cⁿ` unitary frame along a
map `f` of the cylinder which, on the end `s → ∞` (for `ε = 1`) or `s → -∞` (for `ε = -1`),
converges to a one-periodic orbit `x` of `H`. It can be changed on this end, where `ε s > T`, to a
`Cⁿ` unitary frame `χ` which far out is `Θ_t(f(s, t))` for a unitary frame `Θ` near the orbit. -/
private theorem exists_unitary_frame_eq_orbitFrame_end (hσ : σ.IsSymplectic) (hn : 4 ≤ n)
    (hF : finrank ℝ F = finrank ℝ E) (hε : ε * ε = 1) {l : Filter ℝ} [l.NeBot]
    (hl : l = comap (ε * ·) atTop) {H : ℝ → M → ℝ} (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry H))
    {J : ℝ × AddCircle (1 : ℝ) → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    {J' : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    (hJω : ∀ z y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (J z y))
    (hJ' : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J' p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJJ' : ∀ᶠ s in l, ∀ t : ℝ, J (s, t) = J' t)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n f) {x : ℝ → M} (hxp : Periodic x 1)
    (hx : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I x t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (H t) (x t))))
    (hfx : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ f (z.1, z.2)) (l ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 (x t))) {φ : ∀ y, F ≃L[ℝ] TangentSpace I (f y)}
    (hφ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F)) I.tangent n
      (fun q : (ℝ × AddCircle (1 : ℝ)) × F ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)))
    (hφJ : ∀ y v, φ y (Complex.I • v) = J y (f y) (φ y v))
    (hφσ : ∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im) (T : ℝ) :
    ∃ (χ : ∀ y, F ≃L[ℝ] TangentSpace I (f y)) (Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y)
      (Ψ : ℝ → F →L[ℝ] E),
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × AddCircle (1 : ℝ)) × F ↦ (⟨f q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, χ y (Complex.I • v) = J y (f y) (χ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (χ y v) (χ y w) = (inner ℂ v w).im) ∧
      (∀ y, ε * y.1 ≤ T → χ y = φ y) ∧
      σ.IsUnitaryOrbitFrame (fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) H (x 0) Θ Ψ ∧
      ∀ᶠ s in l, ∀ (t : ℝ) v, χ (s, t) v = Θ t (f (s, t)) v := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  -- The structures `J'` are compatible and periodic, since they are values of `J`.
  obtain ⟨s₀, hs₀⟩ := hJJ'.exists
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      (hHs.of_le (by rw [one_add_one_eq_two]; exact le_add_self))
  have hflow := timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hx 0
  -- A unitary frame `Θ` near the orbit, on a neighbourhood `W` of its graph.
  obtain ⟨W, hW, hxW, Θ, Ψ, hΘ, hΘs, hΘW⟩ := hσ.exists_isUnitaryOrbitFrame (F := F) hn hH hHs
    (fun t ↦ by rw [← hs₀, ← hs₀, AddCircle.coe_add_period]) hJ'
    (fun t y ↦ hs₀ t ▸ hJω _ y) hF (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hx 0 1)
    ((hflow 1).trans (by simpa using hxp 0))
  -- Beyond some height `T' ≥ T` it gives a unitary frame `ψ` along `f`.
  obtain ⟨T', hTT', hT'⟩ : ∃ T', T ≤ T' ∧ ∀ s, T' ≤ ε * s →
      (∀ t : ℝ, J (s, t) = J' t) ∧ ∀ θ, (θ, f (s, θ)) ∈ W := by
    have hev := hJJ'.and (eventually_forall_mem_of_tendsto hxp hfx hW fun t ↦ hflow t ▸ hxW t)
    rw [hl, eventually_comap] at hev
    obtain ⟨T', hT'⟩ := eventually_atTop.1 hev
    exact ⟨max T T', le_max_left _ _, fun s hs ↦ hT' _ ((le_max_right _ _).trans hs) s rfl⟩
  obtain ⟨ψ, hψ, hψJ, hψσ, hψΘ⟩ := exists_unitary_frame_eq_orbitFrame hF
    (fun s hs ↦ (hT' s (le_of_lt hs)).1) hf (fun y hy ↦ (hT' y.1 (le_of_lt hy)).2 y.2) hΘs hΘW
  -- Change `φ` to `ψ` twisted by a loop `g`, and twist `Θ` by the same loop.
  obtain ⟨χ, g, hχ, hχJ, hχσ, hg, hχφ, hχψ⟩ :=
    SmoothTwoForm.exists_contMDiff_unitary_frame_cylinder_eq_comp_loop (K := fun y ↦ J y (f y)) hε
      (lt_add_one T') hφ hφJ hφσ hψ hψJ hψσ
  refine ⟨χ, fun t y ↦ Θ t y ∘L (g t : F →L[ℂ] F).restrictScalars ℝ,
    fun t ↦ Ψ t ∘L (g t : F →L[ℂ] F).restrictScalars ℝ, hχ, hχJ, hχσ,
    fun y hy ↦ hχφ y (hy.trans hTT'), hΘ.comp_unitary_loop (g := fun t ↦ g t) (fun v ↦ ?_)
      fun t ↦ by simp only [AddCircle.coe_add_period], ?_⟩
  · exact (((hg v).comp (AddCircle.contMDiff_coe 1 n)).contDiff).of_le (WithTop.coe_le_coe.2 hn)
  · rw [hl]
    filter_upwards [tendsto_comap.eventually_ge_atTop (T' + 1)] with s hs t v
    rw [hχψ _ hs, hψΘ _ ((lt_add_one T').trans_le hs)]
    rfl

end End

/-! ### Frames along the whole cylinder -/

omit [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- A map of the cylinder `ℝ × S¹` is `Cⁿ` if the one-periodic map of the plane it is read off
from is. -/
private theorem contMDiff_of_comp_coe {f : ℝ × AddCircle (1 : ℝ) → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n fun z : ℝ × ℝ ↦ f (z.1, z.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n f :=
  (AddCircle.contMDiff_of_comp_prodMap_coe (f := f ∘ Prod.swap)
    (hf.comp (contMDiff_snd.prodMk_space contMDiff_fst))).comp (contMDiff_snd.prodMk contMDiff_fst)

namespace SmoothTwoForm.IsSymplectic

variable [T2Space M] [I.Boundaryless] {H₀ H₁ : ℝ → M → ℝ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {J₀ J₁ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {u : ℝ × ℝ → M} {x₀ : periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}

/-- **Unitary frames along a cylinder which are unitary orbit frames on the ends.** Let `(M, σ)` be
a symplectic manifold, `F` a complex inner product space of the real dimension of `M`, and
`4 ≤ n ≤ ∞`. Let `H₀`, `H₁` be one-periodic Hamiltonians of class `Cⁿ⁺²`, and `x₀`, `x₁`
one-periodic orbits of them. Let `u` be a `Cⁿ` map of the plane into `M`, one-periodic in `t`, which
converges to `x₀` as `s → -∞` and to `x₁` as `s → ∞`, at every angle `t ∈ [0, 1]` within `[0, 1]`.
Let `J z` be almost complex structures on `M` compatible with `σ`, one-periodic in `t` and `Cⁿ` near
the graph of `u`, which far out on the ends are `Cⁿ` families `J₀(t)` and `J₁(t)`.

Then there are a `Cⁿ` unitary frame `χ` along `u`, one-periodic in `t`
(`TauCeti.Floer.IsUnitaryCylinderFrame`), and unitary frames `Θ₀`, `Θ₁` near the orbits
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`) such that far out on the ends `χ(s, t)` is
`Θ₀_t(u(s, t))` and `Θ₁_t(u(s, t))`. The orbits need be neither contractible nor nondegenerate, and
`u` need not solve an equation. -/
theorem exists_isUnitaryCylinderFrame_isUnitaryOrbitFrame (hσ : σ.IsSymplectic) (hn : 4 ≤ n)
    (hF : finrank ℝ F = finrank ℝ E) (hH₀ : Periodic H₀ 1) (hH₁ : Periodic H₁ 1)
    (hH₀s : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry H₀))
    (hH₁s : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry H₁))
    (hJω : ∀ z y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (J z y))
    (hJp : ∀ z, J (z + (0, 1)) = J z)
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J₀ p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJ₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJJ₀ : ∀ᶠ s in atBot, ∀ t, J (s, t) = J₀ t) (hJJ₁ : ∀ᶠ s in atTop, ∀ t, J (s, t) = J₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u) (hup : ∀ z, u (z + (0, 1)) = u z)
    (hux₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto u (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x₀.val t)))
    (hux₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto u (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x₁.val t))) :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)) (Θ₀ Θ₁ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y)
      (Ψ₀ Ψ₁ : ℝ → F →L[ℝ] E),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      IsUnitaryCylinderFrame σ J u χ ∧
      (σ.IsUnitaryOrbitFrame (fun t y ↦ (J₀ t y).toLinearMap.toContinuousLinearMap) H₀ (x₀.val 0)
          Θ₀ Ψ₀ ∧ ∀ᶠ s in atBot, ∀ t v, χ (s, t) v = Θ₀ t (u (s, t)) v) ∧
      σ.IsUnitaryOrbitFrame (fun t y ↦ (J₁ t y).toLinearMap.toContinuousLinearMap) H₁ (x₁.val 0)
          Θ₁ Ψ₁ ∧ ∀ᶠ s in atTop, ∀ t v, χ (s, t) v = Θ₁ t (u (s, t)) v := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ F) := ⟨hF.symm.trans (finrank_real_of_complex F)⟩
  -- Read `u` and `J` on the cylinder.
  obtain ⟨f, rfl⟩ : ∃ f : ℝ × AddCircle (1 : ℝ) → M, u = fun z ↦ f (z.1, z.2) :=
    ⟨fun y ↦ Periodic.lift (f := fun t ↦ u (y.1, t)) (c := 1)
      (fun t ↦ by simpa using hup (y.1, t)) y.2, rfl⟩
  obtain ⟨J, rfl⟩ : ∃ J' : ℝ × AddCircle (1 : ℝ) → ∀ y : M,
      AlmostComplexStructure (TangentSpace I y), J = fun z ↦ J' (z.1, z.2) :=
    ⟨fun y ↦ Periodic.lift (f := fun t ↦ J (y.1, t)) (c := 1)
      (fun t ↦ by simpa using hJp (y.1, t)) y.2, rfl⟩
  have hJω' (y : ℝ × AddCircle (1 : ℝ)) (q : M) :
      (hσ.isNondegenerate.symplecticFormAt q).Compatible (J y q) := by
    obtain ⟨s, θ⟩ := y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact hJω (s, t) q
  have hf := contMDiff_of_comp_coe hu
  have hJf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        (f y) (J y (f y)).toLinearMap.toContinuousLinearMap :=
    contMDiff_of_comp_coe fun z ↦ (hJ z).comp z (contMDiffAt_id.prodMk hu.contMDiffAt)
  -- A global frame, changed first on the end `s → ∞` and then on the end `s → -∞`.
  obtain ⟨φ, hφ, hφJ, hφσ⟩ := hσ.isNondegenerate.exists_contMDiff_unitary_frame_cylinder (G := F)
    (K := fun y ↦ J y (f y)) (fun y ↦ hJω' y (f y)) hJf
  have hx₀ := mem_periodicSolutions.1 x₀.property
  have hx₁ := mem_periodicSolutions.1 x₁.property
  obtain ⟨χ₁, Θ₁, Ψ₁, hχ₁, hχ₁J, hχ₁σ, -, hΘ₁, hχΘ₁⟩ :=
    exists_unitary_frame_eq_orbitFrame_end hσ hn hF (ε := 1) (one_mul 1) (l := atTop)
      (by simp only [one_mul]; exact comap_id.symm) hH₁ hH₁s hJω' hJ₁ hJJ₁ hf hx₁.2 hx₁.1 hux₁ hφ
      hφJ hφσ 0
  obtain ⟨χ, Θ₀, Ψ₀, hχ, hχJ, hχσ, hχχ₁, hΘ₀, hχΘ₀⟩ :=
    exists_unitary_frame_eq_orbitFrame_end hσ hn hF (ε := -1) (by norm_num) (l := atBot)
      (by simp only [neg_one_mul]; exact comap_neg_atTop.symm) hH₀ hH₀s hJω' hJ₀ hJJ₀ hf hx₀.2
      hx₀.1 hux₀ hχ₁ hχ₁J hχ₁σ 0
  have hc : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F)) n
      (fun q : (ℝ × ℝ) × F ↦ ((q.1.1, (q.1.2 : AddCircle (1 : ℝ))), q.2)) :=
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      ((AddCircle.contMDiff_coe 1 n).comp (contDiff_snd.contMDiff.comp contMDiff_fst))).prodMk
        contMDiff_snd
  have hχs := hχ.comp hc
  refine ⟨fun z ↦ χ (z.1, z.2), Θ₀, Θ₁, Ψ₀, Ψ₁, hχs,
    ⟨fun v ↦ (hχs.comp (contMDiff_id.prodMk contMDiff_const)).of_le ?_, fun z v ↦ ?_,
      fun z v ↦ (hχJ _ v).symm, fun z ↦ hχσ _⟩, ⟨hΘ₀, hχΘ₀⟩, hΘ₁, ?_⟩
  · exact (by norm_num : (1 : WithTop ℕ∞) ≤ 4).trans (WithTop.coe_le_coe.2 hn)
  · have h : ((z + (0, 1)).1, ((z + (0, 1)).2 : AddCircle (1 : ℝ))) = (z.1, (z.2 : AddCircle _)) :=
      by simp
    exact congrArg (fun y ↦ (⟨f y, χ y v⟩ : TangentBundle I M)) h
  · filter_upwards [hχΘ₁, eventually_ge_atTop 0] with s hs hs0 t v
    rw [hχχ₁ _ (by simpa using hs0)]
    exact hs t v

end SmoothTwoForm.IsSymplectic

end TauCeti
