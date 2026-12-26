/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Frame
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Frame
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic

/-!
# Ends of cylinders converging to Hamiltonian orbits, in unitary frames

Let `(M, σ)` be a symplectic manifold, let `J` be almost complex structures and `Ks ds + Kt dt` a
Hamiltonian perturbation on `M` depending on the point `(s, t)` of the plane, and let `u` be a map
of the plane with a frame `χ` along it, one-periodic in `t`. This file describes the behaviour at
one end `s → ±∞` under which the linearized Floer operator `D_u` approaches the stationary operator
of an orbit (`TauCeti.Floer.IsUnitaryOrbitEnd`): far out the data are those of a Hamiltonian `H_t`
and of structures `J'_t` which do not depend on `s`, the map converges in `C¹` to an orbit `x` of
`H`, and the frame is `Θ_t(u)` for a unitary frame `Θ` near `x`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`).
The `C¹` convergence is the convergence of `∂_s u` to `0` and of `∂_t u` to `X_{H_t}`; for a map
which solves the Floer equation far out, the second follows from the first
(`TauCeti.Floer.IsUnitaryOrbitEnd.of_floer`).

At such an end

* the frame converges to the frame `dφ_{0,t}(x(0)) ∘ Ψ_t` along the orbit, where `φ` is the flow of
  `H` (`TauCeti.Floer.IsUnitaryOrbitEnd.tendsto_frame`), and the loops of `u` converge to the orbit
  (`TauCeti.Floer.IsUnitaryOrbitEnd.tendsto_cylinderLoops`);
* the zeroth-order coefficient of `D_u` in the frame converges to `-i S_t`, uniformly in
  `t ∈ [0, 1]`, where `S_t = -Ψ_t⁻¹ Ψ'_t`
  (`TauCeti.Floer.IsUnitaryOrbitEnd.tendstoUniformlyOn_floerFrameCoeff`).

The file also defines unitary frames along a cylinder (`TauCeti.Floer.IsUnitaryCylinderFrame`). Such
a frame with two ends of this kind is a symplectic frame along the cylinder with asymptotic frames
(`TauCeti.Floer.IsUnitaryCylinderFrame.isAsymptoticCylinderFrame`).

## Main definitions

* `TauCeti.Floer.IsUnitaryCylinderFrame`: `C¹` unitary frames along a cylinder.
* `TauCeti.Floer.IsUnitaryOrbitEnd`: ends converging to an orbit, in a unitary frame.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the linearized operator and its asymptotic operators in a unitary
  trivialization).
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter TauCeti.Manifold
open scoped Topology Manifold InnerProductSpace

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}

/-! ### Unitary frames along a cylinder -/

variable (σ J u χ) in
/-- A **unitary frame along a cylinder.** For a map `u : ℝ × ℝ → M` and almost complex structures
`J z` parametrized by the points `z` of the plane, a family `χ z : F ≃ T_(u z) M` of linear
isomorphisms from a complex inner product space which is `C¹` as a family of maps into the tangent
bundle, is one-periodic in the second coordinate, and carries `i` to `J` and `Im ⟪·, ·⟫` to `σ`. -/
structure IsUnitaryCylinderFrame : Prop where
  /-- The frame is `C¹`. -/
  contMDiff : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)
  /-- The frame, and with it the map, is one-periodic in the second coordinate. -/
  add_period : ∀ z v, (⟨u (z + (0, 1)), χ (z + (0, 1)) v⟩ : TangentBundle I M) = ⟨u z, χ z v⟩
  /-- The frame carries `i` to `J`. -/
  apply_I_smul : ∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v)
  /-- The frame carries `Im ⟪·, ·⟫` to `σ`. -/
  eval₂_apply : ∀ z v w, σ.eval₂ (u z) (χ z v) (χ z w) = (⟪v, w⟫_ℂ).im

namespace IsUnitaryCylinderFrame

/-- A map which carries a unitary frame along a cylinder is `C¹`. -/
theorem contMDiff_map (hχ : IsUnitaryCylinderFrame σ J u χ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u :=
  (Bundle.contMDiff_proj (TangentSpace I : M → Type _)).comp (hχ.contMDiff 0)

/-- A map which carries a unitary frame along a cylinder is one-periodic in the second
coordinate. -/
theorem map_add_period (hχ : IsUnitaryCylinderFrame σ J u χ) (z : ℝ × ℝ) : u (z + (0, 1)) = u z :=
  congrArg TotalSpace.proj (hχ.add_period z 0)

/-- A map which carries a unitary frame along a cylinder agrees on the edges `t = 0` and
`t = 1`. -/
theorem map_zero_eq_map_one (hχ : IsUnitaryCylinderFrame σ J u χ) (s : ℝ) :
    u (s, 0) = u (s, 1) := by
  simpa using (hχ.map_add_period (s, 0)).symm

/-- A unitary frame along a cylinder is a symplectic frame for `Im ⟪·, ·⟫`. -/
theorem isSymplecticFrame [FiniteDimensional ℂ F] (hχ : IsUnitaryCylinderFrame σ J u χ) :
    IsSymplecticFrame σ (imInnerSymplecticForm F) u χ := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have h (z : ℝ × ℝ) (v w : F) :
      σ.eval₂ (u z) (χ z v) (χ z w) = imInnerSymplecticForm F v w := by
    rw [hχ.eval₂_apply, imInnerSymplecticForm_apply]
  exact SymplecticFrameSpace.isSymplecticFrame
    (f := fun z ↦ (⟨u z, χ z, h z⟩ : SymplecticFrameSpace σ (imInnerSymplecticForm F)))
    (continuous_iff_continuousAt.2 fun z ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦
      (hχ.contMDiff v).continuous.tendsto z)

end IsUnitaryCylinderFrame

/-! ### Ends converging to an orbit -/

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

variable (σ J Ks Kt u χ) in
/-- An **end of a cylinder converging to an orbit, in a unitary frame.** Along a filter `l` on `ℝ`,
such as `atTop` for the end `s → ∞` and `atBot` for the end `s → -∞`: eventually the almost complex
structures `J (s, t)` are `J' t` and the perturbation is `H_t dt`; the velocities `∂_s u` and
`∂_t u` converge in the tangent bundle, locally uniformly in `t ∈ [0, 1]`, to `0` and `X_{H_t}` over
the curve `x`; and eventually the frame is `Θ_t(u)` for a unitary frame `Θ` near the trajectory of
`x(0)`, with the family `Ψ`. -/
structure IsUnitaryOrbitEnd (l : Filter ℝ) (H : ℝ → M → ℝ)
    (J' : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)) (x : ℝ → M)
    (Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y) (Ψ : ℝ → F →L[ℝ] E) : Prop where
  /-- Far out the almost complex structures do not depend on `s`. -/
  almostComplex_eq : ∀ᶠ s in l, ∀ t, J (s, t) = J' t
  /-- The limit almost complex structures are `C¹` near the orbit. -/
  contMDiffAt_almostComplex : ∀ t ∈ Icc (0 : ℝ) 1,
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (t, x t)
  /-- Far out the perturbation has no `ds` component. -/
  perturbation_fst_eq_zero : ∀ᶠ s in l, ∀ t, Ks (s, t) = 0
  /-- Far out the `dt` component of the perturbation is the Hamiltonian `H`. -/
  perturbation_snd_eq : ∀ᶠ s in l, ∀ t, Kt (s, t) = H t
  /-- The velocities in the direction `s` converge to `0` over the orbit. -/
  tendsto_curveVelocity_fst : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto
    (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
    (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, 0⟩)
  /-- The velocities in the direction `t` converge to the Hamiltonian vector field over the
  orbit. -/
  tendsto_curveVelocity_snd : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto
    (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun t ↦ u (z.1, t)) z.2⟩ : TangentBundle I M))
    (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, σ.hamiltonianVectorField (H t) (x t)⟩)
  /-- The frame `Θ` is a unitary frame near the orbit. -/
  isUnitaryOrbitFrame : σ.IsUnitaryOrbitFrame
    (fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) H (x 0) Θ Ψ
  /-- Far out the frame along the map is `Θ_t(u)`. -/
  frame_eq : ∀ᶠ s in l, ∀ t v, χ (s, t) v = Θ t (u (s, t)) v

namespace IsUnitaryOrbitEnd

variable {l : Filter ℝ} {H : ℝ → M → ℝ}
  {J' : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}

omit [T2Space M] [BoundarylessManifold I M] in
/-- **Ends of Floer solutions.** If a map solves the Floer equation far out on the end, the
convergence of `∂_s u` to `0` over the orbit implies that of `∂_t u` to the Hamiltonian vector
field. -/
theorem of_floer {x : ℝ → M}
    (hJ : ∀ᶠ s in l, ∀ t, J (s, t) = J' t)
    (hJ' : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (t, x t))
    (hKs : ∀ᶠ s in l, ∀ t, Ks (s, t) = 0) (hKt : ∀ᶠ s in l, ∀ t, Kt (s, t) = H t)
    (hX : Continuous
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u)
    (hfl : ∀ᶠ s in l, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (s, t) (u (s, t)))
      (σ.perturbedMFDeriv Ks Kt u (s, t)).toLinearMap)
    (hus : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto
      (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, 0⟩))
    (hΘ : σ.IsUnitaryOrbitFrame (fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) H (x 0) Θ Ψ)
    (hχ : ∀ᶠ s in l, ∀ t v, χ (s, t) v = Θ t (u (s, t)) v) :
    IsUnitaryOrbitEnd σ J Ks Kt u χ l H J' x Θ Ψ where
  almostComplex_eq := hJ
  contMDiffAt_almostComplex := hJ'
  perturbation_fst_eq_zero := hKs
  perturbation_snd_eq := hKt
  tendsto_curveVelocity_fst := hus
  tendsto_curveVelocity_snd t ht := by
    refine σ.tendsto_curveVelocity_snd_of_floer (J := J') (hJ' t ht).continuousAt hX.continuousAt
      (tendsto_snd.mono_right nhdsWithin_le_nhds) (.of_forall hu) ?_ (hus t ht)
    filter_upwards [(hJ.and (hKs.and (hKt.and hfl))).prod_inl _] with ⟨s, r⟩ ⟨hJ, hKs, hKt, hfl⟩
    have h := hfl r
    rw [hJ, σ.perturbedMFDeriv_congr_perturbation (Ks' := fun _ _ ↦ 0) (Kt' := fun w ↦ H w.2) u
      (hKs r) (hKt r)] at h
    exact h
  isUnitaryOrbitFrame := hΘ
  frame_eq := hχ

section Orbit

variable {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

omit [T2Space M] [BoundarylessManifold I M] in
/-- At an end converging to an orbit the map converges to the orbit, jointly with the angle. -/
theorem tendsto_map (h : IsUnitaryOrbitEnd σ J Ks Kt u χ l H J' x.val Θ Ψ) (t : 𝕀) :
    Tendsto (fun z : ℝ × 𝕀 ↦ u (z.1, z.2)) (l ×ˢ 𝓝 t) (𝓝 (orbitLoop x t)) := by
  rw [orbitLoop_apply]
  have hval : Tendsto (Subtype.val : 𝕀 → ℝ) (𝓝 t) (𝓝[Icc 0 1] (t : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtypeVal.tendsto t, .of_forall fun s ↦ s.property⟩
  exact ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp
    ((h.tendsto_curveVelocity_fst t t.property).comp (tendsto_id.prodMap hval))

omit [T2Space M] [BoundarylessManifold I M] in
/-- At an end converging to an orbit the loops of the map converge to the loop of the orbit. -/
theorem tendsto_cylinderLoops (h : IsUnitaryOrbitEnd σ J Ks Kt u χ l H J' x.val Θ Ψ)
    (hu : Continuous u) :
    Tendsto (cylinderLoops u hu) l (𝓝 (orbitLoop x).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto hu h.tendsto_map

/-- **The asymptotic frame.** At an end converging to an orbit `x` the frame converges to the frame
`dφ_{0,t}(x(0)) ∘ Ψ_t` along the orbit, where `φ` is the flow of the Hamiltonian. -/
theorem tendsto_frame (h : IsUnitaryOrbitEnd σ J Ks Kt u χ l H J' x.val Θ Ψ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (t : 𝕀) (v : F) :
    Tendsto (fun z : ℝ × 𝕀 ↦ (⟨u (z.1, z.2), χ (z.1, z.2) v⟩ : TangentBundle I M)) (l ×ˢ 𝓝 t)
      (𝓝 ⟨orbitLoop x t, orbitLinearizedFlow hX x t (Ψ t v)⟩) := by
  have hx := timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX
    (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1 0 t
  have hu := h.tendsto_map t
  rw [orbitLoop_apply, ← hx] at hu
  have hlim := (h.isUnitaryOrbitFrame.contMDiffAt v t).continuousAt.tendsto.comp
    (((continuous_subtypeVal.tendsto t).comp (tendsto_snd (f := l))).prodMk_nhds hu)
  refine (hlim.congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [h.frame_eq.prod_inl _] with z hz
    exact congrArg (TotalSpace.mk' E (u (z.1, z.2))) (hz z.2 v).symm
  · dsimp only
    rw [h.isUnitaryOrbitFrame.apply_flow]
    have key (b : M) (w : E) (hb : b = orbitLoop x t) :
        (⟨b, w⟩ : TangentBundle I M) = ⟨orbitLoop x t, w⟩ := by
      subst hb
      rfl
    exact (key _ _ (hx.trans (orbitLoop_apply x t).symm)).trans
      (congrArg (TotalSpace.mk' E (orbitLoop x t)) (orbitLinearizedFlow_apply hX x t _).symm)

/-- **The coefficient at an end converging to an orbit.** At an end converging to an orbit, along a
filter `l` which contains the interiors of its sets, such as `atTop` and `atBot`
(`TauCeti.interior_mem_atTop`, `TauCeti.interior_mem_atBot`), the zeroth-order coefficient of the
linearized Floer operator in the frame converges, uniformly in `t ∈ [0, 1]`, to `-i S_t` with
`S_t = -Ψ_t⁻¹ Ψ'_t`, the coefficient of the stationary operator `∂s + i (∂t - S_t)` of the orbit. -/
theorem tendstoUniformlyOn_floerFrameCoeff [FiniteDimensional ℂ F]
    (h : IsUnitaryOrbitEnd σ J Ks Kt u χ l H J' x.val Θ Ψ) (hl : ∀ s ∈ l, interior s ∈ l)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) :
    TendstoUniformlyOn (fun s t ↦ σ.floerFrameCoeff cov
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) (s, t))
      (fun t ↦ -(Complex.I • trivializedCoeff Ψ (fun _ ↦ 0) t)) l (Icc 0 1) := by
  have hγ := (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1
  have hx (t : ℝ) := timeDependentFlowOf_eq_of_forall_hasMFDerivAt (hX.of_le one_le_two) hγ 0 t
  have hΘ := h.isUnitaryOrbitFrame
  have hlim := σ.tendstoUniformlyOn_floerFrameCoeff_of_tendsto_timeDependentFlowOf cov htor
    (J := fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap) (s₀ := 0) (x := x.val 0) (l := l)
    (G := H) (u := u) isCompact_Icc (fun t ht ↦ by rw [hx]; exact h.contMDiffAt_almostComplex t ht)
    hX (fun t _ ↦ mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 t)
    (hΘ.contDiff.of_le (by norm_num)) hΘ.isInvertible (fun v t _ ↦ hΘ.contMDiffAt v t)
    hΘ.apply_flow (fun t _ ↦ hΘ.apply_I_smul t) (.of_forall fun s t _ ↦ hu (s, t))
    (fun t ht ↦ by rw [hx]; exact h.tendsto_curveVelocity_fst t ht)
    (fun t ht ↦ by rw [hx]; exact h.tendsto_curveVelocity_snd t ht)
  refine hlim.congr ?_
  filter_upwards [h.almostComplex_eq, h.perturbation_fst_eq_zero, h.perturbation_snd_eq,
    hl _ h.frame_eq] with s hJ hKs hKt hχ t _
  refine (σ.floerFrameCoeff_congr cov _ _ _ u ?_ (hKs t) (hKt t) ?_).symm
  · funext y
    rw [hJ]
  · filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds hχ] with w hw
    exact ContinuousLinearMap.ext (interior_subset hw w.2)

end Orbit

end IsUnitaryOrbitEnd

/-! ### Frames along a cylinder between two orbits -/

/-- **A unitary frame along a cylinder between two orbits has asymptotic frames.** If a unitary
frame along a cylinder converges at the end `s → -∞` to the orbit `x₀` and at the end `s → ∞` to the
orbit `x₁`, it is a symplectic frame along the cylinder with asymptotic frames along the loops of
the orbits, for all frames `ρ₀`, `ρ₁` which are `dφ_{0,t}(x(0)) ∘ Ψ_t` at the respective orbit. -/
theorem IsUnitaryCylinderFrame.isAsymptoticCylinderFrame [FiniteDimensional ℂ F]
    (hχ : IsUnitaryCylinderFrame σ J u χ) {H₀ H₁ : ℝ → M → ℝ}
    {J₀ J₁ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    {Θ₀ Θ₁ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ₀ Ψ₁ : ℝ → F →L[ℝ] E}
    {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
    {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
    (h₀ : IsUnitaryOrbitEnd σ J Ks Kt u χ atBot H₀ J₀ x₀.val Θ₀ Ψ₀)
    (h₁ : IsUnitaryOrbitEnd σ J Ks Kt u χ atTop H₁ J₁ x₁.val Θ₁ Ψ₁)
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H₀ p.1) p.2⟩ : TangentBundle I M)))
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H₁ p.1) p.2⟩ : TangentBundle I M)))
    {ρ₀ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x₀ t)}
    {ρ₁ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x₁ t)}
    (hρ₀ : IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop x₀) ρ₀)
    (hρ₁ : IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop x₁) ρ₁)
    (hρΨ₀ : ∀ t v, ρ₀ t v = orbitLinearizedFlow hX₀ x₀ t (Ψ₀ t v))
    (hρΨ₁ : ∀ t v, ρ₁ t v = orbitLinearizedFlow hX₁ x₁ t (Ψ₁ t v)) :
    IsAsymptoticCylinderFrame σ (imInnerSymplecticForm F) u (orbitLoop x₀) (orbitLoop x₁) χ
      ρ₀ ρ₁ where
  isSymplecticFrame := hχ.isSymplecticFrame
  apply_zero_eq_apply_one s v := (hχ.add_period (s, 0) v).symm.trans <|
    congrArg (fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) (by simp)
  isSymplecticFrame_atBot := hρ₀
  isSymplecticFrame_atTop := hρ₁
  tendsto_atBot t v := by
    rw [hρΨ₀]
    exact h₀.tendsto_frame hX₀ t v
  tendsto_atTop t v := by
    rw [hρΨ₁]
    exact h₁.tendsto_frame hX₁ t v

end TauCeti.Floer
