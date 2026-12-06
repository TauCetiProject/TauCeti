/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Intersection
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.VerticalFlow
public import TauCeti.Geometry.Symplectic.Floer.StripAction.FirstVariation
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Geometry.Symplectic.Floer.StripAction.Asymptotic

/-!
# Hamiltonian chords of a function on the base from the zero section to itself

Let `M` be a manifold without boundary modelled on a finite-dimensional space, with cotangent
bundle `π : T*M → M`, Liouville form `λ` and canonical symplectic form `ω = -dλ`, and let `g` be a
`C²` function on `M`. The zero section `0_M`, taken twice, with the Hamiltonian `H = g ∘ π` is the
Hamiltonian model of the Floer complex of `0_M` and the graph of `-dg`. With the convention
`ι_{X_H} ω = dH` the Hamiltonian flow of `g ∘ π` translates each fibre,
`φ_t(x, p) = (x, p - t dg_x)` (`TauCeti.CotangentBundle.flowOf_hamiltonianVectorField_comp_proj`),
so the time-one map carries the zero section onto the graph of `d(-g)`
(`TauCeti.CotangentBundle.flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection`). For
`g = ε f` with `f` a Morse function this is the exact-graph model in which the Floer complex of the
zero section is compared with the Morse complex of `f`. This file determines the generators of
that complex, their actions, and the energy of the strips between them.

* **Chords.** Let `γ` be a Hamiltonian chord of `g ∘ π` from `0_x` to `0_y`, that is
  `γ'(t) = X_{g ∘ π}(γ(t))` for `t ∈ [0, 1]`. By uniqueness of integral curves it agrees on
  `[0, 1]` with the integral curve `t ↦ (x, -t dg_x)`, whose end `(x, -dg_x)` lies on the zero
  section exactly when `dg_x = 0`. So `x` is a critical point of `g`, `y = x`, and `γ` is constant
  at `0_x` on `[0, 1]`
  (`TauCeti.CotangentBundle.mem_criticalPoints_and_eqOn_of_forall_hasMFDerivAt`).
  Conversely, the constant path at the zero covector over a critical point is a chord
  (`TauCeti.CotangentBundle.hasMFDerivAt_const_zeroSection_of_mem_criticalPoints`).
* **Actions.** Take the primitive `-λ` of `ω` and the primitive `0` of `-λ` along the zero section,
  as in the convention of `TauCeti.lagrangianPathAction`. Then the chord over the critical point `x`
  has action `-g(x)`
  (`TauCeti.CotangentBundle.lagrangianPathAction_eq_neg_of_forall_hasMFDerivAt`): `λ` integrates to
  `0` along a constant path, and `H` takes the value `g(x)` along it. So the action filtration of
  the chords is the filtration of the critical points by the values of `-g`.
* **Critical points of the action.** The critical points of the action are the Hamiltonian chords
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianPathActionCritical_iff`). Hence a `C²` path
  from the zero section to itself is critical exactly when it is constant on `[0, 1]` at the zero
  covector over a critical point of `g`
  (`TauCeti.CotangentBundle.isLagrangianPathActionCritical_zeroSection_iff`).
* **Energy.** A Floer strip of `g ∘ π` with boundary on the zero section, converging in `C¹` at its
  ends to chords over `p` and `q`, has energy `g(q) - g(p)`
  (`TauCeti.CotangentBundle.lintegral_floerEnergyDensity_eq_sub_of_forall_hasMFDerivAt`), and
  `g(p) < g(q)` when `p ≠ q`
  (`TauCeti.CotangentBundle.apply_lt_apply_of_ne_of_forall_hasMFDerivAt`).
* **Nondegeneracy.** A chord is nondegenerate when the time-one map carries the tangent space of the
  zero section at its start to a complement of the tangent space of the zero section at its end.
  Since the time-one image of `0_M` is the graph of `d(-g)`, the chord over `x` is nondegenerate
  exactly when `x` is a nondegenerate critical point of `g`
  (`TauCeti.CotangentBundle.isCompl_range_mfderiv_flowOf_one_comp_zeroSection_iff`), and all chords
  are nondegenerate exactly when `g` is a Morse function
  (`TauCeti.CotangentBundle.isMorse_iff_forall_mem_criticalPoints_isCompl_range_mfderiv_flowOf`).

These are the chord counterparts of the intersection statements of
`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Intersection` for the zero section and the graph of
`dg`.

## Main results

In the namespace `TauCeti.CotangentBundle`:

* `mem_criticalPoints_and_eqOn_of_forall_hasMFDerivAt`: a chord of `g ∘ π` from the zero section
  to itself is constant on `[0, 1]` at the zero covector over a critical point of `g`.
* `hasMFDerivAt_const_zeroSection_of_mem_criticalPoints`: the constant path at the zero covector
  over a critical point is a chord.
* `lagrangianPathAction_eq_neg_of_forall_hasMFDerivAt`: the chord over `x` has action `-g(x)`.
* `lintegral_floerEnergyDensity_eq_sub_of_forall_hasMFDerivAt`: a Floer strip from the chord over
  `p` to the chord over `q` has energy `g(q) - g(p)`.
* `apply_lt_apply_of_ne_of_forall_hasMFDerivAt`: such a strip with `p ≠ q` has `g(p) < g(q)`.
* `isLagrangianPathActionCritical_zeroSection_iff`: the critical points of the action of paths
  from the zero section to itself are the constant paths at the zero covectors over critical
  points.
* `isCompl_range_mfderiv_flowOf_one_comp_zeroSection_iff`: the chord over `x` is nondegenerate
  exactly when `x` is a nondegenerate critical point.
* `isMorse_iff_forall_mem_criticalPoints_isCompl_range_mfderiv_flowOf`: all chords are
  nondegenerate exactly when `g` is Morse.

## References

* D. Auroux, *A beginner's introduction to Fukaya categories*, arXiv:1301.7056, §1.2 and
  Proposition 1.13 (the Floer complex of a Lagrangian and its image under the time-one map of a
  small Morse function, generated by the critical points).
* A. Floer, *Witten's complex and infinite-dimensional Morse theory*, J. Differential Geom. **30**
  (1989), 207–221 (the Floer complex of the zero section and the graph of `df` in a cotangent
  bundle is the Morse complex of `f`).
-/

public section

noncomputable section

open Bundle Set Function Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {g : M → ℝ} {x y : M}

/-- **The Hamiltonian vector field of `g ∘ π` vanishes over critical points of `g`.** At every
covector over a critical point `x` of a function `g` differentiable at `x`, the Hamiltonian vector
field of `g ∘ π` for the canonical symplectic form of `T*M` is zero. -/
theorem hamiltonianVectorField_comp_proj_eq_zero_of_mem_criticalPoints
    (z : CotangentBundle I M) (hg : MDifferentiableAt I 𝓘(ℝ) g z.proj)
    (hz : z.proj ∈ criticalPoints I g) :
    (symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) z = 0 := by
  rw [hamiltonianVectorField_comp_proj z hg, mem_criticalPoints.1 hz, neg_zero]
  exact Prod.mk_zero_zero

/-- **The constant path at a zero covector over a critical point is a chord.** For a critical
point `x` of a function `g` differentiable at `x`, the constant path at the zero covector `0_x` is
an integral curve of the Hamiltonian vector field of `g ∘ π`; in particular it is a Hamiltonian
chord of `g ∘ π` from the zero section to itself. -/
theorem hasMFDerivAt_const_zeroSection_of_mem_criticalPoints
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (hx : x ∈ criticalPoints I g) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun _ : ℝ ↦ zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((symplecticForm I M).hamiltonianVectorField
        (g ∘ TotalSpace.proj) (zeroSection (E →L[ℝ] ℝ) _ x))) := by
  rw [hamiltonianVectorField_comp_proj_eq_zero_of_mem_criticalPoints _ hg hx,
    ContinuousLinearMap.smulRight_zero]
  exact hasMFDerivAt_const _ _

variable [T2Space M]

/-- **Chords from the zero section to itself sit over critical points.** Let `g` be a `C²`
function on `M`. If a path `γ` in `T*M` from the zero covector `0_x` to the zero covector `0_y`
is a Hamiltonian chord of `g ∘ π`, that is `γ'(t) = X_{g ∘ π}(γ(t))` for `t ∈ [0, 1]`, then `x` is
a critical point of `g`, `y = x`, and `γ` is constant at `0_x` on `[0, 1]`. -/
theorem mem_criticalPoints_and_eqOn_of_forall_hasMFDerivAt (hg : ContMDiff I 𝓘(ℝ) 2 g)
    {γ : ℝ → CotangentBundle I M}
    (h₀ : γ 0 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
    (h₁ : γ 1 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) y)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) (γ t)))) :
    x ∈ criticalPoints I g ∧ y = x ∧
      EqOn γ (fun _ ↦ zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
        (Icc 0 1) := by
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hgπ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) 2 (g ∘ TotalSpace.proj) :=
    hg.comp (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
  -- The explicit integral curve `t ↦ (x, -t dg_x)` through `0_x`.
  let c : ℝ → CotangentBundle I M := fun t ↦ ⟨x, 0 - t • mvfderiv I g x⟩
  have hc := isMIntegralCurve_hamiltonianVectorField_comp_proj
    ((hg x).mdifferentiableAt (by simp)) (0 : TangentSpace I x →L[ℝ] ℝ)
  have hγc : EqOn γ c (Icc 0 1) :=
    IsMIntegralCurveOn.eqOn_of_isPreconnected
      (fun t ht ↦ (hγ t ht).hasMFDerivWithinAt) ((hc.isMIntegralCurveOn _))
      isPreconnected_Icc (left_mem_Icc.2 zero_le_one)
      (fun t _ ↦ (hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp)
        (by rw [one_add_one_eq_two]; exact hgπ)) (γ t))
      (by rw [h₀]; simp [c, zeroSection])
  -- The end `(x, -dg_x)` of the explicit curve lies on the zero section only if `dg_x = 0`.
  have hend : c 1 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) y :=
    (hγc (right_mem_Icc.2 zero_le_one)).symm.trans h₁
  have hyx : y = x := (congrArg TotalSpace.proj hend).symm
  subst hyx
  have hdg : mvfderiv I g y = 0 := by
    have := (TotalSpace.mk_inj (F := E →L[ℝ] ℝ)).1 hend
    simpa [c] using this
  refine ⟨mem_criticalPoints.2 hdg, rfl, fun t ht ↦ (hγc ht).trans ?_⟩
  simp [c, zeroSection, hdg]

/-- **The action of a chord from the zero section to itself.** Let `g` be a `C²` function on `M`.
A Hamiltonian chord `γ` of `g ∘ π` from the zero covector `0_x` to the zero covector `0_y` has
action `-g(x)`, for the primitive `-λ` of the canonical symplectic form and the primitive `0` of
`-λ` along the zero section. -/
theorem lagrangianPathAction_eq_neg_of_forall_hasMFDerivAt (hg : ContMDiff I 𝓘(ℝ) 2 g)
    {γ : ℝ → CotangentBundle I M}
    (h₀ : γ 0 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
    (h₁ : γ 1 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) y)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) (γ t)))) :
    lagrangianPathAction (-liouvilleForm I M).val 0 0 (fun _ ↦ g ∘ TotalSpace.proj) γ x y =
      -g x := by
  obtain ⟨-, -, hγx⟩ := mem_criticalPoints_and_eqOn_of_forall_hasMFDerivAt hg h₀ h₁ hγ
  -- On `[0, 1]` the chord is the constant path at `0_x`, along which `λ` integrates to `0` and
  -- `g ∘ π` takes the value `g x`.
  have hpath : pathIntegral (-liouvilleForm I M).val γ 0 1 = 0 := by
    rw [pathIntegral_congr_of_eqOn_uIoo
      (hγx.mono (by simpa using Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))),
      pathIntegral_const_curve]
  have hH : ∫ t in (0 : ℝ)..1, (g ∘ TotalSpace.proj) (γ t) = g x := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ g x)
      (fun t ht ↦ by simp [hγx (by simpa using ht)])]
    simp
  rw [lagrangianPathAction_def, hpath, hH]
  simp

/-- **The energy of a Floer strip between chords over critical points.** Let `g` be a `C²`
function on `M`, and `u` a `C²` Floer strip of `g ∘ π` in `T*M` with boundary on the zero section,
`u(s, 0) = 0_(c₀ s)` and `u(s, 1) = 0_(c₁ s)`, solving `∂_s u + J_z (∂_t u - X_(g ∘ π)(u)) = 0` on
`ℝ × [0, 1]` for almost complex structures `J_z` tamed by the canonical symplectic form. If the
paths `u(s, ·)` converge in `C¹` to Hamiltonian chords `x₀` from `0_p₀` to `0_p₁` as `s → -∞` and
`x₁` from `0_q₀` to `0_q₁` as `s → ∞`, where `p₀`, `p₁`, `q₀` and `q₁` are the limits of the lifts
`c₀` and `c₁`, then the energy of `u` is `g(q₀) - g(p₀)`. -/
theorem lintegral_floerEnergyDensity_eq_sub_of_forall_hasMFDerivAt (hg : ContMDiff I 𝓘(ℝ) 2 g)
    {u : ℝ × ℝ → CotangentBundle I M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 u)
    {c₀ c₁ : ℝ → M} (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 c₀) (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I 1 c₁)
    (hu₀ : ∀ s, u (s, 0) = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (c₁ s))
    (J : ∀ z, AlmostComplexStructure (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      ((isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.symplecticFormAt
        (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
          (symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) (u z)) = 0)
    {x₀ x₁ : ℝ → CotangentBundle I M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
      (atBot ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨x₀ t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
      (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨x₁ t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x₁ t⟩))
    {p₀ p₁ q₀ q₁ : M} (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    (hx₀₀ : x₀ 0 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) p₀)
    (hx₀₁ : x₀ 1 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) p₁)
    (hx₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x₀ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) (x₀ t))))
    (hx₁₀ : x₁ 0 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q₀)
    (hx₁₁ : x₁ 1 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q₁)
    (hx₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x₁ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) (x₁ t)))) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal ((symplecticForm I M).floerEnergyDensity (fun _ _ ↦ 0)
          (fun _ ↦ g ∘ TotalSpace.proj) u z) =
      ENNReal.ofReal (g q₀ - g p₀) := by
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1
      (uncurry fun (_ : ℝ) ↦ g ∘ TotalSpace.proj) :=
    ((hg.of_le one_le_two).comp
      (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))).comp contMDiff_snd
  have hi : MDifferentiable I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) :=
    (contMDiff_zeroSection ℝ _ (n := 1)).mdifferentiable one_ne_zero
  have hf : ContMDiff I 𝓘(ℝ) 1 (0 : M → ℝ) := contMDiff_const
  have hα : mextDeriv (-liouvilleForm I M).val = (symplecticForm I M).val := by
    rw [NegMemClass.coe_neg, mextDeriv_neg, symplecticForm_eq_neg_mextDeriv]
  have hL : mpullback I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
      (-liouvilleForm I M).val = mextDeriv (RoughForm.ofFunction I (0 : M → ℝ)) := by
    rw [NegMemClass.coe_neg, map_neg, isExactLagrangianMap_zeroSection.mpullback_eq,
      mextDeriv_ofFunction_zero, neg_zero]
  rw [hσ.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub hα hH hu hi hf hL hc₀ hi hf hL
    hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁,
    lagrangianPathAction_eq_neg_of_forall_hasMFDerivAt hg hx₀₀ hx₀₁ hx₀,
    lagrangianPathAction_eq_neg_of_forall_hasMFDerivAt hg hx₁₀ hx₁₁ hx₁, neg_sub_neg]

/-- **Floer strips between distinct chords increase `g`.** Under the hypotheses of
`TauCeti.CotangentBundle.lintegral_floerEnergyDensity_eq_sub_of_forall_hasMFDerivAt`, if the
chords at the two ends of the strip start over different points `p₀ ≠ q₀`, then
`g(p₀) < g(q₀)`: the action `-g` strictly decreases along the strip. -/
theorem apply_lt_apply_of_ne_of_forall_hasMFDerivAt (hg : ContMDiff I 𝓘(ℝ) 2 g)
    {u : ℝ × ℝ → CotangentBundle I M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 u)
    {c₀ c₁ : ℝ → M} (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 c₀) (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I 1 c₁)
    (hu₀ : ∀ s, u (s, 0) = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (c₁ s))
    (J : ∀ z, AlmostComplexStructure (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      ((isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.symplecticFormAt
        (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineReal +
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) u z stdComplexLineImag -
          (symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) (u z)) = 0)
    {x₀ x₁ : ℝ → CotangentBundle I M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
      (atBot ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨x₀ t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun τ ↦ u (z.1, τ)) z.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)))
      (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨x₁ t, Manifold.curveVelocity (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x₁ t⟩))
    {p₀ p₁ q₀ q₁ : M} (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    (hx₀₀ : x₀ 0 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) p₀)
    (hx₀₁ : x₀ 1 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) p₁)
    (hx₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x₀ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) (x₀ t))))
    (hx₁₀ : x₁ 0 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q₀)
    (hx₁₁ : x₁ 1 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q₁)
    (hx₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) x₁ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) (x₁ t))))
    (hne : p₀ ≠ q₀) : g p₀ < g q₀ := by
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1
      (uncurry fun (_ : ℝ) ↦ g ∘ TotalSpace.proj) :=
    ((hg.of_le one_le_two).comp
      (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))).comp contMDiff_snd
  have hi : MDifferentiable I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) :=
    (contMDiff_zeroSection ℝ _ (n := 1)).mdifferentiable one_ne_zero
  have hf : ContMDiff I 𝓘(ℝ) 1 (0 : M → ℝ) := contMDiff_const
  have hα : mextDeriv (-liouvilleForm I M).val = (symplecticForm I M).val := by
    rw [NegMemClass.coe_neg, mextDeriv_neg, symplecticForm_eq_neg_mextDeriv]
  have hL : mpullback I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
      (-liouvilleForm I M).val = mextDeriv (RoughForm.ofFunction I (0 : M → ℝ)) := by
    rw [NegMemClass.coe_neg, map_neg, isExactLagrangianMap_zeroSection.mpullback_eq,
      mextDeriv_ofFunction_zero, neg_zero]
  have h := hσ.lagrangianPathAction_lt_lagrangianPathAction hα hH hu hi hf hL hc₀ hi hf hL hc₁ hu₀
    hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁
    ⟨0, left_mem_Icc.2 zero_le_one, by
      rw [hx₀₀, hx₁₀]
      exact fun h ↦ hne (congrArg TotalSpace.proj h)⟩
  rwa [lagrangianPathAction_eq_neg_of_forall_hasMFDerivAt hg hx₀₀ hx₀₁ hx₀,
    lagrangianPathAction_eq_neg_of_forall_hasMFDerivAt hg hx₁₀ hx₁₁ hx₁, neg_lt_neg_iff] at h

variable [I.Boundaryless]

/-- **The critical points of the action of paths from the zero section to itself.** Let `g` be a
`C²` function on a manifold without boundary modelled on a finite-dimensional space, and `γ` a
`C²` path in `T*M` from the zero covector `0_x` to the zero covector `0_y`. Then `γ` is a critical
point of the action of `g ∘ π` for paths from the zero section to itself, with the primitive `-λ`
of the canonical symplectic form and the primitive `0` along the zero section, exactly when `x` is
a critical point of `g`, `y = x`, and `γ` is constant at `0_x` on `[0, 1]`. -/
theorem isLagrangianPathActionCritical_zeroSection_iff (hg : ContMDiff I 𝓘(ℝ) 2 g)
    {γ : ℝ → CotangentBundle I M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 γ)
    (h₀ : γ 0 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
    (h₁ : γ 1 = zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) y) :
    IsLagrangianPathActionCritical I I (-liouvilleForm I M).val 0 0
        (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
        (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
        (fun _ ↦ g ∘ TotalSpace.proj) γ x y ↔
      x ∈ criticalPoints I g ∧ y = x ∧
        EqOn γ (fun _ ↦ zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
          (Icc 0 1) := by
  have hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) 1
      (uncurry fun (_ : ℝ) ↦ g ∘ TotalSpace.proj) :=
    ((hg.of_le one_le_two).comp
      (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))).comp contMDiff_snd
  have hi : MDifferentiable I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) :=
    (contMDiff_zeroSection ℝ _ (n := 1)).mdifferentiable one_ne_zero
  have hf : ContMDiff I 𝓘(ℝ) 1 (0 : M → ℝ) := contMDiff_const
  -- `-λ` is a primitive of `ω = -dλ`, and it pulls back to `0 = d0` along the zero section.
  have hα : mextDeriv (-liouvilleForm I M).val = (symplecticForm I M).val := by
    rw [NegMemClass.coe_neg, mextDeriv_neg, symplecticForm_eq_neg_mextDeriv]
  have hL : mpullback I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
      (-liouvilleForm I M).val = mextDeriv (RoughForm.ofFunction I (0 : M → ℝ)) := by
    rw [NegMemClass.coe_neg, map_neg, isExactLagrangianMap_zeroSection.mpullback_eq,
      mextDeriv_ofFunction_zero, neg_zero]
  rw [hσ.isLagrangianPathActionCritical_iff hα hH hi hf hL hi hf hL hγ h₀ h₁]
  refine ⟨mem_criticalPoints_and_eqOn_of_forall_hasMFDerivAt hg h₀ h₁, ?_⟩
  rintro ⟨hx, -, hγx⟩ t ht
  -- On `[0, 1]` the path is constant at `0_x`, where the Hamiltonian vector field vanishes, so its
  -- derivative within `[0, 1]`, which is its derivative, is `0`.
  rw [hγx ht, hamiltonianVectorField_comp_proj_eq_zero_of_mem_criticalPoints _
    ((hg x).mdifferentiableAt two_ne_zero) hx, ContinuousLinearMap.smulRight_zero]
  have hd := ((hγ t).mdifferentiableAt two_ne_zero).hasMFDerivAt
  have hconst : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ (Icc 0 1) t 0 :=
    (HasMFDerivWithinAt.congr_mono (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x) (Icc 0 1) t)
      (fun s hs ↦ hγx hs) (hγx ht) subset_rfl).congr_mfderiv (ContinuousLinearMap.comp_zero _)
  rwa [(uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)).eq
    hd.hasMFDerivWithinAt hconst] at hd

variable (g) in
/-- **The time-one map of `g ∘ π` carries the zero section to the graph of `d(-g)`.** For a `C²`
function `g` on `M`, the time-one map of the Hamiltonian flow of `g ∘ π` sends the zero covector
`0_x` to `(x, -dg_x)`. -/
theorem flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection
    (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    flowOf ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) 1 ∘
        zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) =
      fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y
        (mvfderiv I (-g) y) := by
  ext1 y
  rw [comp_apply, flowOf_hamiltonianVectorField_comp_proj hg, mvfderiv_neg]
  -- The zero covector moves to `0 - 1 • dg_y = -dg_y` in the fibre over `y`.
  exact congrArg (TotalSpace.mk y) ((zero_sub _).trans (congrArg Neg.neg (one_smul ℝ _)))

/-- **The chord over a critical point is nondegenerate exactly at nondegenerate critical points.**
Let `g` be a `C²` function on a manifold without boundary modelled on a finite-dimensional space,
and `x` a critical point of `g`. The time-one map `φ₁` of the Hamiltonian flow of `g ∘ π` carries
the tangent space of the zero section at `0_x` to a complement of the tangent space of the zero
section at `0_x` exactly when `x` is a nondegenerate critical point of `g`. -/
theorem isCompl_range_mfderiv_flowOf_one_comp_zeroSection_iff (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (hx : x ∈ criticalPoints I g) :
    IsCompl
        (LinearMap.range (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)) x).toLinearMap)
        (LinearMap.range (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (flowOf ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) 1 ∘
            zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)) x).toLinearMap) ↔
      IsManifoldNondegenerateCriticalPoint I g x := by
  rw [flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection g hg,
    isCompl_range_mfderiv_zeroSection_iff_isManifoldNondegenerateCriticalPoint (g := -g) (hg x).neg
      (by rwa [criticalPoints_neg]),
    isManifoldNondegenerateCriticalPoint_neg_iff]

/-- **All chords are nondegenerate exactly for Morse functions.** A smooth function `g` on a
manifold without boundary modelled on a finite-dimensional space is Morse exactly when, over every
critical point `x` of `g`, the time-one map of the Hamiltonian flow of `g ∘ π` carries the tangent
space of the zero section at `0_x` to a complement of the tangent space of the zero section at
`0_x`. -/
theorem isMorse_iff_forall_mem_criticalPoints_isCompl_range_mfderiv_flowOf
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    IsMorse I g ↔ ∀ x ∈ criticalPoints I g,
      IsCompl
        (LinearMap.range (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)) x).toLinearMap)
        (LinearMap.range (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (flowOf ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) 1 ∘
            zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)) x).toLinearMap) := by
  have hg2 : ContMDiff I 𝓘(ℝ) 2 g := hg.of_le (by norm_num)
  rw [flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection g hg2, ← isMorse_neg_iff,
    isMorse_iff_forall_mem_criticalPoints_isCompl_range_mfderiv_zeroSection (g := -g) hg.neg,
    criticalPoints_neg]

end CotangentBundle

end TauCeti
