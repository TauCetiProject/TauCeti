/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Pullback
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Frame
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart

/-!
# The linearized Floer operator at the end of a PSS plane in a manifold

Let `p` be a PSS plane with end sign `ε = ±1` and end lift `φ(s, t) = exp (2π ε (s + i t))`, and let
`u : ℂ → M` solve the Floer equation `(du - X_K)^{0,1} = 0` in a manifold with a nondegenerate
two-form `ω`, for a perturbation `K` equal to `H(t) dt` far out on the end and almost complex
structures `J` which there depend only on the angle. In a complex frame `Φ` along `u` the linearized
operator is `∂_s + i ∂_t + C`, with `C` the coefficient `TauCeti.SmoothTwoForm.floerFrameCoeff`.

The end lift is holomorphic, so along `u ∘ φ`, a solution of the Floer equation of the cylinder, the
linearized operator in the frame `Φ ∘ φ` is `∂_s + i ∂_t + conj(φ') C(φ)`
(`TauCeti.SmoothTwoForm.floerFrameCoeff_perturbationPullback`). Suppose that `∂_s (u ∘ φ)` tends to
`0` over a trajectory `x` of the Hamiltonian flow, and that far out `Φ` is `Θ_t(u)` for a unitary
frame `Θ` near `x` (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`), with the family `Ψ_t`. This file
proves that `i conj(φ') C(φ)` then converges to `S_t = -Ψ_t⁻¹ Ψ'_t`, uniformly in `t ∈ [0, 1]`
(`TauCeti.Floer.PSSPlane.tendstoUniformlyOn_floerFrameCoeff_cylindricalEndLift`): on the end the
operator approaches `∂_s + i (∂_t - S_t)`. This is the hypothesis on the end under which the index
of a Cauchy–Riemann operator on a PSS plane is computed.

## Main results

* `isComplexLinearMap_perturbedMFDeriv_comp_realChart_cylindricalEndLift_of_le`, in the
  namespace `TauCeti.Floer.PSSPlane`: the end of a solution of the Floer equation on a PSS plane is
  a Floer half-cylinder.
* `TauCeti.Floer.PSSPlane.tendstoUniformlyOn_floerFrameCoeff_cylindricalEndLift`: the limit of the
  zeroth-order coefficient of the linearized Floer operator at the end of a PSS plane.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  linearized operators along the planes of the PSS maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the asymptotic operators in a unitary trivialization).
-/

public section

open Bundle CovariantDerivative Function Set Filter TauCeti.Manifold
open TauCeti.Complex (realChart contDiff_realChart fderiv_realChart_apply)
open scoped Topology Manifold ComplexConjugate

namespace TauCeti.Floer.PSSPlane

open SmoothTwoForm

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}

omit [TopologicalSpace M] in
/-- Beyond `T₀` on the end, where `K = H(t) dt`, the pullback of `K` along the end lift has
vanishing `ds` component and `dt` component `H(t)`. -/
private theorem perturbationPullback_stdComplexLine_of_le (p : PSSPlane)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1) :
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal ζ =
      (fun _ ↦ 0) ∧
    perturbationPullback (realChart p.cylindricalEndLift)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag ζ =
      H ζ.2 := by
  constructor <;> funext x <;>
    rw [p.perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH hζ]
  · simp [stdComplexLineReal_eq]
  · simp [stdComplexLineImag_eq]

omit [FiniteDimensional ℝ E] in
/-- **The end of a Floer plane is a Floer half-cylinder.** Let `K` be equal to `H(t) dt` beyond `T₀`
on the end, and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` for the almost complex
structure `J₀` at the image `φ(ζ)` under the end lift of a point `ζ` beyond `T₀`. Then `u ∘ φ`
solves at `ζ` the Floer equation `∂_s v + J₀ (∂_t v - X_{H_t}(v)) = 0` of the cylinder. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_realChart_cylindricalEndLift_of_le
    (ω : SmoothTwoForm I M) (p : PSSPlane)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ p.endSign * ζ.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart p.cylindricalEndLift ζ))
    (hK : ∀ v : ℂ, MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ K (Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)) y v)
      (u (realChart p.cylindricalEndLift ζ)))
    {J₀ : AlmostComplexStructure (TangentSpace I (u (realChart p.cylindricalEndLift ζ)))}
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J₀
      (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart p.cylindricalEndLift ζ)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J₀
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift)
        ζ).toLinearMap := by
  have hφ := p.hasDerivAt_cylindricalEndLift (Complex.equivRealProdCLM.symm ζ)
  have h := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    (TauCeti.Complex.hasFDerivAt_realChart hφ).differentiableAt hu (hK 1) (hK Complex.I)
    (isComplexLinearMap_fderiv_realChart hφ) hfl
  obtain ⟨hs, ht⟩ := p.perturbationPullback_stdComplexLine_of_le hKH hH hζ
  rwa [ω.perturbedMFDeriv_congr_perturbation _ (Ks' := fun _ _ ↦ 0) (Kt' := fun w ↦ H w.2)
    hs ht] at h

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {Φ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)} {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y}

/-- **The zeroth-order coefficient on the end.** At a point `ζ` beyond `T₀` of the end, where
`K = H(t) dt`, `J = J_e(t)` and the frame is `Θ_t(u)`, the coefficient `C` of the linearized
operator along `u`, multiplied by `conj(φ'(ζ))`, is the coefficient of the linearized operator of
the cylinder along `u ∘ φ` in the frame `Θ_t(u ∘ φ)`. -/
private theorem conj_smul_floerFrameCoeff_cylindricalEndLift (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : PSSPlane)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1)
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (z, u z))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hΦ : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M))
    (hΦJ : ∀ z v, J z (u z) (Φ z v) = Φ z (Complex.I • v))
    (hΦe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ v,
      Φ (realChart p.cylindricalEndLift ζ) v = Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v)
    {ζ : ℝ × ℝ} (hζ : T₀ < p.endSign * ζ.1) :
    conj (deriv p.cylindricalEndLift (Complex.equivRealProdCLM.symm ζ)) •
        ω.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          (fun z ↦ (Φ z : F →L[ℝ] TangentSpace I (u z))) (realChart p.cylindricalEndLift ζ) =
      ω.floerFrameCoeff cov (fun w y ↦ (Jₑ w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift)
        (fun w ↦ Θ w.2 (u (realChart p.cylindricalEndLift w))) ζ := by
  have hφ := p.hasDerivAt_cylindricalEndLift (Complex.equivRealProdCLM.symm ζ)
  rw [← deriv_cylindricalEndLift] at hφ
  set ψ := realChart p.cylindricalEndLift
  have hslice : ContMDiffAt I (𝓘(ℝ, ℝ × ℝ).prod I) 2 (fun x : M ↦ (ψ ζ, x)) (u (ψ ζ)) :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ ζ) :=
    ((Bundle.contMDiff_proj (TangentSpace I : M → Type _)).comp (hΦ 0)).mdifferentiableAt
      one_ne_zero
  have hKd (v : ℂ) : ∀ᶠ y in 𝓝 (u (ψ ζ)), MDifferentiableAt I 𝓘(ℝ)
      (fun x ↦ K (Complex.equivRealProdCLM.symm (ψ ζ)) x v) y := by
    have : IsManifold I 2 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hK v _).comp _ hslice)).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hXd (v : ℂ) : MDiffAt (T% (ω.hamiltonianVectorField
      fun x ↦ K (Complex.equivRealProdCLM.symm (ψ ζ)) x v)) (u (ψ ζ)) := by
    exact ((hω.contMDiffAt_hamiltonianVectorField_perturbation (hK v _)).comp _
      (hslice.of_le one_le_two)).mdifferentiableAt one_ne_zero
  have h := ω.floerFrameCoeff_perturbationPullback cov (ψ := ψ) (w := ζ) (J := J)
    (Φ := fun z ↦ (Φ z : F →L[ℝ] TangentSpace I (u z)))
    (TauCeti.Complex.hasFDerivAt_realChart hφ).differentiableAt
    (isComplexLinearMap_fderiv_realChart hφ) ContinuousLinearMap.isInvertible_equiv
    (fun v ↦ (hΦ v).mdifferentiableAt one_ne_zero) (hΦJ _)
    (((hJ _).comp _ (hslice.of_le one_le_two)).mdifferentiableAt one_ne_zero)
    (hKd 1) (hKd Complex.I) (hXd 1) (hXd Complex.I)
    ((ω.floerOperator_eq_zero_iff J _ _ hu).2 (hfl _))
  obtain ⟨hs, ht⟩ := p.perturbationPullback_stdComplexLine_of_le hKH hH hζ.le
  -- Far out on the end the pulled-back data are the data of the cylinder.
  refine .trans ?_ (h.symm.trans (ω.floerFrameCoeff_congr cov _ _ _ _
    (funext fun y ↦ by rw [hJe ζ hζ.le]) hs ht ?_))
  · rw [stdComplexLineReal_eq, fderiv_realChart_apply hφ]
    ext v
    set d := deriv p.cylindricalEndLift (Complex.equivRealProdCLM.symm ζ)
    have hd : conj d = (d.re : ℂ) - (d.im : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply, hd,
      sub_smul, mul_smul, Complex.coe_smul]
    simp
  · filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous
      fun w : ℝ × ℝ ↦ p.endSign * w.1)).mem_nhds hζ] with w hw
    exact ContinuousLinearMap.ext (hΦe w hw.le)

/-- Multiplication by `i` is an isometry, which carries `-i S` to `S`. -/
private theorem dist_I_mul_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (c : ℂ)
    (S C : G) : dist S ((Complex.I * c) • C) = dist (-(Complex.I • S)) (c • C) := by
  have h := dist_smul₀ Complex.I (-(Complex.I • S)) (c • C)
  rwa [Complex.norm_I, one_mul, smul_neg, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_neg] at h

variable [T2Space M] [BoundarylessManifold I M] {x : M} {Ψ : ℝ → F →L[ℝ] E}

/-- **The linearized Floer operator at the end of a PSS plane.** Let `ω` be nondegenerate and let
`u` solve the Floer equation `(du - X_K)^{0,1} = 0` on the PSS plane `p` with end sign `ε` and end
lift `φ`, with a `C¹` complex frame `Φ` along `u`. Suppose that beyond the height `T₀` on the end
the perturbation is `K = H(t) dt` for a one-periodic `C³` Hamiltonian `H`, the almost complex
structure is `J = J_e(t)`, and the frame is `Φ = Θ_t(u)`, where `Θ` is a unitary frame near a
trajectory `x(t) = φ_{0,t}(x)` of the Hamiltonian flow of `H`, with the family `Ψ_t`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). If `∂_s (u ∘ φ)` at `(ε s, t)` tends to `0` over the
trajectory as `s → ∞`, in the tangent bundle and locally uniformly in `t ∈ [0, 1]`, then, for the
zeroth-order coefficient `C` of the linearized operator along `u` in the frame `Φ`,
`i conj(φ'(ε s, t)) C(φ(ε s, t))` converges to `S_t = -Ψ_t⁻¹ Ψ'_t` as `s → ∞`, uniformly in
`t ∈ [0, 1]`. -/
theorem tendstoUniformlyOn_floerFrameCoeff_cylindricalEndLift (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree) (p : PSSPlane)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hJₑ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (Jₑ q.1 q.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (z, u z))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hΦ : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M))
    (hΦJ : ∀ z v, J z (u z) (Φ z v) = Φ z (Complex.I • v))
    (hΦe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ v,
      Φ (realChart p.cylindricalEndLift ζ) v = Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v)
    (hΘ : ω.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) H x Θ Ψ)
    (hx : ∀ t, ((0, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (H t))
    (hus : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (realChart p.cylindricalEndLift (p.endSign * z.1, z.2)), curveVelocity I
          (fun s ↦ u (realChart p.cylindricalEndLift (s, z.2))) (p.endSign * z.1)⟩ :
            TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 t x, 0⟩)) :
    TendstoUniformlyOn (fun s t : ℝ ↦
      (Complex.I * conj (deriv p.cylindricalEndLift ((p.endSign * s : ℝ) + t * Complex.I))) •
        ω.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          (fun z ↦ (Φ z : F →L[ℝ] TangentSpace I (u z)))
          (realChart p.cylindricalEndLift (p.endSign * s, t)))
      (trivializedCoeff Ψ fun _ ↦ 0) atTop (Icc 0 1) := by
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun q : ℝ × M ↦
      (⟨q.2, ω.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)) :=
    hω.contMDiff_hamiltonianVectorField_uncurry (n := 2) (by simp)
      (by rw [two_add_one_eq_three]; exact hHs)
  -- The end is read along the filter of the heights `ε s`, `s → ∞`.
  set l : Filter ℝ := map (p.endSign * ·) atTop
  have hprod (t : ℝ) : l ×ˢ 𝓝[Icc 0 1] t =
      map (fun z : ℝ × ℝ ↦ (p.endSign * z.1, z.2)) (atTop ×ˢ 𝓝[Icc 0 1] t) := by
    simpa [Prod.map] using (prod_map_map_eq (f₁ := atTop) (m₁ := (p.endSign * ·))
      (f₂ := 𝓝[Icc (0 : ℝ) 1] t) (m₂ := id))
  have hle : ∀ᶠ s in l, T₀ < p.endSign * s := by
    refine eventually_map.2 ((eventually_gt_atTop T₀).mono fun s hs ↦ ?_)
    rwa [← mul_assoc, endSign_mul_endSign, one_mul]
  have hu (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
    ((Bundle.contMDiff_proj (TangentSpace I : M → Type _)).comp (hΦ 0)).mdifferentiableAt
      one_ne_zero
  have hud (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart p.cylindricalEndLift) z :=
    (hu _).comp z ((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable
      one_ne_zero z).mdifferentiableAt
  have hus' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto (fun z : ℝ × ℝ ↦
      (⟨(u ∘ realChart p.cylindricalEndLift) z, curveVelocity I
        (fun s ↦ (u ∘ realChart p.cylindricalEndLift) (s, z.2)) z.1⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 t x, 0⟩) :=
    hprod t ▸ tendsto_map'_iff.2 (hus t ht)
  -- The end solves the Floer equation of the cylinder, so `∂_t (u ∘ φ)` converges too.
  have hut (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := ω.tendsto_curveVelocity_snd_of_floer
    (J := Jₑ) (G := H) (u := u ∘ realChart p.cylindricalEndLift)
    hJₑ.contMDiffAt.continuousAt hX.contMDiffAt.continuousAt
    (tendsto_snd.mono_right nhdsWithin_le_nhds) (.of_forall hud)
    ((hle.prod_inl (𝓝[Icc 0 1] t)).mono fun ζ hζ ↦ by
      have h := p.isComplexLinearMap_perturbedMFDeriv_comp_realChart_cylindricalEndLift_of_le ω
        hKH hH hζ.le (hu _) (fun v ↦ ((hK v _).comp _
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt two_ne_zero) (hfl _)
      rwa [hJe ζ hζ.le] at h) (hus' t ht)
  have hlim := ω.tendstoUniformlyOn_floerFrameCoeff_of_tendsto_timeDependentFlowOf cov htor
    (J := fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) (s₀ := 0) (l := l)
    (G := H) (u := u ∘ realChart p.cylindricalEndLift)
    isCompact_Icc (fun t _ ↦ hJₑ.contMDiffAt) hX (fun t _ ↦ hx t) (hΘ.contDiff.of_le (by norm_num))
    hΘ.isInvertible (fun v t _ ↦ hΘ.contMDiffAt v t) hΘ.apply_flow (fun t _ ↦ hΘ.apply_I_smul t)
    (.of_forall fun s t _ ↦ hud _) hus' hut
  refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ ↦ ?_
  filter_upwards [eventually_map.1 (Metric.tendstoUniformlyOn_iff.1 hlim δ hδ),
    eventually_map.1 hle] with s hs hsT t ht
  have hC := p.conj_smul_floerFrameCoeff_cylindricalEndLift hω cov hKH hH hJe hJ hK hfl hΦ hΦJ hΦe
    (ζ := (p.endSign * s, t)) hsT
  refine lt_of_eq_of_lt ?_ (lt_of_eq_of_lt (congrArg (dist _) hC) (hs t ht))
  rw [Complex.equivRealProdCLM_symm_apply]
  exact dist_I_mul_smul (G := F →L[ℝ] F) _ _ _

end TauCeti.Floer.PSSPlane
