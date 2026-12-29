/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import TauCeti.Analysis.Normed.Operator.ComplexSmulI
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Pullback
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Limit

/-!
# The linearized Floer operator along a holomorphic end chart

Let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on a surface, in a manifold with a
nondegenerate two-form `ω`, and let `ψ` be a holomorphic chart of an end of the surface by a part
of the `(s, t)`-plane. Suppose that there `ψ` pulls the perturbation `K` back to `G_t dt` and the
almost complex structures `J` back to structures `J_t` which depend only on the angle `t`. In a
complex frame `Φ` along `u` the linearized operator is `∂_s + i ∂_t + C`, with `C` the coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff`, and along `ψ` it is the linearized operator of the cylinder
`u ∘ ψ`, whose zeroth-order coefficient is `conj(ψ') C(ψ)`
(`TauCeti.SmoothTwoForm.floerFrameCoeff_perturbationPullback`).

If `∂_s (u ∘ ψ)` tends to `0` over a trajectory of the Hamiltonian flow of `G`, and `Φ` is `Θ_t(u)`
on the end for a unitary frame `Θ` near the trajectory (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`)
with the family `Ψ_t`, then `i conj(ψ') C(ψ)` converges to `S_t = -Ψ_t⁻¹ Ψ'_t`, uniformly on compact
sets of angles. So on the end the operator approaches `∂_s + i (∂_t - S_t)`, which is the hypothesis
on the ends in the index theorems for Cauchy–Riemann operators on surfaces with cylindrical ends.
Nothing is assumed of the surface or of the form of the chart. The statement applies to the end lift
of a PSS plane (`TauCeti.Geometry.Symplectic.Floer.Plane.End.Frame`) and to the ends of a sphere
with moving input ends
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.Linearization.Fredholm`).

## Main results

* `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.tendstoUniformlyOn_floerFrameCoeff_comp`: the limit of
  the zeroth-order coefficient along a holomorphic end chart.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the asymptotic operators in a unitary trivialization).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the linearized operator on surfaces with cylindrical ends.
-/

public section

open Bundle CovariantDerivative Function Set Filter TauCeti.Manifold
open scoped Topology Manifold ComplexConjugate

namespace TauCeti.SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {G : ℝ → M → ℝ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Jₑ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {u : ℝ × ℝ → M}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)} {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y}
  {ψ : ℝ × ℝ → ℝ × ℝ}

/-- **The zeroth-order coefficient along a holomorphic end chart.** Let `ψ` be holomorphic at `ζ`,
and let `ψ` pull `K` back to `G_t dt` and `J` to `J_t` at `ζ`. If the frame `Φ` along `u` is
`Θ_t(u ∘ ψ)` near `ζ`, the coefficient `C` of the linearized operator along `u`, multiplied by
`conj(ψ'(ζ))`, is the coefficient of the linearized operator of the cylinder along `u ∘ ψ` in the
frame `Θ_t(u ∘ ψ)`. -/
private theorem conj_smul_floerFrameCoeff_comp (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {ζ : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hKs : perturbationPullback ψ (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) stdComplexLineReal ζ = fun _ ↦ 0)
    (hKt : perturbationPullback ψ (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) stdComplexLineImag ζ = G ζ.2)
    (hJe : J (ψ ζ) = Jₑ ζ.2)
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (ψ ζ, u (ψ ζ)))
    (hK : ∀ v : ℂ, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (ψ ζ, u (ψ ζ)))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u (ψ ζ)).toLinearMap)
    (hΦ : ∀ v, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) (ψ ζ))
    (hΦi : (Φ (ψ ζ)).IsInvertible)
    (hΦJ : ∀ v, J (ψ ζ) (u (ψ ζ)) (Φ (ψ ζ) v) = Φ (ψ ζ) (Complex.I • v))
    (hΦe : ∀ᶠ w in 𝓝 ζ, ∀ v, Φ (ψ w) v = Θ w.2 (u (ψ w)) v) :
    conj (Complex.equivRealProdCLM.symm (fderiv ℝ ψ ζ (1, 0))) •
        ω.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u Φ (ψ ζ) =
      ω.floerFrameCoeff cov (fun w y ↦ (Jₑ w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ G w.2) (u ∘ ψ) (fun w ↦ Θ w.2 (u (ψ w))) ζ := by
  have h := ω.floerFrameCoeff_perturbationPullback cov (J := J) hψ hψJ hΦi hΦ hΦJ
    ((hJ.comp _ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero)
    (eventually_mdifferentiableAt_perturbation (hK 1))
    (eventually_mdifferentiableAt_perturbation (hK Complex.I))
    (hω.mdifferentiableAt_hamiltonianVectorField_perturbation (hK 1))
    (hω.mdifferentiableAt_hamiltonianVectorField_perturbation (hK Complex.I))
    ((ω.floerOperator_eq_zero_iff J _ _
      ((mdifferentiableAt_totalSpace_iff _ _).1 (hΦ 0)).1).2 hfl)
  -- On the end the pulled-back data are the data of the cylinder.
  refine .trans ?_ (h.symm.trans (ω.floerFrameCoeff_congr cov _ _ _ _
    (funext fun y ↦ by rw [hJe]) hKs hKt (hΦe.mono fun w hw ↦ ContinuousLinearMap.ext hw)))
  rw [stdComplexLineReal_eq]
  ext v
  set d := fderiv ℝ ψ ζ (1, 0)
  have hd : conj (Complex.equivRealProdCLM.symm d) = (d.1 : ℂ) - (d.2 : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply, hd,
    sub_smul, mul_smul, Complex.coe_smul]

variable [T2Space M] [BoundarylessManifold I M] {x : M} {Ψ : ℝ → F →L[ℝ] E}

/-- **The linearized Floer operator along a holomorphic end chart.** Let `ω` be nondegenerate, `∇` a
torsion-free connection, `G` a `C³` time-dependent Hamiltonian, and `Θ` a unitary frame near the
trajectory `x(t) = φ_{0,t}(x)` of its flow (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`), with the
family `Ψ_t`. Let `S` be an open set of the `(s, t)`-plane which, for `s` far out along a filter
`l`, contains `(s, t)` for all `t` in a compact set `T`, and let `ψ` be holomorphic on `S`. Suppose
that over `S` the chart `ψ` pulls the perturbation `K` back to `G_t dt` and the structures `J` back
to `J_t`, that `u` solves the Floer equation `(du - X_K)^{0,1} = 0` at the points of `ψ(S)`, and
that `Φ` is there a complex frame along `u` with `Φ(ψ) = Θ_t(u ∘ ψ)`.

If `∂_s (u ∘ ψ)` tends to `0` over the trajectory, in the tangent bundle and locally uniformly in
`t ∈ T`, then, for the zeroth-order coefficient `C` of the linearized operator along `u` in the
frame `Φ`, `i conj(ψ'(s, t)) C(ψ(s, t))` converges to `S_t = -Ψ_t⁻¹ Ψ'_t` along `l`, uniformly in
`t ∈ T`. Here `ψ' = ∂_s ψ`, read as a complex number. -/
theorem IsUnitaryOrbitFrame.tendstoUniformlyOn_floerFrameCoeff_comp
    (hΘ : ω.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) G x Θ Ψ)
    (hω : ω.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G)) {T : Set ℝ} (hT : IsCompact T)
    (hJₑ : ∀ t ∈ T, ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (Jₑ q.1 q.2).toLinearMap.toContinuousLinearMap)
      (t, timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x))
    (hx : ∀ t ∈ T, ((0, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    {l : Filter ℝ} {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hlS : ∀ᶠ s in l, ∀ t ∈ T, (s, t) ∈ S)
    (hψ : ∀ ζ ∈ S, DifferentiableAt ℝ ψ ζ)
    (hψJ : ∀ ζ ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hKs : ∀ ζ ∈ S, perturbationPullback ψ (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) stdComplexLineReal ζ = fun _ ↦ 0)
    (hKt : ∀ ζ ∈ S, perturbationPullback ψ (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) stdComplexLineImag ζ = G ζ.2)
    (hJe : ∀ ζ ∈ S, J (ψ ζ) = Jₑ ζ.2)
    (hJ : ∀ ζ ∈ S, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (ψ ζ, u (ψ ζ)))
    (hK : ∀ v : ℂ, ∀ ζ ∈ S, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (ψ ζ, u (ψ ζ)))
    (hfl : ∀ ζ ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u (ψ ζ)).toLinearMap)
    (hΦ : ∀ v, ∀ ζ ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) (ψ ζ))
    (hΦi : ∀ ζ ∈ S, (Φ (ψ ζ)).IsInvertible)
    (hΦJ : ∀ ζ ∈ S, ∀ v, J (ψ ζ) (u (ψ ζ)) (Φ (ψ ζ) v) = Φ (ψ ζ) (Complex.I • v))
    (hΦe : ∀ ζ ∈ S, ∀ v, Φ (ψ ζ) v = Θ ζ.2 (u (ψ ζ)) v)
    (hus : ∀ t ∈ T, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (ψ z), curveVelocity I (fun s ↦ u (ψ (s, z.2))) z.1⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[T] t)
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x, 0⟩)) :
    TendstoUniformlyOn (fun s t : ℝ ↦
      (Complex.I * conj (Complex.equivRealProdCLM.symm (fderiv ℝ ψ (s, t) (1, 0)))) •
        ω.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u Φ (ψ (s, t)))
      (trivializedCoeff Ψ fun _ ↦ 0) l T := by
  have hu {ζ : ℝ × ℝ} (hζ : ζ ∈ S) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ ζ) :=
    ((mdifferentiableAt_totalSpace_iff _ _).1 (hΦ 0 ζ hζ)).1
  -- The end solves the Floer equation of the cylinder.
  have hlim := hΘ.tendstoUniformlyOn_floerFrameCoeff hω cov htor hG hT hJₑ hx (u := u ∘ ψ)
    (hlS.mono fun s hs t ht ↦ (hu (hs t ht)).comp (s, t) (hψ _ (hs t ht)).mdifferentiableAt)
    (hlS.mono fun s hs t ht ↦ by
      have hζ := hs t ht
      have h := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback (hψ _ hζ) (hu hζ)
        (eventually_mdifferentiableAt_perturbation (hK 1 _ hζ)).self_of_nhds
        (eventually_mdifferentiableAt_perturbation (hK Complex.I _ hζ)).self_of_nhds
        (hψJ _ hζ) (hfl _ hζ)
      rwa [hJe _ hζ, ω.perturbedMFDeriv_congr_perturbation _ (Ks' := fun _ _ ↦ 0)
        (Kt' := fun w ↦ G w.2) (hKs _ hζ) (hKt _ hζ)] at h) hus
  refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim δ hδ, hlS] with s hs hsS t ht
  have hζ := hsS t ht
  have hC := conj_smul_floerFrameCoeff_comp hω cov (hψ _ hζ) (hψJ _ hζ) (hKs _ hζ) (hKt _ hζ)
    (hJe _ hζ) (hJ _ hζ) (fun v ↦ hK v _ hζ) (hfl _ hζ) (fun v ↦ hΦ v _ hζ) (hΦi _ hζ) (hΦJ _ hζ)
    (Filter.mem_of_superset (hS.mem_nhds hζ) hΦe)
  refine lt_of_eq_of_lt ?_ (lt_of_eq_of_lt (congrArg (dist _) hC) (hs t ht))
  rw [mul_smul]
  exact Complex.dist_I_smul_right (G := F →L[ℝ] F) _ _

end TauCeti.SmoothTwoForm
