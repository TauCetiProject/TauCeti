/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.LocalEstimate
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Fredholm
import TauCeti.Geometry.Symplectic.Complex.ImInner.Propagator
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.HolomorphicChart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.AsymptoticLoop
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Height
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev.ZerothOrder
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p

/-!
# The linearized Floer operator along a sphere with moving input ends is Fredholm

Let `M` be a manifold with a nondegenerate two-form `σ`. A sphere with moving input ends is the
plane minus finitely many centers, `U = ℂ ∖ {c i}`, `i ∈ ι`, with an input end at each `c i` and an
output end at `∞`; the members of the associativity family of the pair-of-pants product are such
spheres, with three inputs. Every end `e` is read in a positive end chart `φ_e(s, t)`, `s → ∞`
(`TauCeti.Floer.movingEndChart`).

Let `u : U → M` solve the Floer equation `(du - X_K)^{0,1} = 0`, where far out on every end `e` the
chart `φ_e` pulls the perturbation `K` back to `G_e(t) dt` and the almost complex structures `J`
back to structures which depend only on the angle, and suppose that `u` converges along `e` to a
one-periodic orbit `x_e` of `G_e`. Read in a complex frame of `u^* TM` over `U` which far out on
every end is a unitary frame near `x_e` (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`), the
linearized Floer operator `D_u` (`TauCeti.SmoothTwoForm.floerLinearization`) is an operator on
conformal jets for the cylindrical weight of the sphere. This file proves that its coefficient field
is essentially bounded and that, when the orbits are nondegenerate, `D_u : W^{1,2}_0 → L²` is
Fredholm of index

`∑ e, CZ(P_e) - (|ι| - 1) n`,

where `e` runs over the `|ι| + 1` ends, `n` is the complex rank of the frame, and `P_e` is the
propagator on `[0, 1]` of `ζ' = S_e(t) ζ`, for the coefficient `S_e` of the linearized flow along
`x_e` in the unitary frame.

The manifold need not be compact and `σ` need not be closed. In a closed symplectic manifold the
propagators are the linearized flows along the orbits, and the output end contributes minus the
index of its orbit: see
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.Linearization`.

**Proof.** In the chart of every end the operator `D_u` approaches `∂_s + i (∂_t - S_e(t))`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.tendstoUniformlyOn_floerFrameCoeff_comp`), and its
zeroth-order coefficient is continuous on `U`, so the coefficient field is bounded. The index
theorem for Cauchy–Riemann operators on spheres with moving input ends then applies.

**The exponent.** Transversality and gluing take place in `W^{1,p}` with `p > 2`. In the frame `D_u`
is a Cauchy–Riemann operator for the constant complex structure `i`, so for every `2 ≤ p < ∞` it is
Fredholm from `W^{1,p}_0` to `Lᵖ`, for the norms of the cylindrical metric, with the same index, and
it is onto there if and only if it is onto on `W^{1,2}_0`.

## Main results

In the namespace `TauCeti.Floer`:

* `memLp_top_floerFrameConformalJetCoeff_of_movingEnds`: the coefficient field on conformal jets of
  the linearized Floer operator is essentially bounded.
* `isFredholm_jetOperator_floerFrameConformalJetCoeff_of_movingEnds`: the linearized Floer operator
  is Fredholm.
* `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds`: its index is
  `∑ e, CZ(P_e) - (|ι| - 1) n`.
* `isCauchyRiemannField_floerFrameConformalJetCoeff_of_movingEnds`: its coefficient field is a
  Cauchy–Riemann field.
* `isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_H1_of_movingEnds`: the
  operator on `W^{1,p}_0` is Fredholm of the index on `W^{1,2}_0`, for `2 ≤ p < ∞`.
* `isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds`: the
  operator on `W^{1,p}_0` is Fredholm of index `∑ e, CZ(P_e) - (|ι| - 1) n`, for `2 ≤ p < ∞`.
* `surjective_jetOperator_W1p_floerFrameConformalJetCoeff_iff_of_movingEnds`: it is onto on
  `W^{1,p}_0` if and only if it is on `W^{1,2}_0`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm index of surfaces with cylindrical ends and the associativity
  of the pair-of-pants product through families of four-punctured spheres.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold
open scoped Topology Manifold ENNReal InnerProductSpace ComplexConjugate Real

namespace TauCeti.Floer

open SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {G : Option ι → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Jₑ : Option ι → ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {u : ℝ × ℝ → M}
  {x : Option ι → ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
  {Θ : Option ι → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Option ι → ℝ → F →L[ℝ] E}
  (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
  (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (hσ : σ.IsNondegenerate)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
  (hGs : ∀ e, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry (G e)))
  (hKG : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v, perturbationPullback (movingEndChart c a e)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) v ζ = fun y ↦ v.2 * G e ζ.2 y)
  (hJe : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ y, J (movingEndChart c a e ζ) y = Jₑ e ζ.2 y)
  (hJₑ : ∀ e, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
        (Jₑ e q.1 q.2).toLinearMap.toContinuousLinearMap))
  (hJ : ∀ z ∈ movingEndsDomain c, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
        (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
  (hK : ∀ v : ℂ, ∀ z ∈ movingEndsDomain c, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
    (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (z, u z))
  (hfl : ∀ z ∈ movingEndsDomain c,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
  (hx : ∀ e, x e ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G e t)) 1)
  (hus : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u (movingEndChart c a e z), curveVelocity I
        (fun s ↦ u (movingEndChart c a e (s, z.2))) z.1⟩ : TangentBundle I M))
    (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x e t, 0⟩))
  (hχs : ∀ v, ∀ z ∈ movingEndsDomain c,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) z)
  (hχJ : ∀ z ∈ movingEndsDomain c, ∀ v, J z (u z) (χ z v) = χ z (Complex.I • v))
  (hΘ : ∀ e, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ e t y).toLinearMap.toContinuousLinearMap) (G e)
    (x e 0) (Θ e) (Ψ e))
  (hχe : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v,
    χ (movingEndChart c a e ζ) v = Θ e ζ.2 (u (movingEndChart c a e ζ)) v)

include ha hsep hout hσ htor hGs hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe

omit [Fintype ι] in
/-- The zeroth-order coefficient of the linearized operator, read in the chart of an end, converges
to the coefficient of the limit orbit in the unitary frame near it. -/
private theorem tendstoUniformlyOn_floerFrameCoeff_movingEndChart (e : Option ι) :
    TendstoUniformlyOn (fun s t : ℝ ↦
      (Complex.I * conj (Complex.equivRealProdCLM.symm
        (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        σ.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) (movingEndChart c a e (s, t)))
      (trivializedCoeff (Ψ e) fun _ ↦ 0) atTop (Icc 0 1) := by
  have hX := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    ((hGs e).of_le (by norm_num))
  have hγ := (mem_periodicSolutions.1 (hx e)).1
  have hU {ζ : ℝ × ℝ} (hζ : max T₀ 1 < ζ.1) : movingEndChart c a e ζ ∈ movingEndsDomain c :=
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout ((le_max_right _ _).trans_lt hζ)
  have hT {ζ : ℝ × ℝ} (hζ : max T₀ 1 < ζ.1) : T₀ ≤ ζ.1 := (le_max_left _ _).trans hζ.le
  refine (hΘ e).tendstoUniformlyOn_floerFrameCoeff_comp (S := {ζ : ℝ × ℝ | max T₀ 1 < ζ.1})
    (Φ := fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) hσ cov htor (hGs e) isCompact_Icc
    (fun t _ ↦ (hJₑ e).contMDiffAt)
    (fun t _ ↦ mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 t)
    (isOpen_lt continuous_const continuous_fst)
    ((eventually_gt_atTop _).mono fun _ hs _ _ ↦ hs)
    (fun ζ _ ↦ (contDiff_movingEndChart c a e (n := 1)).differentiable one_ne_zero ζ)
    (fun ζ _ ↦ isComplexLinearMap_fderiv_movingEndChart c a e ζ)
    (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ funext (hJe e ζ (hT hζ)))
    (fun _ hζ ↦ hJ _ (hU hζ)) (fun v _ hζ ↦ hK v _ (hU hζ)) (fun _ hζ ↦ hfl _ (hU hζ))
    (fun v _ hζ ↦ (hχs v _ (hU hζ)).mdifferentiableAt one_ne_zero)
    (fun _ _ ↦ ContinuousLinearMap.isInvertible_equiv) (fun _ hζ ↦ hχJ _ (hU hζ))
    (fun ζ hζ ↦ hχe e ζ (hT hζ)) fun t ht ↦ ?_
  · simp [hKG e ζ (hT hζ), stdComplexLineReal_eq]
  · simp [hKG e ζ (hT hζ), stdComplexLineImag_eq]
  · rw [timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ]
    exact hus e t ht

/-- The zeroth-order term on conformal jets of the linearized operator is essentially bounded. -/
private theorem memLp_top_inv_sqrt_movingEndsWeight_smul_floerFrameCoeff :
    MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ •
      σ.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) z) ∞
      (volume.restrict (movingEndsDomain c)) :=
  memLp_inv_sqrt_movingEndsWeight_smul_of_tendstoUniformlyOn ha hsep hout
    (fun z hz ↦ (σ.continuousAt_floerFrameCoeff cov (hJ z hz)
      (hσ.contMDiffAt_hamiltonianVectorField_perturbation (hK 1 z hz))
      (hσ.contMDiffAt_hamiltonianVectorField_perturbation (hK Complex.I z hz))
      ContinuousLinearMap.isInvertible_equiv fun v ↦ hχs v z hz).continuousWithinAt)
    (tendstoUniformlyOn_floerFrameCoeff_movingEndChart ha hsep hout hσ cov htor hGs hKG hJe hJₑ
      hJ hK hfl hx hus hχs hχJ hΘ hχe)

/-- **The coefficient field of the linearized Floer operator along a sphere with moving input ends
is bounded.** Let `u` be a solution of the Floer equation on a sphere with moving input ends, for
data which are cylindrical far out on the ends, which converges along every end to a one-periodic
orbit, as in `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds`.
Let `χ` be a `C¹` complex frame along `u` which far out on every end is a unitary frame near the
orbit. Then the coefficient field on conformal jets of the linearized Floer operator along `u` for a
torsion-free connection, read in the frame `χ`, is essentially bounded for the cylindrical weight
of the sphere. The orbits need not be nondegenerate. -/
theorem memLp_top_floerFrameConformalJetCoeff_of_movingEnds :
    MemLp (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
      fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) ∞ (volume.restrict (movingEndsDomain c)) := by
  rw [funext (σ.floerFrameConformalJetCoeff_def cov _ _ _ _ _ _)]
  exact memLp_top_firstOrderJetCoeff (memLp_top_const _)
    (memLp_top_inv_sqrt_movingEndsWeight_smul_floerFrameCoeff ha hsep hout hσ cov htor hGs hKG hJe
      hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe)

/-- **The coefficient field of the linearized Floer operator along a sphere with moving input ends
is a Cauchy–Riemann field.** In the situation of
`memLp_top_floerFrameConformalJetCoeff_of_movingEnds`, the coefficient field on conformal jets of
the linearized Floer operator along `u`, read in the complex frame `χ`, is a Cauchy–Riemann field of
the constant complex structure `i` of `F`, for the cylindrical metric of the sphere. The orbits need
not be nondegenerate. -/
theorem isCauchyRiemannField_floerFrameConformalJetCoeff_of_movingEnds :
    IsCauchyRiemannField (movingEndsDomain c) (movingEndsWeight c)
      (fun _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) :=
  isCauchyRiemannField_const
    (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self
    (memLp_top_floerFrameConformalJetCoeff_of_movingEnds ha hsep hout hσ cov htor hGs hKG hJe hJₑ
      hJ hK hfl hx hus hχs hχJ hΘ hχe)
    (.of_forall fun z b d ↦ by simp [floerFrameConformalJetCoeff_apply])

variable (hG : ∀ e, Periodic (G e) 1) (hnd : ∀ e, ¬ Module.End.HasEigenvalue
  ((dysonSeriesLeft (trivializedCoeff (Ψ e) fun _ ↦ 0) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
include hG hnd

/-- **The index of the linearized Floer operator along a sphere with moving input ends, in a
frame.** Let `M` be a manifold with a nondegenerate two-form `σ`, and let the input ends of the
sphere `U = ℂ ∖ {c i}`, `i ∈ ι`, have nonzero scales `a i`, with pairwise disjoint discs
`‖w - c i‖ < ‖a i‖ / 2` inside the disc `‖w‖ ≤ 2 exp (2π)`. For every end `e`, an input end or the
output end, let `x_e` be a one-periodic orbit of a `C³` one-periodic Hamiltonian `G_e`.

Let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on `U`, where beyond the height `T₀` in the
positive end chart `φ_e` of every end the perturbation `K` is `G_e(t) dt` and the almost complex
structure is `J_e(t)`, and suppose that near the graph of `u` the `J` are `C¹` and `K` is `C²`.
Suppose that `∂_s (u ∘ φ_e)` tends to `0` over `x_e(t)` as `s → ∞`, in the tangent bundle and
locally uniformly in `t`. Let `χ` be a `C¹` complex frame along `u` over `U` which beyond `T₀` on
the end `e` is `Θ_e(t)(u)`, for a unitary frame `Θ_e` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`) with the family `Ψ_e`. Let `P_e` be the propagator on
`[0, 1]` of `ζ' = S_e(t) ζ`, for the coefficient `S_e = -Ψ_e⁻¹ Ψ_e'` of the orbit, and suppose that
the return map `P_e(1)` has no eigenvalue `1`, which holds when `x_e` is nondegenerate as a fixed
point of the time-one map
(`IsUnitaryOrbitFrame.not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff`, in the namespace
`TauCeti.SmoothTwoForm`).

Then the linearized operator `D_u : W^{1,2}_0(U, F) → L²(U, F)` in the frame `χ`, for the
cylindrical weight of the sphere and any torsion-free connection, is Fredholm of index
`∑ e, CZ(P_e) - (|ι| - 1) n`, for the complex dimension `n` of `F`. -/
theorem isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds
    {B : Option ι → F →L[ℝ] F} (P : ∀ e, Path 1 (B e))
    (hPω : ∀ e t v w, imInnerSymplecticForm F (P e t v) (P e t w) = imInnerSymplecticForm F v w)
    (hP : ∀ e (t : unitInterval),
      P e t = dysonSeriesLeft (trivializedCoeff (Ψ e) fun _ ↦ 0) t) :
    let D := (jetOperator 2 (volume.restrict (movingEndsDomain c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F (movingEndsDomain c) (movingEndsWeight c)).subtypeL
    D.IsFredholm ∧ (D.index : ℝ) =
      ∑ e, (imInnerSymplecticForm F).conleyZehnderIndex (P e) (hPω e) -
        ((Fintype.card ι : ℝ) - 1) * Module.finrank ℂ F := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hS (e : Option ι) : Periodic (trivializedCoeff (Ψ e) fun _ ↦ 0) 1 := by
    have hX := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      ((hGs e).of_le (by norm_num))
    have hγ := mem_periodicSolutions.1 (hx e)
    exact (hΘ e).periodic_trivializedCoeff hX (hG e)
      (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ.1 0 _)
      ((timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ.1 0 _).trans
        (hγ.2 0))
  rw [funext (σ.floerFrameConformalJetCoeff_def cov _ _ _ _ _ _)]
  exact isFredholm_jetOperator_comp_subtypeL_and_index_eq_sum_conleyZehnderIndex_sub_of_movingEnds
    ha hsep hout
    (memLp_top_inv_sqrt_movingEndsWeight_smul_floerFrameCoeff ha hsep hout hσ cov htor hGs hKG hJe
      hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe)
    (fun e ↦ (hΘ e).contDiff_trivializedCoeff.continuous) hS
    (fun e ↦ (hΘ e).im_inner_trivializedCoeff_add_eq_zero hσ) hnd
    (tendstoUniformlyOn_floerFrameCoeff_movingEndChart ha hsep hout hσ cov htor hGs hKG hJe hJₑ
      hJ hK hfl hx hus hχs hχJ hΘ hχe) P hPω hP

/-- **The linearized Floer operator along a sphere with moving input ends is Fredholm.** Let `u` be
a solution of the Floer equation on a sphere with moving input ends, for data which are cylindrical
far out on the ends, which converges along every end to a one-periodic orbit, and let `χ` be a `C¹`
complex frame along `u` which far out on every end is a unitary frame near the orbit. Let the return
maps of the coefficients of the orbits have no eigenvalue `1`, as for nondegenerate orbits, and
suppose the rest as in
`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds`, which also
computes the index. Then the linearized operator `W^{1,2}_0(U, F) → L²(U, F)` along `u` in the frame
`χ`, for the cylindrical weight of the sphere and any torsion-free connection, is Fredholm. -/
theorem isFredholm_jetOperator_floerFrameConformalJetCoeff_of_movingEnds :
    ((jetOperator 2 (volume.restrict (movingEndsDomain c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F (movingEndsDomain c) (movingEndsWeight c)).subtypeL).IsFredholm := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hSc (e : Option ι) := (hΘ e).contDiff_trivializedCoeff.continuous
  exact (isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds ha hsep
    hout hσ cov htor hGs hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hG hnd
    (fun e ↦ propagatorPath (hSc e))
    (fun e ↦ imInnerSymplecticForm_propagatorPath_apply (hSc e)
      ((hΘ e).im_inner_trivializedCoeff_add_eq_zero hσ))
    fun e ↦ propagatorPath_apply (hSc e)).1

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
include hp hpt

/-- **The Fredholm index along a sphere with moving input ends does not depend on the exponent.** In
the situation of `isFredholm_jetOperator_floerFrameConformalJetCoeff_of_movingEnds`, for every
`2 ≤ p < ∞` the linearized operator `W^{1,p}_0(U, F) → Lᵖ(U, F)` along `u` in the frame `χ`, for the
norms of the cylindrical metric of the sphere, is Fredholm, with the index of the operator
`W^{1,2}_0(U, F) → L²(U, F)`. -/
theorem isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_H1_of_movingEnds :
    let D₂ := (jetOperator 2 (volume.restrict (movingEndsDomain c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F (movingEndsDomain c) (movingEndsWeight c)).subtypeL
    let D := (jetOperator p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (W1p F (movingEndsDomain c) (movingEndsWeight c) p).subtypeL
    D.IsFredholm ∧ D.index = D₂.index :=
  (isCauchyRiemannField_floerFrameConformalJetCoeff_of_movingEnds ha hsep hout hσ cov htor hGs hKG
    hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe).isFredholm_and_index_eq_of_H1
      (hasBoundedGeometry_movingEndsWeight c) (isHeight_movingEndsHeight c) hp hpt
      (isFredholm_jetOperator_floerFrameConformalJetCoeff_of_movingEnds ha hsep hout hσ cov htor hGs
        hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hG hnd)

/-- **The index of the linearized Floer operator along a sphere with moving input ends on
`W^{1,p}`, in a frame.** Let the ends, the data, the solution `u` of the Floer equation, its
asymptotic orbits, the frame `χ` and the propagators `P_e` be as in
`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds`. Then for every
`2 ≤ p < ∞` the linearized operator `D_u : W^{1,p}_0(U, F) → Lᵖ(U, F)` in the frame `χ`, for the
norms of the cylindrical metric of the sphere, is Fredholm of index `∑ e, CZ(P_e) - (|ι| - 1) n`,
independently of `p`. -/
theorem isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds
    {B : Option ι → F →L[ℝ] F} (P : ∀ e, Path 1 (B e))
    (hPω : ∀ e t v w, imInnerSymplecticForm F (P e t v) (P e t w) = imInnerSymplecticForm F v w)
    (hP : ∀ e (t : unitInterval),
      P e t = dysonSeriesLeft (trivializedCoeff (Ψ e) fun _ ↦ 0) t) :
    let D := (jetOperator p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (W1p F (movingEndsDomain c) (movingEndsWeight c) p).subtypeL
    D.IsFredholm ∧ (D.index : ℝ) =
      ∑ e, (imInnerSymplecticForm F).conleyZehnderIndex (P e) (hPω e) -
        ((Fintype.card ι : ℝ) - 1) * Module.finrank ℂ F := by
  obtain ⟨hF, hind⟩ :=
    isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_H1_of_movingEnds ha hsep
      hout hσ cov htor hGs hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hG hnd hp hpt
  refine ⟨hF, ?_⟩
  rw [hind]
  exact (isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds ha hsep
    hout hσ cov htor hGs hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hG hnd P hPω hP).2

/-- **Regularity along a sphere with moving input ends does not depend on the exponent.** In the
situation of `isFredholm_jetOperator_floerFrameConformalJetCoeff_of_movingEnds`, for every
`2 ≤ p < ∞` the linearized operator `W^{1,p}_0(U, F) → Lᵖ(U, F)` along `u` in the frame `χ` is onto
if and only if the operator `W^{1,2}_0(U, F) → L²(U, F)` is. -/
theorem surjective_jetOperator_W1p_floerFrameConformalJetCoeff_iff_of_movingEnds :
    Surjective ((jetOperator p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (W1p F (movingEndsDomain c) (movingEndsWeight c) p).subtypeL) ↔
    Surjective ((jetOperator 2 (volume.restrict (movingEndsDomain c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F (movingEndsDomain c) (movingEndsWeight c)).subtypeL) :=
  (isCauchyRiemannField_floerFrameConformalJetCoeff_of_movingEnds ha hsep hout hσ cov htor hGs hKG
    hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe).surjective_iff_of_H1
      (hasBoundedGeometry_movingEndsWeight c) (isHeight_movingEndsHeight c) hp hpt
      (isFredholm_jetOperator_floerFrameConformalJetCoeff_of_movingEnds ha hsep hout hσ cov htor hGs
        hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hG hnd)

end TauCeti.Floer
