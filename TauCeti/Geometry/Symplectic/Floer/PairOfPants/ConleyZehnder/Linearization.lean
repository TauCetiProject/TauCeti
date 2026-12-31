/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Cap
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Linearization.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.UnitaryFrame.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OrbitFrame

/-!
# The index of the linearized Floer operator along a pair of pants in a symplectic manifold

Let `(M, σ)` be a closed symplectic manifold of dimension `2n` and let `u` be a solution of the
Floer equation `(du - X_K)^{0,1} = 0` on the pair of pants `S = ℂ ∖ {0, 1}`, for a perturbation `K`
equal to `H_q(t) dt` far out on every end `q` and almost complex structures `J` which there depend
only on the angle, converging along the ends to contractible nondegenerate one-periodic orbits
`x_0`, `x_1` (the inputs) and `x_∞` (the output) of the `H_q`. This file proves that the linearized
Floer operator `D_u` (`TauCeti.SmoothTwoForm.floerLinearization`), read in a unitary frame along `u`
which far out on every end is a unitary frame near the limit orbit, is a Fredholm operator
`W^{1,2} → L²` for the cylindrical metric of `S`, of index

`2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`

for all cap classes `κ_q` of the `x_q`, where `μ` is the grading by the Conley–Zehnder index
(`TauCeti.Floer.CappedOrbit.grading`) and `A` is the class by which the cap of `x_∞` glued from `u`,
`κ_0` and `κ_1` differs from `κ_∞`
(`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the namespace
`TauCeti.Floer.IsPairOfPantsFrame`). This is the virtual dimension of the moduli space of pairs of
pants with these capped asymptotics.

When `J`, the `J_q` and `u` are of class `C⁴`, such a frame exists, so the operator is Fredholm with
this index in some frame with no frame among the hypotheses
(`exists_isPairOfPantsFrame_isFredholm_and_index_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsSymplectic`).

**Proof.** The index theorem of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Cap`
is about Cauchy–Riemann operators which on the ends approach stationary cylinder operators
`∂_s + i (∂_t - S_q(t))`, whose propagators are carried by the asymptotic frames to the linearized
flows along the orbits. That `D_u` has this form, and that it is Fredholm, is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Linearization.Fredholm`, for a closed
manifold with a nondegenerate two-form; the first Chern class enters only in the index.

## Main results

* `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the namespace
  `TauCeti.Floer.IsPairOfPantsFrame`: the linearized Floer operator along a pair of pants in a
  closed symplectic manifold, read in a frame as the operator on conformal jets of the coefficient
  field `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`, is Fredholm, with the index above.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isFredholm_and_index_eq`: the
  same with no frame among the hypotheses. A frame with the required ends always exists
  (`TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isUnitaryOrbitFrame`), for `J`
  and `u` of class `C⁴`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm index of surfaces with cylindrical ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1, Appendix C and Section 12.1.
* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Spectral invariants with bulk, quasi-morphisms and
  Lagrangian Floer theory*, Mem. Amer. Math. Soc. 260 (2019), on the dimension of the moduli spaces
  of pairs of pants with capped ends.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Function Set Filter MeasureTheory CategoryTheory
  AlgebraicTopology TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold HomotopyGroup
open scoped Topology Manifold ENNReal InnerProductSpace Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The index formula -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **The index of the linearized Floer operator along a pair of pants.** Let `(M, σ)` be a closed
symplectic manifold. Let `K` be a perturbation on the pair of pants `S`, equal to `H_q(t) dt` beyond
the height `T₀` on every end `q` for smooth one-periodic Hamiltonians `H_q`, let `J` be almost
complex structures which there are `J_q(t)` in the positive end chart, and suppose that near the
graph of `u` the `J` are `C¹` and `K` is `C²`. Let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` on `S`, and let its derivative `∂_s (u ∘ φ'_q)` in every positive end chart
tend to `0` over a contractible one-periodic orbit `x_q` of `H_q`, nondegenerate as a fixed point of
the time-one map.

Let `χ` be a frame along `u` modelled on a complex inner product space `F` of dimension `n`, which
is `C¹` on `S`, carries `i` to `J` and `Im ⟪·, ·⟫` to `σ`, and converges along the ends to frames
`ρ_q` along the loops of the `x_q`. Suppose that beyond `T₀` on the end `q` it is `Θ_q(t)(u)` for a
unitary frame `Θ_q` near the orbit `x_q`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`).

Then the linearized Floer operator along `u` for a torsion-free connection, read in the frame `χ` on
conformal jets for the cylindrical weight of `S`, is a Fredholm operator
`W^{1,2}_0(S, F) → L²(S, F)`, and for all cap classes `κ_q` of the orbits its index is

`2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`,

where `A` is the class of the period group by which the cap class glued from `κ_0` and `κ_1` along
`u` (`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ_∞`, `c₁(A)` is the value on
`A` of a homomorphism `c` on `H₂(M; ℤ)` which is the first Chern number of `σ` on spherical classes
(the hypothesis `hc`), and `μ` is the grading of capped orbits
(`TauCeti.Floer.CappedOrbit.grading`). -/
theorem IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq
    (hσ : σ.IsSymplectic)
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hJe : ∀ q s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y)
    (hJq : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
            (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (hus : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
        curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨(x q).val (q.endSign * t), 0⟩))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ)
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
    (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
    (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v)
    (κ : ∀ q, OrbitCapClass ω c (x q)) :
    let D := (jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL
    let μ (q : Puncture) : ℤ := CappedOrbit.grading
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
      (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
      (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
      hc ⟨x q, κ q⟩
    D.IsFredholm ∧
      D.index = 2 * PeriodGroup.chern _ _ (SphericalCapClass.pairOfPantsGlue hχ.continuousOn_map
          (hχ.tendsto_map_input (by decide)) (hχ.tendsto_map_input (by decide))
          hχ.tendsto_map_output (OrbitCapClass.toSphericalCapClass (κ .zero))
          (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
            OrbitCapClass.toSphericalCapClass (κ .inf)) +
        μ .zero + μ .one - μ .inf - Module.finrank ℂ F := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hω := hσ.isNondegenerate
  have hX (q : Puncture) := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)
  have hX₁ (q : Puncture) := (hX q).of_le (m := 1) (by simp)
  have hX' (q : Puncture) := (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl
    (contMDiff_uncurry_positiveEndHamiltonian (hHs q))).of_le (m := 1) (by simp)
  have hHam (q : Puncture) (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H q t) :=
    ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)
  -- The coefficient field approaches the end models of the orbits, and it is bounded.
  have hC := hχJ.memLp_top_floerFrameConformalJetCoeff hω hΘ hχe cov htor hH hHs hKH hJe hJq hJ hK
    hfl hus
  have hend (q : Puncture) (ε : ℝ) (hε : 0 < ε) :=
    hχJ.eventually_forall_norm_floerFrameConformalJetCoeff_comp_transferCoeff_sub_lt_of_compactSpace
      hω hΘ hχe cov htor hH hHs hKH hJe hJq hJ hK hfl hus q hε
  obtain ⟨hSi, hSo⟩ := hχ.apply_dysonSeriesLeft_trivializedCoeff hΘ hχe (hH .inf) hX₁ hX'
  intro D μ
  have hμ (q : Puncture) : μ q = _ := CappedOrbit.grading_def _ _ _ _ _ _
  rw [hμ, hμ, hμ]
  refine hχ.isFredholm_and_index_eq_two_mul_chern_add_grading hω (fun q ↦ hc _)
    (fun q ↦ exists_isSmoothBasedCap_orbitLoop (hX q) (x q))
    (fun q ↦ continuous_orbitLinearizedFlow (hX₁ q) (x q))
    (fun q ↦ eval₂_orbitLinearizedFlow hσ.isClosed
      (fun _ ↦ hω.isHamiltonianVectorField_hamiltonianVectorField _) (hHam q)
      ((hX q).of_le (by simp)) (x q))
    (fun q ↦ orbitLinearizedFlow_zero (hX₁ q) (x q))
    (fun q ↦ (isNondegenerateFixedPt_iff_orbitLinearizedFlow (hX₁ q) (x q)).1 (hx q))
    (fun q ↦ (hΘ q).contDiff_trivializedCoeff)
    (fun q ↦ (hΘ q).periodic_trivializedCoeff_of_positiveEnd (hX₁ q) (hX' q) (hH q))
    (fun q ↦ (hΘ q).im_inner_trivializedCoeff_add_eq_zero hω) hSi hSo hC
    (.of_forall fun z b d ↦ ?_) hend
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one))
    (OrbitCapClass.toSphericalCapClass (κ .inf))
  simp [floerFrameConformalJetCoeff_apply]

/-- **The index of the linearized Floer operator along a pair of pants, in some frame.** Under the
hypotheses of
`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`
on `σ`, `K`, `H_q`, `J`, `J_q` and `u`, with `J` and the `J_q` of class `C⁴` and compatible with
`σ` and `u` of class `C⁴`, and for a complex inner product space `F` of the real dimension of `M`,
there is a frame `χ` along `u` modelled on `F` which carries `i` to `J` and `Im ⟪·, ·⟫` to `σ` and
converges along the ends to frames along the loops of the `x_q`, in which the linearized Floer
operator along `u` is a Fredholm operator `W^{1,2}_0(S, F) → L²(S, F)` whose index is

`2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`

for all cap classes `κ_q` of the orbits. The proof takes for `χ` the frame of
`TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isUnitaryOrbitFrame`, whose ends are
unitary frames near the limit orbits; the conclusion records only the properties of `χ` above. -/
theorem _root_.TauCeti.SmoothTwoForm.IsSymplectic.exists_isPairOfPantsFrame_isFredholm_and_index_eq
    (hσ : σ.IsSymplectic)
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hJe : ∀ q s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y)
    (hJq : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 4
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJqω : ∀ q t y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (Jq q t y))
    (hJ : ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 4
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
            (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJω : ∀ z ∈ thricePuncturedSphereReal,
      (hσ.isNondegenerate.symplecticFormAt (u z)).Compatible (J z (u z)))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 4 u thricePuncturedSphereReal)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (hus : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
        curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨(x q).val (q.endSign * t), 0⟩))
    (κ : ∀ q, OrbitCapClass ω c (x q)) :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z))
      (ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t))
      (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ),
      IsComplexPairOfPantsFrame J u (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) ∧
      let D := (jetOperator 2 (volume.restrict thricePuncturedSphereReal)
          (σ.floerFrameConformalJetCoeff cov cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
            fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
        (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL
      let μ (q : Puncture) : ℤ := CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc ⟨x q, κ q⟩
      D.IsFredholm ∧
        D.index = 2 * PeriodGroup.chern _ _ (SphericalCapClass.pairOfPantsGlue hχ.continuousOn_map
            (hχ.tendsto_map_input (by decide)) (hχ.tendsto_map_input (by decide))
            hχ.tendsto_map_output (OrbitCapClass.toSphericalCapClass (κ .zero))
            (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
              OrbitCapClass.toSphericalCapClass (κ .inf)) +
          μ .zero + μ .one - μ .inf - Module.finrank ℂ F := by
  -- The structures along `u`, and the convergence of `u` along the ends.
  have hJu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 4 (fun z ↦ TotalSpace.mk'
      (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (u z)
        (J z (u z)).toLinearMap.toContinuousLinearMap) thricePuncturedSphereReal := fun z hz ↦
    ((hJ z hz).comp z (contMDiffAt_id.prodMk
      (hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)))).contMDiffWithinAt
  have hul (q : Puncture) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ((x q).val (q.endSign * t))) :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp (hus q t ht)
  obtain ⟨T, χ, ρ, Θ, Ψ, hT, -, hχ, hχJ, hΘ, -, hχe⟩ :=
    hσ.exists_isPairOfPantsFrame_isUnitaryOrbitFrame hF le_rfl hH (fun q ↦ (hHs q).of_le (by simp))
      hJe hJq hJqω hJu hJω hul
  exact ⟨χ, ρ, hχ, hχJ,
    hχ.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq hσ hc cov htor hH hHs
      (fun q w y h ↦ hKH q w y (hT.trans h)) (fun q s t y h ↦ hJe q s t y (hT.trans h))
      (fun q ↦ (hJq q).of_le (by norm_num)) (fun z hz ↦ (hJ z hz).of_le (by norm_num)) hK hfl hx
      hus hχJ hΘ hχe κ⟩

end TauCeti.Floer
