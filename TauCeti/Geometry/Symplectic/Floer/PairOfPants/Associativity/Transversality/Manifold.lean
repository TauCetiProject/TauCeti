/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transversality.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.End.Pullback

/-!
# Hamiltonian variations make the operators of the associativity family in a manifold onto

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through the one-parameter family of perturbations
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
moving input ends, with centers `TauCeti.Floer.associativityCenter` and scales
`TauCeti.Floer.associativityScale` of plumbing factor `e^{-2πL} / 4`. The solutions of its Floer
equations in a symplectic manifold are counted to give the chain homotopy between the two
compositions, and the family is made regular by varying the perturbation on the core of the sphere,
where it is free.

Let `M` be a manifold with a nondegenerate two-form `σ`, and let `u` be a solution for the member
`τ` of the family, of neck length `L > 4`, which converges along the ends to nondegenerate
one-periodic orbits. This file proves that finitely many Hamiltonian variations, supported near the
graph of `u` over any nonempty open set of the sphere minus the centers, make the linearized Floer
operator `D_u : W^{1,p}_0 → Lᵖ` onto for `2 < p < ∞`, together with the values at finitely many
marked points
(`exists_hamiltonianVariations_forall_exists_continuousValue_eq_associativityPerturbation`).
The parameter `τ` is fixed.

Beyond the height `2` of every end `K_τ` is the end Hamiltonian times `dt`
(`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_of_two_le`,
`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two`), and it is smooth
off the centers (`TauCeti.Floer.contMDiffAt_uncurry_associativityPerturbation_apply`), so this is
the case of the spheres with moving input ends of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transversality.Manifold`. For a symplectic
vector space in place of `M`, on `W^{1,2}`, the statement is
`exists_surjective_floerConformalSobolevOperator_coprod_associativityPerturbation`, in the namespace
`TauCeti.SymplecticForm`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1, Section 3.4 and Section 8.1.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of the pair-of-pants product and
  the associativity of the product through families of four-punctured spheres.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold
open scoped Topology Manifold ENNReal Real

namespace TauCeti.Floer

open SmoothTwoForm ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ} {L τ T₀ : ℝ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Jₑ : Option (Fin 3) → ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {u : ℝ × ℝ → M}
  {x : Option (Fin 3) → ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
  {Θ : Option (Fin 3) → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y}
  {Ψ : Option (Fin 3) → ℝ → F →L[ℝ] E}

/-- **Finitely many Hamiltonian variations make the operators of the associativity family in a
manifold onto, with prescribed values at marked points.** Let `M` be a manifold with a nondegenerate
two-form `σ`. Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be `C³` of period one, let `L > 4`,
and let `K_τ` be the associativity family `TauCeti.Floer.associativityPerturbation H Hout G G' L τ`
at a parameter `τ`, a perturbation on the sphere `U = ℂ ∖ {c 0, c 1, c 2}` with the centers `c` of
the associativity path of plumbing factor `e^{-2πL} / 4` at `τ`. The end Hamiltonians, in the
positive end charts `φ_e` (`TauCeti.Floer.movingEndChart`), are `H i` on the input end `i` and
`(t, y) ↦ -Hout (-t) y` on the output end; for every end `e` let `x_e` be a one-periodic orbit of
its end Hamiltonian, nondegenerate as a fixed point of the time-one map.

Let `u` solve the Floer equation `(du - X_{K_τ})^{0,1} = 0` on `U` for almost complex structures `J`
which are `C¹` near the graph of `u` and equal to `J_e(t)` in `φ_e` beyond a height `T₀` of every
end. Suppose that `∂_s (u ∘ φ_e)` tends to `0` over `x_e(t)` as `s → ∞`, in the tangent bundle
and locally uniformly in `t`. Let `χ` be a `C¹` complex frame along `u` over `U` which beyond `T₀`
on the end `e` is `Θ_e(t)(u)`, for a unitary frame `Θ_e` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`).

Let `2 < p < ∞`, and let `D_u : W^{1,p}_0(U, F) → Lᵖ(U, F)` be the linearized Floer operator along
`u` for a torsion-free connection, read in the frame `χ`, for the norms of the cylindrical metric of
the sphere. Let `O ⊆ U` be open and nonempty, `W` a neighbourhood of the graph of `u` over `O`, and
`z j` finitely many points of `U`, possibly with repetitions. Then there are finitely many
Hamiltonian variations `d₁, …, d_N` supported in `W` such that for every `g ∈ Lᵖ(U, F)` and every
vector field `v` along `u` there are `ξ ∈ W^{1,p}_0(U, F)` and weights `b` with
`D_u ξ + ∑ bᵢ dᵢ = g` and `χ (z j) (ξ (z j)) = v (z j)` in `T_{u (z j)} M` for all `j`. -/
theorem exists_hamiltonianVariations_forall_exists_continuousValue_eq_associativityPerturbation
    (hσ : σ.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry Hout))
    (hG : Periodic G 1) (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G'))
    (hL : 4 < L) {c a : Fin 3 → ℂ}
    (hc : c = associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
    (ha : a = associativityScale (Real.exp (-(2 * π * L)) / 4) τ)
    (hJe : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ y, J (movingEndChart c a e ζ) y = Jₑ e ζ.2 y)
    (hJₑ : ∀ e, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (Jₑ e q.1 q.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z ∈ movingEndsDomain c, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hfl : ∀ z ∈ movingEndsDomain c,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (σ.perturbedMFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
          Complex.I) u z).toLinearMap)
    (hx : ∀ e : Option (Fin 3), x e ∈ periodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (e.elim (fun t y ↦ -Hout (-t) y) H t)) 1)
    (hnd : ∀ e : Option (Fin 3), IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (e.elim (fun t y ↦ -Hout (-t) y) H t)) 0 1) (x e 0))
    (hus : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (movingEndChart c a e z), curveVelocity I
          (fun s ↦ u (movingEndChart c a e (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x e t, 0⟩))
    (hχs : ∀ v, ∀ z ∈ movingEndsDomain c,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) z)
    (hχJ : ∀ z ∈ movingEndsDomain c, ∀ v, J z (u z) (χ z v) = χ z (Complex.I • v))
    (hΘ : ∀ e, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ e t y).toLinearMap.toContinuousLinearMap)
      (e.elim (fun t y ↦ -Hout (-t) y) H) (x e 0) (Θ e) (Ψ e))
    (hχe : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v,
      χ (movingEndChart c a e ζ) v = Θ e ζ.2 (u (movingEndChart c a e ζ)) v)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ movingEndsDomain c)
    {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpt : p ≠ ∞) {κ : Type*} [Finite κ] {z : κ → ℝ × ℝ}
    (hz : ∀ j, z j ∈ movingEndsDomain c) :
    ∃ (N : ℕ) (d : Fin N → Lp F p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))),
      (∀ i, d i ∈ σ.conformalFrameHamiltonianVariationsOn (movingEndsDomain c) (movingEndsWeight c)
        p (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) W) ∧
      ∀ (g : Lp F p (areaMeasure (movingEndsDomain c) (movingEndsWeight c)))
        (v : ∀ w, TangentSpace I (u w)),
        ∃ (ξ : W1p F (movingEndsDomain c) (movingEndsWeight c) p) (b : Fin N → ℝ),
          jetOperator p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))
            (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I) u
              fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) ξ + ∑ i, b i • d i = g ∧
          ∀ j, χ (z j) (continuousValue p (hasBoundedGeometry_movingEndsWeight c) ξ (z j)) =
            v (z j) := by
  subst hc ha
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  have hHe : ∀ e : Option (Fin 3), ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3
      (uncurry (e.elim (fun t y ↦ -Hout (-t) y) H))
    | none => (positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout) endSign_inf).subst
        (motive := fun G ↦ ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G))
        (contMDiff_uncurry_positiveEndHamiltonian hHouts)
    | some i => hHs i
  -- Off the centers `K_τ` is as smooth as the Hamiltonians.
  have hK (v : ℂ) (w : ℝ × ℝ)
      (hw : w ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) :
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (fun q : (ℝ × ℝ) × M ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm q.1) q.2 v)
          (w, u w) :=
    ((contMDiffAt_uncurry_associativityPerturbation_apply (n := 3) hH hHs hHout hHouts hG hGs hG'
      hG's hL v (q := (τ, w)) hw (u w)).comp (w, u w)
        ((contMDiffAt_const.prodMk_space contMDiffAt_fst).prodMk contMDiffAt_snd)).of_le
      (by norm_num)
  -- Beyond the height `2` of the ends `K_τ` is the end Hamiltonian times `dt`.
  exact exists_hamiltonianVariations_forall_exists_continuousValue_eq_of_movingEnds ha hsep hout hσ
    cov htor hHe (T₀ := max T₀ 2)
    (fun e ζ hζ v ↦ perturbationPullback_movingEndChart
      (fun i _ y w hw ↦ associativityPerturbation_cylindricalEndLift_of_two_le (by linarith) τ
        (hH i) ((le_max_right T₀ 2).trans hw) y w)
      (fun _ y w hw ↦ associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two (by linarith) τ
        hHout (by linarith [le_max_right T₀ 2]) y w) e hζ v)
    (fun e ζ hζ ↦ hJe e ζ ((le_max_left T₀ 2).trans hζ)) hJₑ hJ hK hfl hx hus hχs hχJ hΘ
    (fun e ζ hζ ↦ hχe e ζ ((le_max_left T₀ 2).trans hζ)) (periodic_elim_neg_comp_neg hH hHout)
    (fun e ↦ (hΘ e).not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff (hnd e)) hO hOne hOU hW hp
    hpt hz

end TauCeti.Floer
