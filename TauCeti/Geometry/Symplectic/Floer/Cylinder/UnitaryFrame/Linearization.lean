/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Transversality
public import TauCeti.Topology.VectorBundle.Tendsto
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Cylinder.UnitaryFrame

/-!
# The linearized operator of a Floer cylinder, without a choice of frame

Let `(M, σ)` be a symplectic manifold, and let `u` be a `Cⁿ` map of the cylinder `ℝ × S¹` into `M`,
for `4 ≤ n ≤ ∞`, which solves the Floer equation far out on the ends, for compatible almost complex
structures `J` and a Hamiltonian perturbation `Ks ds + Kt dt` which may depend on both coordinates,
as for continuation maps, and which are `J₀(t)`, `H₀ dt` and `J₁(t)`, `H₁ dt` far out. Suppose that
`u` converges to one-periodic orbits `x₀` of `H₀` as `s → -∞` and `x₁` of `H₁` as `s → ∞`, and that
`∂_s u` converges to `0`. The theorems on the linearized Floer operator `D_u` along such a map read
the operator in a unitary frame along `u` which far out is a unitary frame near the orbits, and take
the frame as a hypothesis (`TauCeti.Floer.IsUnitaryCylinderFrame`,
`TauCeti.Floer.IsUnitaryOrbitEnd`). By
`TauCeti.SmoothTwoForm.IsSymplectic.exists_isUnitaryCylinderFrame_isUnitaryOrbitFrame` there always
is one. This file states the theorems for a map `u` alone.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsSymplectic`:

* `exists_isUnitaryCylinderFrame_isUnitaryOrbitEnd`: there is a `Cⁿ` unitary frame along `u` in
  which both ends converge to the orbits.
* `exists_isUnitaryCylinderFrame_isFredholm_and_surjective_coprod`: if the orbits are nondegenerate,
  there is a unitary frame in which `D_u : W^{1,p} → L^p` is Fredholm for all `2 ≤ p < ∞`, and
  becomes onto after adding finitely many Hamiltonian variations supported near the graph of `u`
  over a given open set.
* `exists_isUnitaryCylinderFrame_isFredholm_and_index_eq`: if the orbits are also contractible,
  there is a unitary frame in which `D_u : W^{1,2} → L²` is Fredholm and its index is
  `μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c₁(A)` for all cap classes `κ₀`, `κ₁` of the orbits, where `A` is the
  class of `u` relative to the caps.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Appendix C, on unitary trivializations along surfaces with cylindrical ends.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CovariantDerivative Filter Function HomotopyGroup MeasureTheory Module
  Set TauCeti.Floer TauCeti.Manifold
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm.IsSymplectic

-- The real inner product `Re ⟪·, ·⟫` of the model fibre.
attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]

/-! ### Periodic orbits -/

section PeriodicOrbit

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {σ : SmoothTwoForm I M}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {x₀ : periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1} {n : ℕ∞}

variable (hσ : σ.IsSymplectic) (hF : finrank ℝ F = finrank ℝ E) (hn : 4 ≤ n)
  (hJω : ∀ z y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (J z y))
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
  (hJp : ∀ z, J (z + (0, 1)) = J z) (hKtp : ∀ z, Kt (z + (0, 1)) = Kt z)
  (hJJ₀ : ∀ᶠ s in atBot, ∀ t, J (s, t) = J₀ t) (hJJ₁ : ∀ᶠ s in atTop, ∀ t, J (s, t) = J₁ t)
  (hKs₀ : ∀ᶠ s in atBot, ∀ t, Ks (s, t) = 0) (hKs₁ : ∀ᶠ s in atTop, ∀ t, Ks (s, t) = 0)
  (hKt₀ : ∀ᶠ s in atBot, ∀ t, Kt (s, t) = H₀ t) (hKt₁ : ∀ᶠ s in atTop, ∀ t, Kt (s, t) = H₁ t)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry H₁))
  (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u) (hup : ∀ z, u (z + (0, 1)) = u z)
  (hfl₀ : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J (s, t) (u (s, t))) (σ.perturbedMFDeriv Ks Kt u (s, t)).toLinearMap)
  (hfl₁ : ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J (s, t) (u (s, t))) (σ.perturbedMFDeriv Ks Kt u (s, t)).toLinearMap)
  (hus₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto
    (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
    (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀.val t, 0⟩))
  (hus₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto
    (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
    (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁.val t, 0⟩))
include hσ hF hn hJω hJ hJ₀ hJ₁ hJp hKtp hJJ₀ hJJ₁ hKs₀ hKs₁ hKt₀ hKt₁ hH₀ hH₁ hu hup hfl₀ hfl₁ hus₀
  hus₁

/-- **Unitary frames in which the ends of a Floer cylinder converge to orbits.** Let `(M, σ)` be a
symplectic manifold and `F` a complex inner product space of the real dimension of `M`. Let `u` be a
`Cⁿ` map of the cylinder into `M`, for `4 ≤ n ≤ ∞`, `J` compatible almost complex structures of
class `Cⁿ` near the graph of `u`, and `Ks ds + Kt dt` a perturbation, with `u`, `J` and `Kt`
one-periodic in `t`. Let `J` and the perturbation be far out on the ends `J₀(t)`, `H₀ dt` and
`J₁(t)`, `H₁ dt`, for `J₀`, `J₁` of class `Cⁿ` and `H₀`, `H₁` of class `Cⁿ⁺²`. Suppose that far
out `u` solves the Floer equation, and that it converges to one-periodic orbits `x₀` and `x₁` with
`∂_s u → 0`. Then there is a `Cⁿ` unitary frame `χ` along `u` for which both ends are ends
converging to an orbit in the sense of `TauCeti.Floer.IsUnitaryOrbitEnd`, for frames near the
orbits which are `Cⁿ` at the points of the orbits. The orbits need be neither contractible nor
nondegenerate. -/
theorem exists_isUnitaryCylinderFrame_isUnitaryOrbitEnd :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)) (Θ₀ Θ₁ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y)
      (Ψ₀ Ψ₁ : ℝ → F →L[ℝ] E),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      IsUnitaryCylinderFrame σ J u χ ∧
      IsUnitaryOrbitEnd σ J Ks Kt u χ atBot H₀ J₀ x₀.val Θ₀ Ψ₀ ∧
      IsUnitaryOrbitEnd σ J Ks Kt u χ atTop H₁ J₁ x₁.val Θ₁ Ψ₁ ∧
      (∀ t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent n
        (fun p : ℝ × M ↦ (⟨p.2, Θ₀ p.1 p.2 v⟩ : TangentBundle I M)) (t, x₀.val t)) ∧
      ∀ t v, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent n
        (fun p : ℝ × M ↦ (⟨p.2, Θ₁ p.1 p.2 v⟩ : TangentBundle I M)) (t, x₁.val t) := by
  have h14 : (1 : WithTop ℕ∞) ≤ n :=
    (by norm_num : (1 : WithTop ℕ∞) ≤ 4).trans (WithTop.coe_le_coe.2 hn)
  have hX {H : ℝ → M → ℝ} (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry H)) :
      Continuous (fun p : ℝ × M ↦
        (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)) :=
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      (hH.of_le (by rw [one_add_one_eq_two]; exact le_add_self))).continuous
  obtain ⟨χ, Θ₀, Θ₁, Ψ₀, Ψ₁, hχs, hχ, ⟨hΘ₀, hΘ₀s, hχ₀⟩, hΘ₁, hΘ₁s, hχ₁⟩ :=
    hσ.exists_isUnitaryCylinderFrame_isUnitaryOrbitFrame (F := F) hn hF
      (periodic_of_eventually_eq hKtp hKt₀) (periodic_of_eventually_eq hKtp hKt₁) hH₀ hH₁ hJω hJp hJ
      hJ₀ hJ₁ hJJ₀ hJJ₁ hu hup (fun t ht ↦ Bundle.tendsto_base_of_tendsto_mk (hus₀ t ht))
      fun t ht ↦ Bundle.tendsto_base_of_tendsto_mk (hus₁ t ht)
  have hud := hu.mdifferentiable (zero_lt_one.trans_le h14).ne'
  exact ⟨χ, Θ₀, Θ₁, Ψ₀, Ψ₁, hχs, hχ,
    .of_floer hJJ₀ (fun t _ ↦ (hJ₀ _).of_le h14) hKs₀ hKt₀ (hX hH₀) hud hfl₀ hus₀ hΘ₀ hχ₀,
    .of_floer hJJ₁ (fun t _ ↦ (hJ₁ _).of_le h14) hKs₁ hKt₁ (hX hH₁) hud hfl₁ hus₁ hΘ₁ hχ₁, hΘ₀s,
    hΘ₁s⟩

/-- **The linearized operator of a Floer cylinder is Fredholm, and onto after finitely many
Hamiltonian variations.** Let `u` be a map of the cylinder into a symplectic manifold as in
`TauCeti.SmoothTwoForm.IsSymplectic.exists_isUnitaryCylinderFrame_isUnitaryOrbitEnd`, converging to
nondegenerate one-periodic orbits, not necessarily contractible, for a perturbation which is
one-periodic in `t` and of class `C²` near the graph of `u`. Then there is a `Cⁿ` unitary frame `χ`
along `u` such that for every `2 ≤ p < ∞` the linearized Floer operator
`D_u : W^{1,p}(ℝ × S¹, F) → L^p(ℝ × S¹, F)`, read in `χ` for a torsion-free connection,

* is Fredholm;
* becomes onto when finitely many Hamiltonian variations `y₁, …, y_N` supported in `W` are added,
  for every nonempty open subset `O` of the open strip `ℝ × (0, 1)` and every neighbourhood `W` of
  the graph of `u` over `O`: the map `(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` is onto. -/
theorem exists_isUnitaryCylinderFrame_isFredholm_and_surjective_coprod
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hKsp : ∀ z, Ks (z + (0, 1)) = Ks z)
    (hKs : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Kt) (z, u z))
    (hx₀ : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x₀.val 0))
    (hx₁ : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x₁.val 0)) :
    ∃ χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      IsUnitaryCylinderFrame σ J u χ ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p ≠ ∞ →
        let D := (jetOperator p stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
          (CylinderSobolev.W1p F p).subtypeL
        D.IsFredholm ∧
        ∀ (O : Set (ℝ × ℝ)) (W : Set ((ℝ × ℝ) × M)), IsOpen O → O.Nonempty →
          O ⊆ univ ×ˢ Ioo (0 : ℝ) 1 → (∀ z ∈ O, W ∈ 𝓝 (z, u z)) →
          ∃ (N : ℕ) (y : Fin N → Lp F p stripMeasure),
            (∀ i, y i ∈ σ.frameHamiltonianVariationsOn (univ ×ˢ Icc (0 : ℝ) 1) p
              (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) W) ∧
            Surjective (D.coprod (Fintype.linearCombination ℝ y).toContinuousLinearMap) := by
  have h14 : (1 : WithTop ℕ∞) ≤ n :=
    (by norm_num : (1 : WithTop ℕ∞) ≤ 4).trans (WithTop.coe_le_coe.2 hn)
  have h36 : (3 : WithTop ℕ∞) ≤ n + 2 :=
    le_add_right ((by norm_num : (3 : WithTop ℕ∞) ≤ 4).trans (WithTop.coe_le_coe.2 hn))
  obtain ⟨χ, Θ₀, Θ₁, Ψ₀, Ψ₁, hχs, hχ, h₀, h₁, -, -⟩ :=
    exists_isUnitaryCylinderFrame_isUnitaryOrbitEnd (F := F) hσ hF hn hJω hJ hJ₀ hJ₁ hJp hKtp hJJ₀
      hJJ₁ hKs₀ hKs₁ hKt₀ hKt₁ hH₀ hH₁ hu hup hfl₀ hfl₁ hus₀ hus₁
  have hJ' z := (hJ z).of_le h14
  exact ⟨χ, hχs, hχ, fun p _ hp2 hpt ↦
    ⟨hχ.isFredholm_jetOperator_floerFrameConformalJetCoeff hσ.isNondegenerate cov htor hJ' hKs hKt
      hJp hKsp hKtp (hH₀.of_le h36) (hH₁.of_le h36) hx₀ hx₁ h₀ h₁ hp2 hpt,
    fun O W hO hOne hOS hW ↦ hχ.exists_surjective_coprod_frameHamiltonianVariationsOn
      hσ.isNondegenerate cov htor hJ' hKs hKt hJp hKsp hKtp (hH₀.of_le h36) (hH₁.of_le h36) hx₀ hx₁
      h₀ h₁ hp2 hpt hO hOne hOS hW⟩⟩

end PeriodicOrbit

/-! ### Contractible orbits -/

section ContractibleOrbit

variable {M : Type} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1} {n : ℕ∞}

/-- **The index of the linearized operator of a Floer cylinder, without a choice of frame.** Let `u`
be a map of the cylinder into a symplectic manifold as in
`TauCeti.SmoothTwoForm.IsSymplectic.exists_isUnitaryCylinderFrame_isUnitaryOrbitEnd`, converging to
contractible nondegenerate one-periodic orbits `x₀` as `s → -∞` and `x₁` as `s → ∞` of smooth
Hamiltonians, for a perturbation which is one-periodic in `t` and of class `C²` near the graph of
`u`. Then there is a `Cⁿ` unitary frame `χ` along `u` in which the linearized Floer operator
`D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)`, for a torsion-free connection, is Fredholm. In this one
frame, for all cap classes `κ₀` of `x₀` and `κ₁` of `x₁`, its index is
`μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c₁(A)`, where `A` is the class of the period group by which `κ₀` differs
from the cap of `x₀` obtained by following `κ₁` along `u`, `c₁(A)` is the value on `A` of a
homomorphism `c` on `H₂(M; ℤ)` which is the first Chern number of `σ` on spherical classes (the
hypothesis `hc`), and `μ` is the grading of capped orbits (`TauCeti.Floer.CappedOrbit.grading`). -/
theorem exists_isUnitaryCylinderFrame_isFredholm_and_index_eq
    (hσ : σ.IsSymplectic) (hF : finrank ℝ F = finrank ℝ E) (hn : 4 ≤ n)
    (hJω : ∀ z y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (J z y))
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
    (hJp : ∀ z, J (z + (0, 1)) = J z) (hKsp : ∀ z, Ks (z + (0, 1)) = Ks z)
    (hKtp : ∀ z, Kt (z + (0, 1)) = Kt z)
    (hJJ₀ : ∀ᶠ s in atBot, ∀ t, J (s, t) = J₀ t) (hJJ₁ : ∀ᶠ s in atTop, ∀ t, J (s, t) = J₁ t)
    (hKs₀ : ∀ᶠ s in atBot, ∀ t, Ks (s, t) = 0) (hKs₁ : ∀ᶠ s in atTop, ∀ t, Ks (s, t) = 0)
    (hKt₀ : ∀ᶠ s in atBot, ∀ t, Kt (s, t) = H₀ t) (hKt₁ : ∀ᶠ s in atTop, ∀ t, Kt (s, t) = H₁ t)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u) (hup : ∀ z, u (z + (0, 1)) = u z)
    (hfl₀ : ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (s, t) (u (s, t))) (σ.perturbedMFDeriv Ks Kt u (s, t)).toLinearMap)
    (hfl₁ : ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (s, t) (u (s, t))) (σ.perturbedMFDeriv Ks Kt u (s, t)).toLinearMap)
    (hus₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto
      (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀.val t, 0⟩))
    (hus₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto
      (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁.val t, 0⟩))
    (hKs : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Kt) (z, u z))
    (hx₀ : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x₀.val 0))
    (hx₁ : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x₁.val 0))
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree) :
    ∃ χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : (ℝ × ℝ) × F ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      IsUnitaryCylinderFrame σ J u χ ∧
      let D := (jetOperator 2 stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
        (CylinderSobolev.H1 F).subtypeL
      D.IsFredholm ∧ ∀ (κ₀ : OrbitCapClass ω c x₀) (κ₁ : OrbitCapClass ω c x₁),
        D.index =
          CappedOrbit.grading
              (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₁) hσ
              (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
              (fun t ↦ (hH₁.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
              hc ⟨x₁, κ₁⟩ -
            CappedOrbit.grading
              (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₀) hσ
              (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
              (fun t ↦ (hH₀.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
              hc ⟨x₀, κ₀⟩ +
            2 * PeriodGroup.chern _ _ (κ₀ -ᵥ OrbitCapClass.transportAlong
              (cylinderLoopHomotopy hu.continuous (fun s ↦ by simpa using (hup (s, 0)).symm)
                (tendsto_cylinderLoops_of_tendsto hu.continuous
                  fun t ht ↦ Bundle.tendsto_base_of_tendsto_mk (hus₀ t ht))
                (tendsto_cylinderLoops_of_tendsto hu.continuous
                  fun t ht ↦ Bundle.tendsto_base_of_tendsto_mk (hus₁ t ht))) κ₁) := by
  have h14 : (1 : WithTop ℕ∞) ≤ n :=
    (by norm_num : (1 : WithTop ℕ∞) ≤ 4).trans (WithTop.coe_le_coe.2 hn)
  have h6 : (n : WithTop ℕ∞) + 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    (WithTop.coe_le_coe.2 (le_top : n + 2 ≤ ⊤)).trans_eq' (by simp)
  have h3 : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤)
  obtain ⟨χ, Θ₀, Θ₁, Ψ₀, Ψ₁, hχs, hχ, h₀, h₁, -, -⟩ :=
    exists_isUnitaryCylinderFrame_isUnitaryOrbitEnd (F := F)
      (x₀ := ⟨x₀.val, contractiblePeriodicSolutions_subset x₀.property⟩)
      (x₁ := ⟨x₁.val, contractiblePeriodicSolutions_subset x₁.property⟩)
      hσ hF hn hJω hJ hJ₀ hJ₁ hJp hKtp hJJ₀ hJJ₁ hKs₀ hKs₁ hKt₀ hKt₁ (hH₀.of_le h6) (hH₁.of_le h6)
      hu hup hfl₀ hfl₁ hus₀ hus₁
  have hJ' z := (hJ z).of_le h14
  exact ⟨χ, hχs, hχ, hχ.isFredholm_jetOperator_floerFrameConformalJetCoeff
      (x₀ := ⟨x₀.val, contractiblePeriodicSolutions_subset x₀.property⟩)
      (x₁ := ⟨x₁.val, contractiblePeriodicSolutions_subset x₁.property⟩) hσ.isNondegenerate cov htor
      hJ' hKs hKt hJp hKsp hKtp (hH₀.of_le h3) (hH₁.of_le h3) hx₀ hx₁ h₀ h₁ le_rfl (by simp),
    hχ.index_jetOperator_floerFrameConformalJetCoeff hσ hc cov htor hJ' hKs hKt hJp hKsp hKtp hH₀
      hH₁ hx₀ hx₁ h₀ h₁⟩

end ContractibleOrbit

end TauCeti.SmoothTwoForm.IsSymplectic
