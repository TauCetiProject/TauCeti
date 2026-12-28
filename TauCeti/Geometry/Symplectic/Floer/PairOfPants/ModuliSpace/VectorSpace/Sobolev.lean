/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Sobolev.Conformal.Decay
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.EnergyBound
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Perturbation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# The moduli space of Floer pairs of pants as a set of weak solutions in `W^{1,p}`

Let `w` be a Floer pair of pants in a compact subset `B` of a symplectic vector space `(V, ω)`,
converging to nondegenerate orbits `y_r` at the ends. The maps of finite energy with the same ends
form the moduli space `TauCeti.SymplecticForm.floerPairOfPantsSpace`, with the topology of locally
uniform convergence on `S = ℂ ∖ {0, 1}`. This file identifies it, for `2 < p < ∞`, with a subspace
of the Sobolev space `W^{1,p}_0(S, V)` of the cylindrical metric: sending `u` to the class of
`u - w` is a homeomorphism onto the set of the `x = (ξ, ξ_s, ξ_t)` for which `w + ξ` takes values in
`B` and solves the Floer equation weakly
(`TauCeti.SymplecticForm.exists_isEmbedding_floerPairOfPantsSpace`). The implicit function theorem
describes the weak solutions near `w` when its linearized operator is onto, so this gives charts of
the moduli space.

The class of `u - w` lies in `W^{1,p}_0(S, V)` because both maps converge exponentially to the same
orbits, and it depends continuously on `u` because pointwise convergence of pairs of pants with the
same ends implies convergence in `W^{1,p}`
(`TauCeti.SymplecticForm.tendsto_eLpNorm_orthonormalJet_sub_of_forall_tendsto`). Conversely, a weak
solution `w + ξ` is an element of the moduli space
(`TauCeti.SymplecticForm.exists_add_continuousValue_mem_floerPairsOfPants`), and depends
continuously on `x` by the Sobolev embedding `W^{1,p} ⊂ C⁰`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on moduli spaces as zero sets of Fredholm
  sections.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

omit [FiniteDimensional ℝ V] in
/-- The orthonormal jets for the cylindrical weight of two maps which agree on `S = ℂ ∖ {0, 1}`
agree almost everywhere. -/
private theorem ae_eq_orthonormalJet_of_eqOn {ξ η : ℝ × ℝ → V}
    (h : EqOn ξ η thricePuncturedSphereReal) :
    orthonormalJet cylindricalWeight ξ
      =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
        orthonormalJet cylindricalWeight η := by
  have hS := isOpen_thricePuncturedSphereReal
  filter_upwards [ae_areaMeasure_mem (ρ := cylindricalWeight) hS.measurableSet] with z hz
  rw [orthonormalJet_apply, orthonormalJet_apply, h hz,
    (eventuallyEq_of_mem (hS.mem_nhds hz) h).fderiv_eq]

/-- The map `u ↦ u - w` from the moduli space to `W^{1,p}_0(S, V)` is defined and continuous, under
the hypotheses of `TauCeti.SymplecticForm.exists_isEmbedding_floerPairOfPantsSpace`. -/
private theorem exists_continuous_ae_eq_orthonormalJet_sub
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {y : Puncture → ℝ → V} {w : ℝ × ℝ → V}
    (hw : ∃ E, w ∈ ω.floerPairsOfPants K J H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ∃ Ψ : ω.floerPairOfPantsSpace K J H B y → W1p V thricePuncturedSphereReal cylindricalWeight p,
      Continuous Ψ ∧ ∀ f, ∀ u : ℝ × ℝ → V, (∀ z : thricePuncturedSphereReal, f.val z = u z) →
        (Ψ f : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
          =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (u - w) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hS := isOpen_thricePuncturedSphereReal
  have : LocallyCompactSpace thricePuncturedSphereReal := hS.locallyCompactSpace
  set a : Puncture → ℝ := fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)
  have hsm {E : ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a) :=
    (contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hu).of_le
      (hle (n := 2))
  -- All these maps satisfy the same energy bound `E`.
  obtain ⟨E, hE₀, hE⟩ := exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction (J := J)
    hKH hH hB hJt (hKs.of_le (hle (n := 1))) (hKt.of_le (hle (n := 1))) a
  obtain ⟨E₁, hw⟩ := hw
  choose u hfu hu huy using fun f : ω.floerPairOfPantsSpace K J H B y ↦
    mem_floerPairOfPantsSpace.1 f.property
  choose E₂ hu using hu
  have huE (f) : u f ∈ ω.floerPairsOfPants K J H B E a :=
    hE (u f) (hsm (hu f)) (mapsTo_of_mem_floerPairsOfPants (hu f))
      (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants (hu f))
      (tendsto_hamiltonianAction_of_mem_floerPairsOfPants (hu f))
  have hj (f) := memLp_orthonormalJet_sub_of_mem_floerPairsOfPants hKH hH hB hJt hJeq hL hnd hKs hKt
    hJ hpt (hu f) hw (huy f) hwy
  refine ⟨fun f ↦ ⟨(hj f).toLp _, toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt
    ((hsm (hu f)).sub (hsm hw)) (hj f)⟩, ?_, fun f v hfv ↦ (hj f).coeFn_toLp.trans
      (ae_eq_orthonormalJet_of_eqOn fun z hz ↦ ?_)⟩
  · -- Pairs of pants converging locally uniformly converge in `W^{1,p}`.
    refine Continuous.subtype_mk (continuous_iff_seqContinuous.2 fun f g hfg ↦ ?_) _
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ hj (f n)) _ (hj g)).2 ?_
    refine (tendsto_eLpNorm_orthonormalJet_sub_of_forall_tendsto hKH hH hB hJt hJeq hL hnd hKs hKt
      hJ hpt hE₀ (fun n ↦ huE (f n)) (huE g) fun z hz ↦ ?_).congr fun n ↦ eLpNorm_congr_ae ?_
    · have h := ((ContinuousEvalConst.continuous_eval_const (⟨z, hz⟩ :
        thricePuncturedSphereReal)).comp continuous_subtypeVal).tendsto g |>.comp hfg
      rw [← hfu g ⟨z, hz⟩]
      exact h.congr fun n ↦ hfu (f n) ⟨z, hz⟩
    · filter_upwards [ae_areaMeasure_mem (ρ := cylindricalWeight) hS.measurableSet] with z hz
      have hd (f) := ((hsm (hu f)).contDiffAt (hS.mem_nhds hz)).differentiableAt two_ne_zero
      have hdw := ((hsm hw).contDiffAt (hS.mem_nhds hz)).differentiableAt two_ne_zero
      simp only [Pi.sub_apply, orthonormalJet_apply, fderiv_sub (hd _) (hd _),
        fderiv_sub (hd _) hdw, sub_apply, Prod.mk_sub_mk, ← smul_sub, sub_sub_sub_cancel_right]
  · simp only [Pi.sub_apply, ← hfu f ⟨z, hz⟩, hfv ⟨z, hz⟩]

/-- **The moduli space of Floer pairs of pants is a set of weak solutions in `W^{1,p}`.** Let the
data be as in `TauCeti.SymplecticForm.exists_add_continuousValue_mem_floerPairsOfPants`, with every
`1`-periodic orbit in the compact set `B` of the Hamiltonians at the ends nondegenerate, and let
`2 < p < ∞`. Let `w` be a Floer pair of pants in `B` of finite energy whose loops converge uniformly
to `y_r` along every end `r`. Then `u ↦ u - w` is a homeomorphism from the moduli space of such
maps, with the topology of locally uniform convergence on `S = ℂ ∖ {0, 1}`, onto the set of the
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(S, V)` for which `w + ξ` takes values in `B` on `S` and solves the
Floer equation in the orthonormal frame almost everywhere. -/
theorem exists_isEmbedding_floerPairOfPantsSpace
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {y : Puncture → ℝ → V} {w : ℝ × ℝ → V}
    (hw : ∃ E, w ∈ ω.floerPairsOfPants K J H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ∃ Ψ : ω.floerPairOfPantsSpace K J H B y → W1p V thricePuncturedSphereReal cylindricalWeight p,
      IsEmbedding Ψ ∧
      (∀ f, ∀ z : thricePuncturedSphereReal,
        continuousValue p hasBoundedGeometry_cylindricalWeight (Ψ f) z = f.val z - w z) ∧
      range Ψ = {x | (∀ z ∈ thricePuncturedSphereReal,
          w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z ∈ B) ∧
        ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
          (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p
              (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
            (J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z)).toLinearMap
              ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p
                (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z
            (w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) = 0} := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hS := isOpen_thricePuncturedSphereReal
  have hρ := hasBoundedGeometry_cylindricalWeight
  have hsm {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a) :=
    (contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hu).of_le
      (hle (n := 1))
  obtain ⟨Ψ, hΨ, hΨj⟩ := exists_continuous_ae_eq_orthonormalJet_sub hKH hH hB hJt hJeq hL hnd hKs
    hKt hJ hpt hw hwy
  obtain ⟨E, hw⟩ := hw
  have hev (f) (z : thricePuncturedSphereReal) : continuousValue p hρ (Ψ f) z = f.val z - w z := by
    obtain ⟨u, hfu, ⟨E', hu⟩, -⟩ := mem_floerPairOfPantsSpace.1 f.property
    rw [hfu]
    exact eqOn_continuousValue_of_ae_eq hρ hp hpt ((hsm hu).sub (hsm hw)).continuousOn
      ((hΨj f u hfu).mono fun z hz ↦ by rw [hz, orthonormalJet_apply, Pi.sub_apply]) z.property
  -- The inverse, `x ↦ w + ξ`, is continuous.
  let w' : C(thricePuncturedSphereReal, V) := ⟨_, (hsm hw).continuousOn.domRestrict⟩
  let G (x : W1p V thricePuncturedSphereReal cylindricalWeight p) :
      C(thricePuncturedSphereReal, V) := w' + (continuousValue p hρ x).toContinuousMap.restrict _
  have hGx (x) (z : thricePuncturedSphereReal) : G x z = w z + continuousValue p hρ x z := rfl
  have hG : Continuous G := continuous_const.add <|
    (ContinuousMap.continuous_restrict _).comp <| ContinuousMap.continuous_of_continuous_uncurry _
      (((continuousValue p hρ).continuous.comp continuous_fst).eval continuous_snd)
  refine ⟨Ψ, .of_comp hΨ hG ?_, hev, Subset.antisymm ?_ fun x ⟨hxB, hx⟩ ↦ ?_⟩
  · convert IsEmbedding.subtypeVal using 1
    exact funext fun f ↦ ContinuousMap.ext fun z ↦ by simp [hGx, hev]
  · rintro _ ⟨f, rfl⟩
    obtain ⟨u, hfu, ⟨E', hu⟩, -⟩ := mem_floerPairOfPantsSpace.1 f.property
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · rw [hev f ⟨z, hz⟩, add_sub_cancel]
      exact apply_mem_of_mem_floerPairOfPantsSpace f.property _
    · exact ae_floerConformal_add_of_floerOperator_eq_zero hρ hp hpt
        (fun z hz ↦ ((hsm hw).contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero)
        (fun z hz ↦ ((hsm hu).contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero)
        (fun z hz ↦ (ω.floerOperator_eq_zero_iff J _ _ u z).2
          (isComplexLinearMap_of_mem_floerPairsOfPants hu hz)) (hΨj f u hfu)
  · -- A weak solution `w + ξ` is a Floer pair of pants with the same ends.
    obtain ⟨⟨E', hu⟩, huy⟩ := exists_add_continuousValue_mem_floerPairsOfPants hKH hH hB hJt hJeq hL
      hnd hKs hKt hJ hp hpt hw hwy hxB hx
    let f : ω.floerPairOfPantsSpace K J H B y :=
      ⟨G x, (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq (hGx x)).2 ⟨⟨E', hu⟩, huy⟩⟩
    refine ⟨f, Subtype.ext (Lp.ext ?_)⟩
    have hξ : ContDiffOn ℝ 1 (continuousValue p hρ x) thricePuncturedSphereReal :=
      ((hsm hu).sub (hsm hw)).congr fun z _ ↦ (add_sub_cancel_left (w z) _).symm
    refine (hΨj f (fun z ↦ w z + continuousValue p hρ x z) (hGx x)).trans (.trans (.of_eq ?_)
      (ae_eq_orthonormalJet_continuousValue hρ hp hpt x hξ).symm)
    exact congrArg _ (funext fun z ↦ add_sub_cancel_left (w z) _)

end TauCeti.SymplecticForm
