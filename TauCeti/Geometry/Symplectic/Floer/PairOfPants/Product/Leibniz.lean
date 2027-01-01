/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Compactification
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.BrokenCount

/-!
# The Leibniz rule for the mod-two pair-of-pants product

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. The mod-two pair-of-pants product `m`
(`TauCeti.SymplecticForm.pairOfPantsProduct`, for the positive end charts) counts the solutions of
the Floer equation `(du - X_K)^{0,1} = 0` on `S = ℂ ∖ {0, 1}` with values in a compact set `B`. This
file proves that it is a chain map: the Floer differentials `∂` of the data at the three ends
satisfy

  `∂ m(a, b) = m(∂a, b) + m(a, ∂b)`

(`TauCeti.SymplecticForm.floerMatrix_mulVec_pairOfPantsProduct`). Besides the standing assumptions
of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic` there are two conditions:

* **Regularity.** The linearized operators on `W^{1,2}` of the Floer pairs of pants in `B`, and of
  the nonstationary connecting trajectories in `B` at the three ends, are onto.
* **The a priori bound.** The Floer pairs of pants in `B` whose ends have degrees with
  `deg x_0 + deg x_1 ≤ deg x_∞ + n + 1`, that is those of index at most one, and the connecting
  trajectories in `B` between different orbits along which the degree increases by at most one, lie
  in a compact set `B₀` of which `B` is a neighbourhood. For an arbitrary compact set `B` the
  Leibniz rule can fail, since a family of pairs of pants may leave `B`.

The coefficient of `∂ m(a, b) + m(∂a, b) + m(a, ∂b)` at orbits with
`deg x + deg y = deg z + n + 1` is a sum over the ways of breaking a pair of pants at one of its
ends (`TauCeti.SymplecticForm.onceBrokenCount`). Its terms count exactly the once-broken pairs of
pants of `TauCeti.SymplecticForm.BrokenPairOfPantsSpace`
(`TauCeti.SymplecticForm.natCard_brokenPairOfPantsSpace_eq_onceBrokenCount`), where a trajectory at
the output end is reflected, since the positive end chart reverses that end. The same holds for a
trajectory paired with any other kind of configuration that is counted by the orbits at its ends
(`TauCeti.SymplecticForm.natCard_sigma_prod_connectingModuliSpace_eq_onceBrokenCount`). The
once-broken pairs of pants are the boundary points of a compact one-dimensional manifold, so their
number is even
(`TauCeti.SymplecticForm.even_onceBrokenCount_pairOfPantsCount`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product and its compatibility with the differential.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the pair-of-pants product.
* A. Abbondandolo and M. Schwarz, *Floer homology of cotangent bundles and the loop product*,
  Geom. Topol. 14 (2010), 1569–1722, on the pair-of-pants product at the chain level.
-/

public section

open Filter Function Matrix Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Regular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B B₀ : Set F} {L : Puncture → ℝ≥0}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
  (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
  (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
  {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}
  (hreg : ∀ E b, ∀ u ∈ ω.floerPairsOfPants K J H B E b, Surjective
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H r w.2) v))
  (hconf : ∀ X : ∀ r, ω.periodicOrbitsIn (H r) B,
    floerDegree (hHs zero) (X zero) + floerDegree (hHs one) (X one) ≤
      floerDegree (hHs inf) (X inf) + Module.finrank ℂ F + 1 →
    ∀ u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart X, MapsTo u thricePuncturedSphereReal B₀)
  (hconfC : ∀ r (y₀ y₁ : ω.periodicOrbitsIn (H r) B), y₀ ≠ y₁ →
    floerDegree (hHs r) y₁ ≤ floerDegree (hHs r) y₀ + 1 →
    ∀ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v → ∀ z, v z ∈ B₀)

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hreg hregC hconf hconfC

/-- **The a priori bound for once-broken pairs of pants.** For regular data and ends `x_r` with
`deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F + 1`, the degrees of the orbit at which a pair of pants is
broken are such that the a priori bounds apply to its two members. -/
private theorem forall_mem_of_brokenPairOfPantsSpace {X : ∀ r, ω.periodicOrbitsIn (H r) B}
    (hdeg : floerDegree (hHs zero) (X zero) + floerDegree (hHs one) (X one) =
      floerDegree (hHs inf) (X inf) + Module.finrank ℂ F + 1)
    (b : ω.BrokenPairOfPantsSpace K J H (fun r t ↦ Je r (r.endSign * t)) B fun r t ↦
      (X r).val (r.endSign * t)) :
    (∀ z, b.2.2.1.val z ∈ B₀) ∧
      ∀ v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1)
        (fun t ↦ Je b.1 (b.1.endSign * t)) B b.2.1 fun t ↦ (X b.1).val (b.1.endSign * t),
      Quotient.mk _ v = b.2.2.2 → ∀ z, v.val z ∈ B₀ := by
  obtain ⟨q, ⟨y, hyB, hyq⟩, f, m⟩ := b
  obtain ⟨w, hw⟩ := (positiveEndOrbitEquiv q).surjective ⟨y, hyB⟩
  obtain rfl : (fun t ↦ w.val (q.endSign * t)) = y :=
    (coe_positiveEndOrbitEquiv_apply q w).symm.trans (congrArg Subtype.val hw)
  have hwX : w ≠ X q := by
    rintro rfl
    exact hyq rfl
  obtain ⟨u, hfu, hu⟩ := mem_floerPairOfPantsSpace.1 f.property
  rw [update_comp_endSign_mul] at hu
  have huX := mem_floerPairsOfPantsWithEnds_positiveEndChart.2 hu
  have h₁ := floerDegree_add_finrank_le_of_mem_floerPairsOfPantsWithEnds (hHs := hHs) hω hKH hH hB
    hJeq hL hnd hKs hKt hJ hJc huX (hreg _ _ u hu.1.choose_spec)
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hend := contDiff_and_periodic_and_compatible_endData hKH hH hJeq hKs hKt hJ hJc q
  -- The degree increases along the trajectory, in the direction given by the sign of the end.
  have h₂ {a c : ω.periodicOrbitsIn (H q) B} (hac : a ≠ c) {v : ℝ × ℝ → F}
      (hv : ω.IsConnectingTrajectory (H q) (Je q) B a c v) :
      floerDegree (hHs q) a + 1 ≤ floerDegree (hHs q) c := by
    have : Nonempty (ω.ConnectingModuliSpace (H q) (Je q) B a c) := ⟨Quotient.mk _
      ⟨⟨v, hv.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hv⟩⟩
    exact floerDegree_add_one_le hω (hH q) hend.2.2.1 hend.2.2.2 (hL q) (hnd q) (hregC q)
      (hend.1.of_le (hle (n := 3))) (hend.2.1.of_le (hle (n := 2))) hac
  have hv₁ (v : ω.connectingTrajectorySpace (positiveEndHamiltonian H q)
      (fun t ↦ Je q (q.endSign * t)) B (fun t ↦ w.val (q.endSign * t))
      fun t ↦ (X q).val (q.endSign * t)) :=
    isConnectingTrajectory_of_positiveEndHamiltonian (hH q) (isConnectingTrajectory_val v)
  obtain ⟨v₀, -⟩ := Quotient.exists_rep m
  -- The trajectory goes from `w` to `X q` at an input, and from `X q` to `w` at the output.
  cases q <;> simp only [update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne] at h₁
  case zero | one =>
    have h₃ := h₂ hwX ((hv₁ v₀).1 (by simp))
    exact ⟨fun z ↦ hfu z ▸ hconf _ (by simp only [update_self, ne_eq, reduceCtorEq,
      not_false_eq_true, update_of_ne]; omega) u huX z.property, fun v _ ↦
        hconfC _ _ _ hwX (by omega) _ ((hv₁ v).1 (by simp))⟩
  case inf =>
    have h₃ := h₂ hwX.symm ((hv₁ v₀).2 endSign_inf)
    exact ⟨fun z ↦ hfu z ▸ hconf _ (by simp only [update_self, ne_eq, reduceCtorEq,
      not_false_eq_true, update_of_ne]; omega) u huX z.property, fun v _ z ↦ by
        simpa only [neg_neg] using
          hconfC _ _ _ hwX.symm (by omega) _ ((hv₁ v).2 endSign_inf) (-z)⟩

variable (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
  [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)]

include hB₀ hB₀B

/-- **Once-broken pairs of pants are even in number.** Under the assumptions of
`TauCeti.SymplecticForm.floerMatrix_mulVec_pairOfPantsProduct`, if
`deg x + deg y = deg z + dim_ℂ F + 1`, the number of once-broken pairs of pants in `B` with inputs
`x` and `y` and output `z` is even. -/
theorem even_onceBrokenCount_pairOfPantsCount [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]
    {x : ω.periodicOrbitsIn (H zero) B}
    {y : ω.periodicOrbitsIn (H one) B} {z : ω.periodicOrbitsIn (H inf) B}
    (hdeg : floerDegree (hHs zero) x + floerDegree (hHs one) y =
      floerDegree (hHs inf) z + Module.finrank ℂ F + 1) :
    Even (ω.onceBrokenCount Je (ω.pairOfPantsCount K J positiveEndChart) x y z) := by
  let X : ∀ r, ω.periodicOrbitsIn (H r) B := Puncture.rec x y z
  have hX (r : Puncture) := hasDerivAt_comp_endSign_mul_positiveEndHamiltonian (H := H)
    (periodicOrbitsIn.hasDerivAt (X r))
  have hL' (r : Puncture) :=
    lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r)
  have hnd' (r : Puncture) (y : ℝ → F) :=
    isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
      (y := y) (hHs r) (hH r) (hL r) (hL' r) (hnd r)
  have hregEnd (r : Puncture) (y₀ y₁ : ℝ → F) (v : ℝ × ℝ → F)
      (hv : ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (fun t ↦ Je r (r.endSign * t)) B
        y₀ y₁ v) (hns : ∃ s t, v (s, t) ≠ v (0, t)) :=
    hv.surjective_floerSobolevOperator_of_positiveEndHamiltonian hns (hH r)
      (periodic_of_forall_positiveEndChart_eq_endSign_mul r (hJeq r)) (hregC r)
  have hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (continuous_iff_continuousAt.2 fun t ↦ (hX r t).continuousAt) =
        Module.finrank ℂ F + 1 := by
    have h : ((floerDegree (hHs zero) x + floerDegree (hHs one) y : ℤ) : ℝ) =
      (floerDegree (hHs inf) z + Module.finrank ℂ F + 1 : ℤ) := congrArg _ hdeg
    push_cast at h
    rw [sum_orbitConleyZehnderIndex_eq hHs hH hL hnd X]
    simp only [X]
    linarith
  have := finite_brokenPairOfPantsSpace (Je := fun r t ↦ Je r (r.endSign * t)) hω hKH hH hB hJeq
    hL' hnd' hKs hKt hJ hJc hX hreg hregEnd hindex
  rw [← natCard_brokenPairOfPantsSpace_eq_onceBrokenCount hH]
  exact even_natCard_brokenPairOfPantsSpace hω hKH hH hB hJeq hL' hnd' hKs hKt hJ hJc hreg hregEnd
    hX hindex hB₀ hB₀B
    (fun f hf z ↦ by
      obtain ⟨u, hfu, hu⟩ := mem_floerPairOfPantsSpace.1 hf
      exact hfu z ▸ hconf X hdeg.le u
        (mem_floerPairsOfPantsWithEnds_positiveEndChart.2 hu) z.property)
    (forall_mem_of_brokenPairOfPantsSpace hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg hregC hconf
      hconfC (X := X) hdeg)

/-- **The Leibniz rule for the mod-two pair-of-pants product.** Let `K` be equal to `H_q(t) dt`
beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q` with globally Lipschitz suspended
vector fields, and let the structures `J(z, x)` be `J_q(t, x)` there, read in the end chart `φ_q`.
Let the perturbation and `J(z, x)` be smooth on `S × F`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)`
compatible with `ω = Im ⟪·, ·⟫`, and let `B` be a compact set in which the one-periodic orbits of
the `H_q` are nondegenerate. Suppose that:

* the data are regular: the linearized operators on `W^{1,2}` of the Floer pairs of pants in `B`
  (`hreg`), and of the nonstationary connecting trajectories in `B` for `(H_q, J_q)` at every end
  `q` (`hregC`), are onto;
* the Floer pairs of pants in `B` whose ends satisfy `deg x_0 + deg x_1 ≤ deg x_∞ + dim_ℂ F + 1`
  (`hconf`), and the connecting trajectories in `B` between different orbits along which the degree
  increases by at most one (`hconfC`), lie in a compact set `B₀` of which `B` is a neighbourhood.

Then the product `m` which counts the Floer pairs of pants in `B` modulo two satisfies
`∂ m(a, b) = m(∂a, b) + m(a, ∂b)`, for the Floer differentials `∂` of the `(H_q, J_q)`. -/
theorem floerMatrix_mulVec_pairOfPantsProduct (a : ω.periodicOrbitsIn (H zero) B → ZMod 2)
    (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.floerMatrix (Je inf) B (hHs inf) *ᵥ ω.pairOfPantsProduct K J positiveEndChart B hHs a b =
      ω.pairOfPantsProduct K J positiveEndChart B hHs
          (ω.floerMatrix (Je zero) B (hHs zero) *ᵥ a) b +
        ω.pairOfPantsProduct K J positiveEndChart B hHs a
          (ω.floerMatrix (Je one) B (hHs one) *ᵥ b) := by
  classical
  exact (forall_floerMatrix_mulVec_pairOfPantsProduct_eq_iff hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc
    hreg hregC).2 (fun _ _ _ ↦ even_onceBrokenCount_pairOfPantsCount hω hKH hH hB hJeq hL hnd hKs
      hKt hJ hJc hreg hregC hconf hconfC hB₀ hB₀B) a b

end Regular

end TauCeti.SymplecticForm
