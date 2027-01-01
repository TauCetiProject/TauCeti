/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore

/-!
# Regular paths between regular data on the pair of pants

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. A datum on the pair of pants `S = ℂ ∖ {0, 1}` is a smooth perturbation `K` and
smooth almost complex structures `J` compatible with `ω`, which on the ends are given by
one-periodic Hamiltonians `H_q` and almost complex structures `J_q`. The suspended Hamiltonian
vector fields of the `H_q` are assumed to be globally Lipschitz, and all one-periodic orbits of the
`H_q` in a compact set `B ⊆ F` to be nondegenerate. A datum is regular for `B` if the linearized
operators of all Floer pairs of pants in `B` are onto. This file proves that, under these
assumptions, any two regular data `(K_0, J_0)` and `(K_1, J_1)` with the same ends are joined by a
regular path: a smooth family `(K_p, J_p)`, `p ∈ ℝ`, of data with these ends, equal to the given
data at `p = 0` and `p = 1`, for which the extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ` is onto at
every pair of a parameter `p` and a Floer pair of pants `u` in `B` for the data at `p`
(`TauCeti.SymplecticForm.exists_path_forall_surjective_floerPairOfPantsExtendedOperator`).

A single datum in the path need not be regular. The Floer pairs of pants in a regular path, for `p`
in `[0, 1]`, define the operation that compares the pair-of-pants products of the two data
(`TauCeti.SymplecticForm.pairOfPantsFamilyProduct`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on homotopies of the data on a surface.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Definition 3.1.6 and Theorem 3.1.8, on regular homotopies.
-/

public section

open Filter Set Function Topology TopologicalSpace
open TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.Floer
open scoped NNReal Manifold Distributions

namespace TauCeti.SymplecticForm

/-- The affine path from `K₀` to `K₁` is a smooth family of perturbations on the pair of pants
with the common ends of `K₀` and `K₁`. -/
private theorem exists_path_perturbation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K₀ K₁ : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH₀ : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K₀ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH₁ : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K₁ w x = H q (q.endCoord w).im x • q.endAngularForm w) :
    ∃ K : ℝ → ℂ → V → ℂ →L[ℝ] ℝ, K 0 = K₀ ∧ K 1 = K₁ ∧
      (∀ p q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K p w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ∀ v, ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x v)
          (thricePuncturedSphereReal ×ˢ univ) →
        ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x v)
          (thricePuncturedSphereReal ×ˢ univ) →
        ContDiffOn ℝ (⊤ : ℕ∞)
          (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x v))
          ((univ ×ˢ thricePuncturedSphereReal) ×ˢ univ) := by
  refine ⟨fun p w x ↦ (1 - p) • K₀ w x + p • K₁ w x, by simp, by simp, fun p q w x hw ↦ ?_,
    fun v hK₀ hK₁ ↦ ?_⟩
  · beta_reduce
    rw [hKH₀ q w x hw, hKH₁ q w x hw, ← add_smul, sub_add_cancel, one_smul]
  · have hp : ContDiff ℝ (⊤ : ℕ∞) fun r : (ℝ × (ℝ × ℝ)) × V ↦ r.1.1 := contDiff_fst.fst
    refine ((((contDiff_const (c := (1 : ℝ))).sub hp).contDiffOn.mul
      (hK₀.comp_prodMap_snd univ)).add (hp.contDiffOn.mul
        (hK₁.comp_prodMap_snd univ))).congr fun r _ ↦ ?_
    simp [uncurry]

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K₀ K₁ : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J₀ J₁ : ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {L : Puncture → ℝ≥0}

/-- Smooth compatible almost complex structures on the pair of pants with the same ends are joined
by a smooth path of such structures with these ends. -/
private theorem exists_path_almostComplexStructure
    (hJeq₀ : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J₀ (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hJeq₁ : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J₁ (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hJ₀ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J₀ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ₁ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc₀ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J₀ z x))
    (hJc₁ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J₁ z x)) :
    ∃ J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F, J 0 = J₀ ∧ J 1 = J₁ ∧
      (∀ p r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r (r.endSign * ζ.2)) ∧
      (∀ p, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × F ↦
          (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
        ((univ ×ˢ thricePuncturedSphereReal) ×ˢ univ) := by
  obtain ⟨J, hJ0, hJ1, hJe, hJc, hJ⟩ :=
    exists_path_compatible_contDiffOn isOpen_thricePuncturedSphereReal hJc₀ hJc₁ hJ₀ hJ₁
  refine ⟨J, hJ0, hJ1, fun p r ζ hζ ↦ funext fun x ↦ ?_, hJc, hJ⟩
  rw [hJe p _ x (by rw [hJeq₀ r ζ hζ, hJeq₁ r ζ hζ]), hJeq₀ r ζ hζ]

/-- **Regular data on the pair of pants with the same ends are joined by a regular path.** Let
`(K₀, J₀)` and `(K₁, J₁)` be smooth data on the pair of pants `S = ℂ ∖ {0, 1}` with values in a
complex inner product space `F` with `ω = Im ⟪·, ·⟫`. Suppose that beyond the height `T₀` on every
end `q` both perturbations are `H_q(t) dt` and both almost complex structures are `J_q(t, x)`, where
`H_q` is one-periodic with globally Lipschitz suspended Hamiltonian vector field, that `J₀` and `J₁`
are compatible with `ω`, and that the one-periodic orbits of the `H_q` in the compact set `B` are
nondegenerate. Suppose finally that both data are regular: the linearized operator on `W^{1,2}` of
every Floer pair of pants in `B` is onto.

Then there is a smooth family `(K_p, J_p)`, `p ∈ ℝ`, of data with the same ends beyond a height
`T₁ ≥ T₀`, equal to `(K₀, J₀)` at `p = 0` and to `(K₁, J₁)` at `p = 1`, such that the extended
operator `(ξ, μ) ↦ D_{p,u} ξ + S μ` is onto for every `p` and every Floer pair of pants `u` in `B`
for the data at `p`. -/
theorem exists_path_forall_surjective_floerPairOfPantsExtendedOperator
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
    (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
    (hKH₀ : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K₀ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH₁ : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K₁ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKs₀ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt₀ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKs₁ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt₁ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJeq₀ : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J₀ (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hJeq₁ : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J₁ (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hJ₀ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J₀ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ₁ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc₀ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J₀ z x))
    (hJc₁ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J₁ z x))
    (hreg₀ : ∀ E a, ∀ u ∈ ω.floerPairsOfPants K₀ J₀ H B E a,
      Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J₀ z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hreg₁ : ∀ E a, ∀ u ∈ ω.floerPairsOfPants K₁ J₁ H B E a,
      Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ∃ (K : ℝ → ℂ → F → ℂ →L[ℝ] ℝ) (J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F) (T₁ : ℝ),
      ((K 0 = K₀ ∧ J 0 = J₀) ∧ K 1 = K₁ ∧ J 1 = J₁) ∧ T₀ ≤ T₁ ∧
      (∀ p q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
        K p w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      (∀ p r, ∀ ζ : ℝ × ℝ, T₁ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r (r.endSign * ζ.2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
        ((univ ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
        ((univ ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × F ↦
          (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
        ((univ ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
      (∀ p, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x)) ∧
      ∀ p E a, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E a,
        Surjective (ω.floerPairOfPantsExtendedOperator K J p u) := by
  obtain ⟨K, hK0, hK1, hKH, hK⟩ := exists_path_perturbation hKH₀ hKH₁
  obtain ⟨J, hJ0, hJ1, hJeq, hJc, hJ⟩ :=
    exists_path_almostComplexStructure hJeq₀ hJeq₁ hJ₀ hJ₁ hJc₀ hJc₁
  have hKH' (p) (_ : p ∈ univ) := hKH p
  -- The perturbation is multiplied by a function that vanishes at `0` and `1` only.
  let χ (p : ℝ) := p * (1 - p)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_id.mul (contDiff_const.sub contDiff_id)
  -- Any compact neighbourhood of a slice over a point of `S` supports the perturbation.
  obtain ⟨z₀, hz₀⟩ := isConnected_thricePuncturedSphereReal.nonempty
  obtain ⟨C, hCc, hCi, hCS⟩ := exists_compact_between (isCompact_singleton.prod hB)
    (isOpen_thricePuncturedSphereReal.prod isOpen_univ)
    (prod_mono (singleton_subset_iff.2 hz₀) (subset_univ B))
  have hKs := hK 1 hKs₀ hKs₁
  have hKt := hK Complex.I hKt₀ hKt₁
  have hHs (r) := (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH₀ r) (hH r) hKs₀
    hKt₀).of_le (show (2 : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  obtain ⟨h, hh⟩ := (frequently_nhds_zero_forall_surjective_floerPairOfPantsExtendedOperator
    (Je := fun r t ↦ Je r (r.endSign * t)) (C := ⟨C, hCc⟩) hω isOpen_univ hKH' hH hB
    (fun p _ ↦ hJeq p)
    (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
    (fun r _ ↦
      isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
        (hHs r) (hH r) (hL r) _ (hnd r)) hKs hKt hJ (fun p _ ↦ hJc p)
    hχ.contDiffOn hCS hz₀ (fun y hy ↦ hCi ⟨rfl, hy⟩) (by
      intro p _ hp
      obtain rfl | hp := mul_eq_zero.1 hp
      · simpa only [hK0, hJ0] using hreg₀
      · obtain rfl := sub_eq_zero.1 hp
        simpa only [hK1, hJ1] using hreg₁)).exists
  obtain ⟨T₁, hT, hT₁⟩ :=
    exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn hKH' hKs hKt
      hχ.contDiffOn (C := ⟨C, hCc⟩) hCS
  obtain ⟨hKH', hKs', hKt'⟩ := hT₁ h _ fun _ _ _ ↦ rfl
  have hend {p : ℝ} (hp : χ p = 0) : (fun w x ↦ K p w x +
      perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) = K p := by
    ext w x : 2
    rw [perturbationOfComponents_eq (L := 0) (by simp [hp]) (by simp), add_zero]
  exact ⟨_, J, T₁, ⟨⟨(hend (by simp [χ])).trans hK0, hJ0⟩,
    (hend (by simp [χ])).trans hK1, hJ1⟩, hT,
    fun p ↦ hKH' p (mem_univ p), fun p r ζ hζ ↦ hJeq p r ζ (hT.trans hζ), hKs', hKt', hJ, hJc,
    fun p ↦ hh p (mem_univ p)⟩

end TauCeti.SymplecticForm
