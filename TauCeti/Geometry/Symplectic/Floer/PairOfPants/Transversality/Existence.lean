/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore

/-!
# Existence of regular data for the pair-of-pants product

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}` let `K` be a perturbation which is
`H_q(t) dt` far out on every end `q`, and `J(z, x)` compatible almost complex structures which there
depend only on `t` and `x`. The matrix of the pair-of-pants product
(`TauCeti.SymplecticForm.pairOfPantsMatrix`) counts Floer pairs of pants in a compact set `B`. Its
entries are true counts if the linearized operators of all Floer pairs of pants in `B`, and of all
nonstationary connecting trajectories in `B` at the ends, are onto. This file achieves the first
condition by perturbing `K` over a compact part of `S`, under the standing assumptions of the
product: smooth data, ends whose Hamiltonian vector fields are globally Lipschitz, and nondegenerate
one-periodic orbits in `B`. The second condition is a hypothesis on the ends, which the perturbation
does not change. Below, `(J, K)` is called *regular for pairs of pants* if it satisfies the first.

* **Density.** Let `C ⊆ S × F` be a compact set whose interior contains `{z₀} × B` for some
  `z₀ ∈ S`. Arbitrarily close to `0` in the `C^∞` topology there are functions `h` supported in `C`
  for which `(J, K + h ds)` is regular for pairs of pants
  (`frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_pairOfPants`, in the
  namespace `TauCeti.SymplecticForm`). One `h` serves for solutions with all asymptotic orbits, all
  energies and all indices.
* **Existence.** For any nonempty open set `O ⊆ S` there are data `(J, K')` with the same ends that
  are regular for pairs of pants, where `K' - K` is smooth with compact support in `O × F`
  (`exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants`).
* **Counts.** If the ends satisfy the second condition, then for such a `K'` the Floer pairs of
  pants whose asymptotic orbits have degrees `deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F` are finite in
  number (`exists_perturbation_forall_finite_image_domRestrict_floerPairsOfPantsWithEnds`).

The ends stay fixed because a function supported in a compact subset of `S × F` vanishes beyond some
height on every end
(`TauCeti.Floer.exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm`).

The density statement is the case of a constant family in
`TauCeti.SymplecticForm.frequently_nhds_zero_forall_surjective_floerPairOfPantsExtendedOperator`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on generic regularity by Hamiltonian perturbations.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Section 8.3.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Filter Set Function Topology MeasureTheory TopologicalSpace
open TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.Floer
open TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Distributions

namespace TauCeti.SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : Puncture → ℝ≥0}

section Existence

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))

include hω hKH hH hB hKs hKt hJ hJc

/-- **Data that are regular for pairs of pants exist arbitrarily close to given data.** Let `K` be a
perturbation on the pair of pants `S = ℂ ∖ {0, 1}` which is `H_q(t) dt` beyond the height `T₀` on
every end `q`, for one-periodic Hamiltonians `H_q` on a complex inner product space `F` with
`ω = Im ⟪·, ·⟫`, and let `J(z, x)` be almost complex structures compatible with `ω` which beyond
`T₀`, read in the positive end charts, are `J_r(t, x)`; both are smooth on `S × F`. Suppose that the
suspended Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz, and that their
one-periodic orbits in the compact set `B` are nondegenerate.

Let `C ⊆ S × F` be a compact set whose interior contains `{z₀} × B` for a point `z₀ ∈ S`. Then every
neighbourhood of `0` in the space of smooth functions supported in `C`, for the `C^∞` topology,
contains an `h` such that the data `(J, K + h ds)` are regular for pairs of pants: for every Floer
pair of pants `u` in `B` for these data, of any energy, with any actions at the ends and of any
index, the linearized operator `D_u` on `W^{1,2}` is onto. -/
theorem frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_pairOfPants
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {C : Compacts ((ℝ × ℝ) × F)} (hCS : (C : Set ((ℝ × ℝ) × F)) ⊆ thricePuncturedSphereReal ×ˢ univ)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ thricePuncturedSphereReal)
    (hC : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F))) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ E a, ∀ u ∈ ω.floerPairsOfPants
      (fun w x ↦ K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) J H B E a,
        Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1 + h (z, x))
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  -- The constant family over `ℝ` is regular at a parameter if and only if the datum is regular.
  refine (frequently_nhds_zero_forall_surjective_floerPairOfPantsExtendedOperator (P := ℝ)
    (K := fun _ ↦ K) (J := fun _ ↦ J) (χ := fun _ ↦ 1) hω isOpen_univ (fun _ _ ↦ hKH) hH hB
    (fun _ _ ↦ hJeq) hL hnd (hKs.comp_prodMap_snd univ) (hKt.comp_prodMap_snd univ)
    (hJ.comp_prodMap_snd univ) (fun _ _ ↦ hJc) contDiffOn_const hCS hz₀ hC
    (by simp)).mono fun h hh E a u hu ↦ ?_
  have h' := hh 0 (mem_univ _) E a u (by simpa only [one_mul] using hu)
  rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_const,
    ContinuousLinearMap.coe_comp] at h'
  simpa using h'.of_comp

/-- **Data that are regular for pairs of pants exist.** Let the data `K`, `H_q`, `J`, `J_q` and `B`
be as for the pair-of-pants product: `K` is `H_q(t) dt` and `J(z, x)` is `J_q(t, x)` beyond the
height `T₀` on every end `q`, both are smooth on `S × F` for `S = ℂ ∖ {0, 1}`, `J` is compatible
with `ω = Im ⟪·, ·⟫`, the suspended Hamiltonian vector fields of the `H_q` are globally Lipschitz,
and the one-periodic orbits of the `H_q` in the compact set `B` are nondegenerate. Then for every
nonempty open set `O ⊆ S` there is a perturbation `K' = K + h ds`, for a smooth function `h` with
compact support in `O × F`, which satisfies the same assumptions, with the same `H_q` and a larger
height `T₁`, and for which the linearized operator on `W^{1,2}` of every Floer pair of pants in `B`
for `(J, K')` is onto. -/
theorem exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
    (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal) :
    ∃ (K' : ℂ → F → ℂ →L[ℝ] ℝ) (h : (ℝ × ℝ) × F → ℝ) (T₁ : ℝ),
      (∀ w x, K' w x = K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ O ×ˢ univ ∧ T₀ ≤ T₁ ∧
      (∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
        K' w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
        (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (thricePuncturedSphereReal ×ˢ univ) ∧
      ∀ E a, ∀ u ∈ ω.floerPairsOfPants K' J H B E a,
        Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  obtain ⟨z₀, hz₀⟩ := hOne
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  obtain ⟨R, hR⟩ := hB.isBounded.subset_ball 0
  let C : Compacts ((ℝ × ℝ) × F) :=
    ⟨Metric.closedBall z₀ ε ×ˢ Metric.closedBall 0 R,
      (isCompact_closedBall z₀ ε).prod (isCompact_closedBall 0 R)⟩
  have hCO : (C : Set ((ℝ × ℝ) × F)) ⊆ O ×ˢ univ := prod_mono hεO (subset_univ _)
  have hCS := hCO.trans (prod_mono_left hOS)
  have hCi (y : F) (hy : y ∈ B) : (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F)) := by
    rw [Compacts.coe_mk, interior_prod_eq]
    exact ⟨Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hε),
      Metric.ball_subset_interior_closedBall (hR hy)⟩
  have hHs (r) := (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt).of_le
    (show (2 : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  obtain ⟨h, hh⟩ :=
    (frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_pairOfPants hω hKH hH hB
      hKs hKt hJ hJc (Je := fun r t ↦ Je r (r.endSign * t)) hJeq
      (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
      (fun r _ ↦
        isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
          (hHs r) (hH r) (hL r) _ (hnd r)) hCS (hOS hz₀) hCi).exists
  obtain ⟨T₁, hT, hT₁⟩ :=
    exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn
      (O := (univ : Set ℝ)) (K := fun _ ↦ K) (χ := fun _ ↦ 1) (fun _ _ ↦ hKH)
      (hKs.comp_prodMap_snd univ) (hKt.comp_prodMap_snd univ) contDiffOn_const hCS
  obtain ⟨hKH', hKs', hKt'⟩ := hT₁ h
    (fun _ w x ↦ K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) (by simp)
  have h0 : MapsTo (Prod.mk (0 : ℝ)) thricePuncturedSphereReal
      (univ ×ˢ thricePuncturedSphereReal) := fun _ ↦ mk_mem_prod (mem_univ _)
  exact ⟨_, h, T₁, fun _ _ ↦ rfl, h.contDiff, h.hasCompactSupport, h.tsupport_subset.trans hCO, hT,
    hKH' 0 (mem_univ _), hKs'.comp_prodMap_prodMk_right h0, hKt'.comp_prodMap_prodMk_right h0,
    fun E a u hu ↦ by simpa using hh E a u hu⟩

/-- **The entries of the pair-of-pants product are counts after a perturbation.** Let the data be as
in `exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants`, and suppose
that the ends are regular: the linearized operator of every nonstationary connecting trajectory in
`B` for `(H_q, J_q)` is surjective, for every end `q`. Then for every nonempty open set `O ⊆ S`
there is a perturbation `K'`, equal to `K` over the complement of a compact subset of `O`, for which
there are only finitely many Floer pairs of pants in `B` with inputs `x_0` and `x_1` and output
`x_∞` whenever `deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F`. -/
theorem exists_perturbation_forall_finite_image_domRestrict_floerPairsOfPantsWithEnds
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
    (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
    (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H r w.2) v))
    {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal) :
    ∃ K' : ℂ → F → ℂ →L[ℝ] ℝ,
      (∃ C ⊆ O, IsCompact C ∧ ∀ z ∉ C, K' (Complex.equivRealProdCLM.symm z) =
        K (Complex.equivRealProdCLM.symm z)) ∧
      ∀ x : ∀ r, ω.periodicOrbitsIn (H r) B,
        floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) =
          floerDegree (hHs inf) (x inf) + Module.finrank ℂ F →
        (thricePuncturedSphereReal.domRestrict ''
          ω.floerPairsOfPantsWithEnds K' J positiveEndChart x).Finite := by
  obtain ⟨K', h, T₁, hK', -, hhc, hhO, hT, hKH', hKs', hKt', hreg⟩ :=
    exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants hω hKH hH hB hKs
      hKt hJ hJc hJeq hL hnd hO hOne hOS
  refine ⟨K', ⟨Prod.fst '' tsupport h, ?_, hhc.isCompact.image continuous_fst, fun z hz ↦ ?_⟩,
    fun x hx ↦ finite_image_domRestrict_floerPairsOfPantsWithEnds (hHs := hHs) hω hKH' hH hB
      (fun r ζ hζ ↦ hJeq r ζ (hT.trans hζ)) hL hnd hKs' hKt' hJ hJc hreg hregC hx⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hhO hp).1
  · ext1 x
    have h0 : h (z, x) = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hz ⟨_, h', rfl⟩
    rw [hK', perturbationOfComponents_eq (L := 0) (by simpa using h0) (by simp), add_zero]

end Existence

end TauCeti.SymplecticForm
