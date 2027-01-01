/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family

/-!
# Rigid Floer pairs of pants are finite in number, by index

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a
smooth perturbation `K` which is `H_q(t) dt` far out on every end `q`, and smooth almost complex
structures `J(z, x)`, compatible with `ω`, which far out on every end depend only on `t` and `x`.
Let `B` be a compact set in which all one-periodic orbits of the end Hamiltonians are nondegenerate,
and suppose that the suspended Hamiltonian vector fields of the end Hamiltonians are globally
Lipschitz, so that their evolutions are defined. All three ends are read in positive end charts,
with the end Hamiltonians `TauCeti.Floer.positiveEndHamiltonian`: `H_q` at the two inputs, and
`(t, x) ↦ -H_∞(-t, x)` at the output.

Let `x_r` be one-periodic orbits of the end Hamiltonians with `∑ r, CZ(x_r) = dim_ℂ F`. This is the
condition that the solutions of the Floer equation `(du - X_K)^{0,1} = 0` with ends `x_r` have
index zero. Suppose that the data are regular: the linearized operators of all pairs of pants, and
of all nonstationary connecting trajectories of the end data, are surjective. This file proves that
there are only finitely many solutions in `B`, of energy at most `E`, with ends `x_r`
(`finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq` in the namespace
`TauCeti.SymplecticForm`). These are the solutions counted by the coefficients of the pair-of-pants
product.

* **Breaking.** A sequence of solutions with ends `x_r` has a subsequence that converges in `C¹`,
  locally uniformly on `S`, to a solution `v` with ends `y_r`. At every end, `y_r` and `x_r` are
  joined by a finite chain of nonstationary connecting trajectories
  (`reflTransGen_isActionIncreasingConnection_of_mem_floerPairsOfPants`, in the namespace
  `TauCeti.SymplecticForm`).
* **Index.** Each member of a chain raises the Conley–Zehnder index by at least one, as its operator
  is surjective with a nonzero element `∂_s w` in the kernel. The operator `D_v` is Fredholm of
  index `∑ r, CZ(y_r) - dim_ℂ F`
  (`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants`, in the same
  namespace). It is surjective, so this is at least `0 = ∑ r, CZ(x_r) - dim_ℂ F`, and no chain has a
  member: `y = x`. For solutions of arbitrary index, the drop of the index at the ends is
  `exists_subseq_tendsto_floerPairsOfPants_and_orbitConleyZehnderIndex_le`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Index`.
* **Isolation.** So `v` is one of the solutions with ends `x_r`, and `D_v` is surjective of index
  zero, hence bijective. Then `v` is isolated, and a sequence of distinct solutions cannot converge
  to it.

This is the case of a one-point space of parameters of the finiteness for families of data in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family`, where the steps are carried out.

In `TauCeti/Geometry/Symplectic/Floer/PairOfPants/Rigid/Finite.lean` breaking is excluded by a gap
in the action instead of by the index, and isolation is proved under bounds over all of `S × F` on
`J`, on its derivative in the target point and on that of the zeroth-order term of the equation.
Neither is assumed here. Of the global bounds there, only the Lipschitz condition on the end
Hamiltonian fields is kept.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq`: finiteness of the
  regular solutions of index zero.
* `finite_floerPairOfPantsSpace_of_sum_orbitConleyZehnderIndex_eq`: finiteness of the moduli space
  `TauCeti.SymplecticForm.floerPairOfPantsSpace` of index zero, for data regular at every energy.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants, their index and their compactness up to
  breaking at the ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the finiteness of the moduli spaces for regular data.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Rigid Floer pairs of pants are finite in number.** Let `F` be a complex inner product space
with the symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H_q(t) dt` beyond `T₀` on each end
`q`, for `1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be smooth on
`S × F`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` compatible with `ω`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, that the
suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, and that every `1`-periodic orbit in
the compact set `B` of every `H'_r` is nondegenerate.

Suppose that the data are regular: the linearized operator on `W^{1,2}` of every Floer pair of pants
in `B` of energy at most `E` is surjective (`hreg`), and so is that of every nonstationary
connecting trajectory in `B` for `(H'_r, J_r)`, for every end `r` (`hregEnd`).

Let `x_r` be orbits of the `H'_r` with `∑ r, CZ(x_r) = dim_ℂ F`. Then there are only finitely many
Floer pairs of pants in `B`, of energy at most `E`, whose loops along every end `r` converge
uniformly to `x_r`. They are counted as maps on `S`, since their values at the two punctures are
arbitrary. The hypothesis `hHs` follows from the smoothness of the perturbation; it is there because
the Conley–Zehnder indices in the statement refer to it. -/
theorem finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x)) {E : ℝ}
    (hreg : ∀ b, ∀ u ∈ ω.floerPairsOfPants K J H B E b, Surjective
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) v))
    {x : Puncture → ℝ → F}
    (hx : ∀ r t, HasDerivAt (x r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F) :
    (thricePuncturedSphereReal.domRestrict ''
      {u ∈ ω.floerPairsOfPants K J H B E
          fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r) |
        ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (x r) atTop}).Finite := by
  -- These are the second components of the solutions of the constant family of data over a point.
  have h :=
    finite_image_domRestrict_floerPairsOfPants_family_of_orbitConleyZehnderIndex_add_finrank_eq
      (P := Unit) (K := fun _ ↦ K) (J := fun _ ↦ J) hω isOpen_univ (fun _ _ ↦ hKH) hH hHs hB
      (fun _ _ ↦ hJeq) hL hnd (hKs.comp_prodMap_snd univ) (hKt.comp_prodMap_snd univ)
      (hJ.comp_prodMap_snd univ) (fun _ _ ↦ hJc) isCompact_univ subset_rfl
      (fun _ _ b u hu ↦ by
        rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_const]
        exact (hreg b u hu).comp Prod.fst_surjective) hregEnd hx
      (by rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, add_zero, hindex])
  refine (h.image Prod.snd).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, mem_image_of_mem _ (show ((), u) ∈ _ from ⟨mem_univ _, hu⟩), rfl⟩

/-- **Finiteness of the rigid moduli space.** Under the assumptions of
`finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq`, in the same
namespace, with regularity assumed for every energy, among them that `∑ r, CZ(x_r) = dim_ℂ F`, the
moduli space of Floer pairs of pants in `B` with asymptotic orbits `x_r` is finite. -/
theorem finite_floerPairOfPantsSpace_of_sum_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
    (hreg : ∀ E b, ∀ u ∈ ω.floerPairsOfPants K J H B E b, Surjective
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) v))
    {x : Puncture → ℝ → F}
    (hx : ∀ r t, HasDerivAt (x r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)
    (hindex : ∑ r, ω.orbitConleyZehnderIndex
      ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
        (hKH r) (hH r) hKs hKt).of_le (by simp))
      (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F) :
    Finite (ω.floerPairOfPantsSpace K J H B x) := by
  have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) :=
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt).of_le (by simp)
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsSpace hKH hH hB
    (fun z hz x _ ↦ (hJc z hz x).tames) (hKs.of_le (by simp)) (hKt.of_le (by simp))
    (hJ.of_le (by simp)) x
  have h := finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq hω hKH hH
    hHs hB hJeq hL hnd hKs hKt hJ hJc (hreg E) hregEnd hx hindex
  refine (Finite.of_finite_image (h.subset ?_) DFunLike.coe_injective.injOn).to_subtype
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hfu, -, hux⟩ := mem_floerPairOfPantsSpace.1 hf
  exact ⟨u, ⟨hE f hf u hfu, hux⟩, funext fun z ↦ (hfu z).symm⟩

end TauCeti.SymplecticForm
