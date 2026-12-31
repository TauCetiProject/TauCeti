/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Family.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator

/-!
# Floer pairs of pants of index one break at most once

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a
smooth perturbation `K` which is `H_q(t) dt` far out on every end `q`, and smooth almost complex
structures `J(z, x)`, compatible with `ω`, which far out on every end depend only on `t` and `x`.
Let `B` be a compact set in which all one-periodic orbits of the end Hamiltonians are nondegenerate,
and suppose that the suspended Hamiltonian vector fields of the end Hamiltonians are globally
Lipschitz, so that their evolutions are defined. All three ends are read in positive end charts,
with the end Hamiltonians `TauCeti.Floer.positiveEndHamiltonian`.

Suppose that the data are regular: the linearized operators of all pairs of pants in `B`, and of all
nonstationary connecting trajectories in `B` of the end data, are surjective. Let `w_n` be solutions
of the Floer equation `(du - X_K)^{0,1} = 0` in `B`, of energy at most `E`, with the same end orbits
`x_r`. This file describes their limits by the Conley–Zehnder indices of the `x_r`.

* **Breaking costs index.** A subsequence converges in `C¹`, locally uniformly on `S`, to a solution
  `v` with ends `y_r`. At every end `y_r = x_r` or `CZ(y_r) + 1 ≤ CZ(x_r)`, since the operators of
  the trajectories broken off are surjective with nonzero kernel. The operator of `v` is surjective
  of index `∑ r, CZ(y_r) - dim_ℂ F`, so `dim_ℂ F ≤ ∑ r, CZ(y_r)`
  (`TauCeti.SymplecticForm.exists_subseq_tendsto_floerPairsOfPants_and_orbitConleyZehnderIndex_le`).
  If the solutions `w_n` have index zero, no end can break. For families of data this is the first
  step in the proof of finiteness, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family`; the finiteness for fixed data, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Index`, is its case of a one-point space of
  parameters.
* **Index one.** If `∑ r, CZ(x_r) = dim_ℂ F + 1`, then either `v` has the ends `x_r`, or exactly one
  end `q` breaks, and it breaks once: `CZ(y_q) + 1 = CZ(x_q)`, the operator of `v` is bijective, and
  the translates of `w_n` along the end `q` converge in `C¹` to a connecting trajectory from `y_q`
  to `x_q`, whose operator has a one-dimensional kernel
  (`TauCeti.SymplecticForm.exists_subseq_tendsto_floerPairsOfPants_or_broken`).

So the one-dimensional spaces of Floer pairs of pants are compact up to pairs `(v, g)` of a rigid
pair of pants and a trajectory of index one broken off one of its ends. Such pairs are the terms of
the Leibniz rule for the pair-of-pants product, which has one term for each of the three ends. The
converse, that a regular pair `(v, g)` is the end of a one-parameter family of Floer pairs of pants,
is proved under bounds on the data in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Basic`.

These are the cases of a one-point space of parameters of the theorems for families of data in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Family.Index`, from which they are
deduced.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants, their index and their compactness up to
  breaking at the ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the index of broken
  trajectories.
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

/-- **Breaking costs index.** Let `F` be a complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. Let `K` be equal to `H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic
Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be smooth on `S × F`, for
`S = ℂ ∖ {0, 1}`, with `J(z, x)` compatible with `ω`. Suppose that beyond `T₀` the structures
`J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, that the suspended
Hamiltonian vector field of every end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is
globally Lipschitz, and that every `1`-periodic orbit in the compact set `B` of every `H'_r` is
nondegenerate. Suppose that the data are regular: the linearized operator on `W^{1,2}` of every
Floer pair of pants in `B` of energy at most `E` is surjective (`hreg`), and so is that of every
nonstationary connecting trajectory in `B` for `(H'_r, J_r)`, for every end `r` (`hregEnd`).

Let `w_n` be Floer pairs of pants in `B`, of energy at most `E`, whose loops along every end `r`
converge uniformly to the same orbit `x_r`. Then a subsequence converges in `C¹`, locally uniformly
on `S`, to a Floer pair of pants `v` of energy at most `E` with end orbits `y_r`, where at every end
`y_r = x_r` or `CZ(y_r) + 1 ≤ CZ(x_r)`, and `dim_ℂ F ≤ ∑ r, CZ(y_r)`. The hypothesis `hHs` follows
from the smoothness of the perturbation; it is there because the Conley–Zehnder indices in the
statement refer to it. -/
theorem exists_subseq_tendsto_floerPairsOfPants_and_orbitConleyZehnderIndex_le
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
    {w : ℕ → ℝ × ℝ → F}
    (hw : ∀ n, w n ∈ ω.floerPairsOfPants K J H B E
      fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r))
    (hwx : ∀ n r, TendstoUniformly (fun s t ↦ (w n ∘ positiveEndChart r) (s, t)) (x r) atTop) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → F) (y : Puncture → ℝ → F) (hy : ∀ r t, HasDerivAt (y r)
        (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t), StrictMono φ ∧
      v ∈ ω.floerPairsOfPants K J H B E
        (fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) ∧
      (∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r) atTop) ∧
      TendstoLocallyUniformlyOn (fun n ↦ w (φ n)) v atTop thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop
        thricePuncturedSphereReal ∧
      (∀ r, y r = x r ∨
        ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) + 1 ≤
        ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt)) ∧
      (Module.finrank ℂ F : ℝ) ≤
        ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) := by
  -- These are the limits for the constant family of data over a point.
  obtain ⟨φ, -, v, y, hy, hφ, -, -, hv, hvy, hconv, hdconv, hdrop, hsum⟩ :=
    exists_subseq_tendsto_floerPairsOfPants_family_and_orbitConleyZehnderIndex_le (P := Unit)
      (K := fun _ ↦ K) (J := fun _ ↦ J) hω isOpen_univ (fun _ _ ↦ hKH) hH hHs hB (fun _ _ ↦ hJeq) hL
      hnd (hKs.comp_prodMap_snd univ) (hKt.comp_prodMap_snd univ) (hJ.comp_prodMap_snd univ)
      (fun _ _ ↦ hJc) isCompact_univ subset_rfl
      (fun _ _ b u hu ↦ by
        rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_const]
        exact (hreg b u hu).comp Prod.fst_surjective) hregEnd hx (p := fun _ ↦ ())
      (fun _ ↦ mem_univ _) hw hwx
  rw [Module.finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, add_zero] at hsum
  exact ⟨φ, v, y, hy, hφ, hv, hvy, hconv, hdconv, hdrop, hsum⟩

/-- **Floer pairs of pants of index one break at most once.** Let the data on `S = ℂ ∖ {0, 1}`, the
compact set `B` and the energy bound `E` be as in
`TauCeti.SymplecticForm.exists_subseq_tendsto_floerPairsOfPants_and_orbitConleyZehnderIndex_le`; in
particular the data are regular. Let `x_r` be orbits of the end Hamiltonians `H'_r` with
`∑ r, CZ(x_r) = dim_ℂ F + 1`, so that the solutions with ends `x_r` have index one, and let `w_n` be
Floer pairs of pants in `B`, of energy at most `E`, whose loops along every end `r` converge
uniformly to `x_r`. Then a subsequence converges in `C¹`, locally uniformly on `S`, to a Floer pair
of pants `v` in `B` of energy at most `E`, and one of the following holds.

* The loops of `v` along every end `r` converge uniformly to `x_r`.
* There are an end `q` and an orbit `y` of `H'_q` with `CZ(y) + 1 = CZ(x_q)` such that the loops of
  `v` converge to `y` along `q` and to `x_r` along every other end `r`, and the linearized operator
  of `v` is bijective. Moreover there are a connecting trajectory `g` in `B` for `(H'_q, J_q)` from
  `y` to `x_q`, whose linearized operator is surjective with one-dimensional kernel, and heights
  `σ_n → ∞` such that the maps `w_n ∘ φ'_q` translated by `(σ_n, 0)` converge to `g` in `C¹`,
  locally uniformly on the plane, along the same subsequence. -/
theorem exists_subseq_tendsto_floerPairsOfPants_or_broken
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
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) =
      Module.finrank ℂ F + 1)
    {w : ℕ → ℝ × ℝ → F}
    (hw : ∀ n, w n ∈ ω.floerPairsOfPants K J H B E
      fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r))
    (hwx : ∀ n r, TendstoUniformly (fun s t ↦ (w n ∘ positiveEndChart r) (s, t)) (x r) atTop) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → F), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n ↦ w (φ n)) v atTop thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop
        thricePuncturedSphereReal ∧
      ((v ∈ ω.floerPairsOfPants K J H B E
          (fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r)) ∧
        ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (x r) atTop) ∨
      ∃ (q : Puncture) (y : ℝ → F) (hy : ∀ t, HasDerivAt y
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
          (g : ℝ × ℝ → F) (σ : ℕ → ℝ),
        ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs q))
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 =
          ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs q))
            (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt) ∧
        v ∈ ω.floerPairsOfPants K J H B E
          (fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (update x q y r)) ∧
        (∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (update x q y r)
          atTop) ∧
        Bijective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) ∧
        ω.IsConnectingTrajectory (positiveEndHamiltonian H q) (Je q) B y (x q) g ∧
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (Je q w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) g) ∧
        Module.finrank ℝ (ω.floerSobolevOperator 2
          (fun w y ↦ (Je q w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) g).ker = 1 ∧
        Tendsto σ atTop atTop ∧
        TendstoLocallyUniformly
          (fun n z ↦ (w (φ n) ∘ positiveEndChart q) (z + (σ n, 0))) g atTop ∧
        TendstoLocallyUniformly
          (fun n z ↦ fderiv ℝ (w (φ n) ∘ positiveEndChart q) (z + (σ n, 0))) (fderiv ℝ g)
          atTop) := by
  -- These are the limits for the constant family of data over a point.
  obtain ⟨φ, _, v, hφ, -, -, hconv, hdconv, h⟩ :=
    exists_subseq_tendsto_floerPairsOfPants_family_or_broken (P := Unit)
      (K := fun _ ↦ K) (J := fun _ ↦ J) hω isOpen_univ (fun _ _ ↦ hKH) hH hHs hB (fun _ _ ↦ hJeq) hL
      hnd (hKs.comp_prodMap_snd univ) (hKt.comp_prodMap_snd univ) (hJ.comp_prodMap_snd univ)
      (fun _ _ ↦ hJc) isCompact_univ subset_rfl
      (fun _ _ b u hu ↦ by
        rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_const]
        exact (hreg b u hu).comp Prod.fst_surjective) hregEnd hx
      (by rw [Module.finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, add_zero, hindex])
      (p := fun _ ↦ ()) (fun _ ↦ mem_univ _) hw hwx
  refine ⟨φ, v, hφ, hconv, hdconv, h.imp_right ?_⟩
  rintro ⟨q, y, hy, g, σ, hCZ, hv, hvy, hbij, h⟩
  refine ⟨q, y, hy, g, σ, hCZ, hv, hvy, ?_, h⟩
  rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_const,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst'] at hbij
  -- Over the point `Unit`, the projection `Prod.fst` is bijective, so it can be cancelled.
  exact (Function.Bijective.of_comp_iff _
    ⟨fun _ _ h ↦ Prod.ext h (Subsingleton.elim _ _), Prod.fst_surjective⟩).1 hbij

end TauCeti.SymplecticForm
