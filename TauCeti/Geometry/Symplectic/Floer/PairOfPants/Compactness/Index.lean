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
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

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
  If the solutions `w_n` have index zero, no end can break; this gives their finiteness, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Index`.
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

/-- If every `f r` is `g r` or drops below it by at least one, and the total drop is at most one,
then a drop at `q` is by exactly one and is the only one, and the total drop is one. -/
private theorem add_one_eq_and_forall_ne_and_sum_add_one_eq {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    {P : ι → Prop} (hP : ∀ r, P r → f r = g r) (h : ∀ r, P r ∨ f r + 1 ≤ g r)
    (hsum : ∑ r, g r ≤ ∑ r, f r + 1) {q : ι} (hq : ¬ P q) :
    f q + 1 = g q ∧ (∀ r ≠ q, P r) ∧ ∑ r, f r + 1 = ∑ r, g r := by
  classical
  have h0 (r : ι) : 0 ≤ g r - f r :=
    (h r).elim (fun h ↦ by rw [hP r h, sub_self]) fun h ↦ by linarith
  have hs : ∑ r, (g r - f r) ≤ 1 := by rw [Finset.sum_sub_distrib]; linarith
  have hq1 := (h q).resolve_left hq
  have hqs := Finset.single_le_sum (fun r _ ↦ h0 r) (Finset.mem_univ q)
  refine ⟨by linarith, fun r hr ↦ by_contra fun hn ↦ ?_, ?_⟩
  · have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, q}) fun i _ _ ↦ h0 i
    rw [Finset.sum_pair hr] at hle
    linarith [(h r).resolve_left hn]
  · rw [Finset.sum_sub_distrib] at hqs
    linarith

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
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJec (r : Puncture) (t : ℝ) (x : F) := forall_apply_of_forall_positiveEndChart_eq
    (B := univ) ω.Compatible (fun z hz x _ ↦ hJc z hz x) (hJeq r) t x (mem_univ x)
  have hJet (r : Puncture) (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je r t x) := (hJec r t x).tames
  obtain ⟨φ, b, hφ, -, v, hv, -, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants hKH hH hB hJeq hL hnd
      hKs hKt hJ (fun z hz x _ ↦ (hJc z hz x).tames) (le_max_right E 0)
      fun n ↦ floerPairsOfPants_max_zero.superset (hw n)
  rw [floerPairsOfPants_max_zero] at hv
  choose y _ hy _ hvy hA using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).1
  obtain rfl : b = fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) :=
    funext fun r ↦ (hA r).symm
  refine ⟨φ, v, y, hy, hφ, hv, hvy, hconv, hdconv, fun r ↦ ?_, ?_⟩
  · exact eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω
      ((contDiff_uncurry_positiveEndHamiltonian (contDiff_uncurry_of_forall_eq_smul_endAngularForm
        (hKH r) (hH r) hKs hKt)).of_le (hle (n := 3))) (periodic_positiveEndHamiltonian (hH r))
      (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ.of_le (hle (n := 2)))
        (hJeq r)) (periodic_of_forall_positiveEndChart_eq r (hJeq r)) hB (hJec r) (hL r) (hnd r)
      (hregEnd r) (hx r) (hy r)
      (reflTransGen_isActionIncreasingConnection_of_mem_floerPairsOfPants (hKH r) (hH r) hB (hJet r)
        (hJeq r) (hL r) (hnd r) hKs hKt hJ (fun n ↦ hw (φ n)) hv hconv hdconv
        (fun n ↦ hwx (φ n) r) (hvy r))
  · -- The limit is regular, so its index is nonnegative.
    obtain ⟨-, hind⟩ :=
      isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω hKH hH hHs
        hB hJeq hL hnd hKs hKt hJ hJc hv hy hvy
    rw [ContinuousLinearMap.index_of_surjective _ (hreg _ v hv), Int.cast_natCast] at hind
    exact sub_nonneg.1 (hind ▸ Nat.cast_nonneg _)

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
  obtain ⟨φ, v, y, hy, hφ, hv, hvy, hconv, hdconv, hdrop, hsum⟩ :=
    exists_subseq_tendsto_floerPairsOfPants_and_orbitConleyZehnderIndex_le hω hKH hH hHs hB hJeq hL
      hnd hKs hKt hJ hJc hreg hregEnd hx hw hwx
  by_cases hyx : y = x
  · subst hyx
    exact ⟨φ, v, hφ, hconv, hdconv, .inl ⟨hv, hvy⟩⟩
  -- Exactly one end breaks, and the index drops there by one.
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hyx
  obtain ⟨hCZ, hother, hsum'⟩ := add_one_eq_and_forall_ne_and_sum_add_one_eq
    (P := fun r ↦ y r = x r) (fun r h ↦ by simp only [h]) hdrop
    (hindex.trans_le (by gcongr)) hq
  have hupd : update x q (y q) = y := by
    rw [update_eq_iff]
    exact ⟨rfl, fun r hr ↦ (hother r hr).symm⟩
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJec (t : ℝ) (x : F) := forall_apply_of_forall_positiveEndChart_eq
    (B := univ) ω.Compatible (fun z hz x _ ↦ hJc z hz x) (hJeq q) t x (mem_univ x)
  have hHe := (contDiff_uncurry_positiveEndHamiltonian
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt)).of_le (hle (n := 3))
  -- The first trajectory broken off at `q` already ends at `x q`, for reasons of index.
  obtain ⟨ψ, σ, y₁, g, hψ, hσ, hy₁, hg, hA, hgconv, hgdconv, hchain⟩ :=
    exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_add_of_ne (hKH q) (hH q) hB
      (fun t x _ ↦ (hJec t x).tames) (hJeq q) (hL q) (hnd q) hKs hKt hJ (fun n ↦ hw (φ n)) hv hconv
      hdconv (fun n ↦ hwx (φ n) q) (hvy q) hq
  have hns := hg.exists_apply_ne_apply_zero fun h ↦ hA.ne (by rw [h])
  obtain ⟨rfl, hker⟩ := hg.eq_and_finrank_ker_floerSobolevOperator_eq_one_of_reflTransGen hns hω
    hHe (periodic_positiveEndHamiltonian (hH q))
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ.of_le (hle (n := 2)))
      (hJeq q)) (periodic_of_forall_positiveEndChart_eq q (hJeq q)) hB hJec (hL q) (hnd q)
    (hregEnd q) (hx q) (hy q) hy₁ hchain hCZ.ge
  -- The limit is regular of index zero.
  obtain ⟨hfred, hind⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω hKH hH hHs
      hB hJeq hL hnd hKs hKt hJ hJc hv hy hvy
  rw [add_right_cancel (hsum'.trans hindex), sub_self, Int.cast_eq_zero] at hind
  have hbij := ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
    (hreg _ v hv) hind
  refine ⟨φ ∘ ψ, v, hφ.comp hψ, hconv.comp_tendsto hψ.tendsto_atTop,
    hdconv.comp_tendsto hψ.tendsto_atTop, .inr ⟨q, y q, hy q, g, σ, hCZ, ?_, ?_, hbij, hg,
      hregEnd q _ _ g hg hns, hker, hσ, hgconv, hgdconv⟩⟩
  · rwa [hupd]
  · rwa [hupd]

end TauCeti.SymplecticForm
