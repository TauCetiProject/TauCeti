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
import TauCeti.Data.Set.Infinite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Isolation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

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
  member: `y = x`.
* **Isolation.** So `v` is one of the solutions with ends `x_r`, and `D_v` is surjective of index
  zero, hence bijective. Then `v` is isolated, and a sequence of distinct solutions cannot converge
  to it.

In `TauCeti/Geometry/Symplectic/Floer/PairOfPants/Rigid/Finite.lean` breaking is excluded by a gap
in the action instead of by the index, and isolation is proved under bounds over all of `S × F` on
`J`, on its derivative in the target point and on that of the zeroth-order term of the equation.
Neither is assumed here. Of the global bounds there, only the Lipschitz condition on the end
Hamiltonian fields is kept.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eq_of_forall_eq_or_orbitConleyZehnderIndex_add_one_le`: no end has broken if the total index has
  not dropped.
* `finite_image_domRestrict_floerPairsOfPants_of_sum_orbitConleyZehnderIndex_eq`: finiteness of the
  regular solutions of index zero.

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

/-- **No end has broken if the total index has not dropped.** If at every end `r` the orbit `y_r` is
`x_r` or has Conley–Zehnder index lower by at least one, and the sum of the indices of the `y_r` is
at least that of the `x_r`, then `y = x`. -/
theorem eq_of_forall_eq_or_orbitConleyZehnderIndex_add_one_le {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))) {x y : Puncture → ℝ → F}
    (hx : ∀ r, Continuous (x r)) (hy : ∀ r, Continuous (y r))
    (h : ∀ r, y r = x r ∨ ω.orbitConleyZehnderIndex (hH r) (hy r) + 1 ≤
      ω.orbitConleyZehnderIndex (hH r) (hx r))
    (hsum : ∑ r, ω.orbitConleyZehnderIndex (hH r) (hx r) ≤
      ∑ r, ω.orbitConleyZehnderIndex (hH r) (hy r)) : y = x := by
  by_contra hne
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  exact hsum.not_gt (Finset.sum_lt_sum
    (fun r _ ↦ (h r).elim (fun h ↦ by simp only [h, le_refl]) (lt_add_one _).le.trans)
    ⟨r, Finset.mem_univ r, (lt_add_one _).trans_le ((h r).resolve_left hr)⟩)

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
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJec (r : Puncture) (t : ℝ) (x : F) := forall_apply_of_forall_positiveEndChart_eq
    (B := univ) ω.Compatible (fun z hz x _ ↦ hJc z hz x) (hJeq r) t x (mem_univ x)
  have hJet (r : Puncture) (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je r t x) := (hJec r t x).tames
  -- A sequence of them has a subsequence converging to one of them, which is isolated.
  refine finite_image_of_forall_exists_strictMono_eventually_eq fun w hw ↦ ?_
  obtain ⟨φ, b, hφ, -, v, hv, -, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants hKH hH hB hJeq hL hnd
      hKs hKt hJ (fun z hz x _ ↦ (hJc z hz x).tames) (le_max_right E 0)
      fun n ↦ floerPairsOfPants_max_zero.superset (hw n).1
  rw [floerPairsOfPants_max_zero] at hv
  choose y _ hy _ hvy hA using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).1
  -- At every end, the limit has the prescribed orbit or an orbit of smaller index.
  have hbreak (r : Puncture) := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω
    ((contDiff_uncurry_positiveEndHamiltonian (contDiff_uncurry_of_forall_eq_smul_endAngularForm
      (hKH r) (hH r) hKs hKt)).of_le (hle (n := 3))) (periodic_positiveEndHamiltonian (hH r))
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ.of_le (hle (n := 2)))
      (hJeq r)) (periodic_of_forall_positiveEndChart_eq r (hJeq r)) hB (hJec r) (hL r) (hnd r)
    (hregEnd r) (hx r) (hy r)
    (reflTransGen_isActionIncreasingConnection_of_mem_floerPairsOfPants (K := fun _ : Unit ↦ K)
      (J := fun _ ↦ J) (fun _ ↦ hKH r) (hH r) hB (hJet r) (fun _ ↦ hJeq r) (hL r) (hnd r)
      (fun _ ↦ hKs) (fun _ ↦ hKt) (fun _ ↦ hJ) (c := fun _ ↦ ()) (fun n ↦ (hw (φ n)).1) (c₀ := ())
      hv hconv hdconv (fun n ↦ (hw (φ n)).2 r) (hvy r))
  obtain ⟨hfred, hind⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω hKH hH hHs
      hB hJeq hL hnd hKs hKt hJ hJc hv hy hvy
  -- The limit is regular, so its index is nonnegative, and no end can have broken.
  have hsurj := hreg b v hv
  obtain rfl : y = x := by
    rw [ContinuousLinearMap.index_of_surjective _ hsurj, Int.cast_natCast] at hind
    exact eq_of_forall_eq_or_orbitConleyZehnderIndex_add_one_le _ _ _ hbreak
      (hindex.trans_le (sub_nonneg.1 (hind ▸ Nat.cast_nonneg _)))
  obtain rfl : b = fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) :=
    funext fun r ↦ (hA r).symm
  -- So the limit is a rigid solution of the same kind, and it is isolated.
  rw [hindex, sub_self, Int.cast_eq_zero] at hind
  have hbij := ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
    hsurj hind
  refine ⟨φ, hφ, _,
    (eventually_eqOn_of_mem_floerPairsOfPants_of_injective_floerConformalSobolevOperator hKH hH hB
      hJet hJeq hL hnd hKs hKt hJ hv hbij.injective (by rw [hsurj.range_eq]; exact isClosed_univ)
      (fun n ↦ (hw (φ n)).1) hconv hdconv).mono fun _ h ↦ domRestrict_eq_domRestrict_iff.2 h⟩

end TauCeti.SymplecticForm
