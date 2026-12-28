/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Data.Set.Infinite
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Chain
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Finite
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Rigid Floer planes are finite in number, by index

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫`. On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a
smooth perturbation `K` which is `H(t) dt` far out on the end, in the end lift of the positive PSS
plane, and smooth almost complex structures `J(z, x)`, compatible with `ω`, which far out on the end
depend only on `t` and `x`. Let `B` be a compact set in which all one-periodic orbits of `H` are
nondegenerate, and suppose that the suspended Hamiltonian vector field of `H` is globally Lipschitz,
so that its evolution is defined.

Let `x` be a one-periodic orbit of `H` with `CZ(H, x) = -n`. This is the condition that the
solutions of the Floer equation `(du - X_K)^{0,1} = 0` on the plane with end `x` have index zero.
Suppose that the data are regular: the linearized operators of all planes, and of all nonstationary
connecting trajectories of the end data, are surjective. This file proves that there are only
finitely many solutions in `B`, of energy at most `E`, with end `x`
(`TauCeti.SymplecticForm.finite_floerPlanes_of_orbitConleyZehnderIndex_eq`).

* **Breaking.** A sequence of solutions with end `x` has a subsequence that converges in `C¹`,
  locally uniformly on `ℂ`, to a solution `v` with some end `y`, and `y` and `x` are joined by a
  finite chain of nonstationary connecting trajectories
  (`TauCeti.SymplecticForm.reflTransGen_isActionIncreasingConnection_of_mem_floerPlanes`).
* **Index.** Each member of the chain raises the Conley–Zehnder index by at least one, as its
  operator is surjective with a nonzero element `∂_s w` in the kernel. The operator `D_v` is
  Fredholm of index `n + CZ(H, y)`
  (`isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes`, in the
  namespace `TauCeti.SymplecticForm`). It is surjective, so this is at least `0 = n + CZ(H, x)`, and
  the chain has no member: `y = x`.
* **Isolation.** So `v` is one of the solutions with end `x`, and `D_v` is surjective of index zero,
  hence bijective. Then `v` is isolated, and a sequence of distinct solutions cannot converge to it.

For the PSS planes of a Hamiltonian `H` the condition on the orbit is `CZ(H, x) = -n` for the
positive plane and `CZ(H, x) = n` for the negative plane. The rigid negative planes are those
counted by the unit cycle of Hamiltonian Floer homology.

In `TauCeti/Geometry/Symplectic/Floer/Plane/Rigid/Finite.lean` breaking is excluded by a gap in the
action instead of by the index, and index zero is a hypothesis on every operator instead of a
condition on the orbit.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `finite_floerPlanes_of_orbitConleyZehnderIndex_eq`: finiteness of the regular Floer planes of
  index zero.
* `finite_floerPlanes_perturbation_positive_of_orbitConleyZehnderIndex_eq` and
  `finite_floerPlanes_perturbation_negative_of_orbitConleyZehnderIndex_eq`: finiteness for the PSS
  planes.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes, their index and their counts.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the finiteness of the moduli spaces for regular data.
-/

public section

open Filter Set Function Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Rigid Floer planes are finite in number.** Let `F` be a finite-dimensional complex inner
product space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H(t) dt` beyond the
height `T₀` of the end, for a `1`-periodic Hamiltonian `H`, and let the perturbation and `J(z, x)`
be smooth, with `J(z, x)` compatible with `ω`. Suppose that beyond `T₀` the structures `J(z, x)`
read in the end lift are `J_e(t, x)`, that the suspended Hamiltonian vector field of `H` is globally
Lipschitz, so that its evolution is defined, and that every `1`-periodic orbit of `H` in the compact
set `B` is nondegenerate.

Suppose that the data are regular: the linearized operator on `W^{1,2}` of every Floer plane in `B`
of energy at most `E` is surjective (`hreg`), and so is that of every nonstationary connecting
trajectory in `B` for `(H, J_e)` (`hregEnd`).

Let `x` be an orbit of `H` with `CZ(H, x) = -dim_ℂ F`. Then there are only finitely many Floer
planes in `B`, of energy at most `E`, whose loops along the end converge uniformly to `x`. The
hypothesis `hHs` follows from the smoothness of the perturbation; it is there because the
Conley–Zehnder index in the statement refers to it. -/
theorem finite_floerPlanes_of_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {E : ℝ}
    (hreg : ∀ b, ∀ u ∈ ω.floerPlanes K J H B E b, Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hindex : ω.orbitConleyZehnderIndex hHs
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) = -Module.finrank ℂ F) :
    {u ∈ ω.floerPlanes K J H B E (ω.hamiltonianAction H x) |
      TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x
        atTop}.Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJec (t : ℝ) (x : F) : ω.Compatible (Je t x) := by
    simpa only [hJeq (T₀, t) le_rfl] using hJc (realChart positive.cylindricalEndLift (T₀, t)) x
  have hJet (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je t x) := (hJec t x).tames
  -- A sequence of them has a subsequence converging to one of them, which is isolated.
  rw [← image_id {u ∈ ω.floerPlanes K J H B E (ω.hamiltonianAction H x) | _}]
  refine finite_image_of_forall_exists_strictMono_eventually_eq fun w hw ↦ ?_
  obtain ⟨φ, hφ, b, -, v, hv, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes hKH hH hB hJeq hL hnd hKs hKt hJ
      (fun z x _ ↦ (hJc z x).tames) (le_max_right E 0)
      fun n ↦ floerPlanes_max_zero.superset (hw n).1
  rw [floerPlanes_max_zero] at hv
  obtain ⟨y, -, hy, -, hA, κ, hκ, C, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes hKH hH hB hJet hJeq
      hL hnd hKs hKt hJ hv
  have hvy : TendstoUniformly
      (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop :=
    tendstoUniformlyOn_univ.1 <| tendstoUniformlyOn_of_dist_le
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) (hexp.mono fun s hs t _ ↦
        (dist_eq_norm _ _).trans_le ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t)))
  -- The limit has the prescribed orbit or an orbit of smaller index.
  have hbreak := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH) hH (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))) hH
    (contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) (hJ.of_le (hle (n := 2))))
    (periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T₀)
      fun t ↦ hJeq (T₀, t) le_rfl) hB hJec hL hnd hregEnd hx hy
    (reflTransGen_isActionIncreasingConnection_of_mem_floerPlanes hKH hH hB hJet hJeq hL hnd hKs hKt
      hJ (fun n ↦ (hw (φ n)).1) hv hconv hdconv (fun n ↦ (hw (φ n)).2) hvy)
  obtain ⟨hfred, hind⟩ :=
    isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes hω hKH hH hHs hB
      hJeq hL hnd hKs hKt hJ hJc hv hy hvy.tendsto_at
  -- The limit is regular, so its index is nonnegative, and the end cannot have broken.
  have hsurj := hreg b v hv
  obtain rfl : y = x := hbreak.resolve_right fun h ↦ by
    rw [ContinuousLinearMap.index_of_surjective _ hsurj, Int.cast_natCast] at hind
    have := hind ▸ Nat.cast_nonneg (α := ℝ) _
    linarith
  subst hA
  -- So the limit is a rigid solution of the same kind, and it is isolated.
  rw [hindex, add_neg_cancel, Int.cast_eq_zero] at hind
  have hbij := ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
    hsurj hind
  exact ⟨φ, hφ, v, eventually_eq_of_mem_floerPlanes_of_injective hKH hH hB hJet hJeq hL hnd hKs hKt
    hJ hv hbij.injective (by rw [hsurj.range_eq]; exact isClosed_univ) (fun n ↦ (hw (φ n)).1) hconv
    hdconv⟩

/-! ### PSS planes -/

/-- **Rigid positive PSS planes are finite in number.** Let `F` be a finite-dimensional complex
inner product space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `H` be a smooth `1`-periodic
Hamiltonian with globally Lipschitz suspended vector field whose `1`-periodic orbits in a compact
set `B` are nondegenerate. Let `J(z, x)` be smooth almost complex structures, compatible with `ω`,
which beyond the height `T₀` of the end are `J_e(t, x)` in the end lift. Suppose that the linearized
operators of the positive PSS planes of `H` in `B` of energy at most `E`, and of the nonstationary
connecting trajectories in `B` for `(H, J_e)`, are surjective.

Let `x` be an orbit of `H` with `CZ(H, x) = -dim_ℂ F`. Then there are only finitely many positive
PSS planes of `H` in `B`, of energy at most `E`, whose loops along the end converge uniformly
to `x`. -/
theorem finite_floerPlanes_perturbation_positive_of_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {E : ℝ}
    (hreg : ∀ b, ∀ u ∈ ω.floerPlanes (positive.perturbation H) J H B E b, Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hindex : ω.orbitConleyZehnderIndex (hHs.of_le (by simp))
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) = -Module.finrank ℂ F) :
    {u ∈ ω.floerPlanes (positive.perturbation H) J H B E (ω.hamiltonianAction H x) |
      TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x
        atTop}.Finite :=
  -- The perturbation is `H(t) dt` beyond the height `2`.
  finite_floerPlanes_of_orbitConleyZehnderIndex_eq (T₀ := max T₀ 2) hω
    (fun w x _ hw ↦ positive.perturbation_eq_smul_endAngularForm
      (by simpa using (le_max_right _ _).trans hw) x) hH _ hB
    (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ)) hL hnd
    (contDiff_uncurry_perturbation (p := positive) hH hHs 1)
    (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I) hJ hJc hreg hregEnd hx hindex

/-- **Rigid negative PSS planes are finite in number.** Let `F` be a finite-dimensional complex
inner product space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `H` be a smooth `1`-periodic
Hamiltonian with globally Lipschitz suspended vector field whose `1`-periodic orbits in a compact
set `B` are nondegenerate. Let `J(z, x)` be smooth almost complex structures, compatible with `ω`,
which on the part `s ≤ -T₀` of the end are `J_e(t, x)` in the end lift
`φ⁻(s, t) = exp (-2π (s + i t))` of the negative plane.

Suppose that the linearized operators of the negative PSS planes of `H` in `B` of energy at most `E`
are surjective (`hreg`), and so are those of the nonstationary connecting trajectories in `B` for
the reversed data `(-H(-t, x), J_e(-t, x))` (`hregEnd`). These are the maps `(s, t) ↦ v(-s, -t)` for
the connecting trajectories `v` of `(H, J_e)`: the end of the negative plane is read as a positive
end.

Let `x` be an orbit of `H` with `CZ(H, x) = dim_ℂ F`. Then there are only finitely many negative PSS
planes of `H` in `B`, of energy at most `E`, whose loops along the end converge uniformly to `x` as
`s → -∞`. The action of `x` for the reversed Hamiltonian, by which
`TauCeti.SymplecticForm.floerPlanes` is indexed, is the negative of its `H`-action. The unit cycle
of Floer homology counts these planes. -/
theorem finite_floerPlanes_perturbation_negative_of_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {E : ℝ}
    (hreg : ∀ b, ∀ u ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E b,
      Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ y₀ y₁ v,
      ω.IsConnectingTrajectory (fun t x ↦ -H (-t) x) (fun t ↦ Je (-t)) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w x ↦ -H (-w.2) x) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hindex : ω.orbitConleyZehnderIndex (hHs.of_le (by simp))
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) = Module.finrank ℂ F) :
    {u ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E
        (-ω.hamiltonianAction H x) |
      TendstoUniformly (fun s t ↦ (u ∘ realChart negative.cylindricalEndLift) (s, t)) x
        atBot}.Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  -- The end lift of the negative plane is that of the positive plane after `ζ ↦ -ζ`.
  have hlift (s t : ℝ) : realChart negative.cylindricalEndLift (-s, -t) =
      realChart positive.cylindricalEndLift (s, t) := by
    simp [TauCeti.Complex.realChart_apply, cylindricalEndLift_negative, ← map_neg]
  -- If there are any such planes, then `x` is periodic, as the limit of periodic loops.
  by_contra hinf
  obtain ⟨u₀, hu₀⟩ := Set.Infinite.nonempty hinf
  have hxp : Periodic x 1 := fun t ↦ tendsto_nhds_unique (hu₀.2.tendsto_at (t + 1)) <|
    (hu₀.2.tendsto_at t).congr fun s ↦
      (periodic_comp_realChart_cylindricalEndLift negative u₀ s t).symm
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hx' (t : ℝ) := ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_neg (t := t)
    (G := fun y ↦ -H (-t) y) (y := x) (by simpa only [Pi.neg_def, neg_neg] using hx (-t))
  rw [perturbation_negative] at hreg hinf
  rw [← ω.hamiltonianAction_comp_neg hH hxp] at hinf
  refine hinf <| (finite_floerPlanes_perturbation_positive_of_orbitConleyZehnderIndex_eq (T₀ := T₀)
    (Je := fun t ↦ Je (-t)) hω hH' hHs.uncurry_neg_comp_neg hB (fun ζ hζ ↦ ?_) hL'
    (fun y hyper hy hyB ↦ ?_) hJ hJc hreg hregEnd (x := fun t ↦ x (-t)) hx' ?_).subset
    fun u hu ↦ ⟨hu.1, ?_⟩
  · rw [← hJeq (-ζ.1, -ζ.2) (neg_le_neg hζ), hlift]
  · have h := hnd (fun t ↦ y (-t)) hyper.comp_neg
      (ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse hy) fun t ↦ hyB (-t)
    exact ω.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL'
      (hHs.of_le (hle (n := 2))) hH hyper hy (by simpa only [neg_zero] using h)
  · -- Reversing time negates the Conley–Zehnder index.
    exact (ω.orbitConleyZehnderIndex_comp_neg (hHs.of_le (hle (n := 2))) hH
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hxp).trans
        (congrArg Neg.neg hindex)
  · simpa only [comp_apply, hlift] using (Metric.tendstoUniformly_iff.2 fun ε hε ↦
      (tendsto_neg_atTop_atBot.eventually (Metric.tendstoUniformly_iff.1 hu.2 ε hε)).mono
        fun s hs t ↦ hs (-t) : TendstoUniformly (fun s t ↦
          (u ∘ realChart negative.cylindricalEndLift) (-s, -t)) (fun t ↦ x (-t)) atTop)

end TauCeti.SymplecticForm
