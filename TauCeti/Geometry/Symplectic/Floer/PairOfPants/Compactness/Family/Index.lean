/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.LinearAlgebra.LinearMap.Coprod
import TauCeti.LinearAlgebra.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Families of Floer pairs of pants of index one break at most once

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let the
perturbation `K_p` and the compatible almost complex structures `J_p(z, x)` depend smoothly on a
parameter `p` in a finite-dimensional space `P`, with cylindrical data on the ends that do not
depend on `p`. For `P = ℝ` this is a homotopy between two choices of data for the pair-of-pants
product. The solutions of the family are the pairs `(p, u)` of a parameter and a solution `u` of the
Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p`.

Let the family be regular over a compact set `C` of parameters: the extended operators
(`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`) at all solutions over `C` in a compact
set `B` are onto, and so are the operators of the nonstationary connecting trajectories of the end
data. A solution with nondegenerate end orbits `x_r` then has index
`∑ r, CZ(x_r) - dim_ℂ F + dim P`. This file describes the limits of solutions `(p_n, w_n)` over `C`
with fixed end orbits `x_r` and bounded energy.

* **Breaking costs index.** Along a subsequence `p_n → p₀ ∈ C` and `w_n → v` in `C¹`, locally
  uniformly on `S`, for a solution `v` at `p₀` with ends `y_r`. At every end `y_r = x_r` or
  `CZ(y_r) + 1 ≤ CZ(x_r)`, and `dim_ℂ F ≤ ∑ r, CZ(y_r) + dim P` since the extended operator at
  `(p₀, v)` is onto. If the solutions have index zero, no end can break; this is the first step in
  the proof of their finiteness, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family`.
* **Index one.** Then either `v` has the ends `x_r`, or exactly one end `q` breaks, and it breaks
  once: `CZ(y_q) + 1 = CZ(x_q)`, the extended operator at `(p₀, v)` is bijective, and the translates
  of `w_n` along the end `q` converge in `C¹` to a connecting trajectory from `y_q` to `x_q`, whose
  operator has a one-dimensional kernel.
* **Homotopies.** Let `P = ℝ` and `C = [0, 1]`, let the data at `0` and `1` be regular, and let
  `∑ r, CZ(x_r) = dim_ℂ F`. If an end breaks, then the operator `D_{p₀,v}` is injective with
  one-dimensional cokernel, so `p₀` is neither `0` nor `1`. If none does and `p₀` is `0` or `1`,
  then `v` is a rigid solution for the data at `p₀`.

So the one-dimensional spaces of solutions of a homotopy are compact up to two kinds of boundary
points: the rigid pairs of pants at `p = 0` and `p = 1`, which the products for the two choices of
data count, and the pairs of a solution of index `-1` at an interior parameter and a trajectory of
index one broken off one of its ends. These are the terms of the equation saying that the products
are chain homotopic, by the map that counts the solutions of index `-1`.

The theorems for one datum, in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Index`,
are the case `P = 0`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_subseq_tendsto_floerPairsOfPants_family_and_orbitConleyZehnderIndex_le`: limits of
  solutions of a regular family, for any index.
* `exists_subseq_tendsto_floerPairsOfPants_family_or_broken`: solutions of index one of a regular
  family break at most once.
* `exists_subseq_tendsto_floerPairsOfPants_homotopy_or_broken`: solutions of index one of a regular
  homotopy between regular data break at most once, and only at interior parameters.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on homotopies of Floer data and the solutions of index `-1` that
  define the chain homotopy.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {O : Set P}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Breaking costs index, in families.** Let `F` be a complex inner product space with the
symplectic form `ω = Im ⟪·, ·⟫`, and let `O` be an open set of parameters in a finite-dimensional
space `P`. For every `p ∈ O` let `K_p` be equal to `H_q(t) dt` beyond `T₀` on each end `q`, for
`1`-periodic Hamiltonians `H_q` independent of `p`, and let the structures `J_p(z, x)`, beyond `T₀`
and read in the positive end chart `φ'_r` of every end, be `J_r(t, x)`, independent of `p`. Let the
perturbation and `J_p(z, x)` be smooth in `(p, z, x)` on `O × S × F`, for `S = ℂ ∖ {0, 1}`, with
`J_p(z, x)` compatible with `ω`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, and that every
`1`-periodic orbit in the compact set `B` of every `H'_r` is nondegenerate.

Let `C ⊆ O` be compact, and suppose that the family is regular: the extended operator
(`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`) at every Floer pair of pants in `B` of
energy at most `E` for the data at a parameter in `C` is surjective (`hreg`), and so is the
linearized operator of every nonstationary connecting trajectory in `B` for `(H'_r, J_r)`, for every
end `r` (`hregEnd`).

Let `w_n` be Floer pairs of pants in `B` for the data at parameters `p_n ∈ C`, of energy at most
`E`, whose loops along every end `r` converge uniformly to the same orbit `x_r`. Then along a
subsequence `p_n` converges to some `p₀ ∈ C` and `w_n` converges in `C¹`, locally uniformly on `S`,
to a Floer pair of pants `v` for the data at `p₀`, of energy at most `E`, with end orbits `y_r`. At
every end `y_r = x_r` or `CZ(y_r) + 1 ≤ CZ(x_r)`, and `dim_ℂ F ≤ ∑ r, CZ(y_r) + dim P`. The
hypothesis `hHs` follows from the smoothness of the perturbation if `O` is nonempty; it is there
because the Conley–Zehnder indices in the statement refer to it. -/
theorem exists_subseq_tendsto_floerPairsOfPants_family_and_orbitConleyZehnderIndex_le
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x)) {C : Set P}
    (hC : IsCompact C) (hCO : C ⊆ O) {E : ℝ}
    (hreg : ∀ p ∈ C, ∀ b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
    (hregEnd : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) v))
    {x : Puncture → ℝ → F}
    (hx : ∀ r t, HasDerivAt (x r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {w : ℕ → ℝ × ℝ → F}
    (hw : ∀ n, w n ∈ ω.floerPairsOfPants (K (p n)) (J (p n)) H B E
      fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r))
    (hwx : ∀ n r, TendstoUniformly (fun s t ↦ (w n ∘ positiveEndChart r) (s, t)) (x r) atTop) :
    ∃ (φ : ℕ → ℕ) (p₀ : P) (v : ℝ × ℝ → F) (y : Puncture → ℝ → F)
        (hy : ∀ r t, HasDerivAt (y r)
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t), StrictMono φ ∧
      p₀ ∈ C ∧ Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E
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
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) + Module.finrank ℝ P := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨φ, b, hφ, -, p₀, hp₀, hpp₀, v, hv, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants_family hO hKH hH hB hJeq hL
      hnd hKs hKt hJ (fun p hp z hz x ↦ (hJc p hp z hz x).tames) hC hCO (le_max_right E 0) hp
      fun n ↦ floerPairsOfPants_max_zero.superset (hw n)
  rw [floerPairsOfPants_max_zero] at hv
  have hO₀ := hCO hp₀
  have hs {q : P} (hq : q ∈ O) : MapsTo (Prod.mk q) thricePuncturedSphereReal
    (O ×ˢ thricePuncturedSphereReal) := fun _ ↦ mk_mem_prod hq
  have hKs' {q : P} (hq : q ∈ O) := hKs.comp_prodMap_prodMk_right (hs hq)
  have hKt' {q : P} (hq : q ∈ O) := hKt.comp_prodMap_prodMk_right (hs hq)
  have hJ' {q : P} (hq : q ∈ O) := hJ.comp_prodMap_prodMk_right (hs hq)
  have hJec (r : Puncture) (t : ℝ) (x : F) := forall_apply_of_forall_positiveEndChart_eq
    (B := univ) ω.Compatible (fun z hz x _ ↦ hJc p₀ hO₀ z hz x) (hJeq p₀ hO₀ r) t x (mem_univ x)
  have hJet (r : Puncture) (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je r t x) := (hJec r t x).tames
  choose y _ hy _ hvy hA using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH p₀ hO₀ r) (hH r)
      hB (hJet r) (hJeq p₀ hO₀ r) (hL r) (hnd r) (hKs' hO₀) (hKt' hO₀) (hJ' hO₀) hv).1
  obtain rfl : b = fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) :=
    funext fun r ↦ (hA r).symm
  refine ⟨φ, p₀, v, y, hy, hφ, hp₀, hpp₀, hv, hvy, hconv, hdconv, fun r ↦ ?_, ?_⟩
  · exact eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω
      ((contDiff_uncurry_positiveEndHamiltonian (contDiff_uncurry_of_forall_eq_smul_endAngularForm
        (hKH p₀ hO₀ r) (hH r) (hKs' hO₀) (hKt' hO₀))).of_le (hle (n := 3)))
      (periodic_positiveEndHamiltonian (hH r))
      (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq ((hJ' hO₀).of_le (hle (n := 2)))
        (hJeq p₀ hO₀ r)) (periodic_of_forall_positiveEndChart_eq r (hJeq p₀ hO₀ r)) hB.isClosed
      (hJec r) (hL r) (hnd r) (hregEnd r) (hx r) (hy r)
      (reflTransGen_isActionIncreasingConnection_of_mem_floerPairsOfPants (K := fun c : O ↦ K c)
        (J := fun c ↦ J c) (fun c ↦ hKH c c.property r) (hH r) hB (hJet r)
        (fun c ↦ hJeq c c.property r) (hL r) (hnd r) (fun c ↦ hKs' c.property)
        (fun c ↦ hKt' c.property) (fun c ↦ hJ' c.property) (c := fun n ↦ ⟨p (φ n), hCO (hp _)⟩)
        (fun n ↦ hw (φ n)) (c₀ := ⟨p₀, hO₀⟩) hv hconv hdconv (fun n ↦ hwx (φ n) r) (hvy r))
  · -- The limit is regular, so the index of its extended operator is nonnegative.
    obtain ⟨-, hind⟩ := isFredholm_floerPairOfPantsExtendedOperator_and_index_eq hω (hKH p₀ hO₀) hH
      hHs hB (hJeq p₀ hO₀) hL hnd (hKs' hO₀) (hKt' hO₀) (hJ' hO₀) (hJc p₀ hO₀) hv hy hvy
    rw [ContinuousLinearMap.index_of_surjective _ (hreg p₀ hp₀ _ v hv), Int.cast_natCast,
      sub_add_eq_add_sub] at hind
    exact sub_nonneg.1 (hind ▸ Nat.cast_nonneg _)

/-- **The trajectory broken off an end where the index drops by one.** In the setting of
`exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_add_of_ne`, let the structures at the
parameter of the limit be compatible with `ω = Im ⟪·, ·⟫`, and let the operators of the
nonstationary connecting trajectories in `B` be surjective. If the limit `v` has the orbit `y ≠ x`
at the end `r`, and the index of `x` exceeds that of `y` by at most one, then the first trajectory
broken off runs from `y` to `x`, and its operator has a one-dimensional kernel. -/
private theorem exists_subseq_isConnectingTrajectory_of_orbitConleyZehnderIndex_le {Q : Type*}
    {K : Q → ℂ → F → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → F → AlmostComplexStructure F} {r : Puncture}
    {Je : ℝ → F → AlmostComplexStructure F} (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ c w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K c w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) (hHs : ContDiff ℝ 2 (uncurry (H r))) (hB : IsCompact B)
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (positiveEndChart r ζ) = Je ζ.2) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) hL 0 1) (y 0))
    (hKs : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ∀ c, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) v))
    {E : ℝ} {a b : Puncture → ℝ} {u : ℕ → ℝ × ℝ → F} {v : ℝ × ℝ → F} {x y : ℝ → F}
    {c : ℕ → Q} (hu : ∀ n, u n ∈ ω.floerPairsOfPants (K (c n)) (J (c n)) H B E a) {c₀ : Q}
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J c₀ z x))
    (hv : v ∈ ω.floerPairsOfPants (K c₀) (J c₀) H B E b)
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal)
    (hux : ∀ n, TendstoUniformly (fun s t ↦ (u n ∘ positiveEndChart r) (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) y atTop)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t)
    (hne : y ≠ x)
    (hindex : ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian hHs)
        (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) ≤
      ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian hHs)
        (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1) :
    ∃ (ψ : ℕ → ℕ) (σ : ℕ → ℝ) (g : ℝ × ℝ → F), StrictMono ψ ∧ Tendsto σ atTop atTop ∧
      ω.IsConnectingTrajectory (positiveEndHamiltonian H r) Je B y x g ∧
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) g) ∧
      Module.finrank ℝ (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) g).ker = 1 ∧
      TendstoLocallyUniformly
        (fun n z ↦ (u (ψ n) ∘ positiveEndChart r) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly
        (fun n z ↦ fderiv ℝ (u (ψ n) ∘ positiveEndChart r) (z + (σ n, 0))) (fderiv ℝ g) atTop := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJec (t : ℝ) (x : F) := forall_apply_of_forall_positiveEndChart_eq
    (B := univ) ω.Compatible (fun z hz x _ ↦ hJc z hz x) (hJeq c₀) t x (mem_univ x)
  have hHe := (contDiff_uncurry_positiveEndHamiltonian
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH c₀) hH (hKs c₀) (hKt c₀))).of_le
      (hle (n := 3))
  obtain ⟨ψ, σ, y₁, g, hψ, hσ, hy₁, hg, hA, hgconv, hgdconv, hchain⟩ :=
    exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_add_of_ne hKH hH hB
      (fun t x _ ↦ (hJec t x).tames) hJeq hL hnd hKs hKt hJ hu hv huv hduv hux hvy hne
  have hns := hg.exists_apply_ne_apply_zero fun h ↦ hA.ne (by rw [h])
  obtain ⟨rfl, hker⟩ := hg.eq_and_finrank_ker_floerSobolevOperator_eq_one_of_reflTransGen hns hω
    hHe (periodic_positiveEndHamiltonian hH)
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq ((hJ c₀).of_le (hle (n := 2)))
      (hJeq c₀)) (periodic_of_forall_positiveEndChart_eq r (hJeq c₀)) hB.isClosed hJec hL hnd
    hregEnd hx hy hy₁ hchain hindex
  exact ⟨ψ, σ, g, hψ, hσ, hg, hregEnd _ _ g hg hns, hker, hgconv, hgdconv⟩

/-- **Families of Floer pairs of pants of index one break at most once.** Let the family of data
on `S = ℂ ∖ {0, 1}` over `O ⊆ P`, the compact set `B`, the compact set `C ⊆ O` of parameters and the
energy bound `E` be as in the theorem
`exists_subseq_tendsto_floerPairsOfPants_family_and_orbitConleyZehnderIndex_le` of this namespace;
in particular the family is regular. Let `x_r` be orbits of the end Hamiltonians `H'_r` with
`∑ r, CZ(x_r) + dim P = dim_ℂ F + 1`, so that the pairs `(p, u)` of a parameter and a solution with
ends `x_r` have index one, and let `w_n` be Floer pairs of pants in `B` for the data at `p_n ∈ C`,
of energy at most `E`, whose loops along every end `r` converge uniformly to `x_r`. Then along a
subsequence `p_n` converges to some `p₀ ∈ C`, `w_n` converges in `C¹`, locally uniformly on `S`, to
a Floer pair of pants `v` in `B` of energy at most `E` for the data at `p₀`, and one of the
following holds.

* The loops of `v` along every end `r` converge uniformly to `x_r`.
* There are an end `q` and an orbit `y` of `H'_q` with `CZ(y) + 1 = CZ(x_q)` such that the loops of
  `v` converge to `y` along `q` and to `x_r` along every other end `r`, and the extended operator at
  `(p₀, v)` is bijective. Moreover there are a connecting trajectory `g` in `B` for `(H'_q, J_q)`
  from `y` to `x_q`, whose linearized operator is surjective with one-dimensional kernel, and
  heights `σ_n → ∞` such that the maps `w_n ∘ φ'_q` translated by `(σ_n, 0)` converge to `g` in
  `C¹`, locally uniformly on the plane, along the same subsequence. -/
theorem exists_subseq_tendsto_floerPairsOfPants_family_or_broken
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x)) {C : Set P}
    (hC : IsCompact C) (hCO : C ⊆ O) {E : ℝ}
    (hreg : ∀ p ∈ C, ∀ b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
    (hregEnd : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) v))
    {x : Puncture → ℝ → F}
    (hx : ∀ r t, HasDerivAt (x r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) +
          Module.finrank ℝ P = Module.finrank ℂ F + 1)
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {w : ℕ → ℝ × ℝ → F}
    (hw : ∀ n, w n ∈ ω.floerPairsOfPants (K (p n)) (J (p n)) H B E
      fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r))
    (hwx : ∀ n r, TendstoUniformly (fun s t ↦ (w n ∘ positiveEndChart r) (s, t)) (x r) atTop) :
    ∃ (φ : ℕ → ℕ) (p₀ : P) (v : ℝ × ℝ → F), StrictMono φ ∧
      p₀ ∈ C ∧ Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      TendstoLocallyUniformlyOn (fun n ↦ w (φ n)) v atTop thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop
        thricePuncturedSphereReal ∧
      ((v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E
          (fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r)) ∧
        ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (x r) atTop) ∨
      ∃ (q : Puncture) (y : ℝ → F) (hy : ∀ t, HasDerivAt y
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
          (g : ℝ × ℝ → F) (σ : ℕ → ℝ),
        ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs q))
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 =
          ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs q))
            (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt) ∧
        v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E
          (fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (update x q y r)) ∧
        (∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (update x q y r)
          atTop) ∧
        Bijective (ω.floerPairOfPantsExtendedOperator K J p₀ v) ∧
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
  obtain ⟨φ, p₀, v, y, hy, hφ, hp₀, hpp₀, hv, hvy, hconv, hdconv, hdrop, hsum⟩ :=
    exists_subseq_tendsto_floerPairsOfPants_family_and_orbitConleyZehnderIndex_le hω hO hKH hH hHs
      hB hJeq hL hnd hKs hKt hJ hJc hC hCO hreg hregEnd hx hp hw hwx
  by_cases hyx : y = x
  · subst hyx
    exact ⟨φ, p₀, v, hφ, hp₀, hpp₀, hconv, hdconv, .inl ⟨hv, hvy⟩⟩
  -- Exactly one end breaks, and the index drops there by one.
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hyx
  obtain ⟨hCZ, hCZeq, hsum'⟩ := Finset.add_eq_and_forall_eq_and_sum_add_eq_of_sum_le_sum_add
    (fun r _ ↦ (hdrop r).elim (fun h ↦ by simp only [h, le_refl]) (le_of_add_le_of_nonneg_left ·
      zero_le_one)) (by linarith) (Finset.mem_univ q) ((hdrop q).resolve_left hq)
  have hother (r : Puncture) (hr : r ≠ q) : y r = x r := (hdrop r).resolve_right fun h ↦
    (lt_add_one _).not_ge (h.trans_eq (hCZeq r (Finset.mem_univ r) hr).symm)
  have hupd : update x q (y q) = y := by
    rw [update_eq_iff]
    exact ⟨rfl, fun r hr ↦ (hother r hr).symm⟩
  have hO₀ := hCO hp₀
  have hs {c : P} (hc : c ∈ O) : MapsTo (Prod.mk c) thricePuncturedSphereReal
    (O ×ˢ thricePuncturedSphereReal) := fun _ ↦ mk_mem_prod hc
  obtain ⟨ψ, σ, g, hψ, hσ, hg, hsurj, hker, hgconv, hgdconv⟩ :=
    exists_subseq_isConnectingTrajectory_of_orbitConleyZehnderIndex_le (K := fun c : O ↦ K c)
      (J := fun c ↦ J c) hω (fun c ↦ hKH c c.property q) (hH q) (hHs q) hB
      (fun c ↦ hJeq c c.property q) (hL q) (hnd q)
      (fun c ↦ hKs.comp_prodMap_prodMk_right (hs c.property))
      (fun c ↦ hKt.comp_prodMap_prodMk_right (hs c.property))
      (fun c ↦ hJ.comp_prodMap_prodMk_right (hs c.property)) (hregEnd q)
      (c := fun n ↦ ⟨p (φ n), hCO (hp _)⟩) (fun n ↦ hw (φ n)) (c₀ := ⟨p₀, hO₀⟩) (hJc p₀ hO₀) hv
      hconv hdconv (fun n ↦ hwx (φ n) q) (hvy q) (hx q) (hy q) hq hCZ.ge
  -- The limit is regular of index zero.
  obtain ⟨hfred, hind⟩ := isFredholm_floerPairOfPantsExtendedOperator_and_index_eq hω (hKH p₀ hO₀)
    hH hHs hB (hJeq p₀ hO₀) hL hnd (hKs.comp_prodMap_prodMk_right (hs hO₀))
    (hKt.comp_prodMap_prodMk_right (hs hO₀)) (hJ.comp_prodMap_prodMk_right (hs hO₀)) (hJc p₀ hO₀) hv
    hy hvy
  have hbij := ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
    (hreg p₀ hp₀ _ v hv) (Int.cast_eq_zero.1 (hind.trans (by linarith)))
  refine ⟨φ ∘ ψ, p₀, v, hφ.comp hψ, hp₀, hpp₀.comp hψ.tendsto_atTop,
    hconv.comp_tendsto hψ.tendsto_atTop, hdconv.comp_tendsto hψ.tendsto_atTop,
    .inr ⟨q, y q, hy q, g, σ, hCZ, ?_, ?_, hbij, hg, hsurj, hker, hσ, hgconv, hgdconv⟩⟩
  · rwa [hupd]
  · rwa [hupd]

/-- **Homotopies of Floer pairs of pants break at most once, and only at interior parameters.** Let
`(K_p, J_p)` be a homotopy of data on `S = ℂ ∖ {0, 1}` for `p ∈ [0, 1]`, defined and smooth over an
open set `O ⊇ [0, 1]` of real parameters, with ends independent of `p`, and let the compact set `B`,
the energy bound `E` and the end data be as in the theorem
`exists_subseq_tendsto_floerPairsOfPants_family_and_orbitConleyZehnderIndex_le` of this
namespace.
Suppose that the data at `p = 0` and `p = 1` are regular (`hregBdry`), that the homotopy is regular
over `(0, 1)`, that is, the extended operators at its solutions are surjective (`hreg`), and that
the linearized operators of the nonstationary connecting trajectories of the end data are surjective
(`hregEnd`).

Let `x_r` be orbits of the end Hamiltonians `H'_r` with `∑ r, CZ(x_r) = dim_ℂ F`, and let `w_n` be
Floer pairs of pants in `B` for the data at `p_n ∈ [0, 1]`, of energy at most `E`, whose loops along
every end `r` converge uniformly to `x_r`. Then along a subsequence `p_n` converges to some
`p₀ ∈ [0, 1]`, `w_n` converges in `C¹`, locally uniformly on `S`, to a Floer pair of pants `v` in
`B` of energy at most `E` for the data at `p₀`, and one of the following holds.

* The loops of `v` along every end `r` converge uniformly to `x_r`. If `p₀` is `0` or `1`, then the
  linearized operator of `v` is bijective, so `v` is one of the rigid solutions counted by the
  product for the data at `p₀`.
* The parameter `p₀` lies in `(0, 1)`, and there are an end `q` and an orbit `y` of `H'_q` with
  `CZ(y) + 1 = CZ(x_q)` such that the loops of `v` converge to `y` along `q` and to `x_r` along
  every other end `r`. The linearized operator of `v` is injective with one-dimensional cokernel,
  and the extended operator at `(p₀, v)` is bijective. Moreover there are a connecting trajectory
  `g` in `B` for `(H'_q, J_q)` from `y` to `x_q`, whose linearized operator is surjective with
  one-dimensional kernel, and heights `σ_n → ∞` such that the maps `w_n ∘ φ'_q` translated by
  `(σ_n, 0)` converge to `g` in `C¹`, locally uniformly on the plane, along the same subsequence. -/
theorem exists_subseq_tendsto_floerPairsOfPants_homotopy_or_broken
    {K : ℝ → ℂ → F → ℂ →L[ℝ] ℝ} {J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F} {O : Set ℝ}
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x))
    (hIO : Icc 0 1 ⊆ O) {E : ℝ}
    (hregBdry : ∀ p ∈ ({0, 1} : Set ℝ), ∀ b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hreg : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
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
      Module.finrank ℂ F)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Icc (0 : ℝ) 1) {w : ℕ → ℝ × ℝ → F}
    (hw : ∀ n, w n ∈ ω.floerPairsOfPants (K (p n)) (J (p n)) H B E
      fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r))
    (hwx : ∀ n r, TendstoUniformly (fun s t ↦ (w n ∘ positiveEndChart r) (s, t)) (x r) atTop) :
    ∃ (φ : ℕ → ℕ) (p₀ : ℝ) (v : ℝ × ℝ → F), StrictMono φ ∧
      p₀ ∈ Icc (0 : ℝ) 1 ∧ Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      TendstoLocallyUniformlyOn (fun n ↦ w (φ n)) v atTop thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop
        thricePuncturedSphereReal ∧
      ((v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E
          (fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r)) ∧
        (∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (x r) atTop) ∧
        (p₀ ∈ ({0, 1} : Set ℝ) → Bijective (ω.floerConformalSobolevOperator
          thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v))) ∨
      p₀ ∈ Ioo (0 : ℝ) 1 ∧ ∃ (q : Puncture) (y : ℝ → F) (hy : ∀ t, HasDerivAt y
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
          (g : ℝ × ℝ → F) (σ : ℕ → ℝ),
        ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs q))
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 =
          ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs q))
            (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt) ∧
        v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E
          (fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (update x q y r)) ∧
        (∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (update x q y r)
          atTop) ∧
        Injective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v) ∧
        Module.finrank ℝ (Lp F 2 (volume.restrict thricePuncturedSphereReal) ⧸
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v).range) = 1 ∧
        Bijective (ω.floerPairOfPantsExtendedOperator K J p₀ v) ∧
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
  have hIoo {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (h : p ∉ ({0, 1} : Set ℝ)) : p ∈ Ioo (0 : ℝ) 1 := by
    rw [← Icc_sdiff_both]
    exact ⟨hp, h⟩
  -- Regular data at the ends of the homotopy have surjective extended operators.
  have hreg' : ∀ p ∈ Icc (0 : ℝ) 1, ∀ b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u) := fun p hp b u hu ↦ by
    by_cases h : p ∈ ({0, 1} : Set ℝ)
    · rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_def,
      ← ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_coprod]
      exact LinearMap.surjective_coprod_of_surjective_left _ (hregBdry p h b u hu)
    · exact hreg p (hIoo hp h) b u hu
  obtain ⟨φ, p₀, v, hφ, hp₀, hpp₀, hconv, hdconv, h⟩ :=
    exists_subseq_tendsto_floerPairsOfPants_family_or_broken hω hO hKH hH hHs hB hJeq hL hnd hKs hKt
      hJ hJc isCompact_Icc hIO hreg' hregEnd hx (by rw [hindex, Module.finrank_self, Nat.cast_one])
      hp hw hwx
  refine ⟨φ, p₀, v, hφ, hp₀, hpp₀, hconv, hdconv, h.imp ?_ ?_⟩
  · -- Over the ends of the homotopy the limit is a regular solution of index zero.
    rintro ⟨hv, hvx⟩
    refine ⟨hv, hvx, fun h₀ ↦ ?_⟩
    have hO₀ := hIO hp₀
    have hs : MapsTo (Prod.mk p₀) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
      fun _ ↦ mk_mem_prod hO₀
    obtain ⟨hfred, hind⟩ :=
      isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω
        (hKH p₀ hO₀) hH hHs hB (hJeq p₀ hO₀) hL hnd (hKs.comp_prodMap_prodMk_right hs)
        (hKt.comp_prodMap_prodMk_right hs) (hJ.comp_prodMap_prodMk_right hs) (hJc p₀ hO₀) hv hx hvx
    rw [hindex, sub_self, Int.cast_eq_zero] at hind
    exact ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
      (hregBdry p₀ h₀ _ v hv) hind
  · rintro ⟨q, y, hy, g, σ, hCZ, hv, hvy, hbij, h⟩
    -- The parameter direction spans the cokernel, so the limit is not regular for the data at `p₀`.
    have hsplit := hbij
    rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_def,
      ← ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coprod, LinearMap.bijective_coprod_iff, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe] at hsplit
    obtain ⟨hinj, hinj', hcompl⟩ := hsplit
    have hcoker := (ContinuousLinearMap.parameterToCokerEquiv _ _ hcompl hinj').finrank_eq.symm
    rw [Module.finrank_self] at hcoker
    refine ⟨hIoo hp₀ fun h₀ ↦ ?_, q, y, hy, g, σ, hCZ, hv, hvy, hinj, hcoker, hbij, h⟩
    rw [LinearMap.range_eq_top.2 (hregBdry p₀ h₀ _ v hv), Module.finrank_zero_of_subsingleton]
      at hcoker
    exact zero_ne_one hcoker

end TauCeti.SymplecticForm
