/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Compactification
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.EnergyBound
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Family.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family
import TauCeti.Topology.ContinuousMap.CompactConvergence.Basic

/-!
# The compactified moduli space of a family of Floer pairs of pants

On the pair of pants `S = ℂ ∖ {0, 1}` let the perturbation `K_p` and the almost complex structures
`J_p(z, x)` depend on a parameter `p`, with data on the ends that do not depend on `p`. For a path,
`p ∈ [0, 1]`, this is a homotopy between two choices of data for the pair-of-pants product. The
solutions of the family over a set `C` of parameters are the pairs `(p, u)` of a parameter `p ∈ C`
and a finite-energy solution `u` of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p`, with
values in a subset `B` of a symplectic vector space and with asymptotic orbits `x_r` at the three
ends. This file defines the space of these pairs, and adds to it the limits of solutions of which a
trajectory breaks off at an end.

* `TauCeti.SymplecticForm.floerPairOfPantsFamilySpace` is the space of the solutions `(p, u)`, a
  subspace of the product of the space of parameters and `C(S, V)`.
* `TauCeti.SymplecticForm.BrokenPairOfPantsFamilySpace` is the space of once-broken solutions: a
  solution `(p, u)` with an orbit `y ≠ x_q` at one end `q`, and a connecting trajectory from `y` to
  `x_q` modulo translation. It is a once-broken pair of pants for the data at `p`
  (`TauCeti.SymplecticForm.BrokenPairOfPantsFamilySpace.toBroken`).
* `TauCeti.SymplecticForm.pairOfPantsFamilyBreakingFilter` is the filter of the solutions converging
  to a once-broken one. The solutions close to a once-broken one may have different parameters;
  along the filter the parameters converge to that of the once-broken one.
* `TauCeti.SymplecticForm.CompactifiedPairOfPantsFamilySpace` is the space of solutions with a point
  adjoined for each once-broken solution `b`, to which `pairOfPantsFamilyBreakingFilter b`
  converges.

Let `K_p(z, x)` and `J_p(z, x)` be smooth in `(p, z, x)` on `O × S × V`, for an open set `O` of a
finite-dimensional space `P`, and let `C ⊆ O` and `B` be compact. Let the data be cylindrical beyond
some height on every end `r`: there `K_p` is `H_r(t) dt`, for a `1`-periodic Hamiltonian `H_r`, and
`J_p` is `J_r(t, x)`, both independent of `p`. Under these assumptions the results are as follows.

* **Bounded energy.** If the structures `J_p` are tamed by `ω` on `B` for `p ∈ C`, one energy bound
  serves for all solutions of the family over `C` in `B` with given asymptotic orbits
  (`TauCeti.SymplecticForm.exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsFamilySpace`).
* **Hausdorff.** Under the same condition the compactified space is Hausdorff
  (`TauCeti.SymplecticForm.t2Space_compactifiedPairOfPantsFamilySpace`). This needs neither
  regularity nor nondegenerate orbits.
* **Finite.** Let `V` be a complex inner product space of dimension `n` with `ω = Im ⟪·, ·⟫`, let
  the structures `J_p` be compatible with `ω`, let the suspended Hamiltonian vector fields of the
  end Hamiltonians be globally Lipschitz, with nondegenerate orbits in `B`, and let the family over
  `C` and the nonstationary connecting trajectories at the ends be regular. If
  `∑ r, CZ(x_r) + dim P = n`, so that the extended operators at the solutions have index zero,
  there are finitely many solutions
  (`finite_floerPairOfPantsFamilySpace_of_sum_orbitConleyZehnderIndex_add_finrank_eq`).
  If `∑ r, CZ(x_r) + dim P = n + 1`, so that they have index one, there are finitely many
  once-broken solutions (`TauCeti.SymplecticForm.finite_brokenPairOfPantsFamilySpace`).
* **Compact.** In the latter case the compactified space is compact
  (`TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsFamilySpace`).

Here the index of a solution `(p, u)` is that of its extended operator, which is the index of the
linearized operator `D_{p,u}` at fixed parameter plus `dim P`. For `P = ℝ` and `C = [0, 1]` the
once-broken solutions are the pairs of a solution of index zero in the family (`D_{p,u}` has index
`-1`) and a trajectory of index one. They are the terms by which the operation of the path fails
to commute with the Floer differentials. The spaces for a single choice of data are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Compactification`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on homotopies of Floer data and the solutions of index `-1` that
  define the chain homotopy.
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **moduli space of a family of Floer pairs of pants** in `B` over a set `C` of parameters,
with asymptotic loops `y_r`: the pairs `(p, f)` of a parameter `p ∈ C` and an element `f` of the
moduli space `TauCeti.SymplecticForm.floerPairOfPantsSpace` for the data `(K_p, J_p)`. The end
Hamiltonians `H_r` do not depend on the parameter. It is a subset of the product of the space of
parameters and the space `C(S, V)` with the compact-open topology, for `S = ℂ ∖ {0, 1}`. -/
def floerPairOfPantsFamilySpace (ω : SymplecticForm V) (K : P → ℂ → V → ℂ →L[ℝ] ℝ)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ) (B : Set V)
    (C : Set P) (y : Puncture → ℝ → V) : Set (P × C(thricePuncturedSphereReal, V)) :=
  {f | f.1 ∈ C ∧ f.2 ∈ ω.floerPairOfPantsSpace (K f.1) (J f.1) H B y}

/-- The space of **once-broken solutions of a family of data** in `B` over a set `C` of parameters,
with asymptotic orbits `x_r`: an end `q`, an orbit `y ≠ x_q` in `B` of the end Hamiltonian `H'_q`, a
solution `(p, u)` of the family over `C` with the orbit `y` at `q` and the orbits `x_r` at the other
ends `r`, and the class modulo translation of a connecting trajectory in `B` from `y` to `x_q`. -/
abbrev BrokenPairOfPantsFamilySpace (ω : SymplecticForm V) (K : P → ℂ → V → ℂ →L[ℝ] ℝ)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ)
    (Je : Puncture → ℝ → V → AlmostComplexStructure V) (B : Set V) (C : Set P)
    (x : Puncture → ℝ → V) : Type _ :=
  Σ (q : Puncture) (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧ y ≠ x q}),
    ω.floerPairOfPantsFamilySpace K J H B C (update x q y) ×
      ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)

variable {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : Puncture → ℝ → V → ℝ}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {C : Set P}
  {x : Puncture → ℝ → V}

/-- The elements of the moduli space of a family are the pairs of a parameter in `C` and an element
of the moduli space for the data at that parameter. -/
@[simp]
theorem mem_floerPairOfPantsFamilySpace {f : P × C(thricePuncturedSphereReal, V)} :
    f ∈ ω.floerPairOfPantsFamilySpace K J H B C x ↔
      f.1 ∈ C ∧ f.2 ∈ ω.floerPairOfPantsSpace (K f.1) (J f.1) H B x :=
  Iff.rfl

/-- A once-broken solution `b` of a family, with its solution at the parameter `p`, as a once-broken
pair of pants for the data at `p`. -/
abbrev BrokenPairOfPantsFamilySpace.toBroken (b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x) :
    ω.BrokenPairOfPantsSpace (K b.2.2.1.val.1) (J b.2.2.1.val.1) H Je B x :=
  ⟨b.1, b.2.1, ⟨b.2.2.1.val.2, (mem_floerPairOfPantsFamilySpace.1 b.2.2.1.property).2⟩, b.2.2.2⟩

variable [TopologicalSpace P]

/-- The filter on the moduli space of a family of the solutions that **converge to the once-broken
solution** `b`, a solution `(p, u)` with a trajectory `v` broken off at the end `q`: the solutions
`(p', u')` close to `(p, u)` such that the end of `u'` at `q` passes near `v` under the translation
flow at large times (`Flow.passingFilter`). This does not depend on the representative of the class
of `v`; see `TauCeti.SymplecticForm.mem_pairOfPantsFamilyBreakingFilter_iff`. -/
noncomputable def pairOfPantsFamilyBreakingFilter
    (b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x) :
    Filter (ω.floerPairOfPantsFamilySpace K J H B C x) :=
  comap Subtype.val (𝓝 b.2.2.1.val) ⊓ comap (fun f ↦ f.val.2.comp (positiveEndLift b.1))
    ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop b.2.2.2.out.val)

/-- The filter of a once-broken solution, in terms of any representative of the trajectory. -/
theorem pairOfPantsFamilyBreakingFilter_eq {b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) :
    pairOfPantsFamilyBreakingFilter b =
      comap Subtype.val (𝓝 b.2.2.1.val) ⊓ comap (fun f ↦ f.val.2.comp (positiveEndLift b.1))
        ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop v.val) := by
  rw [pairOfPantsFamilyBreakingFilter, ConnectingModuliSpace.passingFilter_out_eq
    (fun e ↦ tendsto_atTop_add_const_left _ e tendsto_id) hv]

/-- A set belongs to the filter of a once-broken solution, whose members are `(p, u)` and the class
of `v`, exactly when it contains every solution of the family that lies in a given neighbourhood of
`(p, u)` and whose translate by `σ` along the end `q` lies in a given neighbourhood of `v`, for some
sufficiently large `σ`. -/
theorem mem_pairOfPantsFamilyBreakingFilter_iff
    {b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) {s : Set (ω.floerPairOfPantsFamilySpace K J H B C x)} :
    s ∈ pairOfPantsFamilyBreakingFilter b ↔ ∃ U ∈ 𝓝 b.2.2.1.val, ∃ W ∈ 𝓝 v.val, ∃ ρ,
      ∀ f : ω.floerPairOfPantsFamilySpace K J H B C x, f.val ∈ U → ∀ σ ≥ ρ,
        translationFlow ((1, 0) : ℝ × ℝ) σ (f.val.2.comp (positiveEndLift b.1)) ∈ W → f ∈ s := by
  rw [pairOfPantsFamilyBreakingFilter_eq hv,
    Flow.mem_comap_inf_comap_passingFilter_iff atTop_basis]
  simp only [true_and, mem_Ici, ge_iff_le]

/-- Solutions which converge to the solution `(p, u)` of a once-broken solution `b`, and whose ends
at `q` translated by `σ → ∞` converge to the trajectory of `b`, converge to `b`. -/
theorem tendsto_pairOfPantsFamilyBreakingFilter
    {b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) {α : Type*} {l : Filter α}
    {f : α → ω.floerPairOfPantsFamilySpace K J H B C x} {σ : α → ℝ} (hσ : Tendsto σ l atTop)
    (hfu : Tendsto (fun k ↦ (f k).val) l (𝓝 b.2.2.1.val))
    (hfv : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ k)
      ((f k).val.2.comp (positiveEndLift b.1))) l (𝓝 v.val)) :
    Tendsto f l (pairOfPantsFamilyBreakingFilter b) := by
  rw [pairOfPantsFamilyBreakingFilter_eq hv]
  exact tendsto_inf.2 ⟨tendsto_comap_iff.2 hfu,
    tendsto_comap_iff.2 (Flow.tendsto_passingFilter hσ hfv)⟩

/-- Solutions converging to a once-broken solution converge to its member `(p, u)`: their parameters
converge to `p`, and the maps converge to `u` locally uniformly on `S`. -/
theorem tendsto_val_pairOfPantsFamilyBreakingFilter
    (b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x) :
    Tendsto Subtype.val (pairOfPantsFamilyBreakingFilter b) (𝓝 b.2.2.1.val) :=
  tendsto_comap.mono_left inf_le_left

/-- Along the filter of a once-broken solution, the ends at `q` converge to the filter of the maps
passing near any representative of the trajectory. -/
theorem tendsto_comp_positiveEndLift_pairOfPantsFamilyBreakingFilter
    {b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) :
    Tendsto (fun f ↦ f.val.2.comp (positiveEndLift b.1)) (pairOfPantsFamilyBreakingFilter b)
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop v.val) := by
  rw [pairOfPantsFamilyBreakingFilter_eq hv]
  exact tendsto_comap.mono_left inf_le_right

instance [FirstCountableTopology P] (b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x) :
    (pairOfPantsFamilyBreakingFilter b).IsCountablyGenerated := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  exact Inf.isCountablyGenerated _ _

/-- The filter of a once-broken solution has a basis of open sets: it contains the interiors of its
members. -/
theorem interior_mem_pairOfPantsFamilyBreakingFilter
    {b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x}
    {s : Set (ω.floerPairOfPantsFamilySpace K J H B C x)}
    (hs : s ∈ pairOfPantsFamilyBreakingFilter b) :
    interior s ∈ pairOfPantsFamilyBreakingFilter b :=
  Flow.interior_mem_comap_nhds_inf_comap_passingFilter continuous_subtypeVal
    ((ContinuousMap.continuous_precomp _).comp (continuous_snd.comp continuous_subtypeVal)) hs

/-- **Once-broken solutions are separated from solutions.** Solutions of the family close to a
once-broken solution are not close to a solution, since the pair of pants of the once-broken one has
another orbit at the end where it is broken. -/
theorem disjoint_pairOfPantsFamilyBreakingFilter_nhds [T2Space P]
    (b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x)
    (f : ω.floerPairOfPantsFamilySpace K J H B C x) :
    Disjoint (pairOfPantsFamilyBreakingFilter b) (𝓝 f) := by
  refine (tendsto_val_pairOfPantsFamilyBreakingFilter b).disjoint (disjoint_nhds_nhds.2 fun h ↦ ?_)
    (continuous_subtypeVal.tendsto f)
  exact update_ne_self_iff.2 b.2.1.property.2
    (ends_unique_of_mem_floerPairOfPantsSpace b.2.2.1.property.2 (h ▸ f.property.2))

/-- The **compactified moduli space of a family of Floer pairs of pants** in `B` over a set `C` of
parameters, with asymptotic orbits `x_r`: the solutions `(p, u)` of the family together with the
once-broken ones, where the solutions close to a once-broken one `b`, in the sense of
`TauCeti.SymplecticForm.pairOfPantsFamilyBreakingFilter`, form the punctured neighbourhoods of `b`.
Only solutions broken once are added. Compactness is proved for regular families and solutions of
index one, which break at most once; see
`TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsFamilySpace`. -/
abbrev CompactifiedPairOfPantsFamilySpace (ω : SymplecticForm V) (K : P → ℂ → V → ℂ →L[ℝ] ℝ)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ)
    (Je : Puncture → ℝ → V → AlmostComplexStructure V) (B : Set V) (C : Set P)
    (x : Puncture → ℝ → V) : Type _ :=
  AdjoinPoints (pairOfPantsFamilyBreakingFilter : ω.BrokenPairOfPantsFamilySpace K J H Je B C x → _)

end Defs

section Hausdorff

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]

section EnergyBound

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {O C : Set P}

/-- **One energy bound for the moduli space of a family.** Let `K_p`, for `p` in a compact set `C`,
be equal to `H_q(t) dt` beyond `T₀` on every end `q`, for `1`-periodic Hamiltonians `H_q` that do
not depend on `p`, let `B` be compact, and let the structures `J_p(z, x)` be tamed by `ω` for
`z ∈ S` and `x ∈ B`. Suppose that the components `K_p(z, x) 1` and `K_p(z, x) i` of the perturbation
are `C³` and the structures `J_p(z, x)` are `C²` in `(p, z, x)` on `O × S × V`, for an open set `O`
containing `C`. Then the solutions `(p, u)` of the family over `C` in `B` with ends `y_r` have
uniformly bounded energy: for some `E`, every extension to the plane of every `u` belongs to
`TauCeti.SymplecticForm.floerPairsOfPants` for `E` and the data at `p`. -/
theorem exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsFamilySpace (hO : IsOpen O)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J p z x))
    (hKs : ContDiffOn ℝ 3
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ 3
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hC : IsCompact C) (hCO : C ⊆ O) (y : Puncture → ℝ → V) :
    ∃ E, 0 ≤ E ∧ ∀ f ∈ ω.floerPairOfPantsFamilySpace K J H B C y, ∀ u : ℝ × ℝ → V,
      (∀ z, f.2 z = u z) → u ∈ ω.floerPairsOfPants (K f.1) (J f.1) H B E
        fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) := by
  obtain ⟨E, hE, h⟩ := exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction_family hO
    hKH hH hB hJt (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num)) hC hCO
    fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)
  refine ⟨E, hE, fun f ⟨hp, hf⟩ u hfu ↦ ?_⟩
  have hs : MapsTo (Prod.mk f.1) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod (hCO hp)
  obtain ⟨⟨E', hu⟩, -⟩ := (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq hfu).1 hf
  exact h f.1 hp u (contDiffOn_of_mem_floerPairsOfPants (ℓ := 2)
    ((hKs.comp_prodMap_prodMk_right hs).of_le (by norm_num))
    ((hKt.comp_prodMap_prodMk_right hs).of_le (by norm_num)) (hJ.comp_prodMap_prodMk_right hs) hu)
    (mapsTo_of_mem_floerPairsOfPants hu) (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu)
    (tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu)

end EnergyBound

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {O C : Set P}
  {x : Puncture → ℝ → V}
  (hO : IsOpen O)
  (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J p z x))
  (hJeq : ∀ p ∈ C, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hC : IsCompact C) (hCO : C ⊆ O)

include hO hKH hH hB hJt hJeq hKs hKt hJ hC hCO

/-- **Different once-broken solutions are separated.** Under the assumptions of
`TauCeti.SymplecticForm.t2Space_compactifiedPairOfPantsFamilySpace`, in particular with `B` and `C`
compact and the structures `J_p` tamed by `ω` on `B` for `p ∈ C`, no solutions of the family are
close to two different once-broken solutions. -/
theorem disjoint_pairOfPantsFamilyBreakingFilter
    {b b' : ω.BrokenPairOfPantsFamilySpace K J H Je B C x} (hbb' : b ≠ b') :
    Disjoint (pairOfPantsFamilyBreakingFilter b) (pairOfPantsFamilyBreakingFilter b') := by
  by_contra hcon
  have := neBot_iff.2 (disjoint_iff.not.1 hcon)
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsFamilySpace hO hKH
    hH hB hJt (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp)) hC hCO x
  have hs (f : ω.floerPairOfPantsFamilySpace K J H B C x) :
      MapsTo (Prod.mk f.val.1) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod (hCO f.property.1)
  have hu := (tendsto_val_pairOfPantsFamilyBreakingFilter b).mono_left
    (inf_le_left (b := pairOfPantsFamilyBreakingFilter b'))
  have hu' := (tendsto_val_pairOfPantsFamilyBreakingFilter b').mono_left
    (inf_le_right (a := pairOfPantsFamilyBreakingFilter b))
  have hv := (tendsto_comp_positiveEndLift_pairOfPantsFamilyBreakingFilter
    (Quotient.out_eq b.2.2.2)).mono_left (inf_le_left (b := pairOfPantsFamilyBreakingFilter b'))
  have hv' := (tendsto_comp_positiveEndLift_pairOfPantsFamilyBreakingFilter
    (Quotient.out_eq b'.2.2.2)).mono_left (inf_le_right (a := pairOfPantsFamilyBreakingFilter b))
  -- The limits of the parameters agree, so both are once-broken pairs of pants for the same data.
  obtain ⟨q, y, ⟨⟨p, g⟩, hg⟩, m⟩ := b
  obtain ⟨q', y', ⟨⟨p', g'⟩, hg'⟩, m'⟩ := b'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (tendsto_nhds_unique hu hu')
  have h := BrokenPairOfPantsSpace.eq_of_tendsto
    (ι := ω.floerPairOfPantsFamilySpace K J H B C x) (K := fun f ↦ K f.val.1)
    (J := fun f ↦ J f.val.1) (f := fun f ↦ f.val.2)
    (b := (⟨q, y, ⟨g, hg.2⟩, m⟩ : ω.BrokenPairOfPantsSpace (K p) (J p) H Je B x))
    (b' := ⟨q', y', ⟨g, hg'.2⟩, m'⟩) hB (fun f ↦ hJt _ f.property.1)
    (fun f ↦ hKs.comp_prodMap_prodMk_right (hs f)) (fun f ↦ hKt.comp_prodMap_prodMk_right (hs f))
    (fun f ↦ hJ.comp_prodMap_prodMk_right (hs f)) (fun f ↦ f.property.2)
    (fun f ↦ hE _ f.property) (fun f ↦ hKH _ f.property.1) hH (fun f ↦ hJeq _ f.property.1)
    ((continuous_snd.tendsto _).comp hu) ((continuous_snd.tendsto _).comp hu') hv hv'
  cases h
  exact hbb' rfl

/-- **The compactified moduli space of a family is Hausdorff.** Let `C` be a compact set of
parameters. For `p ∈ C` let `K_p` be equal to `H_q(t) dt` beyond `T₀` on every end `q`, for
`1`-periodic Hamiltonians `H_q` that do not depend on `p`, and let the perturbation and `J_p(z, x)`
be smooth in `(p, z, x)` on `O × S × V`, for `S = ℂ ∖ {0, 1}` and an open set `O` containing `C`.
Suppose that beyond `T₀` the structures `J_p(z, x)`, read in the positive end chart of every end
`r`, are `J_r(t, x)`, independent of `p`, and that they are tamed by `ω` for `x` in the compact set
`B`. Then the space of solutions and once-broken solutions of the family over `C` in `B` with
asymptotic orbits `x_r` is Hausdorff. No nondegeneracy or regularity is needed. -/
theorem t2Space_compactifiedPairOfPantsFamilySpace :
    T2Space (ω.CompactifiedPairOfPantsFamilySpace K J H Je B C x) :=
  AdjoinPoints.t2Space (fun _ _ ↦ interior_mem_pairOfPantsFamilyBreakingFilter)
    (fun _ _ ↦ disjoint_pairOfPantsFamilyBreakingFilter hO hKH hH hB hJt hJeq hKs hKt hJ hC hCO)
    disjoint_pairOfPantsFamilyBreakingFilter_nhds

end Hausdorff

section Index

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {O : Set P}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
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
  (hC : IsCompact C) (hCO : C ⊆ O)
  (hreg : ∀ p ∈ C, ∀ E b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
    Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
  (hregEnd : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (Je r) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) →
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H r w.2) v))
  {x : Puncture → ℝ → F}
  (hx : ∀ r t, HasDerivAt (x r)
    (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hCO hreg hregEnd hx

/-- **The indices of the members of a once-broken solution of a family.** Under the standing
assumptions of `TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsFamilySpace`, in
particular with `B` compact, its orbits nondegenerate and the family regular over `C`, let
`∑ r, CZ(x_r) + dim P = dim_ℂ F + 1`, so that the solutions with asymptotic orbits `x_r` have index
one. Let `b` be a once-broken solution, with the intermediate orbit `y` at the end `q`. Then
`CZ(y) + 1 = CZ(x_q)`, so that the trajectory of `b` has index one, and the sum of the indices of
the ends of its pair of pants and of `dim P` is `dim_ℂ F`, so that the solution `(p, u)` of `b` is
rigid. -/
theorem BrokenPairOfPantsFamilySpace.orbitConleyZehnderIndex_add_one_eq_and_sum_add_eq
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) + Module.finrank ℝ P =
          Module.finrank ℂ F + 1)
    (b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x) :
    ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs b.1))
          (periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩) + 1 =
        ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs b.1))
          (continuous_iff_continuousAt.2 fun t ↦ (hx b.1 t).continuousAt) ∧
      ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          ((forall_update_iff x (a := b.1) fun _ z ↦ Continuous z).2
            ⟨periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩, fun r _ ↦
              continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt⟩ r) +
            Module.finrank ℝ P = Module.finrank ℂ F := by
  obtain ⟨hpC, hf⟩ := mem_floerPairOfPantsFamilySpace.1 b.2.2.1.property
  have hpO := hCO hpC
  have hs : MapsTo (Prod.mk b.2.2.1.val.1) thricePuncturedSphereReal
    (O ×ˢ thricePuncturedSphereReal) := fun _ ↦ mk_mem_prod hpO
  have hKs' := hKs.comp_prodMap_prodMk_right hs
  have hKt' := hKt.comp_prodMap_prodMk_right hs
  have hJ' := hJ.comp_prodMap_prodMk_right hs
  -- The solution is regular in the family, so its index is nonnegative.
  obtain ⟨u, -, ⟨E, hu⟩, huy⟩ := mem_floerPairOfPantsSpace.1 hf
  have hi := (isFredholm_floerPairOfPantsExtendedOperator_and_index_eq hω (hKH _ hpO) hH hHs hB
    (hJeq _ hpO) hL hnd hKs' hKt' hJ' (hJc _ hpO) hu (y := update x b.1 b.2.1)
    (ω.hasDerivAt_update_hamiltonianVectorField (fun r _ ↦ hx r)
      (mem_periodicOrbitsIn.1 b.2.1.property.1).2.1) huy).2
  rw [ContinuousLinearMap.index_of_surjective _ (hreg _ hpC _ _ u hu), Int.cast_natCast,
    sub_add_eq_add_sub] at hi
  have hv := isConnectingTrajectory_val b.2.2.2.out
  exact BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_add_eq hω (hKH _ hpO) hH
    hB (hJeq _ hpO) hL hnd hKs' hKt' hJ' (hJc _ hpO) hx hindex b.toBroken
    (sub_nonneg.1 (hi ▸ Nat.cast_nonneg _))
    (hregEnd _ _ _ _ hv (hv.exists_apply_ne_apply_zero b.2.1.property.2))

include hO hC

/-- **The moduli space of a family is finite in index zero.** Under the standing assumptions of
`TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsFamilySpace`, in particular with `B`
compact, its orbits nondegenerate and the family regular over the compact set `C`, let
`∑ r, CZ(x_r) + dim P = dim_ℂ F`. Then there are finitely many solutions `(p, u)` with `p ∈ C` in
`B` with asymptotic orbits `x_r`. -/
theorem finite_floerPairOfPantsFamilySpace_of_sum_orbitConleyZehnderIndex_add_finrank_eq
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) + Module.finrank ℝ P =
          Module.finrank ℂ F) :
    Finite (ω.floerPairOfPantsFamilySpace K J H B C x) := by
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsFamilySpace hO
    (fun p hp ↦ hKH p (hCO hp)) hH hB (fun p hp z hz x _ ↦ (hJc p (hCO hp) z hz x).tames)
    (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp)) hC hCO x
  have h :=
    finite_image_domRestrict_floerPairsOfPants_family_of_orbitConleyZehnderIndex_add_finrank_eq hω
      hO hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hC hCO (fun p hp ↦ hreg p hp E) hregEnd hx hindex
  refine (Finite.of_finite_image (f := Prod.map id DFunLike.coe) (h.subset ?_)
    (injective_id.prodMap DFunLike.coe_injective).injOn).to_subtype
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hfu, -, hux⟩ := mem_floerPairOfPantsSpace.1 hf.2
  exact ⟨(f.1, u), ⟨hf.1, hE f hf u hfu, hux⟩, Prod.ext rfl (funext fun z ↦ (hfu z).symm)⟩

/-- **Finiteness of the once-broken solutions of a family.** Under the standing assumptions of
`TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsFamilySpace`, in particular with `B`
compact, its orbits nondegenerate and the family regular over the compact set `C`, let
`∑ r, CZ(x_r) + dim P = dim_ℂ F + 1`. Then there are finitely many once-broken solutions `(p, u)`
with `p ∈ C` in `B` with asymptotic orbits `x_r`: there are finitely many intermediate orbits, and
for each of them both members are rigid. -/
theorem finite_brokenPairOfPantsFamilySpace
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) + Module.finrank ℝ P =
          Module.finrank ℂ F + 1) :
    Finite (ω.BrokenPairOfPantsFamilySpace K J H Je B C x) := by
  refine finite_sigma_prod_connectingModuliSpace
    (N := fun q y ↦ ω.floerPairOfPantsFamilySpace K J H B C (update x q y)) hB hL hnd
    fun q y hyB hyq f v ↦ ?_
  have hy := (mem_periodicOrbitsIn.1 hyB).2.1
  obtain ⟨h₁, h₂⟩ := BrokenPairOfPantsFamilySpace.orbitConleyZehnderIndex_add_one_eq_and_sum_add_eq
    hω hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hCO hreg hregEnd hx hindex
    ⟨q, ⟨y, hyB, hyq⟩, f, Quotient.mk _ v⟩
  have hpO := hCO f.property.1
  have hs : MapsTo (Prod.mk f.val.1) thricePuncturedSphereReal
    (O ×ˢ thricePuncturedSphereReal) := fun _ ↦ mk_mem_prod hpO
  exact ⟨finite_floerPairOfPantsFamilySpace_of_sum_orbitConleyZehnderIndex_add_finrank_eq hω hO hKH
    hH hHs hB hJeq hL hnd hKs hKt hJ hJc hC hCO hreg hregEnd
    (ω.hasDerivAt_update_hamiltonianVectorField (fun r _ ↦ hx r) hy) h₂,
    finite_connectingModuliSpace_positiveEndHamiltonian hω (hKH _ hpO) hH hB (hJeq _ hpO) hL hnd
      (hKs.comp_prodMap_prodMk_right hs) (hKt.comp_prodMap_prodMk_right hs)
      (hJ.comp_prodMap_prodMk_right hs) (hJc _ hpO) hx (hregEnd q) hy h₁⟩

/-- **The compactified moduli space of a family is compact in index one.** Let `F` be a complex
inner product space with the symplectic form `ω = Im ⟪·, ·⟫`, and let `O` be an open set of
parameters in a finite-dimensional space `P`. For every `p ∈ O` let `K_p` be equal to `H_q(t) dt`
beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q` independent of `p`, and let the
structures `J_p(z, x)`, beyond `T₀` and read in the positive end chart of every end `r`, be
`J_r(t, x)`, independent of `p`. Let the perturbation and `J_p(z, x)` be smooth in `(p, z, x)` on
`O × S × F`, for `S = ℂ ∖ {0, 1}`, with `J_p(z, x)` compatible with `ω`. Suppose that the suspended
Hamiltonian vector field of every end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is
globally Lipschitz, and that every `1`-periodic orbit in the compact set `B` of every `H'_r` is
nondegenerate.

Let `C ⊆ O` be compact, and suppose that the family is regular over `C`: the extended operator
(`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`) at every solution `(p, u)` in `B` with
`p ∈ C` is surjective (`hreg`), and so is the linearized operator of every nonstationary connecting
trajectory in `B` for `(H'_r, J_r)`, for every end `r` (`hregEnd`).

Let `x_r` be orbits of the `H'_r` with `∑ r, CZ(x_r) + dim P = dim_ℂ F + 1`. Then the space of
solutions and once-broken solutions of the family over `C` in `B` with asymptotic orbits `x_r` is
compact. The hypothesis `hHs` follows from the smoothness of the perturbation if `O` is nonempty; it
is there because the Conley–Zehnder indices in the statement refer to it. -/
theorem compactSpace_compactifiedPairOfPantsFamilySpace
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) + Module.finrank ℝ P =
          Module.finrank ℂ F + 1) :
    CompactSpace (ω.CompactifiedPairOfPantsFamilySpace K J H Je B C x) := by
  have := finite_brokenPairOfPantsFamilySpace hω hO hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hC hCO
    hreg hregEnd hx hindex
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsFamilySpace hO
    (fun p hp ↦ hKH p (hCO hp)) hH hB (fun p hp z hz x _ ↦ (hJc p (hCO hp) z hz x).tames)
    (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp)) hC hCO x
  refine AdjoinPoints.compactSpace_of_exists_subseq fun f ↦ ?_
  choose w hfw _ hwx using fun n ↦ mem_floerPairOfPantsSpace.1 (f n).property.2
  obtain ⟨φ, p₀, v, hφ, hp₀, hpp₀, hconv, -, h⟩ :=
    exists_subseq_tendsto_floerPairsOfPants_family_or_broken hω hO hKH hH hHs hB hJeq hL hnd hKs hKt
      hJ hJc hC hCO (fun p hp ↦ hreg p hp E) hregEnd hx hindex (fun n ↦ (f n).property.1)
      (fun n ↦ hE _ (f n).property _ (hfw n)) hwx
  obtain ⟨g, hgv, hfg⟩ :=
    ContinuousMap.exists_tendsto_of_tendstoLocallyUniformlyOn (fun n ↦ hfw (φ n)) hconv
  have hfpg : Tendsto (fun n ↦ (f (φ n)).val) atTop (𝓝 (p₀, g)) := hpp₀.prodMk_nhds hfg
  refine ⟨φ, hφ, ?_⟩
  rcases h with ⟨hv, hvx⟩ | ⟨q, y, hy, c, σ, hCZ, hv, hvy, -, hc, -, -, hσ, hconvσ, -⟩
  · -- The limit is a solution with the same ends.
    exact .inl ⟨⟨(p₀, g), hp₀, mem_floerPairOfPantsSpace.2 ⟨v, hgv, ⟨E, hv⟩, hvx⟩⟩,
      tendsto_subtype_rng.2 hfpg⟩
  · -- Otherwise the subsequence converges to a once-broken solution.
    have hyq : y ≠ x q := by
      rintro rfl
      linarith
    let b : ω.BrokenPairOfPantsFamilySpace K J H Je B C x :=
      ⟨q, ⟨y, mem_periodicOrbitsIn.2 ⟨hc.left_periodic, hy, hc.left_mem hB.isClosed⟩, hyq⟩,
        ⟨(p₀, g), hp₀, mem_floerPairOfPantsSpace.2 ⟨v, hgv, ⟨E, hv⟩, hvy⟩⟩,
        Quotient.mk _ ⟨⟨c, hc.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hc⟩⟩
    exact .inr ⟨b, tendsto_pairOfPantsFamilyBreakingFilter (b := b) rfl hσ hfpg
      ((tendsto_translationFlow_comp_positiveEndLift_iff (fun n ↦ hfw (φ n)) hσ).2 hconvσ)⟩

end Index

end TauCeti.SymplecticForm
