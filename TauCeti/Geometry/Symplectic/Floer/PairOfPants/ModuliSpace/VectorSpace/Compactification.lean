/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.PassingFilter
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Lift
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ModuliSpace
public import TauCeti.Topology.Constructions.AdjoinPoints
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Topology.ContinuousMap.CompactConvergence.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The compactified moduli space of Floer pairs of pants

Let `K` be a perturbation and `J(z, x)` a family of almost complex structures on the pair of pants
`S = ℂ ∖ {0, 1}`, which far out on every end `r`, read in the positive end chart `φ'_r`, are given
by a one-periodic Hamiltonian `H'_r` and by structures `J_r(t, x)`. The space
`TauCeti.SymplecticForm.floerPairOfPantsSpace` of the finite-energy Floer pairs of pants in a
compact subset `B` of a symplectic vector space `(V, ω)`, with asymptotic orbits `x_r`, is in
general not compact: a connecting trajectory can break off at an end. A sequence `f_k` can converge,
locally uniformly on `S`, to a pair of pants `u` whose orbit `y` at one end `q` is different from
`x_q`, while the translates `ζ ↦ f_k(φ'_q(ζ + (σ_k, 0)))` with `σ_k → ∞` converge to a trajectory
`v` from `y` to `x_q`. This file adds the pairs of `u` and the class of `v` modulo translation, the
once-broken pairs of pants, to the moduli space.

* `TauCeti.SymplecticForm.BrokenPairOfPantsSpace` is the space of once-broken pairs of pants. The
  end `q` is part of the data, so there are three kinds of them, as there are three terms in the
  Leibniz rule for the pair-of-pants product.
* `TauCeti.SymplecticForm.pairOfPantsBreakingFilter` is the filter of the elements of the moduli
  space converging to a once-broken pair of pants. It does not depend on the representative `v` of
  its class, since translating `v` by `e` amounts to adding `e` to `σ`: any representative gives the
  filter (`TauCeti.SymplecticForm.pairOfPantsBreakingFilter_eq`) and its sets
  (`TauCeti.SymplecticForm.mem_pairOfPantsBreakingFilter_iff`). Along it, the maps converge to `u`
  (`TauCeti.SymplecticForm.tendsto_val_pairOfPantsBreakingFilter`) and their ends at `q` to the
  filter of the maps passing near `v`
  (`TauCeti.SymplecticForm.tendsto_comp_positiveEndLift_pairOfPantsBreakingFilter`).
* `TauCeti.SymplecticForm.CompactifiedPairOfPantsSpace` is the moduli space with a point adjoined
  for each once-broken pair of pants `b`, to which `pairOfPantsBreakingFilter b` converges. The
  moduli space is an open subspace (`TauCeti.AdjoinPoints.isOpenEmbedding_of`).
* **Hausdorff.** Let the perturbation and `J(z, x)` be smooth on `S × V`, with `J(z, x)` tamed by
  `ω` for `x ∈ B`. Then the compactified moduli space is Hausdorff
  (`TauCeti.SymplecticForm.t2Space_compactifiedPairOfPantsSpace`). The limit `u` on `S` is unique,
  its asymptotic orbits determine the end `q` and the orbit `y`, and `v` is unique up to translation
  by the monotonicity of the action along the end. The uniqueness holds for limits of pairs of pants
  for varying data with the same ends and one energy bound
  (`TauCeti.SymplecticForm.BrokenPairOfPantsSpace.eq_of_tendsto`).
* **Compact.** Let `V` be a complex inner product space of dimension `n` with `ω = Im ⟪·, ·⟫`, and
  let the perturbation and `J(z, x)` be smooth on `S × V`, with `J(z, x)` compatible with `ω` and
  globally Lipschitz suspended Hamiltonian vector fields of the end Hamiltonians. Let the data be
  regular, with nondegenerate orbits in `B`, and let the Conley–Zehnder indices of the `x_r` have
  the sum `∑ r, CZ(x_r) = n + 1`, so that the solutions have Fredholm index one. Then both
  members of a once-broken pair of pants are rigid
  (`TauCeti.SymplecticForm.BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_eq`),
  there are finitely many of these pairs (`TauCeti.SymplecticForm.finite_brokenPairOfPantsSpace`),
  and the compactified moduli space is compact
  (`TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsSpace`).

The corresponding space for connecting trajectories is
`TauCeti.SymplecticForm.CompactifiedModuliSpace`, and that for data depending on a parameter is
`TauCeti.SymplecticForm.CompactifiedPairOfPantsFamilySpace`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at the
  ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the pair-of-pants product and convergence to broken
  trajectories.
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere TauCeti.Floer
open TauCeti.ConformalSobolev
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The space of **once-broken Floer pairs of pants** in `B` with asymptotic orbits `x_r`: an end
`q`, an orbit `y ≠ x_q` in `B` of the end Hamiltonian `H'_q`, a Floer pair of pants in `B` with the
orbit `y` at `q` and the orbits `x_r` at the other ends `r`, and the class modulo translation of a
connecting trajectory in `B` from `y` to `x_q`. -/
abbrev BrokenPairOfPantsSpace (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ)
    (Je : Puncture → ℝ → V → AlmostComplexStructure V) (B : Set V) (x : Puncture → ℝ → V) :
    Type _ :=
  Σ (q : Puncture) (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧ y ≠ x q}),
    ω.floerPairOfPantsSpace K J H B (update x q y) ×
      ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)

variable {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : Puncture → ℝ → V → ℝ}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {x : Puncture → ℝ → V}

/-- The filter on the moduli space of Floer pairs of pants with ends `x_r` of the maps that
**converge to the once-broken pair of pants** `b`, a pair of pants `u` with a trajectory `v` broken
off at the end `q`: the maps close to `u` whose end at `q` passes near `v` under the translation
flow at large times (`Flow.passingFilter`). A set belongs to it if it contains every element of the
moduli space that is sufficiently close to `u` and whose end at `q`, translated by some sufficiently
large `σ`, is sufficiently close to `v`, in the compact-open topologies. This does not depend on the
representative of the class of `v`; see
`TauCeti.SymplecticForm.mem_pairOfPantsBreakingFilter_iff`. -/
noncomputable def pairOfPantsBreakingFilter (b : ω.BrokenPairOfPantsSpace K J H Je B x) :
    Filter (ω.floerPairOfPantsSpace K J H B x) :=
  comap Subtype.val (𝓝 b.2.2.1.val) ⊓ comap (fun f ↦ f.val.comp (positiveEndLift b.1))
    ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop b.2.2.2.out.val)

/-- The filter of a broken pair of pants, in terms of any representative of the trajectory. -/
theorem pairOfPantsBreakingFilter_eq {b : ω.BrokenPairOfPantsSpace K J H Je B x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) :
    pairOfPantsBreakingFilter b =
      comap Subtype.val (𝓝 b.2.2.1.val) ⊓ comap (fun f ↦ f.val.comp (positiveEndLift b.1))
        ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop v.val) := by
  rw [pairOfPantsBreakingFilter, ConnectingModuliSpace.passingFilter_out_eq
    (fun e ↦ tendsto_atTop_add_const_left _ e tendsto_id) hv]

/-- Along the filter of a broken pair of pants, the ends at `q` converge to the filter of the maps
passing near any representative of the trajectory. -/
theorem tendsto_comp_positiveEndLift_pairOfPantsBreakingFilter
    {b : ω.BrokenPairOfPantsSpace K J H Je B x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) :
    Tendsto (fun f ↦ f.val.comp (positiveEndLift b.1)) (pairOfPantsBreakingFilter b)
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop v.val) := by
  rw [pairOfPantsBreakingFilter_eq hv]
  exact tendsto_comap.mono_left inf_le_right

/-- A set belongs to the filter of a broken pair of pants, whose members are `u` and the class of
`v`, exactly when it contains every element of the moduli space that lies in a given neighbourhood
of `u` and whose translate by `σ` along the end `q` lies in a given neighbourhood of `v`, for some
sufficiently large `σ`. -/
theorem mem_pairOfPantsBreakingFilter_iff {b : ω.BrokenPairOfPantsSpace K J H Je B x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) {s : Set (ω.floerPairOfPantsSpace K J H B x)} :
    s ∈ pairOfPantsBreakingFilter b ↔ ∃ U ∈ 𝓝 b.2.2.1.val, ∃ W ∈ 𝓝 v.val, ∃ ρ,
      ∀ f : ω.floerPairOfPantsSpace K J H B x, f.val ∈ U → ∀ σ ≥ ρ,
        translationFlow ((1, 0) : ℝ × ℝ) σ (f.val.comp (positiveEndLift b.1)) ∈ W → f ∈ s := by
  rw [pairOfPantsBreakingFilter_eq hv,
    Flow.mem_comap_inf_comap_passingFilter_iff atTop_basis]
  simp only [true_and, mem_Ici, ge_iff_le]

/-- **A criterion in terms of distances.** Let `u` be the pair of pants of a broken pair `b`, broken
at the end `q`, and `v` a representative of its trajectory. A set `s` of elements of the moduli
space belongs to the filter of `b` if, for some compact sets `C ⊆ S` and `D ⊆ ℝ × ℝ`, some `ε > 0`
and some `ρ`, it contains every element that is within `ε` of `u` on `C` and has, for some `σ ≥ ρ`,
its translate by `σ` along `q` within `ε` of `v` on `D`. The maps on `S` are read in extensions to
the plane. -/
theorem mem_pairOfPantsBreakingFilter_of_forall_dist_lt {b : ω.BrokenPairOfPantsSpace K J H Je B x}
    {u : ℝ × ℝ → V} (hu : ∀ z, b.2.2.1.val z = u z)
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) {C : Set (ℝ × ℝ)} (hCS : C ⊆ thricePuncturedSphereReal)
    (hC : IsCompact C) {D : Set (ℝ × ℝ)} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) {ρ : ℝ}
    {s : Set (ω.floerPairOfPantsSpace K J H B x)}
    (h : ∀ f : ω.floerPairOfPantsSpace K J H B x, ∀ w : ℝ × ℝ → V, (∀ z, f.val z = w z) →
      ∀ σ ≥ ρ, (∀ z ∈ C, dist (w z) (u z) < ε) →
        (∀ ζ ∈ D, dist (w (positiveEndChart b.1 (ζ + (σ, 0)))) (v.val ζ) < ε) → f ∈ s) :
    s ∈ pairOfPantsBreakingFilter b := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  choose w hfw _ _ using
    fun f : ω.floerPairOfPantsSpace K J H B x ↦ mem_floerPairOfPantsSpace.1 f.property
  -- Otherwise some elements outside `s` converge to `b`. Choose the shifts of their ends.
  by_contra hs
  have := notMem_iff_inf_principal_compl.1 hs
  obtain ⟨l, _, hl, hσ, hfv⟩ := Flow.exists_neBot_of_tendsto_passingFilter
    ((tendsto_comp_positiveEndLift_pairOfPantsBreakingFilter hv).mono_left
      (inf_le_left (b := 𝓟 sᶜ)))
  have hfu : Tendsto (fun p ↦ p.1.val) l (𝓝 b.2.2.1.val) :=
    (tendsto_comap.mono_left (inf_le_left.trans inf_le_left)).comp hl
  -- The extensions converge to `u` uniformly on `C`, and their ends to `v` on `D`.
  have hwu : TendstoLocallyUniformlyOn (fun p : ω.floerPairOfPantsSpace K J H B x × ℝ ↦ w p.1) u l
      thricePuncturedSphereReal :=
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.2
      (((ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hfu).congr fun p z ↦
        hfw p.1 z).congr_right hu)
  have hwv := tendstoLocallyUniformlyOn_univ.2
    ((tendsto_translationFlow_comp_positiveEndLift_iff (fun p ↦ hfw p.1) hσ).1 hfv)
  obtain ⟨p, hpC, hpD, hpσ, hps⟩ := ((hwu.eventually_forall_dist_lt hC hCS hε).and
    ((hwv.eventually_forall_dist_lt hD (subset_univ D) hε).and ((hσ.eventually_ge_atTop ρ).and
      (hl.eventually (mem_inf_of_right (mem_principal_self sᶜ)))))).exists
  exact hps (h p.1 (w p.1) (hfw p.1) p.2 hpσ hpC hpD)

/-- Elements of the moduli space which converge to the pair of pants `u` of a broken pair `b`, and
whose ends at `q` translated by `σ → ∞` converge to the trajectory of `b`, converge to `b`. -/
theorem tendsto_pairOfPantsBreakingFilter {b : ω.BrokenPairOfPantsSpace K J H Je B x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) {α : Type*} {l : Filter α}
    {f : α → ω.floerPairOfPantsSpace K J H B x} {σ : α → ℝ} (hσ : Tendsto σ l atTop)
    (hfu : Tendsto (fun k ↦ (f k).val) l (𝓝 b.2.2.1.val))
    (hfv : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ k)
      ((f k).val.comp (positiveEndLift b.1))) l (𝓝 v.val)) :
    Tendsto f l (pairOfPantsBreakingFilter b) := by
  rw [pairOfPantsBreakingFilter_eq hv]
  exact tendsto_inf.2 ⟨tendsto_comap_iff.2 hfu,
    tendsto_comap_iff.2 (Flow.tendsto_passingFilter hσ hfv)⟩

/-- Pairs of pants converging to a broken pair of pants converge, locally uniformly on `S`, to the
pair of pants of the broken pair. -/
theorem tendsto_val_pairOfPantsBreakingFilter (b : ω.BrokenPairOfPantsSpace K J H Je B x) :
    Tendsto Subtype.val (pairOfPantsBreakingFilter b) (𝓝 b.2.2.1.val) :=
  tendsto_comap.mono_left inf_le_left

/-- The filter of a broken pair of pants has a basis of open sets: it contains the interiors of its
members. -/
theorem interior_mem_pairOfPantsBreakingFilter {b : ω.BrokenPairOfPantsSpace K J H Je B x}
    {s : Set (ω.floerPairOfPantsSpace K J H B x)} (hs : s ∈ pairOfPantsBreakingFilter b) :
    interior s ∈ pairOfPantsBreakingFilter b :=
  Flow.interior_mem_comap_nhds_inf_comap_passingFilter continuous_subtypeVal
    ((ContinuousMap.continuous_precomp _).comp continuous_subtypeVal) hs

instance (b : ω.BrokenPairOfPantsSpace K J H Je B x) :
    (pairOfPantsBreakingFilter b).IsCountablyGenerated := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  exact Inf.isCountablyGenerated _ _

/-- **Broken pairs of pants are separated from pairs of pants.** Elements of the moduli space close
to a once-broken pair of pants are not close to an element of the moduli space, since the pair of
pants of the broken pair has another orbit at the end where it is broken. -/
theorem disjoint_pairOfPantsBreakingFilter_nhds (b : ω.BrokenPairOfPantsSpace K J H Je B x)
    (f : ω.floerPairOfPantsSpace K J H B x) : Disjoint (pairOfPantsBreakingFilter b) (𝓝 f) := by
  refine (tendsto_val_pairOfPantsBreakingFilter b).disjoint (disjoint_nhds_nhds.2 fun h ↦ ?_)
    (continuous_subtypeVal.tendsto f)
  exact update_ne_self_iff.2 b.2.1.property.2
    (ends_unique_of_mem_floerPairOfPantsSpace b.2.2.1.property (h ▸ f.property))

/-- The **compactified moduli space of Floer pairs of pants** in `B` with asymptotic orbits `x_r`:
the moduli space together with the once-broken pairs of pants, where the elements of the moduli
space close to a broken pair `b`, in the sense of
`TauCeti.SymplecticForm.pairOfPantsBreakingFilter`, form the punctured neighbourhoods of `b`. Only
pairs broken once are added. Compactness is proved for regular data and solutions of index one,
which break at most once; see
`TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsSpace`. -/
abbrev CompactifiedPairOfPantsSpace (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ)
    (Je : Puncture → ℝ → V → AlmostComplexStructure V) (B : Set V) (x : Puncture → ℝ → V) :
    Type _ :=
  AdjoinPoints (pairOfPantsBreakingFilter : ω.BrokenPairOfPantsSpace K J H Je B x → _)

end Defs

section Unique

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : Puncture → ℝ → V → ℝ} {T₀ E : ℝ}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {x : Puncture → ℝ → V}
  {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → ℂ → V → ℂ →L[ℝ] ℝ}
  {J : ι → ℝ × ℝ → V → AlmostComplexStructure V}
  (hB : IsCompact B)
  (hJt : ∀ k, ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J k z x))
  (hKs : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K k (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K k (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J k p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  {f : ι → C(thricePuncturedSphereReal, V)}
  (hf : ∀ k, f k ∈ ω.floerPairOfPantsSpace (K k) (J k) H B x)
  (hE : ∀ k, ∀ u : ℝ × ℝ → V, (∀ z, f k z = u z) →
    u ∈ ω.floerPairsOfPants (K k) (J k) H B E
      fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r))

include hB hJt hKs hKt hJ hf hE

/-- **The trajectory broken off at an end is unique up to translation.** Let `f_k` be Floer pairs of
pants with ends `x_r` and one energy bound, for data `(K_k, J_k)` which may depend on `k`, but far
out on the end `q` do not. Suppose that the ends of the `f_k` at `q`, translated by `σ_k → ∞` and by
`τ_k → ∞`, converge to connecting trajectories `v` and `v'` from the same orbit `y ≠ x_q` to `x_q`.
Then `v` and `v'` have the same class modulo translation. The assumptions on each `(K_k, J_k)` are
those of `TauCeti.SymplecticForm.t2Space_compactifiedPairOfPantsSpace`, in particular that `B` is
compact and `J_k` is tamed by `ω` on `B`, but the data need to be cylindrical far out on the end `q`
only. -/
theorem mk_eq_mk_of_tendsto_translationFlow_comp_positiveEndLift {q : Puncture}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hJeq : ∀ k, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J k (positiveEndChart q ζ) = Je q ζ.2) {y : ℝ → V}
    (hy : y ≠ x q) {σ τ : ι → ℝ} (hσ : Tendsto σ l atTop) (hτ : Tendsto τ l atTop)
    {v v' : ω.connectingTrajectorySpace (positiveEndHamiltonian H q) (Je q) B y (x q)}
    (hv : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ k)
      ((f k).comp (positiveEndLift q))) l (𝓝 v.val))
    (hv' : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (τ k)
      ((f k).comp (positiveEndLift q))) l (𝓝 v'.val)) :
    (Quotient.mk _ v : ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)) =
      Quotient.mk _ v' := by
  obtain ⟨k₀⟩ := l.nonempty_of_neBot
  choose w hfw _ hwx using fun k ↦ mem_floerPairOfPantsSpace.1 (hf k)
  have hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry (positiveEndHamiltonian H q)) :=
    contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
      (hKH k₀) hH (hKs k₀) (hKt k₀)
  have hHper := periodic_positiveEndHamiltonian hH
  have hJe := contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ k₀) (hJeq k₀)
  have hJet := forall_apply_of_forall_positiveEndChart_eq ω.Tames (hJt k₀) (hJeq k₀)
  have hends := (isConnectingTrajectory_val v).hasDerivAt_ends (hHs.of_le (by simp)) hHper
    hJe.continuous (periodic_of_forall_positiveEndChart_eq q (hJeq k₀)) hB hJet
  -- The ends of the `f_k` are half-cylinders with one energy bound.
  have hcyl (k : ι) := isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants (hKH k)
    hH (hJeq k) (hKs k) (hKt k) (hJ k) (hE k _ (hfw k)) (hwx k q)
  obtain ⟨e, he⟩ := exists_eq_comp_add_of_tendstoLocallyUniformly_comp_add hHs hHper hJe hB hJet
    (.of_forall hcyl) hσ hτ hends.1 hends.2 hy (isConnectingTrajectory_val v)
    (isConnectingTrajectory_val v') ((tendsto_translationFlow_comp_positiveEndLift_iff hfw hσ).1 hv)
    ((tendsto_translationFlow_comp_positiveEndLift_iff hfw hτ).1 hv')
  exact (ConnectingModuliSpace.mk_eq_mk_iff.2 ⟨e, fun z ↦ (he z).symm⟩).symm

variable (hKH : ∀ k q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hJeq : ∀ k r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J k (positiveEndChart r ζ) = Je r ζ.2)

include hKH hH hJeq

/-- **The limiting broken pair of pants is unique.** Let `f_k` be Floer pairs of pants with ends
`x_r` for data `(K_k, J_k)` which may depend on `k`, with the same data on the ends and with one
energy bound. Let each `(K_k, J_k)` satisfy the assumptions of
`TauCeti.SymplecticForm.t2Space_compactifiedPairOfPantsSpace`, with the same constant `T₀`: in
particular `B` is compact, the data are smooth on `S × V`, and `J_k` is tamed by `ω` on `B`. Let `b`
and `b'` be once-broken pairs of pants for the data `(K_0, J_0)`, and suppose that the `f_k`
converge to the pairs of pants of both, and that their ends pass near the trajectories of both at
large times. Then `b = b'`: the limit on `S` determines the pair of pants, and by its orbits the end
where it is broken and the intermediate orbit, and the trajectory broken off is determined up to
translation. -/
theorem BrokenPairOfPantsSpace.eq_of_tendsto {K₀ : ℂ → V → ℂ →L[ℝ] ℝ}
    {J₀ : ℝ × ℝ → V → AlmostComplexStructure V} {b b' : ω.BrokenPairOfPantsSpace K₀ J₀ H Je B x}
    (hb : Tendsto f l (𝓝 b.2.2.1.val)) (hb' : Tendsto f l (𝓝 b'.2.2.1.val))
    (hv : Tendsto (fun k ↦ (f k).comp (positiveEndLift b.1)) l
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop b.2.2.2.out.val))
    (hv' : Tendsto (fun k ↦ (f k).comp (positiveEndLift b'.1)) l
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop b'.2.2.2.out.val)) : b = b' := by
  obtain ⟨q, ⟨y, hy, hyq⟩, u, m⟩ := b
  obtain ⟨q', ⟨y', hy', hyq'⟩, u', m'⟩ := b'
  -- The limits on `S` agree, and with them their ends.
  have huu' : u.val = u'.val := tendsto_nhds_unique hb hb'
  have hends := ends_unique_of_mem_floerPairOfPantsSpace u.property (huu' ▸ u'.property)
  obtain ⟨rfl, rfl⟩ := (update_eq_update_iff.1 hends).resolve_right fun h ↦ hyq h.1
  obtain rfl : u = u' := Subtype.ext huu'
  -- The two trajectories are limits of translates of the same maps.
  obtain ⟨l', _, -, hσ, hτ, hσv, hτv⟩ :=
    Flow.exists_neBot_of_tendsto_passingFilter_of_tendsto_passingFilter hv hv'
  have hmm' := mk_eq_mk_of_tendsto_translationFlow_comp_positiveEndLift hB (fun _ ↦ hJt _)
    (fun _ ↦ hKs _) (fun _ ↦ hKt _) (fun _ ↦ hJ _) (fun _ ↦ hf _) (fun _ ↦ hE _)
    (fun _ ↦ hKH _ _) (hH _) (fun _ ↦ hJeq _ _) hyq hσ hτ hσv hτv
  obtain rfl : m = m' := (Quotient.out_eq m).symm.trans (hmm'.trans (Quotient.out_eq m'))
  rfl

end Unique

section Hausdorff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V} {x : Puncture → ℝ → V}
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)

include hKH hH hB hJt hKs hKt hJ hJeq

/-- **Different broken pairs of pants are separated.** Under the assumptions of
`TauCeti.SymplecticForm.t2Space_compactifiedPairOfPantsSpace`, in particular with `B` compact and
`J` tamed by `ω` on `B`, no elements of the moduli space are close to two different once-broken
pairs of pants. -/
theorem disjoint_pairOfPantsBreakingFilter {b b' : ω.BrokenPairOfPantsSpace K J H Je B x}
    (hbb' : b ≠ b') : Disjoint (pairOfPantsBreakingFilter b) (pairOfPantsBreakingFilter b') := by
  by_contra hcon
  have := neBot_iff.2 (disjoint_iff.not.1 hcon)
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsSpace hKH hH hB
    hJt (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp)) x
  exact hbb' (BrokenPairOfPantsSpace.eq_of_tendsto
    (l := pairOfPantsBreakingFilter b ⊓ pairOfPantsBreakingFilter b') (f := Subtype.val)
    hB (fun _ ↦ hJt) (fun _ ↦ hKs) (fun _ ↦ hKt) (fun _ ↦ hJ) Subtype.property
    (fun f ↦ hE _ f.property) (fun _ ↦ hKH) hH (fun _ ↦ hJeq)
    ((tendsto_val_pairOfPantsBreakingFilter b).mono_left inf_le_left)
    ((tendsto_val_pairOfPantsBreakingFilter b').mono_left inf_le_right)
    ((tendsto_comp_positiveEndLift_pairOfPantsBreakingFilter (Quotient.out_eq _)).mono_left
      inf_le_left)
    ((tendsto_comp_positiveEndLift_pairOfPantsBreakingFilter (Quotient.out_eq _)).mono_left
      inf_le_right))

/-- **The compactified moduli space is Hausdorff.** Let `K` be equal to `H_q(t) dt` beyond `T₀` on
every end `q`, for `1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be smooth
on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the structures `J(z, x)`, read in the
positive end chart of every end `r`, are `J_r(t, x)`, and that they are tamed by `ω` for `x` in the
compact set `B`. Then the space of Floer pairs of pants and once-broken Floer pairs of pants in `B`
with asymptotic orbits `x_r` is Hausdorff. No nondegeneracy or regularity is needed. -/
theorem t2Space_compactifiedPairOfPantsSpace :
    T2Space (ω.CompactifiedPairOfPantsSpace K J H Je B x) :=
  AdjoinPoints.t2Space (fun _ _ ↦ interior_mem_pairOfPantsBreakingFilter)
    (fun _ _ ↦ disjoint_pairOfPantsBreakingFilter hKH hH hB hJt hKs hKt hJ hJeq)
    disjoint_pairOfPantsBreakingFilter_nhds

end Hausdorff

section Finite

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : Puncture → ℝ → V → ℝ}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **Finiteness of broken configurations.** Let `N q y` be sets of configurations, for an end `q`
and an orbit `y` there, such as pairs of pants with the orbit `y` at the end `q`. Suppose that the
orbits in the compact set `B` are nondegenerate, and that `N q y` and the set of connecting
trajectories modulo translation from `y ≠ x_q` to `x_q` are finite as soon as neither is empty. Then
there are finitely many pairs of a member of some `N q y` and a connecting trajectory modulo
translation from `y ≠ x_q` to `x_q`. -/
theorem finite_sigma_prod_connectingModuliSpace {x : Puncture → ℝ → V} (hB : IsCompact B)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {N : Puncture → (ℝ → V) → Type*}
    (hN : ∀ q, ∀ y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B, y ≠ x q → N q y →
      ω.connectingTrajectorySpace (positiveEndHamiltonian H q) (Je q) B y (x q) →
      Finite (N q y) ∧
        Finite (ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q))) :
    Finite (Σ (q : Puncture)
      (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧ y ≠ x q}),
      N q y × ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)) := by
  have horb (q : Puncture) :
      Finite {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧ y ≠ x q} :=
    ((ω.finite_periodicOrbitsIn (hL q) hB (hnd q)).subset (sep_subset _ (· ≠ x q))).to_subtype
  have hmem (q : Puncture)
      (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧ y ≠ x q}) :
      Finite (N q y × ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)) := by
    rcases isEmpty_or_nonempty
      (N q y × ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)) with _ | ⟨⟨p⟩⟩
    · infer_instance
    obtain ⟨_, _⟩ := hN q y y.property.1 y.property.2 p.1 p.2.out
    infer_instance
  infer_instance

end Finite

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- Replacing the orbit at one end changes the sum of the Conley–Zehnder indices by the difference
of the indices there. -/
private theorem sum_orbitConleyZehnderIndex_update_add (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r)))
    {x : Puncture → ℝ → F} {q : Puncture} {y : ℝ → F} (hx : ∀ r, Continuous (x r))
    (hy : Continuous y) :
    ∑ r, ω.orbitConleyZehnderIndex (hH r)
        ((forall_update_iff x (a := q) fun _ z ↦ Continuous z).2 ⟨hy, fun r _ ↦ hx r⟩ r) +
        ω.orbitConleyZehnderIndex (hH q) (hx q) =
      ∑ r, ω.orbitConleyZehnderIndex (hH r) (hx r) + ω.orbitConleyZehnderIndex (hH q) hy := by
  rw [← Finset.sum_update_add_apply_of_mem (Finset.mem_univ q)
    fun r ↦ ω.orbitConleyZehnderIndex (hH r) (hx r)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ ?_)
  obtain rfl | hr := eq_or_ne r q
  · simp only [update_self]
  · simp only [update_of_ne hr]

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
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
  {x : Puncture → ℝ → F}
  (hx : ∀ r t, HasDerivAt (x r)
    (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hx

/-- **The indices of the members of a broken pair of pants in a family.** Let the data satisfy the
assumptions of `TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsSpace` other than
regularity and the condition on the indices: in particular `B` is compact and its orbits are
nondegenerate, `J` is compatible with `ω = Im ⟪·, ·⟫`, and the suspended Hamiltonian vector fields
of the end Hamiltonians are globally Lipschitz. Let `b` be a once-broken pair of pants, with the
intermediate orbit `y` at the end `q`, and let the linearized operator of a connecting trajectory
`v` in `B` from `y` to `x_q`, such as a representative of its class of trajectories, be surjective.
Let `∑ r, CZ(x_r) + d = dim_ℂ F + 1`, and suppose that the indices of the ends of the pair of pants
of `b` have a sum of at least `dim_ℂ F - d`. This is so if `b` belongs to a family of data over a
`d`-dimensional space of parameters and its pair of pants is regular in the family. Then
`CZ(y) + 1 = CZ(x_q)`, so that the trajectory has index one, and the indices of the ends of the pair
of pants have the sum `dim_ℂ F - d`, so that it is rigid in the family. -/
theorem BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_add_eq {d : ℕ}
    (hindex : ∑ r, ω.orbitConleyZehnderIndex
        ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
          (hKH r) (hH r) hKs hKt).of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) + d = Module.finrank ℂ F + 1)
    (b : ω.BrokenPairOfPantsSpace K J H Je B x)
    (hle : (Module.finrank ℂ F : ℝ) ≤ ∑ r, ω.orbitConleyZehnderIndex
            ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
              (hKH r) (hH r) hKs hKt).of_le (by simp))
            ((forall_update_iff x (a := b.1) fun _ z ↦ Continuous z).2
              ⟨periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩, fun r _ ↦
                continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt⟩ r) + d)
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hregv : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je b.1 w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H b.1 w.2) v.val)) :
    ω.orbitConleyZehnderIndex
          ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
            (hKH b.1) (hH b.1) hKs hKt).of_le (by simp))
          (periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩) + 1 =
        ω.orbitConleyZehnderIndex
          ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
            (hKH b.1) (hH b.1) hKs hKt).of_le (by simp))
          (continuous_iff_continuousAt.2 fun t ↦ (hx b.1 t).continuousAt) ∧
      ∑ r, ω.orbitConleyZehnderIndex
          ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
            (hKH r) (hH r) hKs hKt).of_le (by simp))
          ((forall_update_iff x (a := b.1) fun _ z ↦ Continuous z).2
            ⟨periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩, fun r _ ↦
              continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt⟩ r) + d =
        Module.finrank ℂ F := by
  obtain ⟨q, ⟨y, hyB, hyq⟩, f, m⟩ := b
  have hv := isConnectingTrajectory_val v
  have hy' := (mem_periodicOrbitsIn.1 hyB).2.1
  -- The index increases along the trajectory by at least one.
  have hHe : ContDiff ℝ 3 (uncurry (positiveEndHamiltonian H q)) :=
    (contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
      (hKH q) (hH q) hKs hKt).of_le (by simp)
  have hv₁ := hv.orbitConleyZehnderIndex_add_one_le (hv.exists_apply_ne_apply_zero hyq) hω hHe
    (periodic_positiveEndHamiltonian (hH q))
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ.of_le (by simp)) (hJeq q))
    (periodic_of_forall_positiveEndChart_eq q (hJeq q))
    (fun t x ↦ forall_apply_of_forall_positiveEndChart_eq (B := univ) ω.Compatible
      (fun z hz x _ ↦ hJc z hz x) (hJeq q) t x (mem_univ x)) (hL q) hy'
    (hnd q y hv.left_periodic hy' (hv.left_mem hB.isClosed)) (hx q)
    (hnd q _ hv.right_periodic (hx q) (hv.right_mem hB.isClosed)) hregv
  have hsum := sum_orbitConleyZehnderIndex_update_add (ω := ω) (q := q)
    (fun r ↦ (contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
      (hKH r) (hH r) hKs hKt).of_le (by simp))
    (fun r ↦ continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt)
    (periodicOrbitsIn.continuous ⟨y, hyB⟩)
  exact ⟨by linarith [hle], by linarith [hle]⟩

/-- **The indices of the members of a broken pair of pants.** Let the data satisfy the assumptions
of `TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsSpace` other than regularity, in
particular with `B` compact and its orbits nondegenerate. Let `b` be a once-broken pair of pants,
with the intermediate orbit `y` at the end `q`, whose two members are regular: the linearized
operators of its pair of pants `u` and of a connecting trajectory `v` in `B` from `y` to `x_q`, such
as a representative of its class of trajectories, are surjective. Let `∑ r, CZ(x_r) = dim_ℂ F + 1`,
so that the Floer pairs of pants with asymptotic orbits `x_r` have index one. Then
`CZ(y) + 1 = CZ(x_q)`, so that the trajectory has index one, and the indices of the ends of `u` have
the sum `dim_ℂ F`, so that `u` is rigid. -/
theorem BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_eq
    (hindex : ∑ r, ω.orbitConleyZehnderIndex
        ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
          (hKH r) (hH r) hKs hKt).of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F + 1)
    (b : ω.BrokenPairOfPantsSpace K J H Je B x) {u : ℝ × ℝ → F} (hu : ∀ z, b.2.2.1.val z = u z)
    (hregu : Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hregv : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je b.1 w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H b.1 w.2) v.val)) :
    ω.orbitConleyZehnderIndex
          ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
            (hKH b.1) (hH b.1) hKs hKt).of_le (by simp))
          (periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩) + 1 =
        ω.orbitConleyZehnderIndex
          ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
            (hKH b.1) (hH b.1) hKs hKt).of_le (by simp))
          (continuous_iff_continuousAt.2 fun t ↦ (hx b.1 t).continuousAt) ∧
      ∑ r, ω.orbitConleyZehnderIndex
          ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
            (hKH r) (hH r) hKs hKt).of_le (by simp))
          ((forall_update_iff x (a := b.1) fun _ z ↦ Continuous z).2
            ⟨periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩, fun r _ ↦
              continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt⟩ r) =
        Module.finrank ℂ F := by
  have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) :=
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt).of_le (by simp)
  -- The pair of pants is regular, so its index is nonnegative.
  obtain ⟨⟨E, hw⟩, hwy⟩ := (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq hu).1 b.2.2.1.property
  have hi := (isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω
    hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hw (y := update x b.1 b.2.1)
    (ω.hasDerivAt_update_hamiltonianVectorField (fun r _ ↦ hx r)
      (mem_periodicOrbitsIn.1 b.2.1.property.1).2.1) hwy).2
  rw [ContinuousLinearMap.index_of_surjective _ hregu, Int.cast_natCast] at hi
  have hi₀ := hi ▸ Nat.cast_nonneg (α := ℝ) _
  simpa only [Nat.cast_zero, add_zero] using
    BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_add_eq hω hKH hH hB hJeq hL
      hnd hKs hKt hJ hJc hx (d := 0) (by rw [Nat.cast_zero, add_zero, hindex]) b
      (by rw [Nat.cast_zero, add_zero]; exact sub_nonneg.1 hi₀) hregv

/-- **Finiteness of the trajectories at an end.** Let the data satisfy the assumptions of
`TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsSpace` other than regularity and the
condition on the indices: in particular `B` is compact and its orbits are nondegenerate, `J` is
compatible with `ω = Im ⟪·, ·⟫`, and the suspended Hamiltonian vector fields of the end Hamiltonians
are globally Lipschitz. Let the linearized operator of every nonstationary connecting trajectory in
`B` for the data `(H'_q, J_q)` on the end `q` be surjective, and let `y` be a `1`-periodic orbit of
`H'_q` with `CZ(y) + 1 = CZ(x_q)`. Then there are finitely many connecting trajectories in `B` from
`y` to `x_q` modulo translation. -/
theorem finite_connectingModuliSpace_positiveEndHamiltonian {q : Puncture}
    (hregEnd : ∀ y₀ y₁ v,
      ω.IsConnectingTrajectory (positiveEndHamiltonian H q) (Je q) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je q w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) v))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hindex : ω.orbitConleyZehnderIndex
          ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
            (hKH q) (hH q) hKs hKt).of_le (by simp))
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 =
        ω.orbitConleyZehnderIndex
          ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
            (hKH q) (hH q) hKs hKt).of_le (by simp))
          (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt)) :
    Finite (ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)) :=
  finite_connectingModuliSpace_of_orbitConleyZehnderIndex_eq hω
    (contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
      (hKH q) (hH q) hKs hKt)
    (periodic_positiveEndHamiltonian (hH q))
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ (hJeq q))
    (periodic_of_forall_positiveEndChart_eq q (hJeq q)) hB
    (fun t x ↦ forall_apply_of_forall_positiveEndChart_eq (B := univ) ω.Compatible
      (fun z hz x _ ↦ hJc z hz x) (hJeq q) t x (mem_univ x)) (hL q) (hnd q) hregEnd hy (hx q)
    hindex.symm

variable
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

include hreg hregEnd

/-- **Finiteness of the once-broken pairs of pants.** Under the standing assumptions of
`TauCeti.SymplecticForm.compactSpace_compactifiedPairOfPantsSpace`, in particular with `B` compact,
its orbits nondegenerate and the data regular, let `∑ r, CZ(x_r) = dim_ℂ F + 1`. Then there are
finitely many once-broken Floer pairs of pants in `B` with asymptotic orbits `x_r`: there are
finitely many intermediate orbits, and for each of them both members of the pair are rigid. -/
theorem finite_brokenPairOfPantsSpace
    (hindex : ∑ r, ω.orbitConleyZehnderIndex
        ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
          (hKH r) (hH r) hKs hKt).of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F + 1) :
    Finite (ω.BrokenPairOfPantsSpace K J H Je B x) := by
  refine finite_sigma_prod_connectingModuliSpace
    (N := fun q y ↦ ω.floerPairOfPantsSpace K J H B (update x q y)) hB hL hnd
    fun q y hyB hyq f v ↦ ?_
  have hy := (mem_periodicOrbitsIn.1 hyB).2.1
  obtain ⟨u, hu, ⟨E, huE⟩, -⟩ := mem_floerPairOfPantsSpace.1 f.property
  have hvt := isConnectingTrajectory_val v
  obtain ⟨h₁, h₂⟩ := BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_eq hω
    hKH hH hB hJeq hL hnd hKs hKt hJ hJc hx hindex ⟨q, ⟨y, hyB, hyq⟩, f, Quotient.mk _ v⟩ hu
    (hreg _ _ u huE) (hregEnd q _ _ _ hvt (hvt.exists_apply_ne_apply_zero hyq))
  refine ⟨finite_floerPairOfPantsSpace_of_sum_orbitConleyZehnderIndex_eq hω hKH hH hB hJeq hL hnd
    hKs hKt hJ hJc hreg hregEnd (ω.hasDerivAt_update_hamiltonianVectorField (fun r _ ↦ hx r) hy) h₂,
    finite_connectingModuliSpace_positiveEndHamiltonian hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hx
      (hregEnd q) hy h₁⟩

/-- **The compactified moduli space of index one is compact.** Let `F` be a complex inner product
space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H_q(t) dt` beyond `T₀` on each
end `q`, for `1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be smooth on
`S × F`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` compatible with `ω`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart of every end `r` are `J_r(t, x)`, that the
suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, and that every `1`-periodic orbit in
the compact set `B` of every `H'_r` is nondegenerate. Suppose that the data are regular: the
linearized operator on `W^{1,2}` of every Floer pair of pants in `B` is surjective (`hreg`), and so
is that of every nonstationary connecting trajectory in `B` for `(H'_r, J_r)`, for every end `r`
(`hregEnd`).

Let `x_r` be orbits of the `H'_r` with `∑ r, CZ(x_r) = dim_ℂ F + 1`. Then the space of Floer pairs
of pants and once-broken Floer pairs of pants in `B` with asymptotic orbits `x_r` is compact. -/
theorem compactSpace_compactifiedPairOfPantsSpace
    (hindex : ∑ r, ω.orbitConleyZehnderIndex
        ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
          (hKH r) (hH r) hKs hKt).of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F + 1) :
    CompactSpace (ω.CompactifiedPairOfPantsSpace K J H Je B x) := by
  have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) :=
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt).of_le (by simp)
  have := finite_brokenPairOfPantsSpace hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hx hreg hregEnd
    hindex
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsSpace hKH hH hB
    (fun z hz x _ ↦ (hJc z hz x).tames) (hKs.of_le (by simp)) (hKt.of_le (by simp))
    (hJ.of_le (by simp)) x
  refine AdjoinPoints.compactSpace_of_exists_subseq fun f ↦ ?_
  choose w hfw _ hwx using fun n ↦ mem_floerPairOfPantsSpace.1 (f n).property
  obtain ⟨φ, v, hφ, hconv, -, h⟩ := exists_subseq_tendsto_floerPairsOfPants_or_broken hω hKH hH hHs
    hB hJeq hL hnd hKs hKt hJ hJc (hreg E) hregEnd hx hindex
    (fun n ↦ hE _ (f n).property _ (hfw n)) hwx
  obtain ⟨g, hgv, hfg⟩ :=
    ContinuousMap.exists_tendsto_of_tendstoLocallyUniformlyOn (fun n ↦ hfw (φ n)) hconv
  refine ⟨φ, hφ, ?_⟩
  rcases h with ⟨hv, hvx⟩ | ⟨q, y, hy, c, σ, hCZ, hv, hvy, -, hc, -, -, hσ, hconvσ, -⟩
  · -- The limit is a pair of pants with the same ends.
    exact .inl ⟨⟨g, mem_floerPairOfPantsSpace.2 ⟨v, hgv, ⟨E, hv⟩, hvx⟩⟩, tendsto_subtype_rng.2 hfg⟩
  · -- Otherwise the subsequence converges to a broken pair of pants.
    have hyq : y ≠ x q := by
      rintro rfl
      linarith
    let b : ω.BrokenPairOfPantsSpace K J H Je B x :=
      ⟨q, ⟨y, mem_periodicOrbitsIn.2 ⟨hc.left_periodic, hy, hc.left_mem hB.isClosed⟩, hyq⟩,
        ⟨g, mem_floerPairOfPantsSpace.2 ⟨v, hgv, ⟨E, hv⟩, hvy⟩⟩,
        Quotient.mk _ ⟨⟨c, hc.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hc⟩⟩
    exact .inr ⟨b, tendsto_pairOfPantsBreakingFilter (b := b) rfl hσ hfg
      ((tendsto_translationFlow_comp_positiveEndLift_iff (fun n ↦ hfw (φ n)) hσ).2 hconvσ)⟩

end Index

end TauCeti.SymplecticForm
