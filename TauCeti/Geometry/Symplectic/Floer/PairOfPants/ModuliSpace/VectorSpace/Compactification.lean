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
import Mathlib.Topology.Compactness.CountablyCompact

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
  its class, since translating `v` by `e` amounts to adding `e` to `σ`
  (`TauCeti.SymplecticForm.mem_pairOfPantsBreakingFilter_iff`).
* `TauCeti.SymplecticForm.CompactifiedPairOfPantsSpace` is the moduli space with a point adjoined
  for each once-broken pair of pants `b`, to which `pairOfPantsBreakingFilter b` converges. The
  moduli space is an open subspace (`TauCeti.AdjoinPoints.isOpenEmbedding_of`).
* **Hausdorff.** Let the perturbation and `J(z, x)` be smooth on `S × V`, with `J(z, x)` tamed by
  `ω` for `x ∈ B`. Then the compactified moduli space is Hausdorff
  (`TauCeti.SymplecticForm.t2Space_compactifiedPairOfPantsSpace`). The limit `u` on `S` is unique,
  its asymptotic orbits determine the end `q` and the orbit `y`, and `v` is unique up to translation
  by the monotonicity of the action along the end.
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
`TauCeti.SymplecticForm.CompactifiedModuliSpace`.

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
private theorem pairOfPantsBreakingFilter_eq {b : ω.BrokenPairOfPantsSpace K J H Je B x}
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) :
    pairOfPantsBreakingFilter b =
      comap Subtype.val (𝓝 b.2.2.1.val) ⊓ comap (fun f ↦ f.val.comp (positiveEndLift b.1))
        ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop v.val) := by
  obtain ⟨e, he⟩ := ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.1
    ((Quotient.out_eq b.2.2.2).trans hv.symm)
  rw [pairOfPantsBreakingFilter, ← he,
    Flow.passingFilter_apply fun e ↦ tendsto_atTop_add_const_left _ e tendsto_id]

/-- Along the filter of a broken pair of pants, the ends at `q` converge to the filter of the maps
passing near any representative of the trajectory. -/
private theorem tendsto_comp_positiveEndLift_pairOfPantsBreakingFilter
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
      ∀ f : ω.floerPairOfPantsSpace K J H B x, ∀ σ ≥ ρ, f.val ∈ U →
        translationFlow ((1, 0) : ℝ × ℝ) σ (f.val.comp (positiveEndLift b.1)) ∈ W → f ∈ s := by
  rw [pairOfPantsBreakingFilter_eq hv, mem_inf_iff_superset]
  constructor
  · rintro ⟨_, ⟨U, hU, hU'⟩, _, ⟨A, hA, hA'⟩, h⟩
    obtain ⟨W, hW, T, hT, hWT⟩ := Flow.mem_passingFilter_iff.1 hA
    obtain ⟨ρ, hρ⟩ := mem_atTop_sets.1 hT
    exact ⟨U, hU, W, hW, ρ, fun f σ hσ hfU hfW ↦ h ⟨hU' hfU, hA' (hWT _ σ (hρ σ hσ) hfW)⟩⟩
  · rintro ⟨U, hU, W, hW, ρ, h⟩
    have hA : {g | ∃ σ ≥ ρ, translationFlow ((1, 0) : ℝ × ℝ) σ g ∈ W} ∈
        (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop v.val :=
      Flow.mem_passingFilter_iff.2 ⟨W, hW, Ici ρ, Ici_mem_atTop ρ, fun g σ hσ hg ↦ ⟨σ, hσ, hg⟩⟩
    exact ⟨_, preimage_mem_comap hU, _, preimage_mem_comap hA,
      fun f ⟨hfU, σ, hσ, hfW⟩ ↦ h f σ hσ hfU hfW⟩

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
  have hwC := Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact
    isOpen_thricePuncturedSphereReal).1 hwu C hCS hC) ε hε
  have hwD := Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1
    ((tendsto_translationFlow_comp_positiveEndLift_iff (fun p ↦ hfw p.1) hσ).1 hfv) D hD) ε hε
  obtain ⟨p, hpC, hpD, hpσ, hps⟩ := (hwC.and (hwD.and ((hσ.eventually_ge_atTop ρ).and
    (hl.eventually (mem_inf_of_right (mem_principal_self sᶜ)))))).exists
  exact hps (h p.1 (w p.1) (hfw p.1) p.2 hpσ (fun z hz ↦ dist_comm (u z) _ ▸ hpC z hz)
    fun ζ hζ ↦ dist_comm (v.val ζ) _ ▸ hpD ζ hζ)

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
    interior s ∈ pairOfPantsBreakingFilter b := by
  obtain ⟨_, ⟨U, hU, hU'⟩, _, ⟨A, hA, hA'⟩, h⟩ := mem_inf_iff_superset.1 hs
  have hc : Continuous fun f : ω.floerPairOfPantsSpace K J H B x ↦
      f.val.comp (positiveEndLift b.1) :=
    (ContinuousMap.continuous_precomp _).comp continuous_subtypeVal
  exact mem_of_superset (inter_mem_inf (preimage_mem_comap (interior_mem_nhds.2 hU))
    (preimage_mem_comap (Flow.interior_mem_passingFilter hA)))
    (interior_maximal (fun f hf ↦ h ⟨hU' (interior_subset (s := U) hf.1),
        hA' (interior_subset (s := A) hf.2)⟩)
      ((isOpen_interior.preimage continuous_subtypeVal).inter (isOpen_interior.preimage hc)))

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

include hKH hH hB hJt hKs hKt hJ

/-- **The trajectory broken off at an end is unique up to translation.** Let elements `f_k` of the
moduli space of Floer pairs of pants with ends `x_r` be such that their ends at `q`, translated by
`σ_k → ∞` and by `τ_k → ∞`, converge to connecting trajectories `v` and `v'` from the same orbit
`y ≠ x_q` to `x_q`. Then `v` and `v'` have the same class modulo translation. The almost complex
structures need to be cylindrical far out on the end `q` only. -/
theorem mk_eq_mk_of_tendsto_translationFlow_comp_positiveEndLift {q : Puncture}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2) {y : ℝ → V}
    (hy : y ≠ x q) {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ω.floerPairOfPantsSpace K J H B x} {σ τ : ι → ℝ} (hσ : Tendsto σ l atTop)
    (hτ : Tendsto τ l atTop)
    {v v' : ω.connectingTrajectorySpace (positiveEndHamiltonian H q) (Je q) B y (x q)}
    (hv : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ k)
      ((f k).val.comp (positiveEndLift q))) l (𝓝 v.val))
    (hv' : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (τ k)
      ((f k).val.comp (positiveEndLift q))) l (𝓝 v'.val)) :
    (Quotient.mk _ v : ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)) =
      Quotient.mk _ v' := by
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsSpace hKH hH hB
    hJt (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp)) x
  choose w hfw _ hwx using fun k ↦ mem_floerPairOfPantsSpace.1 (f k).property
  have hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry (positiveEndHamiltonian H q)) :=
    contDiff_uncurry_positiveEndHamiltonian
      (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt)
  have hHper := periodic_positiveEndHamiltonian (hH q)
  have hJe := contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ hJeq
  have hJet := forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt hJeq
  have hends := (isConnectingTrajectory_val v).hasDerivAt_ends (hHs.of_le (by simp)) hHper
    hJe.continuous (periodic_of_forall_positiveEndChart_eq q hJeq) hB hJet
  -- The ends of the `f_k` are half-cylinders with one energy bound.
  have hcyl (k : ι) := isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants (hKH q)
    (hH q) hJeq hKs hKt hJ (hE _ (f k).property _ (hfw k)) (hwx k q)
  obtain ⟨e, he⟩ := exists_eq_comp_add_of_tendstoLocallyUniformly_comp_add hHs hHper hJe hB hJet
    (.of_forall hcyl) hσ hτ hends.1 hends.2 hy (isConnectingTrajectory_val v)
    (isConnectingTrajectory_val v') ((tendsto_translationFlow_comp_positiveEndLift_iff hfw hσ).1 hv)
    ((tendsto_translationFlow_comp_positiveEndLift_iff hfw hτ).1 hv')
  exact (ConnectingModuliSpace.mk_eq_mk_iff.2 ⟨e, fun z ↦ (he z).symm⟩).symm

variable (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)

include hJeq

/-- **Different broken pairs of pants are separated.** No elements of the moduli space are close to
two different once-broken pairs of pants. The limit on `S` determines the pair of pants, and by its
orbits the end where it is broken and the intermediate orbit; the trajectory broken off is
determined up to translation. -/
theorem disjoint_pairOfPantsBreakingFilter {b b' : ω.BrokenPairOfPantsSpace K J H Je B x}
    (hbb' : b ≠ b') : Disjoint (pairOfPantsBreakingFilter b) (pairOfPantsBreakingFilter b') := by
  by_contra hcon
  obtain ⟨q, ⟨y, hy, hyq⟩, u, m⟩ := b
  obtain ⟨q', ⟨y', hy', hyq'⟩, u', m'⟩ := b'
  obtain ⟨v, rfl⟩ := Quotient.exists_rep m
  obtain ⟨v', rfl⟩ := Quotient.exists_rep m'
  -- Some elements of the moduli space converge to both. So the limits on `S` agree, and with them
  -- the ends of the limits.
  have := neBot_iff.2 (disjoint_iff.not.1 hcon)
  have huu' : u.val = u'.val := tendsto_nhds_unique
    ((tendsto_val_pairOfPantsBreakingFilter ⟨q, ⟨y, hy, hyq⟩, u, Quotient.mk _ v⟩).mono_left
      inf_le_left)
    ((tendsto_val_pairOfPantsBreakingFilter ⟨q', ⟨y', hy', hyq'⟩, u', Quotient.mk _ v'⟩).mono_left
      inf_le_right)
  have hends := ends_unique_of_mem_floerPairOfPantsSpace u.property (huu' ▸ u'.property)
  obtain ⟨rfl, rfl⟩ := (update_eq_update_iff.1 hends).resolve_right fun h ↦ hyq h.1
  obtain rfl : u = u' := Subtype.ext huu'
  -- The two trajectories are limits of translates of the same maps.
  obtain ⟨l₁, _, hl₁, hσ, hv⟩ := Flow.exists_neBot_of_tendsto_passingFilter
    ((tendsto_comp_positiveEndLift_pairOfPantsBreakingFilter
      (b := ⟨q, ⟨y, hy, hyq⟩, u, Quotient.mk _ v⟩) rfl).mono_left
        (inf_le_left (b := pairOfPantsBreakingFilter ⟨q, ⟨y, hy', hyq'⟩, u, Quotient.mk _ v'⟩)))
  obtain ⟨l₂, _, hl₂, hτ, hv'⟩ := Flow.exists_neBot_of_tendsto_passingFilter
    (((tendsto_comp_positiveEndLift_pairOfPantsBreakingFilter
      (b := ⟨q, ⟨y, hy', hyq'⟩, u, Quotient.mk _ v'⟩) rfl).mono_left inf_le_right).comp hl₁)
  have hvv' := mk_eq_mk_of_tendsto_translationFlow_comp_positiveEndLift hKH hH hB hJt hKs hKt hJ
    (hJeq q) hyq (hσ.comp hl₂) hτ (hv.comp hl₂) hv'
  exact hbb' (by rw [hvv'])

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
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
  {x : Puncture → ℝ → F}
  (hx : ∀ r t, HasDerivAt (x r)
    (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hx

/-- **The indices of the members of a broken pair of pants.** Let `b` be a once-broken pair of
pants, with the intermediate orbit `y` at the end `q`, whose two members are regular: the linearized
operators of its pair of pants `u` and of a connecting trajectory `v` in `B` from `y` to `x_q`, such
as a representative of its class of trajectories, are surjective. Let
`∑ r, CZ(x_r) = dim_ℂ F + 1`, so that the Floer pairs of pants with asymptotic orbits `x_r` have
index one. Then `CZ(y) + 1 = CZ(x_q)`, so that the trajectory has index one, and the indices of the
ends of `u` have the sum `dim_ℂ F`, so that `u` is rigid. -/
theorem BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_eq
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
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
    ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs b.1))
          (periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩) + 1 =
        ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs b.1))
          (continuous_iff_continuousAt.2 fun t ↦ (hx b.1 t).continuousAt) ∧
      ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          ((forall_update_iff x (a := b.1) fun _ z ↦ Continuous z).2
            ⟨periodicOrbitsIn.continuous ⟨b.2.1, b.2.1.property.1⟩, fun r _ ↦
              continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt⟩ r) =
        Module.finrank ℂ F := by
  obtain ⟨q, ⟨y, hyB, hyq⟩, f, m⟩ := b
  have hv := isConnectingTrajectory_val v
  have hy' := (mem_periodicOrbitsIn.1 hyB).2.1
  -- The pair of pants is regular, so its index is nonnegative.
  obtain ⟨⟨E, hw⟩, hwy⟩ := (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq hu).1 f.property
  have hi := (isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω
    hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hw (y := update x q y)
    (ω.hasDerivAt_update_positiveEndHamiltonian (fun r _ ↦ hx r) hy') hwy).2
  rw [ContinuousLinearMap.index_of_surjective _ hregu, Int.cast_natCast] at hi
  have hi₀ := hi ▸ Nat.cast_nonneg (α := ℝ) _
  -- The index increases along the trajectory by at least one.
  have hHe : ContDiff ℝ 3 (uncurry (positiveEndHamiltonian H q)) :=
    contDiff_uncurry_positiveEndHamiltonian (contDiff_uncurry_of_forall_eq_smul_endAngularForm
      (hKH q) (hH q) (hKs.of_le (by simp)) (hKt.of_le (by simp)))
  have hv₁ := hv.orbitConleyZehnderIndex_add_one_le (hv.exists_apply_ne_apply_zero hyq) hω hHe
    (periodic_positiveEndHamiltonian (hH q))
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ.of_le (by simp)) (hJeq q))
    (periodic_of_forall_positiveEndChart_eq q (hJeq q))
    (fun t x ↦ forall_apply_of_forall_positiveEndChart_eq (B := univ) ω.Compatible
      (fun z hz x _ ↦ hJc z hz x) (hJeq q) t x (mem_univ x)) (hL q) hy'
    (hnd q y hv.left_periodic hy' (hv.left_mem hB.isClosed)) (hx q)
    (hnd q _ hv.right_periodic (hx q) (hv.right_mem hB.isClosed)) hregv
  have hsum := sum_orbitConleyZehnderIndex_update_add (ω := ω) (q := q)
    (fun r ↦ contDiff_uncurry_positiveEndHamiltonian (hHs r))
    (fun r ↦ continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt)
    (periodicOrbitsIn.continuous ⟨y, hyB⟩)
  exact ⟨by linarith [hi₀], by linarith [hi₀]⟩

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

/-- **Finiteness of the once-broken pairs of pants.** Let the data be regular, and let
`∑ r, CZ(x_r) = dim_ℂ F + 1`. Then there are finitely many once-broken Floer pairs of pants in `B`
with asymptotic orbits `x_r`: there are finitely many intermediate orbits, and for each of them both
members of the pair are rigid. -/
theorem finite_brokenPairOfPantsSpace
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F + 1) :
    Finite (ω.BrokenPairOfPantsSpace K J H Je B x) := by
  have horb (q : Puncture) :
      Finite {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧ y ≠ x q} :=
    ((ω.finite_periodicOrbitsIn (hL q) hB (hnd q)).subset (sep_subset _ (· ≠ x q))).to_subtype
  have hmem (q : Puncture)
      (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧ y ≠ x q}) :
      Finite (ω.floerPairOfPantsSpace K J H B (update x q y) ×
        ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)) := by
    rcases isEmpty_or_nonempty (ω.floerPairOfPantsSpace K J H B (update x q y) ×
      ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je q) B y (x q)) with _ | ⟨⟨p⟩⟩
    · infer_instance
    have hy := (mem_periodicOrbitsIn.1 y.property.1).2.1
    have hxy := ω.hasDerivAt_update_positiveEndHamiltonian (fun r _ ↦ hx r) hy
    obtain ⟨u, hu, ⟨E, huE⟩, -⟩ := mem_floerPairOfPantsSpace.1 p.1.property
    obtain ⟨v, -⟩ := Quotient.exists_rep p.2
    have hvt := isConnectingTrajectory_val v
    obtain ⟨h₁, h₂⟩ := BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_eq hω
      hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hx hindex ⟨q, y, p⟩ hu (hreg _ _ u huE)
      (hregEnd q _ _ _ hvt (hvt.exists_apply_ne_apply_zero y.property.2))
    have := finite_floerPairOfPantsSpace_of_sum_orbitConleyZehnderIndex_eq hω hKH hH hHs hB hJeq hL
      hnd hKs hKt hJ hJc hreg hregEnd hxy h₂
    have := finite_connectingModuliSpace_of_orbitConleyZehnderIndex_eq hω
      (contDiff_uncurry_positiveEndHamiltonian
        (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt))
      (periodic_positiveEndHamiltonian (hH q))
      (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ (hJeq q))
      (periodic_of_forall_positiveEndChart_eq q (hJeq q)) hB
      (fun t x ↦ forall_apply_of_forall_positiveEndChart_eq (B := univ) ω.Compatible
        (fun z hz x _ ↦ hJc z hz x) (hJeq q) t x (mem_univ x)) (hL q) (hnd q) (hregEnd q) hy (hx q)
      h₁.symm
    infer_instance
  infer_instance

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
of pants and once-broken Floer pairs of pants in `B` with asymptotic orbits `x_r` is compact. The
hypothesis `hHs` follows from the smoothness of the perturbation; it is there because the
Conley–Zehnder indices in the statement refer to it. -/
theorem compactSpace_compactifiedPairOfPantsSpace
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
        (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F + 1) :
    CompactSpace (ω.CompactifiedPairOfPantsSpace K J H Je B x) := by
  have := finite_brokenPairOfPantsSpace hω hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hx hreg hregEnd
    hindex
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsSpace hKH hH hB
    (fun z hz x _ ↦ (hJc z hz x).tames) (hKs.of_le (by simp)) (hKt.of_le (by simp))
    (hJ.of_le (by simp)) x
  refine AdjoinPoints.compactSpace fun U hUo hU ↦
    IsCountablyCompact.isCompact (IsSeqCompact.isCountablyCompact fun f hf ↦ ?_)
  choose w hfw _ hwx using fun n ↦ mem_floerPairOfPantsSpace.1 (f n).property
  obtain ⟨φ, v, hφ, hconv, -, h⟩ := exists_subseq_tendsto_floerPairsOfPants_or_broken hω hKH hH hHs
    hB hJeq hL hnd hKs hKt hJ hJc (hreg E) hregEnd hx hindex
    (fun n ↦ hE _ (f n).property _ (hfw n)) hwx
  have hvc : ContinuousOn v thricePuncturedSphereReal := hconv.continuousOn (.of_forall fun n ↦
    (contDiffOn_one_of_mem_floerPairsOfPants (hE _ (f (φ n)).property _ (hfw _))).continuousOn)
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  let g : C(thricePuncturedSphereReal, F) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hvc⟩
  have hfg : Tendsto (fun n ↦ (f (φ n)).val) atTop (𝓝 g) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2
      ((tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.1 hconv).congr
        fun n z ↦ (hfw (φ n) z).symm)
  rcases h with ⟨hv, hvx⟩ | ⟨q, y, hy, c, σ, hCZ, hv, hvy, -, hc, -, -, hσ, hconvσ, -⟩
  · -- The limit has the same ends, and the complement of the union of the `U b` is closed.
    have hlim : Tendsto (f ∘ φ) atTop
        (𝓝 ⟨g, mem_floerPairOfPantsSpace.2 ⟨v, fun _ ↦ rfl, ⟨E, hv⟩, hvx⟩⟩) :=
      tendsto_subtype_rng.2 hfg
    exact ⟨_, (isOpen_iUnion hUo).isClosed_compl.mem_of_tendsto hlim (.of_forall fun n ↦ hf (φ n)),
      φ, hφ, hlim⟩
  · -- A subsequence converging to a broken pair `b` eventually enters `U b`.
    have hyq : y ≠ x q := by
      rintro rfl
      linarith
    let b : ω.BrokenPairOfPantsSpace K J H Je B x :=
      ⟨q, ⟨y, mem_periodicOrbitsIn.2 ⟨hc.left_periodic, hy, hc.left_mem hB.isClosed⟩, hyq⟩,
        ⟨g, mem_floerPairOfPantsSpace.2 ⟨v, fun _ ↦ rfl, ⟨E, hv⟩, hvy⟩⟩,
        Quotient.mk _ ⟨⟨c, hc.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hc⟩⟩
    have hlim : Tendsto (f ∘ φ) atTop (pairOfPantsBreakingFilter b) :=
      tendsto_pairOfPantsBreakingFilter (b := b) rfl hσ hfg
        ((tendsto_translationFlow_comp_positiveEndLift_iff (fun n ↦ hfw (φ n)) hσ).2 hconvσ)
    obtain ⟨n, hn⟩ := (hlim.eventually (hU b)).exists
    exact (hf (φ n) (mem_iUnion.2 ⟨b, hn⟩)).elim

end Index

end TauCeti.SymplecticForm
