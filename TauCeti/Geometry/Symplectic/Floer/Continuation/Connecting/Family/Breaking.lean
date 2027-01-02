/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family
public import TauCeti.Geometry.Symplectic.Floer.Continuation.OnceBroken.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Continuation.OnceBroken.Family
public import TauCeti.Topology.Constructions.AdjoinPoints
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.IndexOne
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# The ends of the one-dimensional moduli spaces of a family of continuation data

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, let `(J_p, H_p)` be homotopies of Floer data from `(H₋, J₋)` to `(H₊, J₊)`, smooth
in the parameter `p` in an open subset `O` of a finite-dimensional space `P`, with ends independent
of `p`, and let `C ⊆ O` and `B ⊆ F` be compact. Suppose that the suspended Hamiltonian vector fields
of `H₋` and `H₊` are globally Lipschitz, that their one-periodic orbits in `B` are nondegenerate,
and that the family is regular over `C`, as in
`TauCeti.Geometry.Symplectic.Floer.Continuation.OnceBroken.Family`. Let `x` and `z` be one-periodic
orbits of `H₋` and `H₊` in `B` with `deg z + dim P = deg x + 1`. The space
`TauCeti.SymplecticForm.connectingCylinderFamilySpace` of the pairs `(p, u)` of a parameter `p ∈ C`
and a Floer cylinder `u` from `x` to `z` for the data at `p` is then expected to be one-dimensional.
This file proves that it is compact up to once-broken solutions
(`TauCeti.SymplecticForm.BrokenCylinderFamilySpace`).

For `P = ℝ` and `C = [0, 1]` these are the solutions of a path of homotopies between orbits of the
same degree. Their space is expected to be a one-manifold whose boundary points are the solutions
for the data at `0` and at `1`. Together with its ends, these are the boundary points counted in
`TauCeti.Geometry.Symplectic.Floer.Continuation.ChainMap.Homotopy`, whose parity decides whether the
matrix of the path is a chain homotopy between two continuation maps.

* **Breaking.** `TauCeti.SymplecticForm.cylinderFamilyBreakingFilter b` is the filter of the
  solutions that break into the once-broken solution `b`. For a trajectory `g` at `-∞` and a
  solution `(p, v)`, solutions `(p_i, w_i)` converge to it if `p_i → p`, and `w_i → v` and
  `w_i(· + (σ_i, 0)) → g` on compact sets for some shifts `σ_i → -∞`
  (`TauCeti.SymplecticForm.tendsto_cylinderFamilyBreakingFilter_inl`). For a trajectory at `+∞` the
  shifts tend to `∞` (`TauCeti.SymplecticForm.tendsto_cylinderFamilyBreakingFilter_inr`). The
  filter is described in terms of any representative of the trajectory
  (`TauCeti.SymplecticForm.cylinderFamilyBreakingFilter_inl`,
  `TauCeti.SymplecticForm.cylinderFamilyBreakingFilter_inr`), its sets are described by
  `TauCeti.SymplecticForm.mem_cylinderFamilyBreakingFilter_inl_iff` and
  `TauCeti.SymplecticForm.mem_cylinderFamilyBreakingFilter_inr_iff`, and every once-broken solution
  has one of the two forms (`TauCeti.SymplecticForm.BrokenCylinderFamilySpace.induction`).
* **Compactness.** Every sequence of solutions from `x` to `z` has a subsequence that converges in
  the space of solutions or breaks into a once-broken solution
  (`TauCeti.SymplecticForm.exists_subseq_tendsto_nhds_or_cylinderFamilyBreakingFilter`).
* **Separation.** The two alternatives exclude each other
  (`TauCeti.SymplecticForm.disjoint_nhds_cylinderFamilyBreakingFilter`), and no family of solutions
  breaks into two different once-broken solutions
  (`TauCeti.SymplecticForm.disjoint_cylinderFamilyBreakingFilter`). This needs neither regularity
  nor a condition on the degrees.
* **Ends.** The supremum of the breaking filters is the filter `cocompact`
  (`TauCeti.SymplecticForm.iSup_cylinderFamilyBreakingFilter_eq_cocompact`). So the once-broken
  solutions, of which there are finitely many
  (`TauCeti.SymplecticForm.finite_brokenCylinderFamilySpace`), account for all the ends.
* **Compactification.** Adding the once-broken solutions, with the breaking filters as their
  punctured neighbourhoods, gives the space
  `TauCeti.SymplecticForm.CompactifiedCylinderFamilySpace`. It is Hausdorff
  (`TauCeti.SymplecticForm.t2Space_compactifiedCylinderFamilySpace`) and compact
  (`TauCeti.SymplecticForm.compactSpace_compactifiedCylinderFamilySpace`).

It is not shown here that every once-broken solution is a limit of solutions from `x` to `z`, that
is, that its filter is nontrivial. For a regular rigid solution that breaks at `-∞`, at an interior
parameter, this is `TauCeti.SymplecticForm.neBot_cylinderFamilyBreakingFilter_inl` in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.Family`. Nor is it shown that the space of
solutions is a manifold.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Filter Function Module Set
open scoped NNReal Topology Manifold

namespace TauCeti.SymplecticForm

open Floer

section Filter

variable {P V : Type*} [TopologicalSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : P → ℝ × ℝ → V → ℝ} {C : Set P}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {B : Set V}
  {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}

/-- The filter of the solutions of a family of data from `x` to `z` that **break into the
once-broken solution** `b`. Let `(p, v)` be the solution component of `b` and `g` a representative
of its connecting trajectory. It is the filter `TauCeti.SymplecticForm.onceBrokenFilter` for the
space `P × C(ℝ × ℝ, V)`: it describes the solutions `(p', w)` with `p'` close to `p`, with `w` close
to `v` on compact sets, and with a translate of `w` close to `g` there, by a shift near `-∞` if `g`
is a trajectory of `(H₋, J₋)`, and near `+∞` if it is one of `(H₊, J₊)`. The choice of `g` does not
matter, by `TauCeti.SymplecticForm.cylinderFamilyBreakingFilter_inl` and
`TauCeti.SymplecticForm.cylinderFamilyBreakingFilter_inr`. -/
noncomputable def cylinderFamilyBreakingFilter :
    ω.BrokenCylinderFamilySpace J Ks Kt C Jm Jp x z →
      Filter (ω.connectingCylinderFamilySpace J Ks Kt C B x z) :=
  onceBrokenFilter (fun _ _ v ↦ (connectingCylinderFamilySpaceEquiv.symm v).val) Prod.snd
    Subtype.val

/-- The filter of a solution of a family broken at an orbit `y` of `H₋`, in terms of any
representative `g` of the class of the connecting trajectory. -/
theorem cylinderFamilyBreakingFilter_inl (y : {y : ω.periodicOrbitsIn Hm B // y ≠ x})
    (g : ω.connectingTrajectorySpace Hm Jm B x y.val)
    (v : ω.connectingCylinderFamilySpace J Ks Kt C B y.val z) :
    cylinderFamilyBreakingFilter (Jp := Jp)
        (.inl ⟨y, Quotient.mk _ g, connectingCylinderFamilySpaceEquiv v⟩) =
      comap Subtype.val (𝓝 v.val) ⊓ comap (Prod.snd ∘ Subtype.val)
        ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot g.val) := by
  rw [cylinderFamilyBreakingFilter, onceBrokenFilter_inl, Equiv.symm_apply_apply]

/-- The filter of a solution of a family broken at an orbit `y` of `H₊`, in terms of any
representative `g` of the class of the connecting trajectory. -/
theorem cylinderFamilyBreakingFilter_inr (y : {y : ω.periodicOrbitsIn Hp B // y ≠ z})
    (v : ω.connectingCylinderFamilySpace J Ks Kt C B x y.val)
    (g : ω.connectingTrajectorySpace Hp Jp B y.val z) :
    cylinderFamilyBreakingFilter (Jm := Jm)
        (.inr ⟨y, connectingCylinderFamilySpaceEquiv v, Quotient.mk _ g⟩) =
      comap Subtype.val (𝓝 v.val) ⊓ comap (Prod.snd ∘ Subtype.val)
        ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop g.val) := by
  rw [cylinderFamilyBreakingFilter, onceBrokenFilter_inr, Equiv.symm_apply_apply]

/-- **The solutions close to breaking at `-∞`.** A set of solutions of the family from `x` to `z`
belongs to the filter of the solution broken into the trajectory `g` of `(H₋, J₋)` and the solution
`v = (p, u)` if and only if, for some neighbourhoods `U` of `v` and `W` of `g` and some `ρ`, it
contains every solution in `U` whose cylinder has a translate in `W` by a shift `σ ≤ ρ`. -/
theorem mem_cylinderFamilyBreakingFilter_inl_iff {y : {y : ω.periodicOrbitsIn Hm B // y ≠ x}}
    {g : ω.connectingTrajectorySpace Hm Jm B x y.val}
    {v : ω.connectingCylinderFamilySpace J Ks Kt C B y.val z}
    {S : Set (ω.connectingCylinderFamilySpace J Ks Kt C B x z)} :
    S ∈ cylinderFamilyBreakingFilter (Jp := Jp)
        (.inl ⟨y, Quotient.mk _ g, connectingCylinderFamilySpaceEquiv v⟩) ↔
      ∃ U ∈ 𝓝 v.val, ∃ W ∈ 𝓝 g.val, ∃ ρ, ∀ w : ω.connectingCylinderFamilySpace J Ks Kt C B x z,
        w.val ∈ U → ∀ σ ≤ ρ, translationFlow ((1, 0) : ℝ × ℝ) σ w.val.2 ∈ W → w ∈ S := by
  rw [cylinderFamilyBreakingFilter, mem_onceBrokenFilter_inl_iff, Equiv.symm_apply_apply]

/-- **The solutions close to breaking at `+∞`.** A set of solutions of the family from `x` to `z`
belongs to the filter of the solution broken into the solution `v = (p, u)` and the trajectory `g`
of `(H₊, J₊)` if and only if, for some neighbourhoods `U` of `v` and `W` of `g` and some `ρ`, it
contains every solution in `U` whose cylinder has a translate in `W` by a shift `σ ≥ ρ`. -/
theorem mem_cylinderFamilyBreakingFilter_inr_iff {y : {y : ω.periodicOrbitsIn Hp B // y ≠ z}}
    {v : ω.connectingCylinderFamilySpace J Ks Kt C B x y.val}
    {g : ω.connectingTrajectorySpace Hp Jp B y.val z}
    {S : Set (ω.connectingCylinderFamilySpace J Ks Kt C B x z)} :
    S ∈ cylinderFamilyBreakingFilter (Jm := Jm)
        (.inr ⟨y, connectingCylinderFamilySpaceEquiv v, Quotient.mk _ g⟩) ↔
      ∃ U ∈ 𝓝 v.val, ∃ W ∈ 𝓝 g.val, ∃ ρ, ∀ w : ω.connectingCylinderFamilySpace J Ks Kt C B x z,
        w.val ∈ U → ∀ σ ≥ ρ, translationFlow ((1, 0) : ℝ × ℝ) σ w.val.2 ∈ W → w ∈ S := by
  rw [cylinderFamilyBreakingFilter, mem_onceBrokenFilter_inr_iff, Equiv.symm_apply_apply]

/-- **Convergence to a solution broken at `-∞`.** Let `y ≠ x` be an orbit of `H₋`, let `g` be a
connecting trajectory of `(H₋, J₋)` from `x` to `y` and `v` a solution of the family from `y` to
`z`. If solutions `w_i` from `x` to `z` converge to `v` in `P × C(ℝ × ℝ, V)`, and the translates of
their cylinders by shifts `σ_i → -∞` to `g` on compact sets, then the `w_i` break into `(g, v)`. -/
theorem tendsto_cylinderFamilyBreakingFilter_inl {ι : Type*} {l : Filter ι}
    {w : ι → ω.connectingCylinderFamilySpace J Ks Kt C B x z} {σ : ι → ℝ}
    (y : {y : ω.periodicOrbitsIn Hm B // y ≠ x})
    (g : ω.connectingTrajectorySpace Hm Jm B x y.val)
    (v : ω.connectingCylinderFamilySpace J Ks Kt C B y.val z) (hσ : Tendsto σ l atBot)
    (hv : Tendsto (fun i ↦ (w i).val) l (𝓝 v.val))
    (hg : Tendsto (fun i ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ i) (w i).val.2) l (𝓝 g.val)) :
    Tendsto w l (cylinderFamilyBreakingFilter (Jp := Jp)
      (.inl ⟨y, Quotient.mk _ g, connectingCylinderFamilySpaceEquiv v⟩)) :=
  tendsto_onceBrokenFilter_inl y g _ hσ (by rwa [Equiv.symm_apply_apply]) hg

/-- **Convergence to a solution broken at `+∞`.** Let `y ≠ z` be an orbit of `H₊`, let `v` be a
solution of the family from `x` to `y` and `g` a connecting trajectory of `(H₊, J₊)` from `y` to
`z`. If solutions `w_i` from `x` to `z` converge to `v` in `P × C(ℝ × ℝ, V)`, and the translates of
their cylinders by shifts `σ_i → ∞` to `g` on compact sets, then the `w_i` break into `(v, g)`. -/
theorem tendsto_cylinderFamilyBreakingFilter_inr {ι : Type*} {l : Filter ι}
    {w : ι → ω.connectingCylinderFamilySpace J Ks Kt C B x z} {σ : ι → ℝ}
    (y : {y : ω.periodicOrbitsIn Hp B // y ≠ z})
    (v : ω.connectingCylinderFamilySpace J Ks Kt C B x y.val)
    (g : ω.connectingTrajectorySpace Hp Jp B y.val z) (hσ : Tendsto σ l atTop)
    (hv : Tendsto (fun i ↦ (w i).val) l (𝓝 v.val))
    (hg : Tendsto (fun i ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ i) (w i).val.2) l (𝓝 g.val)) :
    Tendsto w l (cylinderFamilyBreakingFilter (Jm := Jm)
      (.inr ⟨y, connectingCylinderFamilySpaceEquiv v, Quotient.mk _ g⟩)) :=
  tendsto_onceBrokenFilter_inr y _ g hσ (by rwa [Equiv.symm_apply_apply]) hg

omit [TopologicalSpace P] in
/-- **Induction on once-broken solutions.** Every once-broken solution of a family is given by a
connecting trajectory `g` and a solution `v` at `-∞`, or by a solution `v` and a connecting
trajectory `g` at `+∞`, in the form to which
`TauCeti.SymplecticForm.mem_cylinderFamilyBreakingFilter_inl_iff` and
`TauCeti.SymplecticForm.mem_cylinderFamilyBreakingFilter_inr_iff` apply. -/
@[elab_as_elim]
theorem BrokenCylinderFamilySpace.induction
    {p : ω.BrokenCylinderFamilySpace J Ks Kt C Jm Jp x z → Prop}
    (inl : ∀ y g v, p (.inl ⟨y, Quotient.mk _ g, connectingCylinderFamilySpaceEquiv v⟩))
    (inr : ∀ y v g, p (.inr ⟨y, connectingCylinderFamilySpaceEquiv v, Quotient.mk _ g⟩)) (b) :
    p b := by
  induction b using OnceBrokenSpace.induction with
  | inl y g v =>
    obtain ⟨v, rfl⟩ := connectingCylinderFamilySpaceEquiv.surjective v
    exact inl y g v
  | inr y v g =>
    obtain ⟨v, rfl⟩ := connectingCylinderFamilySpaceEquiv.surjective v
    exact inr y v g

/-- The breaking filters of a family of data are generated by open sets. -/
theorem interior_mem_cylinderFamilyBreakingFilter
    {b : ω.BrokenCylinderFamilySpace J Ks Kt C Jm Jp x z}
    {S : Set (ω.connectingCylinderFamilySpace J Ks Kt C B x z)}
    (hS : S ∈ cylinderFamilyBreakingFilter b) : interior S ∈ cylinderFamilyBreakingFilter b :=
  interior_mem_onceBrokenFilter continuous_snd continuous_subtypeVal hS

instance [FirstCountableTopology P] (b : ω.BrokenCylinderFamilySpace J Ks Kt C Jm Jp x z) :
    (cylinderFamilyBreakingFilter b).IsCountablyGenerated :=
  inferInstanceAs (onceBrokenFilter _ _ _ b).IsCountablyGenerated

omit [TopologicalSpace P] in
/-- A solution of the family determines the pair of orbits at its ends. -/
private theorem prodMk_eq_prodMk_of_val_eq {y w : ω.periodicOrbitsIn Hm B}
    {y' w' : ω.periodicOrbitsIn Hp B} {v : ω.connectingCylinderFamilySpace J Ks Kt C B y y'}
    {v' : ω.connectingCylinderFamilySpace J Ks Kt C B w w'} (h : v.val = v'.val) :
    (y, y') = (w, w') := by
  obtain ⟨h₁, h₂⟩ :=
    eq_and_eq_of_mem_connectingCylinderFamilySpace v.property (h ▸ v'.property)
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

/-- **Breaking solutions leave the moduli space.** Solutions of a family of data that break into a
once-broken solution have no limit in the moduli space, since the limit on compact sets has a
different end. -/
theorem disjoint_nhds_cylinderFamilyBreakingFilter [T2Space P]
    (u : ω.connectingCylinderFamilySpace J Ks Kt C B x z)
    (b : ω.BrokenCylinderFamilySpace J Ks Kt C Jm Jp x z) :
    Disjoint (𝓝 u) (cylinderFamilyBreakingFilter b) :=
  disjoint_nhds_onceBrokenFilter continuous_subtypeVal
    (fun _ _ _ _ h ↦ (prodMk_eq_prodMk_of_val_eq h).symm) u b

/-- The **compactified space of the solutions of a family of continuation data** in `B` from the
orbit `x` of `H₋` to the orbit `z` of `H₊`: the pairs of a parameter in `C` and a Floer cylinder for
the data at this parameter, together with the once-broken solutions, where the solutions close to a
once-broken solution `b`, in the sense of `TauCeti.SymplecticForm.cylinderFamilyBreakingFilter`,
form the punctured neighbourhoods of `b`. Only solutions broken at one orbit are added, so the space
is compact only when solutions from `x` to `z` break at most once; see
`TauCeti.SymplecticForm.compactSpace_compactifiedCylinderFamilySpace`. -/
abbrev CompactifiedCylinderFamilySpace (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (C : Set P)
    (Jm Jp : ℝ → V → AlmostComplexStructure V) {Hm Hp : ℝ → V → ℝ} {B : Set V}
    (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B) : Type _ :=
  AdjoinPoints (cylinderFamilyBreakingFilter : ω.BrokenCylinderFamilySpace J Ks Kt C Jm Jp x z → _)

end Filter

section Uniqueness

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ : ℝ × ℝ → V} {O C : Set P} {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
  (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
  (hcyl : ∀ p ∈ C, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞)
    fun q : (ℝ × ℝ) × V ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ p ∈ C, ∀ s t, H p (s, t + 1) = H p (s, t))
  (hB : IsCompact B) (hJt : ∀ p ∈ C, ∀ z, ∀ x ∈ B, ω.Tames (J p z x))
include hO hC hCO hcyl hH hJ hHper hB hJt

/-- **The broken limit of solutions of a family is unique.** Let `H_p` be homotopies that are smooth
in `(p, z, x)` for `p` in an open neighbourhood `O` of the compact set `C` of parameters. For
`p ∈ C` let `H_p` be of period one in `t`, let `J_p` be smooth and tamed by `ω` on the compact set
`B`, and let the data be cylindrical near the ends, with radius and end data independent of `p`.
Then no family of solutions over `C` from `x` to `z` in `B` breaks into two different once-broken
solutions. -/
theorem disjoint_cylinderFamilyBreakingFilter
    {b b' : ω.BrokenCylinderFamilySpace J (fun _ _ _ ↦ 0) H C Jm Jp x z} (hb : b ≠ b') :
    Disjoint (cylinderFamilyBreakingFilter b) (cylinderFamilyBreakingFilter b') := by
  obtain ⟨E, hE⟩ := exists_forall_connectingCylinderSet_subset_floerCylinderSet hO hC hCO hcyl hH hJ
    hHper hB hJt (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt z)
  -- The parameter of a solution lies in `C`, and its cylinder has energy at most `E`.
  have hp (u : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H C B x z) :=
    (mem_connectingCylinderFamilySpace.1 u.property).1
  have hu (u : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H C B x z) :=
    mem_connectingCylinderSpace.1 (mem_connectingCylinderFamilySpace.1 u.property).2
  refine disjoint_onceBrokenFilter ?_ (fun y hy g g' l _ hg hg' ↦ ?_)
    (fun y hy g g' l _ hg hg' ↦ ?_) hb
  · rintro ⟨⟨y, y'⟩, v⟩ ⟨⟨w, w'⟩, v'⟩ h
    cases prodMk_eq_prodMk_of_val_eq h
    exact congrArg _ (connectingCylinderFamilySpaceEquiv.symm.injective (Subtype.ext h))
  · exact ConnectingModuliSpace.mk_eq_mk_of_tendsto_passingFilter_atBot (fun u ↦ hcyl _ (hp u))
      (fun u ↦ hH.contDiff_slice (hCO (hp u))) (fun u ↦ hJ _ (hp u)) (fun u ↦ hHper _ (hp u)) hB
      (fun u ↦ hJt _ (hp u)) (fun u ↦ hE _ (hp u) (hu u)) (fun _ _ _ ↦ rfl) hy
      (fun u ↦ (mem_connectingCylinderSet.1 (hu u)).2.1) hg hg'
  · exact ConnectingModuliSpace.mk_eq_mk_of_tendsto_passingFilter_atTop (fun u ↦ hcyl _ (hp u))
      (fun u ↦ hH.contDiff_slice (hCO (hp u))) (fun u ↦ hJ _ (hp u)) (fun u ↦ hHper _ (hp u)) hB
      (fun u ↦ hJt _ (hp u)) (fun u ↦ hE _ (hp u) (hu u)) hy
      (fun u ↦ (mem_connectingCylinderSet.1 (hu u)).2.2) hg hg'

/-- **The compactified space of the solutions of a family is Hausdorff.** Under the hypotheses of
`TauCeti.SymplecticForm.disjoint_cylinderFamilyBreakingFilter`, the space of solutions and
once-broken solutions over `C` in `B` from `x` to `z` is Hausdorff, since a family of solutions
breaks into at most one once-broken solution and then has no limit among the solutions. -/
theorem t2Space_compactifiedCylinderFamilySpace :
    T2Space (ω.CompactifiedCylinderFamilySpace J (fun _ _ _ ↦ 0) H C Jm Jp x z) :=
  AdjoinPoints.t2Space (fun _ _ ↦ interior_mem_cylinderFamilyBreakingFilter)
    (fun _ _ ↦ disjoint_cylinderFamilyBreakingFilter hO hC hCO hcyl hH hJ hHper hB hJt)
    fun b u ↦ (disjoint_nhds_cylinderFamilyBreakingFilter u b).symm

end Uniqueness

section Compactness

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F} {O C : Set P}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {H : P → ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))
  (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
  (hB : IsCompact B) (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x)) {Lm Lp : ℝ≥0}
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hreg : ∀ p ∈ C, ∀ E, ∀ u ∈ ω.floerCylinderSet (J p) (fun _ _ ↦ 0) (H p) B E,
    Surjective (ω.floerCylinderExtendedOperator J (fun _ _ _ ↦ 0) H p u))
  (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
  (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

include hω hO hC hCO hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp

/-- **The one-dimensional moduli spaces of a family are compact up to once-broken solutions.** Under
the hypotheses of `TauCeti.SymplecticForm.finite_brokenCylinderFamilySpace` on the data, on `C` and
on `B`, if the orbits `x` of `H₋` and `z` of `H₊` satisfy `deg z + dim P = deg x + 1`, then every
sequence of solutions of the family over `C` in `B` from `x` to `z` has a subsequence that converges
in the moduli space or breaks into a once-broken solution. -/
theorem exists_subseq_tendsto_nhds_or_cylinderFamilyBreakingFilter {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z + finrank ℝ P = floerDegree hHm x + 1)
    (w : ℕ → ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H C B x z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∃ v, Tendsto (w ∘ φ) atTop (𝓝 v)) ∨
      ∃ b : ω.BrokenCylinderFamilySpace J (fun _ _ _ ↦ 0) H C Jm Jp x z,
        Tendsto (w ∘ φ) atTop (cylinderFamilyBreakingFilter b)) := by
  have hx := periodicOrbitsIn.hasDerivAt x
  have hz := periodicOrbitsIn.hasDerivAt z
  obtain ⟨E, hE⟩ := exists_forall_connectingCylinderSet_subset_floerCylinderSet hO hC hCO
    (fun p hp ↦ hcyl p (hCO hp)) hH (fun p hp ↦ hJ.contDiff_slice (hCO hp))
    (fun p hp ↦ hHper p (hCO hp)) hB (fun p hp z x _ ↦ (hJc p (hCO hp) z x).tames) hx hz
  have hp (n : ℕ) := (mem_connectingCylinderFamilySpace.1 (w n).property).1
  have hw (n : ℕ) :=
    mem_connectingCylinderSpace.1 (mem_connectingCylinderFamilySpace.1 (w n).property).2
  have hindex : ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous z) + finrank ℝ P =
      ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) + 1 := by
    rw [← intCast_floerDegree hHp hLp z (hndp _ (periodicOrbitsIn.periodic z) hz
      (periodicOrbitsIn.apply_mem z)), ← intCast_floerDegree hHm hLm x (hndm _
      (periodicOrbitsIn.periodic x) hx (periodicOrbitsIn.apply_mem x))]
    exact_mod_cast h
  obtain ⟨φ, hφ, p₀, hp₀, hpp₀, v, hv, hlim, -, h⟩ :=
    exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_add_finrank_eq_add_one hω hO
      hcyl contDiffOn_const hH hJ (fun _ _ _ _ ↦ rfl) hHper hJper hHm hHp hB hJc hLm hLp hndm hndp
      hC hCO (fun p hp ↦ hreg p hp E) hregm hregp hx hz hindex hp (fun n ↦ hE _ (hp n) (hw n))
      (fun n ↦ (mem_connectingCylinderSet.1 (hw n)).2.1)
      fun n ↦ (mem_connectingCylinderSet.1 (hw n)).2.2
  -- The limit `(p₀, v)`, as a solution between the ends of `v`.
  let v' : P × C(ℝ × ℝ, F) := (p₀, ⟨v, (contDiff_of_mem_floerCylinderSet (n := 1) hv).continuous⟩)
  have hlim' : Tendsto (fun n ↦ (w (φ n)).val) atTop (𝓝 v') :=
    hpp₀.prodMk_nhds (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hlim)
  have hmem {xm xp : ℝ → F} (hm : TendstoUniformly (fun s t ↦ v (s, t)) xm atBot)
      (hp : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) :
      v' ∈ ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H C B xm xp :=
    mem_connectingCylinderFamilySpace.2 ⟨hp₀, mem_connectingCylinderSpace.2
      (mem_connectingCylinderSet.2 ⟨⟨E, hv⟩, hm, hp⟩)⟩
  refine ⟨φ, hφ, exists_tendsto_nhds_or_onceBrokenFilter hB.isClosed .subtypeVal
    (fun s ↦ ⟨_, rfl⟩) hlim' (fun y y' hm hp ↦
      ⟨connectingCylinderFamilySpaceEquiv ⟨v', hmem hm hp⟩, by rw [Equiv.symm_apply_apply]⟩) ?_⟩
  exact h.imp (fun h ↦ ⟨h.1, h.2.1⟩) <| Or.imp
    (fun ⟨y, hy, hidx, ⟨σ, g, hσ, hg, hconv, _⟩, hm, hp⟩ ↦
      ⟨y, hy, by rintro rfl; linarith, ⟨σ, g, hσ, hg, hconv⟩, hm, hp⟩)
    fun ⟨y, hy, hidx, ⟨σ, g, hσ, hg, hconv, _⟩, hm, hp⟩ ↦
      ⟨y, hy, by rintro rfl; linarith, ⟨σ, g, hσ, hg, hconv⟩, hm, hp⟩

/-- **The ends of the one-dimensional moduli spaces of a family.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_subseq_tendsto_nhds_or_cylinderFamilyBreakingFilter`, a set of
solutions of the family over `C` in `B` from `x` to `z` contains the complement of a compact set if
and only if it contains all solutions sufficiently close to breaking into some once-broken solution:
the supremum of the breaking filters is the filter `cocompact`. -/
theorem iSup_cylinderFamilyBreakingFilter_eq_cocompact {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z + finrank ℝ P = floerDegree hHm x + 1) :
    ⨆ b : ω.BrokenCylinderFamilySpace J (fun _ _ _ ↦ 0) H C Jm Jp x z,
        cylinderFamilyBreakingFilter b =
      cocompact (ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H C B x z) :=
  iSup_eq_cocompact_of_forall_exists_subseq
    (exists_subseq_tendsto_nhds_or_cylinderFamilyBreakingFilter hω hO hC hCO hcyl hH hJ hHper hJper
      hB hJc hLm hLp hndm hndp hreg hregm hregp h)
    (fun _ _ ↦ interior_mem_cylinderFamilyBreakingFilter)
    fun b u ↦ (disjoint_nhds_cylinderFamilyBreakingFilter u b).symm

/-- **The compactified one-dimensional moduli spaces of a family are compact.** Let `ω = Im ⟪·, ·⟫`.
Let `H_p` be homotopies from `H₋` to `H₊` and `J_p` almost complex structures compatible with `ω`,
smooth in `(p, z, x)` for `p` in an open neighbourhood `O` of the compact set `C` of parameters, of
period one in `t` and cylindrical near the ends, with radius and end data independent of `p`. Let
the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic orbits
of `H₋` and `H₊` in the compact set `B` be nondegenerate. Suppose that the extended operators at the
finite-energy Floer cylinders in `B` for the data at parameters in `C`, and the linearized operators
of the nonstationary connecting trajectories in `B` of the two ends, are onto. If the orbits `x` of
`H₋` and `z` of `H₊` satisfy `deg z + dim P = deg x + 1`, then the space of solutions and
once-broken solutions over `C` in `B` from `x` to `z` is compact. -/
theorem compactSpace_compactifiedCylinderFamilySpace {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z + finrank ℝ P = floerDegree hHm x + 1) :
    CompactSpace (ω.CompactifiedCylinderFamilySpace J (fun _ _ _ ↦ 0) H C Jm Jp x z) := by
  have := finite_brokenCylinderFamilySpace hω hO hC hCO hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
    hndp hreg hregm hregp h
  exact AdjoinPoints.compactSpace_of_forall_exists_subseq
    (exists_subseq_tendsto_nhds_or_cylinderFamilyBreakingFilter hω hO hC hCO hcyl hH hJ hHper hJper
      hB hJc hLm hLp hndm hndp hreg hregm hregp h)

end Compactness

end TauCeti.SymplecticForm
