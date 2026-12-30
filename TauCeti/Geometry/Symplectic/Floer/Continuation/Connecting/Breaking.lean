/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.PassingFilter
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ChainMap
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ModuliSpace
public import TauCeti.Topology.Constructions.AdjoinPoints
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.IndexOne
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# The ends of the moduli space of continuation cylinders of index one

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, let `H_{(s, t)}` be a smooth homotopy of period one in `t` from the Hamiltonian
`H₋` to the Hamiltonian `H₊`, with almost complex structures `J` that are compatible with `ω` and
cylindrical near the ends, and let `B` be a compact set. Suppose that the suspended Hamiltonian
vector fields of `H₋` and `H₊` are globally Lipschitz, that their one-periodic orbits in `B` are
nondegenerate, and that the data are regular, as in
`TauCeti.Geometry.Symplectic.Floer.Continuation.ChainMap`. Let `x` and `z` be one-periodic orbits of
`H₋` and `H₊` in `B` such that the degree of `z` is that of `x` plus one. The space
`TauCeti.SymplecticForm.connectingCylinderSpace` of Floer cylinders in `B` from `x` to `z` is then
expected to be one-dimensional. It is not compact in general: the cylinders can break into a
once-broken cylinder (`TauCeti.SymplecticForm.BrokenCylinderSpace`), which consists of a connecting
trajectory of `(H₋, J₋)` followed by a Floer cylinder of the homotopy, or of a Floer cylinder of the
homotopy followed by a connecting trajectory of `(H₊, J₊)`. This file proves that nothing else
happens, and describes each kind of breaking by a filter on the space of cylinders.

* **Breaking.** `TauCeti.SymplecticForm.cylinderBreakingFilter b` is the filter of the cylinders
  that break into `b`. For a trajectory `g` at `-∞` and a cylinder `v`, a family `w_i` converges to
  it if `w_i → v` and `w_i(· + (σ_i, 0)) → g` on compact sets for some shifts `σ_i → -∞`
  (`TauCeti.SymplecticForm.tendsto_cylinderBreakingFilter_inl`). For a trajectory at `+∞` the
  shifts tend to `∞` (`TauCeti.SymplecticForm.tendsto_cylinderBreakingFilter_inr`). Every
  once-broken cylinder has one of these two forms
  (`TauCeti.SymplecticForm.BrokenCylinderSpace.induction`), so these lemmas and the descriptions
  of the filter in terms of any representative (`TauCeti.SymplecticForm.cylinderBreakingFilter_inl`
  and `TauCeti.SymplecticForm.cylinderBreakingFilter_inr`) and of its sets
  (`TauCeti.SymplecticForm.mem_cylinderBreakingFilter_inl_iff` and
  `TauCeti.SymplecticForm.mem_cylinderBreakingFilter_inr_iff`) apply to every once-broken cylinder.
* **Compactness.** Every sequence of cylinders from `x` to `z` has a subsequence that converges in
  the space of cylinders or breaks into a once-broken cylinder
  (`TauCeti.SymplecticForm.exists_subseq_tendsto_nhds_or_cylinderBreakingFilter`).
* **Separation.** The two alternatives exclude each other
  (`TauCeti.SymplecticForm.disjoint_nhds_cylinderBreakingFilter`), and no family of cylinders breaks
  into two different once-broken cylinders
  (`TauCeti.SymplecticForm.disjoint_cylinderBreakingFilter`). This needs neither regularity nor a
  condition on the degrees.
* **Ends.** So a set of cylinders contains the complement of a compact set if and only if it
  contains all cylinders close to breaking into some once-broken cylinder: the supremum of the
  breaking filters is the filter `cocompact`
  (`TauCeti.SymplecticForm.iSup_cylinderBreakingFilter_eq_cocompact`). The once-broken cylinders,
  of which there are finitely many (`TauCeti.SymplecticForm.finite_brokenCylinderSpace`), account
  for all the ends of the space.
* **Compactification.** Adding the once-broken cylinders, with the breaking filters as their
  punctured neighbourhoods, gives the space `TauCeti.SymplecticForm.CompactifiedCylinderSpace`. It
  is Hausdorff (`TauCeti.SymplecticForm.t2Space_compactifiedCylinderSpace`) and compact
  (`TauCeti.SymplecticForm.compactSpace_compactifiedCylinderSpace`).

It is not shown here that every once-broken cylinder is a limit of cylinders from `x` to `z`, that
is, that its filter is nontrivial. This is the content of gluing, which shows that a once-broken
cylinder whose pieces are regular and rigid, and lie in a compact set of which `B` is a
neighbourhood, is exactly one end (`TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.End`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Filter Function Set
open scoped NNReal Topology Manifold

namespace TauCeti.SymplecticForm

open Floer

section Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {B : Set V}
  {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}

/-- The filter of the Floer cylinders from `x` to `z` that **break into the once-broken cylinder**
`b`. Let `v` be the cylinder component of `b` and `g` a representative of its connecting trajectory.
The filter describes the cylinders that are close to `v` on compact sets and have a translate close
to `g` there, by a shift near `-∞` if `g` is a trajectory of `(H₋, J₋)`, and near `+∞` if it is one
of `(H₊, J₊)`. The choice of `g` does not matter, by
`TauCeti.SymplecticForm.cylinderBreakingFilter_inl` and
`TauCeti.SymplecticForm.cylinderBreakingFilter_inr`. -/
noncomputable def cylinderBreakingFilter : ω.BrokenCylinderSpace J Ks Kt Jm Jp x z →
    Filter (ω.connectingCylinderSpace J Ks Kt B x z)
  | .inl ⟨_, g, v⟩ => comap Subtype.val (𝓝 (connectingCylinderSpaceEquiv.symm v).val ⊓
      (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot g.out.val)
  | .inr ⟨_, v, g⟩ => comap Subtype.val (𝓝 (connectingCylinderSpaceEquiv.symm v).val ⊓
      (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop g.out.val)

/-- The filter of a cylinder broken at an orbit `y` of `H₋`, in terms of any representative `g` of
the class of the connecting trajectory. -/
theorem cylinderBreakingFilter_inl (y : {y : ω.periodicOrbitsIn Hm B // y ≠ x})
    (g : ω.connectingTrajectorySpace Hm Jm B x y.val)
    (v : ω.connectingCylinderSpace J Ks Kt B y.val z) :
    cylinderBreakingFilter (Jp := Jp) (.inl ⟨y, Quotient.mk _ g, connectingCylinderSpaceEquiv v⟩) =
      comap Subtype.val (𝓝 v.val ⊓
        (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot g.val) := by
  obtain ⟨c, hc⟩ := ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.1
    (Quotient.out_eq (Quotient.mk _ g : ω.ConnectingModuliSpace Hm Jm B x y.val))
  rw [cylinderBreakingFilter, Equiv.symm_apply_apply, ← hc,
    Flow.passingFilter_apply fun e ↦ tendsto_atBot_add_const_left _ e tendsto_id]

/-- The filter of a cylinder broken at an orbit `y` of `H₊`, in terms of any representative `g` of
the class of the connecting trajectory. -/
theorem cylinderBreakingFilter_inr (y : {y : ω.periodicOrbitsIn Hp B // y ≠ z})
    (v : ω.connectingCylinderSpace J Ks Kt B x y.val)
    (g : ω.connectingTrajectorySpace Hp Jp B y.val z) :
    cylinderBreakingFilter (Jm := Jm) (.inr ⟨y, connectingCylinderSpaceEquiv v, Quotient.mk _ g⟩) =
      comap Subtype.val (𝓝 v.val ⊓
        (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop g.val) := by
  obtain ⟨c, hc⟩ := ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.1
    (Quotient.out_eq (Quotient.mk _ g : ω.ConnectingModuliSpace Hp Jp B y.val z))
  rw [cylinderBreakingFilter, Equiv.symm_apply_apply, ← hc,
    Flow.passingFilter_apply fun e ↦ tendsto_atTop_add_const_left _ e tendsto_id]

/-- The sets of a breaking filter, in terms of a basis `s` of the filter `l` of times. -/
private theorem mem_comap_nhds_inf_passingFilter_iff {xm xp : ℝ → V} {v g : C(ℝ × ℝ, V)}
    {l : Filter ℝ} {s : ℝ → Set ℝ} (hl : l.HasBasis (fun _ ↦ True) s)
    {S : Set (ω.connectingCylinderSpace J Ks Kt B xm xp)} :
    S ∈ comap Subtype.val (𝓝 v ⊓ (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter l g) ↔
      ∃ U ∈ 𝓝 v, ∃ W ∈ 𝓝 g, ∃ ρ, ∀ w : ω.connectingCylinderSpace J Ks Kt B xm xp, w.val ∈ U →
        ∀ σ ∈ s ρ, translationFlow ((1, 0) : ℝ × ℝ) σ w.val ∈ W → w ∈ S := by
  constructor
  · rintro ⟨T, hT, hTS⟩
    obtain ⟨U, hU, W', hW', rfl⟩ := mem_inf_iff.1 hT
    obtain ⟨W, hW, A, hA, h⟩ := Flow.mem_passingFilter_iff.1 hW'
    obtain ⟨ρ, -, hρ⟩ := hl.mem_iff.1 hA
    exact ⟨U, hU, W, hW, ρ, fun w hw σ hσ hσw ↦ hTS ⟨hw, h _ σ (hρ hσ) hσw⟩⟩
  · rintro ⟨U, hU, W, hW, ρ, h⟩
    refine ⟨_, inter_mem_inf hU (Flow.mem_passingFilter_iff.2
      ⟨W, hW, s ρ, hl.mem_of_mem trivial, fun u σ hσ hσu ↦ ⟨σ, hσ, hσu⟩⟩ :
        {u | ∃ σ ∈ s ρ, translationFlow ((1, 0) : ℝ × ℝ) σ u ∈ W} ∈ _), ?_⟩
    rintro w ⟨hw, σ, hσ, hσw⟩
    exact h w hw σ hσ hσw

/-- **The cylinders close to breaking at `-∞`.** A set of Floer cylinders from `x` to `z` belongs to
the filter of the cylinder broken into the trajectory `g` of `(H₋, J₋)` and the cylinder `v` if and
only if, for some neighbourhoods `U` of `v` and `W` of `g` in the compact-open topology and some
`ρ`, it contains every cylinder in `U` that has a translate in `W` by a shift `σ ≤ ρ`. -/
theorem mem_cylinderBreakingFilter_inl_iff {y : {y : ω.periodicOrbitsIn Hm B // y ≠ x}}
    {g : ω.connectingTrajectorySpace Hm Jm B x y.val}
    {v : ω.connectingCylinderSpace J Ks Kt B y.val z}
    {S : Set (ω.connectingCylinderSpace J Ks Kt B x z)} :
    S ∈ cylinderBreakingFilter (Jp := Jp)
        (.inl ⟨y, Quotient.mk _ g, connectingCylinderSpaceEquiv v⟩) ↔
      ∃ U ∈ 𝓝 v.val, ∃ W ∈ 𝓝 g.val, ∃ ρ, ∀ w : ω.connectingCylinderSpace J Ks Kt B x z,
        w.val ∈ U → ∀ σ ≤ ρ, translationFlow ((1, 0) : ℝ × ℝ) σ w.val ∈ W → w ∈ S := by
  rw [cylinderBreakingFilter_inl, mem_comap_nhds_inf_passingFilter_iff atBot_basis]
  simp only [mem_Iic]

/-- **The cylinders close to breaking at `+∞`.** A set of Floer cylinders from `x` to `z` belongs to
the filter of the cylinder broken into the cylinder `v` and the trajectory `g` of `(H₊, J₊)` if and
only if, for some neighbourhoods `U` of `v` and `W` of `g` in the compact-open topology and some
`ρ`, it contains every cylinder in `U` that has a translate in `W` by a shift `σ ≥ ρ`. -/
theorem mem_cylinderBreakingFilter_inr_iff {y : {y : ω.periodicOrbitsIn Hp B // y ≠ z}}
    {v : ω.connectingCylinderSpace J Ks Kt B x y.val}
    {g : ω.connectingTrajectorySpace Hp Jp B y.val z}
    {S : Set (ω.connectingCylinderSpace J Ks Kt B x z)} :
    S ∈ cylinderBreakingFilter (Jm := Jm)
        (.inr ⟨y, connectingCylinderSpaceEquiv v, Quotient.mk _ g⟩) ↔
      ∃ U ∈ 𝓝 v.val, ∃ W ∈ 𝓝 g.val, ∃ ρ, ∀ w : ω.connectingCylinderSpace J Ks Kt B x z,
        w.val ∈ U → ∀ σ ≥ ρ, translationFlow ((1, 0) : ℝ × ℝ) σ w.val ∈ W → w ∈ S := by
  rw [cylinderBreakingFilter_inr, mem_comap_nhds_inf_passingFilter_iff atTop_basis]
  simp only [mem_Ici, ge_iff_le]

/-- **Convergence to a cylinder broken at `-∞`.** Let `y ≠ x` be an orbit of `H₋`, let `g` be a
connecting trajectory of `(H₋, J₋)` from `x` to `y` and `v` a Floer cylinder from `y` to `z`. If
Floer cylinders `w_i` from `x` to `z` converge to `v`, and their translates by shifts `σ_i → -∞` to
`g`, on compact sets, then the `w_i` break into `(g, v)`. -/
theorem tendsto_cylinderBreakingFilter_inl {ι : Type*} {l : Filter ι}
    {w : ι → ω.connectingCylinderSpace J Ks Kt B x z} {σ : ι → ℝ}
    (y : {y : ω.periodicOrbitsIn Hm B // y ≠ x})
    (g : ω.connectingTrajectorySpace Hm Jm B x y.val)
    (v : ω.connectingCylinderSpace J Ks Kt B y.val z) (hσ : Tendsto σ l atBot)
    (hv : Tendsto (fun i ↦ (w i).val) l (𝓝 v.val))
    (hg : Tendsto (fun i ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ i) (w i).val) l (𝓝 g.val)) :
    Tendsto w l (cylinderBreakingFilter (Jp := Jp)
      (.inl ⟨y, Quotient.mk _ g, connectingCylinderSpaceEquiv v⟩)) := by
  rw [cylinderBreakingFilter_inl]
  exact tendsto_comap_iff.2 (tendsto_inf.2 ⟨hv, Flow.tendsto_passingFilter hσ hg⟩)

/-- **Convergence to a cylinder broken at `+∞`.** Let `y ≠ z` be an orbit of `H₊`, let `v` be a
Floer cylinder from `x` to `y` and `g` a connecting trajectory of `(H₊, J₊)` from `y` to `z`. If
Floer cylinders `w_i` from `x` to `z` converge to `v`, and their translates by shifts `σ_i → ∞` to
`g`, on compact sets, then the `w_i` break into `(v, g)`. -/
theorem tendsto_cylinderBreakingFilter_inr {ι : Type*} {l : Filter ι}
    {w : ι → ω.connectingCylinderSpace J Ks Kt B x z} {σ : ι → ℝ}
    (y : {y : ω.periodicOrbitsIn Hp B // y ≠ z})
    (v : ω.connectingCylinderSpace J Ks Kt B x y.val)
    (g : ω.connectingTrajectorySpace Hp Jp B y.val z) (hσ : Tendsto σ l atTop)
    (hv : Tendsto (fun i ↦ (w i).val) l (𝓝 v.val))
    (hg : Tendsto (fun i ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ i) (w i).val) l (𝓝 g.val)) :
    Tendsto w l (cylinderBreakingFilter (Jm := Jm)
      (.inr ⟨y, connectingCylinderSpaceEquiv v, Quotient.mk _ g⟩)) := by
  rw [cylinderBreakingFilter_inr]
  exact tendsto_comap_iff.2 (tendsto_inf.2 ⟨hv, Flow.tendsto_passingFilter hσ hg⟩)

/-- **Induction on once-broken cylinders.** Every once-broken cylinder is given by a connecting
trajectory `g` and a cylinder `v` at `-∞`, or by a cylinder `v` and a connecting trajectory `g` at
`+∞`, in the form to which `TauCeti.SymplecticForm.cylinderBreakingFilter_inl` and
`TauCeti.SymplecticForm.cylinderBreakingFilter_inr` apply. -/
@[elab_as_elim]
theorem BrokenCylinderSpace.induction {P : ω.BrokenCylinderSpace J Ks Kt Jm Jp x z → Prop}
    (inl : ∀ y g v, P (.inl ⟨y, Quotient.mk _ g, connectingCylinderSpaceEquiv v⟩))
    (inr : ∀ y v g, P (.inr ⟨y, connectingCylinderSpaceEquiv v, Quotient.mk _ g⟩)) (b) : P b := by
  obtain ⟨y, g, v⟩ | ⟨y, v, g⟩ := b
  · obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    obtain ⟨v, rfl⟩ := connectingCylinderSpaceEquiv.surjective v
    exact inl y g v
  · obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    obtain ⟨v, rfl⟩ := connectingCylinderSpaceEquiv.surjective v
    exact inr y v g

/-- The breaking filters are generated by open sets. -/
theorem interior_mem_cylinderBreakingFilter {b : ω.BrokenCylinderSpace J Ks Kt Jm Jp x z}
    {S : Set (ω.connectingCylinderSpace J Ks Kt B x z)} (hS : S ∈ cylinderBreakingFilter b) :
    interior S ∈ cylinderBreakingFilter b := by
  have key {v g : C(ℝ × ℝ, V)} {l : Filter ℝ} (h : S ∈ comap Subtype.val
      (𝓝 v ⊓ (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter l g)) :
      interior S ∈ comap Subtype.val
        (𝓝 v ⊓ (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter l g) := by
    obtain ⟨T, hT, hTS⟩ := h
    obtain ⟨U, hU, W, hW, rfl⟩ := mem_inf_iff.1 hT
    exact ⟨_, inter_mem_inf (interior_mem_nhds.2 hU) (Flow.interior_mem_passingFilter hW),
      interior_maximal ((preimage_mono (inter_subset_inter interior_subset interior_subset)).trans
        hTS) ((isOpen_interior.inter isOpen_interior).preimage continuous_subtypeVal)⟩
  induction b using BrokenCylinderSpace.induction with
  | inl y g v => rw [cylinderBreakingFilter_inl] at hS ⊢; exact key hS
  | inr y v g => rw [cylinderBreakingFilter_inr] at hS ⊢; exact key hS

instance (b : ω.BrokenCylinderSpace J Ks Kt Jm Jp x z) :
    (cylinderBreakingFilter b).IsCountablyGenerated := by
  have key (v g : C(ℝ × ℝ, V)) (l : Filter ℝ) [l.IsCountablyGenerated] :
      (comap Subtype.val (𝓝 v ⊓ (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter l g) :
        Filter (ω.connectingCylinderSpace J Ks Kt B x z)).IsCountablyGenerated :=
    have := Inf.isCountablyGenerated (𝓝 v)
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter l g)
    comap.isCountablyGenerated _ _
  induction b using BrokenCylinderSpace.induction with
  | inl y g v => rw [cylinderBreakingFilter_inl]; exact key _ _ _
  | inr y v g => rw [cylinderBreakingFilter_inr]; exact key _ _ _

/-- **Breaking cylinders leave the moduli space.** Floer cylinders that break into a once-broken
cylinder have no limit in the moduli space, since the limit on compact sets has a different end. -/
theorem disjoint_nhds_cylinderBreakingFilter (u : ω.connectingCylinderSpace J Ks Kt B x z)
    (b : ω.BrokenCylinderSpace J Ks Kt Jm Jp x z) :
    Disjoint (𝓝 u) (cylinderBreakingFilter b) := by
  have key {xm xp : ℝ → V} (v : ω.connectingCylinderSpace J Ks Kt B xm xp) {G : Filter C(ℝ × ℝ, V)}
      (h : ¬((x : ℝ → V) = xm ∧ (z : ℝ → V) = xp)) :
      Disjoint (𝓝 u) (comap Subtype.val (𝓝 v.val ⊓ G)) := by
    rw [nhds_subtype_eq_comap]
    refine (disjoint_comap (disjoint_nhds_nhds.2 fun huv ↦ h ?_)).mono_right
      (comap_mono inf_le_left)
    exact eq_and_eq_of_mem_connectingCylinderSet (mem_connectingCylinderSpace.1 u.property)
      (mem_connectingCylinderSpace.1 (huv ▸ v.property))
  induction b using BrokenCylinderSpace.induction with
  | inl y g v =>
    rw [cylinderBreakingFilter_inl]
    exact key v fun h ↦ y.property (Subtype.ext h.1.symm)
  | inr y v g =>
    rw [cylinderBreakingFilter_inr]
    exact key v fun h ↦ y.property (Subtype.ext h.2.symm)

/-- **Choice of the shifts.** If two connecting trajectories `g` and `g'` both break off along a
filter `l` of Floer cylinders, at times far along `k`, then after a refinement of `l`, which also
chooses two families of shifts tending to `k`, the translates of the cylinders by these shifts
converge locally uniformly to `g` and to `g'`. -/
private theorem exists_tendstoLocallyUniformly_of_tendsto_passingFilter {xm xp : ℝ → V}
    {l : Filter (ω.connectingCylinderSpace J Ks Kt B xm xp)} [l.NeBot] {k : Filter ℝ}
    {g g' : C(ℝ × ℝ, V)}
    (hg : Tendsto Subtype.val l ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter k g))
    (hg' : Tendsto Subtype.val l ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter k g')) :
    ∃ l' : Filter ((ω.connectingCylinderSpace J Ks Kt B xm xp × ℝ) × ℝ), l'.NeBot ∧
      Tendsto (fun p ↦ p.1.2) l' k ∧ Tendsto Prod.snd l' k ∧
      TendstoLocallyUniformly (fun p z ↦ p.1.1.val (z + (p.1.2, 0))) g l' ∧
      TendstoLocallyUniformly (fun p z ↦ p.1.1.val (z + (p.2, 0))) g' l' := by
  obtain ⟨l₁, _, hl₁, hσ, hg₁⟩ := Flow.exists_neBot_of_tendsto_passingFilter hg
  obtain ⟨l₂, _, hl₂, hτ, hg₂⟩ := Flow.exists_neBot_of_tendsto_passingFilter (hg'.comp hl₁)
  exact ⟨l₂, inferInstance, hσ.comp hl₂, hτ,
    by simpa using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (hg₁.comp hl₂),
    by simpa using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hg₂⟩

end Filter

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **compactified space of continuation cylinders** in `B` from the orbit `x` of `H₋` to the
orbit `z` of `H₊`: the Floer cylinders of the data `(J, K_s, K_t)` together with the once-broken
ones, where the cylinders close to a once-broken cylinder `b`, in the sense of
`TauCeti.SymplecticForm.cylinderBreakingFilter`, form the punctured neighbourhoods of `b`. Only
cylinders broken at one orbit are added, so the space is compact only when cylinders from `x` to `z`
break at most once; see `TauCeti.SymplecticForm.compactSpace_compactifiedCylinderSpace`. It is
Hausdorff by `TauCeti.SymplecticForm.t2Space_compactifiedCylinderSpace`. -/
abbrev CompactifiedCylinderSpace (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (Jm Jp : ℝ → V → AlmostComplexStructure V) {Hm Hp : ℝ → V → ℝ}
    {B : Set V} (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B) : Type _ :=
  AdjoinPoints (cylinderBreakingFilter : ω.BrokenCylinderSpace J Ks Kt Jm Jp x z → _)

end Defs

section Uniqueness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ : ℝ × ℝ → V} {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hH hJ hHper hB hJt

/-- Connecting trajectories `g` and `g'` from `x` to `y ≠ x` that both break off at `-∞` along a
filter of Floer cylinders are translates of each other. -/
private theorem mk_eq_mk_of_tendsto_passingFilter_atBot {y : ω.periodicOrbitsIn Hm B} (hy : y ≠ x)
    {g g' : ω.connectingTrajectorySpace Hm Jm B x y}
    {l : Filter (ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z)} [l.NeBot]
    (hg : Tendsto Subtype.val l ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot g.val))
    (hg' : Tendsto Subtype.val l
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atBot g'.val)) :
    (Quotient.mk _ g' : ω.ConnectingModuliSpace Hm Jm B x y) = Quotient.mk _ g := by
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB hJt
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt z)
  obtain ⟨l', _, hσ, hτ, hug, hug'⟩ :=
    exists_tendstoLocallyUniformly_of_tendsto_passingFilter hg hg'
  have hmem (u : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z) :=
    mem_connectingCylinderSpace.1 u.property
  refine ConnectingModuliSpace.mk_eq_mk_iff.2 ((exists_eq_comp_add_of_mem_floerCylinderSet_atBot
    hcyl hH hJ (fun _ _ ↦ rfl) hHper hB hJt (.of_forall fun p ↦ hE (hmem p.1.1))
    (.of_forall fun p ↦ (mem_connectingCylinderSet.1 (hmem p.1.1)).2.1) hσ hτ
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt y) (Subtype.coe_ne_coe.2 hy.symm)
    (isConnectingTrajectory_val g) (isConnectingTrajectory_val g') hug hug').imp fun e he z ↦
      (he z).symm)

/-- Connecting trajectories `g` and `g'` from `y ≠ z` to `z` that both break off at `+∞` along a
filter of Floer cylinders are translates of each other. -/
private theorem mk_eq_mk_of_tendsto_passingFilter_atTop {y : ω.periodicOrbitsIn Hp B} (hy : y ≠ z)
    {g g' : ω.connectingTrajectorySpace Hp Jp B y z}
    {l : Filter (ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z)} [l.NeBot]
    (hg : Tendsto Subtype.val l ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop g.val))
    (hg' : Tendsto Subtype.val l
      ((translationFlow ((1, 0) : ℝ × ℝ)).passingFilter atTop g'.val)) :
    (Quotient.mk _ g' : ω.ConnectingModuliSpace Hp Jp B y z) = Quotient.mk _ g := by
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB hJt
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt z)
  obtain ⟨l', _, hσ, hτ, hug, hug'⟩ :=
    exists_tendstoLocallyUniformly_of_tendsto_passingFilter hg hg'
  have hmem (u : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z) :=
    mem_connectingCylinderSpace.1 u.property
  refine ConnectingModuliSpace.mk_eq_mk_iff.2 ((exists_eq_comp_add_of_mem_floerCylinderSet_atTop
    hcyl hH hJ hHper hB hJt (.of_forall fun p ↦ hE (hmem p.1.1))
    (.of_forall fun p ↦ (mem_connectingCylinderSet.1 (hmem p.1.1)).2.2) hσ hτ
    (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.hasDerivAt z) (Subtype.coe_ne_coe.2 hy)
    (isConnectingTrajectory_val g) (isConnectingTrajectory_val g') hug hug').imp fun e he z ↦
      (he z).symm)

/-- **The broken limit is unique.** Let `H` be a smooth homotopy and `J` a smooth family of almost
complex structures, cylindrical near the ends, with `H` of period one in `t` and `J` tamed by `ω` on
the compact set `B`. Then no family of Floer cylinders from `x` to `z` in `B` breaks into two
different once-broken cylinders. -/
theorem disjoint_cylinderBreakingFilter
    {b b' : ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z} (hb : b ≠ b') :
    Disjoint (cylinderBreakingFilter b) (cylinderBreakingFilter b') := by
  by_contra hdisj
  obtain ⟨l, _, h, h'⟩ : ∃ l, NeBot l ∧ l ≤ cylinderBreakingFilter b ∧
      l ≤ cylinderBreakingFilter b' :=
    ⟨_, ⟨fun hbot ↦ hdisj (disjoint_iff.2 hbot)⟩, inf_le_left, inf_le_right⟩
  -- The cylinder components agree, since limits on compact sets are unique.
  have hval {xm xp xm' xp' : ℝ → V} {v : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B xm xp}
      {v' : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B xm' xp'} {G G' : Filter C(ℝ × ℝ, V)}
      (h : l ≤ comap Subtype.val (𝓝 v.val ⊓ G)) (h' : l ≤ comap Subtype.val (𝓝 v'.val ⊓ G')) :
      v.val = v'.val ∧ (xm = xm' ∧ xp = xp') ∧ Tendsto Subtype.val l G ∧
        Tendsto Subtype.val l G' := by
    have h := tendsto_inf.1 (map_le_iff_le_comap.2 h)
    have h' := tendsto_inf.1 (map_le_iff_le_comap.2 h')
    have hv := tendsto_nhds_unique h.1 h'.1
    exact ⟨hv, eq_and_eq_of_mem_connectingCylinderSet (mem_connectingCylinderSpace.1 v.property)
      (mem_connectingCylinderSpace.1 (hv ▸ v'.property)), h.2, h'.2⟩
  induction b using BrokenCylinderSpace.induction with
  | inl y g v =>
    rw [cylinderBreakingFilter_inl] at h
    induction b' using BrokenCylinderSpace.induction with
    | inl y' g' v' =>
      rw [cylinderBreakingFilter_inl] at h'
      obtain ⟨hv, hends, hg, hg'⟩ := hval h h'
      obtain rfl : y = y' := Subtype.ext (Subtype.ext hends.1)
      obtain rfl : v = v' := Subtype.ext hv
      exact hb (by rw [mk_eq_mk_of_tendsto_passingFilter_atBot hcyl hH hJ hHper hB hJt y.property
        hg' hg])
    | inr y' v' g' =>
      rw [cylinderBreakingFilter_inr] at h'
      exact y.property (Subtype.ext (hval h h').2.1.1)
  | inr y v g =>
    rw [cylinderBreakingFilter_inr] at h
    induction b' using BrokenCylinderSpace.induction with
    | inl y' g' v' =>
      rw [cylinderBreakingFilter_inl] at h'
      exact y.property (Subtype.ext (hval h h').2.1.2)
    | inr y' v' g' =>
      rw [cylinderBreakingFilter_inr] at h'
      obtain ⟨hv, hends, hg, hg'⟩ := hval h h'
      obtain rfl : y = y' := Subtype.ext (Subtype.ext hends.2)
      obtain rfl : v = v' := Subtype.ext hv
      exact hb (by rw [mk_eq_mk_of_tendsto_passingFilter_atTop hcyl hH hJ hHper hB hJt y.property
        hg' hg])

/-- **The compactified space of continuation cylinders is Hausdorff.** Let `H` be a smooth homotopy
and `J` a smooth family of almost complex structures, cylindrical near the ends, with `H` of period
one in `t` and `J` tamed by `ω` on the compact set `B`. Then the space of Floer cylinders and
once-broken cylinders in `B` from `x` to `z` is Hausdorff, since a family of cylinders breaks into
at most one once-broken cylinder and then has no limit among the cylinders. -/
theorem t2Space_compactifiedCylinderSpace :
    T2Space (ω.CompactifiedCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) :=
  AdjoinPoints.t2Space (fun _ _ ↦ interior_mem_cylinderBreakingFilter)
    (fun _ _ ↦ disjoint_cylinderBreakingFilter hcyl hH hJ hHper hB hJt)
    fun b u ↦ (disjoint_nhds_cylinderBreakingFilter u b).symm

end Uniqueness

section Compactness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x)) {Lm Lp : ℝ≥0}
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hreg : ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E,
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u))
  (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
  (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

include hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp

/-- **Continuation cylinders of index one are compact up to once-broken cylinders.** Under the
hypotheses of `TauCeti.SymplecticForm.finite_brokenCylinderSpace` on the data and on `B`, if the
degree of the orbit `z` of `H₊` is that of the orbit `x` of `H₋` plus one, then every sequence of
Floer cylinders in `B` from `x` to `z` has a subsequence that converges in the moduli space or
breaks into a once-broken cylinder. -/
theorem exists_subseq_tendsto_nhds_or_cylinderBreakingFilter {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z = floerDegree hHm x + 1)
    (w : ℕ → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∃ v, Tendsto (w ∘ φ) atTop (𝓝 v)) ∨
      ∃ b : ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z,
        Tendsto (w ∘ φ) atTop (cylinderBreakingFilter b)) := by
  have hx := periodicOrbitsIn.hasDerivAt x
  have hz := periodicOrbitsIn.hasDerivAt z
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB
    (fun z x _ ↦ (hJc z x).tames) hx hz
  have hw (n : ℕ) := mem_connectingCylinderSpace.1 (w n).property
  have hindex : ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous z) =
      ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) + 1 := by
    rw [← intCast_floerDegree hHp hLp z (hndp _ (periodicOrbitsIn.periodic z) hz
      (periodicOrbitsIn.apply_mem z)), ← intCast_floerDegree hHm hLm x (hndm _
      (periodicOrbitsIn.periodic x) hx (periodicOrbitsIn.apply_mem x)), h]
    norm_cast
  obtain ⟨φ, hφ, v, hv, hlim, -, h⟩ :=
    exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_eq_add_one hω hcyl
      contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hJper hHm hHp hB hJc hLm hLp hndm hndp (hreg E)
      hregm hregp hx hz hindex (fun n ↦ hE (hw n))
      (fun n ↦ (mem_connectingCylinderSet.1 (hw n)).2.1)
      fun n ↦ (mem_connectingCylinderSet.1 (hw n)).2.2
  -- The limit `v`, as an element of the space of cylinders between its ends.
  let v' : C(ℝ × ℝ, F) := ⟨v, (contDiff_of_mem_floerCylinderSet (n := 1) hv).continuous⟩
  have hlim' : Tendsto (fun n ↦ (w (φ n)).val) atTop (𝓝 v') :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hlim
  have hmem {xm xp : ℝ → F} (hm : TendstoUniformly (fun s t ↦ v (s, t)) xm atBot)
      (hp : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) :
      v' ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B xm xp :=
    mem_connectingCylinderSpace.2 (mem_connectingCylinderSet.2 ⟨⟨E, hv⟩, hm, hp⟩)
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨hm, hp, -⟩ | ⟨y, hy, hidx, ⟨σ, g, hσ, hg, hconv, -⟩, hm, hp⟩ |
    ⟨y, hy, hidx, ⟨σ, g, hσ, hg, hconv, -⟩, hm, hp⟩ := h
  · exact .inl ⟨⟨v', hmem hm hp⟩, tendsto_subtype_rng.2 hlim'⟩
  · have hyB := mem_periodicOrbitsIn.2 ⟨hg.right_periodic, hy, hg.right_mem hB.isClosed⟩
    have hne : (⟨y, hyB⟩ : ω.periodicOrbitsIn Hm B) ≠ x := by
      rintro rfl
      linarith
    exact .inr ⟨_, tendsto_cylinderBreakingFilter_inl ⟨⟨y, hyB⟩, hne⟩
      ⟨⟨g, hg.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hg⟩ ⟨v', hmem hm hp⟩ hσ hlim'
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (by simpa using hconv))⟩
  · have hyB := mem_periodicOrbitsIn.2 ⟨hg.left_periodic, hy, hg.left_mem hB.isClosed⟩
    have hne : (⟨y, hyB⟩ : ω.periodicOrbitsIn Hp B) ≠ z := by
      rintro rfl
      linarith
    exact .inr ⟨_, tendsto_cylinderBreakingFilter_inr ⟨⟨y, hyB⟩, hne⟩ ⟨v', hmem hm hp⟩
      ⟨⟨g, hg.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hg⟩ hσ hlim'
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (by simpa using hconv))⟩

/-- **The ends of the moduli space of continuation cylinders of index one.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_subseq_tendsto_nhds_or_cylinderBreakingFilter`, a set of Floer
cylinders in `B` from `x` to `z` contains the complement of a compact set if and only if it contains
all cylinders sufficiently close to breaking into some once-broken cylinder: the supremum of the
breaking filters is the filter `cocompact`. -/
theorem iSup_cylinderBreakingFilter_eq_cocompact {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z = floerDegree hHm x + 1) :
    ⨆ b : ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z, cylinderBreakingFilter b =
      cocompact (ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z) := by
  refine le_antisymm (iSup_le fun b S hS ↦ ?_) fun S hS ↦ ?_
  · obtain ⟨C, hC, hCS⟩ := mem_cocompact.1 hS
    refine mem_of_superset ?_ hCS
    exact disjoint_principal_left.1 ((hC.disjoint_nhdsSet_left.2 fun u _ ↦
      disjoint_nhds_cylinderBreakingFilter u b).mono_left principal_le_nhdsSet)
  · -- A sequence outside the interior of `S` cannot break, so it has a convergent subsequence.
    have hS' (b) := interior_mem_cylinderBreakingFilter (mem_iSup.1 hS b)
    refine mem_cocompact.2 ⟨(interior S)ᶜ, ?_, by simpa using interior_subset⟩
    refine IsSeqCompact.isCompact fun w hw ↦ ?_
    obtain ⟨φ, hφ, ⟨v, hv⟩ | ⟨b, hb⟩⟩ := exists_subseq_tendsto_nhds_or_cylinderBreakingFilter hω
      hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp h w
    · exact ⟨v, isOpen_interior.isClosed_compl.mem_of_tendsto hv (.of_forall fun n ↦ hw (φ n)), φ,
        hφ, hv⟩
    · obtain ⟨n, hn⟩ := (hb.eventually (hS' b)).exists
      exact absurd hn (hw (φ n))

/-- **The compactified space of continuation cylinders of index one is compact.** Let `H` be a
smooth homotopy and `J` a smooth family of almost complex structures, of period one in `t` and
cylindrical near the ends, with `J` compatible with `ω = Im ⟪·, ·⟫`. Let the suspended vector fields
of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in the
compact set `B` be nondegenerate. Suppose that the linearized operators on `W^{1,2}` of the
finite-energy Floer cylinders in `B`, and of the nonstationary connecting trajectories in `B` of the
two ends, are onto. If the degree of the orbit `z` of `H₊` is that of the orbit `x` of `H₋` plus
one, then the space of Floer cylinders and once-broken cylinders in `B` from `x` to `z` is
compact. -/
theorem compactSpace_compactifiedCylinderSpace {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z = floerDegree hHm x + 1) :
    CompactSpace (ω.CompactifiedCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) := by
  have := finite_brokenCylinderSpace hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm
    hregp h
  refine AdjoinPoints.compactSpace fun U hUo hU ↦ ?_
  have hmem : (⋃ b, U b) ∈ cocompact (ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z) := by
    rw [← iSup_cylinderBreakingFilter_eq_cocompact hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
      hndp hreg hregm hregp h]
    exact mem_iSup.2 fun b ↦ mem_of_superset (hU b) (subset_iUnion U b)
  obtain ⟨C, hC, hCU⟩ := mem_cocompact.1 hmem
  exact hC.of_isClosed_subset (isOpen_iUnion hUo).isClosed_compl (compl_subset_comm.1 hCU)

end Compactness

end TauCeti.SymplecticForm
