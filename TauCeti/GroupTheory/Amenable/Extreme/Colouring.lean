/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.GroupTheory.Amenable.Extreme.Basic
public import TauCeti.Topology.Algebra.Group.Perm
import TauCeti.Algebra.Group.Action.End
import TauCeti.Topology.Algebra.MulAction.ApproximateFixedPoint
import TauCeti.Topology.Algebra.MulAction.Arrow
import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis

/-!
# The colouring criterion for extreme amenability

Let `G` be a topological group whose open subgroups form a neighbourhood basis of `1`, such as a
group of permutations of a discrete space. Then `G` is extremely amenable exactly when, for every
open subgroup `V`, every colouring of `G ⧸ V` with finitely many colours and every finite
`A ⊆ G ⧸ V`, some translate `g • A` is monochromatic. This turns a statement about all compact
spaces with an action of `G` into finite combinatorics, and it is the way in which Ramsey theorems
yield fixed points.

It is enough to let `V` range over a neighbourhood basis of `1` that consists of subgroups
(`TauCeti.extremelyAmenable_iff_of_hasBasis`). For a group of permutations of a discrete space, the
pointwise stabilizers of finite sets are such a basis.

One implication needs no assumption on the topology of `G`: an extremely amenable group acting
continuously and transitively on a discrete space `E` translates every finite subset of `E` into
one colour class of a given finite colouring (`TauCeti.ExtremelyAmenable.exists_forall_smul_eq`).
The fixed point is taken in the orbit closure of the colouring.

## Main results

* `TauCeti.ExtremelyAmenable.exists_forall_smul_eq`: monochromatic translates.
* `TauCeti.extremelyAmenable_iff_of_hasBasis`: the criterion for a basis of subgroups.
* `TauCeti.extremelyAmenable_iff_forall_openSubgroup`: the criterion for all open subgroups.
* `Subgroup.extremelyAmenable_iff_forall_fixingSubgroup`: the criterion for groups of permutations
  of a discrete space.

## References

* A. S. Kechris, V. G. Pestov, S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Proposition 4.2.
-/

public section

open Filter MulAction Topology

universe u v w

namespace TauCeti

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **Monochromatic translates.** Let an extremely amenable group act continuously and transitively
on a discrete space `E`. For every colouring of `E` with finitely many colours, every finite subset
of `E` has a monochromatic translate. -/
theorem ExtremelyAmenable.exists_forall_smul_eq [ContinuousInv G] {E : Type v} [TopologicalSpace E]
    [DiscreteTopology E] [MulAction G E] [ContinuousSMul G E] [IsPretransitive G E] [Nonempty E]
    (h : ExtremelyAmenable.{u, v} G) {κ : Type w} [Finite κ] (c : E → κ) {A : Set E}
    (hA : A.Finite) : ∃ (g : G) (i : κ), ∀ a ∈ A, c (g • a) = i := by
  -- colour with `Fin k`, so that the space of colourings lies in the universe of `E`
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let _ : MulAction G (E → Fin k) := arrowAction
  have : ContinuousSMul G (E → Fin k) := continuousSMul_arrowAction
  obtain ⟨f, hf, hfix⟩ := h.exists_mem_fixedPoints (isClosed_orbitClosure G (e ∘ c))
    ⟨_, self_mem_orbitClosure G (e ∘ c)⟩
  -- a fixed colouring is constant, because the action on `E` is transitive
  obtain ⟨a₀⟩ := ‹Nonempty E›
  have hconst (a : E) : f a = f a₀ := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G a a₀
    have := arrowAction_smul_apply g⁻¹ f a
    rwa [hfix, inv_inv] at this
  -- some translate of `c` agrees with it on `A`
  have hnhds : {f' : E → Fin k | ∀ a ∈ A, f' a = f a} ∈ 𝓝 f :=
    (hA.eventually_all (l := 𝓝 f)).2 fun a _ =>
      (continuous_apply a).continuousAt.eventually_mem ((isOpen_discrete {f a}).mem_nhds rfl)
  obtain ⟨_, hg, g, rfl⟩ := mem_closure_iff_nhds.1 (mem_orbitClosure.1 hf) _ hnhds
  refine ⟨g⁻¹, e.symm (f a₀), fun a ha => e.injective ?_⟩
  rw [e.apply_symm_apply, ← hconst a, ← hg a ha]
  rfl

/-- A continuous map `φ` from a compact space to a metric space is almost constant on the classes of
a colouring of the space with finitely many colours. -/
private theorem exists_fin_colouring_dist_lt {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {φ : X → Y} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (d : X → Fin k), ∀ x y, d x = d y → dist (φ x) (φ y) < ε := by
  obtain ⟨t, -, ht, hcover⟩ := (isCompact_range hφ).finite_cover_balls (half_pos hε)
  have hmem (x : X) : ∃ z : t, φ x ∈ Metric.ball (z : Y) (ε / 2) := by
    simpa using hcover (Set.mem_range_self x)
  choose z hz using hmem
  have := ht.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  refine ⟨k, e ∘ z, fun x y hxy => ?_⟩
  have hy := hz y
  rw [← e.injective hxy] at hy
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add (hz x) hy).trans_eq (add_halves _))

/-- **The colouring criterion**, sufficiency: suppose that the subgroups `V i` with `p i` form a
neighbourhood basis of `1`, and that for each of them, every colouring of `G ⧸ V i` with finitely
many colours and every finite subset of `G ⧸ V i`, some translate of the subset is monochromatic.
Then `G` is extremely amenable (Kechris–Pestov–Todorčević, Proposition 4.2). -/
theorem ExtremelyAmenable.of_hasBasis {ι : Sort*} {p : ι → Prop} {V : ι → Subgroup G}
    (hV : (𝓝 (1 : G)).HasBasis p fun i => (V i : Set G))
    (h : ∀ i, p i → ∀ (k : ℕ) (c : G ⧸ V i → Fin k) (A : Set (G ⧸ V i)), A.Finite →
      ∃ (g : G) (j : Fin k), ∀ a ∈ A, c (g • a) = j) :
    ExtremelyAmenable.{u, v} G := by
  classical
  refine extremelyAmenable_def.2 fun X _ _ _ ⟨x₀⟩ _ _ => ?_
  refine nonempty_fixedPoints_iff_forall_exists_norm_sub_le.2 fun S n φ ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  -- elements of some `V i` move no value of `φ` by more than `ε / 3`
  obtain ⟨i, hi, hVi⟩ : ∃ i, p i ∧ ∀ v ∈ V i, ∀ y, ‖φ (v • y) - φ y‖ < ε / 3 := by
    have hev : ∀ᶠ v in 𝓝 (1 : G), ∀ y ∈ Set.univ, ‖φ (v • y) - φ y‖ < ε / 3 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun z : G × X => ‖φ (z.1 • z.2) - φ z.2‖ := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε3)
    obtain ⟨i, hi, hsub⟩ := hV.eventually_iff.1 hev
    exact ⟨i, hi, fun v hv y => hsub hv y (Set.mem_univ y)⟩
  -- colour the points of `X` so that `φ` is almost constant on each colour
  obtain ⟨k, d, hd⟩ := exists_fin_colouring_dist_lt φ.continuous hε3
  -- the coset `g V` gets the colour of `h⁻¹ • x₀` for a chosen `h ∈ g V`
  have hout (g : G) : ‖φ ((g : G ⧸ V i).out⁻¹ • x₀) - φ (g⁻¹ • x₀)‖ < ε / 3 := by
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (V i) g
    rw [hv, mul_inv_rev, mul_smul]
    exact hVi _ (inv_mem v.property) _
  obtain ⟨g, j, hg⟩ := h i hi k (fun q => d (q.out⁻¹ • x₀))
    ((insert 1 S).image fun s => ((s⁻¹ : G) : G ⧸ V i)) (Finset.finite_toSet _)
  have hcol {s : G} (hs : s ∈ insert 1 S) :
      d (((g * s⁻¹ : G) : G ⧸ V i).out⁻¹ • x₀) = j :=
    hg _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))
  refine ⟨g⁻¹ • x₀, fun s hs => ?_⟩
  have h₁ := hout (g * s⁻¹)
  have h₂ := hd _ _ ((hcol (Finset.mem_insert_of_mem hs)).trans
    (hcol (Finset.mem_insert_self 1 S)).symm)
  have h₃ := hout (g * 1⁻¹)
  rw [mul_inv_rev, inv_inv, mul_smul] at h₁
  rw [mul_inv_rev, inv_inv, one_mul] at h₃
  rw [← dist_eq_norm] at h₁ h₃ ⊢
  rw [dist_comm] at h₁
  linarith [dist_triangle4 (φ (s • g⁻¹ • x₀)) (φ (((g * s⁻¹ : G) : G ⧸ V i).out⁻¹ • x₀))
    (φ (((g * 1⁻¹ : G) : G ⧸ V i).out⁻¹ • x₀)) (φ (g⁻¹ • x₀))]

/-- **The colouring criterion for extreme amenability** on a neighbourhood basis of `1` consisting
of subgroups: `G` is extremely amenable exactly when, for each subgroup `V` of the basis, every
colouring of `G ⧸ V` with finitely many colours and every finite `A ⊆ G ⧸ V`, some translate of `A`
is monochromatic. -/
theorem extremelyAmenable_iff_of_hasBasis [IsTopologicalGroup G] {ι : Sort*} {p : ι → Prop}
    {V : ι → Subgroup G} (hV : (𝓝 (1 : G)).HasBasis p fun i => (V i : Set G)) :
    ExtremelyAmenable.{u, u} G ↔
      ∀ i, p i → ∀ (k : ℕ) (c : G ⧸ V i → Fin k) (A : Set (G ⧸ V i)), A.Finite →
        ∃ (g : G) (j : Fin k), ∀ a ∈ A, c (g • a) = j := by
  refine ⟨fun h i hi k c A hA => ?_, .of_hasBasis hV⟩
  have : DiscreteTopology (G ⧸ V i) :=
    QuotientGroup.discreteTopology ((V i).isOpen_of_mem_nhds (hV.mem_of_mem hi))
  exact h.exists_forall_smul_eq c hA

/-- **The colouring criterion for extreme amenability** (Kechris–Pestov–Todorčević, Proposition
4.2): a topological group whose open subgroups form a neighbourhood basis of `1` is extremely
amenable exactly when, for every open subgroup `V`, every colouring of `G ⧸ V` with finitely many
colours and every finite `A ⊆ G ⧸ V`, some translate of `A` is monochromatic. -/
theorem extremelyAmenable_iff_forall_openSubgroup [NonarchimedeanGroup G] :
    ExtremelyAmenable.{u, u} G ↔
      ∀ (V : OpenSubgroup G) (k : ℕ) (c : G ⧸ (V : Subgroup G) → Fin k)
        (A : Set (G ⧸ (V : Subgroup G))), A.Finite →
          ∃ (g : G) (j : Fin k), ∀ a ∈ A, c (g • a) = j := by
  simpa only [forall_const] using extremelyAmenable_iff_of_hasBasis
    (V := fun V : OpenSubgroup G => (V : Subgroup G))
    (NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup (G := G))

end TauCeti

/-- The colouring criterion for a group `H` of permutations of a discrete space `α`: `H` is
extremely amenable exactly when, for the pointwise stabilizer `V` in `H` of each finite subset of
`α`, every colouring of `H ⧸ V` with finitely many colours and every finite `A ⊆ H ⧸ V`, some
translate of `A` is monochromatic. The subgroup `H` need not be closed. -/
theorem Subgroup.extremelyAmenable_iff_forall_fixingSubgroup {α : Type u} [TopologicalSpace α]
    [DiscreteTopology α] (H : Subgroup (Equiv.Perm α)) :
    TauCeti.ExtremelyAmenable.{u, u} H ↔
      ∀ F : Set α, F.Finite → ∀ (k : ℕ) (c : H ⧸ fixingSubgroup H F → Fin k)
        (A : Set (H ⧸ fixingSubgroup H F)), A.Finite →
          ∃ (g : H) (j : Fin k), ∀ a ∈ A, c (g • a) = j :=
  TauCeti.extremelyAmenable_iff_of_hasBasis H.hasBasis_nhds_one_fixingSubgroup
