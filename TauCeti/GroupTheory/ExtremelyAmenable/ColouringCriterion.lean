/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.ExtremelyAmenable.Basic
public import TauCeti.Topology.Algebra.Group.Perm
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Algebra.Group.Action.End
import TauCeti.Topology.Algebra.MulAction.ApproximateFixedPoint
import TauCeti.Topology.Algebra.MulAction.Arrow
import TauCeti.Topology.Algebra.MulAction.Orbit.Closure
import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis

/-!
# The colouring criterion for extreme amenability

Let `G` be a topological group with arbitrarily small open subgroups, for example the automorphism
group of a countable structure, a subgroup of the permutation group of its universe. The criterion
of Kechris, Pestov and Todorcevic says that `G` is extremely amenable exactly when its coset spaces
have the following Ramsey property: for every open subgroup `V`, every colouring of `G ⧸ V` with
finitely many colours and every finite `A ⊆ G ⧸ V`, some translate `g • A` is monochromatic.

The criterion turns a statement about all compact spaces on which `G` acts into finite
combinatorics. When `G` is the automorphism group of an ultrahomogeneous structure and `V` is the
pointwise stabilizer of a finite substructure, `G ⧸ V` is the set of embeddings of the substructure,
and the colouring property becomes the Ramsey property for embeddings.

## Main results

* `TauCeti.ExtremelyAmenable.exists_smul_monochromatic`: if an extremely amenable group acts
  continuously and transitively on a discrete space, every finite colouring of the space is constant
  on some translate of any given finite set.
* `TauCeti.ExtremelyAmenable.of_forall_exists_smul_monochromatic`: conversely, a group with a basis
  of neighbourhoods of `1` consisting of subgroups `V i` is extremely amenable if the coset spaces
  `G ⧸ V i` have this property.
* `TauCeti.extremelyAmenable_iff_of_hasBasis`: the equivalence, for such a basis.
* `TauCeti.extremelyAmenable_iff_forall_openSubgroup`: the equivalence for a nonarchimedean group,
  quantifying over all open subgroups.
* `Subgroup.extremelyAmenable_iff_forall_fixingSubgroup`: for a subgroup of the permutation group of
  a discrete space, it is enough to consider the pointwise stabilizers of finite sets.

## References

* A. S. Kechris, V. G. Pestov, S. Todorcevic, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), 106–189, Proposition 4.2.
-/

public section

open Topology

universe u v

namespace TauCeti

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **Monochromatic translates.** Let an extremely amenable group `G` act continuously and
transitively on a discrete space `Y`. For every colouring `c` of `Y` with finitely many colours and
every finite `A ⊆ Y`, some translate `g • A` is monochromatic. -/
theorem ExtremelyAmenable.exists_smul_monochromatic [ContinuousInv G]
    (h : ExtremelyAmenable.{u, v} G) {Y : Type v} [TopologicalSpace Y] [DiscreteTopology Y]
    [MulAction G Y] [ContinuousSMul G Y] [MulAction.IsPretransitive G Y] {κ : Type*} [Finite κ]
    (c : Y → κ) (A : Finset Y) :
    ∃ g : G, ∀ a ∈ A, ∀ b ∈ A, c (g • a) = c (g • b) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  -- the space of all colourings, with the action `(g • f) a = f (g⁻¹ • a)`
  let := arrowAction (G := G) (A := Y) (B := Fin n)
  have : ContinuousSMul G (Y → Fin n) := continuousSMul_arrowAction
  have : Nonempty (orbitClosure G (e ∘ c)) := ⟨⟨_, self_mem_orbitClosure G _⟩⟩
  -- a fixed point in the orbit closure of the given colouring is a constant colouring
  obtain ⟨f, hf⟩ := h.exists_forall_smul_eq (orbitClosure G (e ∘ c))
  have hconst : ∀ a b, (f : Y → Fin n) a = (f : Y → Fin n) b := fun a b => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G b a
    conv_lhs => rw [← hf g]
    rw [SubMulAction.val_smul, arrowAction_smul_apply, inv_smul_smul]
  -- some translate of the given colouring agrees with the constant colouring `f` on `A`
  obtain ⟨_, hg, g, rfl⟩ := mem_closure_iff.1 (mem_orbitClosure.1 f.property)
    ((A : Set Y).pi fun a => {(f : Y → Fin n) a})
    (isOpen_set_pi A.finite_toSet fun _ _ => isOpen_discrete _) fun _ _ => rfl
  have hg' : ∀ a ∈ A, e (c (g⁻¹ • a)) = (f : Y → Fin n) a := hg
  exact ⟨g⁻¹, fun a ha b hb => e.injective (by rw [hg' a ha, hg' b hb, hconst a b])⟩

/-- **The colouring criterion, sufficiency.** Let `G` have a basis of neighbourhoods of `1`
consisting of subgroups `V i`. If for every finite colouring of a coset space `G ⧸ V i` and every
finite `A ⊆ G ⧸ V i` some translate `g • A` is monochromatic, then `G` is extremely amenable, for
spaces in any universe. -/
theorem ExtremelyAmenable.of_forall_exists_smul_monochromatic {ι : Sort*} {p : ι → Prop}
    {V : ι → Subgroup G} (hV : (𝓝 (1 : G)).HasBasis p fun i => (V i : Set G))
    (h : ∀ i, p i → ∀ (k : ℕ) (c : G ⧸ V i → Fin k) (A : Finset (G ⧸ V i)),
      ∃ g : G, ∀ a ∈ A, ∀ b ∈ A, c (g • a) = c (g • b)) :
    ExtremelyAmenable.{u, v} G := by
  classical
  refine (extremelyAmenable_iff G).2 fun X _ _ _ _ _ _ => ?_
  refine exists_forall_smul_eq_iff_forall_exists_norm_sub_le.2 fun S n φ ε hε => ?_
  -- a basic subgroup `V i` that moves the values of `φ` by at most `ε / 3`
  let F : C(G, C(X, Fin n → ℝ)) := ContinuousMap.curry ⟨fun q : G × X => φ (q.1 • q.2), by fun_prop⟩
  obtain ⟨i, hi, hiV⟩ := hV.mem_iff.1
    (F.continuous.continuousAt (Metric.ball_mem_nhds (F 1) (by positivity : 0 < ε / 3)))
  have hF : ∀ w ∈ V i, ∀ y, dist (φ (w • y)) (φ y) < ε / 3 := fun w hw y => by
    simpa [F] using (ContinuousMap.dist_apply_le_dist y).trans_lt (hiV hw)
  -- a finite colouring of `X` such that `φ` varies by less than `ε / 3` on each colour class
  obtain ⟨k, q, hq⟩ : ∃ (k : ℕ) (q : X → Fin k), ∀ x y, q x = q y → dist (φ x) (φ y) < ε / 3 := by
    obtain ⟨t, -, htfin, ht⟩ :=
      (isCompact_range φ.continuous).finite_cover_balls (by positivity : 0 < ε / 3 / 2)
    have hcol : ∀ x, ∃ y : t, φ x ∈ Metric.ball (y : Fin n → ℝ) (ε / 3 / 2) := fun x => by
      simpa using ht (Set.mem_range_self x)
    choose q hq using hcol
    have : Finite t := htfin
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin t
    refine ⟨k, e ∘ q, fun x y hxy => ?_⟩
    have hy := hq y
    rw [← e.injective hxy] at hy
    exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add (hq x) hy).trans_eq (add_halves _))
  -- colour the coset of `g` by the colour of `g'⁻¹ • x₀`, for a representative `g'` of the coset
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hrep : ∀ g : G,
      dist (φ ((g : G ⧸ V i).out⁻¹ • x₀)) (φ (g⁻¹ • x₀)) < ε / 3 := fun g => by
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (V i) g
    rw [hw, mul_inv_rev, mul_smul]
    exact hF _ (inv_mem w.property) _
  obtain ⟨g, hg⟩ := h i hi k (fun a => q (a.out⁻¹ • x₀))
    ((insert 1 S).image fun s => ((s⁻¹ : G) : G ⧸ V i))
  refine ⟨g⁻¹ • x₀, fun s hs => ?_⟩
  -- the cosets of `g * s⁻¹` and `g` have the same colour
  have hsame := hq _ _ (hg _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hs))
    _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self 1 S)))
  simp only [MulAction.Quotient.smul_coe, smul_eq_mul, inv_one, mul_one] at hsame
  have hs' := hrep (g * s⁻¹)
  rw [mul_inv_rev, inv_inv, mul_smul, dist_comm] at hs'
  rw [← dist_eq_norm]
  linarith [dist_triangle4 (φ (s • g⁻¹ • x₀)) (φ (((g * s⁻¹ : G) : G ⧸ V i).out⁻¹ • x₀))
    (φ ((g : G ⧸ V i).out⁻¹ • x₀)) (φ (g⁻¹ • x₀)), hrep g]

/-- **The colouring criterion for extreme amenability**, for a topological group `G` with a basis of
neighbourhoods of `1` consisting of subgroups `V i`. The group is extremely amenable if and only if,
for every finite colouring of a coset space `G ⧸ V i` and every finite `A ⊆ G ⧸ V i`, some translate
`g • A` is monochromatic. -/
theorem extremelyAmenable_iff_of_hasBasis [IsTopologicalGroup G] {ι : Sort*} {p : ι → Prop}
    {V : ι → Subgroup G} (hV : (𝓝 (1 : G)).HasBasis p fun i => (V i : Set G)) :
    ExtremelyAmenable.{u, u} G ↔
      ∀ i, p i → ∀ (k : ℕ) (c : G ⧸ V i → Fin k) (A : Finset (G ⧸ V i)),
        ∃ g : G, ∀ a ∈ A, ∀ b ∈ A, c (g • a) = c (g • b) := by
  refine ⟨fun h i hi k c A => ?_, .of_forall_exists_smul_monochromatic hV⟩
  have := QuotientGroup.discreteTopology ((V i).isOpen_of_mem_nhds (hV.mem_of_mem hi))
  exact h.exists_smul_monochromatic c A

/-- **The colouring criterion of Kechris, Pestov and Todorcevic.** A nonarchimedean group `G`, for
example a subgroup of the permutation group of a discrete space, is extremely amenable if and only
if, for every open subgroup `V`, every finite colouring of `G ⧸ V` and every finite `A ⊆ G ⧸ V`,
some translate `g • A` is monochromatic. -/
theorem extremelyAmenable_iff_forall_openSubgroup [NonarchimedeanGroup G] :
    ExtremelyAmenable.{u, u} G ↔
      ∀ (V : OpenSubgroup G) (k : ℕ) (c : G ⧸ V.toSubgroup → Fin k)
        (A : Finset (G ⧸ V.toSubgroup)), ∃ g : G, ∀ a ∈ A, ∀ b ∈ A, c (g • a) = c (g • b) := by
  simpa using extremelyAmenable_iff_of_hasBasis (V := OpenSubgroup.toSubgroup)
    (NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup G)

end TauCeti

/-- **The colouring criterion for permutation groups.** A subgroup `H` of the permutation group of a
discrete space `M` is extremely amenable if and only if, for every finite `s ⊆ M` with pointwise
stabilizer `V` in `H`, every finite colouring of `H ⧸ V` and every finite `A ⊆ H ⧸ V`, some
translate `g • A` is monochromatic. -/
theorem Subgroup.extremelyAmenable_iff_forall_fixingSubgroup {M : Type u} [TopologicalSpace M]
    [DiscreteTopology M] (H : Subgroup (Equiv.Perm M)) :
    TauCeti.ExtremelyAmenable.{u, u} H ↔
      ∀ s : Set M, s.Finite → ∀ (k : ℕ) (c : H ⧸ fixingSubgroup H s → Fin k)
        (A : Finset (H ⧸ fixingSubgroup H s)),
        ∃ g : H, ∀ a ∈ A, ∀ b ∈ A, c (g • a) = c (g • b) :=
  TauCeti.extremelyAmenable_iff_of_hasBasis H.hasBasis_nhds_one_fixingSubgroup
