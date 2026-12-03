/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
public import TauCeti.LowDimTopology.Heegaard.JoinBasepoints
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
public import TauCeti.LowDimTopology.Heegaard.PointStabilization
public import TauCeti.LowDimTopology.Heegaard.Stabilization

/-!
# Balanced multipointed Heegaard diagrams of genus `g`

A multipointed Heegaard diagram `(Σ, α, β, z₁, …, z_b)` of a closed oriented `3`-manifold of
genus `g` with `b` basepoints has `g + b - 1` curves of each kind, and each component of `Σ - α`
and each component of `Σ - β` contains exactly one basepoint. Compressing `Σ` along the
`α`-curves, or along the `β`-curves, then gives `b` spheres, one around each basepoint. This file
records these conditions on the incidence data `TauCeti.HeegaardRegionSystem`, together with the
genus: `TauCeti.HeegaardRegionSystem.IsBalanced χ g` says that

* `n + 1 = g + b`, where `n` is the number of `α`-curves (and of `β`-curves);
* the region Euler characteristics `χ` assemble to a closed surface of genus `g`:
  `∑ χ(R) - #(α ∩ β) = 2 - 2g`, the Euler measure of the whole surface;
* distinct basepoints lie in distinct components of `Σ - α` and every region lies in the
  component of `Σ - α` of some basepoint, and likewise for `Σ - β`.

The components of `Σ - α` are those of `TauCeti.HeegaardRegionSystem.SameAlphaComponent`, the
regions joined by chains across `β`-arcs. The genus is determined by the other data
(`TauCeti.HeegaardRegionSystem.IsBalanced.genus_eq`), a balanced diagram has at least one
basepoint, and its basepoints lie in distinct regions.

The whole surface `Σ` has multiplicity one at every basepoint, and in a balanced diagram it has
Maslov index `2b` at any two generators
(`TauCeti.HeegaardRegionSystem.IsBalanced.maslovIndex_one`): its Euler measure is `2 - 2g`, and
it has point measure `n = g + b - 1` at every generator. So the higher-index class of the whole
surface reflects the number of basepoints. In a genuine diagram the `b` components of `Σ - α` are
spheres with holes, each of Maslov index two
(`TauCeti.HeegaardRegionSystem.maslovIndex_alphaComponentDomain_eq_two`); on the incidence data
only their sum is forced by the conditions above, since the Euler characteristics `χ` of the
regions are not tied to the incidence of the arcs.

The moves on diagrams preserve these conditions with the expected change of genus and of the
number of basepoints:

* exchanging the two kinds of curves keeps them
  (`TauCeti.HeegaardRegionSystem.isBalanced_swap_iff`);
* a stabilization raises the genus by one, and the stabilized diagram is balanced of genus
  `g + 1` exactly when the original one is balanced of genus `g`
  (`TauCeti.HeegaardRegionSystem.isBalanced_stabilize_iff`);
* adding a basepoint inside a small `α`-circle and a small `β`-circle in any region keeps the genus
  and raises the number of basepoints by one, and again the converse holds
  (`TauCeti.HeegaardRegionSystem.isBalanced_addBasepoint_iff`): the disc bounded by the new
  `α`-circle is a new component of `Σ - α` containing only the new basepoint, and the remainder
  of the region joins the component of the old basepoint it lay in;
* joining the `b` basepoint regions by tubes gives a singly pointed diagram of genus
  `n = g + b - 1`, the diagram of `Y # (b - 1)(S¹ × S²)`
  (`TauCeti.HeegaardRegionSystem.IsBalanced.joinBasepoints`).

The genus-one diagrams of the lens spaces (`TauCeti.HeegaardRegionSystem.isBalanced_lensSpace`)
and of `S¹ × S²` (`TauCeti.HeegaardRegionSystem.isBalanced_circleTimesSphere`) are balanced of
genus one with one basepoint. The latter is balanced wherever its basepoint lies, although it is
weakly admissible only with the basepoint in the annulus
(`TauCeti.HeegaardRegionSystem.weaklyAdmissible_circleTimesSphere_iff`): being balanced is a
condition on the topology of the diagram, and admissibility is a further condition on its
periodic domains.

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsBalanced`: a multipointed Heegaard diagram of genus `g`.

## Main results

* `TauCeti.HeegaardRegionSystem.IsBalanced.genus_eq`: the genus is `n + 1 - b`.
* `TauCeti.HeegaardRegionSystem.IsBalanced.basepoint_injective`: the basepoints lie in distinct
  regions.
* `TauCeti.HeegaardRegionSystem.IsBalanced.maslovIndex_one`: the whole surface has Maslov index
  `2b`.
* `TauCeti.HeegaardRegionSystem.isBalanced_swap_iff`,
  `TauCeti.HeegaardRegionSystem.isBalanced_stabilize_iff`,
  `TauCeti.HeegaardRegionSystem.isBalanced_addBasepoint_iff` and
  `TauCeti.HeegaardRegionSystem.IsBalanced.joinBasepoints`: the moves on diagrams.
* `TauCeti.HeegaardRegionSystem.isBalanced_lensSpace` and
  `TauCeti.HeegaardRegionSystem.isBalanced_circleTimesSphere`: the genus-one examples.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §3,
  opening paragraph (multipointed Heegaard diagrams of genus `g` with `g + b - 1` curves of each
  kind and one basepoint in each component of `Σ - α` and of `Σ - β`), and §10 (a multipointed
  diagram of `Y` as a singly pointed diagram of `Y # (b - 1)(S¹ × S²)`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (balanced multipointed Heegaard
  diagrams).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

open Function

section Definition

variable [Fintype Point] [Fintype Region] [Fintype Basepoint]

variable (H) in
/-- **A multipointed Heegaard diagram of genus `g`.** The region system `H`, with region Euler
characteristics `χ`, is a balanced diagram of a closed surface of genus `g` with `b` basepoints:
it has `n = g + b - 1` curves of each kind, the Euler measure `∑ χ(R) - #(α ∩ β)` of the whole
surface is `2 - 2g`, and each component of `Σ - α` and each component of `Σ - β` contains exactly
one basepoint. -/
structure IsBalanced (χ : Region → ℤ) (g : ℕ) : Prop where
  /-- There are `g + b - 1` curves of each kind. -/
  add_one_eq_add_card : n + 1 = g + Fintype.card Basepoint
  /-- The Euler measure `∑ χ(R) - #(α ∩ β)` of the whole surface is `2 - 2g`. -/
  sum_sub_card_eq : ∑ r, χ r - Fintype.card Point = 2 - 2 * (g : ℤ)
  /-- Distinct basepoints lie in distinct components of `Σ - α`. -/
  eq_of_sameAlphaComponent :
    ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z'
  /-- Every region lies in the component of `Σ - α` of a basepoint. -/
  exists_sameAlphaComponent : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)
  /-- Distinct basepoints lie in distinct components of `Σ - β`. -/
  eq_of_sameBetaComponent :
    ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z'
  /-- Every region lies in the component of `Σ - β` of a basepoint. -/
  exists_sameBetaComponent : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)

variable {χ : Region → ℤ} {g : ℕ}

/-- The conditions defining a balanced diagram of genus `g`, as a conjunction. -/
theorem isBalanced_iff : H.IsBalanced χ g ↔
    n + 1 = g + Fintype.card Basepoint ∧ ∑ r, χ r - Fintype.card Point = 2 - 2 * (g : ℤ) ∧
      (∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z') ∧
      (∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) ∧
      (∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z') ∧
      ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z) :=
  ⟨fun h => ⟨h.add_one_eq_add_card, h.sum_sub_card_eq, h.eq_of_sameAlphaComponent,
    h.exists_sameAlphaComponent, h.eq_of_sameBetaComponent, h.exists_sameBetaComponent⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

namespace IsBalanced

variable (hH : H.IsBalanced χ g)
include hH

/-- The genus of a balanced diagram is determined by the numbers of curves and of basepoints. -/
theorem genus_eq : g = n + 1 - Fintype.card Basepoint := by
  have := hH.add_one_eq_add_card
  omega

/-- The basepoints of a balanced diagram lie in distinct regions. -/
theorem basepoint_injective : Injective H.basepoint := fun z z' h =>
  hH.eq_of_sameAlphaComponent z z' (h ▸ .refl _)

/-- A balanced diagram has a basepoint, in the component of `Σ - α` of any region. -/
theorem nonempty_basepoint : Nonempty Basepoint :=
  have ⟨r⟩ := H.regionNonempty
  have ⟨z, _⟩ := hH.exists_sameAlphaComponent r
  ⟨z⟩

/-- A balanced diagram of genus `g` has at least `g` curves of each kind. -/
theorem genus_le : g ≤ n := by
  have := hH.add_one_eq_add_card
  have : 0 < Fintype.card Basepoint := Fintype.card_pos_iff.mpr hH.nonempty_basepoint
  omega

/-- **The whole surface of a balanced diagram has Maslov index `2b`.** Its Euler measure is
`2 - 2g` and its point measure at every generator is `n = g + b - 1`. -/
theorem maslovIndex_one [DecidableEq Region] (x y : H.Generator) :
    H.maslovIndex χ x y 1 = 2 * Fintype.card Basepoint := by
  have h₁ : ∑ r, (χ r : ℚ) - Fintype.card Point = 2 - 2 * g := by
    exact_mod_cast hH.sum_sub_card_eq
  have h₂ : (n : ℚ) + 1 = g + Fintype.card Basepoint := by exact_mod_cast hH.add_one_eq_add_card
  rw [H.maslovIndex_one χ x y]
  linarith

end IsBalanced

/-! ### Exchanging the two kinds of curves -/

/-- Exchanging the two kinds of curves preserves balancedness and the genus. -/
theorem IsBalanced.swap (hH : H.IsBalanced χ g) : H.swap.IsBalanced χ g where
  add_one_eq_add_card := hH.add_one_eq_add_card
  sum_sub_card_eq := hH.sum_sub_card_eq
  eq_of_sameAlphaComponent z z' h := hH.eq_of_sameBetaComponent z z' (by simpa using h)
  exists_sameAlphaComponent r := by simpa using hH.exists_sameBetaComponent r
  eq_of_sameBetaComponent z z' h := hH.eq_of_sameAlphaComponent z z' (by simpa using h)
  exists_sameBetaComponent r := by simpa using hH.exists_sameAlphaComponent r

/-- The diagram with the two kinds of curves exchanged is balanced of genus `g` exactly when the
original one is. -/
@[simp]
theorem isBalanced_swap_iff : H.swap.IsBalanced χ g ↔ H.IsBalanced χ g :=
  ⟨fun h => H.swap_swap ▸ h.swap, IsBalanced.swap⟩

end Definition

/-! ### Stabilization -/

section Stabilize

variable (r₀ : Region)

/-- The new `β`-arc of a stabilization has the region `r₀` on both sides, so the components of
`Σ - α` are unchanged. -/
@[simp]
theorem sameAlphaComponent_stabilize_iff {r r' : Region} :
    (H.stabilize r₀).SameAlphaComponent r r' ↔ H.SameAlphaComponent r r' := by
  refine ⟨fun h => h.map (f := id) ?_, fun h => h.map (f := id) fun p => ?_⟩
  · rintro (p | -)
    · simpa using H.sameAlphaComponent_betaLeft_betaRight p
    · simpa using SameAlphaComponent.refl (H := H) r₀
  · simpa using (H.stabilize r₀).sameAlphaComponent_betaLeft_betaRight (Sum.inl p)

/-- The new `α`-arc of a stabilization has the region `r₀` on both sides, so the components of
`Σ - β` are unchanged. -/
@[simp]
theorem sameBetaComponent_stabilize_iff {r r' : Region} :
    (H.stabilize r₀).SameBetaComponent r r' ↔ H.SameBetaComponent r r' := by
  refine ⟨fun h => h.map (f := id) ?_, fun h => h.map (f := id) fun p => ?_⟩
  · rintro (p | -)
    · simpa using H.sameBetaComponent_alphaLeft_alphaRight p
    · simpa using SameBetaComponent.refl (H := H) r₀
  · simpa using (H.stabilize r₀).sameBetaComponent_alphaLeft_alphaRight (Sum.inl p)

variable [Fintype Point] [Fintype Region] [Fintype Basepoint] [DecidableEq Region]
  {χ : Region → ℤ} {g : ℕ}

/-- **Stabilization raises the genus by one.** The stabilized diagram is balanced of genus
`g + 1` exactly when the original one is balanced of genus `g`: it has one more curve of each
kind, its Euler measure drops by two, and its components and basepoints are those of the original
diagram. -/
@[simp]
theorem isBalanced_stabilize_iff :
    (H.stabilize r₀).IsBalanced (stabilizeEuler χ r₀) (g + 1) ↔ H.IsBalanced χ g := by
  simp only [isBalanced_iff, sum_stabilizeEuler_sub_card, stabilize_basepoint,
    sameAlphaComponent_stabilize_iff, sameBetaComponent_stabilize_iff]
  refine and_congr (by omega) (and_congr ?_ Iff.rfl)
  push_cast
  constructor <;> intro h <;> linarith

end Stabilize

/-! ### Adding a basepoint -/

section AddBasepoint

variable (r₀ : Region)

/-- Every region of the diagram with an added basepoint lies in the component of `Σ - α` of an
old basepoint or of the new one, when every old region lay in the component of an old
basepoint. -/
private theorem exists_sameAlphaComponent_addBasepoint
    (h : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) (r : Region ⊕ Fin 3) :
    ∃ z, (H.addBasepoint r₀).SameAlphaComponent r ((H.addBasepoint r₀).basepoint z) := by
  have hold (r : Region) :
      ∃ z, (H.addBasepoint r₀).SameAlphaComponent (Sum.inl r)
        ((H.addBasepoint r₀).basepoint z) :=
    have ⟨z, hz⟩ := h r
    ⟨Sum.inl z, by simpa using hz⟩
  rcases r with r | k
  · exact hold r
  · fin_cases k
    · exact ⟨Sum.inr (), by simp [sameAlphaComponent_addBasepoint_lens_iff]⟩
    · obtain ⟨z, hz⟩ := hold r₀
      exact ⟨z, .trans (by simpa using
        (H.addBasepoint r₀).sameAlphaComponent_betaLeft_betaRight (Sum.inr 1)) hz⟩
    · exact ⟨Sum.inr (), by simp [sameAlphaComponent_addBasepoint_lens_iff]⟩

/-- Every region of the diagram with an added basepoint lies in the component of `Σ - β` of an
old basepoint or of the new one, when every old region lay in the component of an old
basepoint. -/
private theorem exists_sameBetaComponent_addBasepoint
    (h : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) (r : Region ⊕ Fin 3) :
    ∃ z, (H.addBasepoint r₀).SameBetaComponent r ((H.addBasepoint r₀).basepoint z) := by
  have hold (r : Region) :
      ∃ z, (H.addBasepoint r₀).SameBetaComponent (Sum.inl r)
        ((H.addBasepoint r₀).basepoint z) :=
    have ⟨z, hz⟩ := h r
    ⟨Sum.inl z, by simpa using hz⟩
  rcases r with r | k
  · exact hold r
  · fin_cases k
    · obtain ⟨z, hz⟩ := hold r₀
      exact ⟨z, .trans (by simpa using
        (H.addBasepoint r₀).sameBetaComponent_alphaLeft_alphaRight (Sum.inr 0)) hz⟩
    · exact ⟨Sum.inr (), by simp [sameBetaComponent_addBasepoint_lens_iff]⟩
    · exact ⟨Sum.inr (), by simp [sameBetaComponent_addBasepoint_lens_iff]⟩

variable [Fintype Point] [Fintype Region] [Fintype Basepoint] [DecidableEq Region]
  {χ : Region → ℤ} {g : ℕ}

/-- **Adding a basepoint keeps the genus.** The diagram with a basepoint added inside a small
`α`-circle and a small `β`-circle in the region `r₀` is balanced of genus `g` exactly when the
original one is. It has one more curve of each kind and one more basepoint. The two crescents and
the lens are discs and `r₀` loses a disc, while the two new points are added, so the Euler measure
is unchanged. The disc bounded by the new `α`-circle, the lens and the `α`-crescent, is a new
component of `Σ - α` containing only the new basepoint, and the `β`-crescent joins the component
of `r₀`; symmetrically for `Σ - β`. -/
@[simp]
theorem isBalanced_addBasepoint_iff :
    (H.addBasepoint r₀).IsBalanced (addBasepointEuler χ r₀) g ↔ H.IsBalanced χ g := by
  have heuler : ∑ r, addBasepointEuler χ r₀ r - Fintype.card (Point ⊕ Fin 2) =
      ∑ r, χ r - Fintype.card Point := by
    simp only [Fintype.sum_sum_type, addBasepointEuler_inl, addBasepointEuler_inr,
      Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul, Fintype.card_sum,
      Nat.cast_add]
    ring
  constructor
  · intro h
    refine ⟨by simpa [← add_assoc] using h.add_one_eq_add_card, heuler ▸ h.sum_sub_card_eq,
      fun z z' hz => Sum.inl_injective <| h.eq_of_sameAlphaComponent _ _ (by simpa using hz),
      fun r => ?_, fun z z' hz => Sum.inl_injective <| h.eq_of_sameBetaComponent _ _
        (by simpa using hz), fun r => ?_⟩
    · obtain ⟨z | z, hz⟩ := h.exists_sameAlphaComponent (Sum.inl r)
      · exact ⟨z, by simpa using hz⟩
      · simp [sameAlphaComponent_addBasepoint_lens_iff] at hz
    · obtain ⟨z | z, hz⟩ := h.exists_sameBetaComponent (Sum.inl r)
      · exact ⟨z, by simpa using hz⟩
      · simp [sameBetaComponent_addBasepoint_lens_iff] at hz
  · intro h
    refine ⟨by simpa [← add_assoc] using h.add_one_eq_add_card, heuler ▸ h.sum_sub_card_eq,
      ?_, exists_sameAlphaComponent_addBasepoint r₀ h.exists_sameAlphaComponent, ?_,
      exists_sameBetaComponent_addBasepoint r₀ h.exists_sameBetaComponent⟩
    · rintro (z | u) (z' | u') hz
      · simpa using h.eq_of_sameAlphaComponent z z' (by simpa using hz)
      · simp [sameAlphaComponent_addBasepoint_lens_iff] at hz
      · simpa [sameAlphaComponent_addBasepoint_lens_iff] using hz.symm
      · rfl
    · rintro (z | u) (z' | u') hz
      · simpa using h.eq_of_sameBetaComponent z z' (by simpa using hz)
      · simp [sameBetaComponent_addBasepoint_lens_iff] at hz
      · simpa [sameBetaComponent_addBasepoint_lens_iff] using hz.symm
      · rfl

end AddBasepoint

/-! ### Joining the basepoints -/

section JoinBasepoints

variable [Fintype Point] [Fintype Region] [Fintype Basepoint] [Nonempty Basepoint]
  {χ : Region → ℤ} {g : ℕ}

/-- **The singly pointed diagram of `Y # (b - 1)(S¹ × S²)`.** Joining the `b` basepoint regions of
a balanced diagram of genus `g` by `b - 1` tubes gives a balanced singly pointed diagram of genus
`n = g + b - 1`, with the Euler characteristics of
`TauCeti.HeegaardRegionSystem.joinedEuler`: every region lies in the component of `Σ - α`, and in
the component of `Σ - β`, of the joined region. -/
theorem IsBalanced.joinBasepoints (hH : H.IsBalanced χ g) :
    H.joinBasepoints.IsBalanced (H.joinedEuler χ) n where
  add_one_eq_add_card := by simp
  sum_sub_card_eq := H.sum_joinedEuler_sub_card_eq hH.basepoint_injective hH.sum_sub_card_eq
    hH.add_one_eq_add_card
  eq_of_sameAlphaComponent _ _ _ := rfl
  exists_sameAlphaComponent s := by
    obtain ⟨r, rfl⟩ := H.joinRegion_surjective s
    obtain ⟨z, hz⟩ := hH.exists_sameAlphaComponent r
    refine ⟨(), ?_⟩
    simpa using hz.map (f := H.joinRegion) (H' := H.joinBasepoints)
      H.joinBasepoints.sameAlphaComponent_betaLeft_betaRight
  eq_of_sameBetaComponent _ _ _ := rfl
  exists_sameBetaComponent s := by
    obtain ⟨r, rfl⟩ := H.joinRegion_surjective s
    obtain ⟨z, hz⟩ := hH.exists_sameBetaComponent r
    refine ⟨(), ?_⟩
    simpa using hz.map (f := H.joinRegion) (H' := H.joinBasepoints)
      H.joinBasepoints.sameBetaComponent_alphaLeft_alphaRight

end JoinBasepoints

/-! ### Genus-one examples -/

section LensSpace

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p}

/-- The torus cut along the `α`-curve of the lens space diagram is one annulus: consecutive
regions `R_{j-1}` and `R_j` lie on the two sides of the `β`-arc starting at `x_j`. -/
theorem sameAlphaComponent_lensSpace (s t : ZMod p) : (lensSpace p q r).SameAlphaComponent s t := by
  have key (k : ℕ) : (lensSpace p q r).SameAlphaComponent (t + k) t := by
    induction k with
    | zero => simp [SameAlphaComponent.refl]
    | succ k ih =>
      refine .trans ?_ ih
      have h := (lensSpace p q r).sameAlphaComponent_betaLeft_betaRight (t + k + 1)
      simp only [lensSpace_betaLeft, lensSpace_betaRight, add_sub_cancel_right] at h
      simpa [← add_assoc] using h.symm
  simpa using key (s - t).val

/-- The torus cut along the `β`-curve of the lens space diagram is one annulus: the regions `R_j`
and `R_{j-q}` lie on the two sides of the `α`-arc starting at `x_j`, and `q` is a unit. -/
theorem sameBetaComponent_lensSpace (s t : ZMod p) : (lensSpace p q r).SameBetaComponent s t := by
  have key (k : ℕ) : (lensSpace p q r).SameBetaComponent (t - k * q) t := by
    induction k with
    | zero => simp [SameBetaComponent.refl]
    | succ k ih =>
      refine .trans ?_ ih
      have h := (lensSpace p q r).sameBetaComponent_alphaLeft_alphaRight (t - k * q)
      simp only [lensSpace_alphaLeft, lensSpace_alphaRight] at h
      convert h.symm using 1
      push_cast
      ring
  convert key ((t - s) * ↑q⁻¹).val using 1
  simp [mul_assoc]

/-- **The lens space diagrams are balanced of genus one.** With all region Euler characteristics
one, `∑ χ(R) - #(α ∩ β) = p - p = 0`, and each of `Σ - α` and `Σ - β` is a single annulus
containing the basepoint. -/
theorem isBalanced_lensSpace : (lensSpace p q r).IsBalanced 1 1 where
  add_one_eq_add_card := by simp
  sum_sub_card_eq := by simp [ZMod.card]
  eq_of_sameAlphaComponent _ _ _ := rfl
  exists_sameAlphaComponent s := ⟨(), sameAlphaComponent_lensSpace s _⟩
  eq_of_sameBetaComponent _ _ _ := rfl
  exists_sameBetaComponent s := ⟨(), sameBetaComponent_lensSpace s _⟩

end LensSpace

/-- **The `S¹ × S²` diagrams are balanced of genus one.** With Euler characteristic zero for the
annulus and one for the two bigons, `∑ χ(R) - #(α ∩ β) = 2 - 2 = 0`, and each of `Σ - α` and
`Σ - β` is a single annulus containing all three regions, whichever region holds the basepoint. -/
theorem isBalanced_circleTimesSphere (r : Fin 3) :
    (circleTimesSphere r).IsBalanced ![0, 1, 1] 1 := by
  -- The two sides of the `β`-arcs join the annulus to both bigons, and so do those of the
  -- `α`-arcs.
  have hα (s : Fin 3) : (circleTimesSphere r).SameAlphaComponent s 0 := by
    have h₀ := (circleTimesSphere r).sameAlphaComponent_betaLeft_betaRight 0
    have h₁ := (circleTimesSphere r).sameAlphaComponent_betaLeft_betaRight 1
    simp only [circleTimesSphere_betaLeft, circleTimesSphere_betaRight] at h₀ h₁
    fin_cases s
    · rfl
    · simpa using h₀.symm
    · simpa using h₁
  have hβ (s : Fin 3) : (circleTimesSphere r).SameBetaComponent s 0 := by
    have h₀ := (circleTimesSphere r).sameBetaComponent_alphaLeft_alphaRight 0
    have h₁ := (circleTimesSphere r).sameBetaComponent_alphaLeft_alphaRight 1
    simp only [circleTimesSphere_alphaLeft, circleTimesSphere_alphaRight] at h₀ h₁
    fin_cases s
    · rfl
    · simpa using h₀
    · simpa using h₁.symm
  exact
    { add_one_eq_add_card := by simp
      sum_sub_card_eq := by simp [Fin.sum_univ_three]
      eq_of_sameAlphaComponent := fun _ _ _ => rfl
      exists_sameAlphaComponent := fun s => ⟨(), (hα s).trans (hα _).symm⟩
      eq_of_sameBetaComponent := fun _ _ _ => rfl
      exists_sameBetaComponent := fun s => ⟨(), (hβ s).trans (hβ _).symm⟩ }

end HeegaardRegionSystem

end TauCeti
