/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Elementary
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# Commutators of Eichler transvections and perfectness of the elementary orthogonal group

Let `Q` be a quadratic form with un-halved polar form `B = polar Q`, and let
`E_{u,w} x = x + B x u • w - B x w • u - (Q w * B x u) • u` be the Eichler transvection of a
singular vector `u` and a vector `w` orthogonal to it. This file computes commutators of Eichler
transvections and deduces that the elementary orthogonal group `EO(Q)`
(`QuadraticMap.elementaryOrthogonalGroup Q`), the group they generate, is perfect when the polar
form is nondegenerate, `Q` has Witt index at least two and the dimension is at least five.

**Commutator formulas.** An isometry `g` conjugates `E_{u,w}` to `E_{g u, g w}`, and
`w ↦ E_{u,w}` is additive. So if `g` fixes `u`, then `⁅g, E_{u,w}⁆ = E_{u, g w - w}`
(`QuadraticMap.commutatorElement_transvection_of_apply_eq`). For `g = E_{v,z}` with `u`
orthogonal to `v` and `z` this reads

`⁅E_{v,z}, E_{u,w}⁆ = E_{u, B w v • z - B w z • v - (Q z * B w v) • v}`

(`QuadraticMap.commutatorElement_transvection_transvection`), the Chevalley commutator formula
for the root subgroups of two orthogonal singular vectors. Both hold over any commutative ring.

**Transvections that are products of commutators.** Let `u` be singular, and suppose that the
orthogonal complement of `u` contains a singular `v`, a vector `v'` with `B v v' = 1`, and two
vectors `a`, `b` orthogonal to `v` and `v'` with `B a b = 1`. Then every `E_{u,x}` lies in the
derived subgroup `⁅EO(Q), EO(Q)⁆`
(`QuadraticMap.transvection_mem_commutator_elementaryOrthogonalGroup`). Indeed, after replacing
`v'` by the singular vector `v' - Q v' • v`:

* `E_{u, c • v} = ⁅E_{v,a}, E_{u, -c • b}⁆`, and likewise with `v'` in place of `v`;
* for `z` orthogonal to `u` and `v`, the formula gives
  `⁅E_{v,z}, E_{u,v'}⁆ = E_{u, z - (B v' z + Q z) • v}`, so `E_{u,z}` is this commutator times
  `E_{u, (B v' z + Q z) • v}`;
* every `x` orthogonal to `u` is `z + B x v • v'` with `z` orthogonal to `u` and `v`.

No field, nondegeneracy or invertibility of `2` is used.

**Perfectness.** Over a field, let `B` be nondegenerate, let `Q` vanish on a subspace `W` of
dimension at least two, and let the space have dimension at least five. Take independent vectors
`e₁`, `e₂` of `W`, a vector `p` orthogonal to `e₁` with `B e₂ p = 1`, and a vector `q` with
`B e₁ q = 1`. A vector outside the span of `e₁`, `e₂`, `p` and `q` can be made orthogonal to
`e₁`, `e₂` and `p` without becoming a multiple of `e₁`; call the result `a`. Some vector
orthogonal to `e₁` pairs to one with `a`, and making it orthogonal to `e₂` and `p` gives `b`. So
`u = e₁`, `v = e₂`, `v' = p`, `a` and `b` form a configuration as above. The elementary orthogonal
group is transitive on the nonzero singular vectors
(`QuadraticMap.exists_mem_elementaryOrthogonalGroup_apply_eq`), and it normalizes its derived
subgroup, so every Eichler transvection is a product of commutators:
`commutator (elementaryOrthogonalGroup Q) = ⊤`
(`QuadraticMap.commutator_elementaryOrthogonalGroup_eq_top`).

Perfectness is one of the hypotheses of Iwasawa's criterion for the simplicity of `EO(Q)` modulo
its centre. The hypotheses here hold for the nondegenerate quadratic forms of dimension `2r + 1`
and Witt index `r ≥ 2` in odd characteristic, and in any characteristic for those of dimension
`2r ≥ 6` and Witt index `r` or `r - 1`. Classically the bound on the dimension is needed: in
dimension four and Witt index two, `EO(Q)` is a central product of two copies of `SL₂(K)`, which
is not perfect when `K` has two or three elements. That is not proved here.

## Main results

* `QuadraticMap.commutatorElement_transvection_of_apply_eq`: `⁅g, E_{u,w}⁆ = E_{u, g w - w}` for
  an isometry `g` fixing `u`.
* `QuadraticMap.commutatorElement_transvection_transvection`: the commutator of the Eichler
  transvections of two orthogonal singular vectors.
* `QuadraticMap.transvection_mem_commutator_elementaryOrthogonalGroup`: the criterion for
  `E_{u,x}` to be a product of commutators of the elementary orthogonal group.
* `QuadraticMap.commutator_elementaryOrthogonalGroup_eq_top`: the elementary orthogonal group is
  perfect when the polar form is nondegenerate, `Q` vanishes on a subspace of dimension at least
  two, and the space has dimension at least five.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
* L. C. Grove, *Classical Groups and Geometric Algebra* (2002), Chapters 6 and 14.
* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Springer (1952).
-/

public section

open TauCeti.QuadraticMap Module

open scoped commutatorElement

namespace QuadraticMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
  {u v v' w z a b x : M}

/-- **The commutator of an isometry with an Eichler transvection.** If the isometry `g` fixes the
singular vector `u`, then `⁅g, E_{u,w}⁆ = E_{u, g w - w}`. -/
theorem commutatorElement_transvection_of_apply_eq (hu : Q u = 0) (huw : polar Q u w = 0)
    {g : M ≃ₗ[R] M} (hg : g ∈ orthogonalGroup Q) (hgu : g u = u) :
    ⁅g, transvection Q hu huw⁆ = transvection Q (w := g w - w) hu (by
      rw [polar_sub_right, huw, sub_zero, ← hgu, polar_apply_of_mem_orthogonalGroup hg, huw]) := by
  have hugw : polar Q u (g w) = 0 := by
    rw [← hgu, polar_apply_of_mem_orthogonalGroup hg, huw]
  rw [commutatorElement_def, transvection_conj hu huw hg, ← transvection_neg hu huw]
  simp only [hgu, sub_eq_add_neg, transvection_add hu hugw (w' := -w) (by simpa using huw)]

/-- **The commutator formula for Eichler transvections.** Let `u` and `v` be singular, `w`
orthogonal to `u` and `z` orthogonal to `v`. If `u` is orthogonal to `v` and to `z`, then
`⁅E_{v,z}, E_{u,w}⁆ = E_{u, B w v • z - B w z • v - (Q z * B w v) • v}`, where `B = polar Q`. -/
theorem commutatorElement_transvection_transvection (hu : Q u = 0) (huw : polar Q u w = 0)
    (hv : Q v = 0) (hvz : polar Q v z = 0) (huv : polar Q u v = 0) (huz : polar Q u z = 0) :
    ⁅transvection Q hv hvz, transvection Q hu huw⁆ =
      transvection Q (w := polar Q w v • z - polar Q w z • v - (Q z * polar Q w v) • v) hu (by
        simp [polar_sub_right, polar_smul_right, huv, huz]) := by
  have hgu : transvection Q hv hvz u = u := by
    rw [transvection_apply, huv, huz]
    module
  rw [commutatorElement_transvection_of_apply_eq hu huw (transvection_mem_orthogonalGroup hv hvz)
    hgu]
  simp only [transvection_apply, add_sub_cancel_left, add_sub_assoc]

/-- If `u` and `v` are singular and orthogonal, and `a`, `b` are orthogonal to both with
`B a b = 1`, then `E_{u, c • v}` is the commutator `⁅E_{v,a}, E_{u, -c • b}⁆`. -/
private theorem transvection_smul_mem_commutator (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 0) (hua : polar Q u a = 0) (hub : polar Q u b = 0)
    (hva : polar Q v a = 0) (hvb : polar Q v b = 0) (hab : polar Q a b = 1) (c : R) :
    transvection Q (w := c • v) hu (by rw [polar_smul_right, huv, smul_zero]) ∈
      ⁅elementaryOrthogonalGroup Q, elementaryOrthogonalGroup Q⁆ := by
  have hub' : polar Q u (-c • b) = 0 := by rw [polar_smul_right, hub, smul_zero]
  have key := commutatorElement_transvection_transvection hu hub' hv hva huv hua
  have hw : polar Q (-c • b) v • a - polar Q (-c • b) a • v - (Q a * polar Q (-c • b) v) • v
      = c • v := by
    simp [polar_smul_left, polar_comm Q b v, hvb, polar_comm Q b a, hab]
  simp only [hw] at key
  rw [← key]
  exact Subgroup.commutator_mem_commutator (transvection_mem_elementaryOrthogonalGroup hv hva)
    (transvection_mem_elementaryOrthogonalGroup hu hub')

/-- In the situation of `transvection_smul_mem_commutator`, let moreover `v'` be orthogonal to `u`
with `B v' v = 1`. Then `E_{u,z}` is a product of commutators for every `z` orthogonal to `u` and
`v`: it is `⁅E_{v,z}, E_{u,v'}⁆` times `E_{u, (B v' z + Q z) • v}`. -/
private theorem transvection_mem_commutator_of_polar_eq_zero (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 0) (huv' : polar Q u v' = 0) (hv'v : polar Q v' v = 1)
    (hua : polar Q u a = 0) (hub : polar Q u b = 0) (hva : polar Q v a = 0)
    (hvb : polar Q v b = 0) (hab : polar Q a b = 1) (huz : polar Q u z = 0)
    (hvz : polar Q v z = 0) :
    transvection Q hu huz ∈ ⁅elementaryOrthogonalGroup Q, elementaryOrthogonalGroup Q⁆ := by
  have h₁ : ⁅transvection Q hv hvz, transvection Q hu huv'⁆ ∈
      ⁅elementaryOrthogonalGroup Q, elementaryOrthogonalGroup Q⁆ :=
    Subgroup.commutator_mem_commutator (transvection_mem_elementaryOrthogonalGroup hv hvz)
      (transvection_mem_elementaryOrthogonalGroup hu huv')
  rw [commutatorElement_transvection_transvection hu huv' hv hvz huv huz] at h₁
  have h₂ := mul_mem h₁
    (transvection_smul_mem_commutator hu hv huv hua hub hva hvb hab (polar Q v' z + Q z))
  rw [← transvection_add] at h₂
  have hz : polar Q v' v • z - polar Q v' z • v - (Q z * polar Q v' v) • v +
      (polar Q v' z + Q z) • v = z := by
    rw [hv'v]
    module
  simpa only [hz] using h₂

/-- `transvection_mem_commutator_elementaryOrthogonalGroup` when `v'` is singular: every `x`
orthogonal to `u` is `z + B x v • v'` with `z` orthogonal to `u` and `v`. -/
private theorem transvection_mem_commutator_of_map_eq_zero (hu : Q u = 0)
    (hux : polar Q u x = 0) (hv : Q v = 0) (hv' : Q v' = 0) (hvv' : polar Q v v' = 1)
    (huv : polar Q u v = 0) (huv' : polar Q u v' = 0) (hua : polar Q u a = 0)
    (hub : polar Q u b = 0) (hva : polar Q v a = 0) (hvb : polar Q v b = 0)
    (hv'a : polar Q v' a = 0) (hv'b : polar Q v' b = 0) (hab : polar Q a b = 1) :
    transvection Q hu hux ∈ ⁅elementaryOrthogonalGroup Q, elementaryOrthogonalGroup Q⁆ := by
  have hv'v : polar Q v' v = 1 := by rw [polar_comm, hvv']
  have huz : polar Q u (x - polar Q x v • v') = 0 := by
    simp [polar_sub_right, polar_smul_right, hux, huv']
  have hvz : polar Q v (x - polar Q x v • v') = 0 := by
    simp [polar_sub_right, polar_smul_right, hvv', polar_comm Q v x]
  have h := mul_mem
    (transvection_mem_commutator_of_polar_eq_zero hu hv huv huv' hv'v hua hub hva hvb hab huz hvz)
    (transvection_smul_mem_commutator hu hv' huv' hua hub hv'a hv'b hab (polar Q x v))
  rw [← transvection_add] at h
  simpa only [sub_add_cancel] using h

/-- **Eichler transvections that are products of commutators.** Let `u` be singular. Suppose that
the vectors orthogonal to `u` include a singular vector `v`, a vector `v'` with `B v v' = 1`, and
two vectors `a`, `b` orthogonal to `v` and `v'` with `B a b = 1`, where `B = polar Q`. Then every
Eichler transvection `E_{u,x}` lies in the derived subgroup of the elementary orthogonal group. -/
theorem transvection_mem_commutator_elementaryOrthogonalGroup (hu : Q u = 0)
    (hux : polar Q u x = 0) (hv : Q v = 0) (hvv' : polar Q v v' = 1)
    (huv : polar Q u v = 0) (huv' : polar Q u v' = 0) (hua : polar Q u a = 0)
    (hub : polar Q u b = 0) (hva : polar Q v a = 0) (hvb : polar Q v b = 0)
    (hv'a : polar Q v' a = 0) (hv'b : polar Q v' b = 0) (hab : polar Q a b = 1) :
    transvection Q hu hux ∈ ⁅elementaryOrthogonalGroup Q, elementaryOrthogonalGroup Q⁆ := by
  have hvv : polar Q v v = 0 := by rw [polar_self, hv, smul_zero]
  -- Replace `v'` by the singular vector `v' - Q v' • v`, which satisfies the same hypotheses.
  refine transvection_mem_commutator_of_map_eq_zero (v := v) (v' := v' - Q v' • v) hu hux hv ?_ ?_
    huv ?_ hua hub hva hvb ?_ ?_ hab
  · simp [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_smul, hv, polar_comm Q v' v,
      hvv']
  · simp [polar_sub_right, polar_smul_right, hvv', hvv]
  · simp [polar_sub_right, polar_smul_right, huv', huv]
  · simp [polar_sub_left, polar_smul_left, hv'a, hva]
  · simp [polar_sub_left, polar_smul_left, hv'b, hvb]

/-- Let `e₂` be singular and orthogonal to `e₁`, and let `p` be orthogonal to `e₁` with
`B e₂ p = 1`. Then every `y` orthogonal to `e₁` can be made orthogonal to `e₁`, `e₂` and `p` by
subtracting a combination of `p` and `e₂`. -/
private theorem exists_polar_sub_smul_sub_smul_eq_zero {e₁ e₂ p y : M} (he₂ : Q e₂ = 0)
    (he₁e₂ : polar Q e₁ e₂ = 0) (he₁p : polar Q e₁ p = 0) (he₂p : polar Q e₂ p = 1)
    (hy : polar Q e₁ y = 0) :
    ∃ s t : R, polar Q e₁ (y - s • p - t • e₂) = 0 ∧ polar Q e₂ (y - s • p - t • e₂) = 0 ∧
      polar Q p (y - s • p - t • e₂) = 0 := by
  have he₂e₂ : polar Q e₂ e₂ = 0 := by rw [polar_self, he₂, smul_zero]
  refine ⟨polar Q e₂ y, polar Q p y - polar Q e₂ y * polar Q p p, ?_, ?_, ?_⟩
  · simp [polar_sub_right, polar_smul_right, hy, he₁p, he₁e₂]
  · simp [polar_sub_right, polar_smul_right, he₂p, he₂e₂]
  · simp [polar_sub_right, polar_smul_right, polar_comm Q p e₂, he₂p]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- A subspace `W` of dimension at least two contains a nonzero `e₁` and a vector `e₂` such that a
nondegenerate polar form supplies a vector `p` dual to `e₂` and orthogonal to `e₁`, and a vector
`q` pairing to one with `e₁`. -/
private theorem exists_polar_eq_of_two_le_finrank (hQ : (polarBilin Q).Nondegenerate)
    {W : Submodule K V} (hW₂ : 2 ≤ finrank K W) :
    ∃ e₁ ∈ W, ∃ e₂ ∈ W, ∃ p q : V, e₁ ≠ 0 ∧ polar Q e₁ p = 0 ∧ polar Q e₂ p = 1 ∧
      polar Q e₁ q = 1 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hW₂
  have hli : LinearIndependent K ![(f 0 : V), (f 1 : V)] := by
    convert hf.map' W.subtype (Submodule.ker_subtype W) using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨p, hp₁, hp₂⟩ := hQ.1.exists_apply_eq_and_apply_eq_of_linearIndependent hli 0 1
  obtain ⟨q, hq₁, -⟩ := hQ.1.exists_apply_eq_and_apply_eq_of_linearIndependent hli 1 0
  exact ⟨f 0, (f 0).property, f 1, (f 1).property, p, q, hli.ne_zero 0, hp₁, hp₂, hq₁⟩

/-- In the situation of `exists_polar_eq_of_two_le_finrank`, a vector outside the span of `e₁`,
`e₂`, `p` and `q` yields two vectors `a` and `b` orthogonal to `e₁`, `e₂` and `p` with
`B a b = 1`. -/
private theorem exists_polar_eq_one_of_notMem_span (hQ : (polarBilin Q).Nondegenerate)
    {e₁ e₂ p q y : V} (he₁ : e₁ ≠ 0) (he₂ : Q e₂ = 0) (he₁e₂ : polar Q e₁ e₂ = 0)
    (he₁p : polar Q e₁ p = 0) (he₂p : polar Q e₂ p = 1) (he₁q : polar Q e₁ q = 1)
    (hy : y ∉ Submodule.span K ({e₁, e₂, p, q} : Set V)) :
    ∃ a b : V, polar Q e₁ a = 0 ∧ polar Q e₁ b = 0 ∧ polar Q e₂ a = 0 ∧ polar Q e₂ b = 0 ∧
      polar Q p a = 0 ∧ polar Q p b = 0 ∧ polar Q a b = 1 := by
  -- Make `y` orthogonal to `e₁` with `q`, then to `e₂` and `p`; the result `a` is not in `K ∙ e₁`.
  have hy₁ : polar Q e₁ (y - polar Q e₁ y • q) = 0 := by
    simp [polar_sub_right, polar_smul_right, he₁q]
  obtain ⟨s, t, ha₁, ha₂, ha₃⟩ :=
    exists_polar_sub_smul_sub_smul_eq_zero he₂ he₁e₂ he₁p he₂p hy₁
  have hli : LinearIndependent K ![e₁, y - polar Q e₁ y • q - s • p - t • e₂] := by
    refine (LinearIndependent.pair_iff' he₁).mpr fun c hc => hy ?_
    have h : y = c • e₁ + t • e₂ + s • p + polar Q e₁ y • q := by
      rw [hc]
      module
    rw [h]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  generalize y - polar Q e₁ y • q - s • p - t • e₂ = a at ha₁ ha₂ ha₃ hli
  -- Pair `a` to one with a vector `y'` orthogonal to `e₁`, and make `y'` orthogonal to `e₂`, `p`.
  obtain ⟨y', hy'₁, hy'a⟩ := hQ.1.exists_apply_eq_and_apply_eq_of_linearIndependent hli 0 1
  obtain ⟨s', t', hb₁, hb₂, hb₃⟩ :=
    exists_polar_sub_smul_sub_smul_eq_zero he₂ he₁e₂ he₁p he₂p hy'₁
  refine ⟨a, _, ha₁, hb₁, ha₂, hb₂, ha₃, hb₃, ?_⟩
  simpa [polar_sub_right, polar_smul_right, polar_comm Q a p, ha₃, polar_comm Q a e₂, ha₂]
    using hy'a

/-- If the polar form is nondegenerate, `Q` vanishes on a subspace of dimension at least two and
the space has dimension at least five, then some nonzero singular vector `u` has all its Eichler
transvections `E_{u,x}` in the derived subgroup of the elementary orthogonal group. -/
private theorem exists_forall_transvection_mem_commutator (hQ : (polarBilin Q).Nondegenerate)
    {W : Submodule K V} (hW : Q.IsTotallyIsotropic W) (hW₂ : 2 ≤ finrank K W)
    (hV : 4 < Module.rank K V) :
    ∃ (u : V) (hu : Q u = 0), u ≠ 0 ∧ ∀ (x : V) (hux : polar Q u x = 0),
      transvection Q hu hux ∈
        ⁅elementaryOrthogonalGroup Q, elementaryOrthogonalGroup Q⁆ := by
  obtain ⟨e₁, h₁, e₂, h₂, p, q, he₁, he₁p, he₂p, he₁q⟩ :=
    exists_polar_eq_of_two_le_finrank hQ hW₂
  -- Four vectors do not span a space of dimension at least five.
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Submodule.span K ({e₁, e₂, p, q} : Set V) := by
    classical
    by_contra! h
    have hrank : Module.rank K (Submodule.span K ({e₁, e₂, p, q} : Set V)) ≤ 4 := by
      have h₄ : ((({e₁, e₂, p, q} : Finset V).card : ℕ) : Cardinal) ≤ 4 :=
        mod_cast Finset.card_le_four
      have hcoe : (({e₁, e₂, p, q} : Finset V) : Set V) = {e₁, e₂, p, q} := by simp
      rw [← hcoe]
      exact (rank_span_finset_le (R := K) _).trans h₄
    rw [Submodule.eq_top_iff'.mpr h, rank_top] at hrank
    exact hrank.not_gt hV
  obtain ⟨a, b, ha₁, hb₁, ha₂, hb₂, ha₃, hb₃, hab⟩ := exists_polar_eq_one_of_notMem_span hQ he₁
    (hW.apply_eq_zero h₂) (hW.polar_eq_zero h₁ h₂) he₁p he₂p he₁q hy
  exact ⟨e₁, hW.apply_eq_zero h₁, he₁, fun x hux =>
    transvection_mem_commutator_elementaryOrthogonalGroup _ hux (hW.apply_eq_zero h₂) he₂p
      (hW.polar_eq_zero h₁ h₂) he₁p ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hab⟩

/-- **The elementary orthogonal group is perfect in Witt index at least two and dimension at least
five.** Over a field, let the polar form of `Q` be nondegenerate, let `Q` vanish on a subspace of
dimension at least two, and let the space have dimension at least five (possibly infinite). Then
the elementary orthogonal group equals its derived subgroup. -/
theorem commutator_elementaryOrthogonalGroup_eq_top (hQ : (polarBilin Q).Nondegenerate)
    {W : Submodule K V} (hW : Q.IsTotallyIsotropic W) (hW₂ : 2 ≤ finrank K W)
    (hV : 4 < Module.rank K V) : commutator (elementaryOrthogonalGroup Q) = ⊤ := by
  have hle : ⁅elementaryOrthogonalGroup Q, elementaryOrthogonalGroup Q⁆ ≤
      elementaryOrthogonalGroup Q := Subgroup.commutator_le_of_le le_rfl le_rfl
  rw [← Group.isPerfect_def, Subgroup.isPerfect_iff]
  refine le_antisymm hle (elementaryOrthogonalGroup_le_iff.mpr fun u w hu huw => ?_)
  rcases eq_or_ne u 0 with rfl | hu₀
  · have h : transvection Q hu huw = 1 := by
      ext x
      simp [transvection_apply]
    rw [h]
    exact one_mem _
  -- Move `u` to a singular vector `u₁` whose transvections are products of commutators.
  obtain ⟨u₁, hu₁, hu₁₀, hbase⟩ := exists_forall_transvection_mem_commutator hQ hW hW₂ hV
  obtain ⟨g, hg, rfl⟩ :=
    exists_mem_elementaryOrthogonalGroup_apply_eq hQ hW hW₂ hu₁ hu hu₁₀ hu₀
  have hgO := elementaryOrthogonalGroup_le_orthogonalGroup hg
  have hx : polar Q u₁ (g.symm w) = 0 := by
    rw [← polar_apply_of_mem_orthogonalGroup hgO, g.apply_symm_apply, huw]
  have hconj := transvection_conj hu₁ hx hgO
  simp only [LinearEquiv.apply_symm_apply] at hconj
  -- The conjugate `g * t * g⁻¹` of `t = E_{u₁, g⁻¹ w}` is `⁅g, t⁆ * t`.
  rw [← hconj, ← MulAut.conj_apply, conj_eq_commutatorElement_mul]
  exact mul_mem (Subgroup.commutator_mem_commutator hg (hle (hbase _ hx))) (hbase _ hx)

end Field

end QuadraticMap
