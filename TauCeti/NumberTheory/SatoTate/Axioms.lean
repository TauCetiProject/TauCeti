/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SatoTate.Hodge.Condition
public import TauCeti.NumberTheory.SatoTate.Rationality

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import TauCeti.Algebra.Group.Center
import TauCeti.NumberTheory.SatoTate.Hodge.WeightOne

/-!
# The Sato–Tate axioms and the Lefschetz condition

Fité, Kedlaya, Rotger and Sutherland single out the closed subgroups `G` of `U(d)` that can be
Sato–Tate groups of motives of weight `w` with Hodge numbers `H` by three axioms:

* (ST1) **self-duality**: `G` lies in the ambient group of the weight, the unitary symplectic group
  `USp(d)` in odd weight and the orthogonal group `O(d)` in even weight (`IsSelfDual`);
* (ST2) the **Hodge condition**: the Hodge circles of `G` topologically generate its identity
  component (`TauCeti.SatoTate.HodgeCondition`);
* (ST3) **rationality**: every mixed moment of the coefficients of `det (1 - T g)` on every
  component of `G` is an integer (`TauCeti.SatoTate.IsRational`).

A closed subgroup satisfying all three is a **Sato–Tate group** for `H` (`IsSatoTateGroup`). The
classifications of Sato–Tate groups in degrees `2`, `4` and `6` enumerate these groups up to
conjugacy in the ambient group, and this is legitimate because the predicate is invariant under
that conjugation (`isSatoTateGroup_conj_iff`). The Hodge condition and rationality are even
invariant under conjugation by all of `U(d)`, because they only see characteristic polynomials;
self-duality is not, so a `U(d)`-conjugate of a Sato–Tate group is again one exactly when it still
lies in the ambient group (`IsSatoTateGroup.conj`). Two degenerate situations are settled
here. A connected group is automatically rational, so for it the predicate is self-duality plus
the Hodge condition (`isSatoTateGroup_iff_of_preconnectedSpace`). In middle weight the Hodge
condition forces finiteness, so a Sato–Tate group is a finite subgroup of `O(d)` whose
characteristic polynomials have integer coefficients (`isSatoTateGroup_iff_of_middle`), while off
the middle weight no finite group is one (`not_isSatoTateGroup_of_finite`). The first
non-degenerate example is `USp(2) = SU(2)`, the Sato–Tate group of an elliptic curve without
complex multiplication (`isSatoTateGroup_uSpClosed_two`).

In degree `6` the classification also uses a fourth axiom, the **Lefschetz condition** (ST4),
which is never part of `IsSatoTateGroup`. The elements of `USp(d)` commuting with every matrix
that commutes with `G⁰` form the *Lefschetz group* `lefschetzGroup G`, the elements of `USp(d)`
fixing `End(ℂ^d)^{G⁰}` under conjugation; it always contains `-1`
(`neg_one_mem_lefschetzGroup`) and it contains `G⁰` as soon as `G⁰ ≤ USp(d)`. The condition
`IsLefschetz G` asks that it be exactly `G⁰`. It is invariant under conjugation by `USp(d)`
(`isLefschetz_conj_iff`), forces `-1 ∈ G⁰` (`IsLefschetz.neg_one_mem`), and holds for
`USp(2)` (`isLefschetz_uSpClosed_two`).

## Main definitions

* `TauCeti.SatoTate.IsSelfDual w G`: the self-duality axiom (ST1), `G ≤ ambient w d`.
* `TauCeti.SatoTate.IsSatoTateGroup H G`: the conjunction of the axioms (ST1), (ST2) and (ST3).
* `TauCeti.SatoTate.lefschetzGroup G`: the elements of `USp(d)` centralizing the commutant of
  `G⁰`.
* `TauCeti.SatoTate.IsLefschetz G`: the Lefschetz condition (ST4), `lefschetzGroup G = G⁰`.

## Main results

* `TauCeti.SatoTate.isSelfDual_conj_iff`, `TauCeti.SatoTate.isSatoTateGroup_conj_iff`: the axioms
  are invariant under conjugation in the ambient group.
* `TauCeti.SatoTate.IsSatoTateGroup.conj`: a `U(d)`-conjugate of a Sato–Tate group is one as soon
  as it is self-dual.
* `TauCeti.SatoTate.isSatoTateGroup_iff_of_preconnectedSpace`,
  `TauCeti.SatoTate.isSatoTateGroup_iff_of_middle`,
  `TauCeti.SatoTate.not_isSatoTateGroup_of_finite`: the predicate for connected groups, in middle
  weight, and for finite groups off the middle weight.
* `TauCeti.SatoTate.isSatoTateGroup_uSpClosed_two`: `USp(2)` is a Sato–Tate group of weight one.
* `TauCeti.SatoTate.isLefschetz_iff`, `TauCeti.SatoTate.isLefschetz_conj_iff`,
  `TauCeti.SatoTate.IsLefschetz.neg_one_mem`: the Lefschetz condition, its invariance under
  conjugation in `USp(d)`, and its consequence `-1 ∈ G⁰`.

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), §3, Definition 3.1.
* F. Fité, K. S. Kedlaya, A. V. Sutherland, *Sato–Tate groups of abelian threefolds: a
  preview of the classification*, Contemp. Math. 770 (2021), the axioms (ST1)–(ST4).
* J.-P. Serre, *Lectures on N_X(p)*, Chapman & Hall/CRC Research Notes in Mathematics 11 (2012),
  §8.2.
-/

public section

open Matrix

namespace TauCeti.SatoTate

variable {w d : ℕ}

/-! ### Self-duality -/

/-- **Self-duality**, the Sato–Tate axiom (ST1) for the weight `w`: the closed subgroup `G` lies in
the ambient group `TauCeti.SatoTate.ambient w d`, which is `USp(d)` for odd `w` and `O(d)` for
even `w`. -/
def IsSelfDual (w : ℕ) (G : ClosedSubgroup (U d)) : Prop :=
  G.toSubgroup ≤ ambient w d

/-- Self-duality, unfolded. -/
theorem isSelfDual_iff_le {G : ClosedSubgroup (U d)} :
    IsSelfDual w G ↔ G.toSubgroup ≤ ambient w d :=
  Iff.rfl

/-- In odd weight, self-duality says that `G` lies in `USp(d)`. -/
theorem isSelfDual_iff_of_odd (hw : Odd w) {G : ClosedSubgroup (U d)} :
    IsSelfDual w G ↔ G.toSubgroup ≤ USp d := by
  rw [isSelfDual_iff_le, ambient_of_odd hw]

/-- In even weight, self-duality says that `G` lies in `O(d)`. -/
theorem isSelfDual_iff_of_even (hw : Even w) {G : ClosedSubgroup (U d)} :
    IsSelfDual w G ↔ G.toSubgroup ≤ Od d := by
  rw [isSelfDual_iff_le, ambient_of_even hw]

/-- **Self-duality is invariant under conjugation in the ambient group**: if `g` lies in the
ambient group of the weight and the members of `K` are the conjugates `g x g⁻¹` of the members `x`
of `G`, then `K` is self-dual exactly when `G` is. -/
theorem isSelfDual_conj_iff {G K : ClosedSubgroup (U d)} {g : U d} (hg : g ∈ ambient w d)
    (hK : ∀ x, x ∈ K ↔ g⁻¹ * x * g ∈ G) : IsSelfDual w K ↔ IsSelfDual w G := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx' : g⁻¹ * (g * x * g⁻¹) * g ∈ G := by
      rw [show g⁻¹ * (g * x * g⁻¹) * g = x by group]
      exact hx
    rw [show x = g⁻¹ * (g * x * g⁻¹) * g by group]
    exact mul_mem (mul_mem (inv_mem hg) (h ((hK _).2 hx'))) hg
  · rw [show x = g * (g⁻¹ * x * g) * g⁻¹ by group]
    exact mul_mem (mul_mem hg (h ((hK x).1 hx))) (inv_mem hg)

/-! ### The Sato–Tate predicate -/

/-- **The Sato–Tate predicate**: a closed subgroup `G` of `U(d)` is a Sato–Tate group for the Hodge
numbers `H` of weight `w` when it satisfies the axioms (ST1) self-duality, (ST2) the Hodge
condition and (ST3) rationality of Fité–Kedlaya–Rotger–Sutherland. The LMFDB's `rational` flag is
the third field alone. -/
@[mk_iff]
structure IsSatoTateGroup (H : HodgeNumbers w d) (G : ClosedSubgroup (U d)) : Prop where
  /-- (ST1) `G` lies in the ambient group of the weight. -/
  isSelfDual : IsSelfDual w G
  /-- (ST2) The Hodge circles topologically generate the identity component. -/
  hodgeCondition : HodgeCondition H G
  /-- (ST3) Every mixed moment of the coefficients on every component is an integer. -/
  isRational : IsRational G

variable {H : HodgeNumbers w d} {G K : ClosedSubgroup (U d)}

/-- **Conjugates of Sato–Tate groups.** The Hodge condition and rationality are invariant under
conjugation by every `g ∈ U(d)`, so a conjugate of a Sato–Tate group is a Sato–Tate group as soon
as it is still self-dual. -/
theorem IsSatoTateGroup.conj (h : IsSatoTateGroup H G) (g : U d)
    (hK : ∀ x, x ∈ K ↔ g⁻¹ * x * g ∈ G) (hKs : IsSelfDual w K) : IsSatoTateGroup H K where
  isSelfDual := hKs
  hodgeCondition := (hodgeCondition_conj_iff g hK).2 h.hodgeCondition
  isRational := (isRational_conj_iff g hK).2 h.isRational

/-- **The Sato–Tate predicate is invariant under conjugation in the ambient group**: if `g` lies in
the ambient group of the weight and the members of `K` are the conjugates `g x g⁻¹` of the members
`x` of `G`, then `K` is a Sato–Tate group exactly when `G` is. -/
theorem isSatoTateGroup_conj_iff {g : U d} (hg : g ∈ ambient w d)
    (hK : ∀ x, x ∈ K ↔ g⁻¹ * x * g ∈ G) : IsSatoTateGroup H K ↔ IsSatoTateGroup H G := by
  simp only [isSatoTateGroup_iff, isSelfDual_conj_iff hg hK, hodgeCondition_conj_iff g hK,
    isRational_conj_iff g hK]

/-- **Connected Sato–Tate groups.** A connected closed subgroup is rational, so it is a Sato–Tate
group exactly when it is self-dual and satisfies the Hodge condition. -/
theorem isSatoTateGroup_iff_of_preconnectedSpace [PreconnectedSpace G.toSubgroup] :
    IsSatoTateGroup H G ↔ IsSelfDual w G ∧ HodgeCondition H G :=
  ⟨fun h ↦ ⟨h.isSelfDual, h.hodgeCondition⟩,
    fun h ↦ ⟨h.1, h.2, isRational_of_preconnectedSpace G⟩⟩

/-- **Off the middle weight no finite group is a Sato–Tate group**: if some nonzero Hodge number
`h p` has `2 p ≠ w`, as in every odd weight in positive degree, a finite closed subgroup fails the
Hodge condition. -/
theorem not_isSatoTateGroup_of_finite (hH : ∃ p : Fin (w + 1), H.h p ≠ 0 ∧ 2 * (p : ℕ) ≠ w)
    [Finite G.toSubgroup] : ¬IsSatoTateGroup H G := fun h ↦
  not_hodgeCondition_of_finite hH h.hodgeCondition

/-- **Sato–Tate groups in middle weight.** If every nonzero Hodge number `h p` has `2 p = w`, as
for the Hodge numbers of an Artin representation, the Sato–Tate groups for `H` are the finite
self-dual closed subgroups whose elements have characteristic polynomials with integer
coefficients. -/
theorem isSatoTateGroup_iff_of_middle (hH : ∀ p : Fin (w + 1), H.h p ≠ 0 → 2 * (p : ℕ) = w) :
    IsSatoTateGroup H G ↔ IsSelfDual w G ∧ Finite G.toSubgroup ∧
      ∀ (g : G.toSubgroup) (i : ℕ), ∃ z : ℤ, coeff (g : U d) i = z := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hf, hc⟩ ↦ ⟨hs, (hodgeCondition_iff_finite hH).2 hf, ?_⟩⟩
  · have := (hodgeCondition_iff_finite hH).1 h.hodgeCondition
    exact ⟨h.isSelfDual, this, (isRational_iff_of_finite G).1 h.isRational⟩
  · exact (isRational_iff_of_finite G).2 hc

/-- **`USp(2) = SU(2)` is a Sato–Tate group** for the Hodge numbers `(1, 1)` of an elliptic curve:
it is self-dual of weight one, satisfies the Hodge condition, and is rational because it is
connected. -/
theorem isSatoTateGroup_uSpClosed_two :
    IsSatoTateGroup (HodgeNumbers.weightOne 1) (uSpClosed 2) where
  isSelfDual := (isSelfDual_iff_of_odd odd_one).2 (toSubgroup_uSpClosed 2).le
  hodgeCondition := hodgeCondition_uSpClosed_two
  isRational := isRational_uSpClosed_two

/-! ### The Lefschetz condition -/

variable (G) in
/-- **The Lefschetz group** of a closed subgroup `G` of `U(d)`: the elements of `USp(d)` that
commute with every matrix commuting with the identity component `G⁰`, that is, the elements of
`USp(d)` lying in the double commutant of `G⁰`. They are the elements of `USp(d)` fixing the
algebra `End(ℂ^d)^{G⁰}` of `G⁰`-equivariant endomorphisms under conjugation. -/
def lefschetzGroup : Subgroup (U d) where
  carrier := {x | x ∈ USp d ∧ (x : Matrix (Fin d) (Fin d) ℂ) ∈
    (((↑) : U d → Matrix (Fin d) (Fin d) ℂ) ''
      G.toSubgroup.ambientConnectedComponentOfOne).centralizer.centralizer}
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, Set.mul_mem_centralizer hx.2 hy.2⟩
  one_mem' := ⟨one_mem _, Set.one_mem_centralizer⟩
  inv_mem' {x} hx := by
    refine ⟨inv_mem hx.1, fun m hm ↦ ?_⟩
    have hm' : m * (x : Matrix (Fin d) (Fin d) ℂ) = x * m := hx.2 m hm
    have hxx : ((x⁻¹ : U d) : Matrix (Fin d) (Fin d) ℂ) * x = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    have hxx' : (x : Matrix (Fin d) (Fin d) ℂ) * (x⁻¹ : U d) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    -- `m x⁻¹ = x⁻¹ (x m) x⁻¹ = x⁻¹ (m x) x⁻¹ = x⁻¹ m`.
    calc m * ((x⁻¹ : U d) : Matrix (Fin d) (Fin d) ℂ)
        = (x⁻¹ : U d) * (x * m) * (x⁻¹ : U d) := by
          rw [← mul_assoc, hxx, one_mul]
      _ = (x⁻¹ : U d) * m := by
          rw [← hm', mul_assoc, mul_assoc, hxx', mul_one]

/-- An element of `U(d)` lies in the Lefschetz group of `G` exactly when it lies in `USp(d)` and in
the double centralizer of `G⁰` in the matrix algebra. -/
theorem mem_lefschetzGroup_iff_mem_centralizer {x : U d} :
    x ∈ lefschetzGroup G ↔ x ∈ USp d ∧ (x : Matrix (Fin d) (Fin d) ℂ) ∈
      (((↑) : U d → Matrix (Fin d) (Fin d) ℂ) ''
        G.toSubgroup.ambientConnectedComponentOfOne).centralizer.centralizer :=
  Iff.rfl

/-- An element of `U(d)` lies in the Lefschetz group of `G` exactly when it lies in `USp(d)` and
commutes with every matrix commuting with all of `G⁰`. -/
theorem mem_lefschetzGroup {x : U d} :
    x ∈ lefschetzGroup G ↔ x ∈ USp d ∧ ∀ X : Matrix (Fin d) (Fin d) ℂ,
      (∀ y ∈ G.toSubgroup.ambientConnectedComponentOfOne,
        Commute (y : Matrix (Fin d) (Fin d) ℂ) X) → Commute (x : Matrix (Fin d) (Fin d) ℂ) X := by
  simp only [mem_lefschetzGroup_iff_mem_centralizer, Set.mem_centralizer_iff,
    Set.forall_mem_image, SetLike.mem_coe, commute_iff_eq]
  exact and_congr_right fun _ ↦ forall_congr' fun X ↦ imp_congr_right fun _ ↦ eq_comm

variable (G) in
/-- The Lefschetz group lies in `USp(d)`. -/
theorem lefschetzGroup_le_USp : lefschetzGroup G ≤ USp d :=
  fun _ hx ↦ (mem_lefschetzGroup.1 hx).1

/-- `-1` commutes with every matrix and lies in `USp(d)`, so it lies in every Lefschetz group. -/
@[simp]
theorem neg_one_mem_lefschetzGroup : -1 ∈ lefschetzGroup G :=
  mem_lefschetzGroup.2 ⟨by simp [mem_USp_iff, Unitary.coe_neg],
    fun X _ ↦ by simp [Unitary.coe_neg]⟩

/-- If `G⁰` lies in `USp(d)`, it lies in the Lefschetz group of `G`. -/
theorem ambientConnectedComponentOfOne_le_lefschetzGroup
    (h : G.toSubgroup.ambientConnectedComponentOfOne ≤ USp d) :
    G.toSubgroup.ambientConnectedComponentOfOne ≤ lefschetzGroup G :=
  fun x hx ↦ mem_lefschetzGroup.2 ⟨h hx, fun _ hX ↦ hX x hx⟩

variable (G) in
/-- **The Lefschetz condition**, the axiom (ST4) of Fité–Kedlaya–Sutherland: the Lefschetz group of
`G`, the subgroup of `USp(d)` fixing `End(ℂ^d)^{G⁰}`, is exactly the identity component `G⁰`. -/
def IsLefschetz : Prop :=
  lefschetzGroup G = G.toSubgroup.ambientConnectedComponentOfOne

/-- **The Lefschetz condition, unfolded**: `G` satisfies it exactly when `G⁰` lies in `USp(d)` and
every element of `USp(d)` commuting with the commutant of `G⁰` lies in `G⁰`. -/
theorem isLefschetz_iff :
    IsLefschetz G ↔ G.toSubgroup.ambientConnectedComponentOfOne ≤ USp d ∧
      lefschetzGroup G ≤ G.toSubgroup.ambientConnectedComponentOfOne := by
  refine ⟨fun h ↦ ⟨h ▸ lefschetzGroup_le_USp G, h.le⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact le_antisymm h₂ (ambientConnectedComponentOfOne_le_lefschetzGroup h₁)

/-- **The Lefschetz condition forces `-1 ∈ G⁰`**, because `-1` lies in every Lefschetz group. -/
theorem IsLefschetz.neg_one_mem (h : IsLefschetz G) :
    -1 ∈ G.toSubgroup.ambientConnectedComponentOfOne :=
  h ▸ neg_one_mem_lefschetzGroup

/-- If `G⁰` is all of `USp(d)`, then `G` satisfies the Lefschetz condition. -/
theorem isLefschetz_of_ambientConnectedComponentOfOne_eq_USp
    (h : G.toSubgroup.ambientConnectedComponentOfOne = USp d) : IsLefschetz G :=
  isLefschetz_iff.2 ⟨h.le, h ▸ lefschetzGroup_le_USp G⟩

/-- `USp(2) = SU(2)` satisfies the Lefschetz condition: it is connected. -/
theorem isLefschetz_uSpClosed_two : IsLefschetz (uSpClosed 2) := by
  have := (numComponents_eq_one_iff (uSpClosed 2)).mp numComponents_uSpClosed_two
  refine isLefschetz_of_ambientConnectedComponentOfOne_eq_USp ?_
  rw [Subgroup.ambientConnectedComponentOfOne_eq_map, Subgroup.connectedComponentOfOne_eq_top,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype, toSubgroup_uSpClosed]

/-- Conjugation by `g ∈ USp(d)` carries the Lefschetz group of `G` onto that of its conjugate
`K`. -/
theorem mem_lefschetzGroup_conj_iff {g : U d} (hg : g ∈ USp d)
    (hK : ∀ x, x ∈ K ↔ g⁻¹ * x * g ∈ G) {x : U d} :
    x ∈ lefschetzGroup K ↔ g⁻¹ * x * g ∈ lefschetzGroup G := by
  -- Conjugation by `g` is an automorphism `e` of the matrix algebra carrying the image of `G⁰`
  -- onto that of `K⁰`, hence the double commutant of the one onto that of the other.
  set e := Unitary.conjStarAlgAut ℂ (Matrix (Fin d) (Fin d) ℂ) g
  have he (y : U d) : e y = ((g * y * g⁻¹ : U d) : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, Unitary.star_eq_inv, Submonoid.coe_mul,
      Submonoid.coe_mul]
  have he_symm (y : U d) : e.symm y = ((g⁻¹ * y * g : U d) : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Unitary.conjStarAlgAut_symm_apply, ← Unitary.coe_star, Unitary.star_eq_inv,
      Submonoid.coe_mul, Submonoid.coe_mul]
  have hS : ((↑) : U d → Matrix (Fin d) (Fin d) ℂ) '' K.toSubgroup.ambientConnectedComponentOfOne =
      e '' (((↑) : U d → Matrix (Fin d) (Fin d) ℂ) ''
        G.toSubgroup.ambientConnectedComponentOfOne) := by
    ext X
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, ⟨g⁻¹ * y * g, (mem_ambientConnectedComponentOfOne_conj_iff hK).1 hy, rfl⟩, ?_⟩
      rw [he]
      congr 1
      group
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨g * y * g⁻¹, (mem_ambientConnectedComponentOfOne_conj_iff hK).2 ?_, (he y).symm⟩
      rwa [show g⁻¹ * (g * y * g⁻¹) * g = y by group]
  have hUSp : x ∈ USp d ↔ g⁻¹ * x * g ∈ USp d :=
    ⟨fun hx ↦ mul_mem (mul_mem (inv_mem hg) hx) hg, fun hx ↦ by
      simpa [mul_assoc] using mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  rw [mem_lefschetzGroup_iff_mem_centralizer, mem_lefschetzGroup_iff_mem_centralizer, hS,
    Set.centralizer_image, Set.centralizer_image, ← hUSp, ← he_symm]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ by simpa using hy, fun h ↦ ⟨_, h, by simp⟩⟩

/-- **The Lefschetz condition is invariant under conjugation in `USp(d)`**: if `g ∈ USp(d)` and the
members of `K` are the conjugates `g x g⁻¹` of the members `x` of `G`, then `K` satisfies the
Lefschetz condition exactly when `G` does. -/
theorem isLefschetz_conj_iff {g : U d} (hg : g ∈ USp d) (hK : ∀ x, x ∈ K ↔ g⁻¹ * x * g ∈ G) :
    IsLefschetz K ↔ IsLefschetz G := by
  have hconj (L : Subgroup (U d)) : L.comap (MulAut.conj g⁻¹).toMonoidHom =
      {x | g⁻¹ * x * g ∈ L} := by
    ext x
    simp
  have hL : lefschetzGroup K = (lefschetzGroup G).comap (MulAut.conj g⁻¹).toMonoidHom :=
    SetLike.coe_injective <| (hconj _).symm ▸ Set.ext fun x ↦ mem_lefschetzGroup_conj_iff hg hK
  have h0 : K.toSubgroup.ambientConnectedComponentOfOne =
      G.toSubgroup.ambientConnectedComponentOfOne.comap (MulAut.conj g⁻¹).toMonoidHom :=
    SetLike.coe_injective <| (hconj _).symm ▸ Set.ext fun x ↦
      mem_ambientConnectedComponentOfOne_conj_iff hK
  rw [IsLefschetz, IsLefschetz, hL, h0]
  exact (Subgroup.comap_injective (MulAut.conj g⁻¹).surjective).eq_iff

end TauCeti.SatoTate
