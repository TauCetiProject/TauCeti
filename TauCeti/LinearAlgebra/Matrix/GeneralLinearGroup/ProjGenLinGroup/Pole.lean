/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.RingTheory.IntegralDomain
import TauCeti.GroupTheory.GroupAction.FixedBy
import TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.OneDimensional
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.Topology.Compactification.OnePoint.Stabilizer

/-!
# Poles of finite subgroups of `PGL₂` of order prime to the characteristic

Let `K` be a field and `H` a subgroup of `PGL₂(K)` whose order is nonzero in `K`, that is, finite
and prime to the characteristic of `K`. `PGL₂(K)` acts on the projective line `ℙ¹(K)`, modelled by
`OnePoint K`. This file proves the two facts about this action on which Dickson's classification
of such subgroups rests.

* **Point stabilizers are cyclic** (`Matrix.ProjGenLinGroup.isCyclic_stabilizer`), over any field,
  as soon as their order is nonzero in `K`. Moving the point to `∞`, its stabilizer in `PGL₂(K)`
  is the affine group `K ⋊ Kˣ` of the maps `z ↦ a z + b` (`OnePoint.pglStabilizerInftyEquiv`),
  and the linear part `a` is a homomorphism to `Kˣ`. Its kernel consists of the translations
  `z ↦ z + b`, whose `n`-th power is `z ↦ z + n b`; for `n` the order of an element of the
  stabilizer, which is nonzero in `K`, this forces `b = 0`. So the stabilizer embeds in `Kˣ`,
  and a finite subgroup of the units of a field is cyclic.
* **A nonidentity element of order prime to the characteristic fixes exactly two points**
  (`Matrix.ProjGenLinGroup.natCard_fixedBy_eq_two`), over an algebraically closed field. It fixes
  some point (`Matrix.ProjGenLinGroup.exists_smul_eq_self`). Moving that point to `∞`, it is the
  class of an upper triangular matrix. If the two diagonal entries differ, it fixes exactly two
  points (`TauCeti.GL2Borel.natCard_fixedCosets_of_mem_of_diagonal_ne`); if they agree, it acts
  by a translation of order prime to the characteristic, hence trivially, by the computation
  above.

The **poles** of `H` (`Matrix.ProjGenLinGroup.poles`) are the points of `ℙ¹(K)` fixed by some
nonidentity element of `H`, the complement of the free locus `TauCeti.freeLocus`; they form an
`H`-stable set. By the second fact every nonidentity element of `H` fixes exactly two poles
(`Matrix.ProjGenLinGroup.natCard_fixedBy_poles`), which is the hypothesis of the counting theorems
of `TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints`. Applied to the action of `H` on its
poles they give the class equation of Dickson, `Σⱼ (1 - 1 / mⱼ) = 2 - 2 / |H|` over the orbits of
poles, with stabilizers of orders `mⱼ`
(`TauCeti.finsum_one_sub_inv_cardStabilizerOnOrbit_eq_two_sub_two_div_natCard`). For nontrivial
`H` there are two or three orbits (`TauCeti.natCard_orbitRel_quotient_eq_two_or_three`). With two
orbits, `H` fixes a pole, so it is cyclic
(`Matrix.ProjGenLinGroup.isCyclic_of_natCard_orbitRel_quotient_poles_eq_two`). With three orbits
the stabilizer orders and `|H|` are `(2, 2, n; 2n)`, `(2, 3, 3; 12)`, `(2, 3, 4; 24)` or
`(2, 3, 5; 60)`
(`TauCeti.exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three`), the orders
of the dihedral, tetrahedral, octahedral and icosahedral groups. In particular a subgroup of odd
order fixes each of its poles (`TauCeti.stabilizer_eq_top_of_odd_natCard`), so it is cyclic.

The hypothesis on the order cannot be dropped from either fact. In characteristic `p` the
translations `t ↦ t + b`, `b ∈ 𝔽_p`, form a group of order `p` whose nonidentity elements fix
only `∞`, so the two-fixed-points fact fails; and the translations by the elements of a field
with `p ^ 2` elements form a stabilizer of `∞` that is not cyclic, so `isCyclic_stabilizer`
fails.

## Main definitions

* `Matrix.ProjGenLinGroup.poles H`: the points of the projective line fixed by a nonidentity
  element of a subgroup `H` of `PGL₂(K)`, as an `H`-stable set. It is the complement of the free
  locus (`Matrix.ProjGenLinGroup.poles_eq_compl_freeLocus`).

## Main results

* `Matrix.ProjGenLinGroup.isCyclic_stabilizer`: if the order of the stabilizer in `H` of a point
  is nonzero in `K`, this stabilizer is cyclic.
* `Matrix.ProjGenLinGroup.natCard_fixedBy_eq_two`: over an algebraically closed field, an element
  of `PGL₂(K)` other than the identity whose order is nonzero in `K` fixes exactly two points.
* `Matrix.ProjGenLinGroup.commute_conj_of_smul_fixedBy_eq`: over any field, if the class of `A`
  fixes exactly two points and the class of `B` preserves this pair, then `A` commutes with
  `B * A * B⁻¹` in `GL₂(K)`.
* `Matrix.ProjGenLinGroup.finite_poles`: a finite subgroup has finitely many poles, over any
  field.
* `Matrix.ProjGenLinGroup.natCard_fixedBy_poles`, `Matrix.ProjGenLinGroup.nonempty_poles_iff`:
  over an algebraically closed field, every nonidentity element of order prime to the
  characteristic fixes exactly two poles, and there is a pole exactly when `H` is nontrivial.
* `Matrix.ProjGenLinGroup.isCyclic_of_natCard_orbitRel_quotient_poles_eq_two`: over an
  algebraically closed field, if the order of `H` is nonzero in `K` and the poles form two orbits,
  `H` is cyclic.
* `Matrix.ProjGenLinGroup.exists_forall_smul_fixedBy_eq_or_natCard_eq`: over an algebraically
  closed field, if `H` is nontrivial and its order is nonzero in `K`, either `H` preserves the pair
  of points fixed by one of its nonidentity elements, or `H` has order `12`, `24` or `60` and its
  elements have order at most `3`, `4` or `5` respectively.

## References

* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner, 1901,
  §§255–256 (the finite subgroups of the projective linear group of order prime to the
  characteristic).
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §2.5, Proposition 16.
-/

public section

open MulAction OnePoint TauCeti

open scoped MatrixGroups Pointwise

namespace Matrix.ProjGenLinGroup

variable {K : Type*} [Field K] [DecidableEq K]

/-! ### The stabilizer of `∞` -/

/-- An element of the stabilizer of `∞` acting on `K` by a translation `z ↦ z + b` is trivial as
soon as its `n`-th power is, for some `n` nonzero in `K`: in the affine group `K ⋊ Kˣ`
(`OnePoint.pglStabilizerInftyEquiv`, `TauCeti.AffineGroup.mulEquivAffineEquiv`), its `n`-th power
is the translation by `n b`. -/
private theorem eq_one_of_linear_eq_one {y : stabilizer PGL(2, K) (∞ : OnePoint K)}
    (hy : (pglStabilizerInftyEquiv y).linear 1 = 1) {n : ℕ} (hn : (n : K) ≠ 0) (hpow : y ^ n = 1) :
    y = 1 := by
  set p := (AffineGroup.mulEquivAffineEquiv K).symm (pglStabilizerInftyEquiv y) with hp
  -- `p` is the translation by `p.left`.
  have hinl : p = SemidirectProduct.inl p.left :=
    SemidirectProduct.ext (by simp) (Units.ext (by simp [p, hy]))
  have hpn : p ^ n = 1 := by rw [hp, ← map_pow, ← map_pow, hpow, map_one, map_one]
  rw [hinl, ← map_pow, map_eq_one_iff _ SemidirectProduct.inl_injective] at hpn
  have hb : (n : K) * p.left.toAdd = 0 := by rw [← nsmul_eq_mul, ← toAdd_pow, hpn, toAdd_one]
  have hl : p.left = 1 :=
    Multiplicative.toAdd.injective (by rw [toAdd_one]; exact (mul_eq_zero.mp hb).resolve_left hn)
  have hp1 : p = 1 := by rw [hinl, hl, map_one]
  simpa [p] using hp1

/-! ### Point stabilizers are cyclic -/

/-- **The stabilizer of a point in a subgroup of `PGL₂(K)` is cyclic when its order is prime to
the characteristic.** If the order of the stabilizer in `H` of a point `x` of the projective line
is nonzero in `K` (so it is finite), then it is cyclic. Moved to `∞`, it embeds in `Kˣ` by the
linear part of the affine map by which it acts. -/
theorem isCyclic_stabilizer (H : Subgroup PGL(2, K)) (x : OnePoint K)
    (hH : (Nat.card (stabilizer H x) : K) ≠ 0) : IsCyclic (stabilizer H x) := by
  have : Finite (stabilizer H x) :=
    Nat.finite_of_card_ne_zero fun h ↦ hH (by rw [h, Nat.cast_zero])
  obtain ⟨τ, hτ⟩ := exists_smul_eq PGL(2, K) (∞ : OnePoint K) x
  -- The stabilizer of `x` in `H` lies in that of `x` in `PGL₂(K)`, which conjugation by `τ`
  -- carries onto the stabilizer of `∞`.
  let ι : stabilizer H x →* stabilizer PGL(2, K) x :=
    (H.subtype.comp (stabilizer H x).subtype).codRestrict _ fun h ↦
      mem_stabilizer_iff.mpr
        ((Subgroup.smul_def h.val x).symm.trans (mem_stabilizer_iff.mp h.property))
  have hι : Function.Injective ι := (MonoidHom.injective_codRestrict _ _ _).mpr
    (H.subtype_injective.comp (stabilizer H x).subtype_injective)
  let e := stabilizerEquivStabilizer (g := τ⁻¹) (a := x) (b := ∞) (by rw [← hτ, inv_smul_smul])
  -- The linear part of the affine map by which an element of the stabilizer of `∞` acts.
  let χ : stabilizer PGL(2, K) (∞ : OnePoint K) →* K :=
    (Units.coeHom K).comp (SemidirectProduct.rightHom.comp
      ((AffineGroup.mulEquivAffineEquiv K).symm.toMonoidHom.comp
        pglStabilizerInftyEquiv.toMonoidHom))
  refine isCyclic_of_injective_ringHom (χ.comp (e.toMonoidHom.comp ι))
    ((injective_iff_map_eq_one _).mpr fun h hh ↦ hι (e.injective ?_))
  rw [map_one, map_one]
  refine eq_one_of_linear_eq_one (by simpa [χ] using hh) hH ?_
  rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one]

/-! ### Fixed points of elements of order prime to the characteristic -/

/-- **An element of `PGL₂(K)` of order prime to the characteristic fixes exactly two points.**
Over an algebraically closed field `K`, an element `g ≠ 1` of `PGL₂(K)` whose order is nonzero in
`K` (so in particular finite) fixes exactly two points of the projective line. -/
theorem natCard_fixedBy_eq_two [IsAlgClosed K] {g : PGL(2, K)} (hg : g ≠ 1)
    (hn : (orderOf g : K) ≠ 0) : Nat.card (fixedBy (OnePoint K) g) = 2 := by
  -- `g` fixes some point `p`; conjugating by `τ` carrying `∞` to `p` gives `y` fixing `∞`.
  obtain ⟨p, hp⟩ := exists_smul_eq_self g
  obtain ⟨τ, rfl⟩ := exists_smul_eq PGL(2, K) (∞ : OnePoint K) p
  let y : stabilizer PGL(2, K) (∞ : OnePoint K) :=
    ⟨MulAut.conj τ⁻¹ g, by rw [mem_stabilizer_iff, MulAut.conj_apply, inv_inv, mul_smul, mul_smul,
      hp, inv_smul_smul]⟩
  have hy_coe : (y : PGL(2, K)) = MulAut.conj τ⁻¹ g := rfl
  have hfix : fixedBy (OnePoint K) g = τ • fixedBy (OnePoint K) (y : PGL(2, K)) := by
    rw [smul_fixedBy]
    simp [y, mul_assoc]
  rw [Nat.card_coe_set_eq, hfix, Set.ncard_smul_set]
  -- `y` is the class of an upper triangular matrix `B`.
  obtain ⟨B, hB⟩ := mk_surjective (y : PGL(2, K))
  have hBb : B ∈ GL2Borel K := by
    rw [← GL2Borel.stabilizer_infty, ← comap_mk_stabilizer, Subgroup.mem_comap, hB]
    exact y.property
  by_cases hdiag : B 0 0 = B 1 1
  · -- Equal diagonal entries: `y` acts by a translation of order prime to the characteristic,
    -- hence is trivial, and so is its conjugate `g`.
    refine absurd ?_ hg
    have hlin : (pglStabilizerInftyEquiv y).linear 1 = 1 := by
      have h := (pglStabilizerInftyEquiv y).linear_one_ne_zero
      rw [linear_pglStabilizerInftyEquiv_of_mk_eq hB, hdiag] at h ⊢
      exact div_self (div_ne_zero_iff.mp h).2
    have hy : y = 1 := eq_one_of_linear_eq_one hlin hn (Subtype.ext (by
      rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, hy_coe, ← map_pow, pow_orderOf_eq_one,
        map_one]))
    exact (map_eq_one_iff _ (MulAut.conj τ⁻¹).injective).mp (hy_coe ▸ congrArg Subtype.val hy)
  · -- Distinct diagonal entries: `B` fixes exactly two points.
    rw [← hB, fixedBy_pglMk]
    exact (GL2Borel.natCard_fixedCosets_eq_ncard B).symm.trans
      (GL2Borel.natCard_fixedCosets_of_mem_of_diagonal_ne hBb hdiag)

/-- **A matrix commutes with its conjugates that have the same two fixed points.** If the class of
`A` in `PGL₂(K)` fixes exactly two points of the projective line and the class of `B` preserves this
pair, then `A` commutes with `B * A * B⁻¹`, since the two fix the same two points. The commutation
holds in `GL₂(K)`, not only in `PGL₂(K)`. -/
theorem commute_conj_of_smul_fixedBy_eq {A B : GL (Fin 2) K}
    (hA : Nat.card (fixedBy (OnePoint K) (mk A)) = 2)
    (h : mk B • fixedBy (OnePoint K) (mk A) = fixedBy (OnePoint K) (mk A)) :
    Commute A (B * A * B⁻¹) := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_two] at hA
  obtain ⟨x, y, hxy, hfix⟩ := hA
  rw [smul_fixedBy, hfix, ← map_inv, ← map_mul, ← map_mul, fixedBy_pglMk] at h
  rw [fixedBy_pglMk] at hfix
  exact commute_of_smul_eq_of_smul_eq hxy
    (mem_fixedBy.mp (hfix ▸ Set.mem_insert x _))
    (mem_fixedBy.mp (hfix ▸ Set.mem_insert_of_mem x rfl))
    (mem_fixedBy.mp (h ▸ Set.mem_insert x _)) (mem_fixedBy.mp (h ▸ Set.mem_insert_of_mem x rfl))

/-! ### Poles -/

/-- The **poles** of a subgroup `H` of `PGL₂(K)`: the points of the projective line fixed by some
nonidentity element of `H` (`Matrix.ProjGenLinGroup.mem_poles`), as an `H`-stable set. They form
the complement of the free locus `TauCeti.freeLocus` of the action of `H`. -/
def poles (H : Subgroup PGL(2, K)) : SubMulAction H (OnePoint K) :=
  (freeLocus H (OnePoint K))ᶜ

variable {H : Subgroup PGL(2, K)}

/-- The poles of `H` are the complement of its free locus `TauCeti.freeLocus`, by definition. -/
theorem poles_eq_compl_freeLocus : poles H = (freeLocus H (OnePoint K))ᶜ :=
  (rfl)

@[simp]
theorem mem_poles {x : OnePoint K} : x ∈ poles H ↔ ∃ g : H, g ≠ 1 ∧ g • x = x := by
  rw [← SetLike.mem_coe, poles_eq_compl_freeLocus, SubMulAction.coe_compl,
    compl_freeLocus_eq_iUnion_fixedBy]
  simp [and_comm]

/-- **Every pole is fixed by a nonidentity element of `H`**, by definition. -/
theorem poles.exists_ne_one_smul_eq (x : poles H) : ∃ g : H, g ≠ 1 ∧ g • x = x := by
  obtain ⟨g, hg, hgx⟩ := mem_poles.mp x.property
  exact ⟨g, hg, Subtype.ext (by rw [SubMulAction.val_smul, hgx])⟩

/-- The stabilizer of a pole is nontrivial. -/
instance (x : poles H) : Nontrivial (stabilizer H x) := by
  obtain ⟨g, hg, hgx⟩ := poles.exists_ne_one_smul_eq x
  exact (Subgroup.nontrivial_iff_exists_ne_one _).mpr ⟨g, mem_stabilizer_iff.mpr hgx, hg⟩

/-- **A finite subgroup of `PGL₂(K)` has finitely many poles**, over any field: each nonidentity
element is the class of a nonscalar matrix, which has finitely many fixed points. -/
instance finite_poles [Finite H] : Finite (poles H) := by
  refine Set.finite_coe_iff.mpr ?_
  rw [poles_eq_compl_freeLocus, SubMulAction.coe_compl, compl_freeLocus_eq_iUnion_fixedBy]
  refine Set.finite_iUnion fun g ↦ ?_
  obtain ⟨A, hA⟩ := mk_surjective ((g : H) : PGL(2, K))
  rw [Subgroup.fixedBy_eq_fixedBy_coe, ← hA, fixedBy_pglMk]
  exact GeneralLinearGroup.finite_fixedBy_of_notMem_center fun h ↦
    g.property (Subtype.ext (by rw [← hA, mk_eq_one.mpr h, Subgroup.coe_one]))

/-- **A nonidentity element of `H` of order prime to the characteristic fixes exactly two poles**,
when `K` is algebraically closed: every point it fixes is a pole, and it fixes exactly two points
(`Matrix.ProjGenLinGroup.natCard_fixedBy_eq_two`). -/
theorem natCard_fixedBy_poles [IsAlgClosed K] {g : H} (hg : g ≠ 1) (hn : (orderOf g : K) ≠ 0) :
    Nat.card (fixedBy (poles H) g) = 2 := by
  -- Every point fixed by `g` is a pole, so the poles fixed by `g` are all its fixed points.
  -- The action of `H` on its poles is by definition the restriction of that of `PGL₂(K)`, so the
  -- underlying point of `g • x` is `(g : PGL(2, K)) • x` definitionally.
  refine (Nat.card_congr ?_).trans
    (natCard_fixedBy_eq_two (fun h ↦ hg (Subtype.ext h)) (by rwa [Subgroup.orderOf_coe]))
  exact
    { toFun x := ⟨(x : poles H), congrArg Subtype.val (mem_fixedBy.mp x.property)⟩
      invFun x := ⟨⟨x, mem_poles.mpr ⟨g, hg, mem_fixedBy.mp x.property⟩⟩,
        Subtype.ext (mem_fixedBy.mp x.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **`H` has a pole exactly when it is nontrivial**, when `K` is algebraically closed: every
element of `PGL₂(K)` fixes a point (`Matrix.ProjGenLinGroup.exists_smul_eq_self`). -/
theorem nonempty_poles_iff [IsAlgClosed K] : Nonempty (poles H) ↔ Nontrivial H := by
  refine ⟨fun ⟨x⟩ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨g, hg, -⟩ := poles.exists_ne_one_smul_eq x
    exact nontrivial_of_ne g 1 hg
  · obtain ⟨g, hg⟩ := exists_ne (1 : H)
    obtain ⟨x, hx⟩ := exists_smul_eq_self (g : PGL(2, K))
    exact ⟨⟨x, mem_poles.mpr ⟨g, hg, (Subgroup.smul_def g x).trans hx⟩⟩⟩

/-- **In the two-orbit case, `H` is cyclic.** If `K` is algebraically closed, the order of `H` is
nonzero in `K`, and the poles of `H` form exactly two orbits, then `H` fixes every pole
(`TauCeti.stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two`), so it is the stabilizer of a
point, which is cyclic (`Matrix.ProjGenLinGroup.isCyclic_stabilizer`). -/
theorem isCyclic_of_natCard_orbitRel_quotient_poles_eq_two [IsAlgClosed K]
    (hH : (Nat.card H : K) ≠ 0) (h : Nat.card (orbitRel.Quotient H (poles H)) = 2) :
    IsCyclic H := by
  have : Finite H := Nat.finite_of_card_ne_zero fun h ↦ hH (by rw [h, Nat.cast_zero])
  obtain ⟨ω⟩ : Nonempty (orbitRel.Quotient H (poles H)) := (Nat.card_pos_iff.mp (by omega)).1
  have hn (g : H) : (orderOf g : K) ≠ 0 := by
    rw [← Subgroup.orderOf_coe]
    exact H.natCast_orderOf_ne_zero g.property hH
  have htop := stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two
    (fun g hg ↦ natCard_fixedBy_poles hg (hn g)) h ω.out
  rw [SubMulAction.stabilizer_of_subMul] at htop
  -- The stabilizer of `ω.out` is all of `H`, so its order is nonzero in `K`.
  have hs : (Nat.card (stabilizer H (ω.out : OnePoint K)) : K) ≠ 0 := by
    rwa [htop, Subgroup.card_top]
  have := isCyclic_stabilizer H (ω.out : OnePoint K) hs
  rwa [htop, (Subgroup.topEquiv (G := H)).isCyclic] at this

/-- **A stable pair of points, or a small group.** Let `K` be algebraically closed and `H` a
nontrivial subgroup of `PGL₂(K)` whose order is nonzero in `K`. Then either some nonidentity element
of `H` fixes exactly two points of the projective line and these form an `H`-stable set, or `H` has
order `12`, `24` or `60` and its elements have order at most `3`, `4` or `5` respectively. This is
`TauCeti.exists_forall_smul_fixedBy_eq_or_natCard_eq` for the action of `H` on the projective
line. -/
theorem exists_forall_smul_fixedBy_eq_or_natCard_eq [IsAlgClosed K] [Nontrivial H]
    (hH : (Nat.card H : K) ≠ 0) :
    (∃ g ∈ H, g ≠ 1 ∧ Nat.card (fixedBy (OnePoint K) g) = 2 ∧
        ∀ h ∈ H, h • fixedBy (OnePoint K) g = fixedBy (OnePoint K) g) ∨
      (Nat.card H = 12 ∧ ∀ g ∈ H, orderOf g ≤ 3) ∨
      (Nat.card H = 24 ∧ ∀ g ∈ H, orderOf g ≤ 4) ∨
      (Nat.card H = 60 ∧ ∀ g ∈ H, orderOf g ≤ 5) := by
  have : Finite H := Nat.finite_of_card_ne_zero fun h ↦ hH (by rw [h, Nat.cast_zero])
  have hfix (g : H) (hg : g ≠ 1) : Nat.card (fixedBy (OnePoint K) g) = 2 :=
    natCard_fixedBy_eq_two (fun h ↦ hg (Subtype.ext h)) (H.natCast_orderOf_ne_zero g.property hH)
  have horder {n : ℕ} (h : ∀ g : H, orderOf g ≤ n) (g) (hg : g ∈ H) : orderOf g ≤ n := by
    simpa only [← Subgroup.orderOf_coe] using h ⟨g, hg⟩
  exact (TauCeti.exists_forall_smul_fixedBy_eq_or_natCard_eq H (OnePoint K) hfix).imp
    (fun ⟨g, hg, h⟩ ↦
      ⟨g, g.property, fun hg1 ↦ hg (Subtype.ext hg1), hfix g hg, fun k hk ↦ h ⟨k, hk⟩⟩)
    (.imp (.imp_right horder) (.imp (.imp_right horder) (.imp_right horder)))

end Matrix.ProjGenLinGroup
