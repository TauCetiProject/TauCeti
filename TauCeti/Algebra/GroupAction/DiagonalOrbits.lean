/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Diagonal orbits and stabilizer orbits

If `G` acts transitively on `Y`, fixing a point `y : Y` identifies the diagonal orbit space
of `X × Y` with the orbit space of `X` under the stabilizer of `y`. This is useful for replacing
an object with a moving marked point by an object whose mark is fixed once and for all.

The forward map is canonical: it sends the stabilizer orbit of `x` to the diagonal orbit of
`(x, y)`. Its injectivity does not require transitivity. Transitivity supplies surjectivity;
the inverse sends the orbit of `(x, g • y)` to the stabilizer orbit of `g⁻¹ • x`. For nonempty `X`
transitivity is also necessary
(`TauCeti.MulAction.orbitRelQuotientStabilizerMap_surjective_iff`).

For a subgroup `K` of `G`, the `G`-set `G ⧸ K` is transitive with stabilizer `K` at the coset `K`
(`MulAction.stabilizer_quotient`). So the orbits of `K` on `X` are the diagonal orbits of `G` on
`X × G ⧸ K` (`TauCeti.MulAction.orbitRelQuotientEquivProdQuotient`). When `X → X ⧸ G` is a
principal bundle, this diagonal orbit space is the bundle associated to the homogeneous space
`G ⧸ K`, and this bijection identifies it with `X ⧸ K`.

The diagonal action on `X × Y` is free when the action on the first factor is
(`TauCeti.isCancelSMul_prod`). The stabilizer of a pair is the intersection of the stabilizers of
its coordinates (`TauCeti.MulAction.stabilizer_prod`).

Swapping the coordinates maps diagonal orbits to diagonal orbits
(`TauCeti.MulAction.swap_mem_orbit_swap_iff`), identifying the diagonal orbit spaces of `X × Y` and
`Y × X` (`TauCeti.MulAction.orbitRelQuotientProdComm`).

When every orbit of every point stabilizer on `S` is finite (`TauCeti.FiniteStabilizerOrbits`),
injectivity of the forward map shows that each diagonal orbit of `S × S` meets every row and every
column in finitely many points. On a coset space `G ⧸ K`, this implies that `K ∩ g K g⁻¹` has
finite index in `K` for every `g : G`
(`Subgroup.isFiniteRelIndex_conjAct_of_finiteStabilizerOrbits`). It holds for the action of `G` on
`G ⧸ U` for a normal subgroup `U` (`TauCeti.FiniteStabilizerOrbits.of_normal`): every point
stabilizer is `U`, which acts trivially.
-/

public section

namespace TauCeti.MulAction

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- Attach a fixed mark `y` to a stabilizer orbit, giving a diagonal orbit. -/
def orbitRelQuotientStabilizerMap (y : Y) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) X →
      MulAction.orbitRel.Quotient G (X × Y) :=
  Quotient.map' (fun x => (x, y)) fun _ _ ⟨g, hg⟩ =>
    ⟨g, Prod.ext (by simpa [Subgroup.smul_def] using hg) (MulAction.mem_stabilizer_iff.mp
        g.property)⟩

@[simp]
theorem orbitRelQuotientStabilizerMap_mk (y : Y) (x : X) :
    orbitRelQuotientStabilizerMap (G := G) y (Quotient.mk'' x) = Quotient.mk'' (x, y) :=
  (rfl)

/-- Fixing the mark identifies stabilizer orbits faithfully with diagonal orbits. -/
theorem orbitRelQuotientStabilizerMap_injective (y : Y) :
    Function.Injective (orbitRelQuotientStabilizerMap (G := G) (X := X) y) := by
  rintro ⟨x⟩ ⟨x'⟩ h
  obtain ⟨g, hg⟩ := Quotient.exact' h
  refine Quotient.sound' ⟨⟨g, MulAction.mem_stabilizer_iff.mpr (congrArg Prod.snd hg)⟩, ?_⟩
  simpa [Subgroup.smul_def] using congrArg Prod.fst hg

/-- Every diagonal orbit admits a representative with mark `y` when the marking action is
transitive. -/
theorem orbitRelQuotientStabilizerMap_surjective [MulAction.IsPretransitive G Y] (y : Y) :
    Function.Surjective (orbitRelQuotientStabilizerMap (G := G) (X := X) y) := by
  rintro ⟨x, z⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y z
  exact ⟨Quotient.mk'' (g⁻¹ • x), Quotient.sound' ⟨g⁻¹, by simp⟩⟩

/-- For nonempty `X`, every diagonal orbit admits a representative with mark `y` exactly when the
marking action is transitive. -/
theorem orbitRelQuotientStabilizerMap_surjective_iff [Nonempty X] (y : Y) :
    Function.Surjective (orbitRelQuotientStabilizerMap (G := G) (X := X) y) ↔
      MulAction.IsPretransitive G Y := by
  refine ⟨fun h ↦ (MulAction.isPretransitive_iff_base y).2 fun z ↦ ?_, fun _ ↦
    orbitRelQuotientStabilizerMap_surjective y⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨q, hq⟩ := h (Quotient.mk'' (x, z))
  obtain ⟨x', rfl⟩ := Quotient.mk''_surjective q
  rw [orbitRelQuotientStabilizerMap_mk] at hq
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hq.symm)
  exact ⟨g, by simpa only [Prod.smul_snd] using congrArg Prod.snd hg⟩

/-- Stabilizer orbits with a fixed mark are exactly diagonal orbits with a moving mark. -/
noncomputable def orbitRelQuotientStabilizerEquiv [MulAction.IsPretransitive G Y] (y : Y) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G y) X ≃
      MulAction.orbitRel.Quotient G (X × Y) :=
  Equiv.ofBijective (orbitRelQuotientStabilizerMap y)
    ⟨orbitRelQuotientStabilizerMap_injective y, orbitRelQuotientStabilizerMap_surjective y⟩

@[simp]
theorem orbitRelQuotientStabilizerEquiv_mk [MulAction.IsPretransitive G Y] (y : Y) (x : X) :
    orbitRelQuotientStabilizerEquiv (G := G) y (Quotient.mk'' x) = Quotient.mk'' (x, y) :=
  (rfl)

@[simp]
theorem orbitRelQuotientStabilizerEquiv_symm_mk [MulAction.IsPretransitive G Y]
    (y : Y) (x : X) :
    (orbitRelQuotientStabilizerEquiv (G := G) y).symm (Quotient.mk'' (x, y)) =
      Quotient.mk'' x := by
  rw [Equiv.symm_apply_eq, orbitRelQuotientStabilizerEquiv_mk]

/-- Move the mark back to `y` by applying the inverse translator to the object as well. -/
@[simp]
theorem orbitRelQuotientStabilizerEquiv_symm_mk_smul [MulAction.IsPretransitive G Y]
    (y : Y) (x : X) (g : G) :
    (orbitRelQuotientStabilizerEquiv (G := G) y).symm (Quotient.mk'' (x, g • y)) =
      Quotient.mk'' (g⁻¹ • x) := by
  rw [Equiv.symm_apply_eq, orbitRelQuotientStabilizerEquiv_mk]
  exact Quotient.sound' ⟨g, by simp⟩

variable (X) in
/-- **The orbits of a subgroup are the diagonal orbits marked by its cosets.** For a subgroup `K`
of `G`, the `K`-orbit of `x` corresponds to the diagonal `G`-orbit of `(x, K)` in `X × G ⧸ K`, and
the diagonal orbit of `(x, g K)` to the `K`-orbit of `g⁻¹ • x`. This is
`TauCeti.MulAction.orbitRelQuotientStabilizerEquiv` at the coset `K`, whose stabilizer is `K`
(`MulAction.stabilizer_quotient`). -/
noncomputable def orbitRelQuotientEquivProdQuotient (K : Subgroup G) :
    MulAction.orbitRel.Quotient K X ≃ MulAction.orbitRel.Quotient G (X × G ⧸ K) :=
  (MulAction.orbitRelQuotientCongr (MulEquiv.subgroupCongr (MulAction.stabilizer_quotient K).symm)
    (Equiv.refl X) fun _ _ ↦ rfl).trans (orbitRelQuotientStabilizerEquiv ((1 : G) : G ⧸ K))

/-- `TauCeti.MulAction.orbitRelQuotientEquivProdQuotient` sends the `K`-orbit of `x` to the
diagonal orbit of `(x, K)`. -/
@[simp]
theorem orbitRelQuotientEquivProdQuotient_mk (K : Subgroup G) (x : X) :
    orbitRelQuotientEquivProdQuotient X K (Quotient.mk'' x) =
      Quotient.mk'' (x, ((1 : G) : G ⧸ K)) := by
  rw [orbitRelQuotientEquivProdQuotient, Equiv.trans_apply]
  exact (congrArg (orbitRelQuotientStabilizerEquiv ((1 : G) : G ⧸ K))
    (MulAction.orbitRelQuotientCongr_mk _ _ _ x)).trans (orbitRelQuotientStabilizerEquiv_mk _ x)

/-- The inverse of `TauCeti.MulAction.orbitRelQuotientEquivProdQuotient` sends the diagonal orbit
of `(x, g K)` to the `K`-orbit of `g⁻¹ • x`. -/
@[simp]
theorem orbitRelQuotientEquivProdQuotient_symm_mk (K : Subgroup G) (x : X) (g : G) :
    (orbitRelQuotientEquivProdQuotient X K).symm (Quotient.mk'' (x, (g : G ⧸ K))) =
      Quotient.mk'' (g⁻¹ • x) := by
  rw [Equiv.symm_apply_eq, orbitRelQuotientEquivProdQuotient_mk]
  exact Quotient.sound' ⟨g, by simp⟩

/-- A pair above `g • x` is in the diagonal orbit if and only if translating the second
coordinate back by `g⁻¹` gives a point in the stabilizer orbit. -/
theorem mem_orbit_prod_iff (x : X) (y z : Y) (g : G) :
    (g • x, z) ∈ MulAction.orbit G (x, y) ↔
      g⁻¹ • z ∈ MulAction.orbit (MulAction.stabilizer G x) y := by
  constructor
  · rintro ⟨b, hb⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at hb
    have hm : g⁻¹ * b ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hb.1, inv_smul_smul]
    refine ⟨⟨g⁻¹ * b, hm⟩, ?_⟩
    simp only [Subgroup.mk_smul, mul_smul, hb.2]
  · rintro ⟨b, hb⟩
    refine ⟨g * b.val, ?_⟩
    simp only [Prod.smul_mk, Prod.mk.injEq]
    have he : b.val • y = g⁻¹ • z := (Subgroup.smul_def b y).symm.trans hb
    simp only [mul_smul, MulAction.mem_stabilizer_iff.mp b.property, he, smul_inv_smul, and_self]

/-- Swapping the coordinates maps diagonal orbits of `X × Y` to diagonal orbits of `Y × X`. -/
@[simp]
theorem swap_mem_orbit_swap_iff {p q : X × Y} :
    q.swap ∈ MulAction.orbit G p.swap ↔ q ∈ MulAction.orbit G p := by
  simp only [MulAction.mem_orbit_iff, ← Prod.smul_swap, Prod.swap_inj]

variable (G X Y) in
/-- Swapping the coordinates identifies the diagonal orbits of `X × Y` with those of `Y × X`. -/
def orbitRelQuotientProdComm :
    MulAction.orbitRel.Quotient G (X × Y) ≃ MulAction.orbitRel.Quotient G (Y × X) :=
  MulAction.orbitRelQuotientCongr (MulEquiv.refl G) (Equiv.prodComm X Y) fun g p ↦
    Prod.smul_swap g p

@[simp]
theorem orbitRelQuotientProdComm_mk (p : X × Y) :
    orbitRelQuotientProdComm G X Y (Quotient.mk'' p) = Quotient.mk'' p.swap :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ p

@[simp]
theorem orbitRelQuotientProdComm_symm :
    (orbitRelQuotientProdComm G X Y).symm = orbitRelQuotientProdComm G Y X :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ by rw [Equiv.symm_apply_eq]; simp

/-- The stabilizer of a pair under the diagonal action is the intersection of the stabilizers of
its coordinates. -/
@[to_additive /-- The stabilizer of a pair under the diagonal additive action is the intersection
of the stabilizers of its coordinates. -/]
theorem stabilizer_prod (x : X) (y : Y) :
    MulAction.stabilizer G (x, y) = MulAction.stabilizer G x ⊓ MulAction.stabilizer G y := by
  ext g
  simp [MulAction.mem_stabilizer_iff]

end TauCeti.MulAction

namespace TauCeti

open _root_.MulAction

section FiniteStabilizerOrbits

variable (G S : Type*) [Group G] [MulAction G S]

/-- Every orbit of every point stabilizer is finite: for all `x y : S`, the orbit of `y` under the
stabilizer of `x` is finite. This holds when `G` is a topological group and every point stabilizer
is compact and open (`TauCeti.FiniteStabilizerOrbits.of_isCompact_of_isOpen`). -/
class FiniteStabilizerOrbits : Prop where
  finite_orbit (x y : S) : (orbit (stabilizer G x) y).Finite

/-- Every action on a finite set has finite stabilizer orbits. -/
instance (priority := 100) FiniteStabilizerOrbits.of_finite [Finite S] :
    FiniteStabilizerOrbits G S where
  finite_orbit _ _ := Set.toFinite _

variable {G S} [FiniteStabilizerOrbits G S]

/-- The points `t` with `(t, s)` in a given diagonal orbit form a finite set: they lie in one orbit
of the stabilizer of `s`. -/
theorem FiniteStabilizerOrbits.finite_setOf_mk_left_eq (s : S)
    (q : Quotient (orbitRel G (S × S))) :
    {t | Quotient.mk (orbitRel G (S × S)) (t, s) = q}.Finite := by
  rcases Set.eq_empty_or_nonempty {t | Quotient.mk (orbitRel G (S × S)) (t, s) = q} with
    h | ⟨t₀, ht₀⟩
  · simp [h]
  refine (FiniteStabilizerOrbits.finite_orbit (G := G) s t₀).subset fun t ht ↦ ?_
  have hst : MulAction.orbitRelQuotientStabilizerMap (G := G) s (Quotient.mk'' t) =
      MulAction.orbitRelQuotientStabilizerMap s (Quotient.mk'' t₀) := by
    simpa using ht.trans ht₀.symm
  exact Quotient.exact' (MulAction.orbitRelQuotientStabilizerMap_injective s hst)

/-- The points `y` with `(x, y)` in a given diagonal orbit form a finite set, by swapping
coordinates. -/
theorem FiniteStabilizerOrbits.finite_setOf_mk_right_eq (x : S)
    (q : Quotient (orbitRel G (S × S))) :
    {y | Quotient.mk (orbitRel G (S × S)) (x, y) = q}.Finite :=
  (finite_setOf_mk_left_eq x (MulAction.orbitRelQuotientProdComm G S S q)).subset
    fun _ hy ↦ by subst hy; exact (MulAction.orbitRelQuotientProdComm_mk (G := G) (x, _)).symm

end FiniteStabilizerOrbits

/-- For `U` normal, the orbits of the point stabilizers on `G ⧸ U` are points: every stabilizer is
`U`, which acts trivially on `G ⧸ U`. -/
instance FiniteStabilizerOrbits.of_normal {G : Type*} [Group G] (U : Subgroup G) [U.Normal] :
    FiniteStabilizerOrbits G (G ⧸ U) := by
  refine ⟨fun x y ↦ (Set.finite_singleton y).subset ?_⟩
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  induction x using QuotientGroup.induction_on
  have hg' : (g : G ⧸ U) = 1 := by
    simpa [QuotientGroup.mk_mul] using mem_stabilizer_iff.1 hg
  induction y using QuotientGroup.induction_on
  simp [QuotientGroup.mk_mul, hg']

open scoped Pointwise in
/-- When every point stabilizer of `G ⧸ K` has finite orbits, `K ∩ g K g⁻¹` has finite index in `K`
for every `g : G`. -/
instance _root_.Subgroup.isFiniteRelIndex_conjAct_of_finiteStabilizerOrbits {G : Type*} [Group G]
    {K : Subgroup G} [FiniteStabilizerOrbits G (G ⧸ K)] (g : G) :
    (ConjAct.toConjAct g • K).IsFiniteRelIndex K where
  relIndex_ne_zero := by
    have hfin : (orbit K ((g : G) : G ⧸ K)).Finite := by
      have h := FiniteStabilizerOrbits.finite_orbit (G := G) ((1 : G) : G ⧸ K) (g : G ⧸ K)
      rwa [MulAction.stabilizer_quotient] at h
    rw [← Subgroup.inf_relIndex_right, inf_comm, Subgroup.toConjAct_smul_eq_mulAut_conj_smul,
      ← Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf]
    have : Finite (orbit K ((g : G) : G ⧸ K)) := hfin.to_subtype
    exact Nat.card_ne_zero.2 ⟨⟨⟨_, mem_orbit_self _⟩⟩, this⟩

/-- **A diagonal action is free when it is free on the first factor** and left-cancellative on
the second, as every group action is: an element of `G` fixing a pair fixes its first coordinate.
-/
@[to_additive /-- **A diagonal additive action is free when it is free on the first factor** and
left-cancellative on the second. -/]
instance isCancelSMul_prod {G X Y : Type*} [SMul G X] [SMul G Y] [IsCancelSMul G X]
    [IsLeftCancelSMul G Y] : IsCancelSMul G (X × Y) where
  left_cancel' g _ _ h := Prod.ext (IsCancelSMul.left_cancel g _ _ (congrArg Prod.fst h))
    (IsLeftCancelSMul.left_cancel g _ _ (congrArg Prod.snd h))
  right_cancel' g g' x hx := IsCancelSMul.right_cancel g g' x.1 (congrArg Prod.fst hx)

end TauCeti
