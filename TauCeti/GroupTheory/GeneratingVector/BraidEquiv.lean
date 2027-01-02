/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import Mathlib.Algebra.Group.ConjFinite

/-!
# Refined passports and braid equivalence of generating vectors

A generating vector `v : GenVector G σ` has branch entries `cⱼ` of exact orders `mⱼ`.  Two
invariants organize the data of the LMFDB's higher-genus curves with automorphisms: the *refined
passport*, the ordered tuple of conjugacy classes `𝒞ⱼ = [cⱼ]`, and the *braid class*, the orbit of
the branch tuple under the Hurwitz action of the braid group, with the handle entries carried
along by simultaneous conjugation.

This file implements §3.1 "Refined passports" and §3.3 "Braid equivalence" of the
GroupActionsOnRiemannSurfaces roadmap in the combinatorial carrier.

* `TauCeti.RefinedPassport G σ := Fin σ.r → ConjClasses G`; the refined passport of
  `v : GenVector G σ` is `j ↦ [v.c j]`.  It is invariant under simultaneous conjugation by `G`,
  and `MulAut G` acts on refined passports compatibly with its action on generating vectors.
  Under a braid `b`, the refined passport is permuted by the underlying strand permutation
  `permHom b`; pure braids leave it fixed.  Refined passports and realizations are finite for
  finite `G`.
* `TauCeti.GenVector.BraidEquiv v w` holds when some braid `b` and some `g : G` carry the branch
  tuple and the handle entries of `v` to those of `w` up to simultaneous conjugation:
  `b • v.c = conj g • w.c`, `v.a = conj g • w.a` and `v.b = conj g • w.b`.  It is an equivalence
  relation (`braidEquivSetoid`, `BraidClass`), the braid class of `v` is `braidClass v`, and
  `BraidClass G σ` is finite for finite `G`.
* Preservation laws: a Hurwitz move preserves the ordered product, the subgroup generated
  together with the handles, the multiset of orders and the multiset of conjugacy classes
  (`orderMultiset_hurwitzAction`, `classMultiset_hurwitzAction`); `BraidEquiv` preserves the
  order and class multisets of the branch entries.  Replacing the branch entries of `v` by
  `b • v.c` gives a generating vector of `σ` exactly when the new order sequence is `σ.m`; the
  construction is `GenVector.ofBraid`.  Every braid-equivalent generating vector is obtained this
  way: `BraidEquiv v w` implies that some braid puts the orders of `v.c` in the order `σ.m`.
* For `σ.r = 0`, braid equivalence is exactly simultaneous conjugation of all handle entries.

## Main definitions

* `TauCeti.RefinedPassport`, `TauCeti.GenVector.refinedPassport`.
* `TauCeti.BranchTuple.orderMultiset`.
* `TauCeti.GenVector.BraidEquiv`, `TauCeti.GenVector.braidEquivSetoid`,
  `TauCeti.GenVector.BraidClass`, `TauCeti.GenVector.braidClass`.
* `TauCeti.GenVector.ofBraid`.

## Main results

* `TauCeti.GenVector.refinedPassport_smul_conj`, `refinedPassport_mulAut`,
  `refinedPassport_hurwitzAction`, `refinedPassport_hurwitzAction_of_mem_pureSubgroup`,
  `finite_refinedPassport`, `finite_realizedRefinedPassport`.
* `TauCeti.GenVector.braidEquiv_refl`, `braidEquiv_symm`, `braidEquiv_trans`.
* `TauCeti.GenVector.product_hurwitzAction_c`, `closure_hurwitzAction_c`: a Hurwitz move on the
  branch tuple preserves the product and the subgroup generated with the handles.
* `TauCeti.GenVector.braidEquiv_classMultiset`, `braidEquiv_orderMultiset`,
  `braidEquiv_refinedPassport_perm`, `braidEquiv_ofBraid`,
  `braidEquiv_imp_exists_orderOf`.
* `TauCeti.GenVector.braidClass_eq_iff`, `finite_braidClass`.
* `TauCeti.GenVector.braidEquiv_iff_smul_of_r_eq_zero`.

## References

* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J. Pure Appl.
  Algebra 69 (1991), §2.
* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, §3 and §14.
* M. M. Wood, *An algebraic lifting invariant of Ellenberg, Venkatesh, and Westerland*, Res.
  Math. Sci. 8 (2021), §3.
-/

public section

namespace TauCeti

open BraidGroup

open scoped commutatorElement

/-! ### Refined passports -/

/-- A refined passport of signature `σ` in `G`: an ordered tuple of conjugacy classes of `G`,
one for each branch point of `σ`. -/
abbrev RefinedPassport (G : Type*) [Group G] (σ : Signature) : Type _ :=
  Fin σ.r → ConjClasses G

namespace RefinedPassport

variable {G : Type*} [Group G] {σ : Signature}

/-- Post-composition with an automorphism of `G`. -/
@[expose]
def mapMulAut (α : MulAut G) (p : RefinedPassport G σ) : RefinedPassport G σ :=
  fun j => ConjClasses.map (α : G →* G) (p j)

@[simp]
theorem mapMulAut_one (p : RefinedPassport G σ) : mapMulAut 1 p = p := by
  funext j
  dsimp only [mapMulAut]
  obtain ⟨a, ha⟩ := ConjClasses.mk_surjective (p j)
  rw [← ha]
  simp

theorem mapMulAut_mul (α β : MulAut G) (p : RefinedPassport G σ) :
    mapMulAut (α * β) p = mapMulAut α (mapMulAut β p) := by
  funext j
  dsimp only [mapMulAut]
  obtain ⟨a, ha⟩ := ConjClasses.mk_surjective (p j)
  rw [← ha]
  simp

instance : MulAction (MulAut G) (RefinedPassport G σ) where
  smul := mapMulAut
  one_smul p := mapMulAut_one p
  mul_smul α β p := mapMulAut_mul α β p

instance [Finite G] : Finite (RefinedPassport G σ) :=
  inferInstanceAs (Finite (Fin σ.r → ConjClasses G))

theorem finite_refinedPassport [Finite G] : Finite (RefinedPassport G σ) := inferInstance

end RefinedPassport

/-! ### Order and class multisets of branch entries -/

namespace BranchTuple

variable {G H : Type*} [Group G] [Group H] {r : ℕ}

/-- The multiset of exact orders of the entries of a branch tuple. -/
noncomputable def orderMultiset (t : BranchTuple r G) : Multiset ℕ :=
  Finset.univ.val.map fun i => orderOf (t i)

private theorem orderOf_eq_of_isConj' {a b : G} (h : IsConj a b) : orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := h
  exact SemiconjBy.orderOf_eq (c : G) hc

theorem orderMultiset_eq_of_isConj {t t' : BranchTuple r G} (σ : Equiv.Perm (Fin r))
    (h : ∀ i, IsConj (t (σ i)) (t' i)) : orderMultiset t' = orderMultiset t := by
  have hfun : (fun i => orderOf (t' i)) = (fun i => orderOf (t i)) ∘ σ := by
    funext i
    exact (orderOf_eq_of_isConj' (h i)).symm
  rw [orderMultiset, orderMultiset, hfun, ← Multiset.map_map]
  rw [Multiset.map_univ_val_equiv σ]

/-- The Hurwitz action preserves the multiset of orders of the entries. -/
@[simp]
theorem orderMultiset_hurwitzAction (b : BraidGroup r) (t : BranchTuple r G) :
    orderMultiset (hurwitzAction b t) = orderMultiset t := by
  refine orderMultiset_eq_of_isConj (permHom r b)⁻¹ fun i => ?_
  exact isConj_hurwitzAction_apply b t i

/-- Any automorphism preserves the multiset of orders of the entries. -/
@[simp]
theorem orderMultiset_smul (φ : MulAut G) (t : BranchTuple r G) :
    orderMultiset (φ • t) = orderMultiset t := by
  unfold orderMultiset
  congr 1
  funext i
  rw [smul_eq_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.orderOf_eq]

/-- Enlarging a set by a branch tuple whose generated subgroup is fixed does not change the
generated subgroup. -/
theorem closure_union_range_eq_of_generated_eq (A : Set G) {s t : BranchTuple r G}
    (h : generated s = generated t) :
    Subgroup.closure (A ∪ Set.range s) = Subgroup.closure (A ∪ Set.range t) := by
  rw [Subgroup.closure_union, Subgroup.closure_union, ← generated_def, ← generated_def, h]

end BranchTuple

/-! ### Refined passports of generating vectors -/

namespace GenVector

variable {G : Type*} [Group G] {σ : Signature}

/-- The refined passport of a generating vector: the ordered tuple of conjugacy classes of its
branch entries. -/
def refinedPassport (v : GenVector G σ) : RefinedPassport G σ :=
  fun j => ConjClasses.mk (v.c j)

@[simp]
theorem refinedPassport_apply (v : GenVector G σ) (j : Fin σ.r) :
    v.refinedPassport j = ConjClasses.mk (v.c j) := (rfl)

/-- Simultaneous conjugation leaves the refined passport unchanged. -/
@[simp]
theorem refinedPassport_smul_conj (g : G) (v : GenVector G σ) :
    (g • v).refinedPassport = v.refinedPassport := by
  funext j
  exact v.conjClassesMk_smul_c g j

/-- An automorphism acts on the refined passport by mapping the conjugacy classes. -/
@[simp]
theorem refinedPassport_mulAut (α : MulAut G) (v : GenVector G σ) :
    (α • v).refinedPassport = α • v.refinedPassport := by
  funext j
  simp [refinedPassport, mulAut_smul_c]

/-- Under the Hurwitz action of a braid, the refined passport is permuted by the underlying
strand permutation. -/
theorem refinedPassport_hurwitzAction (b : BraidGroup σ.r) (v : GenVector G σ) :
    (fun j => ConjClasses.mk (BranchTuple.hurwitzAction b v.c j)) =
      fun j => v.refinedPassport ((permHom σ.r b)⁻¹ j) := by
  funext j
  exact (ConjClasses.mk_eq_mk_iff_isConj).2
    (BranchTuple.isConj_hurwitzAction_apply b v.c j).symm

/-- A pure braid leaves the refined passport unchanged. -/
theorem refinedPassport_hurwitzAction_of_mem_pureSubgroup {b : BraidGroup σ.r}
    (hb : b ∈ BraidGroup.pureSubgroup σ.r) (v : GenVector G σ) :
    (fun j => ConjClasses.mk (BranchTuple.hurwitzAction b v.c j)) = v.refinedPassport := by
  funext j
  exact (ConjClasses.mk_eq_mk_iff_isConj).2
    (BranchTuple.isConj_hurwitzAction_apply_of_mem_pureSubgroup hb v.c j).symm

/-- The class multiset of the branch entries is the multiset of the refined passport. -/
theorem classMultiset_eq_map_refinedPassport (v : GenVector G σ) :
    BranchTuple.classMultiset v.c = Finset.univ.val.map v.refinedPassport := by
  rw [BranchTuple.classMultiset_def]
  rfl

/-- Refined passports realized by generating vectors are finite for finite `G`. -/
def RealizedRefinedPassport (G : Type*) [Group G] (σ : Signature) : Type _ :=
  {p : RefinedPassport G σ // ∃ v : GenVector G σ, v.refinedPassport = p}

instance [Finite G] : Finite (RealizedRefinedPassport G σ) :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem finite_realizedRefinedPassport [Finite G] : Finite (RealizedRefinedPassport G σ) :=
  inferInstance

/-! ### Invariants of a single braid move -/

/-- A braid acting on the branch tuple preserves its ordered product, which is the inverse of the
handle-commutator product of the generating vector. -/
theorem product_hurwitzAction_c (b : BraidGroup σ.r) (v : GenVector G σ) :
    BranchTuple.product (BranchTuple.hurwitzAction b v.c) =
      (List.ofFn fun i => ⁅v.a i, v.b i⁆).prod⁻¹ := by
  rw [BranchTuple.product_hurwitzAction, v.product_c]

/-- A braid acting on the branch tuple preserves the subgroup generated together with the handle
entries. -/
theorem closure_hurwitzAction_c (b : BraidGroup σ.r) (v : GenVector G σ) :
    Subgroup.closure (Set.range v.a ∪ Set.range v.b ∪
      Set.range (BranchTuple.hurwitzAction b v.c)) = ⊤ := by
  rw [BranchTuple.closure_union_range_eq_of_generated_eq (Set.range v.a ∪ Set.range v.b)
    (BranchTuple.generated_hurwitzAction b v.c)]
  exact v.closure_eq_top

/-! ### Braid equivalence -/

/-- **Braid equivalence of generating vectors.**  A braid `b` acting on the branch tuple and a
simultaneous conjugation by `g : G` carry `v` to `w`: `b • v.c = conj g • w.c`, and the handle
entries satisfy `v.a = conj g • w.a` and `v.b = conj g • w.b`.  Thus a braid class is a
`Hurwitz`-orbit of branch tuples modulo simultaneous conjugation of the whole vector. -/
def BraidEquiv (v w : GenVector G σ) : Prop :=
  ∃ (b : BraidGroup σ.r) (g : G),
    BranchTuple.hurwitzAction b v.c = MulAut.conj g • w.c ∧
      v.a = MulAut.conj g • w.a ∧ v.b = MulAut.conj g • w.b

private theorem conj_inv_eq (g : G) : (MulAut.conj g)⁻¹ = MulAut.conj g⁻¹ :=
  (map_inv MulAut.conj g).symm

private theorem hurwitzAction_inv_apply (b : BraidGroup σ.r) (t : BranchTuple σ.r G) :
    BranchTuple.hurwitzAction b⁻¹ (BranchTuple.hurwitzAction b t) = t := by
  simp

theorem braidEquiv_refl (v : GenVector G σ) : BraidEquiv v v := by
  refine ⟨1, 1, ?_, ?_, ?_⟩ <;> simp

theorem braidEquiv_symm {v w : GenVector G σ} (h : BraidEquiv v w) : BraidEquiv w v := by
  obtain ⟨b, g, hc, ha, hb⟩ := h
  refine ⟨b⁻¹, g⁻¹, ?_, ?_, ?_⟩
  · have h1 : v.c = MulAut.conj g • BranchTuple.hurwitzAction b⁻¹ w.c := by
      calc v.c = BranchTuple.hurwitzAction b⁻¹ (BranchTuple.hurwitzAction b v.c) :=
            (hurwitzAction_inv_apply b v.c).symm
        _ = BranchTuple.hurwitzAction b⁻¹ (MulAut.conj g • w.c) := by rw [hc]
        _ = MulAut.conj g • BranchTuple.hurwitzAction b⁻¹ w.c :=
            BranchTuple.hurwitzAction_smul (MulAut.conj g) b⁻¹ w.c
    have h2 : (MulAut.conj g)⁻¹ • v.c = BranchTuple.hurwitzAction b⁻¹ w.c := by
      rw [h1, smul_smul, inv_mul_cancel, one_smul]
    rw [conj_inv_eq] at h2
    exact h2.symm
  · have h1 : MulAut.conj g • w.a = v.a := ha.symm
    have h2 : w.a = (MulAut.conj g)⁻¹ • v.a := by
      rw [← h1, smul_smul, inv_mul_cancel, one_smul]
    rw [conj_inv_eq] at h2
    exact h2
  · have h1 : MulAut.conj g • w.b = v.b := hb.symm
    have h2 : w.b = (MulAut.conj g)⁻¹ • v.b := by
      rw [← h1, smul_smul, inv_mul_cancel, one_smul]
    rw [conj_inv_eq] at h2
    exact h2

theorem braidEquiv_trans {u v w : GenVector G σ} (h₁ : BraidEquiv u v) (h₂ : BraidEquiv v w) :
    BraidEquiv u w := by
  obtain ⟨b₁, g₁, hc₁, ha₁, hb₁⟩ := h₁
  obtain ⟨b₂, g₂, hc₂, ha₂, hb₂⟩ := h₂
  refine ⟨b₂ * b₁, g₁ * g₂, ?_, ?_, ?_⟩
  · calc BranchTuple.hurwitzAction (b₂ * b₁) u.c
        = BranchTuple.hurwitzAction b₂ (BranchTuple.hurwitzAction b₁ u.c) := by
            rw [map_mul, Equiv.Perm.mul_apply]
      _ = BranchTuple.hurwitzAction b₂ (MulAut.conj g₁ • v.c) := by rw [hc₁]
      _ = MulAut.conj g₁ • BranchTuple.hurwitzAction b₂ v.c :=
            BranchTuple.hurwitzAction_smul (MulAut.conj g₁) b₂ v.c
      _ = MulAut.conj g₁ • (MulAut.conj g₂ • w.c) := by rw [hc₂]
      _ = (MulAut.conj g₁ * MulAut.conj g₂) • w.c := by rw [mul_smul]
      _ = MulAut.conj (g₁ * g₂) • w.c := by rw [map_mul]
  · calc u.a = MulAut.conj g₁ • v.a := ha₁
      _ = MulAut.conj g₁ • (MulAut.conj g₂ • w.a) := by rw [ha₂]
      _ = MulAut.conj (g₁ * g₂) • w.a := by
            rw [← mul_smul, ← map_mul]
  · calc u.b = MulAut.conj g₁ • v.b := hb₁
      _ = MulAut.conj g₁ • (MulAut.conj g₂ • w.b) := by rw [hb₂]
      _ = MulAut.conj (g₁ * g₂) • w.b := by
            rw [← mul_smul, ← map_mul]

/-- Braid-equivalent generating vectors have the same multiset of conjugacy classes of branch
entries. -/
theorem braidEquiv_classMultiset {v w : GenVector G σ} (h : BraidEquiv v w) :
    BranchTuple.classMultiset v.c = BranchTuple.classMultiset w.c := by
  obtain ⟨b, g, hc, -, -⟩ := h
  rw [← BranchTuple.classMultiset_hurwitzAction b v.c, hc, BranchTuple.classMultiset_conj_smul]

/-- Braid-equivalent generating vectors have the same multiset of orders of branch entries. -/
theorem braidEquiv_orderMultiset {v w : GenVector G σ} (h : BraidEquiv v w) :
    BranchTuple.orderMultiset v.c = BranchTuple.orderMultiset w.c := by
  obtain ⟨b, g, hc, -, -⟩ := h
  rw [← BranchTuple.orderMultiset_hurwitzAction b v.c, hc,
    BranchTuple.orderMultiset_smul (MulAut.conj g) w.c]

/-- Braid-equivalent generating vectors have the same multiset of refined-passport entries. -/
theorem braidEquiv_refinedPassport_multiset {v w : GenVector G σ} (h : BraidEquiv v w) :
    (Finset.univ.val.map v.refinedPassport) = (Finset.univ.val.map w.refinedPassport) := by
  rw [← classMultiset_eq_map_refinedPassport v, ← classMultiset_eq_map_refinedPassport w]
  exact braidEquiv_classMultiset h

private theorem conj_smul_c (g : G) (w : GenVector G σ) :
    (g • w).c = MulAut.conj g • w.c := by
  funext j
  simp [smul_c, MulAut.smul_def, MulAut.conj_apply]

/-- Under braid equivalence, the refined passport of `w` is the refined passport of `v`
permuted by the underlying strand permutation of a witnessing braid. -/
theorem braidEquiv_refinedPassport_perm {v w : GenVector G σ} (h : BraidEquiv v w) :
    ∃ b : BraidGroup σ.r, w.refinedPassport =
      fun j => v.refinedPassport ((permHom σ.r b)⁻¹ j) := by
  obtain ⟨b, g, hc, -, -⟩ := h
  refine ⟨b, ?_⟩
  have hgc : (g • w).c = BranchTuple.hurwitzAction b v.c := by
    rw [conj_smul_c, ← hc]
  calc w.refinedPassport = (g • w).refinedPassport := (refinedPassport_smul_conj g w).symm
    _ = fun j => ConjClasses.mk ((g • w).c j) := rfl
    _ = fun j => ConjClasses.mk (BranchTuple.hurwitzAction b v.c j) := by rw [hgc]
    _ = fun j => v.refinedPassport ((permHom σ.r b)⁻¹ j) :=
          refinedPassport_hurwitzAction b v

/-- The setoid of braid equivalence on generating vectors. -/
def braidEquivSetoid (G : Type*) [Group G] (σ : Signature) : Setoid (GenVector G σ) where
  r := BraidEquiv
  iseqv := ⟨braidEquiv_refl, braidEquiv_symm, braidEquiv_trans⟩

/-- The braid class of a generating vector: its class under `braidEquivSetoid`. -/
abbrev BraidClass (G : Type*) [Group G] (σ : Signature) : Type _ :=
  Quotient (braidEquivSetoid G σ)

/-- The braid class of a generating vector. -/
def braidClass (v : GenVector G σ) : BraidClass G σ :=
  Quotient.mk (braidEquivSetoid G σ) v

theorem braidClass_eq_iff {v w : GenVector G σ} :
    braidClass v = braidClass w ↔ BraidEquiv v w :=
  Quotient.eq

theorem braidClass_surjective : Function.Surjective (braidClass (G := G) (σ := σ)) :=
  Quotient.mk_surjective

instance [Finite G] : Finite (BraidClass G σ) :=
  Quotient.finite _

theorem finite_braidClass [Finite G] : Finite (BraidClass G σ) := inferInstance

/-- Braid classes having a representative with a given refined passport. -/
def BraidClassesOfPassport (G : Type*) [Group G] (σ : Signature)
    (p : RefinedPassport G σ) : Type _ :=
  {c : BraidClass G σ // ∃ v : GenVector G σ, braidClass v = c ∧ v.refinedPassport = p}

instance [Finite G] (p : RefinedPassport G σ) : Finite (BraidClassesOfPassport G σ p) :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem finite_braidClassesOfPassport [Finite G] (p : RefinedPassport G σ) :
    Finite (BraidClassesOfPassport G σ p) := inferInstance

/-- The class multiset is an invariant of a braid class. -/
def BraidClass.classMultiset (c : BraidClass G σ) : Multiset (ConjClasses G) :=
  Quotient.lift (fun v : GenVector G σ => BranchTuple.classMultiset v.c)
    (fun _ _ h => braidEquiv_classMultiset h) c

/-- The order multiset is an invariant of a braid class. -/
noncomputable def BraidClass.orderMultiset (c : BraidClass G σ) : Multiset ℕ :=
  Quotient.lift (fun v : GenVector G σ => BranchTuple.orderMultiset v.c)
    (fun _ _ h => braidEquiv_orderMultiset h) c

@[simp]
theorem BraidClass.classMultiset_mk (v : GenVector G σ) :
    (braidClass v).classMultiset = BranchTuple.classMultiset v.c := (rfl)

@[simp]
theorem BraidClass.orderMultiset_mk (v : GenVector G σ) :
    (braidClass v).orderMultiset = BranchTuple.orderMultiset v.c := (rfl)

/-! ### Preservation laws -/

/-- Replacing the branch entries of `v` by `b • v.c` gives a generating vector of `σ` exactly when
the new order sequence is `σ.m`. -/
def ofBraid (v : GenVector G σ) (b : BraidGroup σ.r)
    (hord : ∀ j, orderOf (BranchTuple.hurwitzAction b v.c j) = σ.m j) : GenVector G σ where
  a := v.a
  b := v.b
  c := BranchTuple.hurwitzAction b v.c
  rel := by
    have hprod : (List.ofFn (BranchTuple.hurwitzAction b v.c)).prod =
        (List.ofFn v.c).prod := by
      rw [← BranchTuple.product_def, BranchTuple.product_hurwitzAction, BranchTuple.product_def]
    rw [hprod]
    exact v.rel
  orderOf_c := hord
  closure_eq_top := closure_hurwitzAction_c b v

@[simp]
theorem ofBraid_a (v : GenVector G σ) (b : BraidGroup σ.r)
    (hord : ∀ j, orderOf (BranchTuple.hurwitzAction b v.c j) = σ.m j) :
    (ofBraid v b hord).a = v.a := (rfl)

@[simp]
theorem ofBraid_b (v : GenVector G σ) (b : BraidGroup σ.r)
    (hord : ∀ j, orderOf (BranchTuple.hurwitzAction b v.c j) = σ.m j) :
    (ofBraid v b hord).b = v.b := (rfl)

@[simp]
theorem ofBraid_c (v : GenVector G σ) (b : BraidGroup σ.r)
    (hord : ∀ j, orderOf (BranchTuple.hurwitzAction b v.c j) = σ.m j) :
    (ofBraid v b hord).c = BranchTuple.hurwitzAction b v.c := (rfl)

/-- A sorting braid turns `v` into a braid-equivalent generating vector of `σ`. -/
theorem braidEquiv_ofBraid (v : GenVector G σ) (b : BraidGroup σ.r)
    (hord : ∀ j, orderOf (BranchTuple.hurwitzAction b v.c j) = σ.m j) :
    BraidEquiv v (ofBraid v b hord) := by
  refine ⟨b, 1, ?_, ?_, ?_⟩ <;> simp

/-- If `w` is braid-equivalent to `v`, then some braid brings the order sequence of `v.c` into the
order `σ.m`. -/
theorem braidEquiv_imp_exists_orderOf {v w : GenVector G σ} (h : BraidEquiv v w) :
    ∃ b : BraidGroup σ.r, ∀ j, orderOf (BranchTuple.hurwitzAction b v.c j) = σ.m j := by
  obtain ⟨b, g, hc, -, -⟩ := h
  refine ⟨b, fun j => ?_⟩
  rw [hc]
  rw [BranchTuple.smul_eq_comp, Function.comp_apply]
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.orderOf_eq, w.orderOf_c]

/-! ### The case of no branch points -/

/-- With no branch points, braid equivalence is exactly simultaneous conjugation of the handle
entries. -/
theorem braidEquiv_iff_smul_of_r_eq_zero {v w : GenVector G σ} (hr : σ.r = 0) :
    BraidEquiv v w ↔ ∃ g : G, g • v = w := by
  have hzero : ∀ _ : Fin σ.r, False := by
    intro i
    have h := i.isLt
    omega
  constructor
  · rintro ⟨b, g, _, ha, hb⟩
    refine ⟨g⁻¹, ?_⟩
    ext i
    · have h1 := congrFun ha i
      calc (g⁻¹ • v).a i = g⁻¹ * v.a i * (g⁻¹)⁻¹ := by rw [smul_a]
        _ = g⁻¹ * (MulAut.conj g (w.a i)) * (g⁻¹)⁻¹ := by
              rw [show v.a i = MulAut.conj g (w.a i) by simpa [MulAut.smul_def] using h1]
        _ = w.a i := by rw [MulAut.conj_apply]; group
    · have h1 := congrFun hb i
      calc (g⁻¹ • v).b i = g⁻¹ * v.b i * (g⁻¹)⁻¹ := by rw [smul_b]
        _ = g⁻¹ * (MulAut.conj g (w.b i)) * (g⁻¹)⁻¹ := by
              rw [show v.b i = MulAut.conj g (w.b i) by simpa [MulAut.smul_def] using h1]
        _ = w.b i := by rw [MulAut.conj_apply]; group
    · exact (hzero i).elim
  · rintro ⟨g, rfl⟩
    refine ⟨1, g⁻¹, ?_, ?_, ?_⟩
    · funext j
      rw [map_one, Equiv.Perm.one_apply, BranchTuple.smul_eq_comp, Function.comp_apply, smul_c,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · funext i
      rw [Pi.smul_apply, MulAut.smul_def, smul_a, MulAut.conj_apply]
      group
    · funext i
      rw [Pi.smul_apply, MulAut.smul_def, smul_b, MulAut.conj_apply]
      group

/-- With no branch points, braid classes are exactly the simultaneous-conjugation classes of
generating vectors. -/
def braidClassEquivInnClassOfRZero (hr : σ.r = 0) :
    BraidClass G σ ≃ MulAction.orbitRel.Quotient G (GenVector G σ) :=
  Quotient.congr (Equiv.refl _) fun v w => by
    change BraidEquiv v w ↔ (MulAction.orbitRel G (GenVector G σ)) v w
    rw [braidEquiv_iff_smul_of_r_eq_zero hr, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
      fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

end GenVector

end TauCeti
