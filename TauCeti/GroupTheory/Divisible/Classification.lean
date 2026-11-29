/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Prufer
public import TauCeti.GroupTheory.Divisible.Splitting
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Basic

import TauCeti.Algebra.Group.Finsupp
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.GroupTheory.Torsion.Decomposition
import TauCeti.Algebra.Module.Torsion.Subgroup
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Classification of divisible abelian groups

We realize the Prüfer group at a prime `p` as the `p`-primary component of the rational
circle `ℚ/ℤ`. A basis of the `p`-torsion of a divisible `p`-primary group extends to a direct
sum decomposition into copies of this group. Combining these primary decompositions with a
splitting of the torsion subgroup gives `nonempty_addEquiv_rat_pruferSum`: every divisible
abelian group is a direct sum of rational copies and prime-indexed Prüfer copies. The copies
are indexed by bases of the torsion-free quotient and the `p`-torsion of the original group,
respectively, so their cardinalities are intrinsic.

`nonempty_ratModule_quotient_torsion` supplies a rational structure on the torsion-free
quotient. Callers choose a rational structure and its basis; all classification results retain
these caller-chosen bases and scalar structures.

## Main results

* `TauCeti.nonempty_addEquiv_pruferSum`: a divisible primary group is a sum of Prüfer groups.
* `TauCeti.nonempty_addEquiv_rat_pruferSum`: the classification of divisible abelian groups.
* `TauCeti.lift_rank_quotient_torsion_eq_of_addEquiv_rat_pruferSum` and
  `TauCeti.lift_rank_torsionBy_eq_of_addEquiv_rat_pruferSum`: recover the multiplicities
  from an arbitrary decomposition.

## References

* L. Fuchs, *Abelian Groups* (2015), Chapter 4, Theorem 3.1, pp. 140–141.
* C. Weibel, *The K-book*, proof of Lemma VI.1.6 and Proposition VI.7.3.
-/

public section

namespace TauCeti

open _root_.AddSubgroup

private theorem mem_range_mapRange_pruferTorsion_iff {ι : Type*} {p : ℕ} [NeZero p]
    (x : ι →₀ prufer p) :
    x ∈ Set.range (Finsupp.mapRange (pruferTorsion p) (map_zero _)) ↔ p • x = 0 := by
  rw [Finsupp.range_mapRange, ← AddMonoidHom.coe_range, pruferTorsion_range]
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, torsionBy.nsmul_iff, Finsupp.ext_iff,
    Finsupp.smul_apply, Finsupp.zero_apply]

section Primary

variable {A ι : Type*} [AddCommGroup A] {p : ℕ}

attribute [local instance] AddSubgroup.torsionBy.zmodModule

variable [Module (ZMod p) A[p]]

private theorem exists_prufer_hom [NeZero p] [DivisibleBy A ℕ] (v : A[p]) :
    ∃ f : prufer p →+ A, ∀ a : ZMod p, f (pruferTorsion p a) = ((a • v : A[p]) : A) := by
  let : DivisibleBy A ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let g : ZMod p →+ A := (A[p]).subtype.comp
    (LinearMap.toSpanSingleton (ZMod p) A[p] v).toAddMonoidHom
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    (pruferTorsion p) (pruferTorsion_injective p) g
  exact ⟨f, fun a ↦ DFunLike.congr_fun hf a⟩

/-- A basis of the `p`-torsion of a divisible group extends to an injective map from a direct
sum of Prüfer groups, taking each canonical cyclic subgroup to its prescribed basis line. -/
theorem exists_injective_pruferSum [NeZero p] [DivisibleBy A ℕ]
    (b : Module.Basis ι (ZMod p) A[p]) :
    ∃ f : (ι →₀ prufer p) →+ A, Function.Injective f ∧
      f.comp (Finsupp.mapRange.addMonoidHom (pruferTorsion p)) =
        (A[p]).subtype.comp b.repr.symm.toAddMonoidHom := by
  classical
  choose g hg using fun i ↦ exists_prufer_hom (b i)
  let f := Finsupp.liftAddHom g
  have hcomp : f.comp (Finsupp.mapRange.addMonoidHom (pruferTorsion p)) =
      (A[p]).subtype.comp b.repr.symm.toAddMonoidHom := by
    ext i a
    simp [f, hg]
  -- Mathlib's primary-component theorem applies to the multiplicative presentation.
  have hprufer : IsAddPGroup p (prufer p) :=
    CommGroup.primaryComponent.isPGroup (G := Multiplicative (AddCircle (1 : ℚ)))
  refine ⟨f, hprufer.finsupp.injective_of_ker_torsionBy f ?_, hcomp⟩
  · intro x hx hfx
    obtain ⟨a, rfl⟩ := (mem_range_mapRange_pruferTorsion_iff x).mpr hx
    have ha : b.repr.symm a = 0 := Subtype.ext <|
      (DFunLike.congr_fun hcomp a).symm.trans hfx
    have ha0 : a = 0 := b.repr.symm.injective (ha.trans b.repr.symm.map_zero.symm)
    simp [ha0]

/-- A divisible `p`-primary abelian group is a direct sum of Prüfer `p`-groups, with copies
indexed by any chosen basis of its intrinsic `p`-torsion vector space. -/
theorem nonempty_addEquiv_pruferSum [Fact p.Prime] [DivisibleBy A ℕ] (hA : IsAddPGroup p A)
    (b : Module.Basis ι (ZMod p) A[p]) : Nonempty (A ≃+ (ι →₀ prufer p)) := by
  classical
  obtain ⟨f, hf, hcomp⟩ := exists_injective_pruferSum b
  have hdiv : f.range.IsDivisible := by
    obtain ⟨_⟩ := isDivisible_iff_nonempty_divisibleBy.mp (isDivisible_prufer p)
    have htop : (⊤ : AddSubgroup (ι →₀ prufer p)).IsDivisible :=
      isDivisible_top_iff.mpr fun _ hn ↦ DivisibleBy.surjective_smul _ ℕ hn
    have h := htop.map f
    rwa [AddSubgroup.map_top] at h
  obtain ⟨r, hr⟩ := hdiv.exists_retraction
  have hpker : ∀ x : A, p • x = 0 → r x = 0 → x = 0 := by
    intro x hx hrx
    let v : A[p] := ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
    have hv : (v : A) ∈ f.range := by
      let a := b.repr v
      refine ⟨Finsupp.mapRange (pruferTorsion p) (map_zero _) a, ?_⟩
      exact (DFunLike.congr_fun hcomp a).trans
        (congrArg Subtype.val (b.repr.symm_apply_apply v))
    have heq := hr ⟨x, hv⟩
    rw [hrx] at heq
    exact (congrArg Subtype.val heq).symm
  have hinj := hA.injective_of_ker_torsionBy r hpker
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := (r x).property
    refine ⟨y, hinj ?_⟩
    have hy' : f y = (r x : A) := hy
    rw [hy', hr]
  exact ⟨(AddEquiv.ofBijective f ⟨hf, hsurj⟩).symm⟩

end Primary

section Torsion

open scoped DirectSum

attribute [local instance] AddSubgroup.torsionBy.zmodModule

/-- A divisible torsion abelian group is a direct sum, over the primes, of Prüfer groups.
For each prime the copies are indexed by a basis of the group's own `p`-torsion. -/
theorem nonempty_addEquiv_torsion_pruferSum {A : Type*} [AddCommGroup A] [DivisibleBy A ℕ]
    (hA : IsAddTorsion A) {ι : Nat.Primes → Type*}
    [∀ p : Nat.Primes, Module (ZMod p) A[(p : ℤ)]]
    (b : ∀ p : Nat.Primes, Module.Basis (ι p) (ZMod p) A[(p : ℤ)]) :
    Nonempty (A ≃+ ⨁ p : Nat.Primes, (ι p →₀ prufer p)) := by
  classical
  have hex (p : Nat.Primes) :
      Nonempty (AddCommGroup.primaryComponent A p ≃+ (ι p →₀ prufer p)) := by
    let : Fact (p : ℕ).Prime := ⟨p.property⟩
    obtain ⟨_⟩ := isDivisible_iff_nonempty_divisibleBy.mp
      (AddCommGroup.isDivisible_primaryComponent (A := A) p p.property)
    -- Mathlib's multiplicative primary component has the same additive carrier.
    have hprimary : IsAddPGroup p (AddCommGroup.primaryComponent A p) :=
      CommGroup.primaryComponent.isPGroup (G := Multiplicative A)
    exact nonempty_addEquiv_pruferSum hprimary
      ((b p).map ((AddCommGroup.primaryComponent A p).torsionByEquivOfLE p fun x hx ↦
        ⟨1, by simpa only [pow_one] using torsionBy.nsmul_iff.mp hx⟩))
  let e := fun p ↦ Classical.choice (hex p)
  let C := fun p : Nat.Primes ↦ (AddCommGroup.primaryComponent A p).toIntSubmodule
  let eA := (AddEquiv.ofBijective (DirectSum.coeAddMonoidHom C) hA.primaryComponent_isInternal).symm
  exact ⟨eA.trans (DFinsupp.mapRange.addEquiv e)⟩

end Torsion

section Rational

open scoped DirectSum

attribute [local instance] AddSubgroup.torsionBy.zmodModule

/-- **Classification of divisible abelian groups.** The rational copies are indexed by a
basis of the torsion-free quotient, and the Prüfer copies at `p` by a basis of `A[p]`.
Consequently their cardinalities are intrinsic, although the resulting equivalence is a choice.
The rational structure on the quotient exists by `nonempty_ratModule_quotient_torsion` and is
unique. The theorem retains the caller's rational structure and chosen basis. -/
theorem nonempty_addEquiv_rat_pruferSum {A ι₀ : Type*} [AddCommGroup A] [DivisibleBy A ℕ]
    [Module ℚ (A ⧸ AddCommGroup.torsion A)] {ι : Nat.Primes → Type*}
    [∀ p : Nat.Primes, Module (ZMod p) A[(p : ℤ)]]
    (b₀ : Module.Basis ι₀ ℚ (A ⧸ AddCommGroup.torsion A))
    (b : ∀ p : Nat.Primes, Module.Basis (ι p) (ZMod p) A[(p : ℤ)]) :
    Nonempty (A ≃+ (ι₀ →₀ ℚ) × (⨁ p : Nat.Primes, (ι p →₀ prufer p))) := by
  classical
  have hD := AddCommGroup.isDivisible_torsion (A := A)
  obtain ⟨e⟩ := hD.nonempty_addEquiv_prod_quotient
  obtain ⟨_⟩ := isDivisible_iff_nonempty_divisibleBy.mp hD
  have hle (p : Nat.Primes) : A[(p : ℤ)] ≤ AddCommGroup.torsion A := by
    intro x hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨p, p.property.pos, torsionBy.nsmul_iff.mp hx⟩
  obtain ⟨eT⟩ := nonempty_addEquiv_torsion_pruferSum
    (A := AddCommGroup.torsion A)
    (fun x ↦ by
      obtain ⟨n, hn, hx⟩ := ((AddCommGroup.mem_torsion (x : A)).mp x.property).exists_nsmul_eq_zero
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hx⟩)
    (fun p ↦ (b p).map ((AddCommGroup.torsion A).torsionByEquivOfLE p (hle p)))
  exact ⟨e.trans ((AddEquiv.prodCongr eT b₀.repr.toAddEquiv).trans AddEquiv.prodComm)⟩

end Rational

section Multiplicities

open scoped DirectSum

universe u v w

private theorem isAddTorsion_pruferSum {ι : Nat.Primes → Type w} :
    IsAddTorsion (⨁ p : Nat.Primes, (ι p →₀ prufer p)) := by
  classical
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact IsOfFinAddOrder.zero
  | of p x =>
    have hprufer : IsAddPGroup p (prufer p) :=
      CommGroup.primaryComponent.isPGroup (G := Multiplicative (AddCircle (1 : ℚ)))
    exact (DirectSum.of _ p).isOfFinAddOrder (hprufer.finsupp.isAddTorsion p.property.ne_zero x)
  | add x y hx hy => exact hx.add hy

/-- In any Prüfer decomposition, the number of rational copies is the dimension of the
torsion-free quotient. -/
theorem lift_rank_quotient_torsion_eq_of_addEquiv_rat_pruferSum
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    [Module ℚ (A ⧸ AddCommGroup.torsion A)]
    (e : A ≃+ (ι₀ →₀ ℚ) × (⨁ p : Nat.Primes, (ι p →₀ prufer p))) :
    Cardinal.lift.{v} (Module.rank ℚ (A ⧸ AddCommGroup.torsion A)) =
      Cardinal.lift.{u} (Cardinal.mk ι₀) := by
  let eQ : (A ⧸ AddCommGroup.torsion A) ≃+ (ι₀ →₀ ℚ) :=
    MulEquiv.toAdditive (quotientTorsionMulEquiv isAddTorsion_pruferSum
      (AddEquiv.toMultiplicative e))
  let f := eQ.toAddMonoidHom.toRatLinearMap
  let eL := LinearEquiv.ofBijective f
    (by simpa only [f, AddMonoidHom.coe_toRatLinearMap, AddEquiv.coe_toAddMonoidHom]
      using eQ.bijective)
  simpa only [rank_finsupp_self, Cardinal.lift_uzero] using eL.lift_rank_eq

private theorem eq_zero_of_pruferSum_component_nsmul_eq_zero {ι : Nat.Primes → Type w}
    {p q : Nat.Primes} (hqp : q ≠ p) {x : ι q →₀ prufer q} (hx : (p : ℕ) • x = 0) :
    x = 0 := by
  have hprufer : IsAddPGroup q (prufer q) :=
    CommGroup.primaryComponent.isPGroup (G := Multiplicative (AddCircle (1 : ℚ)))
  have hgroup := hprufer.finsupp (ι := ι q)
  have hq := hgroup.primaryComponent_eq_bot q.property p.property (fun h ↦ hqp (Subtype.ext h))
  have hmem : x ∈ AddCommGroup.primaryComponent (ι q →₀ prufer q) p := ⟨1, by simpa using hx⟩
  rwa [hq, AddSubgroup.mem_bot] at hmem

private noncomputable def pruferSumTorsionByAddEquiv (ι₀ : Type v)
    (ι : Nat.Primes → Type w) (p : Nat.Primes) :
    (ι p →₀ ZMod p) ≃+ ((ι₀ →₀ ℚ) × (⨁ q : Nat.Primes, (ι q →₀ prufer q)))[(p : ℤ)] := by
  classical
  let : NeZero (p : ℕ) := ⟨p.property.ne_zero⟩
  let T := ⨁ q : Nat.Primes, (ι q →₀ prufer q)
  let g : (ι p →₀ ZMod p) →+ (ι p →₀ prufer p) := Finsupp.mapRange.addMonoidHom (pruferTorsion p)
  let j := (AddMonoidHom.inr (ι₀ →₀ ℚ) T).comp ((DirectSum.of _ p).comp g)
  let f := j.codRestrict ((ι₀ →₀ ℚ) × T)[(p : ℤ)] fun x ↦ by
    rw [torsionBy.nsmul_iff, ← map_nsmul]
    rw [ZModModule.char_nsmul_eq_zero (p : ℕ) x, map_zero]
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Finsupp.mapRange_injective _ (map_zero _) (pruferTorsion_injective p) <|
      DirectSum.of_injective p (congrArg (fun z ↦ (Subtype.val z).2) h)
  · intro x
    have hx := torsionBy.nsmul_iff.mp x.property
    have h₀ : x.val.1 = 0 :=
      (nsmul_eq_zero_iff_right p.property.ne_zero).mp (congrArg Prod.fst hx)
    have hq (q : Nat.Primes) : (p : ℕ) • x.val.2 q = 0 :=
      congrArg (fun z : (ι₀ →₀ ℚ) × T ↦ z.2 q) hx
    obtain ⟨y, hy⟩ := (mem_range_mapRange_pruferTorsion_iff (x.val.2 p)).mpr (hq p)
    refine ⟨y, Subtype.ext (Prod.ext h₀.symm ?_)⟩
    -- The second component of `j y` is supported at `p`, as is the element killed by `p`.
    change DirectSum.of _ p (g y) = x.val.2
    apply DFinsupp.ext
    intro q
    by_cases heq : q = p
    · subst q
      exact (DirectSum.of_eq_same _ _).trans hy
    · rw [DirectSum.of_eq_of_ne _ _ _ heq,
        eq_zero_of_pruferSum_component_nsmul_eq_zero heq (hq q)]

/-- In any Prüfer decomposition, the number of copies at `p` is the dimension of the
`p`-torsion of the original group. -/
theorem lift_rank_torsionBy_eq_of_addEquiv_rat_pruferSum
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    (p : Nat.Primes) [Module (ZMod p) A[(p : ℤ)]]
    (e : A ≃+ (ι₀ →₀ ℚ) × (⨁ q : Nat.Primes, (ι q →₀ prufer q))) :
    Cardinal.lift.{w} (Module.rank (ZMod p) A[(p : ℤ)]) =
      Cardinal.lift.{u} (Cardinal.mk (ι p)) := by
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  let eT := (e.torsionByCongr (p : ℤ)).trans (pruferSumTorsionByAddEquiv ι₀ ι p).symm
  let eL := LinearEquiv.ofBijective (eT.toAddMonoidHom.toZModLinearMap p)
    (by simpa only [AddMonoidHom.coe_toZModLinearMap, AddEquiv.coe_toAddMonoidHom]
      using eT.bijective)
  simpa only [rank_finsupp_self, Cardinal.lift_uzero] using eL.lift_rank_eq

end Multiplicities

end TauCeti
