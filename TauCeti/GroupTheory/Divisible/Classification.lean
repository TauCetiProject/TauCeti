/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Prufer
public import TauCeti.GroupTheory.Divisible.Splitting
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.GroupTheory.Divisible.RatModule

import TauCeti.Algebra.DirectSum.Torsion
import TauCeti.Algebra.Group.Finsupp
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.GroupTheory.Torsion.Decomposition
import TauCeti.Algebra.Module.Torsion.Subgroup
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Classification of divisible abelian groups

For prime `p`, `TauCeti.ratCirclePrimaryComponent p` is the Prüfer group, realized as the
`p`-primary component of `ℚ/ℤ`. The supplied bases label the summands in the classification
of divisible abelian groups. The returned equivalences specify their rational coordinate and
their inverse on the canonical cyclic subgroups, so the relation to the bases is explicit.

`nonempty_ratModule_quotient_torsion` supplies a rational structure on the torsion-free
quotient. Callers supply that structure, the `ZMod p` structures and all bases.

## Main results

* `Module.Basis.exists_injective_addMonoidHom_ratCirclePrimarySum`: a divisible subgroup
  containing the `p`-torsion suffices to embed the sum into the ambient group, along the prescribed
  basis lines, even for a nonprime nonzero modulus.
* `IsAddPGroup.exists_addEquiv_ratCirclePrimarySum`: classification of divisible `p`-primary
  groups for nonzero `p`, given a `ZMod p` basis of their `p`-torsion.
* `IsAddTorsion.exists_addEquiv_pruferSum`: classification of divisible torsion groups.
* `Module.Basis.exists_addEquiv_rat_pruferSum`: classification of divisible abelian groups.
* `AddEquiv.lift_rank_quotient_torsion_eq_lift_mk` and
  `AddEquiv.lift_rank_torsionBy_eq_lift_mk`: recover multiplicities from any decomposition.
* `AddEquiv.lift_rank_torsionBy_eq_lift_mk_of_ratCirclePrimarySum`: recover the multiplicity
  in a single-primary decomposition.

## References

* L. Fuchs, *Abelian Groups* (2015), Chapter 4, Theorem 3.1, pp. 140–141.
* C. Weibel, *The K-book*, proof of Lemma VI.1.6 and Proposition VI.7.3.
-/

public section

namespace TauCeti

open _root_.AddSubgroup

private noncomputable def ratCirclePrimarySumTorsionByAddEquiv (ι : Type*)
    (p : ℕ) [NeZero p] :
    (ι →₀ ZMod p) ≃+ (ι →₀ ratCirclePrimaryComponent p)[(p : ℤ)] :=
  (Finsupp.mapRange.addEquiv
    ((AddMonoidHom.ofInjective
      (ZMod.toRatCirclePrimaryComponent_injective p (dvd_pow_self p one_ne_zero))).trans
      (AddEquiv.addSubgroupCongr
        (ZMod.range_toRatCirclePrimaryComponent p (dvd_pow_self p one_ne_zero))))).trans
    (AddSubgroup.torsionByFinsuppEquiv ι (ratCirclePrimaryComponent p) (p : ℤ))

@[simp]
private theorem ratCirclePrimarySumTorsionByAddEquiv_apply_coe
    (ι : Type*) (p : ℕ) [NeZero p] (a : ι →₀ ZMod p) :
    (ratCirclePrimarySumTorsionByAddEquiv ι p a : ι →₀ ratCirclePrimaryComponent p) =
      Finsupp.mapRange (ZMod.toRatCirclePrimaryComponent p
        (dvd_pow_self p one_ne_zero)) (map_zero _) a := by
  ext i
  simp only [ratCirclePrimarySumTorsionByAddEquiv, AddEquiv.trans_apply,
    AddSubgroup.torsionByFinsuppEquiv_apply_coe, Finsupp.mapRange.addEquiv_apply,
    Finsupp.mapRange_apply, AddEquiv.addSubgroupCongr_apply,
    AddMonoidHom.ofInjective_apply]

section Primary

variable {A ι : Type*} [AddCommGroup A] {p : ℕ}

attribute [local instance] AddSubgroup.torsionBy.zmodModule

variable [Module (ZMod p) A[p]]

private theorem exists_ratCirclePrimaryComponent_hom [NeZero p]
    (D : AddSubgroup A) (hD : D.IsDivisible) (hle : A[p] ≤ D) (v : A[p]) :
    ∃ f : ratCirclePrimaryComponent p →+ A,
      ∀ a : ZMod p,
        f (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self p one_ne_zero) a) =
          ((a • v : A[p]) : A) := by
  have := isDivisible_iff_isDivisibleBy.mp hD
  let g : ZMod p →+ D := ((A[p]).inclusion hle).comp
    (LinearMap.toSpanSingleton (ZMod p) A[p] v).toAddMonoidHom
  obtain ⟨f, hf⟩ := (Module.Baer.of_isDivisibleBy D).extension_property_addMonoidHom
    (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self p one_ne_zero))
    (ZMod.toRatCirclePrimaryComponent_injective p (dvd_pow_self p one_ne_zero)) g
  exact ⟨D.subtype.comp f, fun a ↦ congrArg Subtype.val (DFunLike.congr_fun hf a)⟩

/-- If a divisible subgroup contains the `p`-torsion of `A`, a basis of that torsion extends
to an injective additive map into `A` from a sum of copies of the `p`-primary component of
`ℚ/ℤ`, sending their cyclic subgroups to the prescribed basis lines. For prime `p`, the summands
are Prüfer groups. -/
theorem _root_.Module.Basis.exists_injective_addMonoidHom_ratCirclePrimarySum [NeZero p]
    (b : Module.Basis ι (ZMod p) A[p]) (D : AddSubgroup A) (hD : D.IsDivisible)
    (hle : A[p] ≤ D) :
    ∃ f : (ι →₀ ratCirclePrimaryComponent p) →+ A, Function.Injective f ∧
      f.comp (Finsupp.mapRange.addMonoidHom
        (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self p one_ne_zero))) =
        (A[p]).subtype.comp b.repr.symm.toAddMonoidHom := by
  classical
  choose g hg using fun i ↦ exists_ratCirclePrimaryComponent_hom D hD hle (b i)
  let f := Finsupp.liftAddHom g
  have hcomp : f.comp (Finsupp.mapRange.addMonoidHom
    (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self p one_ne_zero))) =
      (A[p]).subtype.comp b.repr.symm.toAddMonoidHom := by
    ext i a
    simp [f, hg]
  have hprimary : IsAddPGroup p (ratCirclePrimaryComponent p) :=
    _root_.AddCommGroup.primaryComponent.isAddPGroup (AddCircle (1 : ℚ)) p
  refine ⟨f, hprimary.finsupp.injective_of_eq_zero_of_nsmul_eq_zero_of_map_eq_zero f ?_, hcomp⟩
  · intro x hx hfx
    obtain ⟨a, ha⟩ := (ratCirclePrimarySumTorsionByAddEquiv ι p).surjective
      ⟨x, torsionBy.nsmul_iff.mpr hx⟩
    have he : Finsupp.mapRange
        (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self p one_ne_zero)) (map_zero _) a = x := by
      simpa only [ratCirclePrimarySumTorsionByAddEquiv_apply_coe] using
        congrArg Subtype.val ha
    subst x
    have ha : b.repr.symm a = 0 := Subtype.ext <|
      (DFunLike.congr_fun hcomp a).symm.trans hfx
    have ha0 : a = 0 := b.repr.symm.injective (ha.trans b.repr.symm.map_zero.symm)
    simp [ha0]

/-- A divisible `p`-primary group with a basis of its `p`-torsion is a sum of copies of the
`p`-primary component of `ℚ/ℤ`. The inverse sends each canonical cyclic generator to the
specified basis line. For prime `p`, the summands are Prüfer groups. -/
theorem _root_.IsAddPGroup.exists_addEquiv_ratCirclePrimarySum [NeZero p] [IsDivisibleBy A ℕ]
    (hA : IsAddPGroup p A) (b : Module.Basis ι (ZMod p) A[p]) :
    ∃ e : A ≃+ (ι →₀ ratCirclePrimaryComponent p), ∀ (i : ι) (a : ZMod p),
      e.symm (Finsupp.single i
        (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self p one_ne_zero) a)) =
        ((a • b i : A[p]) : A) := by
  classical
  have htop : (⊤ : AddSubgroup A).IsDivisible :=
    isDivisible_top_iff.mpr fun _ hn ↦ IsDivisibleBy.surjective_smul _ ℕ hn
  obtain ⟨f, hf, hcomp⟩ := b.exists_injective_addMonoidHom_ratCirclePrimarySum ⊤ htop le_top
  have hdiv : f.range.IsDivisible := by
    have := isDivisible_iff_isDivisibleBy.mp (isDivisible_ratCirclePrimaryComponent p)
    have htop : (⊤ : AddSubgroup (ι →₀ ratCirclePrimaryComponent p)).IsDivisible :=
      isDivisible_top_iff.mpr fun _ hn ↦ IsDivisibleBy.surjective_smul _ ℕ hn
    have h := htop.map f
    rwa [AddSubgroup.map_top] at h
  obtain ⟨r, hr⟩ := hdiv.exists_retraction
  have hpker : ∀ x : A, p • x = 0 → r x = 0 → x = 0 := by
    intro x hx hrx
    let v : A[p] := ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
    have hv : (v : A) ∈ f.range := by
      let a := b.repr v
      refine ⟨Finsupp.mapRange
        (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self p one_ne_zero)) (map_zero _) a, ?_⟩
      exact (DFunLike.congr_fun hcomp a).trans
        (congrArg Subtype.val (b.repr.symm_apply_apply v))
    have heq := hr ⟨x, hv⟩
    rw [hrx] at heq
    exact (congrArg Subtype.val heq).symm
  have hinj := hA.injective_of_eq_zero_of_nsmul_eq_zero_of_map_eq_zero r hpker
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := (r x).property
    refine ⟨y, hinj ?_⟩
    have hy' : f y = (r x : A) := hy
    rw [hy', hr]
  have hbij : Function.Bijective f := ⟨hf, hsurj⟩
  refine ⟨(AddEquiv.ofBijective f hbij).symm, fun i a ↦ ?_⟩
  rw [AddEquiv.symm_symm, AddEquiv.ofBijective_apply]
  simpa using DFunLike.congr_fun hcomp (Finsupp.single i a)

end Primary

section Torsion

open scoped DirectSum

attribute [local instance] AddSubgroup.torsionBy.zmodModule

/-- A divisible torsion abelian group is a sum of Prüfer groups indexed by bases of its
`p`-torsion. The inverse sends canonical cyclic generators to the specified basis lines. -/
theorem _root_.IsAddTorsion.exists_addEquiv_pruferSum {A : Type*} [AddCommGroup A]
    [IsDivisibleBy A ℕ] (hA : IsAddTorsion A) {ι : Nat.Primes → Type*}
    [∀ p : Nat.Primes, Module (ZMod p) A[(p : ℤ)]]
    (b : ∀ p : Nat.Primes, Module.Basis (ι p) (ZMod p) A[(p : ℤ)]) :
    ∃ e : A ≃+ ⨁ p : Nat.Primes, (ι p →₀ ratCirclePrimaryComponent p),
      ∀ (p : Nat.Primes) (i : ι p) (a : ZMod p),
        e.symm (DirectSum.of _ p
          (Finsupp.single i
            (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a))) =
          ((a • b p i : A[(p : ℤ)]) : A) := by
  classical
  have hle (p : Nat.Primes) : A[(p : ℤ)] ≤ AddCommGroup.primaryComponent A p := by
    intro x hx
    exact ⟨1, by simpa only [pow_one] using torsionBy.nsmul_iff.mp hx⟩
  let B (p : Nat.Primes) :=
    (b p).map ((AddCommGroup.primaryComponent A p).torsionByEquivOfLE p (hle p))
  have hex (p : Nat.Primes) :
      ∃ e : AddCommGroup.primaryComponent A p ≃+ (ι p →₀ ratCirclePrimaryComponent p),
        ∀ (i : ι p) (a : ZMod p),
          e.symm (Finsupp.single i
            (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a)) =
            ((a • B p i : (AddCommGroup.primaryComponent A p)[(p : ℤ)]) :
              AddCommGroup.primaryComponent A p) := by
    let : Fact (p : ℕ).Prime := ⟨p.property⟩
    have := isDivisible_iff_isDivisibleBy.mp
      (AddCommGroup.isDivisible_primaryComponent (A := A) p)
    exact (_root_.AddCommGroup.primaryComponent.isAddPGroup A p).exists_addEquiv_ratCirclePrimarySum
      (B p)
  choose e he using hex
  let C := fun p : Nat.Primes ↦ (AddCommGroup.primaryComponent A p).toIntSubmodule
  let eA := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom C) hA.primaryComponent_isInternal
  refine ⟨eA.symm.trans (DFinsupp.mapRange.addEquiv e), fun p i a ↦ ?_⟩
  rw [AddEquiv.symm_trans_apply, AddEquiv.symm_symm]
  have hmap := (DFunLike.congr_fun (DFinsupp.mapRange.addEquiv_symm e)
    (DirectSum.of _ p
      (Finsupp.single i
        (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a)))).trans
    ((DFinsupp.mapRange.addEquiv_apply (fun p ↦ (e p).symm) _).trans
      (DFinsupp.mapRange_single (hf := fun p ↦ map_zero (e p).symm)))
  refine (congrArg eA hmap).trans ((congrArg
    (fun x : AddCommGroup.primaryComponent A p ↦ eA (DirectSum.of _ p x))
    (he p i a)).trans ?_)
  exact (AddEquiv.ofBijective_apply _ _ _).trans
    ((DirectSum.coeAddMonoidHom_of C p _).trans (by simp [B, ← map_smul]))

end Torsion

section Rational

open scoped DirectSum

attribute [local instance] AddSubgroup.torsionBy.zmodModule

/-- **Classification of divisible abelian groups.** The rational coordinate is the supplied
basis representation of the torsion-free quotient. The inverse sends cyclic generators in the
Prüfer summands to the supplied `p`-torsion basis lines. The caller chooses both scalar
structures and bases. In the `i`th Prüfer summand at `p`, the inverse sends
`ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a` to `a • b p i`. -/
theorem _root_.Module.Basis.exists_addEquiv_rat_pruferSum {A ι₀ : Type*} [AddCommGroup A]
    [IsDivisibleBy A ℕ] [Module ℚ (A ⧸ AddCommGroup.torsion A)]
    {ι : Nat.Primes → Type*} [∀ p : Nat.Primes, Module (ZMod p) A[(p : ℤ)]]
    (b₀ : Module.Basis ι₀ ℚ (A ⧸ AddCommGroup.torsion A))
    (b : ∀ p : Nat.Primes, Module.Basis (ι p) (ZMod p) A[(p : ℤ)]) :
    ∃ e : A ≃+ (ι₀ →₀ ℚ) × (⨁ p : Nat.Primes, (ι p →₀ ratCirclePrimaryComponent p)),
      (∀ x : A, (e x).1 = b₀.repr (QuotientAddGroup.mk x)) ∧
      ∀ (p : Nat.Primes) (i : ι p) (a : ZMod p),
        e.symm (0, DirectSum.of _ p
          (Finsupp.single i
            (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a))) =
          ((a • b p i : A[(p : ℤ)]) : A) := by
  classical
  let D := AddCommGroup.torsion A
  have hD := AddCommGroup.isDivisible_torsion (A := A)
  obtain ⟨e, he, hei⟩ := hD.exists_addEquiv_prod_quotient
  have := isDivisible_iff_isDivisibleBy.mp hD
  have hle (p : Nat.Primes) : A[(p : ℤ)] ≤ D := by
    intro x hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨p, p.property.pos, torsionBy.nsmul_iff.mp hx⟩
  let B (p : Nat.Primes) := (b p).map (D.torsionByEquivOfLE p (hle p))
  have hT : IsAddTorsion D := by
    intro x
    obtain ⟨n, hn, hx⟩ := ((AddCommGroup.mem_torsion (x : A)).mp x.property).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hx⟩
  obtain ⟨eT, heT⟩ := hT.exists_addEquiv_pruferSum B
  have hprod (x : D × (A ⧸ D)) :
      AddEquiv.prodCongr eT b₀.repr.toAddEquiv x = (eT x.1, b₀.repr x.2) := rfl
  have hprod_symm (x) :
      (AddEquiv.prodCongr eT b₀.repr.toAddEquiv).symm x =
        (eT.symm x.1, b₀.repr.symm x.2) := rfl
  refine ⟨e.trans ((AddEquiv.prodCongr eT b₀.repr.toAddEquiv).trans AddEquiv.prodComm),
    fun x ↦ ?_, fun p i a ↦ ?_⟩
  · simp only [AddEquiv.trans_apply, AddEquiv.coe_prodComm, hprod]
    exact congrArg b₀.repr (he x)
  · simp only [AddEquiv.symm_trans_apply, AddEquiv.coe_prodComm_symm, hprod_symm,
      Prod.swap_prod_mk, map_zero]
    rw [heT, hei]
    simp [B, ← map_smul]

end Rational

section Multiplicities

open scoped DirectSum

universe u v w

private theorem isAddTorsion_pruferSum {ι : Nat.Primes → Type w} :
    IsAddTorsion (⨁ p : Nat.Primes, (ι p →₀ ratCirclePrimaryComponent p)) :=
  IsAddTorsion.directSum fun p ↦
    (_root_.AddCommGroup.primaryComponent.isAddPGroup (AddCircle (1 : ℚ)) p).finsupp.isAddTorsion
      p.property.ne_zero

/-- In any Prüfer decomposition, the number of rational copies is the dimension of the
torsion-free quotient. -/
theorem _root_.AddEquiv.lift_rank_quotient_torsion_eq_lift_mk
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    [Module ℚ (A ⧸ AddCommGroup.torsion A)]
    (e : A ≃+ (ι₀ →₀ ℚ) × (⨁ p : Nat.Primes, (ι p →₀ ratCirclePrimaryComponent p))) :
    Cardinal.lift.{v} (Module.rank ℚ (A ⧸ AddCommGroup.torsion A)) =
      Cardinal.lift.{u} (Cardinal.mk ι₀) := by
  let π := (AddMonoidHom.fst (ι₀ →₀ ℚ) _).comp e.toAddMonoidHom
  have hsurj : Function.Surjective π := by
    intro x
    exact ⟨e.symm (x, 0), by simp [π]⟩
  have hker : AddCommGroup.torsion A = π.ker := by
    ext x
    rw [AddCommGroup.mem_torsion, AddMonoidHom.mem_ker,
      ← e.injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom), IsOfFinAddOrder.prod_iff]
    simp [π, isOfFinAddOrder_iff_eq_zero, isAddTorsion_pruferSum (e x).2]
  let eQ : (A ⧸ AddCommGroup.torsion A) ≃+ (ι₀ →₀ ℚ) :=
    QuotientAddGroup.liftEquiv _ hsurj hker
  let f := eQ.toAddMonoidHom.toRatLinearMap
  let eL := LinearEquiv.ofBijective f
    (by simpa only [f, AddMonoidHom.coe_toRatLinearMap, AddEquiv.coe_toAddMonoidHom]
      using eQ.bijective)
  simpa only [rank_finsupp_self, Cardinal.lift_uzero] using eL.lift_rank_eq

private theorem eq_zero_of_pruferSum_component_nsmul_eq_zero {ι : Nat.Primes → Type w}
    {p q : Nat.Primes} (hqp : q ≠ p) {x : ι q →₀ ratCirclePrimaryComponent q}
    (hx : (p : ℕ) • x = 0) :
    x = 0 := by
  have hprufer : IsAddPGroup q (ratCirclePrimaryComponent q) :=
    _root_.AddCommGroup.primaryComponent.isAddPGroup (AddCircle (1 : ℚ)) q
  have hgroup := hprufer.finsupp (ι := ι q)
  have hq := hgroup.primaryComponent_eq_bot
    ((Nat.coprime_primes q.property p.property).mpr (fun h ↦ hqp (Subtype.ext h)))
  have hmem : x ∈ AddCommGroup.primaryComponent (ι q →₀ ratCirclePrimaryComponent q) p :=
    ⟨1, by simpa using hx⟩
  rwa [hq, AddSubgroup.mem_bot] at hmem

/-- The index cardinality of a sum of copies of the `p`-primary component of `ℚ/ℤ` is
the rank of its `p`-torsion over `ZMod p`, for `1 < p`. -/
theorem _root_.AddEquiv.lift_rank_torsionBy_eq_lift_mk_of_ratCirclePrimarySum
    {p : ℕ} {A : Type u} {ι : Type v} [AddCommGroup A]
    [Module (ZMod p) A[(p : ℤ)]] (e : A ≃+ (ι →₀ ratCirclePrimaryComponent p))
    (hp : 1 < p) :
    Cardinal.lift.{v} (Module.rank (ZMod p) A[(p : ℤ)]) =
      Cardinal.lift.{u} (Cardinal.mk ι) := by
  let : NeZero p := ⟨by omega⟩
  let : Fact (1 < p) := ⟨hp⟩
  let eT := (e.torsionByCongr (p : ℤ)).trans (ratCirclePrimarySumTorsionByAddEquiv ι p).symm
  simpa only [rank_finsupp_self, Cardinal.lift_uzero] using
    lift_rank_eq_of_equiv_equiv (id : ZMod p → ZMod p) eT Function.bijective_id (ZMod.map_smul eT)

private noncomputable def pruferSumTorsionByAddEquiv (ι₀ : Type v)
    (ι : Nat.Primes → Type w) (p : Nat.Primes) :
    (ι p →₀ ZMod p) ≃+
      ((ι₀ →₀ ℚ) × (⨁ q : Nat.Primes, (ι q →₀ ratCirclePrimaryComponent q)))[(p : ℤ)] := by
  classical
  let : NeZero (p : ℕ) := ⟨p.property.ne_zero⟩
  let T := ⨁ q : Nat.Primes, (ι q →₀ ratCirclePrimaryComponent q)
  let g := ratCirclePrimarySumTorsionByAddEquiv (ι p) p
  let j := (AddMonoidHom.inr (ι₀ →₀ ℚ) T).comp ((DirectSum.of _ p).comp
    ((torsionBy (ι p →₀ ratCirclePrimaryComponent p) (p : ℤ)).subtype.comp g.toAddMonoidHom))
  let f := j.codRestrict ((ι₀ →₀ ℚ) × T)[(p : ℤ)] fun x ↦ by
    rw [torsionBy.nsmul_iff, ← map_nsmul]
    rw [ZModModule.char_nsmul_eq_zero (p : ℕ) x, map_zero]
  have hf (x : ι p →₀ ZMod p) : (f x : (ι₀ →₀ ℚ) × T) =
      (0, DirectSum.of _ p (g x : ι p →₀ ratCirclePrimaryComponent p)) := by
    simp only [f, AddMonoidHom.codRestrict_apply, j, AddMonoidHom.comp_apply,
      AddMonoidHom.inr_apply, AddSubgroup.subtype_apply, AddEquiv.coe_toAddMonoidHom]
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have h' := congrArg (fun z ↦ (Subtype.val z).2) h
    rw [hf, hf] at h'
    exact g.injective (Subtype.ext (DirectSum.of_injective p h'))
  · intro x
    have hx := torsionBy.nsmul_iff.mp x.property
    have h₀ : x.val.1 = 0 :=
      (nsmul_eq_zero_iff_right p.property.ne_zero).mp (congrArg Prod.fst hx)
    have hq (q : Nat.Primes) : (p : ℕ) • x.val.2 q = 0 :=
      congrArg (fun z : (ι₀ →₀ ℚ) × T ↦ z.2 q) hx
    obtain ⟨y, hy⟩ := g.surjective ⟨x.val.2 p, torsionBy.nsmul_iff.mpr (hq p)⟩
    refine ⟨y, Subtype.ext ?_⟩
    rw [hf]
    apply Prod.ext h₀.symm
    apply DFinsupp.ext
    intro q
    by_cases heq : q = p
    · subst q
      exact (DirectSum.of_eq_same _ _).trans (congrArg Subtype.val hy)
    · rw [DirectSum.of_eq_of_ne _ _ _ heq,
        eq_zero_of_pruferSum_component_nsmul_eq_zero heq (hq q)]

/-- In any Prüfer decomposition, the number of copies at `p` is the dimension of the
`p`-torsion of the original group. -/
theorem _root_.AddEquiv.lift_rank_torsionBy_eq_lift_mk
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    (e : A ≃+ (ι₀ →₀ ℚ) × (⨁ q : Nat.Primes, (ι q →₀ ratCirclePrimaryComponent q)))
    (p : Nat.Primes) [Module (ZMod p) A[(p : ℤ)]] :
    Cardinal.lift.{w} (Module.rank (ZMod p) A[(p : ℤ)]) =
      Cardinal.lift.{u} (Cardinal.mk (ι p)) := by
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  let eT := (e.torsionByCongr (p : ℤ)).trans (pruferSumTorsionByAddEquiv ι₀ ι p).symm
  simpa only [rank_finsupp_self, Cardinal.lift_uzero] using
    lift_rank_eq_of_equiv_equiv (id : ZMod p → ZMod p) eT Function.bijective_id (ZMod.map_smul eT)

end Multiplicities

end TauCeti
