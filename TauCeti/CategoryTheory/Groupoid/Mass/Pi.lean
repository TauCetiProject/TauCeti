/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Topology.Instances.Rat
public import TauCeti.CategoryTheory.Groupoid.Mass.Basic
public import TauCeti.Data.Finset.Finsupp
public import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Pi.Basic

/-!
# Masses of families of objects with finitely many nonzero components

Let `C i` be categories indexed by a possibly infinite type `ι`, and let the objects of each `C i`
be graded: `P i n` is the property of having grade `n`, for `n : ℕ`, the objects of grade `0` being
the zero objects. Give the index `i` a positive weight `m i`. A family `x : ∀ i, C i` whose
components have grades `ν i`, almost all zero, has total weight `∑ i, m i * ν i`. This file
computes the mass of the category of families of total weight `l`: when only finitely many indices
have weight at most `l`, it is

`mass {x | x of weight l} = ∑_ν ∏_i mass (P i (ν i))`,

the sum running over the finitely supported `ν : ι →₀ ℕ` with `∑ i, m i * ν i = l`. In terms of
generating series, `∑_l mass {x | x of weight l} X ^ l` is the Euler product over `i` of the series
`∑_n mass (P i n) X ^ (m i * n)`.

The example to keep in mind is a torsion coherent sheaf on a curve over a finite field. It is a
family, indexed by the closed points, of modules of finite length over the local rings, almost all
of which vanish; a module of length `n` at a point of degree `d` has degree `d * n`.

## Main definitions

* `TauCeti.piOfWeight P m l`: the families `x : ∀ i, C i` with grades `ν i`, almost all zero, of
  total weight `l`.

## Main results

* `TauCeti.finite_isomorphismClasses_piOfWeight`: there are finitely many isomorphism classes of
  families of weight `l`.
* `TauCeti.groupoidMass_piOfWeight_zero`: the families of weight zero have mass one.
* `TauCeti.groupoidMass_piOfWeight`: the mass of the families of weight `l` as a finite sum of
  finite products.
* `TauCeti.hasProd_mk_groupoidMass_piOfWeight`: the Euler product of the generating series.
-/

public section

open CategoryTheory Function Limits
open scoped ZeroObject PowerSeries.WithPiTopology

namespace TauCeti

/-- A product of types is finite when finitely many factors are finite and all others have at most
one element. -/
private theorem finite_pi_of_subsingleton {ι : Type*} {Q : ι → Type*} (s : Finset ι)
    (hfin : ∀ i ∈ s, Finite (Q i)) (hQ : ∀ i ∉ s, Subsingleton (Q i)) : Finite (∀ i, Q i) := by
  have : ∀ i : s, Finite (Q i) := fun i ↦ hfin i i.property
  refine .of_injective (fun (c : ∀ i, Q i) (i : s) ↦ c i) fun c c' h ↦ funext fun i ↦ ?_
  by_cases hi : i ∈ s
  · exact congrFun h ⟨i, hi⟩
  · exact (hQ i hi).elim _ _

/-- A sum over families `c` of a product of inverse cardinalities, when all but finitely many
components have one choice of weight one, is the product of the sums. -/
private theorem finsum_inv_natCard_pi {ι : Type*} {Q : ι → Type*} {A : ∀ i, Q i → Type*}
    (s : Finset ι) (hfin : ∀ i ∈ s, Finite (Q i)) (hQ : ∀ i ∉ s, Nonempty (Unique (Q i)))
    (hA : ∀ i ∉ s, ∀ q, Nonempty (Unique (A i q))) :
    ∑ᶠ c : ∀ i, Q i, (Nat.card (∀ i, A i (c i)) : ℚ)⁻¹ =
      ∏ i ∈ s, ∑ᶠ q : Q i, (Nat.card (A i q) : ℚ)⁻¹ := by
  classical
  have : ∀ i : {i // i ∉ s}, Unique (Q i) := fun i ↦ (hQ i i.property).some
  have (i : s) : Fintype (Q i) :=
    have := hfin i i.property
    Fintype.ofFinite _
  let e : (∀ i, Q i) ≃ ∀ i : s, Q i :=
    (Equiv.piEquivPiSubtypeProd (· ∈ s) Q).trans (Equiv.prodUnique _ _)
  have hcard (c : ∀ i, Q i) :
      Nat.card (∀ i, A i (c i)) = ∏ i : s, Nat.card (A i (e c i)) := by
    have : ∀ i : {i // i ∉ s}, Unique (A i (c i)) := fun i ↦ (hA i i.property _).some
    rw [← Nat.card_pi]
    exact Nat.card_congr ((Equiv.piEquivPiSubtypeProd (· ∈ s) fun i ↦ A i (c i)).trans
      (Equiv.prodUnique _ _))
  simp_rw [hcard]
  rw [finsum_comp_equiv e (f := fun c : ∀ i : s, Q i ↦
      ((∏ i : s, Nat.card (A i (c i)) : ℕ) : ℚ)⁻¹), finsum_eq_sum_of_fintype,
    ← Finset.prod_coe_sort s fun i ↦ ∑ᶠ q : Q i, (Nat.card (A i q) : ℚ)⁻¹]
  simp_rw [finsum_eq_sum_of_fintype, Nat.cast_prod, ← Finset.prod_inv_distrib]
  exact (Fintype.prod_sum fun (i : s) (q : Q i) ↦ (Nat.card (A i q) : ℚ)⁻¹).symm

universe v w u

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]

/-- **Families of total weight `l`.** For gradings `P i : ℕ → ObjectProperty (C i)` and weights
`m i`, these are the families `x : ∀ i, C i` for which there is a finitely supported `ν : ι →₀ ℕ`
with `x i` of grade `ν i` for every `i` and `∑ i, ν i * m i = l`. -/
def piOfWeight (P : ∀ i, ℕ → ObjectProperty (C i)) (m : ι → ℕ) (l : ℕ) :
    ObjectProperty (∀ i, C i) :=
  fun x ↦ ∃ ν : ι →₀ ℕ, (∀ i, P i (ν i) (x i)) ∧ Finsupp.weight m ν = l

/-- Membership in the families of total weight `l`. -/
theorem piOfWeight_iff {P : ∀ i, ℕ → ObjectProperty (C i)} {m : ι → ℕ} {l : ℕ} {x : ∀ i, C i} :
    piOfWeight P m l x ↔ ∃ ν : ι →₀ ℕ, (∀ i, P i (ν i) (x i)) ∧ Finsupp.weight m ν = l :=
  Iff.rfl

variable {P : ∀ i, ℕ → ObjectProperty (C i)}

instance [∀ i n, (P i n).IsClosedUnderIsomorphisms] (m : ι → ℕ) (l : ℕ) :
    (piOfWeight P m l).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨ν, hν, hl⟩ ↦ ⟨ν, fun i ↦ (P i (ν i)).prop_of_iso (Pi.isoApp e i) (hν i), hl⟩

section Mass

variable {m : ι → ℕ+} {l : ℕ} {s : Finset ι}

/-- The family with given grades `ν` and given isomorphism classes of components, built from the
chosen representatives of the classes. -/
private noncomputable def familyOfClasses (hs : ∀ i, (m i : ℕ) ≤ l → i ∈ s)
    (c : Σ ν : s.weightedFinsuppAntidiag m l,
      ∀ i, _root_.Quotient (isIsomorphicSetoid (P i (ν.val i)).FullSubcategory)) :
    (piOfWeight P (fun i ↦ (m i : ℕ)) l).FullSubcategory :=
  ⟨fun i ↦ (c.snd i).out.obj, c.fst.val, fun i ↦ (c.snd i).out.property,
    (Finset.mem_weightedFinsuppAntidiag_iff_weight_eq hs).mp c.fst.property⟩

/-- Every family of weight `l` is isomorphic to some `familyOfClasses`. -/
private theorem surjective_mk_familyOfClasses (hs : ∀ i, (m i : ℕ) ≤ l → i ∈ s) :
    Surjective fun c ↦ (⟦familyOfClasses (P := P) hs c⟧ : _root_.Quotient (isIsomorphicSetoid
      (piOfWeight P (fun i ↦ (m i : ℕ)) l).FullSubcategory)) := by
  intro q
  induction q using _root_.Quotient.inductionOn with
  | h x =>
    obtain ⟨x, ν, hx, hl⟩ := x
    refine ⟨⟨⟨ν, (Finset.mem_weightedFinsuppAntidiag_iff_weight_eq hs).mpr hl⟩, fun i ↦
      ⟦⟨x i, hx i⟩⟧⟩, _root_.Quotient.sound ⟨ObjectProperty.isoMk _ (Pi.isoMk fun i ↦ ?_)⟩⟩
    exact (P i (ν i)).ι.mapIso
      (_root_.Quotient.mk_out (s := isIsomorphicSetoid _) (⟨x i, hx i⟩ :
        (P i (ν i)).FullSubcategory)).some

/-- When grades are unique, a `familyOfClasses` determines the grades and the classes. -/
private theorem injective_mk_familyOfClasses [∀ i n, (P i n).IsClosedUnderIsomorphisms]
    (hdisj : ∀ i m n x, P i m x → P i n x → m = n) (hs : ∀ i, (m i : ℕ) ≤ l → i ∈ s) :
    Injective fun c ↦ (⟦familyOfClasses (P := P) hs c⟧ : _root_.Quotient (isIsomorphicSetoid
      (piOfWeight P (fun i ↦ (m i : ℕ)) l).FullSubcategory)) := by
  intro ⟨⟨ν, hν⟩, c⟩ ⟨⟨ν', hν'⟩, c'⟩ h
  obtain ⟨e⟩ := _root_.Quotient.exact h
  have e' (i : ι) : (c i).out.obj ≅ (c' i).out.obj :=
    Pi.isoApp ((piOfWeight P (fun i ↦ (m i : ℕ)) l).ι.mapIso e) i
  obtain rfl : ν = ν' := Finsupp.ext fun i ↦ hdisj i _ _ _
    ((P i (ν i)).prop_of_iso (e' i) (c i).out.property) (c' i).out.property
  obtain rfl : c = c' := funext fun i ↦
    _root_.Quotient.out_equiv_out.mp ⟨ObjectProperty.isoMk _ (e' i)⟩
  rfl

/-- The automorphisms of a family are the families of automorphisms. -/
private theorem natCard_aut_familyOfClasses (hs : ∀ i, (m i : ℕ) ≤ l → i ∈ s) (c) :
    Nat.card (Aut (familyOfClasses (P := P) hs c)) = Nat.card (∀ i, Aut (c.snd i).out) := by
  rw [← (piOfWeight P (fun i ↦ (m i : ℕ)) l).fullyFaithfulι.natCard_aut_obj]
  exact Nat.card_congr <| (Pi.autMulEquiv _).toEquiv.trans <| Equiv.piCongrRight fun i ↦
    ((P i (c.fst.val i)).fullyFaithfulι.autMulEquivOfFullyFaithful _).symm.toEquiv

/-- Objects of grade zero, being zero objects, are isomorphic in exactly one way. -/
private theorem nonempty_unique_iso_of_isZero {i : ι} (hzero : ∀ x, P i 0 x → IsZero x)
    (x y : (P i 0).FullSubcategory) : Nonempty (Unique (x ≅ y)) :=
  have h := hzero _ x.property
  ⟨⟨⟨ObjectProperty.isoMk _ (h.iso (hzero _ y.property))⟩, fun _ ↦
    Iso.ext (ObjectProperty.hom_ext _ (h.eq_of_src _ _))⟩⟩

/-- The families of total weight zero are the zero families, so they have mass `1`. -/
@[simp]
theorem groupoidMass_piOfWeight_zero [∀ i, HasZeroObject (C i)]
    (hzero : ∀ i x, P i 0 x ↔ IsZero x) :
    groupoidMass (piOfWeight P (fun i ↦ (m i : ℕ)) 0).FullSubcategory = 1 := by
  have h (x : (piOfWeight P (fun i ↦ (m i : ℕ)) 0).FullSubcategory) (i : ι) : IsZero (x.obj i) := by
    obtain ⟨ν, hν, hl⟩ := x.property
    have h0 : ν i = 0 := Nat.le_zero.mp
      ((Finsupp.le_weight (fun i ↦ (m i : ℕ)) (m i).ne_zero ν).trans_eq hl)
    have h := hν i
    rw [h0] at h
    exact (hzero i _).mp h
  have : Nonempty (piOfWeight P (fun i ↦ (m i : ℕ)) 0).FullSubcategory :=
    ⟨⟨fun _ ↦ 0, 0, fun i ↦ (hzero i _).mpr (isZero_zero _), map_zero _⟩⟩
  exact groupoidMass_eq_one fun x y ↦ ⟨⟨⟨ObjectProperty.isoMk _
    (Pi.isoMk fun i ↦ (h x i).iso (h y i))⟩, fun _ ↦
      Iso.ext (ObjectProperty.hom_ext _ (funext fun i ↦ (h x i).eq_of_src _ _))⟩⟩

/-- The grades of a family of weight `l` vanish outside `s`. -/
private theorem apply_eq_zero_of_notMem (ν : s.weightedFinsuppAntidiag m l) {i : ι} (hi : i ∉ s) :
    ν.val i = 0 :=
  Finsupp.notMem_support_iff.mp fun h ↦
    hi ((Finset.mem_weightedFinsuppAntidiag.mp ν.property).1 h)

/-- Outside `s` the components of a family of weight `l` lie in at most one isomorphism class. -/
private theorem subsingleton_quotient_of_notMem (hzero : ∀ i x, P i 0 x → IsZero x)
    (ν : s.weightedFinsuppAntidiag m l) {i : ι} (hi : i ∉ s) :
    Subsingleton (_root_.Quotient (isIsomorphicSetoid (P i (ν.val i)).FullSubcategory)) := by
  rw [apply_eq_zero_of_notMem ν hi]
  exact ⟨fun q q' ↦ _root_.Quotient.inductionOn₂ q q' fun x y ↦
    _root_.Quotient.sound ((nonempty_unique_iso_of_isZero (hzero i) x y).map fun u ↦ u.default)⟩

variable [∀ i n, Finite (_root_.Quotient (isIsomorphicSetoid (P i n).FullSubcategory))]

/-- **Finiteness.** Suppose that the objects of grade zero are zero objects, that there are finitely
many isomorphism classes in each grade and finitely many indices of weight at most `l`. Then there
are finitely many isomorphism classes of families of total weight `l`. -/
theorem finite_isomorphismClasses_piOfWeight (hzero : ∀ i x, P i 0 x → IsZero x)
    (hm : {i | (m i : ℕ) ≤ l}.Finite) :
    Finite (_root_.Quotient (isIsomorphicSetoid
      (piOfWeight P (fun i ↦ (m i : ℕ)) l).FullSubcategory)) := by
  have (ν : hm.toFinset.weightedFinsuppAntidiag m l) := finite_pi_of_subsingleton hm.toFinset
    (fun _ _ ↦ inferInstance) fun _ ↦ subsingleton_quotient_of_notMem hzero ν
  exact .of_surjective _
    (surjective_mk_familyOfClasses (s := hm.toFinset) fun i hi ↦ by simpa using hi)

variable [∀ i, HasZeroObject (C i)] [∀ i n, (P i n).IsClosedUnderIsomorphisms]

/-- **The mass of the families of total weight `l`.** Suppose that an object has at most one grade,
that the objects of grade zero are the zero objects, and that there are finitely many isomorphism
classes in each grade. If `s` is a finite set containing every index of weight at most `l`, then the
families of weight `l` have mass `∑_ν ∏_{i ∈ s} mass (P i (ν i))`, the sum running over the
`ν : ι →₀ ℕ` supported in `s` with `∑ i ∈ s, m i * ν i = l`. -/
theorem groupoidMass_piOfWeight (hdisj : ∀ i m n x, P i m x → P i n x → m = n)
    (hzero : ∀ i x, P i 0 x ↔ IsZero x) (hs : ∀ i, (m i : ℕ) ≤ l → i ∈ s) :
    groupoidMass (piOfWeight P (fun i ↦ (m i : ℕ)) l).FullSubcategory =
      ∑ ν ∈ s.weightedFinsuppAntidiag m l, ∏ i ∈ s, groupoidMass (P i (ν i)).FullSubcategory := by
  have hzero' (i : ι) (x : C i) : P i 0 x → IsZero x := (hzero i x).mp
  have hQ (ν : s.weightedFinsuppAntidiag m l) (i : ι) (hi : i ∉ s) :
      Nonempty (Unique (_root_.Quotient (isIsomorphicSetoid (P i (ν.val i)).FullSubcategory))) := by
    have := subsingleton_quotient_of_notMem hzero' ν hi
    have h0 : P i (ν.val i) 0 := by
      rw [apply_eq_zero_of_notMem ν hi]
      exact (hzero i _).mpr (isZero_zero _)
    exact ⟨⟨⟨⟦⟨0, h0⟩⟧⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩
  have hA (ν : s.weightedFinsuppAntidiag m l) (i : ι) (hi : i ∉ s)
      (x : (P i (ν.val i)).FullSubcategory) : Nonempty (Unique (Aut x)) := by
    revert x
    rw [apply_eq_zero_of_notMem ν hi]
    intro x
    obtain ⟨_⟩ := nonempty_unique_iso_of_isZero (hzero' i) x x
    exact ⟨Aut.isoEquiv.unique⟩
  have (ν : s.weightedFinsuppAntidiag m l) := finite_pi_of_subsingleton s
    (fun _ _ ↦ inferInstance) fun _ ↦ subsingleton_quotient_of_notMem hzero' ν
  rw [groupoidMass_eq_finsum _ ⟨injective_mk_familyOfClasses hdisj hs,
    surjective_mk_familyOfClasses hs⟩]
  simp_rw [natCard_aut_familyOfClasses]
  rw [finsum_sigma _ (Set.toFinite _), finsum_eq_sum_of_fintype,
    ← Finset.sum_coe_sort (s.weightedFinsuppAntidiag m l)]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp_rw [groupoidMass_eq_finsum_out]
  exact finsum_inv_natCard_pi s (A := fun i (q : _root_.Quotient (isIsomorphicSetoid
    (P i (ν.val i)).FullSubcategory)) ↦ Aut q.out) (fun _ _ ↦ inferInstance) (hQ ν)
      fun i hi _ ↦ hA ν i hi _

/-- **The Euler product for masses.** Suppose that an object has at most one grade, that the objects
of grade zero are the zero objects, that there are finitely many isomorphism classes in each grade
and finitely many indices of each weight. Then the generating series of the masses of the families
of weight `l` is the product over `i` of the series `∑_n mass (P i n) X ^ (m i * n)`, converging
coefficientwise. -/
theorem hasProd_mk_groupoidMass_piOfWeight (hdisj : ∀ i m n x, P i m x → P i n x → m = n)
    (hzero : ∀ i x, P i 0 x ↔ IsZero x) (hm : ∀ n : ℕ, {i | (m i : ℕ) ≤ n}.Finite) :
    HasProd (fun i ↦ PowerSeries.expand (m i) (m i).ne_zero
        (PowerSeries.mk fun n ↦ groupoidMass (P i n).FullSubcategory))
      (PowerSeries.mk fun l ↦
        groupoidMass (piOfWeight P (fun i ↦ (m i : ℕ)) l).FullSubcategory) := by
  -- The objects of grade zero have mass one.
  have hone (i : ι) : PowerSeries.constantCoeff
      (PowerSeries.mk fun n ↦ groupoidMass (P i n).FullSubcategory) = 1 := by
    have : Nonempty (P i 0).FullSubcategory := ⟨⟨0, (hzero i 0).mpr (isZero_zero _)⟩⟩
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact groupoidMass_eq_one (nonempty_unique_iso_of_isZero fun x ↦ (hzero i x).mp)
  convert PowerSeries.hasProd_expand hm hone using 1
  ext l
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_prod_expand,
    groupoidMass_piOfWeight (s := (hm l).toFinset) hdisj hzero fun i hi ↦ by simpa using hi]
  simp_rw [PowerSeries.coeff_mk]

end Mass

end TauCeti
