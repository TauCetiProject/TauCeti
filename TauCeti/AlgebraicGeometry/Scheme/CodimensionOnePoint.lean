/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Topology.KrullDimension
import TauCeti.RingTheory.Ideal.Height
import TauCeti.Topology.KrullDimension.Basic

/-!
# Codimension-one points of a scheme

A point of a scheme has codimension one when its coheight for the specialization order is one,
equivalently when it is the generic point of an irreducible closed subset of codimension one.
This file introduces the subtype of such points. A codimension-one point has no codimension-one
generization other than itself. This identifies the codimension-one points in a union of prime
divisors as their generic points. For an irreducible scheme with Noetherian underlying space,
a nonempty open subset contains all but finitely many codimension-one points, by
Mathlib's `NoetherianSpace.finite_coheight_one_of_closure_ne_univ` applied to the closed
complement.

Codimension-one points index prime divisors, and they arise as centres of places of the function
field. The common definition and facts in this file are independent of either theory.

## Main declarations

* `TauCeti.AlgebraicGeometry.CodimensionOnePoint`: the codimension-one points of a scheme.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.eq_of_specializes`: a codimension-one
  generization of a codimension-one point is equal to it.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.coe_ne_of_ringKrullDim_stalk_ne_one`: a
  codimension-one point differs from every point whose local ring does not have dimension one.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.two_le_coheight_of_specializes`: a proper
  specialization of a codimension-one point has codimension at least two.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.two_le_coheight_of_mem_closure_of_ne` and
  `CodimensionOnePoint.isClosed_singleton_of_mem_closure_of_ne`: a point of a prime divisor other
  than its generic point has codimension at least two, and on a scheme of dimension at most two it
  is closed.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.two_le_coheight_of_mem_closure_inter_closure`,
  `CodimensionOnePoint.ringKrullDim_stalk_eq_two_of_mem_closure_inter_closure` and
  `CodimensionOnePoint.isClosed_singleton_of_mem_closure_inter_closure`:
  a common point of two distinct prime divisors has codimension at least two; when its codimension
  is at most two it has a local ring of dimension two, and on a scheme of dimension at most two it
  is closed.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.notMem_iff_mem_range_of_compl_eq_iUnion_closure`:
  if the complement of an open is a union of prime divisors, its codimension-one points are their
  generic points.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.finite_setOfPred_notMem`: a nonempty open of an
  irreducible scheme with Noetherian underlying space misses only finitely many codimension-one
  points.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.exists_mem_finite_notMem`: every point of a
  locally Noetherian irreducible scheme has an open neighbourhood containing only finitely many
  codimension-one points outside a given nonempty open.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.exists_mem_forall_notMem_specializes`: every point
  of a locally Noetherian irreducible scheme has an open neighbourhood whose codimension-one points
  outside a given nonempty open are all generizations of the point.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.mem_minimalPrimes_of_notMem_basicOpen` and
  `TauCeti.AlgebraicGeometry.CodimensionOnePoint.ofMemMinimalPrimes`: for a nonzerodivisor `a` of a
  Noetherian ring `R`, the codimension-one points of `Spec R` outside `D(a)` are the primes minimal
  over `a`.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.mapOfIsOpenImmersion`: pushforward of a
  codimension-one point along an open immersion, with its injectivity, range characterization,
  and functoriality lemmas.
-/

public section

open CategoryTheory Order AlgebraicGeometry TopologicalSpace

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- A codimension-one point of a scheme: a point of coheight one for the specialization order,
that is, the generic point of an irreducible closed subset of codimension one. -/
abbrev CodimensionOnePoint (X : Scheme.{u}) : Type u :=
  {x : X // coheight x = 1}

namespace CodimensionOnePoint

/-- On an open of dimension at most one, a property known at its generic points
can be checked at the points of codimension one. -/
theorem forall_mem_iff_of_coheight_le_one {X : Scheme.{u}} {U : X.Opens}
    (hU : ∀ x ∈ U, coheight x ≤ 1) (P : X → Prop)
    (h0 : ∀ x ∈ U, coheight x = 0 → P x) :
    (∀ x ∈ U, P x) ↔ ∀ p : CodimensionOnePoint X, (p : X) ∈ U → P p := by
  refine ⟨fun h p ↦ h p, fun h x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (hU x hx) with h1 | hlt
  · exact h ⟨x, h1⟩ hx
  · exact h0 x hx (Order.lt_one_iff.mp hlt)

/-- The global form of the codimension-one test on a scheme of dimension at most one. -/
theorem forall_iff_of_coheight_le_one {X : Scheme.{u}}
    (hX : ∀ x : X, coheight x ≤ 1) (P : X → Prop) (h0 : ∀ x, coheight x = 0 → P x) :
    (∀ x, P x) ↔ ∀ p : CodimensionOnePoint X, P p := by
  simpa using forall_mem_iff_of_coheight_le_one (U := ⊤) (fun x _ ↦ hX x) P (fun x _ ↦ h0 x)

/-- A codimension-one point admits no codimension-one generization other than itself. -/
lemma eq_of_specializes {X : Scheme.{u}} {x y : CodimensionOnePoint X}
    (h : (y : X) ⤳ (x : X)) : y = x := by
  refine Subtype.ext (h.antisymm ?_).eq
  by_contra hxy
  have := coheight_add_one_le <|
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h) (mt Scheme.le_iff_specializes.mp hxy)
  norm_num [x.property, y.property] at this

/-- A codimension-one point differs from every point whose local ring does not have Krull
dimension one, such as a closed point of a surface: the local ring at a codimension-one point has
dimension one. -/
theorem coe_ne_of_ringKrullDim_stalk_ne_one {X : Scheme.{u}} (x : CodimensionOnePoint X) {p : X}
    (hp : ringKrullDim (X.presheaf.stalk p) ≠ 1) : (x : X) ≠ p := by
  rintro rfl
  exact hp (by rw [ringKrullDim_stalk_eq_coheight, x.property, WithBot.coe_one])

/-- **Proper specializations of a codimension-one point have codimension at least two.** -/
theorem two_le_coheight_of_specializes {X : Scheme.{u}} (i : CodimensionOnePoint X) {x : X}
    (h : (i : X) ⤳ x) (hne : ¬x ⤳ (i : X)) : 2 ≤ coheight x := by
  have h2 := coheight_add_one_le (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h)
    (mt Scheme.le_iff_specializes.mp hne))
  rwa [i.property, one_add_one_eq_two] at h2

/-- **Points of a prime divisor other than its generic point have codimension at least two.** A
point of the closure of a codimension-one point `i`, other than `i` itself, is a proper
specialization of `i`. -/
theorem two_le_coheight_of_mem_closure_of_ne {X : Scheme.{u}} {i : CodimensionOnePoint X} {x : X}
    (hx : x ∈ closure {(i : X)}) (hne : x ≠ i) : 2 ≤ coheight x := by
  have hix : (i : X) ⤳ x := specializes_iff_mem_closure.mpr hx
  exact i.two_le_coheight_of_specializes hix fun h ↦ hne (h.antisymm hix).eq

/-- **Common points of two prime divisors have codimension at least two.** A point lying on the
closures of two distinct codimension-one points is a proper specialization of each of them. -/
theorem two_le_coheight_of_mem_closure_inter_closure {X : Scheme.{u}}
    {i j : CodimensionOnePoint X} {x : X} (hij : i ≠ j)
    (hx : x ∈ closure {(i : X)} ∩ closure {(j : X)}) : 2 ≤ coheight x :=
  two_le_coheight_of_mem_closure_of_ne hx.1 fun h ↦
    hij (eq_of_specializes (h ▸ specializes_iff_mem_closure.mpr hx.2)).symm

/-- **Common points of two prime divisors of codimension at most two.** A point of codimension
at most two lying on the closures of two distinct codimension-one points, such as a common point of
two prime divisors on a regular model of a curve over a discrete valuation ring, has a local ring of
dimension two. -/
theorem ringKrullDim_stalk_eq_two_of_mem_closure_inter_closure {X : Scheme.{u}}
    {i j : CodimensionOnePoint X} {x : X} (hx2 : coheight x ≤ 2) (hij : i ≠ j)
    (hx : x ∈ closure {(i : X)} ∩ closure {(j : X)}) :
    ringKrullDim (X.presheaf.stalk x) = 2 := by
  rw [ringKrullDim_stalk_eq_coheight,
    le_antisymm hx2 (two_le_coheight_of_mem_closure_inter_closure hij hx)]
  norm_cast

/-- **Points of a prime divisor on a surface are closed, except its generic point.** On a scheme
all of whose points have codimension at most two, a point of the closure of a codimension-one point
`i`, other than `i` itself, has codimension two, so it has no proper specialization. -/
theorem isClosed_singleton_of_mem_closure_of_ne {X : Scheme.{u}} {i : CodimensionOnePoint X}
    {x : X} (hX : ∀ y : X, coheight y ≤ 2) (hx : x ∈ closure {(i : X)}) (hne : x ≠ i) :
    IsClosed ({x} : Set X) :=
  TauCeti.isClosed_singleton_of_forall_coheight_le_of_coheight_eq (n := 2) hX
    (le_antisymm (hX x) (two_le_coheight_of_mem_closure_of_ne hx hne))

/-- **Common points of two prime divisors on a surface are closed.** On a scheme all of whose
points have codimension at most two, a point lying on the closures of two distinct codimension-one
points has codimension two, the largest possible, so it has no proper specialization. -/
theorem isClosed_singleton_of_mem_closure_inter_closure {X : Scheme.{u}}
    {i j : CodimensionOnePoint X} {x : X} (hX : ∀ y : X, coheight y ≤ 2) (hij : i ≠ j)
    (hx : x ∈ closure {(i : X)} ∩ closure {(j : X)}) : IsClosed ({x} : Set X) :=
  isClosed_singleton_of_mem_closure_of_ne hX hx.1 fun h ↦
    hij (eq_of_specializes (h ▸ specializes_iff_mem_closure.mpr hx.2)).symm

/-- A codimension-one point lies outside an open subset `U` exactly when it is the generic point
of one of the prime divisors `closure {Dᵢ}` whose union is the complement of `U`. -/
theorem notMem_iff_mem_range_of_compl_eq_iUnion_closure {X : Scheme.{u}} {U : X.Opens} {ι : Type*}
    {D : ι → CodimensionOnePoint X} (h : (U : Set X)ᶜ = ⋃ i, closure {(D i : X)})
    (x : CodimensionOnePoint X) : (x : X) ∉ U ↔ x ∈ Set.range D := by
  constructor
  · intro hx
    have hx' : (x : X) ∈ (U : Set X)ᶜ := hx
    rw [h, Set.mem_iUnion] at hx'
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, eq_of_specializes (specializes_iff_mem_closure.mpr hi)⟩
  · rintro ⟨i, rfl⟩
    have hi : (D i : X) ∈ ⋃ j, closure {(D j : X)} :=
      Set.mem_iUnion.mpr ⟨i, subset_closure rfl⟩
    rw [← h] at hi
    exact hi

/-- A nonempty open subset of an irreducible scheme with Noetherian underlying space contains all
but finitely many codimension-one points. -/
lemma finite_setOfPred_notMem {X : Scheme.{u}} [IrreducibleSpace X]
    [NoetherianSpace X] (U : X.Opens) [Nonempty U] :
    {x : CodimensionOnePoint X | (x : X) ∉ U}.Finite := by
  have hU := U.isOpen.isClosed_compl
  have : QuasiSober ((U : Set X)ᶜ : Set X) := hU.isClosedEmbedding_subtypeVal.quasiSober
  refine ((NoetherianSpace.finite_coheight_one_of_closure_ne_univ (p := (U : Set X)ᶜ) ?_).preimage
    Subtype.val_injective.injOn).subset fun x hx ↦ ⟨hx, x.property⟩
  rw [hU.closure_eq]
  exact fun h ↦ (Set.nonempty_coe_sort.mp ‹Nonempty U›).ne_empty (compl_eq_top.mp h)

/-- An open condition true at the generic point fails in only finitely many
codimension-one points. -/
theorem finite_setOfPred_not_of_isOpen {X : Scheme.{u}} [IrreducibleSpace X]
    [NoetherianSpace X] {p : X → Prop} (ho : IsOpen {x | p x})
    (hp : p (genericPoint X)) :
    {x : CodimensionOnePoint X | ¬ p x}.Finite := by
  let U : X.Opens := ⟨_, ho⟩
  have : Nonempty U := ⟨⟨_, hp⟩⟩
  exact CodimensionOnePoint.finite_setOfPred_notMem U

/-- Pushforward of a codimension-one point along an open immersion. -/
def mapOfIsOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (y : CodimensionOnePoint U) : CodimensionOnePoint X :=
  ⟨j y, (coheight_eq_of_isOpenImmersion j).trans y.property⟩

/-- Coercing `CodimensionOnePoint.mapOfIsOpenImmersion j y` to `X` gives `j y`. -/
@[simp] theorem coe_mapOfIsOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (y : CodimensionOnePoint U) : (mapOfIsOpenImmersion j y : X) = j y := (rfl)

/-- `CodimensionOnePoint.mapOfIsOpenImmersion j` is injective. -/
theorem mapOfIsOpenImmersion_injective {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Function.Injective (mapOfIsOpenImmersion j) :=
  fun _ _ h ↦ Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h))

/-- `CodimensionOnePoint.mapOfIsOpenImmersion j` is injective in simp normal form. -/
@[simp] theorem mapOfIsOpenImmersion_eq_iff {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {y₁ y₂ : CodimensionOnePoint U} :
    mapOfIsOpenImmersion j y₁ = mapOfIsOpenImmersion j y₂ ↔ y₁ = y₂ :=
  (mapOfIsOpenImmersion_injective j).eq_iff

/-- A codimension-one point lies in the range of `mapOfIsOpenImmersion j` iff its underlying point
lies in `Set.range j` (not `@[simp]`; see `range_mapOfIsOpenImmersion`). -/
theorem mem_range_mapOfIsOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {η : CodimensionOnePoint X} :
    η ∈ Set.range (mapOfIsOpenImmersion j) ↔ (η : X) ∈ Set.range j :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨u, hu⟩ ↦
    ⟨⟨u, (coheight_eq_of_isOpenImmersion j).symm.trans (hu.symm ▸ η.property)⟩, Subtype.ext hu⟩⟩

/-- The range of `mapOfIsOpenImmersion j` is the preimage of `Set.range j` under coercion. -/
@[simp] theorem range_mapOfIsOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Set.range (mapOfIsOpenImmersion j) = Subtype.val ⁻¹' Set.range j :=
  Set.ext fun _ ↦ mem_range_mapOfIsOpenImmersion j

/-- Pushforward of codimension-one points along the identity is the identity. -/
@[simp] theorem mapOfIsOpenImmersion_id {X : Scheme.{u}} (y : CodimensionOnePoint X) :
    mapOfIsOpenImmersion (𝟙 X) y = y := Subtype.ext (by simp)

/-- Pushforward of codimension-one points is functorial under composition of open immersions. -/
@[simp] theorem mapOfIsOpenImmersion_comp {U V X : Scheme.{u}} (f : U ⟶ V) (g : V ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (y : CodimensionOnePoint U) :
    mapOfIsOpenImmersion (f ≫ g) y = mapOfIsOpenImmersion g (mapOfIsOpenImmersion f y) :=
  Subtype.ext (Scheme.Hom.comp_apply f g y.val)

/-- A scheme isomorphism induces an equivalence on codimension-one points. -/
def isoCongr {X Y : Scheme.{u}} (e : X ≅ Y) : CodimensionOnePoint X ≃ CodimensionOnePoint Y where
  toFun := mapOfIsOpenImmersion e.hom
  invFun := mapOfIsOpenImmersion e.inv
  left_inv x := by
    exact Subtype.ext (Scheme.hom_inv_apply e x.val)
  right_inv y := by
    exact Subtype.ext (Scheme.inv_hom_apply e y.val)

/-- The forward equivalence applies the isomorphism to the underlying point. -/
@[simp] theorem coe_isoCongr_apply {X Y : Scheme.{u}} (e : X ≅ Y) (x : CodimensionOnePoint X) :
    (isoCongr e x : Y) = e.hom x := by
  exact coe_mapOfIsOpenImmersion e.hom x

/-- The inverse equivalence applies the inverse isomorphism to the underlying point. -/
@[simp] theorem coe_isoCongr_symm_apply {X Y : Scheme.{u}} (e : X ≅ Y)
    (y : CodimensionOnePoint Y) : ((isoCongr e).symm y : X) = e.inv y := by
  exact coe_mapOfIsOpenImmersion e.inv y

/-- Every point `x` of a locally Noetherian irreducible scheme has an open neighbourhood containing
only finitely many codimension-one points outside a nonempty open `U`: an affine neighbourhood of
`x` has Noetherian underlying space, so `CodimensionOnePoint.finite_setOfPred_notMem` applies to
it. -/
theorem exists_mem_finite_notMem {X : Scheme.{u}} [IrreducibleSpace X] [IsLocallyNoetherian X]
    (U : X.Opens) [Nonempty U] (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ {y : CodimensionOnePoint X | (y : X) ∈ V ∧ (y : X) ∉ U}.Finite := by
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : NoetherianSpace V.toScheme := noetherianSpace_of_isAffineOpen V hV
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : IrreducibleSpace V.toScheme := V.ι.isOpenEmbedding.irreducibleSpace
  have : Nonempty (V.ι ⁻¹ᵁ U) := by
    obtain ⟨y, hyU, hyV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen
      (Set.nonempty_coe_sort.mp ‹_›) ⟨x, hxV⟩
    exact ⟨⟨⟨y, hyV⟩, hyU⟩⟩
  refine ⟨V, hxV, ((finite_setOfPred_notMem (V.ι ⁻¹ᵁ U)).image
    (mapOfIsOpenImmersion V.ι)).subset fun y ⟨hyV, hyU⟩ ↦ ?_⟩
  obtain ⟨z, hz⟩ := (mem_range_mapOfIsOpenImmersion V.ι).mpr (by rwa [Scheme.Opens.range_ι])
  exact ⟨z, fun hzU ↦ hyU (hz ▸ hzU), hz⟩

/-- Every point `x` of a locally Noetherian irreducible scheme has an open neighbourhood whose
codimension-one points outside a nonempty open `U` are all generizations of `x`: a neighbourhood
of `x` contains only finitely many codimension-one points outside `U`, and the closures of those
not specializing to `x` can be removed. -/
theorem exists_mem_forall_notMem_specializes {X : Scheme.{u}} [IrreducibleSpace X]
    [IsLocallyNoetherian X] (U : X.Opens) [Nonempty U] (x : X) : ∃ W : X.Opens, x ∈ W ∧
      ∀ y : CodimensionOnePoint X, (y : X) ∈ W → (y : X) ∉ U → (y : X) ⤳ x := by
  obtain ⟨V, hxV, hfin⟩ := exists_mem_finite_notMem U x
  -- The finitely many codimension-one points of `V` outside `U` not specializing to `x`.
  let T : Set X := Subtype.val '' ({y : CodimensionOnePoint X | (y : X) ∈ V ∧ (y : X) ∉ U} ∩
    {y | ¬ (y : X) ⤳ x})
  have hT : T.Finite := (hfin.inter_of_left _).image _
  refine ⟨⟨V ∩ (⋃ y ∈ T, closure {y})ᶜ,
    V.isOpen.inter (hT.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl⟩,
    ⟨hxV, ?_⟩, fun y ⟨hyV, hy⟩ hyU ↦ ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    rintro _ ⟨z, ⟨-, hzx⟩, rfl⟩ hxz
    exact hzx (specializes_iff_mem_closure.mpr hxz)
  · by_contra hyx
    exact hy (Set.mem_iUnion₂.mpr ⟨y, ⟨y, ⟨⟨hyV, hyU⟩, hyx⟩, rfl⟩, subset_closure rfl⟩)

section BasicOpen

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {a : R}

/-- For a nonzerodivisor `a` of a Noetherian ring `R`, a codimension-one point of `Spec R` outside
`D(a)` is a prime minimal over `a`. -/
theorem mem_minimalPrimes_of_notMem_basicOpen (ξ : CodimensionOnePoint (Spec (.of R)))
    (ha : a ∈ nonZeroDivisors R) (hξ : (ξ : Spec (.of R)) ∉ PrimeSpectrum.basicOpen a) :
    ξ.val.asIdeal ∈ (Ideal.span {a}).minimalPrimes := by
  have : ξ.val.asIdeal.IsPrime := ξ.val.isPrime
  exact Ideal.mem_minimalPrimes_of_height_le
    ((Ideal.span_singleton_le_iff_mem _).2 (not_not.mp hξ))
    (by rw [(idealHeight_eq_coheight (.of R) ξ).trans ξ.property]
        exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors ha)

/-- For a nonzerodivisor `a` of a Noetherian ring `R`, a prime `P` minimal over `a` as a
codimension-one point of `Spec R`, by Krull's principal ideal theorem. It lies outside `D(a)`,
see `TauCeti.AlgebraicGeometry.CodimensionOnePoint.ofMemMinimalPrimes_notMem_basicOpen`. -/
def ofMemMinimalPrimes (ha : a ∈ nonZeroDivisors R) {P : Ideal R}
    (hP : P ∈ (Ideal.span {a}).minimalPrimes) : CodimensionOnePoint (Spec (.of R)) :=
  ⟨⟨P, hP.1.1⟩, (idealHeight_eq_coheight (.of R) ⟨P, hP.1.1⟩).symm.trans <|
    Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton
      (fun _ hq h ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h hq ha) hP⟩

/-- The underlying point of `ofMemMinimalPrimes` is the given minimal prime. -/
@[simp] theorem coe_ofMemMinimalPrimes (ha : a ∈ nonZeroDivisors R) {P : Ideal R}
    (hP : P ∈ (Ideal.span {a}).minimalPrimes) :
    (ofMemMinimalPrimes ha hP : Spec (.of R)) = ⟨P, hP.1.1⟩ := (rfl)

/-- The prime of `CodimensionOnePoint.ofMemMinimalPrimes ha hP` is `P`. -/
theorem asIdeal_ofMemMinimalPrimes (ha : a ∈ nonZeroDivisors R) {P : Ideal R}
    (hP : P ∈ (Ideal.span {a}).minimalPrimes) :
    (ofMemMinimalPrimes ha hP).val.asIdeal = P :=
  (rfl)

/-- A prime minimal over `a`, as a codimension-one point of `Spec R`, lies outside `D(a)`. -/
theorem ofMemMinimalPrimes_notMem_basicOpen (ha : a ∈ nonZeroDivisors R) {P : Ideal R}
    (hP : P ∈ (Ideal.span {a}).minimalPrimes) :
    (ofMemMinimalPrimes ha hP : Spec (.of R)) ∉ PrimeSpectrum.basicOpen a := fun h ↦
  h ((asIdeal_ofMemMinimalPrimes ha hP).symm ▸ hP.1.2 (Ideal.mem_span_singleton_self a))

end BasicOpen

end CodimensionOnePoint

end AlgebraicGeometry

end TauCeti
