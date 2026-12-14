/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Zariski closures of subgroups of rational points

For subgroups of rational points of an affine group over a field, passing to
the reduced closed subgroups they generate can only decrease a finite relative
index. In fact the new index divides the original one.

The key is to test the finite coset cover at each prime of the closure. A product
of functions, one vanishing on each coset, vanishes on the original subgroup.
This works without any assumption that the field is algebraically closed.
In finite type the identity components of nested finite-index subgroups agree
after taking their closures. Normalization and connected generation also pass
to closures, as in the Mordell–Lawrence–Venkatesh roadmap, §0.15.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

open TauCeti.HopfAlgebra

universe u

variable {k H : Type*} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- Every prime of the closure of `S` belongs to some translate of the closure of
`T` if `T` has finite relative index in `S`. Equivalently, right translation by some
element of `S` takes the prime into the closed subgroup defined by `vanishingIdeal T`. -/
theorem exists_rightTranslation_mem_of_isFiniteRelIndex
    (T S : Subgroup (WithConv (H →ₐ[k] k))) [T.IsFiniteRelIndex S]
    {P : Ideal H} [P.IsPrime] (hP : (vanishingIdeal S).toIdeal ≤ P) :
    ∃ g : S, ∀ x ∈ vanishingIdeal T, rightTranslationAlgHom g.val x ∈ P := by
  classical
  by_contra! h
  choose x hx hn using h
  let Q := S ⧸ T.subgroupOf S
  let _ := Fintype.ofFinite Q
  obtain ⟨r, hr⟩ : ∃ r : Q → S, Function.RightInverse r QuotientGroup.mk :=
    QuotientGroup.mk_surjective.hasRightInverse
  let f (q : Q) := rightTranslationAlgHom (r q).val (x (r q))
  have hp : ∏ q, f q ∈ P := by
    apply hP
    rw [mem_toIdeal, mem_vanishingIdeal]
    intro g
    rw [map_prod]
    let q : Q := QuotientGroup.mk g⁻¹
    have hg : g * r q ∈ T.subgroupOf S := by
      simpa using QuotientGroup.eq.mp (show (QuotientGroup.mk g⁻¹ : Q) = QuotientGroup.mk (r q)
        from (hr q).symm)
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    dsimp only [f]
    rw [ofConv_rightTranslationAlgHom]
    exact (mem_vanishingIdeal T _).mp (hx (r q)) ⟨g.val * (r q).val, hg⟩
  obtain ⟨q, -, hq⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
  exact hn (r q) hq

/-- The cosets of the closure of `T` meeting the closure of `S` already meet `S`.
The original subgroups need not be nested. -/
theorem exists_mul_mem_vanishingIdeal_points_of_isFiniteRelIndex
    (T S : Subgroup (WithConv (H →ₐ[k] k))) [T.IsFiniteRelIndex S]
    {g : WithConv (H →ₐ[k] k)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
      (vanishingIdeal S) (CommAlgCat.of k k)) :
    ∃ s : S, g * s.val ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
      (vanishingIdeal T) (CommAlgCat.of k k) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hg
  have hP : (vanishingIdeal S).toIdeal ≤ RingHom.ker (g.ofConv : H →+* k) :=
    fun x hx ↦ RingHom.mem_ker.mpr (hg x (mem_toIdeal.mp hx))
  have hp := RingHom.ker_isPrime (g.ofConv : H →+* k)
  obtain ⟨s, hs⟩ := exists_rightTranslation_mem_of_isFiniteRelIndex T S hP
  refine ⟨s, (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr ?_⟩
  intro x hx
  rw [← ofConv_rightTranslationAlgHom]
  exact RingHom.mem_ker.mp (hs x hx)

/-- Passing to the rational points of the Zariski closures preserves finite relative
index, and the new index divides the old one. For infinite relative index the right
side is zero by convention. -/
theorem relIndex_vanishingIdeal_points_dvd (T S : Subgroup (WithConv (H →ₐ[k] k))) :
    (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
      (vanishingIdeal T) (CommAlgCat.of k k)).relIndex
        (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
          (vanishingIdeal S) (CommAlgCat.of k k)) ∣ T.relIndex S := by
  by_cases h : T.IsFiniteRelIndex S
  case neg =>
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, not_not] at h
    exact h.symm ▸ dvd_zero _
  let G := WithConv (H →ₐ[k] k)
  let C (U : Subgroup G) := CommHopfAlgCat.quotientPointsSubgroup
    (_root_.CommHopfAlgCat.of k H) (vanishingIdeal U) (CommAlgCat.of k k)
  have hc (U : Subgroup G) : U ≤ C U := (le_vanishingIdeal_iff U _).mp le_rfl
  let q : G ⧸ C T := QuotientGroup.mk (1 : G)
  have ho : MulAction.orbit (C S) q = MulAction.orbit S q := by
    have hh (U : Subgroup G) (u : U) : u • q = QuotientGroup.mk u.val := by
      change u.val • (QuotientGroup.mk (1 : G) : G ⧸ C T) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨s, hs⟩ := exists_mul_mem_vanishingIdeal_points_of_isFiniteRelIndex T S
        ((C S).inv_mem g.property)
      exact ⟨s, (hh S s).trans ((QuotientGroup.eq.mpr hs).symm.trans (hh _ g).symm)⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨⟨g, hc S g.property⟩, rfl⟩
  have hind (U : Subgroup G) : Nat.card (MulAction.orbit U q) = (C T).relIndex U := by
    simpa [q] using U.card_orbit_quotientGroup_mk (C T) 1
  change (C T).relIndex (C S) ∣ T.relIndex S
  rw [← hind, ho, hind]
  exact Subgroup.relIndex_dvd_of_le_left S (hc T)

/-- Any integral closed subgroup of the closure of `S` lies in the closure of
every subgroup of finite relative index in `S`. -/
theorem vanishingIdeal_le_of_isPrime_of_isFiniteRelIndex
    (T S : Subgroup (WithConv (H →ₐ[k] k))) [T.IsFiniteRelIndex S]
    {I : HopfIdeal k H} [I.toIdeal.IsPrime] (hI : vanishingIdeal S ≤ I) :
    vanishingIdeal T ≤ I := by
  obtain ⟨s, hs⟩ := exists_rightTranslation_mem_of_isFiniteRelIndex T S
    (toIdeal_le_toIdeal.mpr hI)
  let C := CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
    (vanishingIdeal T) (CommAlgCat.of k k)
  have hc : s.val ∈ C := by
    refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦ ?_
    have h : (1 : WithConv (H →ₐ[k] k)).ofConv (rightTranslationAlgHom s.val x) = 0 :=
      I.counit_eq_zero (mem_toIdeal.mp (hs x hx))
    simpa only [ofConv_rightTranslationAlgHom, one_mul] using h
  intro x hx
  have ht : rightTranslationAlgHom s.val⁻¹ x ∈ vanishingIdeal T := by
    rw [mem_vanishingIdeal]
    intro t
    rw [ofConv_rightTranslationAlgHom]
    have hmem : t.val * s.val⁻¹ ∈ C :=
      C.mul_mem ((le_vanishingIdeal_iff T _).mp le_rfl t.property) (C.inv_mem hc)
    exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hmem x hx
  simpa only [rightTranslationAlgHom_rightTranslationAlgHom_inv] using mem_toIdeal.mp (hs _ ht)

variable {K : Type u} [Field K] {A : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- The identity component of a reduced closed subgroup of an affine group of
finite type over a field has a prime defining ideal. -/
theorem isPrime_identityComponent (I : HopfIdeal K A)
    [IsReduced (FiniteTypeCommHopfAlgCat.quotient A I)] :
    I.identityComponent.toIdeal.IsPrime := by
  let Q := FiniteTypeCommHopfAlgCat.quotient A I.identityComponent
  let e := _root_.CommHopfAlgCat.ofIso I.identityComponentQuotientIso
  have hiRed := FiniteTypeCommHopfAlgCat.isReduced_identityComponent
    (FiniteTypeCommHopfAlgCat.quotient A I)
  have hr : IsReduced Q := isReduced_of_injective e.toAlgEquiv.toRingHom e.injective
  have hi : IrreducibleSpace (PrimeSpectrum Q) :=
    I.geometricallyConnected_identityComponent.irreducibleSpace K Q.obj
  have hp : (⊥ : Ideal Q).IsPrime := by
    simpa using PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hi
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (IsDomain.of_bot_isPrime Q)

/-- **Finite-index invariance of the identity component.** The Zariski closures of
a subgroup of rational points and of any finite-index subgroup have the same
identity component as closed subgroup schemes. -/
theorem identityComponent_vanishingIdeal_eq_of_isFiniteRelIndex
    {T S : Subgroup (WithConv (A →ₐ[K] K))} (h : T ≤ S) [T.IsFiniteRelIndex S] :
    (vanishingIdeal T).identityComponent = (vanishingIdeal S).identityComponent := by
  have hr : IsReduced (FiniteTypeCommHopfAlgCat.quotient A (vanishingIdeal S)) :=
    isReduced_quotient_vanishingIdeal S
  have hp := isPrime_identityComponent (A := A) (vanishingIdeal S)
  apply le_antisymm
  · exact identityComponent_le_of_le
      (vanishingIdeal_le_of_isPrime_of_isFiniteRelIndex T S (le_identityComponent _))
      (geometricallyConnected_identityComponent _)
  · apply identityComponent_le_of_le _ (geometricallyConnected_identityComponent _)
    apply le_trans _ (le_identityComponent _)
    exact (le_vanishingIdeal_iff T _).mpr (h.trans ((le_vanishingIdeal_iff S _).mp le_rfl))

/-- If `S` normalizes `T`, the reduced closed subgroup generated by `S` is contained
in the scheme-theoretic normalizer of the reduced closed subgroup generated by `T`.
In particular every rational point normalizing `T` also normalizes its closure. -/
theorem normalizer_vanishingIdeal_le_of_le_normalizer
    {T S : Subgroup (WithConv (H →ₐ[k] k))} (h : S ≤ Subgroup.normalizer (T : Set _)) :
    (vanishingIdeal T).normalizer ≤ vanishingIdeal S := by
  rw [le_vanishingIdeal_iff]
  intro g hg
  rw [mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq]
  have key (s : WithConv (H →ₐ[k] k)) (hs : s ∈ S) :
      vanishingIdeal T ≤ (vanishingIdeal T).conjugate s := by
    intro x hx
    rw [mem_conjugate, mem_vanishingIdeal]
    intro t
    change (toConv (t.val.ofConv.comp (pointConjugationAlgHom s))).ofConv x = 0
    rw [comp_pointConjugationAlgHom_self]
    exact (mem_vanishingIdeal T x).mp hx
      ⟨_, (Subgroup.mem_normalizer_iff.mp (h hs) t.val).mp t.property⟩
  apply le_antisymm _ (key g hg)
  simpa only [conjugate_inv_conjugate, conjugate_conjugate_inv] using
    conjugate_mono g (key g⁻¹ (S.inv_mem hg))

/-- A closed subgroup of the normalizer of `J` meets `J` in a normal subgroup.
Together with `normalizer_vanishingIdeal_le_of_le_normalizer` this gives normality
of the closure of a normal subgroup in the closure of its ambient subgroup. -/
theorem isNormal_map_of_normalizer_le {B : _root_.CommHopfAlgCat k}
    {I J : HopfIdeal k B} (h : J.normalizer ≤ I) :
    (J.map (CommHopfAlgCat.mkQuotient B I).hom).IsNormal := by
  have hm := (isNormal_map_normalizer J).map (CommHopfAlgCat.quotientMapOfLe B h).hom
  rw [map_map] at hm
  rw [← CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe B h]
  exact hm

/-- If each of a family of point subgroups has connected closure, the subgroup
they generate also has connected closure. The subgroups need not be closed. -/
theorem geometricallyConnected_vanishingIdeal_iSup {ι : Type*}
    (S : ι → Subgroup (WithConv (A →ₐ[K] K)))
    (h : ∀ i, geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient A (vanishingIdeal (S i))).obj) :
    geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient A (vanishingIdeal (⨆ i, S i))).obj := by
  let I := vanishingIdeal (⨆ i, S i)
  have he : I.identityComponent = I := by
    refine le_antisymm ?_ (le_identityComponent _)
    apply (le_vanishingIdeal_iff _ _).mpr
    apply iSup_le
    intro i
    apply (le_vanishingIdeal_iff _ _).mp
    apply identityComponent_le_of_le _ (h i)
    exact (le_vanishingIdeal_iff _ _).mpr
      ((le_iSup S i).trans ((le_vanishingIdeal_iff _ _).mp le_rfl))
  have hc := geometricallyConnected_identityComponent I
  rw [he] at hc
  exact hc

end TauCeti.HopfIdeal
