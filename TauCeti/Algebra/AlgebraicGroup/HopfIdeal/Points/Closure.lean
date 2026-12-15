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
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Zariski closures of subgroups of rational points

For subgroups of rational points of an affine group over a field, the relative
index of the rational points of their Zariski closures divides the original
relative index.

The key is to test the finite coset cover at each prime of the closure. A product
of functions, one vanishing on each coset, vanishes on the original subgroup.
This works without any assumption that the field is algebraically closed.
In finite type the identity components of nested finite-index subgroups agree
after taking their closures. Conjugation by a rational point commutes with
taking closures. The closure of a normal subgroup is normal in the ambient
closure, and subgroups with connected closures generate a subgroup with
connected closure in finite type.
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
theorem exists_rightTranslationAlgHom_mem_of_isFiniteRelIndex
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
      have hq : (QuotientGroup.mk g⁻¹ : Q) = QuotientGroup.mk (r q) := (hr q).symm
      simpa using QuotientGroup.eq.mp hq
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    dsimp only [f]
    rw [ofConv_rightTranslationAlgHom]
    exact (mem_vanishingIdeal T _).mp (hx (r q)) ⟨g.val * (r q).val, hg⟩
  obtain ⟨q, -, hq⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
  exact hn (r q) hq

/-- Among rational points, each coset of the closure of `T` meeting the closure of `S`
already meets `S`. The original subgroups need not be nested. -/
theorem exists_mul_mem_quotientPointsSubgroup_vanishingIdeal_of_isFiniteRelIndex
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
  obtain ⟨s, hs⟩ := exists_rightTranslationAlgHom_mem_of_isFiniteRelIndex T S hP
  refine ⟨s, (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr ?_⟩
  intro x hx
  rw [← ofConv_rightTranslationAlgHom]
  exact RingHom.mem_ker.mp (hs x hx)

/-- Passing to the rational points of the Zariski closures preserves finite relative
index, and the new index divides the old one. For infinite relative index the right
side is zero by convention. -/
theorem relIndex_quotientPointsSubgroup_vanishingIdeal_dvd (T S : Subgroup (WithConv (H →ₐ[k] k))) :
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
  let q : G ⧸ C T := QuotientGroup.mk (1 : G)
  have ho : MulAction.orbit (C S) q = MulAction.orbit S q := by
    have hh (U : Subgroup G) (u : U) : u • q = QuotientGroup.mk u.val := by
      dsimp only [q]
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨s, hs⟩ := exists_mul_mem_quotientPointsSubgroup_vanishingIdeal_of_isFiniteRelIndex T S
        ((C S).inv_mem g.property)
      exact ⟨s, (hh S s).trans ((QuotientGroup.eq.mpr hs).symm.trans (hh _ g).symm)⟩
    · rintro _ ⟨g, rfl⟩
      -- Both subgroup actions restrict the same left action of `G` on its cosets.
      exact ⟨⟨g, le_quotientPointsSubgroup_vanishingIdeal S g.property⟩, rfl⟩
  have hind (U : Subgroup G) : Nat.card (MulAction.orbit U q) = (C T).relIndex U := by
    simpa [q] using U.card_orbit_quotientGroup_mk (C T) 1
  have he : (C T).relIndex (C S) = (C T).relIndex S := by rw [← hind, ho, hind]
  exact he.dvd.trans (Subgroup.relIndex_dvd_of_le_left S
    (le_quotientPointsSubgroup_vanishingIdeal T))

/-- Any integral closed subgroup of the closure of `S` lies in the closure of
every subgroup of finite relative index in `S`. -/
theorem vanishingIdeal_le_of_isPrime_of_isFiniteRelIndex
    (T S : Subgroup (WithConv (H →ₐ[k] k))) [T.IsFiniteRelIndex S]
    {I : HopfIdeal k H} [I.toIdeal.IsPrime] (hI : vanishingIdeal S ≤ I) :
    vanishingIdeal T ≤ I := by
  obtain ⟨s, hs⟩ := exists_rightTranslationAlgHom_mem_of_isFiniteRelIndex T S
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
      C.mul_mem (le_quotientPointsSubgroup_vanishingIdeal T t.property) (C.inv_mem hc)
    exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hmem x hx
  simpa only [rightTranslationAlgHom_rightTranslationAlgHom_inv] using mem_toIdeal.mp (hs _ ht)

variable {K : Type u} [Field K] {A : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- **Finite-index invariance of the identity component.** The Zariski closures of
a subgroup of rational points and of any finite-index subgroup have the same
identity component as closed subgroup schemes. -/
theorem identityComponent_vanishingIdeal_eq_of_isFiniteRelIndex
    {T S : Subgroup (WithConv (A →ₐ[K] K))} (h : T ≤ S) [T.IsFiniteRelIndex S] :
    (vanishingIdeal T).identityComponent = (vanishingIdeal S).identityComponent := by
  have hr : IsReduced (FiniteTypeCommHopfAlgCat.quotient A (vanishingIdeal S)) :=
    isReduced_quotient_vanishingIdeal S
  have hp := isPrime_identityComponent (H := A) (vanishingIdeal S)
  apply le_antisymm
  · exact identityComponent_le_of_le
      (vanishingIdeal_le_of_isPrime_of_isFiniteRelIndex T S (le_identityComponent _))
      (geometricallyConnected_identityComponent _)
  · apply identityComponent_le_of_le _ (geometricallyConnected_identityComponent _)
    apply le_trans _ (le_identityComponent _)
    exact vanishingIdeal_anti h

/-- Conjugating a subgroup of rational points and taking its closure commute. -/
theorem conjugate_vanishingIdeal (T : Subgroup (WithConv (H →ₐ[k] k)))
    (g : WithConv (H →ₐ[k] k)) :
    (vanishingIdeal T).conjugate g = vanishingIdeal (T.map (MulAut.conj g)) := by
  ext x
  rw [mem_conjugate, mem_vanishingIdeal, mem_vanishingIdeal]
  have he (t : WithConv (H →ₐ[k] k)) :
      t.ofConv (pointConjugationAlgHom g x) = (MulAut.conj g t).ofConv x := by
    simpa only [WithConv.ofConv_toConv, AlgHom.comp_apply, MulAut.conj_apply] using
      congrArg (fun z : WithConv (H →ₐ[k] k) ↦ z.ofConv x) (comp_pointConjugationAlgHom_self g t)
  constructor
  · intro h
    rintro ⟨_, t, ht, rfl⟩
    exact (he t).symm.trans (h ⟨t, ht⟩)
  · intro h t
    exact (he t.val).trans (h ⟨_, Subgroup.mem_map_of_mem _ t.property⟩)

/-- A rational point normalizing a subgroup also normalizes its closure. -/
theorem conjugate_vanishingIdeal_eq_of_mem_normalizer
    {T : Subgroup (WithConv (H →ₐ[k] k))} {g : WithConv (H →ₐ[k] k)}
    (hg : g ∈ Subgroup.normalizer (T : Set _)) :
    (vanishingIdeal T).conjugate g = vanishingIdeal T := by
  rw [conjugate_vanishingIdeal, Subgroup.mem_normalizer_iff_map_conj_eq.mp hg]

/-- If `S` normalizes `T`, the reduced closed subgroup generated by `S` is contained
in the scheme-theoretic normalizer of the reduced closed subgroup generated by `T`. -/
theorem normalizer_vanishingIdeal_le_of_le_normalizer
    {T S : Subgroup (WithConv (H →ₐ[k] k))} (h : S ≤ Subgroup.normalizer (T : Set _)) :
    (vanishingIdeal T).normalizer ≤ vanishingIdeal S := by
  rw [le_vanishingIdeal_iff]
  intro g hg
  rw [mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq]
  exact conjugate_vanishingIdeal_eq_of_mem_normalizer (h hg)

/-- If `S` normalizes `T`, the intersection of their closures is normal in the closure of `S`. -/
theorem isNormal_map_vanishingIdeal_of_le_normalizer
    {T S : Subgroup (WithConv (H →ₐ[k] k))} (h : S ≤ Subgroup.normalizer (T : Set _)) :
    ((vanishingIdeal T).map (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
      (vanishingIdeal S)).hom).IsNormal :=
  isNormal_map_of_normalizer_le (H := _root_.CommHopfAlgCat.of k H)
    (I := vanishingIdeal S) (J := vanishingIdeal T)
    (normalizer_vanishingIdeal_le_of_le_normalizer h)

/-- The closure of a normal subgroup is normal in the closure of its ambient subgroup. -/
theorem isNormal_map_vanishingIdeal_of_normal_subgroupOf
    {T S : Subgroup (WithConv (H →ₐ[k] k))} (h : T ≤ S) [hn : (T.subgroupOf S).Normal] :
    ((vanishingIdeal T).map (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
      (vanishingIdeal S)).hom).IsNormal :=
  isNormal_map_vanishingIdeal_of_le_normalizer
    ((Subgroup.normal_subgroupOf_iff_le_normalizer h).mp hn)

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
    exact vanishingIdeal_anti (le_iSup S i)
  have hc := geometricallyConnected_identityComponent I
  rw [he] at hc
  exact hc

end TauCeti.HopfIdeal
