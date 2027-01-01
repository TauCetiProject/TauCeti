/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.KillingForm
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Descent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.KillingForm
import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Reductive.SpreadingOut
import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.KillingForm
import TauCeti.RingTheory.FiniteType.GenericPointLifting
import TauCeti.RingTheory.Smooth.Generic
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Borel and parabolic subgroups spread out from the generic fibre

Let `A` be a domain with fraction field `K` of characteristic zero, let `G` be an affine group
scheme of finite type over `A` whose generic fibre is a connected reductive group, and let `P` be a
closed subgroup scheme of `G`. If the generic fibre of `P` is a parabolic subgroup, then `P` is a
parabolic subgroup of `G` over a nonempty principal open subset of `Spec A`: it is smooth there and
all its geometric fibres are parabolic. The same holds for Borel subgroups. The base need not be
noetherian, and the residue characteristics can be positive.

Smoothness spreads out for any algebra of finite type. For the fibres, let `L` be an algebraic
closure of `K`. A Borel subgroup of `G_L` is the dynamic subgroup `P(λ)` of a cocharacter `λ` of
`G_L` whose centralizer `Z(λ)` is a torus. This cocharacter is defined over a finitely generated
subalgebra `A'` of `L`, and there the following hold.

* The quotients of the coordinate ring defining `P(λ)` and `Z(λ)` are smooth, hence flat, over `A'`.
  So containments between `P(λ)` and `P`, and the commutativity of `Z(λ)`, descend from `L` to `A'`
  and hold on all fibres.
* By the Killing form criterion
  `TauCeti.HopfIdeal.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_of_killingForm`, the fibre of
  `P(λ)` is a Borel subgroup as soon as no nonzero vector of negative weight for `λ` is orthogonal
  to the vectors of opposite weight. This holds over `L` as the characteristic is zero, and it is an
  open condition on `Spec A'`.

Finally, the geometric points of a nonempty open subset of `Spec A` lift to `Spec A'`.

## Main results

* `TauCeti.HopfIdeal.IsParabolic.exists_ne_zero_forall_isParabolicOver_baseChange`: parabolic
  subgroups spread out from the generic fibre.
* `TauCeti.HopfIdeal.IsBorel.exists_ne_zero_forall_isBorelOver_baseChange`: Borel subgroups spread
  out from the generic fibre.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXVI, Définition 1.1.
* B. Conrad, *Reductive Group Schemes* (2014), §5.2. The proof here replaces the deformation theory
  of parabolic subgroups by cocharacters and the Killing form.
-/

public section

open CategoryTheory Module TauCeti.Cocharacter
open scoped TensorProduct

namespace TauCeti

universe u

/-- The weight space of weight `n` of a cocharacter `l` on the Lie algebra. -/
local notation "W(" l ", " n ")" => Derivation.adjointWeightSpace
  (BialgHom.comp (BialgEquiv.toBialgHom (AddMonoidAlgebra.toMultiplicativeBialgEquiv _ _ ℤ)) l)
  (Multiplicative.ofAdd n)

/-- If the Killing pairings of the weight spaces of weights `n < 0` and `-n` of a cocharacter
separate points on the left over some extension `L` of the domain `R`, then they do so over every
`R`-algebra in which a suitable nonzero element of `R` is invertible. -/
private theorem exists_ne_zero_forall_separatingLeft_baseChangeCocharacter {R H : Type u}
    [CommRing R] [IsDomain R] [CommRing H] [HopfAlgebra R H]
    [Module.Finite R (Bialgebra.CotangentSpace R H)] [Module.Free R (Bialgebra.CotangentSpace R H)]
    (l : H →ₐc[R] LaurentPolynomial R) (L : Type u) [CommRing L] [Algebra R L] [FaithfulSMul R L]
    (hL : ∀ n : ℤ, n < 0 →
      ((killingForm L (Dual L (Bialgebra.CotangentSpace L (L ⊗[R] H)))).domRestrict₁₂
        W(l.baseChangeCocharacter L, n) W(l.baseChangeCocharacter L, -n)).SeparatingLeft) :
    ∃ a : R, a ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra R S], IsUnit (algebraMap R S a) →
      ∀ n : ℤ, n < 0 →
        ((killingForm S (Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)))).domRestrict₁₂
          W(l.baseChangeCocharacter S, n) W(l.baseChangeCocharacter S, -n)).SeparatingLeft := by
  let π : H →ₐc[R] MonoidAlgebra R (Multiplicative ℤ) :=
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l
  let πS (S : Type u) [CommRing S] [Algebra R S] :
      S ⊗[R] H →ₐc[S] MonoidAlgebra S (Multiplicative ℤ) :=
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv S S ℤ).toBialgHom.comp (l.baseChangeCocharacter S)
  have hπ (S : Type u) [CommRing S] [Algebra R S] (h : H) :
      πS S (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom _ (Algebra.ofId R S) (π h) := by
    ext n
    simpa [πS, π, Algebra.ofId_apply] using
      l.coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul S h n
  obtain ⟨a, ha, hκ⟩ := Derivation.exists_ne_zero_forall_separatingLeft_domRestrict₁₂_killingForm π
    (Multiplicative.ofAdd '' {n | n < 0}) (by
      rintro _ ⟨n, hn, rfl⟩
      rw [← ofAdd_neg]
      exact Derivation.separatingLeft_domRestrict₁₂_killingForm_of_baseChange π (πS L)
        (hπ L) (hL n hn))
  refine ⟨a, ha, fun S _ _ hS n hn ↦ ?_⟩
  rw [ofAdd_neg]
  exact hκ S hS (πS S) (hπ S) _ ⟨n, hn, rfl⟩

/-- Let `G = Spec H` be a reductive group scheme over a domain `R` with a fraction field of
characteristic zero, and let `l` be a cocharacter of `G` with commutative centralizer. Outside a
hypersurface, the geometric fibres of `P(l)` are Borel subgroups. -/
private theorem exists_ne_zero_forall_isBorelOverAlgClosed_parabolicDefiningHopfIdeal {R : Type u}
    [CommRing R] [IsDomain R] (L : Type u) [Field L] [CharZero L] [IsAlgClosed L] [Algebra R L]
    [FaithfulSMul R L] {H : FiniteTypeCommHopfAlgCat.{u, u} R}
    (hH : reductiveCommHopfAlgPropertyOver R H)
    [Module.Free R (Bialgebra.CotangentSpace R H)] (l : H →ₐc[R] LaurentPolynomial R)
    [Coalgebra.IsCocomm R (CommHopfAlgCat.quotient H.obj (leviDefiningHopfIdeal l))] :
    ∃ a : R, a ≠ 0 ∧ ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k], algebraMap R k a ≠ 0 →
      HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := k) (parabolicDefiningHopfIdeal l)) := by
  obtain ⟨_, hfib⟩ := (reductiveCommHopfAlgPropertyOver_iff R H).mp hH
  obtain ⟨a, ha, hκ⟩ := exists_ne_zero_forall_separatingLeft_baseChangeCocharacter (H := H) l L
    fun n hn ↦ reductiveCommHopfAlgProperty.separatingLeft_domRestrict₁₂_killingForm
      (H := (FiniteTypeCommHopfAlgCat.baseChange (K := L) H).obj) (hfib L) _
        (not_isOfFinAddOrder_of_isAddTorsionFree hn.ne)
  refine ⟨a, ha, fun k _ _ _ hk ↦ ?_⟩
  have hred := hfib k
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) := hred.smooth
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.baseChange (K := k) H)) :=
    hred.geometricallyConnected.connectedSpace
  have := isCocomm_quotient_leviDefiningHopfIdeal_baseChangeCocharacter (H := H.obj) l k
  have h := HopfIdeal.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_of_killingForm
    (H := FiniteTypeCommHopfAlgCat.baseChange (K := k) H) (l.baseChangeCocharacter k)
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _) (hκ k hk.isUnit)
  rw [← baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at h
  exact h

/-- Let a cocharacter `l` over `L` descend to `l'` over a subring `A'`, and let `I` cut out a closed
subgroup defined over `A`. If this subgroup and `P(l')` are flat over `A'`, then each of the two
containments between them holds over `L` exactly when it holds over `A'`. -/
private theorem baseChangeHopfIdeal_le_iff_and_le_baseChangeHopfIdeal_iff {A A' L : Type u}
    [CommRing A] [CommRing A'] [CommRing L] [Algebra A A'] [Algebra A L] [Algebra A' L]
    [IsScalarTower A A' L] [FaithfulSMul A' L] {H : FiniteTypeCommHopfAlgCat.{u, u} A}
    (I : HopfIdeal A H) {l : L ⊗[A] H →ₐc[L] LaurentPolynomial L}
    {l' : A' ⊗[A] H →ₐc[A'] LaurentPolynomial A'} (hl : (l'.baseChangeCocharacter L).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A A' H L).symm.toBialgHom = l)
    [Module.Flat A' (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := A') H.obj)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := A') I))]
    [Module.Flat A' (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := A') H.obj)
      (parabolicDefiningHopfIdeal l'))] :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I ≤ parabolicDefiningHopfIdeal l ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := A') I ≤ parabolicDefiningHopfIdeal l') ∧
    (parabolicDefiningHopfIdeal l ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := L) I ↔
      parabolicDefiningHopfIdeal l' ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := A') I) := by
  have hP := comapOfSurjective_baseChangeHopfIdeal_parabolicDefiningHopfIdeal (T := L) l'
  rw [hl] at hP
  have hI := FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv (E := A') A L H I
  simp only [FiniteTypeCommHopfAlgCat.toBialgHom,
    FiniteTypeCommHopfAlgCat.baseChangeTowerIso_inv_hom,
    CommHopfAlgCat.hom_baseChangeTowerIso_inv] at hI
  have hinj := FaithfulSMul.algebraMap_injective A' L
  rw [← hI, ← hP, HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff,
    HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff,
    CommHopfAlgCat.baseChangeHopfIdeal_le_iff hinj, CommHopfAlgCat.baseChangeHopfIdeal_le_iff hinj]
  exact ⟨.rfl, .rfl⟩

/-- Let `I` cut out a closed subgroup of `Spec H` over the domain `A`, and let `B` be a Borel
subgroup of the fibre over an algebraically closed extension `L` of `A`. Outside a hypersurface, the
geometric fibres of `Spec H` have a Borel subgroup `J` such that containments between `B` and the
subgroup cut out by `I` carry over to `J`. -/
private theorem exists_ne_zero_forall_exists_isBorelOverAlgClosed {A : Type u} [CommRing A]
    [IsDomain A] (L : Type u) [Field L] [CharZero L] [IsAlgClosed L] [Algebra A L]
    [FaithfulSMul A L] {H : FiniteTypeCommHopfAlgCat.{u, u} A} (I : HopfIdeal A H) {a₀ : A}
    (ha₀ : a₀ ≠ 0)
    (hH : reductiveCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H))
    (hred : ∀ (S : Type u) [CommRing S] [Algebra A S], IsUnit (algebraMap A S a₀) →
      reductiveCommHopfAlgPropertyOver S (FiniteTypeCommHopfAlgCat.baseChange (K := S) H))
    (hsm : ∀ (S : Type u) [CommRing S] [Algebra A S], IsUnit (algebraMap A S a₀) →
      Algebra.Smooth S (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := S) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I)))
    {B : HopfIdeal L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)}
    (hB : HopfIdeal.IsBorelOverAlgClosed L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) B) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type u) [Field k] [Algebra A k] [IsAlgClosed k], algebraMap A k a ≠ 0 →
      ∃ J : HopfIdeal k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H),
        HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) J ∧
        (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I ≤ B →
          CommHopfAlgCat.baseChangeHopfIdeal (K := k) I ≤ J) ∧
        (B ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := L) I →
          J ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := k) I) := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective A L
  have hL (a : A) (ha : a ≠ 0) : algebraMap A L a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  obtain ⟨l, rfl, hc⟩ := hB.exists_eq_parabolicDefiningHopfIdeal hH
  obtain ⟨t, ht⟩ := BialgHom.exists_finset_forall_exists_baseChangeCocharacter_comp_eq l
  obtain ⟨a₁, ha₁, hfree⟩ :=
    Module.exists_ne_zero_forall_free_tensorProduct A (Bialgebra.CotangentSpace A H)
  -- `l` is defined over a finitely generated subalgebra `A'` of `L` in which `a₀`, `a₁` are units.
  let T : Set L := insert (algebraMap A L a₀)⁻¹ (insert (algebraMap A L a₁)⁻¹ t)
  let A' := Algebra.adjoin A T
  have : Algebra.FiniteType A A' :=
    Algebra.FiniteType.adjoin_of_finite ((t.finite_toSet.insert _).insert _)
  have hsub : T ⊆ A' := Algebra.subset_adjoin
  have hunit (a : A) (ha : a ≠ 0) (h : (algebraMap A L a)⁻¹ ∈ A') : IsUnit (algebraMap A A' a) :=
    .of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ (hL a ha)))
  have hu₀ : IsUnit (algebraMap A A' a₀) := hunit a₀ ha₀ (hsub (by simp [T]))
  have hu₁ : IsUnit (algebraMap A A' a₁) := hunit a₁ ha₁ (hsub (by simp [T]))
  obtain ⟨l', hl⟩ := ht A' fun x hx ↦ hsub (.inr (.inr hx))
  let H' := FiniteTypeCommHopfAlgCat.baseChange (K := A') H
  have hH' : reductiveCommHopfAlgPropertyOver A' H' := hred A' hu₀
  have : Algebra.Smooth A' (A' ⊗[A] H) := ((reductiveCommHopfAlgPropertyOver_iff A' H').mp hH').1
  have := hsm A' hu₀
  have : Module.Free A' (A' ⊗[A] Bialgebra.CotangentSpace A H) := hfree A' hu₁
  have : Module.Free A' (Bialgebra.CotangentSpace A' H') :=
    .of_equiv (Bialgebra.cotangentSpaceBaseChangeEquiv A A' H)
  rw [← hl] at hc
  have : Algebra.Smooth A' (CommHopfAlgCat.quotient H'.obj (leviDefiningHopfIdeal l')) :=
    BialgHom.smooth_quotient_leviDefiningHopfIdeal l'
  have := isCocomm_quotient_leviDefiningHopfIdeal_of_baseChangeTower (H := H.obj) l' L
  have : FaithfulSMul A A' := (faithfulSMul_iff_algebraMap_injective A A').mpr fun x y hxy ↦
    hinj (congrArg Subtype.val hxy)
  obtain ⟨b, hb, hbor⟩ :=
    exists_ne_zero_forall_isBorelOverAlgClosed_parabolicDefiningHopfIdeal L hH' l'
  obtain ⟨a, ha, hlift⟩ := exists_ne_zero_forall_exists_algHom_apply_ne_zero (A := A) hb
  obtain ⟨h₁, h₂⟩ := baseChangeHopfIdeal_le_iff_and_le_baseChangeHopfIdeal_iff I hl
  refine ⟨a, ha, fun k _ _ _ hk ↦ ?_⟩
  obtain ⟨q, hq⟩ := hlift hk
  algebraize [q.toRingHom]
  have : IsScalarTower A A' k := .of_algHom q
  refine ⟨_, (hbor k hq).comapOfIso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := A') A k H).symm, fun h ↦ ?_, fun h ↦ ?_⟩
  -- Containments descend from `L` to `A'` and then pass to `k`.
  all_goals
    rw [← FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv (E := A') A k H I]
    refine HopfIdeal.comapOfSurjective_mono _ _ (CommHopfAlgCat.baseChangeHopfIdeal_mono ?_)
  exacts [h₁.mp h, h₂.mp h]

/-- Let `I` cut out a closed subgroup of `Spec H` over the domain `A` with fraction field `K` whose
generic fibre is smooth, let the generic fibre of `Spec H` be reductive, and let `B` be a Borel
subgroup of the fibre of `Spec H` over `L = AlgebraicClosure K`. Over a nonempty principal open the
subgroup is smooth, and the geometric fibres of `Spec H` have a Borel subgroup `J` such that
containments between `B` and the subgroup carry over to `J`. -/
private theorem exists_ne_zero_forall_smooth_and_exists_isBorelOverAlgClosed {A K : Type u}
    [CommRing A] [IsDomain A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} A} {I : HopfIdeal A H}
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H))
    (hI : smoothCommHopfAlgProperty K (CommHopfAlgCat.quotient
      (CommHopfAlgCat.baseChange (K := K) H.obj) (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I)))
    {B : HopfIdeal (AlgebraicClosure K)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure K) H)}
    (hB : HopfIdeal.IsBorelOverAlgClosed (AlgebraicClosure K)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure K) H) B) :
    ∃ a : A, a ≠ 0 ∧
      (∀ (S : Type u) [CommRing S] [Algebra A S], IsUnit (algebraMap A S a) →
        Algebra.Smooth S (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := S) H.obj)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I))) ∧
      ∀ (k : Type u) [Field k] [Algebra A k] [IsAlgClosed k], algebraMap A k a ≠ 0 →
        ∃ J : HopfIdeal k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H),
          HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) J ∧
          (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure K) I ≤ B →
            CommHopfAlgCat.baseChangeHopfIdeal (K := k) I ≤ J) ∧
          (B ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure K) I →
            J ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := k) I) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : FaithfulSMul A L := .trans A K L
  have hL : reductiveCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) :=
    (reductiveCommHopfAlgProperty L).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) A L H) (hH.baseChange (K := L))
  have : Algebra.FiniteType A (CommHopfAlgCat.quotient H.obj I) :=
    .of_surjective (Ideal.Quotient.mkₐ A I.toIdeal) (Ideal.Quotient.mkₐ_surjective A I.toIdeal)
  have : Algebra.Smooth K (K ⊗[A] CommHopfAlgCat.quotient H.obj I) :=
    (smoothCommHopfAlgProperty_iff _).mp ((smoothCommHopfAlgProperty K).prop_of_iso
      (CommHopfAlgCat.quotientBaseChangeIso (K := K) I) hI)
  obtain ⟨r, hr, hred⟩ := exists_ne_zero_forall_reductive_baseChange K H hH
  obtain ⟨s, hs, hsm⟩ :=
    exists_ne_zero_forall_smooth_tensorProduct A (CommHopfAlgCat.quotient H.obj I) K
  have hsm' (S : Type u) [CommRing S] [Algebra A S] (hS : IsUnit (algebraMap A S s)) :
      Algebra.Smooth S (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := S) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I)) :=
    (smoothCommHopfAlgProperty_iff _).mp ((smoothCommHopfAlgProperty S).prop_of_iso
      (CommHopfAlgCat.quotientBaseChangeIso (K := S) I).symm
        ((smoothCommHopfAlgProperty_iff _).mpr (hsm S hS)))
  have hrs (S : Type u) [CommRing S] [Algebra A S] (hS : IsUnit (algebraMap A S (r * s))) :
      IsUnit (algebraMap A S r) ∧ IsUnit (algebraMap A S s) := by
    rwa [map_mul, IsUnit.mul_iff] at hS
  obtain ⟨a, ha, hfib⟩ := exists_ne_zero_forall_exists_isBorelOverAlgClosed L I
    (mul_ne_zero hr hs) hL (fun S _ _ hS ↦ hred S (hrs S hS).1)
    (fun S _ _ hS ↦ hsm' S (hrs S hS).2) hB
  refine ⟨s * a, mul_ne_zero hs ha, fun S _ _ hS ↦ hsm' S ?_, fun k _ _ _ hk ↦ hfib k ?_⟩
  · rw [map_mul, IsUnit.mul_iff] at hS
    exact hS.1
  · rw [map_mul] at hk
    exact right_ne_zero_of_mul hk

namespace HopfIdeal

variable {A K : Type u} [CommRing A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} A} {I : HopfIdeal A H}

/-- **Parabolic subgroups spread out from the generic fibre.** Let `A` be a domain with fraction
field `K` of characteristic zero, let `G = Spec H` be an affine group scheme of finite type over `A`
with reductive generic fibre, and let `P` be the closed subgroup scheme of `G` cut out by `I`. If
the generic fibre of `P` is a parabolic subgroup, then for some nonzero `a : A` the base change of
`P` is a parabolic subgroup of `G` over every `A`-algebra `S` in which `a` is a unit, for instance
over `A[1/a]`. -/
theorem IsParabolic.exists_ne_zero_forall_isParabolicOver_baseChange
    (hI : IsParabolic K (CommHopfAlgCat.baseChange (K := K) H.obj)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I))
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra A S], IsUnit (algebraMap A S a) →
      IsParabolicOver S (CommHopfAlgCat.baseChange (K := S) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I) := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A K).isDomain
  let L := AlgebraicClosure K
  have hL : IsParabolicOverAlgClosed L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :=
    FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv (E := K) A L H I ▸
      ((isParabolic_iff_isParabolicOverAlgClosed_baseChange ..).mp hI).comapOfIso
        (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) A L H).symm
  obtain ⟨B, hB, hIB⟩ := hL.exists_le_isBorelOverAlgClosed
  obtain ⟨a, ha, hsm, hfib⟩ :=
    exists_ne_zero_forall_smooth_and_exists_isBorelOverAlgClosed hH hI.smooth hB
  refine ⟨a, ha, fun S _ _ hS ↦ (isParabolicOver_iff ..).mpr ⟨hsm S hS, fun k _ _ _ ↦ ?_⟩⟩
  let _ : Algebra A k := ((algebraMap S k).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S k := .of_algebraMap_eq fun _ ↦ rfl
  have hk : IsUnit (algebraMap A k a) := hS.map (algebraMap S k)
  obtain ⟨J, hJ, hIJ, -⟩ := hfib k hk.ne_zero
  have hP : IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) I) :=
    (isParabolicOverAlgClosed_iff ..).mpr
      ⟨inferInstance, (smoothCommHopfAlgProperty_iff _).mpr (hsm k hk), J, hJ, hIJ hIB⟩
  exact FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := S) A k H I ▸
    hP.comapOfIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso A k H)

/-- **Borel subgroups spread out from the generic fibre.** Let `A` be a domain with fraction
field `K` of characteristic zero, let `G = Spec H` be an affine group scheme of finite type over `A`
with reductive generic fibre, and let `B` be the closed subgroup scheme of `G` cut out by `I`. If
the generic fibre of `B` is a Borel subgroup, then for some nonzero `a : A` the base change of `B`
is a Borel subgroup of `G` over every `A`-algebra `S` in which `a` is a unit, for instance over
`A[1/a]`. -/
theorem IsBorel.exists_ne_zero_forall_isBorelOver_baseChange
    (hI : IsBorel K (CommHopfAlgCat.baseChange (K := K) H.obj)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I))
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra A S], IsUnit (algebraMap A S a) →
      IsBorelOver S (CommHopfAlgCat.baseChange (K := S) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I) := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A K).isDomain
  let L := AlgebraicClosure K
  have hL : IsBorelOverAlgClosed L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :=
    FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv (E := K) A L H I ▸
      ((isBorel_iff_isBorelOverAlgClosed_baseChange ..).mp hI).comapOfIso
        (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) A L H).symm
  obtain ⟨a, ha, hsm, hfib⟩ :=
    exists_ne_zero_forall_smooth_and_exists_isBorelOverAlgClosed hH hI.isParabolic.smooth hL
  refine ⟨a, ha, fun S _ _ hS ↦ .mk (hsm S hS) fun k _ _ _ ↦ ?_⟩
  let _ : Algebra A k := ((algebraMap S k).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S k := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨J, hJ, hIJ, hJI⟩ := hfib k (hS.map (algebraMap S k)).ne_zero
  obtain rfl := (hIJ le_rfl).antisymm (hJI le_rfl)
  exact FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := S) A k H I ▸
    hJ.comapOfIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso A k H)

end HopfIdeal

end TauCeti
