/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# Borel subgroups are self-normalizing

Let `G` be a reductive group over an algebraically closed field `k` of characteristic zero. This
file proves that every Borel subgroup `B` of `G` is its own normalizer on rational points, and
deduces the same statement for every closed subgroup containing a Borel subgroup, that is, for the
parabolic subgroups of `G`.

The standard proof for connected groups is an induction on the dimension (Borel, Theorem 11.16;
Humphreys, §23.1). For reductive groups the proof here averages a cocharacter instead. Let `T ⊆ B`
be a maximal torus, and let `n` be a rational point normalizing both `T` and `B`. Then `B = P(ψ)`
for a cocharacter `ψ` of `T` with `⟨α, ψ⟩ ≠ 0` for every root `α`
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_cocharacter`). The
automorphism of the character lattice induced by `n` has finite order, so the sum `μ` of the
translates of `ψ` by the powers of `n` is a finite sum, and `n` fixes `μ`. Each translate `ψ'` again
satisfies `P(ψ') = B`, so the numbers `⟨α, ψ'⟩` have the same sign for a given root `α`, and
`⟨α, μ⟩ ≠ 0`. Hence `n` lies in `Z(μ) = T`. For an arbitrary rational point `g` normalizing `B`, the
maximal tori `T` and `g T g⁻¹` of `B` are conjugate by a point `b` of `B`, and the argument applies
to `n = b g`.

## Main declarations

* `TauCeti.SplitMaximalTorus.mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self`: a
  rational point normalizing a maximal torus and a Borel subgroup containing it lies in the torus.
* `TauCeti.reductiveCommHopfAlgProperty.mem_quotientPointsSubgroup_of_conjugate_eq_self`: **Borel
  subgroups are self-normalizing** on rational points.
* `TauCeti.reductiveCommHopfAlgProperty.conjugate_eq_iff_of_le`: closed subgroups `P` and `Q`
  containing the same Borel subgroup satisfy `g P g⁻¹ = Q` only when `P = Q` and `g ∈ P(k)`.
* `TauCeti.reductiveCommHopfAlgProperty.normalizer_quotientPointsSubgroup_of_le`: the rational
  points of a closed subgroup containing a Borel subgroup form a self-normalizing subgroup.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §23.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.48 and Corollary 17.49.
-/

public section

open CategoryTheory TauCeti.Cocharacter

universe u

namespace TauCeti

namespace SplitMaximalTorus

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- **Averaging a regular cocharacter.** Let `w` be an automorphism of finite order of the character
lattice of `T` such that all translates of the regular cocharacter `ψ` by powers of `w` are regular
with the same dynamic parabolic. Then some regular cocharacter is fixed by `w`. -/
private theorem exists_comp_eq_self_of_forall_parabolicDefiningHopfIdeal_eq
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} (hw : IsOfFinOrder w)
    (hreg : ∀ (i : ℕ), ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
      DiagonalizableGroup.pairing α (ψ.comp (w ^ i).toMonoidHom) ≠ 0)
    (hP : ∀ i : ℕ, parabolicDefiningHopfIdeal
        (T.coordinateMap.hom.cocharacter (ψ.comp (w ^ i).toMonoidHom)) =
      parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) :
    ∃ μ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
        DiagonalizableGroup.pairing α μ ≠ 0) ∧ μ.comp w.toMonoidHom = μ := by
  have hm := hw.orderOf_pos
  have hpair (α) : DiagonalizableGroup.pairing α
      (∏ i ∈ Finset.range (orderOf w), ψ.comp (w ^ i).toMonoidHom) =
        ∑ i ∈ Finset.range (orderOf w),
          DiagonalizableGroup.pairing α (ψ.comp (w ^ i).toMonoidHom) := by
    simp only [DiagonalizableGroup.pairing_def, prod_apply, toAdd_prod]
  refine ⟨∏ i ∈ Finset.range (orderOf w), ψ.comp (w ^ i).toMonoidHom, fun α hα ↦ ?_, ?_⟩
  · -- All summands of `⟨α, μ⟩` are nonzero, with the sign of `⟨α, ψ⟩`.
    have hsign (i : ℕ) : 0 ≤ DiagonalizableGroup.pairing α (ψ.comp (w ^ i).toMonoidHom) ↔
        0 ≤ DiagonalizableGroup.pairing α ψ :=
      ⟨(BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff
          (H := FiniteTypeCommHopfAlgCat.of k H) T.coordinateMap.hom _ ψ).mp (hP i).ge α hα,
        (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff
          (H := FiniteTypeCommHopfAlgCat.of k H) T.coordinateMap.hom ψ _).mp (hP i).le α hα⟩
    rw [hpair]
    have hne : (Finset.range (orderOf w)).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
    by_cases h : 0 ≤ DiagonalizableGroup.pairing α ψ
    · exact (Finset.sum_pos (fun i _ ↦
        lt_of_le_of_ne ((hsign i).mpr h) (hreg i α hα).symm) hne).ne'
    · exact (Finset.sum_neg (fun i _ ↦ not_le.mp (mt (hsign i).mp h)) hne).ne
  · -- Composing with `w` permutes the factors cyclically.
    exact Finset.map_prod_range_eq_self_of_periodic (MonoidHom.compHom' w.toMonoidHom)
      (fun i ↦ ψ.comp (w ^ i).toMonoidHom) (by rw [pow_orderOf_eq_one, pow_zero])
      (fun i ↦ by
        ext x : 1
        simp only [MonoidHom.compHom'_apply_apply, MonoidHom.comp_apply, pow_succ,
          MulEquiv.coe_toMonoidHom, MulAut.mul_apply])

variable [CharZero k]

/-- **A rational point normalizing a maximal torus and a Borel subgroup containing it lies in the
torus.** For a reductive group over an algebraically closed field of characteristic zero,
the Weyl group acts freely on the Borel subgroups containing a maximal torus. -/
theorem mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) {n : WithConv (H →ₐ[k] k)}
    (hnT : T.definingIdeal.conjugate n = T.definingIdeal) (hnB : B.conjugate n = B) :
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨ψ, hψ, rfl⟩ := hB.exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T hBT
  let g : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective :=
    ⟨n, (BialgHom.mem_normalizerPoints _ T.surjective n).mpr
      (T.definingIdeal_eq_kerOfSurjective ▸ hnT)⟩
  let w := BialgHom.normalizerCharacterHom _ T.surjective g⁻¹
  have hwW (i : ℕ) : w ^ i ∈ BialgHom.weylGroup _ T.surjective :=
    pow_mem ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨g⁻¹, rfl⟩) i
  have hw : IsOfFinOrder w := by
    have := isOfFinOrder_of_finite (⟨w, pow_one w ▸ hwW 1⟩ : BialgHom.weylGroup _ T.surjective)
    exact Submonoid.isOfFinOrder_coe.mpr this
  obtain ⟨μ, hμ, hμw⟩ := T.exists_comp_eq_self_of_forall_parabolicDefiningHopfIdeal_eq (ψ := ψ) hw
    (fun i ↦ BialgHom.pairing_comp_ne_zero_of_mem_weylGroup _ T.surjective (hwW i) hψ)
    (fun i ↦ by
      have h := BialgHom.conjugate_parabolicDefiningHopfIdeal_cocharacter _ T.surjective (g ^ i) ψ
      rw [← inv_pow, map_pow] at h
      rw [← h]
      exact (HopfIdeal.smul_eq_conjugate ..).symm.trans <| MulAction.mem_stabilizer_iff.mp (pow_mem
        (MulAction.mem_stabilizer_iff.mpr ((HopfIdeal.smul_eq_conjugate ..).trans hnB)) i))
  rw [← T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hμ]
  refine (quotientPointsSubgroup_leviDefiningHopfIdeal _ _).ge
    ((BialgHom.conjCocharacter_eq_self_iff _ n).mp ?_)
  exact (BialgHom.conjCocharacter_cocharacter _ T.surjective g μ).trans (congrArg _ hμw)

end SplitMaximalTorus

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {B P Q : HopfIdeal k H}

/-- **Borel subgroups are self-normalizing.** In a reductive group over an algebraically closed
field of characteristic zero, a rational point `g` with `g B g⁻¹ = B` for a Borel subgroup `B` is a
rational point of `B`. -/
theorem mem_quotientPointsSubgroup_of_conjugate_eq_self (hH : reductiveCommHopfAlgProperty k H)
    (hB : HopfIdeal.IsBorelOverAlgClosed k H B) {g : WithConv (H →ₐ[k] k)}
    (hg : B.conjugate g = B) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (k := k) (H := H.obj)
  have hT := T.isMaximalTorus_definingIdeal
  -- It suffices to treat one Borel subgroup, which we take to contain the torus `T`.
  obtain ⟨C, hCT, hC⟩ := hT.exists_isBorelOverAlgClosed_le (H := H)
  refine hC.mem_quotientPointsSubgroup_of_conjugate_eq_self (fun g hg ↦ ?_) hB hg
  -- `g T g⁻¹` and `T` are maximal tori of `C`, conjugate by one of its points `b`.
  obtain ⟨b, hb, hbT⟩ := (HopfIdeal.IsMaximalTorus.conjugate (H := H) hT
    g).exists_mem_quotientPointsSubgroup_conjugate_eq hT
      (hg.ge.trans (HopfIdeal.conjugate_mono g hCT)) hCT
  have hbg := T.mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self (n := b * g) hH hC hCT
    (by rw [HopfIdeal.conjugate_mul, hbT])
    (by rw [HopfIdeal.conjugate_mul, hg,
      HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb])
  exact (Subgroup.mul_mem_cancel_left _ hb).mp
    (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hCT _ hbg)

/-- **Parabolic subgroups are self-normalizing, and conjugate standard parabolic subgroups are
equal.** Let `P` and `Q` be closed subgroups of a reductive group over an algebraically closed field
of characteristic zero that contain the same Borel subgroup. Then `g P g⁻¹ = Q` exactly when `P = Q`
and `g ∈ P(k)`. -/
theorem conjugate_eq_iff_of_le (hH : reductiveCommHopfAlgProperty k H)
    (hB : HopfIdeal.IsBorelOverAlgClosed k H B) (hPB : P ≤ B) (hQB : Q ≤ B)
    {g : WithConv (H →ₐ[k] k)} :
    P.conjugate g = Q ↔
      P = Q ∧ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) :=
  hB.conjugate_eq_iff (fun _ ↦ hH.mem_quotientPointsSubgroup_of_conjugate_eq_self hB) hPB hQB

/-- **The rational points of a parabolic subgroup are self-normalizing**: a closed subgroup `P` of a
reductive group over an algebraically closed field of characteristic zero that contains a Borel
subgroup satisfies `N_{G(k)}(P(k)) = P(k)`. -/
theorem normalizer_quotientPointsSubgroup_of_le (hH : reductiveCommHopfAlgProperty k H)
    (hB : HopfIdeal.IsBorelOverAlgClosed k H B) (hPB : P ≤ B) :
    Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) : Set _) =
      CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) :=
  hB.normalizer_quotientPointsSubgroup_of_le
    (fun _ ↦ hH.mem_quotientPointsSubgroup_of_conjugate_eq_self hB) hB hPB

end reductiveCommHopfAlgProperty

end TauCeti
