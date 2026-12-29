/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Reductive

/-!
# Weyl-invariant cocharacters of a reductive group are central

Let `G` be a reductive group over an algebraically closed field of any characteristic, `T` a
maximal torus and `λ` a cocharacter of `T`. If `λ` is fixed by the Weyl group of `T`, then `λ` is
central in `G`.

The proof does not use roots. The dynamic parabolic `P(λ)` has a Borel subgroup containing `T`,
which contains the normal unipotent subgroup `U(λ)`; so some Borel subgroup of `G` contains `T` and
`U(λ)`, and likewise some Borel subgroup contains `T` and `U(-λ)`. The normalizer of `T` permutes
the Borel subgroups containing `T` transitively, and it normalizes `U(λ)` and `U(-λ)` because `λ`
is Weyl invariant. So one Borel subgroup `B` contains both `U(λ)` and `U(-λ)`. The subgroup that
they generate is normalized by `U(λ)`, `U(-λ)` and `Z(λ)`, hence by the dense big cell. Its closure
is therefore a normal smooth connected subgroup of `G`, and it is solvable since it lies in `B`. In
a reductive group such a subgroup is central. A central subgroup of `U(λ)` lies in
`U(λ) ∩ Z(λ) = 1`, so `U(λ)` is trivial, and then `λ` is central.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelCandidate.exists_isBorelOverAlgClosed_le_unipotentDefiningHopfIdeal`:
  a smooth connected solvable subgroup of `P(λ)` lies in a Borel subgroup of `G` that contains
  `U(λ)`.
* `TauCeti.reductiveCommHopfAlgProperty.leviDefiningHopfIdeal_eq_bot_of_le`: if `U(λ)` and `U(-λ)`
  lie in one solvable subgroup of a reductive group, then `Z(λ) = G`.
* `TauCeti.reductiveCommHopfAlgProperty.isCentralPoint_cocharacter_of_forall_comp_eq`:
  **Weyl-invariant cocharacters of a maximal torus are central.**

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11.19, 13.11 and 14.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13, 17 and 21.
-/

public section

open CategoryTheory TauCeti.Cocharacter WithConv

namespace TauCeti

universe u w

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace HopfIdeal

/-- **A smooth connected solvable subgroup of the dynamic parabolic `P(λ)` lies in a Borel subgroup
of `G` that contains `U(λ)`.** Here `G` is a smooth affine group over an algebraically closed field
and `λ` is any cocharacter. In the order on Hopf ideals, `B ≤ I` says that the subgroup cut out by
`B` contains the one cut out by `I`. -/
theorem IsBorelCandidate.exists_isBorelOverAlgClosed_le_unipotentDefiningHopfIdeal
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) {I : HopfIdeal k H}
    (hI : IsBorelCandidate k H I) (hl : parabolicDefiningHopfIdeal l ≤ I) :
    ∃ B : HopfIdeal k H, IsBorelOverAlgClosed k H B ∧ B ≤ I ∧
      B ≤ l.unipotentDefiningHopfIdeal := by
  let P := parabolicDefiningHopfIdeal l
  let q := FiniteTypeCommHopfAlgCat.mkQuotient H P
  have hq : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom q) :=
    CommHopfAlgCat.mkQuotient_surjective _ _
  have hcomap {J : HopfIdeal k H} (hJ : P ≤ J) :
      (J.map (Bialgebra.Quotient.mkBialgHom P.toIdeal)).comapOfSurjective
        (FiniteTypeCommHopfAlgCat.toBialgHom q) hq = J := comapOfSurjective_map_mkBialgHom hJ
  -- Choose a maximal smooth connected solvable subgroup of `P(λ)` containing the given one.
  obtain ⟨J, hJI, hJ⟩ := exists_minimal_isBorelCandidate_le _
    ((isBorelCandidate_comapOfSurjective_iff q hq _).mp ((hcomap hl).symm ▸ hI))
  -- It contains the normal subgroup `U(λ)` of `P(λ)`.
  have hJU := (BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic l
    |>.isSolvableRadicalCandidate).le_of_minimal_isBorelCandidate hJ
  obtain ⟨B, hBJ, hB⟩ := exists_minimal_isBorelCandidate_le H
    ((isBorelCandidate_comapOfSurjective_iff q hq J).mpr hJ.prop)
  refine ⟨B, (isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hB⟩, hBJ.trans ?_, hBJ.trans ?_⟩
  · exact (comapOfSurjective_mono _ hq hJI).trans (hcomap hl).le
  · refine (comapOfSurjective_mono _ hq hJU).trans (hcomap ?_).le
    exact BialgHom.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l

end HopfIdeal

namespace reductiveCommHopfAlgProperty

open HopfIdeal

omit [IsAlgClosed k] in
/-- The rational points of `Z(λ)` normalize the subgroup generated by those of `U(λ)` and
`U(-λ)`. -/
private theorem levi_le_normalizer_iSup_unipotent (l : H →ₐc[k] LaurentPolynomial k) :
    levi k l ≤ Subgroup.normalizer
      (↑(⨆ b : Bool, unipotent k (cond b l l.oppositeCocharacter)) :
        Set (WithConv (H →ₐ[k] k))) := by
  intro z hz
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_iSup]
  refine iSup_congr fun b ↦ ?_
  have hzP : z ∈ parabolic k (cond b l l.oppositeCocharacter) := by
    cases b
    · exact levi_le_parabolic (by rwa [Bool.cond_false, levi_oppositeCocharacter])
    · exact levi_le_parabolic hz
  refine le_antisymm ?_ fun u hu ↦ ⟨z⁻¹ * u * z, ?_, by simp [mul_assoc]⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact conj_mem_unipotent hzP hu
  · have h := conj_mem_unipotent (inv_mem hzP) hu
    rwa [inv_inv] at h

/-- The rational points of `U(λ)` are dense in it, for a smooth group over an algebraically closed
field. -/
private theorem vanishingIdeal_unipotent [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k) :
    vanishingIdeal (unipotent k l) = l.unipotentDefiningHopfIdeal := by
  have : IsReduced (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) := isReduced_of_smooth k _
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact vanishingIdeal_quotientPointsSubgroup _

/-- The closure of the subgroup generated by the points of `U(λ)` and `U(-λ)` is normal in a smooth
connected group, because its normalizer contains the three factors of the big cell. -/
private theorem isNormal_vanishingIdeal_iSup_unipotent [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] LaurentPolynomial k) :
    (vanishingIdeal (⨆ b : Bool, unipotent k (cond b l l.oppositeCocharacter))).IsNormal := by
  have : IsReduced (H ⧸ (leviDefiningHopfIdeal l).toIdeal) := isReduced_of_smooth k _
  have hU (b : Bool) := (le_iSup (fun b ↦ unipotent k (cond b l l.oppositeCocharacter)) b).trans
    Subgroup.le_normalizer
  rw [← normalizer_eq_bot_iff]
  refine l.eq_bot_of_le_of_le_of_le ?_ ?_ ?_
  · rw [← vanishingIdeal_unipotent]
    exact normalizer_vanishingIdeal_le_of_le_normalizer (hU false)
  · rw [← vanishingIdeal_quotientPointsSubgroup (leviDefiningHopfIdeal l),
      quotientPointsSubgroup_leviDefiningHopfIdeal]
    exact normalizer_vanishingIdeal_le_of_le_normalizer (levi_le_normalizer_iSup_unipotent l)
  · rw [← vanishingIdeal_unipotent]
    exact normalizer_vanishingIdeal_le_of_le_normalizer (hU true)

/-- **If `U(λ)` and `U(-λ)` lie in one solvable subgroup of a reductive group, then `λ` is
central**: the dynamic Levi `Z(λ)` is the whole group. The solvable subgroup is cut out by `B`; it
need not be smooth or connected. -/
theorem leviDefiningHopfIdeal_eq_bot_of_le (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) {B : HopfIdeal k H}
    (hB : geometricallySolvablePointsCommHopfAlgProperty k (CommHopfAlgCat.quotient H.obj B))
    (hu : B ≤ l.unipotentDefiningHopfIdeal)
    (hv : B ≤ l.oppositeCocharacter.unipotentDefiningHopfIdeal) :
    leviDefiningHopfIdeal l = ⊥ := by
  have := hH.smooth
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  let U (b : Bool) := unipotent k (cond b l l.oppositeCocharacter)
  have hU (b) := vanishingIdeal_unipotent (cond b l l.oppositeCocharacter)
  -- Let `N` be the closure of the subgroup `S` generated by the points of `U(λ)` and `U(-λ)`.
  let S := ⨆ b, U b
  -- `N` is smooth, connected and solvable, so it lies in the radical, which is central.
  have hcand : IsSolvableRadicalCandidate H (vanishingIdeal S) := by
    refine .mk (isNormal_vanishingIdeal_iSup_unipotent l) ?_ ?_ ?_
    · refine geometricallyConnected_vanishingIdeal_iSup U fun b ↦ ?_
      rw [hU]
      exact geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal _
    · exact (smoothCommHopfAlgProperty_iff _).mp
        (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k
          (FiniteTypeCommHopfAlgCat.quotient H (vanishingIdeal S)).obj)
    · refine geometricallySolvablePointsCommHopfAlgProperty_of_surjective k
        (CommHopfAlgCat.quotientMapOfLe H.obj (J := vanishingIdeal S) ?_)
        (CommHopfAlgCat.quotientMapOfLe_surjective _ _) hB
      rw [le_vanishingIdeal_iff]
      refine iSup_le fun b ↦ (le_vanishingIdeal_iff _ _).mp ?_
      cases b
      · exact hv.trans (hU false).ge
      · exact hu.trans (hU true).ge
  have hcentral : (vanishingIdeal S).IsCentral :=
    hH.isCentral_solvableRadicalDefiningIdeal.mono
      (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le H _ hcand)
  -- So `U(λ)` is central, hence contained in `Z(λ)`, which it meets trivially.
  rw [← hH.unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_eq_bot]
  refine le_antisymm (le_augmentation k H _) ?_
  rw [le_iff_forall_quotientPointsSubgroup_le]
  intro A g hg
  have hgc : HopfAlgebra.IsCentralPoint g :=
    CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup _ _
      (hcentral.mono ((vanishingIdeal_antitone (le_iSup U true)).trans (hU true).le)) A hg
  rw [BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal] at hg
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff, ← Subgroup.mem_bot,
    ← unipotent_inf_levi (l := l)]
  exact ⟨hg, l.mem_levi_of_isCentralPoint hgc⟩

/-- **A Weyl-invariant cocharacter of a maximal torus of a reductive group is central.** Let `G` be
a reductive group over an algebraically closed field of any characteristic, and let the closed
subgroup `D(X)`, with coordinate map `π`, be a maximal torus. If a cocharacter `ψ` of `D(X)` is
fixed by the Weyl group, then the cocharacter of `G` that it gives is central. -/
theorem isCentralPoint_cocharacter_of_forall_comp_eq {X : Type w} [CommGroup X]
    (hH : reductiveCommHopfAlgProperty k H) (π : H →ₐc[k] MonoidAlgebra k X)
    (hπ : Function.Surjective π) (hT : IsMaximalTorus k H.obj (kerOfSurjective π hπ))
    {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ w ∈ BialgHom.weylGroup π hπ, ψ.comp w.toMonoidHom = ψ) :
    HopfAlgebra.IsCentralPoint (toConv (π.cocharacter ψ).toAlgHom) := by
  have := hH.smooth
  rw [← BialgHom.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint]
  have hTB := torusCommHopfAlgProperty.isBorelCandidate hT.torus
  have hle (φ : X →* Multiplicative ℤ) :
      parabolicDefiningHopfIdeal (π.cocharacter φ) ≤ kerOfSurjective π hπ :=
    (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans fun x hx ↦
      (mem_kerOfSurjective _ _).mpr <| BialgHom.mem_ker_toAlgHom_toRingHom.mp <|
        BialgHom.leviDefiningHopfIdeal_cocharacter_le_ker π φ (mem_toIdeal.mpr hx)
  -- Choose Borel subgroups `B ⊇ T, U(λ)` and `C ⊇ T, U(-λ)`.
  obtain ⟨B, hB, hBT, hBU⟩ :=
    hTB.exists_isBorelOverAlgClosed_le_unipotentDefiningHopfIdeal _ (hle ψ)
  obtain ⟨C, hC, hCT, hCU⟩ :=
    hTB.exists_isBorelOverAlgClosed_le_unipotentDefiningHopfIdeal _ (hle ψ⁻¹)
  -- They are conjugate by a point normalizing `T`, and it fixes `U(-λ)`.
  obtain ⟨n, hn, hnC⟩ := hT.exists_mem_stabilizer_conjugate_eq hC hB hCT hBT
  have hn' : n ∈ BialgHom.normalizerPoints π hπ := by
    rwa [BialgHom.mem_normalizerPoints, ← smul_eq_conjugate, ← MulAction.mem_stabilizer_iff]
  have hnU := BialgHom.conjugate_unipotentDefiningHopfIdeal_cocharacter π hπ ⟨n, hn'⟩ ψ⁻¹
  rw [MonoidHom.inv_comp, hψ _ ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq
    π hπ).mpr ⟨_, rfl⟩)] at hnU
  refine hH.leviDefiningHopfIdeal_eq_bot_of_le _
    ((isBorelOverAlgClosed_iff k H B).mp hB).2.prop.geometricallySolvable hBU ?_
  rw [← BialgHom.cocharacter_inv, ← hnU, ← hnC]
  exact conjugate_mono n hCU

end reductiveCommHopfAlgProperty

end TauCeti
