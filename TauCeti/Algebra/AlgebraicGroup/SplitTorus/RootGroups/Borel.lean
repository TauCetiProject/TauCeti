/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.TwoWeylCocharacter
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Solvable
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Borel subgroups of a group with a system of root groups

Let `G` be an affine group over a commutative ring `R`, with a split maximal torus `T` and a system
of root groups `x_i : 𝔾ₐ → G` for a reduced root datum `P`. If `G` is reductive, then every base of
`P` determines a Borel subgroup of `G` that contains `T`, over every commutative ring and in every
characteristic.

A cocharacter `ψ` of `T` is *regular* when `⟨α_i, ψ⟩ ≠ 0` for every root `α_i`. Let `G` be
reductive. The dynamic parabolic subgroup `P(ψ)` of a regular cocharacter is a Borel subgroup of `G`
over `R`. If `R` is not the zero ring, the converse holds, and the root vector `X_i` is tangent to
`P(ψ)` exactly when `⟨α_i, ψ⟩ ≥ 0`. For a base `b` of `P` the cocharacter `2ρ^∨`, the sum of the
positive coroots, is regular, and `⟨α_i, 2ρ^∨⟩ > 0` exactly when `α_i` is positive. So `b`
determines a Borel subgroup `P(2ρ^∨)`, which is `TauCeti.SplitMaximalTorus.borelOfBase`. Over a
nonzero ring its positive roots are those of `b`.

The Borel property is a statement about geometric fibres. Let the base be an algebraically closed
field `k`, and let `ψ` be regular. The group `P(ψ)` is smooth and connected, and it is an extension
of `Z(ψ) = T` by a unipotent group, so it is solvable. Let `B` be a smooth connected solvable
subgroup that contains `P(ψ)`. If `X_i ∈ Lie B` and `⟨α_i, ψ⟩ < 0`, then `X_{-i}` is tangent to
`P(ψ)`, hence to `B`. This is impossible, because `Lie B` does not contain two opposite root vectors
(`TauCeti.SplitMaximalTorus.RootGroups.rootVector_opposite_notMem_lieSubalgebra`). So `B` and `P(ψ)`
have the same Lie algebra, and `B = P(ψ)`.

For reductive groups over fields of characteristic zero, without a choice of root groups, the Borel
property of `P(ψ)` is
`TauCeti.SplitMaximalTorus.isBorel_parabolicDefiningHopfIdeal_cocharacter`. Its proof uses the
bracket of two opposite root vectors, which can vanish in characteristic two, and Cartier's theorem,
which fails in characteristic `p`.

Coordinate rings reverse arrows: `B ≤ I` says that the subgroup cut out by `B` contains the one cut
out by `I`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_parabolic_cocharacter_iff`: a point `x_i(a)`
  lies in `P(ψ)` if and only if `0 ≤ ⟨α_i, ψ⟩` or `a = 0`.
* `TauCeti.SplitMaximalTorus.RootGroups.isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter_iff`:
  over a field, `P(ψ)` is smooth, connected and solvable if and only if `ψ` is regular.
* `TauCeti.SplitMaximalTorus.RootGroups.isBorelOver_parabolicDefiningHopfIdeal_cocharacter_iff`:
  over a nonzero ring, `P(ψ)` is a Borel subgroup if and only if `ψ` is regular.
* `TauCeti.SplitMaximalTorus.RootGroups.isBorelOver_borelOfBase`: `borelOfBase` is a Borel subgroup.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_quotientPointsSubgroup_borelOfBase_iff`: a
  point `x_i(a)` lies in `borelOfBase` if and only if `α_i` is positive or `a = 0`.
* `TauCeti.SplitMaximalTorus.RootGroups.rootVector_mem_lieSubalgebra_borelOfBase_iff`: over a
  nonzero ring, the root vector `X_i` is tangent to `borelOfBase` if and only if `α_i` is positive.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §5.5 (Borel subgroups of
  split groups).
* B. Conrad, *Reductive Group Schemes* (2014), §5.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.d.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§7.1–7.4.
-/

public section

open CategoryTheory TauCeti.Cocharacter

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]

section Tangent

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- **The root groups in a dynamic parabolic subgroup.** The point `x_i(a)` lies in `P(ψ)` exactly
when `0 ≤ ⟨α_i, ψ⟩` or `a = 0`. -/
@[simp]
theorem rootPoints_mem_parabolic_cocharacter_iff {A : Type*} [CommRing A] [Algebra R A]
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) ∈ parabolic A (T.coordinateMap.hom.cocharacter ψ) ↔
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ∨ a = 0 := by
  rw [rootPoints_ofAdd]
  exact (D.hasConjugationWeight i).mapDomain_mem_parabolic_cocharacter_iff
    (D.rootHom_surjective i) ψ a

/-- **The root vectors in the Lie algebra of a dynamic parabolic subgroup**: over a nonzero ring,
`X_i` is tangent to `P(ψ)` exactly when `⟨α_i, ψ⟩ ≥ 0`. -/
-- Rewrite first: plain `simp` unfolds the membership before this lemma can apply.
@[simp↓]
theorem rootVector_mem_lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_iff [Nontrivial R]
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (i : ι) :
    D.rootVector i ∈
        (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)).lieSubalgebra (B := R) ↔
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ := by
  have h := D.rootPoints_inr_one_mem_quotientPointsSubgroup_iff (A := R)
    (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) i
  rw [Algebra.ofId_self, Derivation.mapValue_id, LinearMap.id_apply] at h
  rw [← h, quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    rootPoints_mem_parabolic_cocharacter_iff]
  exact or_iff_left (by simp [TrivSqZeroExt.ext_iff])

end Tangent

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)

include D in
/-- **A dynamic parabolic subgroup of a cocharacter of the torus is solvable exactly when the
cocharacter is regular.** Let `G` be a connected group over a field, with a system of root groups.
Then `P(ψ)` is smooth, connected and solvable if and only if `⟨α_i, ψ⟩ ≠ 0` for every root
`α_i`. -/
theorem isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter_iff :
    HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H)
        (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) ↔
      ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0 := by
  have := D.algebraSmooth
  refine ⟨fun h i hi ↦
    D.not_geometricallySolvable_of_le_identityComponent_leviDefiningHopfIdeal_cocharacter
      ((parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
        (HopfIdeal.le_identityComponent (H := FiniteTypeCommHopfAlgCat.of k H) _)) hi
      h.geometricallySolvable, fun hψ ↦ ?_⟩
  have hT : leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal :=
    T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_mem
      (fun x ↦ D.mem_adjointWeightSpace_one_iff.mp) fun α hα ↦ by
        obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hα
        exact hψ i
  refine HopfIdeal.isBorelCandidate_parabolicDefiningHopfIdeal
    (H := FiniteTypeCommHopfAlgCat.of k H) _ ?_
  rw [hT]
  have := (T.splitTorus_quotient.torus k _).isCocomm
  exact geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _

include D in
/-- **A dynamic parabolic subgroup of a cocharacter of the torus is a Borel subgroup exactly when
the cocharacter is regular**, over an algebraically closed field of any characteristic. The group
`G` is connected with a system of root groups for a reduced root datum. -/
theorem isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter_iff [IsAlgClosed k]
    [P.IsReduced] :
    HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H)
        (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) ↔
      ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0 := by
  have := D.algebraSmooth
  rw [← D.isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter_iff,
    HopfIdeal.isBorelOverAlgClosed_iff]
  refine ⟨fun h ↦ h.2.prop, fun h ↦ ⟨inferInstance, h, fun B hB hBP ↦ ?_⟩⟩
  have hPT := (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)
  have : Algebra.Smooth k (H ⧸ B.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hB.smooth
  refine (HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected
    hB.geometricallyConnected hBP ?_).ge
  refine (D.lieSubalgebra_le_iff (hBP.trans hPT) hPT).mpr fun i hi ↦ ?_
  rw [rootVector_mem_lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_iff]
  -- Otherwise `X_{-i}` is tangent to `P(ψ)`, hence to the solvable group `B`, together with `X_i`.
  by_contra! hneg
  refine D.rootVector_opposite_notMem_lieSubalgebra (hBP.trans hPT) hB.geometricallySolvable hi
    (HopfIdeal.lieSubalgebra_antitone hBP
      ((D.rootVector_mem_lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_iff ψ _).mpr ?_))
  rw [P.root_reflectionPerm_self, ofAdd_neg, DiagonalizableGroup.pairing_inv_left]
  lia

end Field

section Over

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} [P.IsReduced]
  (D : T.RootGroups P)
  (hG : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))

include D hG

/-- **The dynamic parabolic subgroup of a regular cocharacter is a Borel subgroup** of a reductive
group over a commutative ring which has a system of root groups for a reduced root datum. -/
theorem isBorelOver_parabolicDefiningHopfIdeal_cocharacter
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    HopfIdeal.IsBorelOver R H (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) := by
  have : Algebra.Smooth R H := hG.smooth
  refine .mk inferInstance fun k _ _ _ ↦ ?_
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := k) H)) :=
    hG.connectedSpace_baseChange k
  rw [baseChangeHopfIdeal_parabolicDefiningHopfIdeal,
    ← BialgHom.cocharacter_monoidAlgebraBaseChange, ← hom_baseChange_coordinateMap]
  exact ((D.baseChange k).isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter_iff ψ).mpr hψ

/-- **The dynamic parabolic subgroup of a cocharacter of the torus is a Borel subgroup exactly when
the cocharacter is regular**, over a nonzero commutative ring. Over the zero ring every closed
subgroup is a Borel subgroup. -/
theorem isBorelOver_parabolicDefiningHopfIdeal_cocharacter_iff [Nontrivial R]
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    HopfIdeal.IsBorelOver R H
        (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) ↔
      ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0 := by
  refine ⟨fun h ↦ ?_, D.isBorelOver_parabolicDefiningHopfIdeal_cocharacter hG⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  let k := AlgebraicClosure (R ⧸ m)
  have : Algebra.Smooth R H := hG.smooth
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := k) H)) :=
    hG.connectedSpace_baseChange k
  refine ((D.baseChange k).isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter_iff ψ).mp ?_
  rw [hom_baseChange_coordinateMap, BialgHom.cocharacter_monoidAlgebraBaseChange,
    ← baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
  exact h.geometricFiber k

end Over

/-! ### The Borel subgroup of a base -/

section Base

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} [Finite ι]
  (D : T.RootGroups P) (b : P.Base)

include D in
/-- **The closed subgroup of a base is a Borel subgroup**, over every commutative ring. The group is
reductive with a system of root groups for `T` and `P`. -/
theorem isBorelOver_borelOfBase
    (hG : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H)) :
    (T.borelOfBase b).IsBorelOver R H := by
  have := b.isReduced
  rw [borelOfBase_def]
  exact D.isBorelOver_parabolicDefiningHopfIdeal_cocharacter hG
    (P.pairing_ofAdd_root_twoWeylCocharacter_ne_zero b)

/-- **The root groups in the closed subgroup of a base.** The point `x_i(a)` lies in it exactly when
`α_i` is positive for the base or `a = 0`. -/
@[simp]
theorem rootPoints_mem_quotientPointsSubgroup_borelOfBase_iff {A : Type*} [CommRing A] [Algebra R A]
    (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) ∈
        CommHopfAlgCat.quotientPointsSubgroup H (T.borelOfBase b) (.of R A) ↔
      b.IsPos i ∨ a = 0 := by
  rw [borelOfBase_def, quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    rootPoints_mem_parabolic_cocharacter_iff, P.pairing_ofAdd_root_twoWeylCocharacter_nonneg_iff,
    mem_posRoots]

/-- **The positive roots of the closed subgroup of a base**: over a nonzero ring, the root vector
`X_i` is tangent to it exactly when `α_i` is positive for the base. -/
-- Rewrite first: plain `simp` unfolds the membership before this lemma can apply.
@[simp↓]
theorem rootVector_mem_lieSubalgebra_borelOfBase_iff [Nontrivial R] (i : ι) :
    D.rootVector i ∈ (T.borelOfBase b).lieSubalgebra (B := R) ↔ b.IsPos i := by
  rw [borelOfBase_def, rootVector_mem_lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_iff,
    P.pairing_ofAdd_root_twoWeylCocharacter_nonneg_iff, mem_posRoots]

end Base

end TauCeti.SplitMaximalTorus.RootGroups
