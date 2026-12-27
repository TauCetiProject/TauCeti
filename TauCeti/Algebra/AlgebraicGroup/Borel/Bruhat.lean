/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.Intersection
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# The Bruhat decomposition

Let `G` be a reductive group over an algebraically closed field `k` of characteristic zero, let `B`
be a Borel subgroup and `T` a maximal torus contained in `B`, with normalizer `N` and Weyl group
`W = N(k) / T(k)`. This file proves the Bruhat decomposition on rational points: `G(k)` is the
disjoint union of the double cosets `B(k) w B(k)` for `w ∈ W`.

*Existence.* Let `g ∈ G(k)`. The Borel subgroups `B` and `g B g⁻¹` contain a common maximal torus
`S` (`TauCeti.reductiveCommHopfAlgProperty.exists_isMaximalTorus_le_le`). Then `T`, `S` and
`g⁻¹ S g` are maximal tori of `B`. As maximal tori of `B` are conjugate by a point of `B(k)`,
multiplying `g` on both sides by points of `B(k)` gives a point normalizing `T`.

*Uniqueness.* Let `n' = b n c` with `n` and `n'` normalizing `T`, and `b` and `c` in `B(k)`. Then
`T` and `b T b⁻¹` are maximal tori of `B ∩ n' B n'⁻¹`, so `d b` normalizes `T` for some rational
point `d` of this intersection. A point normalizing both `T` and `B` lies in `T(k)`, so `d b` is in
`T(k)`. Hence `n' B n'⁻¹ = n B n⁻¹`, so `n⁻¹ n'` normalizes both `T` and `B` and lies in `T(k)`.

Closed subgroups are cut out by Hopf ideals of the coordinate algebra, which reverses inclusions:
`B ≤ I` says that the subgroup cut out by `B` contains the one cut out by `I`. Rational points act
on Hopf ideals by conjugation, so the rational points of the normalizer of the subgroup cut out by
`I` are the stabilizer of `I`.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.exists_mem_stabilizer_eq_mul_mul`: every rational point is
  `b * n * c` with `b` and `c` in `B(k)` and `n` normalizing `T`.
* `TauCeti.reductiveCommHopfAlgProperty.doubleCosetMk_eq_iff`: two points `n` and `n'` normalizing
  `T` have the same double coset exactly when `n⁻¹ * n' ∈ T(k)`.
* `TauCeti.SplitMaximalTorus.normalizerCharacterHom_eq_one_iff`: a point normalizing `T` acts
  trivially on the characters of `T` exactly when it lies in `T(k)`.
* `TauCeti.SplitMaximalTorus.weylGroupEquivDoubleCoset`: the bijection `W ≃ B(k) \\ G(k) / B(k)`.
* `TauCeti.reductiveCommHopfAlgProperty.finite_doubleCosetQuotient`: there are finitely many double
  cosets of `B(k)` in `G(k)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §14.12.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §28.3.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open FiniteTypeCommHopfAlgCat HopfIdeal

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {B I : HopfIdeal k H}

/-- **The Bruhat decomposition: existence.** Let `B` be a Borel subgroup of a reductive group `G`
over an algebraically closed field of characteristic zero, containing the maximal torus `T` cut out
by `I`. Every rational point of `G` is `b * n * c` with `b` and `c` in `B(k)` and `n` normalizing
`T`. -/
theorem exists_mem_stabilizer_eq_mul_mul (hH : reductiveCommHopfAlgProperty k H)
    (hB : IsBorelOverAlgClosed k H B) (hI : IsMaximalTorus k H.obj I) (hBI : B ≤ I)
    (g : WithConv (H →ₐ[k] k)) :
    ∃ n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I,
      ∃ b ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k),
        ∃ c ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k),
          g = b * n * c := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff ..).mp hB).1
  -- Let `S` be a maximal torus of both `B` and `g B g⁻¹`. In `B`, move `S` to `T`, and `T` to
  -- `g⁻¹ S g`.
  obtain ⟨S, hS, hBS, hgBS⟩ := hH.exists_isMaximalTorus_le_le hB (hB.conjugate g)
  obtain ⟨b, hb, hbS⟩ := hS.exists_mem_quotientPointsSubgroup_conjugate_eq hI hBS hBI
  obtain ⟨c, hc, hcI⟩ := hI.exists_mem_quotientPointsSubgroup_conjugate_eq (hS.conjugate g⁻¹) hBI
    ((conjugate_le_iff_le_conjugate_inv B S g).mp hgBS)
  refine ⟨b * g * c, ?_, b⁻¹, inv_mem hb, c⁻¹, inv_mem hc, by group⟩
  rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, conjugate_mul, conjugate_mul, hcI,
    conjugate_conjugate_inv, hbS]

/-- A point normalizing a maximal torus and a Borel subgroup containing it lies in the torus. -/
private theorem mem_quotientPointsSubgroup_of_conjugate_eq
    (hH : reductiveCommHopfAlgProperty k H)
    (hB : IsBorelOverAlgClosed k H B) (hI : IsMaximalTorus k H.obj I) (hBI : B ≤ I)
    {n : WithConv (H →ₐ[k] k)} (hnI : I.conjugate n = I) (hnB : B.conjugate n = B) :
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨T, hT⟩ := hI.exists_splitMaximalTorus
  rw [← hT] at hBI hnI ⊢
  exact T.mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self hH hB hBI hnI hnB

/-- **The Bruhat decomposition: uniqueness.** Let `B` be a Borel subgroup of a reductive group `G`
over an algebraically closed field of characteristic zero, containing the maximal torus `T` cut out
by `I`. Two rational points `n` and `n'` of the normalizer of `T` have the same double coset,
`B(k) n B(k) = B(k) n' B(k)`, exactly when they have the same class modulo `T(k)`. -/
theorem doubleCosetMk_eq_iff (hH : reductiveCommHopfAlgProperty k H)
    (hB : IsBorelOverAlgClosed k H B) (hI : IsMaximalTorus k H.obj I) (hBI : B ≤ I)
    {n n' : WithConv (H →ₐ[k] k)}
    (hn : n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I)
    (hn' : n' ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I) :
    DoubleCoset.mk (CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
        (CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k)) n =
      DoubleCoset.mk (CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
        (CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k)) n' ↔
      n⁻¹ * n' ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff ..).mp hB).1
  rw [DoubleCoset.eq]
  refine ⟨?_, fun h ↦ ⟨1, one_mem _, n⁻¹ * n',
    CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hBI _ h, by group⟩⟩
  rintro ⟨b, hb, c, hc, rfl⟩
  rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate] at hn hn'
  have hcB := conjugate_eq_self_of_mem_quotientPointsSubgroup B hc
  have hbB := conjugate_eq_self_of_mem_quotientPointsSubgroup B hb
  -- `T` and `b T b⁻¹` are maximal tori of `B ∩ n' B n'⁻¹`, conjugate by one of its points `d`.
  have hn'B : B.conjugate (b * n * c) = (B.conjugate n).conjugate b := by
    rw [conjugate_mul, hcB, conjugate_mul]
  have hnBI : B.conjugate n ≤ I := (conjugate_mono n hBI).trans_eq hn
  have hle : B ⊔ B.conjugate (b * n * c) ≤ I :=
    sup_le hBI ((conjugate_mono _ hBI).trans_eq hn')
  have hle' : B ⊔ B.conjugate (b * n * c) ≤ I.conjugate b :=
    sup_le (hbB.symm.trans_le (conjugate_mono b hBI)) (hn'B.trans_le (conjugate_mono b hnBI))
  obtain ⟨d, hd, hdI⟩ := (hI.conjugate b).exists_mem_quotientPointsSubgroup_conjugate_eq hI hle' hle
  have hdB := CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj le_sup_left _ hd
  have hdB' := CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj le_sup_right _ hd
  -- So `d * b` lies in `B` and normalizes `T`, hence lies in `T`.
  have hdb : d * b ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) :=
    hH.mem_quotientPointsSubgroup_of_conjugate_eq hB hI hBI (by rw [conjugate_mul, hdI])
      (conjugate_eq_self_of_mem_quotientPointsSubgroup B (mul_mem hdB hb))
  -- Therefore `n' B n'⁻¹ = n B n⁻¹`.
  have hBB : B.conjugate (b * n * c) = B.conjugate n := by
    rw [← conjugate_eq_self_of_mem_quotientPointsSubgroup _ hdB', hn'B, ← conjugate_mul,
      conjugate_eq_self_of_mem_quotientPointsSubgroup _
        (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hnBI _ hdb)]
  refine hH.mem_quotientPointsSubgroup_of_conjugate_eq hB hI hBI ?_ ?_
  · rw [conjugate_mul, hn', ← hn, conjugate_inv_conjugate, hn]
  · rw [conjugate_mul, hBB, conjugate_inv_conjugate]

end reductiveCommHopfAlgProperty

namespace SplitMaximalTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

omit [IsAlgClosed k] [CharZero k] in
/-- The rational points of the normalizer of `T` are the stabilizer of its defining ideal. -/
private theorem mem_normalizerPoints_iff (T : SplitMaximalTorus k H r) {n : WithConv (H →ₐ[k] k)} :
    n ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective ↔
      n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) T.definingIdeal := by
  rw [BialgHom.mem_normalizerPoints, MulAction.mem_stabilizer_iff, smul_eq_conjugate,
    definingIdeal_eq_kerOfSurjective]

/-- **A maximal torus of a reductive group is its own centralizer**, on rational points: a point of
the normalizer of `T` acts trivially on the characters of `T` exactly when it lies in `T`. -/
theorem normalizerCharacterHom_eq_one_iff
    (hH : reductiveCommHopfAlgProperty k (of k H)) (T : SplitMaximalTorus k H r)
    (n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :
    BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n = 1 ↔
      (n : WithConv (H →ₐ[k] k)) ∈
        CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k) := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · -- A point acting trivially on characters normalizes the Borel subgroups `P(ψ)` containing `T`.
    obtain ⟨B, hBT, hB⟩ := HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le (H := of k H)
      T.isMaximalTorus_definingIdeal
    refine T.mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self hH hB hBT
      (T.mem_normalizerPoints_iff.mp n.property) ?_
    obtain ⟨ψ, -, rfl⟩ := hB.exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T hBT
    rw [BialgHom.conjugate_parabolicDefiningHopfIdeal_cocharacter _ T.surjective, map_inv, hn,
      inv_one]
    rfl
  · rw [definingIdeal_eq_kerOfSurjective,
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range] at hn
    obtain ⟨t, ht⟩ := hn
    obtain rfl : BialgHom.mapDomainToNormalizer _ T.surjective t = n :=
      Subtype.ext ((BialgHom.coe_mapDomainToNormalizer ..).trans ht)
    exact BialgHom.normalizerCharacterHom_mapDomainToNormalizer ..

/-- Two points normalizing `T` have the same double coset exactly when they induce the same element
of the Weyl group. -/
private theorem doubleCosetMk_eq_iff_normalizerCharacterHom_eq
    (hH : reductiveCommHopfAlgProperty k (of k H)) (T : SplitMaximalTorus k H r) {B : HopfIdeal k H}
    (hB : IsBorelOverAlgClosed k (of k H) B) (hBT : B ≤ T.definingIdeal)
    (n n' : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :
    DoubleCoset.mk (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k))
        (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k)) n =
      DoubleCoset.mk (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k))
        (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k)) n' ↔
      BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n =
        BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n' := by
  refine (hH.doubleCosetMk_eq_iff hB T.isMaximalTorus_definingIdeal hBT
    (T.mem_normalizerPoints_iff.mp n.property) (T.mem_normalizerPoints_iff.mp n'.property)).trans ?_
  rw [← inv_mul_eq_one (a := BialgHom.normalizerCharacterHom _ T.surjective n), ← map_inv,
    ← map_mul]
  exact (T.normalizerCharacterHom_eq_one_iff hH (n⁻¹ * n')).symm

/-- **The Bruhat decomposition**: the bijection `W ≃ B(k) \ G(k) / B(k)` between the Weyl group of a
maximal torus `T` of a reductive group `G` and the double cosets of a Borel subgroup `B` containing
`T`, over an algebraically closed field of characteristic zero. It sends the class of a point `n` of
the normalizer of `T` to `B(k) n B(k)`; see
`TauCeti.SplitMaximalTorus.weylGroupEquivDoubleCoset_normalizerCharacterHom`. -/
noncomputable def weylGroupEquivDoubleCoset (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (of k H)) {B : HopfIdeal k H}
    (hB : IsBorelOverAlgClosed k (of k H) B) (hBT : B ≤ T.definingIdeal) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≃
      DoubleCoset.Quotient
        (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k) : Set (WithConv (H →ₐ[k] k)))
        (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k)) :=
  .ofBijective (fun w ↦ DoubleCoset.mk _ _
      (((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ T.surjective).mp
        w.property).choose : WithConv (H →ₐ[k] k))) <| by
    have hspec (w : BialgHom.weylGroup T.coordinateMap.hom T.surjective) :=
      ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ _).mp w.property).choose_spec
    refine ⟨fun w w' h ↦ Subtype.ext ?_, fun q ↦ ?_⟩
    · rw [← hspec w, ← hspec w']
      exact (T.doubleCosetMk_eq_iff_normalizerCharacterHom_eq hH hB hBT _ _).mp h
    · obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      obtain ⟨n, hn, b, hb, c, hc, rfl⟩ :=
        hH.exists_mem_stabilizer_eq_mul_mul hB T.isMaximalTorus_definingIdeal hBT g
      let m : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective :=
        ⟨n, T.mem_normalizerPoints_iff.mpr hn⟩
      refine ⟨⟨_, (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨m, rfl⟩⟩,
        ((T.doubleCosetMk_eq_iff_normalizerCharacterHom_eq hH hB hBT _ m).mpr
          (hspec _)).trans ?_⟩
      exact (DoubleCoset.eq ..).mpr ⟨b, hb, c, hc, rfl⟩

/-- The bijection of the Bruhat decomposition sends the class of a point `n` of the normalizer of
`T` to the double coset `B(k) n B(k)`. -/
@[simp]
theorem weylGroupEquivDoubleCoset_normalizerCharacterHom (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (of k H)) {B : HopfIdeal k H}
    (hB : IsBorelOverAlgClosed k (of k H) B) (hBT : B ≤ T.definingIdeal)
    (n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective)
    (hn : BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n ∈
      BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    T.weylGroupEquivDoubleCoset hH hB hBT ⟨_, hn⟩ =
      DoubleCoset.mk (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k))
        (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k)) n :=
  (T.doubleCosetMk_eq_iff_normalizerCharacterHom_eq hH hB hBT _ n).mpr
    ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ _).mp hn).choose_spec

end SplitMaximalTorus

/-- **A reductive group is a finite union of double cosets of a Borel subgroup**, on rational points
over an algebraically closed field of characteristic zero. -/
theorem reductiveCommHopfAlgProperty.finite_doubleCosetQuotient {k : Type u} [Field k] [CharZero k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B : HopfIdeal k H}
    (hH : reductiveCommHopfAlgProperty k H) (hB : IsBorelOverAlgClosed k H B) :
    Finite (DoubleCoset.Quotient
      (CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) :
        Set (WithConv (H →ₐ[k] k)))
      (CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k))) := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨I, hBI, hI⟩ := hB.exists_isMaximalTorus_ge
  obtain ⟨T, hT⟩ := hI.exists_splitMaximalTorus
  exact Finite.of_equiv _ (T.weylGroupEquivDoubleCoset hH hB (hBI.trans_eq hT.symm))

end TauCeti
