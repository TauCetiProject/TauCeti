/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# Borel subgroups are self-normalizing

Let `G` be a smooth connected affine group over an algebraically closed field `k` of any
characteristic. This file proves Chevalley's normalizer theorem on rational points: every Borel
subgroup `B` of `G` is its own normalizer. The same statement follows for every closed subgroup
containing a Borel subgroup, that is, for the parabolic subgroups of `G`.

The standard proof is an induction on the dimension (Borel, Theorem 11.16; Humphreys, §23.1). The
proof here averages a cocharacter instead. Let `T ⊆ B` be a maximal torus, and let `n` be a rational
point normalizing both `T` and `B`. Then `B` contains `P(ψ)` for a cocharacter `ψ` of `T`
(`TauCeti.SplitMaximalTorus.exists_le_parabolicDefiningHopfIdeal_cocharacter`). The automorphism of
the character lattice induced by `n` has finite order, so the sum `μ` of the translates `ψᵢ` of `ψ`
by the powers of `n` is a finite sum, and `n` fixes `μ`. As `n` normalizes `B`, each `P(ψᵢ)` lies in
`B`. If `⟨χ, μ⟩ ≥ 0` for a weight `χ` of `T` on `Lie G`, then `⟨χ, ψᵢ⟩ ≥ 0` for some `i`, so the
weight space of `χ` lies in `Lie P(ψᵢ) ⊆ Lie B`. Hence `Lie P(μ) ⊆ Lie B`, and `P(μ) ⊆ B` because
`P(μ)` is connected and `P(μ) ∩ B` is smooth. Finally `n` lies in `Z(μ) ⊆ P(μ) ⊆ B`. For an
arbitrary rational point `g` normalizing `B`, the maximal tori `T` and `g T g⁻¹` of `B` are
conjugate by a point `b` of `B`, and the argument applies to `n = b g`.

A rational point of `B` that normalizes a diagonalizable subgroup of `B` centralizes it, since `B`
modulo its unipotent radical is commutative; this applies to `T`. So a rational point normalizing
`T` and `B` lies in `Z(T)`: the Weyl group acts freely on the Borel subgroups containing `T`.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_self_iff_of_smooth_of_connectedSpace`:
  **Borel subgroups are self-normalizing** on rational points.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_iff_of_smooth_of_connectedSpace`: closed
  subgroups `P` and `Q` containing the same Borel subgroup satisfy `g P g⁻¹ = Q` only when `P = Q`
  and `g ∈ P(k)`.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.
    conjugate_eq_self_iff_of_le_of_smooth_of_connectedSpace`: a closed subgroup `P` containing a
  Borel subgroup satisfies `g P g⁻¹ = P` exactly when `g ∈ P(k)`.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.
    normalizer_quotientPointsSubgroup_of_le_of_smooth_of_connectedSpace`: the rational points of a
  closed subgroup containing a Borel subgroup form a self-normalizing subgroup.
* `BialgHom.mem_centralizerPointsSubgroup_of_mem_quotientPointsSubgroup`: a rational point of a
  connected solvable subgroup that normalizes a diagonalizable subgroup of it centralizes the
  latter.
* `TauCeti.SplitMaximalTorus.mem_centralizerPointsSubgroup_of_conjugate_eq_self`: a rational point
  normalizing a maximal torus and a Borel subgroup containing it centralizes the torus.
* `TauCeti.SplitMaximalTorus.mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self`: for a
  reductive group in characteristic zero, a rational point normalizing a maximal torus and a Borel
  subgroup containing it lies in the torus.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §23.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.48 and Corollary 17.49.
-/

public section

open CategoryTheory TauCeti.Cocharacter

universe u

namespace BialgHom

open TauCeti

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {X : Type*} [CommGroup X]

/-- **A rational point of a connected solvable subgroup that normalizes a diagonalizable subgroup
centralizes it.** Here `B` is a smooth connected solvable subgroup, for instance a Borel subgroup,
of an affine group of finite type over an algebraically closed field, and `B` contains the closed
subgroup `D(X)`, for instance a maximal torus. So `N_B(D(X)) = Z_B(D(X))` on rational points. -/
theorem mem_centralizerPointsSubgroup_of_mem_quotientPointsSubgroup
    {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBπ : B ≤ HopfIdeal.kerOfSurjective π hπ) {n : WithConv (H →ₐ[k] k)}
    (hnπ : (HopfIdeal.kerOfSurjective π hπ).conjugate n = HopfIdeal.kerOfSurjective π hπ)
    (hnB : n ∈ CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k)) :
    n ∈ π.centralizerPointsSubgroup (CommAlgCat.of k k) := by
  let Q := FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B
  have : IsReduced Q := isReduced_of_smoothCommHopfAlgProperty hB.smooth
  have : ConnectedSpace (PrimeSpectrum Q) := hB.geometricallyConnected.connectedSpace
  have : Group.IsSolvable (WithConv (Q →ₐ[k] k)) := hB.geometricallySolvable.isSolvable
  let q : H →ₐc[k] Q := Bialgebra.Quotient.mkBialgHom B.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective (R := k) B.toIdeal
  let πB : Q →ₐc[k] MonoidAlgebra k X := Bialgebra.Quotient.liftBialgHom B.toIdeal π
    fun x hx ↦ (HopfIdeal.mem_kerOfSurjective π hπ).mp (hBπ hx)
  have hπq (y : H) : πB (q y) = π y := by
    rw [Bialgebra.Quotient.mkBialgHom_apply]
    exact Bialgebra.Quotient.liftBialgHom_mk B.toIdeal π _ y
  have hπB : Function.Surjective πB := .of_comp (g := q) (by simpa only [Function.comp_def, hπq])
  obtain ⟨m, hmn⟩ := hnB
  obtain rfl : BialgHom.mapDomain q m = n := by
    rw [← hmn, CommHopfAlgCat.coe_quotientPointsHom, CommHopfAlgCat.hom_mkQuotient]
  lift BialgHom.mapDomain q m to π.normalizerPoints hπ using
    (mem_normalizerPoints ..).mpr hnπ with g hgm
  have hg := normalizerCharacterHom_comp π hπ g⁻¹
  rw [InvMemClass.coe_inv, inv_inv, hgm] at hg
  rw [hgm]
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker ..).mpr <|
    (centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq _ _).mpr
      (AlgHom.ext fun x ↦ ?_)
  -- Replace `x` by a function `y` with the same restriction to `D(X)`, whose restriction to `B` is
  -- a class function.
  have hspan : DiagonalizableGroup.groupLikeSpannedProperty k
      (FiniteTypeCommHopfAlgCat.quotient Q (HopfIdeal.kerOfSurjective πB hπB)) :=
    (DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mpr <|
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
        (HopfIdeal.kerLiftBialgEquiv πB hπB).toCoalgEquiv).mpr
          (MonoidAlgebra.groupLikeSetSpan_eq_top k X)
  obtain ⟨c, hc, hcx⟩ :=
    HopfIdeal.exists_mem_classFunctions_sub_mem_of_groupLikeSpanned hspan (q x)
  rw [HopfIdeal.mem_kerOfSurjective, map_sub, hπq, sub_eq_zero] at hcx
  obtain ⟨y, rfl⟩ := hq c
  have hgz (z : H) : π (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q m) z) =
      MonoidAlgebra.domCongr k k (normalizerCharacterHom π hπ g⁻¹) (π z) := by
    simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgEquiv.coe_toAlgHom] using
      DFunLike.congr_fun hg z
  have hm : q (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q m) y) =
      HopfAlgebra.pointConjugationAlgHom m (q y) := by
    simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom] using
      DFunLike.congr_fun (comp_pointConjugationAlgHom_mapDomain q m) y
  -- Conjugation by `n` acts on `D(X)` through its characters, and fixes the restriction of `y`.
  rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom]
  calc π (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q m) x)
      = π (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain q m) y) := by
        rw [hgz, hgz, ← hπq y, hcx]
    _ = πB (HopfAlgebra.pointConjugationAlgHom m (q y)) := by rw [← hm, hπq]
    _ = π x := by rw [HopfAlgebra.pointConjugationAlgHom_apply_of_mem_classFunctions hc, hcx]

end BialgHom

namespace TauCeti

namespace SplitMaximalTorus

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Averaging a cocharacter.** Let `Q` be a smooth closed subgroup of a smooth connected affine
group containing the split maximal torus `T`, and let `w` be an automorphism of finite order of the
character lattice of `T`. If `Q` contains the dynamic parabolic subgroups of all translates of the
cocharacter `ψ` by powers of `w`, then `Q` contains `P(μ)` for some cocharacter `μ` fixed by `w`. -/
private theorem exists_comp_eq_self_of_forall_le (T : SplitMaximalTorus k H r) {Q : HopfIdeal k H}
    [Algebra.Smooth k (H ⧸ Q.toIdeal)] (hQT : Q ≤ T.definingIdeal)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} (hw : IsOfFinOrder w)
    (hP : ∀ i : ℕ, Q ≤ parabolicDefiningHopfIdeal
      (T.coordinateMap.hom.cocharacter (ψ.comp (w ^ i).toMonoidHom))) :
    ∃ μ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      μ.comp w.toMonoidHom = μ ∧
        Q ≤ parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter μ) := by
  refine ⟨∏ i ∈ Finset.range (orderOf w), ψ.comp (w ^ i).toMonoidHom, ?_, ?_⟩
  · -- Composing with `w` permutes the factors cyclically.
    exact Finset.map_prod_range_eq_self_of_periodic (MonoidHom.compHom' w.toMonoidHom)
      (fun i ↦ ψ.comp (w ^ i).toMonoidHom) (by rw [pow_orderOf_eq_one, pow_zero])
      (fun i ↦ by
        ext x : 1
        simp only [MonoidHom.compHom'_apply_apply, MonoidHom.comp_apply, pow_succ,
          MulEquiv.coe_toMonoidHom, MulAut.mul_apply])
  · refine BialgHom.le_parabolicDefiningHopfIdeal_cocharacter_of_adjointWeightSpace_le
      (H := FiniteTypeCommHopfAlgCat.of k H) (fun x hx ↦ (T.mem_definingIdeal x).mp (hQT hx))
      fun χ hχ ↦ ?_
    -- One of the summands of `⟨χ, μ⟩ ≥ 0` is nonnegative.
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.range (orderOf w),
        0 ≤ DiagonalizableGroup.pairing χ (ψ.comp (w ^ i).toMonoidHom) := by
      refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hw.orderOf_pos.ne') ?_
      simpa only [DiagonalizableGroup.pairing_def, prod_apply, toAdd_prod,
        Finset.sum_const_zero] using hχ
    refine le_trans ?_ (LieSubalgebra.toSubmodule_le_toSubmodule _ _ |>.mpr
      (HopfIdeal.lieSubalgebra_antitone (hP i)))
    rw [BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule]
    exact Submodule.map_mono (le_iSup₂_of_le χ hi le_rfl)

/-- **A rational point normalizing a maximal torus and a Borel subgroup containing it lies in the
Borel subgroup.** This is the main step towards
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_self_iff_of_smooth_of_connectedSpace`,
which drops the torus. -/
private theorem mem_quotientPointsSubgroup_of_conjugate_eq_self_of_le
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) {n : WithConv (H →ₐ[k] k)}
    (hnT : T.definingIdeal.conjugate n = T.definingIdeal) (hnB : B.conjugate n = B) :
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  have : Algebra.Smooth k (H ⧸ B.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).2.prop.smooth
  obtain ⟨ψ, -, hψ⟩ := T.exists_le_parabolicDefiningHopfIdeal_cocharacter hB hBT
  lift n to BialgHom.normalizerPoints T.coordinateMap.hom T.surjective using
    (BialgHom.mem_normalizerPoints _ T.surjective n).mpr
      (T.definingIdeal_eq_kerOfSurjective ▸ hnT) with g
  let w := BialgHom.normalizerCharacterHom _ T.surjective g⁻¹
  have hw : IsOfFinOrder w := by
    have hwW : w ∈ BialgHom.weylGroup _ T.surjective :=
      (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨g⁻¹, rfl⟩
    exact Submonoid.isOfFinOrder_coe.mpr
      (isOfFinOrder_of_finite (⟨w, hwW⟩ : BialgHom.weylGroup _ T.surjective))
  -- `B` contains `P(ψ ∘ wⁱ)` for every `i`.
  have hP (i : ℕ) : B ≤ parabolicDefiningHopfIdeal
      (T.coordinateMap.hom.cocharacter (ψ.comp (w ^ i).toMonoidHom)) := by
    have h := BialgHom.conjugate_parabolicDefiningHopfIdeal_cocharacter _ T.surjective (g ^ i) ψ
    rw [← inv_pow, map_pow, SubmonoidClass.coe_pow] at h
    have hgB : (g : WithConv (H →ₐ[k] k)) ^ i ∈ MulAction.stabilizer _ B :=
      pow_mem (MulAction.mem_stabilizer_iff.mpr (by rw [HopfIdeal.smul_eq_conjugate, hnB])) i
    rw [MulAction.mem_stabilizer_iff, HopfIdeal.smul_eq_conjugate] at hgB
    rw [← hgB, ← h]
    exact HopfIdeal.conjugate_mono _ hψ
  obtain ⟨μ, hμw, hBμ⟩ := T.exists_comp_eq_self_of_forall_le hBT hw hP
  refine CommHopfAlgCat.quotientPointsSubgroup_le_of_le H
    (hBμ.trans (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _)) _ ?_
  rw [quotientPointsSubgroup_leviDefiningHopfIdeal]
  refine (BialgHom.conjCocharacter_eq_self_iff _ _).mp ?_
  rw [BialgHom.conjCocharacter_cocharacter, hμw]

/-- **A rational point normalizing a maximal torus and a Borel subgroup containing it centralizes
the torus.** So the Weyl group acts freely on the Borel subgroups containing `T`. Here the group is
smooth and connected, over an algebraically closed field of any characteristic. -/
theorem mem_centralizerPointsSubgroup_of_conjugate_eq_self (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) {n : WithConv (H →ₐ[k] k)}
    (hnT : T.definingIdeal.conjugate n = T.definingIdeal) (hnB : B.conjugate n = B) :
    n ∈ BialgHom.centralizerPointsSubgroup T.coordinateMap.hom (CommAlgCat.of k k) := by
  obtain ⟨_, hBmin⟩ := (HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB
  have hn := T.mem_quotientPointsSubgroup_of_conjugate_eq_self_of_le hB hBT hnT hnB
  rw [T.definingIdeal_eq_kerOfSurjective] at hBT hnT
  exact BialgHom.mem_centralizerPointsSubgroup_of_mem_quotientPointsSubgroup T.surjective
    hBmin.prop hBT hnT hn

omit [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **A rational point normalizing a maximal torus and a Borel subgroup containing it lies in the
torus**, for a reductive group over an algebraically closed field of characteristic zero. -/
theorem mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self [CharZero k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) {n : WithConv (H →ₐ[k] k)}
    (hnT : T.definingIdeal.conjugate n = T.definingIdeal) (hnB : B.conjugate n = B) :
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨ψ, hψ⟩ := T.coordinateMap.hom.exists_forall_nontrivialAdjointWeights_pairing_ne_zero
  -- The centralizer of `T` is `Z(ψ) = T`.
  rw [← T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ,
    BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ]
  exact T.mem_centralizerPointsSubgroup_of_conjugate_eq_self hB hBT hnT hnB

end SplitMaximalTorus

namespace HopfIdeal.IsBorelOverAlgClosed

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] {B P Q : HopfIdeal k H}

/-- **Borel subgroups are self-normalizing** (Chevalley). Let `B` be a Borel subgroup of a smooth
connected affine group over an algebraically closed field. A rational point `g` satisfies
`g B g⁻¹ = B` exactly when it is a rational point of `B`. -/
theorem conjugate_eq_self_iff_of_smooth_of_connectedSpace (hB : IsBorelOverAlgClosed k H B)
    {g : WithConv (H →ₐ[k] k)} :
    B.conjugate g = B ↔
      g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) := by
  refine ⟨fun hg ↦ ?_, conjugate_eq_self_of_mem_quotientPointsSubgroup B⟩
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (k := k) (H := H.obj)
  have hT := T.isMaximalTorus_definingIdeal
  -- It suffices to treat one Borel subgroup, which we take to contain the torus `T`.
  obtain ⟨C, hCT, hC⟩ := hT.exists_isBorelOverAlgClosed_le (H := H)
  refine hC.mem_quotientPointsSubgroup_of_conjugate_eq_self (fun g hg ↦ ?_) hB hg
  -- `g T g⁻¹` and `T` are maximal tori of `C`, conjugate by one of its points `b`.
  obtain ⟨b, hb, hbT⟩ := (IsMaximalTorus.conjugate (H := H) hT
    g).exists_mem_quotientPointsSubgroup_conjugate_eq hT
      (hg.ge.trans (conjugate_mono g hCT)) hCT
  exact (Subgroup.mul_mem_cancel_left _ hb).mp <|
    T.mem_quotientPointsSubgroup_of_conjugate_eq_self_of_le (n := b * g) hC hCT
      (by rw [conjugate_mul, hbT])
      (by rw [conjugate_mul, hg, conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb])

/-- **Parabolic subgroups are self-normalizing, and conjugate standard parabolic subgroups are
equal.** Let `P` and `Q` be closed subgroups of a smooth connected affine group over an
algebraically closed field that contain the same Borel subgroup. Then `g P g⁻¹ = Q` exactly when
`P = Q` and `g ∈ P(k)`. -/
theorem conjugate_eq_iff_of_smooth_of_connectedSpace (hB : IsBorelOverAlgClosed k H B)
    (hPB : P ≤ B) (hQB : Q ≤ B) {g : WithConv (H →ₐ[k] k)} :
    P.conjugate g = Q ↔
      P = Q ∧ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) :=
  hB.conjugate_eq_iff (fun _ ↦ hB.conjugate_eq_self_iff_of_smooth_of_connectedSpace.mp) hPB hQB

/-- **Parabolic subgroups are self-normalizing** on rational points: let `P` be a closed subgroup of
a smooth connected affine group over an algebraically closed field that contains a Borel subgroup.
A rational point `g` satisfies `g P g⁻¹ = P` exactly when `g ∈ P(k)`. -/
theorem conjugate_eq_self_iff_of_le_of_smooth_of_connectedSpace (hB : IsBorelOverAlgClosed k H B)
    (hPB : P ≤ B) (g : WithConv (H →ₐ[k] k)) :
    P.conjugate g = P ↔ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) :=
  hB.conjugate_eq_self_iff_of_le
    (fun _ ↦ hB.conjugate_eq_self_iff_of_smooth_of_connectedSpace.mp) hB hPB g

/-- **The rational points of a parabolic subgroup are self-normalizing**: a closed subgroup `P` of a
smooth connected affine group over an algebraically closed field that contains a Borel subgroup
satisfies `N_{G(k)}(P(k)) = P(k)`. -/
theorem normalizer_quotientPointsSubgroup_of_le_of_smooth_of_connectedSpace
    (hB : IsBorelOverAlgClosed k H B) (hPB : P ≤ B) :
    Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) : Set _) =
      CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) :=
  hB.normalizer_quotientPointsSubgroup_of_le
    (fun _ ↦ hB.conjugate_eq_self_iff_of_smooth_of_connectedSpace.mp) hB hPB

end HopfIdeal.IsBorelOverAlgClosed

end TauCeti
