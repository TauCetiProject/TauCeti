/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Induction
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Torus.Complement
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Torus.Conjugacy

/-!
# Conjugacy of diagonalizable subgroups modulo the unipotent radical

Let `G` be an affine group of finite type over an algebraically closed field `k` of characteristic
zero, with unipotent radical `U = R_u(G)`. This file proves two conjugacy theorems for the
diagonalizable closed subgroups of `G`. For connected solvable `G` they are the conjugacy part of
Milne, Theorem 16.33(d); no connectedness or solvability is needed here.

* Two diagonalizable closed subgroups `T` and `T'` with the same image in `G ⧸ U`, in the sense that
  `U(A) ⊔ T(A) = U(A) ⊔ T'(A)` for every commutative `k`-algebra `A`, are conjugate by a rational
  point of `U`.
* If `T` is a closed subgroup that maps isomorphically onto `G ⧸ U`, every diagonalizable closed
  subgroup is conjugate by a rational point of `U` to a subgroup of `T`.

The first theorem is proved by induction along the centre of `U`
(`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenter_induction`). Let `N` be the reduced
connected centre of `U` and `Q = G ⧸ N`. A diagonalizable subgroup meets `N` trivially, so it maps
isomorphically onto its image in `Q`, whose points are the images of its points. By the theorem for
`Q`, the images of `T` and `T'` are conjugate by a rational point of `R_u(Q) = U ⧸ N`. This point
lifts to a rational point `g` of `U`, as `k` is algebraically closed. Then `gTg⁻¹` and `T'` have the
same image modulo the vector group `N`, so they are conjugate by a rational point of `N`
(`TauCeti.FiniteTypeCommHopfAlgCat.exists_eq_conjugate_of_reducedConnectedCenter_sup_eq`).

For the second theorem, let `T'` be diagonalizable. Sending a point of `T'` to the point of `T` with
the same image in `G ⧸ U` identifies `T'` with a closed subgroup of `T` that has the same image in
`G ⧸ U` as `T'`, and the first theorem applies.

Coordinate rings reverse arrows: the subgroups are cut out by Hopf ideals of the coordinate algebra
of `G`, a smaller subgroup has a larger ideal, and the conjugate of a subgroup by a rational point
`y` is cut out by `TauCeti.HopfIdeal.conjugate`.

## Main declarations

In the `TauCeti.FiniteTypeCommHopfAlgCat` namespace:

* `exists_eq_conjugate_of_unipotentRadical_sup_eq`: two diagonalizable subgroups with the same image
  modulo the unipotent radical are conjugate by a rational point of the unipotent radical.
* `exists_conjugate_le_of_isIso`: every diagonalizable subgroup is conjugate, by a rational point of
  the unipotent radical, into a given complement of the unipotent radical.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open _root_.CommHopfAlgCat

open CategoryTheory WithConv

namespace TauCeti

universe u

/-- Two subgroups with the same product with the preimage of a subgroup have images with the same
product with that subgroup. -/
private theorem _root_.Subgroup.sup_map_eq_of_comap_sup_eq {M N : Type*} [Group M] [Group N]
    (f : M →* N) {V : Subgroup N} {S T : Subgroup M} (h : V.comap f ⊔ S = V.comap f ⊔ T) :
    V ⊔ S.map f = V ⊔ T.map f := by
  have key {S T : Subgroup M} (h : V.comap f ⊔ S = V.comap f ⊔ T) : V ⊔ S.map f ≤ V ⊔ T.map f :=
    sup_le le_sup_left <| (Subgroup.map_mono (le_sup_right.trans h.le)).trans <| by
      rw [Subgroup.map_sup]
      exact sup_le_sup_right (Subgroup.map_comap_le f V) _
  exact le_antisymm (key h) (key h.symm)

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k]

/-- The image of a diagonalizable subgroup under a homomorphism that is a closed immersion on it is
diagonalizable. -/
private theorem groupLikeSpannedProperty_quotient_comap {Q G : FiniteTypeCommHopfAlgCat.{u, u} k}
    (π : Q.obj ⟶ G.obj) {J : HopfIdeal k G}
    (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J))
    (hπJ : Function.Surjective (π ≫ CommHopfAlgCat.mkQuotient G.obj J).hom) :
    DiagonalizableGroup.groupLikeSpannedProperty k (quotient Q (J.comap π.hom)) := by
  rw [← CommHopfAlgCat.kerOfSurjective_comp_mkQuotient π J hπJ]
  exact (DiagonalizableGroup.groupLikeSpannedProperty k).prop_of_iso
    (ObjectProperty.isoMk _ (Hom.quotientKerOfSurjectiveIso _ hπJ).symm) hJ

variable [IsAlgClosed k] [CharZero k]

/-- A diagonalizable subgroup maps by a closed immersion to a quotient by a smooth unipotent
subgroup. -/
private theorem comp_mkQuotient_surjective_of_groupLikeSpanned
    {Q G : FiniteTypeCommHopfAlgCat.{u, u} k} (π : Q.obj ⟶ G.obj)
    (hπ : smoothUnipotentCommHopfAlgProperty k (quotient G (CommHopfAlgCat.kernelHopfIdeal π)))
    {J : HopfIdeal k G} (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J)) :
    Function.Surjective (π ≫ CommHopfAlgCat.mkQuotient G.obj J).hom :=
  have : Algebra.Smooth k (CommHopfAlgCat.quotient G.obj J) :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _)
  CommHopfAlgCat.surjective_of_kernelHopfIdeal_eq_augmentation _
    ((CommHopfAlgCat.kernelHopfIdeal_comp_mkQuotient_eq_augmentation_iff π J).mpr
      (sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent G hJ hπ))

/-- The conjugacy theorem for the group `G`, as the motive of the induction along the centre of the
unipotent radical: two diagonalizable subgroups with the same image modulo the unipotent radical are
conjugate by a rational point of the unipotent radical. -/
private def ConjugateModuloUnipotentRadical (G : FiniteTypeCommHopfAlgCat.{u, u} k) : Prop :=
  ∀ J J' : HopfIdeal k G,
    DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J) →
    DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J') →
    (∀ A : CommAlgCat.{u} k,
      CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G) A ⊔
        CommHopfAlgCat.quotientPointsSubgroup G.obj J A =
      CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G) A ⊔
        CommHopfAlgCat.quotientPointsSubgroup G.obj J' A) →
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
      (CommAlgCat.of k k), J' = J.conjugate y

/-- The inductive step of the conjugacy theorem: it passes from the quotient `Q` of `G` by the
reduced connected centre of the unipotent radical to `G`. -/
private theorem ConjugateModuloUnipotentRadical.of_quotient
    {Q G : FiniteTypeCommHopfAlgCat.{u, u} k} (hQ : ConjugateModuloUnipotentRadical Q)
    (π : Q.obj ⟶ G.obj) (hπ : π.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hN : CommHopfAlgCat.kernelHopfIdeal π =
      (unipotentRadicalDefiningIdeal G).reducedConnectedCenter) :
    ConjugateModuloUnipotentRadical G := by
  intro J J' hJ hJ' himage
  have := HopfAlgebra.isReduced_of_charZero k G
  have hcand := hN ▸
    isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal G
  -- `U` is the inverse image of `R_u(Q)`, also on points.
  have hU (A : CommAlgCat.{u} k) :=
    map_unipotentRadicalDefiningIdeal_of_faithfullyFlat π hπ hcand ▸
      CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap π (unipotentRadicalDefiningIdeal Q) A
  have hsurj {I : HopfIdeal k G}
      (hI : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G I)) :=
    comp_mkQuotient_surjective_of_groupLikeSpanned π hcand.smoothUnipotent hI
  -- The images of the two subgroups in `Q` are conjugate by a rational point of `R_u(Q)`.
  obtain ⟨y₁, hy₁, hJ₁⟩ := hQ (J.comap π.hom) (J'.comap π.hom)
    (groupLikeSpannedProperty_quotient_comap π hJ (hsurj hJ))
    (groupLikeSpannedProperty_quotient_comap π hJ' (hsurj hJ')) fun A ↦ by
      rw [HopfIdeal.quotientPointsSubgroup_comap_eq_map π J (hsurj hJ),
        HopfIdeal.quotientPointsSubgroup_comap_eq_map π J' (hsurj hJ')]
      exact Subgroup.sup_map_eq_of_comap_sup_eq _ (by simpa only [hU A] using himage A)
  -- Lift this point to a rational point `g` of `U`.
  obtain ⟨g, rfl⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective k π hπ.injective y₁
  have hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
      (CommAlgCat.of k k) := (hU _).symm ▸ hy₁
  have hJg := (DiagonalizableGroup.groupLikeSpannedProperty k).prop_of_iso
    (J.quotientConjugationIso _ g rfl).symm hJ
  -- Now the conjugate by `g` of the first subgroup and the second have the same image in `Q`.
  obtain ⟨y, hy, rfl⟩ := exists_eq_conjugate_of_reducedConnectedCenter_sup_eq G hJg hJ'
    fun A _ _ ↦ by
      have h := congr(CommHopfAlgCat.quotientPointsSubgroup Q.obj
        $(hJ₁.trans (HopfIdeal.comap_conjugate π.hom J g).symm) (CommAlgCat.of k A))
      rw [HopfIdeal.quotientPointsSubgroup_comap_eq_map π J' (hsurj hJ'),
        HopfIdeal.quotientPointsSubgroup_comap_eq_map π _ (hsurj hJg)] at h
      have h := congrArg (Subgroup.comap (BialgHom.mapDomain (A := A) π.hom)) h
      have hNA : (BialgHom.mapDomain (A := A) π.hom).ker = _ :=
        (CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor π
          (CommAlgCat.of k A)).symm
      rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, hNA, hN] at h
      exact (sup_comm _ _).trans (h.symm.trans (sup_comm _ _))
  exact ⟨y * g, mul_mem (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
    (HopfIdeal.le_reducedConnectedCenter _) _ hy) hg, (HopfIdeal.conjugate_mul J y g).symm⟩

/-- **Diagonalizable subgroups with the same image modulo the unipotent radical are conjugate by a
rational point of the unipotent radical.** Let `G` be an affine group of finite type over an
algebraically closed field of characteristic zero, with unipotent radical `U`. If the Hopf ideals
`J` and `J'` cut out diagonalizable closed subgroups `T` and `T'` with the same image modulo `U`,
that is `U(A) ⊔ T(A) = U(A) ⊔ T'(A)` for every commutative `k`-algebra `A` (`himage`), then `T'` is
the conjugate of `T` by a rational point `y` of `U`. -/
theorem exists_eq_conjugate_of_unipotentRadical_sup_eq (G : FiniteTypeCommHopfAlgCat.{u, u} k)
    {J J' : HopfIdeal k G}
    (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J))
    (hJ' : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J'))
    (himage : ∀ A : CommAlgCat.{u} k,
      CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G) A ⊔
        CommHopfAlgCat.quotientPointsSubgroup G.obj J A =
      CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G) A ⊔
        CommHopfAlgCat.quotientPointsSubgroup G.obj J' A) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J' = J.conjugate y := by
  have := HopfAlgebra.isReduced_of_charZero k G
  refine unipotentRadicalCenter_induction (motive := ConjugateModuloUnipotentRadical)
    (fun G _ hU J J' _ _ himage ↦ ?_)
    (fun _ _ _ _ π hπ hN hQ ↦ hQ.of_quotient π hπ hN) G J J' hJ hJ' himage
  -- If the unipotent radical is trivial, the two subgroups have the same points.
  refine ⟨1, one_mem _, (HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    (H := G.obj) fun A ↦ ?_).trans J.conjugate_one.symm⟩
  have hbot : CommHopfAlgCat.quotientPointsSubgroup G.obj (HopfIdeal.augmentation k G) A = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr fun g ↦
      CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation G.obj A
  simpa only [hU, hbot, bot_sup_eq] using (himage A).symm

/-- **Diagonalizable subgroups are conjugate into a complement of the unipotent radical.** Let `G`
be an affine group of finite type over an algebraically closed field of characteristic zero, with
unipotent radical `U`, and let `J` cut out a closed subgroup `T` that maps isomorphically onto
`G ⧸ U`. For every diagonalizable closed subgroup `T'`, cut out by `J'`, there is a rational point
`y` of `U` with `T' ⊆ y T y⁻¹`. -/
theorem exists_conjugate_le_of_isIso (G : FiniteTypeCommHopfAlgCat.{u, u} k) {J J' : HopfIdeal k G}
    [IsIso (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
      CommHopfAlgCat.mkQuotient G.obj J)]
    (hJ' : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J')) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J.conjugate y ≤ J' := by
  have := HopfAlgebra.isReduced_of_charZero k G
  have := HopfAlgebra.isReduced_of_charZero k (quotient G J')
  let _ := (isNormal_unipotentRadicalDefiningIdeal G).isHopfSubalgebra_coinvariants.hopfAlgebra
  let ι := CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G)
  have hι : Function.Surjective (ι ≫ CommHopfAlgCat.mkQuotient G.obj J').hom :=
    coinvariantsι_unipotentRadical_comp_mkQuotient_surjective_of_groupLikeSpanned G hJ'
  -- The homomorphism `φ` sends a point of `T'` to the point of `T` with the same image modulo `U`.
  let φ := CommHopfAlgCat.mkQuotient G.obj J ≫ inv (ι ≫ CommHopfAlgCat.mkQuotient G.obj J) ≫
    ι ≫ CommHopfAlgCat.mkQuotient G.obj J'
  have hιφ : ι ≫ φ = ι ≫ CommHopfAlgCat.mkQuotient G.obj J' := by
    rw [← Category.assoc, IsIso.hom_inv_id_assoc]
  have hφ : Function.Surjective φ.hom := by
    have h := hιφ ▸ hι
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at h
    exact h.of_comp
  obtain ⟨y, hy, h⟩ := exists_eq_conjugate_of_unipotentRadical_sup_eq G
    (J := HopfIdeal.kerOfSurjective φ.hom hφ)
    ((DiagonalizableGroup.groupLikeSpannedProperty k).prop_of_iso
      (ObjectProperty.isoMk _ (Hom.quotientKerOfSurjectiveIso φ hφ).symm) hJ') hJ' fun A ↦ by
    have hU : CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G) A =
        (BialgHom.mapDomain (A := A) ι.hom).ker :=
      (congrArg (CommHopfAlgCat.quotientPointsSubgroup G.obj · A)
        (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq
          (isNormal_unipotentRadicalDefiningIdeal G)).symm).trans
        (CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor ι A)
    have hmap := HopfIdeal.map_quotientPointsSubgroup_kerOfSurjective ι φ hφ A
    rw [hιφ, ← HopfIdeal.map_quotientPointsSubgroup] at hmap
    rw [hU, sup_comm, ← Subgroup.comap_map_eq, hmap, Subgroup.comap_map_eq, sup_comm]
  refine ⟨y, hy, (HopfIdeal.conjugate_mono y fun x hx ↦ ?_).trans h.ge⟩
  rw [HopfIdeal.mem_kerOfSurjective]
  have hx0 := (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J x).mpr hx
  exact (congrArg (inv (ι ≫ CommHopfAlgCat.mkQuotient G.obj J) ≫
    ι ≫ CommHopfAlgCat.mkQuotient G.obj J').hom hx0).trans (map_zero _)

end FiniteTypeCommHopfAlgCat

end TauCeti
