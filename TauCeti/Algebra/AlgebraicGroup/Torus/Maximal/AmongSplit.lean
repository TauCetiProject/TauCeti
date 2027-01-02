/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Descent
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product

/-!
# Maximal split tori in Hopf coordinates

Let `G = Spec H` be an affine group of finite type over a field `k`. A maximal split torus of `G`
is a closed subgroup that is a split torus over `k` and is not properly contained in another one.
It need not be a maximal torus: an anisotropic group has the trivial subgroup as its only split
torus. On defining Hopf ideals inclusions are reversed.

Maximal split tori exist, and every split torus is contained in one. The main result is that a
maximal split torus `S` absorbs every homomorphism from a split torus that commutes with it: if
`T` is a split torus and `T → G` has image in the centralizer `Z_G(S)`, then `T → G` factors
through `S`. Indeed the image of `T × S → G` is a split torus containing `S`.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalSplitTorus`: the predicate of being a maximal split torus.
* `TauCeti.HopfIdeal.IsMaximalSplitTorus.comapOfIso_iff` and
  `TauCeti.HopfIdeal.isMaximalSplitTorus_conjugate_iff`: it is invariant under isomorphisms and
  under conjugation by a rational point.
* `TauCeti.HopfIdeal.IsMaximalTorus.isMaximalSplitTorus`: a maximal torus that is split is a
  maximal split torus.
* `TauCeti.HopfIdeal.exists_isMaximalSplitTorus_le`: every split torus is contained in a maximal
  split torus.
* `TauCeti.HopfIdeal.exists_isMaximalSplitTorus_mapDomainBialgHom_comp_eq`: every homomorphism from
  a split torus to `G` factors through a maximal split torus.
* `TauCeti.HopfIdeal.exists_isMaximalSplitTorus_cocharacter_eq`: every cocharacter of `G` is a
  cocharacter of a maximal split torus.
* `TauCeti.HopfIdeal.IsMaximalSplitTorus.exists_mapDomainBialgHom_comp_eq`: a homomorphism from a
  split torus to the centralizer of a maximal split torus `S` factors through `S`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§20.4, 21.11.
* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §4.

The isomorphism and conjugation API follows `TauCeti.HopfIdeal.IsMaximalTorus`.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

open _root_.TauCeti.Bialgebra.TensorProduct

universe u

namespace HopfIdeal

/-- A Hopf ideal defines a **maximal split torus** when its quotient is the coordinate ring of a
split torus and it is minimal with this property. Coordinate rings reverse inclusions, so the closed
subgroup is maximal among those that are split tori over `k`. -/
def IsMaximalSplitTorus (k : Type u) [Field k] (H : _root_.CommHopfAlgCat.{u} k)
    [Algebra.FiniteType k H] (I : HopfIdeal k H) : Prop :=
  Minimal (fun J : HopfIdeal k H ↦
    splitTorusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ J)) I

/-- A closed subgroup is a maximal split torus exactly when it is a split torus and no split torus
is strictly larger. -/
theorem isMaximalSplitTorus_iff (k : Type u) [Field k] (H : _root_.CommHopfAlgCat.{u} k)
    [Algebra.FiniteType k H] (I : HopfIdeal k H) :
    IsMaximalSplitTorus k H I ↔
      splitTorusCommHopfAlgProperty k
          (FiniteTypeCommHopfAlgCat.quotient
            ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I) ∧
        ∀ J : HopfIdeal k H,
          splitTorusCommHopfAlgProperty k
              (FiniteTypeCommHopfAlgCat.quotient
                ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ J) →
            J ≤ I → I ≤ J :=
  Iff.rfl

variable {k : Type u} [Field k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace IsMaximalSplitTorus

/-- A maximal split torus is a split torus. -/
theorem splitTorus {I : HopfIdeal k H.obj} (hI : IsMaximalSplitTorus k H.obj I) :
    splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) :=
  hI.prop

/-- A split torus containing a maximal split torus is equal to it. -/
theorem eq_of_le {I J : HopfIdeal k H.obj} (hI : IsMaximalSplitTorus k H.obj I)
    (hJ : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) (hJI : J ≤ I) :
    J = I :=
  hJI.antisymm (((isMaximalSplitTorus_iff _ _ _).mp hI).2 J hJ hJI)

/-- The inverse image of a maximal split torus under an isomorphism of affine groups is a maximal
split torus. -/
theorem comapOfIso {I : HopfIdeal k K.obj} (hI : IsMaximalSplitTorus k K.obj I) (e : H ≅ K) :
    IsMaximalSplitTorus k H.obj
      (I.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
        (ConcreteCategory.bijective_of_isIso e.hom).2) :=
  FiniteTypeCommHopfAlgCat.minimal_quotientProperty_comapOfIso
    (splitTorusCommHopfAlgProperty k) I hI e

open FiniteTypeCommHopfAlgCat in
/-- Being a maximal split torus is invariant under isomorphisms of affine groups. -/
theorem comapOfIso_iff (e : H ≅ K) (I : HopfIdeal k K.obj) :
    IsMaximalSplitTorus k H.obj
        (I.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
          (ConcreteCategory.bijective_of_isIso e.hom).2) ↔
      IsMaximalSplitTorus k K.obj I := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ hI.comapOfIso e⟩
  simpa only [HopfIdeal.comapOfSurjective_comapOfSurjective, ← toBialgHom_comp, Iso.symm_hom,
    e.inv_hom_id, toBialgHom_id, HopfIdeal.comapOfSurjective_id] using hI.comapOfIso e.symm

/-- The character group of a maximal split torus is torsion-free. -/
theorem isMulTorsionFree {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}
    {hπ : Function.Surjective π} (hS : IsMaximalSplitTorus k H.obj (kerOfSurjective π hπ)) :
    IsMulTorsionFree X :=
  (DiagonalizableGroup.splitTorus_quotient_iff_isMulTorsionFree π hπ rfl).mp hS.splitTorus

end IsMaximalSplitTorus

section Conjugation

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The conjugate of a maximal split torus by a rational point is a maximal split torus. -/
theorem IsMaximalSplitTorus.conjugate {I : HopfIdeal k H}
    (hI : IsMaximalSplitTorus k (_root_.CommHopfAlgCat.of k H) I) (g : WithConv (H →ₐ[k] k)) :
    IsMaximalSplitTorus k (_root_.CommHopfAlgCat.of k H) (I.conjugate g) := by
  have h := hI.comapOfIso (HopfAlgebra.pointConjugationFiniteTypeIso g)
  rw [conjugate_eq_comapOfSurjective]
  simpa only [HopfAlgebra.pointConjugationFiniteTypeIso_hom] using h

/-- Being a maximal split torus is invariant under conjugation by a rational point. -/
@[simp]
theorem isMaximalSplitTorus_conjugate_iff (I : HopfIdeal k H) (g : WithConv (H →ₐ[k] k)) :
    IsMaximalSplitTorus k (_root_.CommHopfAlgCat.of k H) (I.conjugate g) ↔
      IsMaximalSplitTorus k (_root_.CommHopfAlgCat.of k H) I :=
  ⟨fun hI ↦ by simpa using hI.conjugate g⁻¹, fun hI ↦ hI.conjugate g⟩

end Conjugation

/-- A maximal torus that is split is a maximal split torus. -/
theorem IsMaximalTorus.isMaximalSplitTorus {I : HopfIdeal k H.obj} (hI : IsMaximalTorus k H.obj I)
    (hs : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    IsMaximalSplitTorus k H.obj I :=
  (isMaximalSplitTorus_iff _ _ _).mpr
    ⟨hs, fun J hJ hJI ↦ ((isMaximalTorus_iff _ _ _).mp hI).2 J hJ.torus hJI⟩

/-- **Every split torus is contained in a maximal split torus.** On defining Hopf ideals, inclusions
are reversed. -/
theorem exists_isMaximalSplitTorus_le {I : HopfIdeal k H.obj}
    (hI : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    ∃ J ≤ I, IsMaximalSplitTorus k H.obj J := by
  obtain ⟨J, ⟨hJ, hJI⟩, hmin⟩ := exists_minimal_of_smooth_of_connected
    (fun J : HopfIdeal k H ↦
      splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ∧ J ≤ I)
    (fun hJ ↦ hJ.1.torus.smooth)
    (fun hJ ↦ (hJ.1.torus.geometricallyConnected).connectedSpace) ⟨I, hI, le_rfl⟩
  exact ⟨J, hJI, hJ, fun L hL hLJ ↦ hmin ⟨hL, hLJ.trans hJI⟩ hLJ⟩

/-- **Every homomorphism from a split torus factors through a maximal split torus.** Let `f` present
a homomorphism `D(Y) → G` from a split torus. Then there are a maximal split torus `D(ℤⁿ)` of `G`,
presented by `π`, and a homomorphism `q : ℤⁿ → Y` of characters such that `D(Y) → G` is the
composite of `D(Y) → D(ℤⁿ)` and the inclusion. For trivial `Y` this says that maximal split tori
exist. -/
theorem exists_isMaximalSplitTorus_mapDomainBialgHom_comp_eq {Y : Type*} [CommGroup Y]
    [IsMulTorsionFree Y] (f : H →ₐc[k] MonoidAlgebra k Y) :
    ∃ (n : ℕ) (π : H →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
      (hπ : Function.Surjective π) (q : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Y),
      IsMaximalSplitTorus k H.obj (kerOfSurjective π hπ) ∧
        (MonoidAlgebra.mapDomainBialgHom k q).comp π = f := by
  obtain ⟨M, g, hg, rfl⟩ := BialgHom.exists_surjective_mapDomainBialgHom_comp_eq f
  obtain ⟨J, hJg, hJ⟩ := exists_isMaximalSplitTorus_le
    ((DiagonalizableGroup.splitTorus_quotient_iff_isMulTorsionFree g hg rfl).mpr inferInstance)
  obtain ⟨n, π, hπ, rfl⟩ := hJ.splitTorus.exists_kerOfSurjective_eq
  obtain ⟨q, hq, -⟩ :=
    BialgHom.existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective g π hπ fun a b hab ↦ by
      rw [← sub_eq_zero, ← map_sub, ← mem_kerOfSurjective g hg]
      exact hJg ((mem_kerOfSurjective π hπ).mpr (by rw [map_sub, hab, sub_self]))
  exact ⟨n, π, hπ, M.subtype.comp q, hJ, by
    rw [← hq, MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_assoc]⟩

/-- **Every cocharacter of an affine group of finite type over a field is a cocharacter of a maximal
split torus.** -/
theorem exists_isMaximalSplitTorus_cocharacter_eq (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (n : ℕ) (π : H →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
      (hπ : Function.Surjective π)
      (ψ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ),
      IsMaximalSplitTorus k H.obj (kerOfSurjective π hπ) ∧ π.cocharacter ψ = l := by
  obtain ⟨n, π, hπ, ψ, hS, hψ⟩ := exists_isMaximalSplitTorus_mapDomainBialgHom_comp_eq
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
  exact ⟨n, π, hπ, ψ, hS, BialgHom.cocharacter_eq_iff.mpr hψ⟩

/-- **A maximal split torus absorbs the split tori that commute with it.** Let `π` present a maximal
split torus `S = D(X)` of `G`, and let `f` present a homomorphism `D(Y) → G` from a split torus
with image in the centralizer of `S`. Then `D(Y) → G` factors through `S`, by the homomorphism
`D(Y) → D(X)` of some homomorphism `X → Y` of characters. -/
theorem IsMaximalSplitTorus.exists_mapDomainBialgHom_comp_eq {X Y : Type*} [CommGroup X]
    [CommGroup Y] [IsMulTorsionFree Y] {π : H →ₐc[k] MonoidAlgebra k X}
    {hπ : Function.Surjective π} (hS : IsMaximalSplitTorus k H.obj (kerOfSurjective π hπ))
    {f : H →ₐc[k] MonoidAlgebra k Y}
    (hf : (π.centralizerHopfIdeal).toIdeal ≤ RingHom.ker (f : H →+* MonoidAlgebra k Y)) :
    ∃ q : X →* Y, (MonoidAlgebra.mapDomainBialgHom k q).comp π = f := by
  have := hS.isMulTorsionFree
  open AffineGroup.Product in
  obtain ⟨φ, ⟨hφf, hφπ⟩, -⟩ := existsUnique_projectLeft_comp_eq_and_projectRight_comp_eq
    (f := f) (g := π) (by
    have := π.commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker
      (g := toConv f.toAlgHom) hf (includeLeft (R := k) (H₂ := MonoidAlgebra k X)).toAlgHom
      (toConv (includeRight (R := k) (H₁ := MonoidAlgebra k Y)).toAlgHom)
    rwa [← BialgHom.mapDomain_toConv] at this)
  obtain ⟨M, g, hg, hgφ⟩ := BialgHom.exists_surjective_mapDomainBialgHom_comp_eq
    ((MonoidAlgebra.prodTensorBialgEquiv k (G := Y) (H := X)).symm.toBialgHom.comp φ)
  have hφ0 (x : H) (hx : g x = 0) : φ x = 0 := by
    have h := DFunLike.congr_fun hgφ x
    rw [BialgHom.comp_apply, hx, map_zero, BialgHom.comp_apply] at h
    simpa using h.symm
  have hker : kerOfSurjective g hg = kerOfSurjective π hπ :=
    hS.eq_of_le ((DiagonalizableGroup.splitTorus_quotient_iff_isMulTorsionFree g hg rfl).mpr
      inferInstance) fun x hx ↦ by
        rw [mem_kerOfSurjective] at hx ⊢
        rw [← hφπ, BialgHom.comp_apply, hφ0 x hx, map_zero]
  refine (BialgHom.existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective f π hπ
    fun a b hab ↦ ?_).exists
  have hx : a - b ∈ kerOfSurjective g hg :=
    hker ▸ (mem_kerOfSurjective π hπ).mpr (by rw [map_sub, hab, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← hφf, BialgHom.comp_apply,
    hφ0 _ ((mem_kerOfSurjective g hg).mp hx), map_zero]

end HopfIdeal
end TauCeti
