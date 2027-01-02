/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.Algebra.Lie.Sl2.BaseChange
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Chevalley involutions of pinned reductive groups

Let `P` be a pinning (`TauCeti.Pinning`) of a smooth reductive group `G` over a ring with connected
spectrum, with split maximal torus `T` and simple root vectors `x_α`. A *Chevalley involution* of
`(G, P)` is an automorphism `θ` of `G` that restricts to inversion on `T` and sends every `x_α` to
`-y_α`, where `y_α` is the opposite root vector for which `x_α` and `y_α` are the raising and
lowering elements of an `sl₂`-triple. For `GL_n` with its standard pinning this is the inverse
transpose. The map `g ↦ θ(g)⁻¹` is then an anti-automorphism of `G` that fixes `T` pointwise and
sends `x_α` to `y_α`. If `2` is not a zero divisor, it also sends `y_α` to `x_α`.

The definition does not ask that `θ` be an involution. Over a domain of characteristic zero this is
a theorem, because there is at most one Chevalley involution and the inverse of a Chevalley
involution is another one. Uniqueness also makes `θ` natural: an isomorphism of pinned groups
intertwines their Chevalley involutions. In particular `θ` commutes with the pinned automorphisms
of `G`, so it is compatible with the action by which a quasi-split form of `G` is defined.

Uniqueness fails in characteristic two. For `SL₂` the composite of `θ` with conjugation by a point
of the torus of `PGL₂` inverts `T` and sends `x_α` to a multiple `-c y_α`. The raising element
`x_α` and the lowering element `c y_α` are part of an `sl₂`-triple exactly when `2 c = 2`.

Automorphisms of `G` are written on the coordinate Hopf algebra, as in `TauCeti.Pinning.comapOfIso`.

## Main definitions

* `TauCeti.Pinning.IsChevalleyInvolution`: Chevalley involutions of a pinned group.

## Main results

* `TauCeti.Pinning.IsChevalleyInvolution.unique`: over a domain of characteristic zero there is at
  most one Chevalley involution.
* `TauCeti.Pinning.IsChevalleyInvolution.symm_eq`: it is an involution.
* `TauCeti.Pinning.IsChevalleyInvolution.trans_eq_trans` and
  `TauCeti.Pinning.IsChevalleyInvolution.trans_pinnedAut_eq_pinnedAut_trans`: isomorphisms of
  pinned groups intertwine the Chevalley involutions, and pinned automorphisms commute with the
  Chevalley involution.
* `TauCeti.Pinning.IsChevalleyInvolution.comapOfIso`,
  `TauCeti.Pinning.IsChevalleyInvolution.reindex`,
  `TauCeti.Pinning.IsChevalleyInvolution.baseChange` and
  `TauCeti.Pinning.IsChevalleyInvolution.baseChange_of_faithfullyFlat`: transport along
  isomorphisms, reparametrization of the torus and base change.
* `TauCeti.Pinning.IsChevalleyInvolution.mapDomain_torus` and
  `TauCeti.Pinning.IsChevalleyInvolution.dualCotangentMap_tangentVector`: a Chevalley involution
  inverts the points of the torus and is `-1` on its Lie algebra.
* `TauCeti.Pinning.IsChevalleyInvolution.dualCotangentMap_rootVector` and
  `TauCeti.Pinning.IsChevalleyInvolution.dualCotangentMap_eq_neg_rootVector`: it exchanges `x_α` and
  `y_α` up to sign, for every `y_α` as above, if `2` is not a zero divisor.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §14.3, for the
  involution of the Lie algebra.
-/

public section

open CategoryTheory Module TensorProduct

namespace TauCeti.Pinning

universe u

section ConnectedSpace

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H L : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H]
  [Algebra.FiniteType R L] [Algebra.Smooth R L] {r : ℕ}

/-- An automorphism `θ` of a pinned group, written on the coordinate Hopf algebra, is a **Chevalley
involution** if it restricts to inversion on the split maximal torus and if, for every simple root
vector `x`, its differential sends `x` to `-y`, where `x` and `y` are the raising and lowering
elements of an `sl₂`-triple. -/
structure IsChevalleyInvolution (P : Pinning R H r) (θ : H ≅ H) : Prop where
  /-- The automorphism inverts the torus. -/
  comapOfIso_torus : P.torus.comapOfIso θ = P.torus.reindex (.neg _)
  /-- The negative of the image of a simple root vector completes it to an `sl₂`-triple. -/
  exists_isSl2Triple (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    ∃ h, IsSl2Triple h (P.rootVector α) (-Derivation.dualCotangentMap θ.hom.hom (P.rootVector α))

namespace IsChevalleyInvolution

variable {P : Pinning R H r} {Q : Pinning R L r} {θ : H ≅ H} {η : L ≅ L}

/-- The inverse of a Chevalley involution is a Chevalley involution. -/
theorem symm (hθ : P.IsChevalleyInvolution θ) : P.IsChevalleyInvolution θ.symm where
  comapOfIso_torus := by
    have h := congrArg (fun T ↦ (T.comapOfIso θ.symm).reindex (.neg _)) hθ.comapOfIso_torus
    have hneg : (AddEquiv.neg (ULift.{u} (Fin r) →₀ ℤ)).trans (.neg _) = .refl _ := by ext; simp
    simpa only [SplitMaximalTorus.comapOfIso_comapOfIso, Iso.symm_self_id,
      SplitMaximalTorus.comapOfIso_refl, SplitMaximalTorus.comapOfIso_reindex,
      SplitMaximalTorus.reindex_reindex, hneg, SplitMaximalTorus.reindex_refl] using h.symm
  exists_isSl2Triple α := by
    obtain ⟨h, t⟩ := hθ.exists_isSl2Triple α
    have hx : Derivation.dualCotangentMap θ.symm.hom.hom
        (Derivation.dualCotangentMap θ.hom.hom (P.rootVector α)) = P.rootVector α :=
      Derivation.dualCotangentMap_dualCotangentMap_of_comp_eq_id
        (by simp [← CommHopfAlgCat.hom_comp]) _
    have t' := (t.mapLieEquiv (Derivation.dualCotangentLieEquiv
      (CommHopfAlgCat.ofIso θ.symm))).neg_symm
    simp only [Derivation.dualCotangentLieEquiv_apply, CommHopfAlgCat.coe_ofIso,
      map_neg, hx, neg_neg] at t'
    exact ⟨_, t'⟩

/-- The coordinate form of `comapOfIso_torus`. -/
private theorem coordinateMap_comp (hθ : P.IsChevalleyInvolution θ) :
    P.torus.coordinateMap.hom.comp θ.hom.hom = (P.torus.reindex (.neg _)).coordinateMap.hom := by
  rw [← hθ.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp]

/-- The differential of a Chevalley involution sends the weight space of `β` into that of `-β`. -/
theorem dualCotangentMap_mem_adjointWeightSpace_neg (hθ : P.IsChevalleyInvolution θ)
    {β : ULift.{u} (Fin r) →₀ ℤ} {x : Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace P.torus.coordinateMap.hom (Multiplicative.ofAdd β)) :
    Derivation.dualCotangentMap θ.hom.hom x ∈
      Derivation.adjointWeightSpace P.torus.coordinateMap.hom (Multiplicative.ofAdd (-β)) := by
  have h := θ.hom.hom.dualCotangentMap_mem_adjointWeightSpace _ _ hx
  rwa [hθ.coordinateMap_comp, SplitMaximalTorus.adjointWeightSpace_reindex] at h

/-- **The differential of a Chevalley involution on the torus is `-1`.** -/
theorem dualCotangentMap_tangentVector (hθ : P.IsChevalleyInvolution θ)
    (c : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) :
    Derivation.dualCotangentMap θ.hom.hom
        (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) P.torus.coordinateMap.hom c) =
      -BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) P.torus.coordinateMap.hom c := by
  have hc : c ∘ₗ (AddEquiv.neg _).toIntLinearEquiv.toLinearMap = -c := by
    ext
    simp
  rw [BialgHom.dualCotangentMap_tangentVector, hθ.coordinateMap_comp,
    SplitMaximalTorus.reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom, BialgHom.tangentVector_domCongrBialgEquiv_comp,
    hc, map_neg]

/-- **A Chevalley involution sends `x_α` to `-y_α`**, for every opposite root vector `y_α` that
completes the simple root vector `x_α` to an `sl₂`-triple, if `2` is not a zero divisor. -/
theorem dualCotangentMap_rootVector (hθ : P.IsChevalleyInvolution θ) (h2 : IsRegular (2 : R))
    {α : {α // P.torus.IsSimpleRoot P.borel α}} {h y : Dual R (Bialgebra.CotangentSpace R H)}
    (hy : y ∈ Derivation.adjointWeightSpace P.torus.coordinateMap.hom
      (Multiplicative.ofAdd (-α.val))) (t : IsSl2Triple h (P.rootVector α) y) :
    Derivation.dualCotangentMap θ.hom.hom (P.rootVector α) = -y := by
  obtain ⟨h₀, t₀⟩ := hθ.exists_isSl2Triple α
  -- The preimage of `y` lies in the root space of `α`, so `y` is a multiple of the image of `x_α`.
  have hmem := hθ.symm.dualCotangentMap_mem_adjointWeightSpace_neg hy
  rw [neg_neg] at hmem
  obtain ⟨a, ha⟩ := (P.rootSpaceEquiv α).surjective ⟨_, hmem⟩
  replace ha := congrArg (Derivation.dualCotangentMap θ.hom.hom) (congrArg Subtype.val ha)
  rw [coe_rootSpaceEquiv_apply, map_smul, Derivation.dualCotangentMap_dualCotangentMap_of_comp_eq_id
    (by simp [← CommHopfAlgCat.hom_comp])] at ha
  -- Both semisimple elements act on `x_α` by `2`, so the multiple is `-1`.
  have hh : h = -a • h₀ := by
    rw [← t.lie_e_f, ← ha, lie_smul, ← t₀.lie_e_f, lie_neg, smul_neg, neg_smul, neg_neg]
  have h2a := t.lie_h_e_smul R
  rw [hh, smul_lie, t₀.lie_h_e_smul R, smul_smul] at h2a
  have ha1 : -a = 1 := h2.right (by simpa using P.smul_rootVector_injective α h2a)
  rw [← ha, ← neg_smul, ha1, one_smul]

/-- **A Chevalley involution sends `y_α` to `-x_α`**, for every opposite root vector `y_α` that
completes the simple root vector `x_α` to an `sl₂`-triple, if `2` is not a zero divisor. -/
theorem dualCotangentMap_eq_neg_rootVector (hθ : P.IsChevalleyInvolution θ)
    (h2 : IsRegular (2 : R)) {α : {α // P.torus.IsSimpleRoot P.borel α}}
    {h y : Dual R (Bialgebra.CotangentSpace R H)}
    (hy : y ∈ Derivation.adjointWeightSpace P.torus.coordinateMap.hom
      (Multiplicative.ofAdd (-α.val))) (t : IsSl2Triple h (P.rootVector α) y) :
    Derivation.dualCotangentMap θ.hom.hom y = -P.rootVector α := by
  have hx := congrArg (Derivation.dualCotangentMap θ.hom.hom)
    (hθ.symm.dualCotangentMap_rootVector h2 hy t)
  rw [Derivation.dualCotangentMap_dualCotangentMap_of_comp_eq_id
    (by simp [← CommHopfAlgCat.hom_comp]), map_neg] at hx
  rw [hx, neg_neg]

/-- **Transport of a Chevalley involution**: if `θ` is a Chevalley involution of a pinned group,
then its conjugate by an isomorphism `e` is one for the pinning transported along `e`. -/
theorem comapOfIso (hη : Q.IsChevalleyInvolution η) (e : H ≅ L) :
    (Q.comapOfIso e).IsChevalleyInvolution (e ≪≫ η ≪≫ e.symm) where
  comapOfIso_torus := by
    rw [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_comapOfIso, Iso.trans_assoc,
      Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, ← SplitMaximalTorus.comapOfIso_comapOfIso,
      hη.comapOfIso_torus, SplitMaximalTorus.comapOfIso_reindex]
  exists_isSl2Triple α := by
    let β : {β // Q.torus.IsSimpleRoot Q.borel β} :=
      ⟨α.val, (Q.isSimpleRoot_comapOfIso_iff e _).mp α.property⟩
    obtain ⟨h, t⟩ := hη.exists_isSl2Triple β
    have he : Derivation.dualCotangentMap (e ≪≫ η ≪≫ e.symm).hom.hom
        (Derivation.dualCotangentMap e.hom.hom (Q.rootVector β)) =
          Derivation.dualCotangentMap e.hom.hom
            (Derivation.dualCotangentMap η.hom.hom (Q.rootVector β)) := by
      simp only [← LinearMap.comp_apply, ← Derivation.dualCotangentMap_comp,
        ← CommHopfAlgCat.hom_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have t' := t.mapLieEquiv (Derivation.dualCotangentLieEquiv
      (CommHopfAlgCat.ofIso e))
    simp only [Derivation.dualCotangentLieEquiv_apply, CommHopfAlgCat.coe_ofIso, map_neg] at t'
    rw [comapOfIso_rootVector, he]
    exact ⟨_, t'⟩

/-- Reparametrizing the torus does not change the Chevalley involutions. -/
theorem reindex (hθ : P.IsChevalleyInvolution θ)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    (P.reindex φ).IsChevalleyInvolution θ where
  comapOfIso_torus := by
    have hφ : (AddEquiv.neg _).trans φ = φ.trans (.neg _) := by ext; simp
    rw [reindex_torus, SplitMaximalTorus.comapOfIso_reindex, hθ.comapOfIso_torus,
      SplitMaximalTorus.reindex_reindex, SplitMaximalTorus.reindex_reindex, hφ]
  exists_isSl2Triple α := by
    rw [reindex_rootVector]
    exact hθ.exists_isSl2Triple _

/-- Base change of a Chevalley involution to a ring over which the semisimple elements of the
`sl₂`-triples of the simple root vectors do not vanish. -/
private theorem baseChange_of_tmul_ne_zero (hθ : P.IsChevalleyInvolution θ) (S : Type u)
    [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]
    (hS : ∀ {h y : Dual R (Bialgebra.CotangentSpace R H)}
      (β : {β // P.torus.IsSimpleRoot P.borel β}), IsSl2Triple h (P.rootVector β) y →
        (1 : S) ⊗ₜ[R] h ≠ 0) :
    (P.baseChange S).IsChevalleyInvolution
      ((_root_.TauCeti.CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso θ) where
  comapOfIso_torus := by
    rw [baseChange_torus, ← SplitMaximalTorus.baseChange_comapOfIso, hθ.comapOfIso_torus,
      SplitMaximalTorus.baseChange_reindex]
  exists_isSl2Triple α := by
    let β : {β // P.torus.IsSimpleRoot P.borel β} :=
      ⟨α.val, (P.isSimpleRoot_baseChange_iff S _).mp α.property⟩
    obtain ⟨h, t⟩ := hθ.exists_isSl2Triple β
    have hx : (P.baseChange S).rootVector α =
        Derivation.cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ P.rootVector β) :=
      P.baseChange_rootVector S α
    have hy : Derivation.dualCotangentMap
        ((_root_.TauCeti.CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso θ).hom.hom
          ((P.baseChange S).rootVector α) = Derivation.cotangentDualBaseChangeEquiv R S H
            (1 ⊗ₜ Derivation.dualCotangentMap θ.hom.hom (P.rootVector β)) := by
      rw [hx, Functor.mapIso_hom, _root_.TauCeti.CommHopfAlgCat.baseChangeFunctor_map,
        _root_.TauCeti.CommHopfAlgCat.hom_baseChangeMap,
        Derivation.dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul]
    have t' := (t.baseChange (hS β t)).mapLieEquiv
      (Derivation.cotangentDualBaseChangeLieEquiv R S H)
    simp only [Derivation.cotangentDualBaseChangeLieEquiv_apply, tmul_neg, map_neg] at t'
    rw [hy, hx]
    exact ⟨_, t'⟩

/-- **Base change of a Chevalley involution** to a ring with connected spectrum in which `2 ≠ 0`.
For the adjoint group `PGL₂` in characteristic two the coroot vector vanishes, so the root vectors
do not belong to an `sl₂`-triple. For a faithfully flat base change see
`TauCeti.Pinning.IsChevalleyInvolution.baseChange_of_faithfullyFlat`. -/
theorem baseChange (hθ : P.IsChevalleyInvolution θ) (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] [NeZero (2 : S)] :
    (P.baseChange S).IsChevalleyInvolution
      ((_root_.TauCeti.CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso θ) :=
  hθ.baseChange_of_tmul_ne_zero S fun {h _} β t h0 ↦ by
    let α : {α // (P.baseChange S).torus.IsSimpleRoot (P.baseChange S).borel α} :=
      ⟨β.val, (P.isSimpleRoot_baseChange_iff S _).mpr β.property⟩
    have he : ⁅Derivation.cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ h),
        (P.baseChange S).rootVector α⁆ = 2 • (P.baseChange S).rootVector α := by
      rw [P.baseChange_rootVector S α, Derivation.lie_cotangentDualBaseChangeEquiv_tmul,
        t.lie_h_e_nsmul, mul_one, tmul_smul, map_nsmul]
    rw [h0, map_zero, zero_lie, ← ofNat_smul_eq_nsmul S] at he
    exact two_ne_zero ((P.baseChange S).smul_rootVector_injective α
      (he.symm.trans (zero_smul ..).symm))

/-- **Faithfully flat base change of a Chevalley involution**, to a ring with connected spectrum, in
every characteristic. -/
theorem baseChange_of_faithfullyFlat (hθ : P.IsChevalleyInvolution θ) (S : Type u) [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [ConnectedSpace (PrimeSpectrum S)] :
    (P.baseChange S).IsChevalleyInvolution
      ((_root_.TauCeti.CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso θ) :=
  hθ.baseChange_of_tmul_ne_zero S fun _ t ↦
    (map_ne_zero_iff (TensorProduct.mk R S _ 1)
      (Module.FaithfullyFlat.tensorProduct_mk_injective _)).mpr t.h_ne_zero

/-- **A Chevalley involution inverts the torus**, on points with values in any algebra over the base
ring. So the anti-automorphism `g ↦ θ(g)⁻¹` fixes the torus. -/
theorem mapDomain_torus (hθ : P.IsChevalleyInvolution θ) {A : Type*} [CommRing A] [Algebra R A]
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
    BialgHom.mapDomain θ.hom.hom (BialgHom.mapDomain P.torus.coordinateMap.hom t) =
      (BialgHom.mapDomain P.torus.coordinateMap.hom t)⁻¹ := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hθ.coordinateMap_comp,
    SplitMaximalTorus.reindex_coordinateMap, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, ← map_inv]
  congr 1
  apply WithConv.ofConv_injective
  ext x
  simp [SplitTorus.hom_characterCoordinateRingIso_hom]

end IsChevalleyInvolution

end ConnectedSpace

namespace IsChevalleyInvolution

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H L : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] [Algebra.FiniteType R L] [Algebra.Smooth R L]
  {r : ℕ} {P : Pinning R H r} {Q : Pinning R L r} {θ θ' : H ≅ H} {η : L ≅ L}

/-- **Uniqueness of the Chevalley involution** of a pinned reductive group over a domain of
characteristic zero. -/
theorem unique (hθ : P.IsChevalleyInvolution θ) (hθ' : P.IsChevalleyInvolution θ') : θ = θ' := by
  ext1
  refine P.hom_ext ?_ fun α ↦ ?_
  · simpa only [SplitMaximalTorus.comapOfIso_coordinateMap] using congrArg (·.coordinateMap)
      (hθ.comapOfIso_torus.trans hθ'.comapOfIso_torus.symm)
  · obtain ⟨h, t⟩ := hθ'.exists_isSl2Triple α
    rw [hθ.dualCotangentMap_rootVector (.of_ne_zero two_ne_zero)
      (neg_mem (hθ'.dualCotangentMap_mem_adjointWeightSpace_neg (P.rootVector_mem α))) t, neg_neg]

/-- **A Chevalley involution is an involution**, over a domain of characteristic zero. -/
theorem symm_eq (hθ : P.IsChevalleyInvolution θ) : θ.symm = θ :=
  hθ.symm.unique hθ

/-- **Naturality of the Chevalley involution.** Over a domain of characteristic zero, an isomorphism
that matches the pinnings of two groups up to a reparametrization of the torus intertwines their
Chevalley involutions. -/
theorem trans_eq_trans (hθ : P.IsChevalleyInvolution θ) (hη : Q.IsChevalleyInvolution η)
    {e : H ≅ L} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : Q.comapOfIso e = P.reindex φ) : θ ≪≫ e = e ≪≫ η := by
  have h' : e ≪≫ η ≪≫ e.symm = θ := (h ▸ hη.comapOfIso e).unique (hθ.reindex φ)
  rw [← h']
  simp

/-- **The Chevalley involution commutes with the pinned automorphisms**, over a domain of
characteristic zero. -/
theorem trans_pinnedAut_eq_pinnedAut_trans (hθ : P.IsChevalleyInvolution θ) (σ : P.pinnedAut) :
    θ ≪≫ (σ : Aut H).asIso = (σ : Aut H).asIso ≪≫ θ :=
  hθ.trans_eq_trans hθ (P.comapOfIso_eq_reindex_characterAction σ)

end IsChevalleyInvolution

end TauCeti.Pinning
