/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Chevalley involutions of pinned reductive groups

Let `P` be a pinning (`TauCeti.Pinning`) of a smooth reductive group `G` over a ring with connected
spectrum, with split maximal torus `T` and simple root vectors `x_α`. A *Chevalley involution* of
`(G, P)` is an automorphism `θ` of `G` that restricts to inversion on `T` and sends every `x_α` to
`-y_α`, where `y_α` is the opposite root vector for which `x_α` and `y_α` are the raising and
lowering elements of an `sl₂`-triple. For `GL_n` with its standard pinning this is the inverse
transpose. The map `g ↦ θ(g)⁻¹` is then an anti-automorphism of `G` that fixes `T` pointwise and
exchanges `x_α` and `y_α`.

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

* `TauCeti.Pinning.IsChevalleyInvolution.eq`: over a domain of characteristic zero there is at most
  one Chevalley involution.
* `TauCeti.Pinning.IsChevalleyInvolution.symm_eq`: it is an involution.
* `TauCeti.Pinning.IsChevalleyInvolution.trans_eq_trans` and
  `TauCeti.Pinning.IsChevalleyInvolution.trans_pinnedAut`: isomorphisms of pinned groups intertwine
  the Chevalley involutions, and pinned automorphisms commute with the Chevalley involution.
* `TauCeti.Pinning.IsChevalleyInvolution.comapOfIso`,
  `TauCeti.Pinning.IsChevalleyInvolution.reindex` and
  `TauCeti.Pinning.IsChevalleyInvolution.baseChange`: transport along isomorphisms,
  reparametrization of the torus and base change.
* `TauCeti.Pinning.IsChevalleyInvolution.mapDomain_torus`: on points, a Chevalley involution inverts
  the torus.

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
    have hx : Derivation.dualCotangentMap θ.inv.hom
        (Derivation.dualCotangentMap θ.hom.hom (P.rootVector α)) = P.rootVector α := by
      simp only [← LinearMap.comp_apply, ← Derivation.dualCotangentMap_comp,
        ← CommHopfAlgCat.hom_comp, Iso.inv_hom_id, CommHopfAlgCat.hom_id_eq_bialgHom_id,
        Derivation.dualCotangentMap_id, LinearMap.id_apply]
    have t' := (t.mapLieEquiv (Derivation.dualCotangentLieEquiv
      (CommHopfAlgCat.ofIso θ.symm))).neg_symm
    simp only [Derivation.dualCotangentLieEquiv_apply, CommHopfAlgCat.coe_ofIso, Iso.symm_hom,
      map_neg, hx, neg_neg] at t'
    exact ⟨_, t'⟩

/-- A Chevalley involution sends the simple root vector of `α` into the root space of `-α`. -/
theorem dualCotangentMap_rootVector_mem (hθ : P.IsChevalleyInvolution θ)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    Derivation.dualCotangentMap θ.hom.hom (P.rootVector α) ∈
      Derivation.adjointWeightSpace P.torus.coordinateMap.hom (Multiplicative.ofAdd (-α.val)) := by
  have h := (P.comapOfIso θ).rootVector_mem
    ⟨α.val, (P.isSimpleRoot_comapOfIso_iff θ _).mpr α.property⟩
  rw [comapOfIso_rootVector] at h
  -- Restated without the proof that `α` is a simple root of the transported torus.
  have h' : Derivation.dualCotangentMap θ.hom.hom (P.rootVector α) ∈ Derivation.adjointWeightSpace
      (P.comapOfIso θ).torus.coordinateMap.hom (Multiplicative.ofAdd α.val) := h
  rwa [Pinning.comapOfIso_torus, hθ.comapOfIso_torus,
    SplitMaximalTorus.adjointWeightSpace_reindex] at h'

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

/-- **Base change of a Chevalley involution** to a ring with connected spectrum in which `2 ≠ 0`.
For the adjoint group `PGL₂` in characteristic two the coroot vector vanishes, so the root vectors
do not belong to an `sl₂`-triple. -/
theorem baseChange (hθ : P.IsChevalleyInvolution θ) (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] [NeZero (2 : S)] :
    (P.baseChange S).IsChevalleyInvolution
      ((_root_.TauCeti.CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso θ) where
  comapOfIso_torus := by
    rw [baseChange_torus, ← SplitMaximalTorus.baseChange_comapOfIso, hθ.comapOfIso_torus,
      SplitMaximalTorus.baseChange_reindex]
  exists_isSl2Triple α := by
    obtain ⟨h, t⟩ := hθ.exists_isSl2Triple
      ⟨α.val, (P.isSimpleRoot_baseChange_iff S _).mp α.property⟩
    have hx := P.baseChange_rootVector S α
    have hy : Derivation.dualCotangentMap
        ((_root_.TauCeti.CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso θ).hom.hom
          ((P.baseChange S).rootVector α) = _ :=
      (congrArg _ hx).trans
        (Derivation.dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul θ.hom.hom (1 : S) _)
    have he : ⁅Derivation.cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ h),
        (P.baseChange S).rootVector α⁆ = 2 • (P.baseChange S).rootVector α := by
      rw [hx, Derivation.lie_cotangentDualBaseChangeEquiv_tmul, t.lie_h_e_nsmul, mul_one,
        tmul_smul, map_nsmul]
    refine ⟨Derivation.cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ h), fun h0 ↦ ?_, ?_, he, ?_⟩
    · rw [h0, zero_lie, ← ofNat_smul_eq_nsmul S] at he
      exact two_ne_zero ((P.baseChange S).smul_rootVector_injective α
        (he.symm.trans (zero_smul ..).symm))
    · rw [hy, hx, ← map_neg, ← tmul_neg, Derivation.lie_cotangentDualBaseChangeEquiv_tmul, mul_one,
        t.lie_e_f]
    · rw [hy, ← map_neg, ← tmul_neg, Derivation.lie_cotangentDualBaseChangeEquiv_tmul, mul_one,
        t.lie_h_f_nsmul, tmul_neg, tmul_smul, map_neg, map_nsmul]

/-- **A Chevalley involution inverts the torus**, on points with values in any algebra over the base
ring. So the anti-automorphism `g ↦ θ(g)⁻¹` fixes the torus. -/
theorem mapDomain_torus (hθ : P.IsChevalleyInvolution θ) {A : Type*} [CommRing A] [Algebra R A]
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
    BialgHom.mapDomain θ.hom.hom (BialgHom.mapDomain P.torus.coordinateMap.hom t) =
      (BialgHom.mapDomain P.torus.coordinateMap.hom t)⁻¹ := by
  have h : P.torus.coordinateMap.hom.comp θ.hom.hom =
      (P.torus.reindex (.neg _)).coordinateMap.hom := by
    rw [← hθ.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp]
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, h,
    SplitMaximalTorus.reindex_coordinateMap, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, ← map_inv]
  congr 1
  apply WithConv.ofConv_injective
  ext x
  simp [SplitTorus.hom_characterCoordinateRingIso_hom]

end IsChevalleyInvolution

end ConnectedSpace

namespace IsChevalleyInvolution

/-- Uniqueness of the Chevalley involution over a field of characteristic zero. -/
private theorem eq_of_field {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ} {P : Pinning k H r} {θ θ' : H ≅ H}
    (hθ : P.IsChevalleyInvolution θ) (hθ' : P.IsChevalleyInvolution θ') : θ = θ' := by
  ext1
  refine P.hom_ext ?_ fun α ↦ ?_
  · simpa only [SplitMaximalTorus.comapOfIso_coordinateMap] using congrArg (·.coordinateMap)
      (hθ.comapOfIso_torus.trans hθ'.comapOfIso_torus.symm)
  · -- The two images of `x_α` lie in the root space of `-α`, so they differ by a scalar `c`.
    obtain ⟨h, t⟩ := hθ.exists_isSl2Triple α
    obtain ⟨h', t'⟩ := hθ'.exists_isSl2Triple α
    obtain ⟨c, hc⟩ := P.torus.exists_smul_eq_of_mem_adjointWeightSpace
      P.reductive.reductiveCommHopfAlgProperty (neg_ne_zero.mpr α.property.isPositiveRoot.ne_zero)
      (hθ.dualCotangentMap_rootVector_mem α) (neg_ne_zero.mp t.f_ne_zero)
      (hθ'.dualCotangentMap_rootVector_mem α)
    -- Both `h` and `h' = c • h` act on `x_α` by `2`, so `c = 1`.
    have hh : h' = c • h := by
      rw [← t'.lie_e_f, ← hc, ← smul_neg, lie_smul, t.lie_e_f]
    have h2 := t'.lie_h_e_smul k
    rw [hh, smul_lie, t.lie_h_e_smul k, smul_smul] at h2
    have hc1 : c = 1 := by simpa using smul_left_injective k t.e_ne_zero h2
    rw [← hc, hc1, one_smul]

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H L : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] [Algebra.FiniteType R L] [Algebra.Smooth R L]
  {r : ℕ} {P : Pinning R H r} {Q : Pinning R L r} {θ θ' : H ≅ H} {η : L ≅ L}

/-- **Uniqueness of the Chevalley involution** of a pinned reductive group over a domain of
characteristic zero. -/
theorem eq (hθ : P.IsChevalleyInvolution θ) (hθ' : P.IsChevalleyInvolution θ') : θ = θ' := by
  have hinj := FaithfulSMul.algebraMap_injective R (FractionRing R)
  have : CharZero (FractionRing R) := charZero_of_injective_algebraMap hinj
  have := Algebra.Smooth.flat R H
  ext1
  exact _root_.TauCeti.CommHopfAlgCat.baseChangeMap_injective_hom hinj (congrArg Iso.hom
    ((hθ.baseChange (FractionRing R)).eq_of_field (hθ'.baseChange (FractionRing R))))

/-- **A Chevalley involution is an involution**, over a domain of characteristic zero. -/
theorem symm_eq (hθ : P.IsChevalleyInvolution θ) : θ.symm = θ :=
  hθ.symm.eq hθ

/-- **Naturality of the Chevalley involution.** Over a domain of characteristic zero, an isomorphism
that matches the pinnings of two groups up to a reparametrization of the torus intertwines their
Chevalley involutions. -/
theorem trans_eq_trans (hθ : P.IsChevalleyInvolution θ) (hη : Q.IsChevalleyInvolution η)
    {e : H ≅ L} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : Q.comapOfIso e = P.reindex φ) : θ ≪≫ e = e ≪≫ η := by
  have h' : e ≪≫ η ≪≫ e.symm = θ := (h ▸ hη.comapOfIso e).eq (hθ.reindex φ)
  rw [← h']
  simp

/-- **The Chevalley involution commutes with the pinned automorphisms**, over a domain of
characteristic zero. -/
theorem trans_pinnedAut (hθ : P.IsChevalleyInvolution θ) (σ : P.pinnedAut) :
    θ ≪≫ (σ : Aut H).asIso = (σ : Aut H).asIso ≪≫ θ :=
  hθ.trans_eq_trans hθ (P.comapOfIso_eq_reindex_characterAction σ)

end IsChevalleyInvolution

end TauCeti.Pinning
