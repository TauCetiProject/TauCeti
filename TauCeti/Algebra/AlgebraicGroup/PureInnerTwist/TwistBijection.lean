/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology

/-!
# The twist bijection for a pure inner twist

Let `G` be an affine group over a field `k`, let `L/k` be a field extension and let `(G', ψ, z)` be
a pure inner twist of `G` split by `L`. The isomorphism `ψ` identifies `G'(L)` with the twist of
`G(L)` by `z`. So the twisting bijection of nonabelian cohomology gives a bijection

`H¹(Gal(L/k), G'(L)) ≃ H¹(Gal(L/k), G(L))`, `[d] ↦ [σ ↦ ψ⁻¹(d(σ)) z(σ)]`.

The bijection preserves the base point exactly when `[z] = 1`. If the fixed field of `Gal(L/k)`
is `k`, this condition is equivalent to triviality of the pure inner twist. The bijection is
compatible with isomorphisms of pure inner twists. In particular the
cardinality of `H¹` is the same for all pure inner twists of `G`.

We transport `TauCeti.NonabelianH1.Cocycle.ofTwistEquiv` and
`TauCeti.NonabelianH1.ofTwistEquiv` to the pure inner twist via
`TauCeti.PureInnerTwist.pointsEquiv`.

## Main definitions

* `TauCeti.PureInnerTwist.cocycleEquiv`: the twisting bijection on continuous cocycles.
* `TauCeti.PureInnerTwist.h1Equiv`: the bijection `H¹(Gal(L/k), G'(L)) ≃ H¹(Gal(L/k), G(L))`.

## Main results

* `TauCeti.PureInnerTwist.h1Equiv_mk`: the bijection on the class of a cocycle.
* `TauCeti.PureInnerTwist.h1Equiv_one`: the base point goes to the class of the pure inner twist.
* `TauCeti.RigidInnerTwist.Hom.h1Equiv_map`: compatibility with isomorphisms of pure inner twists.

## References

* The abstract twisting equivalences `TauCeti.NonabelianH1.Cocycle.ofTwistEquiv` and
  `TauCeti.NonabelianH1.ofTwistEquiv`.
* A. Borel, J.-P. Serre, *Théorèmes de finitude en cohomologie galoisienne*, Comment. Math. Helv. 39
  (1964), §1.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3, Proposition 35.
-/

public section

open CategoryTheory

namespace TauCeti.PureInnerTwist

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L]
  [Algebra k L] (P : PureInnerTwist H L)

-- The two coefficient transports use this open-set criterion for the discrete points.
private theorem isOpen_preimage_pointsEquiv_iff (s : Set (GaloisPoints k P.form L)) :
    IsOpen (P.pointsEquiv ⁻¹' s) ↔ IsOpen s := by
  have : DiscreteTopology (NonabelianH1.Twist P.cocycle) :=
    (NonabelianH1.Twist.continuousMulEquiv P.cocycle).toHomeomorph.symm.discreteTopology
  exact iff_of_true (isOpen_discrete _) (isOpen_discrete _)

/-- The cocycle `σ ↦ ψ⁻¹(d(σ)) z(σ)` of `G(L)` for a cocycle `d` of `G'(L)`, where `(G', ψ, z)` is a
pure inner twist of `G`. -/
noncomputable def cocycleEquiv :
    NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k P.form L) ≃
      NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L) :=
  (NonabelianH1.Cocycle.mapEquiv
    (P.pointsEquiv.toContinuousMulEquiv P.isOpen_preimage_pointsEquiv_iff)
    (fun σ x ↦ by simp only [MulEquiv.toContinuousMulEquiv_apply, pointsEquiv_smul])).symm.trans
    P.cocycle.ofTwistEquiv

/-- The values of the cocycle `σ ↦ ψ⁻¹(d(σ)) z(σ)`. -/
@[simp]
theorem cocycleEquiv_apply (d : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k P.form L))
    (σ : L ≃ₐ[k] L) : P.cocycleEquiv d σ = mapOver P.iso.inv (d σ) * P.cocycle σ := by
  simp only [cocycleEquiv, Equiv.trans_apply, NonabelianH1.Cocycle.ofTwistEquiv_apply,
    NonabelianH1.Cocycle.mapEquiv_symm_apply, MulEquiv.toContinuousMulEquiv_symm_apply,
    toOriginal_pointsEquiv_symm]

/-- The inverse bijection removes the twisting cocycle before applying `ψ` to the result. -/
@[simp]
theorem cocycleEquiv_symm_apply (d : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L))
    (σ : L ≃ₐ[k] L) :
    P.cocycleEquiv.symm d σ = mapOver P.iso.hom (d σ * (P.cocycle σ)⁻¹) := by
  have h := P.cocycleEquiv_apply (P.cocycleEquiv.symm d) σ
  rw [Equiv.apply_symm_apply] at h
  rw [h, mul_inv_cancel_right, mapOver_hom_mapOver_inv]

/-- The trivial cocycle of `G'(L)` goes to the cocycle `z`. -/
@[simp]
theorem cocycleEquiv_one : P.cocycleEquiv 1 = P.cocycle := by
  ext σ : 1
  simp

/-- The twisting cocycle corresponds to the trivial cocycle of the inner form. -/
@[simp]
theorem cocycleEquiv_symm_cocycle : P.cocycleEquiv.symm P.cocycle = 1 :=
  P.cocycleEquiv.symm_apply_eq.2 P.cocycleEquiv_one.symm

/-- **The twist bijection.** For a pure inner twist `(G', ψ, z)` of `G`, the bijection
`H¹(Gal(L/k), G'(L)) ≃ H¹(Gal(L/k), G(L))` that carries the base point to the class of `z`. -/
noncomputable def h1Equiv :
    NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k P.form L) ≃
      NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L) :=
  (NonabelianH1.mapEquiv
    (P.pointsEquiv.toContinuousMulEquiv P.isOpen_preimage_pointsEquiv_iff)
    (fun σ x ↦ by simp only [MulEquiv.toContinuousMulEquiv_apply, pointsEquiv_smul])).symm.trans
    (NonabelianH1.ofTwistEquiv P.cocycle)

/-- The twist bijection on the class of a cocycle. -/
@[simp]
theorem h1Equiv_mk (d : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k P.form L)) :
    P.h1Equiv (.mk d) = .mk (P.cocycleEquiv d) := by
  rw [h1Equiv, cocycleEquiv, Equiv.trans_apply, Equiv.trans_apply,
    NonabelianH1.mapEquiv_symm_mk,
    NonabelianH1.ofTwistEquiv_mk]

/-- The inverse twist bijection on the class of a cocycle. -/
@[simp]
theorem h1Equiv_symm_mk (d : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    P.h1Equiv.symm (.mk d) = .mk (P.cocycleEquiv.symm d) := by
  rw [Equiv.symm_apply_eq, h1Equiv_mk, Equiv.apply_symm_apply]

/-- Two cocycles of `G'(L)` are cohomologous exactly when their images in the cocycles of `G(L)`
are. -/
theorem cocycleEquiv_equiv_iff
    {d d' : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k P.form L)} :
    P.cocycleEquiv d ≈ P.cocycleEquiv d' ↔ d ≈ d' := by
  have h : P.h1Equiv (.mk d) = P.h1Equiv (.mk d') ↔
      NonabelianH1.mk d = NonabelianH1.mk d' := P.h1Equiv.injective.eq_iff
  simpa only [h1Equiv_mk, NonabelianH1.mk_eq_mk_iff, NonabelianH1.Cocycle.equiv_iff] using h

/-- The twist bijection carries the base point to the class of the pure inner twist. -/
@[simp]
theorem h1Equiv_one : P.h1Equiv 1 = P.cohomologyClass := by
  rw [← NonabelianH1.mk_one, h1Equiv_mk, cocycleEquiv_one, cohomologyClass_def]

/-- The class of the pure inner twist comes from the base point. -/
@[simp]
theorem h1Equiv_symm_cohomologyClass : P.h1Equiv.symm P.cohomologyClass = 1 :=
  P.h1Equiv.symm_apply_eq.2 P.h1Equiv_one.symm

variable {P} {Q : PureInnerTwist H L}

/-- An isomorphism `(f, g)` of pure inner twists carries the twist bijection of the source to the
one of the target: it is `f` on `H¹(Gal(L/k), G'(L))`. -/
theorem _root_.TauCeti.RigidInnerTwist.Hom.h1Equiv_map (a : RigidInnerTwist.Hom P Q)
    (c : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k P.form L)) :
    Q.h1Equiv (NonabelianH1.map (.id _) (GaloisPoints.map L a.iso.hom.hom)
      (fun σ x ↦ GaloisPoints.map_smul _ σ x) c) = P.h1Equiv c := by
  induction c using NonabelianH1.induction_on with | mk d =>
  refine (congrArg Q.h1Equiv (NonabelianH1.map_mk _ _ _ d)).trans ?_
  rw [h1Equiv_mk, h1Equiv_mk, NonabelianH1.mk_eq_mk_iff]
  refine ⟨a.point, fun σ ↦ ?_⟩
  have h : mapOver Q.iso.inv (GaloisPoints.map L a.iso.hom.hom (d σ)) =
      a.point * mapOver P.iso.inv (d σ) * a.point⁻¹ := by
    have h' := congrArg (fun f ↦ mapOver f (mapOver P.iso.inv (d σ))) a.baseChangeMap_comp
    simp only [mapOver_comp, mapOver_hom_mapOver_inv, mapOver_baseChangeMap,
      mapOver_conjIso_hom] at h'
    rw [h', mapOver_inv_mapOver_hom]
  have hd := congrArg (mapOver Q.iso.inv) (NonabelianH1.Cocycle.map_apply (.id _)
    (GaloisPoints.map L a.iso.hom.hom) (fun σ x ↦ GaloisPoints.map_smul _ σ x) d σ)
  rw [cocycleEquiv_apply, cocycleEquiv_apply, a.cocycle_eq, hd.trans h]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

end TauCeti.PureInnerTwist
