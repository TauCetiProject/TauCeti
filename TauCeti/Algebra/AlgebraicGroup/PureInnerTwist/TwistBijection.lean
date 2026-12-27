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

## Main definitions

* `TauCeti.PureInnerTwist.h1Equiv`: the bijection `H¹(Gal(L/k), G'(L)) ≃ H¹(Gal(L/k), G(L))`.

## Main results

* `TauCeti.PureInnerTwist.h1Equiv_mk`: the bijection on the class of a cocycle.
* `TauCeti.PureInnerTwist.h1Equiv_one`: the base point goes to the class of the pure inner twist.
* `TauCeti.PureInnerTwist.Hom.h1Equiv_map`: compatibility with isomorphisms of pure inner twists.

## References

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

/-- The inverse `ψ⁻¹ : G'(L) → G(L)` carries the Galois action on `G'(L)` to the twisted Galois
action `σ ⋆ g = z(σ) σ(g) z(σ)⁻¹` on `G(L)`. -/
theorem mapOver_iso_inv_smul (σ : L ≃ₐ[k] L) (x : GaloisPoints k P.form L) :
    mapOver P.iso.inv (σ • x) =
      P.cocycle σ * σ • mapOver P.iso.inv x * (P.cocycle σ)⁻¹ := by
  have h : P.pointsEquiv.symm (σ • x) = σ • P.pointsEquiv.symm x := by
    rw [MulEquiv.symm_apply_eq, pointsEquiv_smul, MulEquiv.apply_symm_apply]
  have h' := congrArg NonabelianH1.Twist.toOriginal h
  rwa [NonabelianH1.Twist.toOriginal_smul, toOriginal_pointsEquiv_symm,
    toOriginal_pointsEquiv_symm] at h'

/-- The identification of the discrete point groups as a continuous multiplicative equivalence. -/
private noncomputable def continuousPointsEquiv :
    NonabelianH1.Twist P.cocycle ≃ₜ* GaloisPoints k P.form L :=
  haveI : DiscreteTopology (NonabelianH1.Twist P.cocycle) :=
    (NonabelianH1.Twist.continuousMulEquiv P.cocycle).toHomeomorph.symm.discreteTopology
  { P.pointsEquiv with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

private theorem continuousPointsEquiv_smul (σ : L ≃ₐ[k] L) (x : NonabelianH1.Twist P.cocycle) :
    P.continuousPointsEquiv (σ • x) = σ • P.continuousPointsEquiv x :=
  P.pointsEquiv_smul σ x

/-- The cocycle `σ ↦ ψ⁻¹(d(σ)) z(σ)` of `G(L)` for a cocycle `d` of `G'(L)`, where `(G', ψ, z)` is a
pure inner twist of `G`. -/
noncomputable def cocycleEquiv :
    NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k P.form L) ≃
      NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L) :=
  (NonabelianH1.Cocycle.mapEquiv P.continuousPointsEquiv P.continuousPointsEquiv_smul).symm.trans
    P.cocycle.ofTwistEquiv

/-- The values of the cocycle `σ ↦ ψ⁻¹(d(σ)) z(σ)`. -/
@[simp]
theorem cocycleEquiv_apply (d : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k P.form L))
    (σ : L ≃ₐ[k] L) : P.cocycleEquiv d σ = mapOver P.iso.inv (d σ) * P.cocycle σ := by
  rw [cocycleEquiv, Equiv.trans_apply, NonabelianH1.Cocycle.ofTwistEquiv_apply,
    NonabelianH1.Cocycle.mapEquiv_symm_apply]
  exact congrArg (· * P.cocycle σ) (P.toOriginal_pointsEquiv_symm (d σ))

/-- The trivial cocycle of `G'(L)` goes to the cocycle `z`. -/
@[simp]
theorem cocycleEquiv_one : P.cocycleEquiv 1 = P.cocycle := by
  ext σ : 1
  simp

/-- **The twist bijection.** For a pure inner twist `(G', ψ, z)` of `G`, the bijection
`H¹(Gal(L/k), G'(L)) ≃ H¹(Gal(L/k), G(L))` that carries the base point to the class of `z`. -/
noncomputable def h1Equiv :
    NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k P.form L) ≃
      NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L) :=
  (NonabelianH1.mapEquiv P.continuousPointsEquiv P.continuousPointsEquiv_smul).symm.trans
    (NonabelianH1.ofTwistEquiv P.cocycle)

/-- The twist bijection on the class of a cocycle. -/
@[simp]
theorem h1Equiv_mk (d : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k P.form L)) :
    P.h1Equiv (.mk d) = .mk (P.cocycleEquiv d) := by
  rw [h1Equiv, cocycleEquiv, Equiv.trans_apply, Equiv.trans_apply,
    NonabelianH1.mapEquiv_symm_mk,
    NonabelianH1.ofTwistEquiv_mk]

/-- Two cocycles of `G'(L)` are cohomologous exactly when their images in the cocycles of `G(L)`
are. -/
theorem cocycleEquiv_equiv_iff
    {d d' : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k P.form L)} :
    P.cocycleEquiv d ≈ P.cocycleEquiv d' ↔ d ≈ d' := by
  rw [NonabelianH1.Cocycle.equiv_iff, NonabelianH1.Cocycle.equiv_iff,
    ← NonabelianH1.mk_eq_mk_iff, ← NonabelianH1.mk_eq_mk_iff,
    ← h1Equiv_mk, ← h1Equiv_mk]
  exact P.h1Equiv.injective.eq_iff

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
theorem Hom.h1Equiv_map (a : Hom P Q)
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
