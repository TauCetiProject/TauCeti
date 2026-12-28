/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.GrassmannianOrbit.Closure
public import TauCeti.AlgebraicGeometry.Grassmannian.Congr
public import TauCeti.RingTheory.TensorProduct.Pi

/-!
# Orbits of `Res_{B/R} GLₙ` on the submodules of `Bⁿ`

Let `B` be a commutative algebra over a commutative ring `R` that is finitely generated and
projective as an `R`-module. The group `Res_{B/R} GLₙ` acts on the Grassmannian of rank-`k`
quotients of the `R`-module `Bⁿ` through its action
`TauCeti.Algebra.WeilRestriction.generalLinearStandardComodule`. This file shows that the orbit
morphisms are compatible with base change in `R`: if `B' = B ⊗[R] R'`, then the orbit morphisms of
`Res_{B'/R'} GLₙ` lie over those of `Res_{B/R} GLₙ`, through the projection
`TauCeti.Algebra.WeilRestriction.generalLinearBaseChange` between the groups. This is the
hypothesis under which `TauCeti.Comodule.grassmannianOrbitClosureMap` compares the orbit closures.
For `B = R[X] ⧸ (Q)` with `Q` monic, the group is the group of jets of `GLₙ` along the divisor
`Q = 0`. The file also compares the orbits of `Res_{B/R} GLₙ` and `Res_{T/R} GLₘ` for a homomorphism
`T → B` such that `Bⁿ` is free of rank `m` over `T`.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.grassmannianOrbitMap_generalLinear_comp_grassmannianSchemeHom`:
  the orbit morphisms are compatible with base change.
* `TauCeti.Algebra.WeilRestriction.exists_grassmannianOrbitMap_comp_schemeIsoOfLinearEquiv_eq`:
  for a homomorphism `T → B` of finite projective `R`-algebras and an isomorphism `Tᵐ ≃ Bⁿ` that is
  linear along it, orbits of `Res_{B/R} GLₙ` map into orbits of `Res_{T/R} GLₘ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i and Chapter 7.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Module.Grassmannian WithConv
open TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section BaseChange

variable {R B R' B' : Type u} [CommRing R] [CommRing B] [CommRing R'] [CommRing B'] [Algebra R B]
  [Algebra R R'] [Algebra R' B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R R' B']
  [IsScalarTower R B B'] [Algebra.IsPushout R B R' B'] [Module.Finite R B] [Module.Projective R B]
  [Module.Finite R' B'] [Module.Projective R' B'] {n : ℕ}

attribute [local instance] generalLinearStandardComodule

/-- **Orbit morphisms and base change.** Let `W ⊆ Bⁿ` and `W' ⊆ B'ⁿ` be points of the Grassmannians
of rank-`k` quotients such that the image of `W` in `B'ⁿ` is contained in `W'`. Then the orbit
morphism of `W'` lies over the orbit morphism of `W`. -/
theorem grassmannianOrbitMap_generalLinear_comp_grassmannianSchemeHom {k : ℕ}
    {W : G(k, Fin n → B; R)} {W' : G(k, Fin n → B'; R')}
    (hW : ∀ m ∈ W.toSubmodule, algebraMap B B' ∘ m ∈ W'.toSubmodule) :
    Comodule.grassmannianOrbitMap
        (WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)) W' ≫
        (Algebra.IsPushout.isBaseChange_compLeft R B R' B' (Fin n)).grassmannianSchemeHom k =
      generalLinearBaseChange R B R' B' n ≫ Comodule.grassmannianOrbitMap
        (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) W := by
  let H' := WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)
  let : Algebra R H' := ((algebraMap R' H').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' H' := .of_algebraMap_eq' rfl
  have h := specMap_comp_generalLinearBaseChange (R := R) (B := B) (.id R' H')
  rw [AlgHom.id_toRingHom, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at h
  have hf := Algebra.IsPushout.isBaseChange_compLeft R B R' B' (Fin n)
  rw [Comodule.grassmannianOrbitMap_eq_toSchemeHom,
    IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom,
    hf.grassmannianEquiv_grassmannianOrbitPoint hW
      ((generalLinearPoints R B n H').symm (Matrix.GeneralLinearGroup.map
        (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' H' : _ →+* _)
          (generalLinearPoints R' B' n H' (toConv (.id R' H'))))) _ fun m ↦ ?_]
  · -- the universal point of `Res_{B'/R'} GLₙ` is the point classified by the identity
    rw [h, Comodule.specMap_comp_grassmannianOrbitMap]
  · -- in coordinates both points act through the same matrix
    apply (TensorProduct.piRightComm R H' fun _ ↦ B).injective
    ext i
    rw [Algebra.IsPushout.piRightComm_cancelBaseChange, piRightComm_endOfPoint_generalLinear,
      piRightComm_endOfPoint_generalLinear, MulEquiv.apply_symm_apply,
      ← hf.cancelBaseChange_tmul H' (1 : H') m,
      funext (Algebra.IsPushout.piRightComm_cancelBaseChange (R := R) (B := B) (1 ⊗ₜ _)),
      Matrix.GeneralLinearGroup.val_map_apply]
    -- the isomorphism of coefficient rings acts on vectors and matrices as a ring homomorphism
    exact RingHom.map_mulVec
      (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' H' : B' ⊗[R'] H' →+* B ⊗[R] H') _ _ i

end BaseChange

section RestrictScalars

variable {R T B : Type u} [CommRing R] [CommRing T] [CommRing B] [Algebra R T] [Algebra R B]
  [Module.Finite R T] [Module.Projective R T] [Module.Finite R B] [Module.Projective R B] {m n : ℕ}

attribute [local instance] generalLinearStandardComodule

/-- **Orbit morphisms and restriction of scalars.** Let `σ : T → B` be a homomorphism of finite
projective `R`-algebras, and let `φ` be an isomorphism `Tᵐ ≃ Bⁿ` that is linear along `σ`. Suppose
that another such isomorphism `θ` maps the point `W₀` of the Grassmannian of `Tᵐ` into the point `W`
of the Grassmannian of `Bⁿ`. Then the orbit morphism of `W`, followed by the isomorphism of
Grassmannians induced by `φ⁻¹`, factors through the orbit morphism of `W₀`. -/
theorem exists_grassmannianOrbitMap_comp_schemeIsoOfLinearEquiv_eq (σ : T →ₐ[R] B)
    (φ θ : (Fin m → T) ≃ₗ[R] (Fin n → B)) (hφ : ∀ c t, φ (c • t) = σ c • φ t)
    (hθ : ∀ c t, θ (c • t) = σ c • θ t) {k : ℕ} {W₀ : G(k, Fin m → T; R)}
    {W : G(k, Fin n → B; R)} (hW : ∀ t ∈ W₀.toSubmodule, θ t ∈ W.toSubmodule) :
    ∃ p : Spec (.of (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n))) ⟶
        Spec (.of (WeilRestriction R T (GeneralLinear.coordinateHopfAlgebra T m))),
      Comodule.grassmannianOrbitMap
          (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) W ≫
        (schemeIsoOfLinearEquiv k φ.symm).hom =
      p ≫ Comodule.grassmannianOrbitMap
        (WeilRestriction R T (GeneralLinear.coordinateHopfAlgebra T m)) W₀ := by
  let H := WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)
  let g : WithConv (H →ₐ[R] H) := toConv (.id R H)
  -- for the universal point `g` of `Res_{B/R} GLₙ`, the automorphism `φ⁻¹ g θ` is `T`-linear
  let f := ((θ.baseChange R H _ _).trans (Comodule.pointsAction (Fin n → B) g)).trans
    (φ.symm.baseChange R H _ _)
  have hf : f ∈ (Comodule.pointsAction (R := R) (H := WeilRestriction R T
      (GeneralLinear.coordinateHopfAlgebra T m)) (A := H) (Fin m → T)).range := by
    refine (mem_range_pointsAction_generalLinear_iff f).2 fun c x ↦ ?_
    -- isomorphisms that are linear along `σ` remain so after base change
    have h {M M' : Type u} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
        (ψ : M ≃ₗ[R] M') (s : Module.End R M) (s' : Module.End R M') (hs : ∀ t, ψ (s t) = s' (ψ t))
        (y) : ψ.baseChange R H _ _ (s.baseChange H y) =
          s'.baseChange H (ψ.baseChange R H _ _ y) := by
      have hs' : ψ.toLinearMap ∘ₗ s = s' ∘ₗ ψ.toLinearMap := LinearMap.ext hs
      simp only [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_baseChange,
        ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs']
    simp only [f, LinearEquiv.trans_apply]
    rw [h θ _ (Algebra.lsmul R R (Fin n → B) (σ c)) (hθ c),
      (mem_range_pointsAction_generalLinear_iff _).1 ⟨g, rfl⟩,
      h φ.symm _ (Algebra.lsmul R R (Fin m → T) c) fun t ↦ ?_]
    rw [Algebra.lsmul_coe, Algebra.lsmul_coe, LinearEquiv.symm_apply_eq, hφ,
      LinearEquiv.apply_symm_apply]
  obtain ⟨g', hg'⟩ := hf
  refine ⟨Spec.map (CommRingCat.ofHom (g'.ofConv : _ →+* H)), ?_⟩
  rw [Comodule.specMap_comp_grassmannianOrbitMap, Comodule.grassmannianOrbitMap_eq_toSchemeHom,
    toSchemeHom_comp_schemeIsoOfLinearEquiv_hom]
  refine congrArg toSchemeHom ((Comodule.grassmannianOrbitPoint_eq_iff W₀ _ _).2 fun t ht ↦ ?_).symm
  rw [ofConv_toConv, ← Comodule.pointsAction_toLinearMap, hg',
    LinearEquiv.toSubmodule_grassmannianCongr_apply]
  refine ⟨Comodule.endOfPoint (Fin n → B) g.ofConv (1 ⊗ₜ θ t),
    (Comodule.toSubmodule_grassmannianOrbitPoint_le_iff _ _ _).1 le_rfl _ (hW t ht), ?_⟩
  refine congrArg (φ.symm.baseChange R H _ _) ?_
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    ← Comodule.pointsAction_toLinearMap, LinearEquiv.coe_toLinearMap]

end RestrictScalars

end TauCeti.Algebra.WeilRestriction
