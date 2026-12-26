/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.Representation.GrassmannianOrbit.Closure
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.UnitGroup.GeneralLinear

/-!
# Orbits of `Res_{B/R} GLₙ` on the submodules of `Bⁿ`

Let `B` be a commutative algebra over a commutative ring `R` that is finitely generated and
projective as an `R`-module. The Weil restriction `Res_{B/R} GLₙ` acts on the `R`-module `Bⁿ`. Over
an `R`-algebra `T` this is the action of the matrices in `GLₙ(B ⊗[R] T)` on `(B ⊗[R] T)ⁿ`
(`TauCeti.Algebra.WeilRestriction.coordinatesEquiv_endOfPoint`). This file studies the closures of
the orbits of this action on the Grassmannian of rank-`k` quotients of the `R`-module `Bⁿ`. For
`B = R[X] ⧸ (Q)` with `Q` monic, the group is the group of jets of `GLₙ` along the divisor `Q = 0`,
and over a field its orbits on the submodules stable under `X` are Schubert cells of the affine
Grassmannian.

If `B' = B ⊗[R] R'`, then `Res_{B'/R'} GLₙ` is the base change of `Res_{B/R} GLₙ` to `R'`,
compatibly with the actions on `B'ⁿ` and `Bⁿ`. So the results on orbit closures and base change of
`TauCeti.Comodule.grassmannianOrbitClosure` apply to these groups. Moreover `Res_{B/R} GLₙ` is
integral over a domain `R`, even when `B` is not reduced, so its orbit closures are integral.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.standardComodule`: the action of `Res_{B/R} GLₙ` on `Bⁿ`, with
  the matrix formula `coordinatesEquiv_endOfPoint`.
* `TauCeti.Algebra.WeilRestriction.generalLinearBaseChange`: the morphism
  `Res_{B'/R'} GLₙ ⟶ Res_{B/R} GLₙ`, which is cartesian over `Spec R' ⟶ Spec R`
  (`isPullback_generalLinearBaseChange`) and compatible with the orbit morphisms
  (`grassmannianOrbitMap_comp_grassmannianSchemeHom`).
* `TauCeti.Algebra.WeilRestriction.isIntegral_grassmannianOrbitClosure`: over a domain the orbit
  closures are integral.
* `TauCeti.Algebra.WeilRestriction.schemeStableLocus_lsmul_le_ker`: the orbit closure of a
  submodule stable under `b : B` consists of submodules stable under `b`.
* `TauCeti.Algebra.WeilRestriction.isIso_grassmannianOrbitClosureToSpec_of_mem_iff`: the orbit
  closure of `c Bⁿ` is the base.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i and Chapter 7.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Module.Grassmannian WithConv
open TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section Action

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
  [Module.Projective R B] (n : ℕ)

/-- The action of `Res_{B/R} GLₙ` on the `R`-module `Bⁿ`: the Weil restriction of the standard
representation of `GLₙ` over `B`. -/
@[instance_reducible]
noncomputable def standardComodule :
    Comodule R (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) (Fin n → B) :=
  letI := GeneralLinear.standardComodule B n
  comodule R B (GeneralLinear.coordinateHopfAlgebra B n) (Fin n → B)

attribute [local instance] standardComodule

variable {R B n} {T : Type*} [CommRing T] [Algebra R T]

omit [Module.Finite R B] [Module.Projective R B] in
variable (R B n T) in
/-- The coordinates of a vector of `T ⊗[R] Bⁿ`: the isomorphism with `(B ⊗[R] T)ⁿ` sending `t ⊗ v`
to the vector with entries `v i ⊗ t`. -/
noncomputable def coordinatesEquiv : T ⊗[R] (Fin n → B) ≃ₗ[R] (Fin n → B ⊗[R] T) :=
  (TensorProduct.cancelBaseChangeLeft R B T (Fin n → B)).symm.trans
    ((TensorProduct.piScalarRight B (B ⊗[R] T) (B ⊗[R] T) (Fin n)).restrictScalars R)

omit [Module.Finite R B] [Module.Projective R B] in
/-- The coordinates of `t ⊗ v` are the `v i ⊗ t`. -/
@[simp]
theorem coordinatesEquiv_tmul (t : T) (v : Fin n → B) (i : Fin n) :
    coordinatesEquiv R B n T (t ⊗ₜ v) i = v i ⊗ₜ t := by
  simp [coordinatesEquiv, Algebra.smul_def]

/-- **The action of `Res_{B/R} GLₙ` on `Bⁿ`.** In coordinates, a point over `T` acts on `T ⊗[R] Bⁿ`
as the invertible matrix over `B ⊗[R] T` that it classifies. -/
theorem coordinatesEquiv_endOfPoint
    (g : WithConv (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[R] T))
    (x : T ⊗[R] (Fin n → B)) :
    coordinatesEquiv R B n T (Comodule.endOfPoint (Fin n → B) g.ofConv x) =
      (generalLinearPoints R B n T g : Matrix (Fin n) (Fin n) (B ⊗[R] T)).mulVec
        (coordinatesEquiv R B n T x) := by
  let := GeneralLinear.standardComodule B n
  obtain ⟨y, rfl⟩ := (TensorProduct.cancelBaseChangeLeft R B T (Fin n → B)).surjective x
  have h := cancelBaseChangeLeft_endOfPoint (M := Fin n → B) g.ofConv y
  have h' := LinearMap.congr_fun (GeneralLinear.piScalarRight_comp_endOfPoint B n
    (pointsMulEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) T g)) y
  have hg : GeneralLinear.pointToGeneralLinear n
      (pointsMulEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) T g) =
        generalLinearPoints R B n T g := by
    ext i j
    simp [GeneralLinear.pointToGeneralLinear_apply]
  rw [hg, pointsMulEquiv_apply, ofConv_toConv] at h'
  refine (congrArg (coordinatesEquiv R B n T) h.symm).trans ?_
  simp only [coordinatesEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.restrictScalars_apply]
  exact h'

end Action

section BaseChange

variable {R B R' B' : Type u} [CommRing R] [CommRing B] [CommRing R'] [CommRing B'] [Algebra R B]
  [Algebra R R'] [Algebra R' B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R R' B']
  [IsScalarTower R B B'] [Algebra.IsPushout R B R' B'] {n : ℕ}

variable (R B R' B' n) in
/-- If `B' = B ⊗[R] R'`, then `B'ⁿ` is the base change of `Bⁿ` to `R'`. -/
theorem isBaseChange_compLeft : IsBaseChange R'
    ((IsScalarTower.toAlgHom R B B').toLinearMap.compLeft (Fin n)) :=
  .finitePow (Fin n) (Algebra.IsPushout.symm ‹Algebra.IsPushout R B R' B'›).out

/-- The coordinates over `B` of a vector of `T ⊗[R'] B'ⁿ = T ⊗[R] Bⁿ` are its coordinates over `B'`,
under the identification `B' ⊗[R'] T = B ⊗[R] T`. -/
theorem coordinatesEquiv_cancelBaseChange {T : Type u} [CommRing T] [Algebra R' T] [Algebra R T]
    [IsScalarTower R R' T] (y : T ⊗[R'] (Fin n → B')) (i : Fin n) :
    coordinatesEquiv R B n T ((isBaseChange_compLeft R B R' B' n).cancelBaseChange T T y) i =
      Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T (coordinatesEquiv R' B' n T y i) := by
  induction y using (isBaseChange_compLeft R B R' B' n).tensorProduct_induction T with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul t v =>
    rw [IsBaseChange.cancelBaseChange_tmul, coordinatesEquiv_tmul, coordinatesEquiv_tmul,
      ← AlgEquiv.symm_apply_eq, Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul]
    -- `compLeft` applies the algebra map `B → B'` to every entry
    rfl

/-- The identification `GLₙ(B' ⊗[R'] T) = GLₙ(B ⊗[R] T)` is natural in the `R'`-algebra `T`. -/
private theorem map_cancelBaseChangeAlg_naturality {T T' : Type u} [CommRing T] [Algebra R' T]
    [Algebra R T] [IsScalarTower R R' T] [CommRing T'] [Algebra R' T'] [Algebra R T']
    [IsScalarTower R R' T'] (g : T →ₐ[R'] T') (γ : Matrix.GeneralLinearGroup (Fin n) (B' ⊗[R'] T)) :
    Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.lTensor (S := B) B (g.restrictScalars R) : B ⊗[R] T →+* B ⊗[R] T')
        (Matrix.GeneralLinearGroup.map
          (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T : _ →+* _) γ) =
      Matrix.GeneralLinearGroup.map (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T' : _ →+* _)
        (Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.lTensor (S := B') B' g : B' ⊗[R'] T →+* B' ⊗[R'] T') γ) := by
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe]
  rw [← AlgEquiv.symm_apply_eq, Algebra.IsPushout.cancelBaseChangeAlg_symm_lTensor B',
    AlgEquiv.symm_apply_apply]

variable [Module.Finite R B] [Module.Projective R B] [Module.Finite R' B'] [Module.Projective R' B']

variable (R B R' B' n) in
/-- The projection `Res_{B'/R'} GLₙ ⟶ Res_{B/R} GLₙ` for `B' = B ⊗[R] R'`. On points over an
`R'`-algebra `T` it is the identification `GLₙ(B' ⊗[R'] T) = GLₙ(B ⊗[R] T)`. -/
noncomputable def generalLinearBaseChange :
    Spec (.of (WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n))) ⟶
      Spec (.of (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n))) :=
  letI H' := WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)
  letI : Algebra R H' := ((algebraMap R' H').comp (algebraMap R R')).toAlgebra
  haveI : IsScalarTower R R' H' := .of_algebraMap_eq' rfl
  Spec.map <| CommRingCat.ofHom <| RingHomClass.toRingHom <| WithConv.ofConv <|
    (generalLinearPoints R B n H').symm <| Matrix.GeneralLinearGroup.map
      (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' H' : _ →+* _)
      (generalLinearPoints R' B' n H' (toConv (.id R' H')))

/-- On points over an `R'`-algebra `T`, `generalLinearBaseChange` is the identification
`GLₙ(B' ⊗[R'] T) = GLₙ(B ⊗[R] T)`. -/
theorem specMap_comp_generalLinearBaseChange {T : Type u} [CommRing T] [Algebra R' T]
    [Algebra R T] [IsScalarTower R R' T]
    (g : WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n) →ₐ[R'] T) :
    Spec.map (CommRingCat.ofHom (g : _ →+* T)) ≫ generalLinearBaseChange R B R' B' n =
      Spec.map (CommRingCat.ofHom (((generalLinearPoints R B n T).symm
        (Matrix.GeneralLinearGroup.map (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T : _ →+* _)
          (generalLinearPoints R' B' n T (toConv g)))).ofConv : _ →+* T)) := by
  let H' := WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)
  let : Algebra R H' := ((algebraMap R' H').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' H' := .of_algebraMap_eq' rfl
  let γ := generalLinearPoints R' B' n H' (toConv (.id R' H'))
  have key : toConv ((g.restrictScalars R).comp ((generalLinearPoints R B n H').symm
      (Matrix.GeneralLinearGroup.map
        (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' H' : _ →+* _) γ)).ofConv) =
      (generalLinearPoints R B n T).symm (Matrix.GeneralLinearGroup.map
        (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T : _ →+* _)
        (generalLinearPoints R' B' n T (toConv g))) := by
    have h := generalLinearPoints_naturality g (toConv (.id R' H'))
    rw [ofConv_toConv, AlgHom.comp_id] at h
    rw [MulEquiv.eq_symm_apply, generalLinearPoints_naturality, MulEquiv.apply_symm_apply, h,
      map_cancelBaseChangeAlg_naturality]
  rw [← key]
  -- `generalLinearBaseChange` is `Spec.map` of the ring homomorphism composed with `g` in `key`
  exact (Spec.map_comp _ _).symm

variable (R B R' B' n) in
/-- **`Res_{B/R} GLₙ` commutes with base change**: for `B' = B ⊗[R] R'` the group scheme
`Res_{B'/R'} GLₙ` is the base change of `Res_{B/R} GLₙ` to `R'`. -/
theorem isPullback_generalLinearBaseChange :
    IsPullback (generalLinearBaseChange R B R' B' n)
      (Spec.map (CommRingCat.ofHom (algebraMap R' _)))
      (Spec.map (CommRingCat.ofHom (algebraMap R _)))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  -- Both sides have the same points with values in `T`: the algebra homomorphisms to `T` over `R'`
  -- and over `R`, which are the matrices in `GLₙ(B' ⊗[R'] T) = GLₙ(B ⊗[R] T)`.
  refine Scheme.isPullback_of_forall_spec ?_ fun T a b hab ↦ ?_
  · let H' := WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)
    let : Algebra R H' := ((algebraMap R' H').comp (algebraMap R R')).toAlgebra
    have : IsScalarTower R R' H' := .of_algebraMap_eq' rfl
    refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (AlgHom.comp_algebraMap _)
  · obtain ⟨α, rfl⟩ := Spec.map_surjective a
    obtain ⟨β, rfl⟩ := Spec.map_surjective b
    let : Algebra R' T := β.hom.toAlgebra
    let : Algebra R T := (β.hom.comp (algebraMap R R')).toAlgebra
    have : IsScalarTower R R' T := .of_algebraMap_eq' rfl
    let α' : WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[R] T :=
      { α.hom with
        commutes' := fun r ↦ congrArg (fun φ ↦ φ.hom r)
          (Spec.map_injective ((Spec.map_comp _ _).trans (hab.trans (Spec.map_comp _ _).symm))) }
    let e := (generalLinearPoints R' B' n T).toEquiv.trans
      ((Matrix.GeneralLinearGroup.mapEquiv (n := Fin n)
        (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T).toRingEquiv).toEquiv.trans
          (generalLinearPoints R B n T).symm.toEquiv)
    have he (g) : Spec.map (CommRingCat.ofHom (g.ofConv : _ →+* T)) ≫
        generalLinearBaseChange R B R' B' n =
          Spec.map (CommRingCat.ofHom ((e g).ofConv : _ →+* T)) :=
      specMap_comp_generalLinearBaseChange g.ofConv
    refine ⟨Spec.map (CommRingCat.ofHom ((e.symm (toConv α')).ofConv : _ →+* T)), ⟨?_, ?_⟩, ?_⟩
    · rw [he, e.apply_symm_apply]
      -- the ring homomorphism underlying `α'` is `α`
      rfl
    · refine (Spec.map_comp _ _).symm.trans ?_
      exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (AlgHom.comp_algebraMap _)
    · rintro c ⟨h₁, h₂⟩
      obtain ⟨γ, rfl⟩ := Spec.map_surjective c
      let γ' : WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n) →ₐ[R'] T :=
        { γ.hom with
          commutes' := fun r ↦ congrArg (fun φ ↦ φ.hom r)
            (Spec.map_injective ((Spec.map_comp _ _).trans h₂)) }
      have h : e (toConv γ') = toConv α' := by
        apply WithConv.ofConv_injective
        refine AlgHom.ext fun x ↦ ?_
        exact congrArg (fun φ ↦ φ.hom x) (Spec.map_injective ((he (toConv γ')).symm.trans h₁))
      rw [← h, e.symm_apply_apply]
      -- the ring homomorphism underlying `γ'` is `γ`
      rfl

attribute [local instance] standardComodule

/-- **Orbit morphisms and base change.** Let `W ⊆ Bⁿ` and `W' ⊆ B'ⁿ` be points of the Grassmannians
of rank-`k` quotients such that the image of `W` in `B'ⁿ` is contained in `W'`. Then the orbit
morphism of `W'` lies over the orbit morphism of `W`. -/
theorem grassmannianOrbitMap_comp_grassmannianSchemeHom {k : ℕ} {W : G(k, Fin n → B; R)}
    {W' : G(k, Fin n → B'; R')}
    (hW : ∀ m ∈ W.toSubmodule, algebraMap B B' ∘ m ∈ W'.toSubmodule) :
    Comodule.grassmannianOrbitMap
        (WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)) W' ≫
        (isBaseChange_compLeft R B R' B' n).grassmannianSchemeHom k =
      generalLinearBaseChange R B R' B' n ≫ Comodule.grassmannianOrbitMap
        (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) W := by
  let H' := WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)
  let : Algebra R H' := ((algebraMap R' H').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' H' := .of_algebraMap_eq' rfl
  have h := specMap_comp_generalLinearBaseChange (R := R) (B := B) (.id R' H')
  rw [Comodule.grassmannianOrbitMap_eq_toSchemeHom,
    IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom,
    (isBaseChange_compLeft R B R' B' n).grassmannianEquiv_grassmannianOrbitPoint hW
      ((generalLinearPoints R B n H').symm (Matrix.GeneralLinearGroup.map
        (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' H' : _ →+* _)
          (generalLinearPoints R' B' n H' (toConv (.id R' H'))))) _ fun m ↦ ?_]
  · -- the universal point of `Res_{B'/R'} GLₙ` is the point classified by the identity
    refine (Comodule.specMap_comp_grassmannianOrbitMap W _).symm.trans ?_
    exact congrArg (· ≫ _) (h.symm.trans
      ((congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)))
  · -- in coordinates both points act through the same matrix
    apply (coordinatesEquiv R B n H').injective
    ext i
    rw [coordinatesEquiv_cancelBaseChange, coordinatesEquiv_endOfPoint, coordinatesEquiv_endOfPoint,
      MulEquiv.apply_symm_apply,
      ← (isBaseChange_compLeft R B R' B' n).cancelBaseChange_tmul H' (1 : H') m,
      funext (coordinatesEquiv_cancelBaseChange (R := R) (B := B) (1 ⊗ₜ _))]
    exact RingHom.map_mulVec
      (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' H' : B' ⊗[R'] H' →+* B ⊗[R] H') _ _ i

end BaseChange

section OrbitClosure

attribute [local instance] standardComodule

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
  [Module.Projective R B] {n k : ℕ}

/-- Over a domain `R`, the closures of the orbits of `Res_{B/R} GLₙ` on the submodules of `Bⁿ` are
integral schemes. The algebra `B` need not be reduced. -/
theorem isIntegral_grassmannianOrbitClosure [IsDomain R] (W : G(k, Fin n → B; R)) :
    IsIntegral (Comodule.grassmannianOrbitClosure
      (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) W) := by
  have : IsDomain (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) :=
    (isDomain_generalLinear_iff R B n).2 ‹_›
  infer_instance

/-- If `W` is stable under multiplication by `b : B`, then the orbit closure of `W` is contained in
the closed subscheme of submodules stable under `b`. -/
theorem schemeStableLocus_lsmul_le_ker (W : G(k, Fin n → B; R)) (b : B)
    (hW : ∀ m ∈ W.toSubmodule, b • m ∈ W.toSubmodule) :
    schemeStableLocus k (Algebra.lsmul R R (Fin n → B) b) ≤
      (Comodule.grassmannianOrbitClosureι
        (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) W).ker := by
  let _ := GeneralLinear.standardComodule B n
  rw [Comodule.ker_grassmannianOrbitClosureι]
  have h := Comodule.schemeStableLocus_le_ker_grassmannianOrbitMap W
    (lsmulHom R (GeneralLinear.coordinateHopfAlgebra B n) (Fin n → B) b)
  rw [lsmulHom_toLinearMap] at h
  exact h hW

/-- The orbit closure of a submodule of the form `c Bⁿ` with `c : B` is the base `Spec R`, since
such a submodule is stable under all matrices over `B`. -/
theorem isIso_grassmannianOrbitClosureToSpec_of_mem_iff (W : G(k, Fin n → B; R)) (c : B)
    (hW : ∀ m, m ∈ W.toSubmodule ↔ ∃ m', c • m' = m) :
    IsIso (Comodule.grassmannianOrbitClosureToSpec
      (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) W) := by
  let H := WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)
  refine Comodule.isIso_grassmannianOrbitClosureToSpec W fun m hm ↦ ?_
  obtain ⟨m, rfl⟩ := (hW m).1 hm
  let _ := GeneralLinear.standardComodule B n
  have h := LinearMap.congr_fun (Comodule.baseChange_comp_endOfPoint
    (lsmulHom R (GeneralLinear.coordinateHopfAlgebra B n) (Fin n → B) c) (AlgHom.id R H)) (1 ⊗ₜ m)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    lsmulHom_toLinearMap, Algebra.lsmul_coe] at h
  refine Set.mem_of_eq_of_mem h.symm ?_
  generalize Comodule.endOfPoint (Fin n → B) (AlgHom.id R H) (1 ⊗ₜ m) = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a x => exact Submodule.tmul_mem_baseChange_of_mem a ((hW _).2 ⟨x, rfl⟩)

end OrbitClosure

end TauCeti.Algebra.WeilRestriction
