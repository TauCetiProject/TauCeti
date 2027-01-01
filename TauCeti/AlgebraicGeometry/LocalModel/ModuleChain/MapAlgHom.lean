/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Hom
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Extension of scalars of homomorphisms along maps of algebras

Let `P` and `Q` be periodic systems of modules over an `O`-algebra `R`, for an EL datum
`(B, V, O_B, 𝓛)`. For a homomorphism `g : S → S'` of `R`-algebras, a homomorphism
`S ⊗ P → S ⊗ Q` of periodic systems over `S` extends to a homomorphism `S' ⊗ P → S' ⊗ Q` over `S'`.
So the homomorphisms, and the isomorphisms, between the extensions of scalars of `P` and `Q` form
functors of the `R`-algebra `S`. This file defines the restriction maps of these functors.

The extension of scalars to `R` itself does not change a periodic system. Hence an isomorphism
`S ⊗ P ≃ S ⊗ Q` has a value `P ≃ Q` at every `R`-point `S → R`.

## Main definitions

* `TauCeti.ELDatum.PeriodicSystem.baseChangeMap P g Λ`: the map `S ⊗ M_Λ → S' ⊗ M_Λ`,
  `s ⊗ m ↦ g s ⊗ m`.
* `TauCeti.ELDatum.PeriodicSystem.Hom.mapAlgHom g f`: the extension of scalars along `g` of a
  homomorphism `f : S ⊗ P → S ⊗ Q`.
* `TauCeti.ELDatum.PeriodicSystem.Iso.mapAlgHom g e`: the same for an isomorphism, and
  `TauCeti.ELDatum.PeriodicSystem.Iso.mapAlgHomMonoidHom P g`: for automorphisms, as a homomorphism
  of groups.
* `TauCeti.ELDatum.PeriodicSystem.Iso.ofPoint g e`: the value `P ≃ Q` of an isomorphism
  `e : S ⊗ P ≃ S ⊗ Q` at an `R`-point `g : S → R`.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.Iso.mapAlgHom_equiv_baseChangeMap`: the extension of scalars of
  `e` along `g` commutes with the maps `s ⊗ m ↦ g s ⊗ m`.
* `TauCeti.ELDatum.PeriodicSystem.Iso.ofPoint_baseChange`: the value at every `R`-point of the
  extension of scalars of `e : P ≃ Q` is `e`.
* `TauCeti.ELDatum.PeriodicSystem.Iso.baseChange_ofPoint`: the extension of scalars to `S'` of the
  value of `e` at `g : S → R` is the extension of scalars of `e` along `S → R → S'`.
* `TauCeti.ELDatum.PeriodicSystem.baseChangeTowerIso_equiv_baseChangeMap`: the identification
  `T ⊗ (S ⊗ P) ≃ T ⊗ P` is natural in the `S`-algebra `T`.
-/

public section

noncomputable section

open TensorProduct

universe u v v' v'' w w' w'' w'''

namespace TauCeti.ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]
  {S : Type v} [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S]
  {S' : Type v'} [CommRing S'] [Algebra O S'] [Algebra R S'] [IsScalarTower O R S']
  {S'' : Type v''} [CommRing S''] [Algebra O S''] [Algebra R S''] [IsScalarTower O R S'']

section Vectors

variable (P : PeriodicSystem.{u, w} D R)

/-- The map `S ⊗ M_Λ → S' ⊗ M_Λ`, `s ⊗ m ↦ g s ⊗ m`, between extensions of scalars of a periodic
system along `R → S` and `R → S'`, for a homomorphism `g : S → S'` of `R`-algebras. -/
def baseChangeMap (g : S →ₐ[R] S') (Λ : D.Lattice) :
    (P.baseChange S).obj Λ →ₛₗ[(g : S →+* S')] (P.baseChange S').obj Λ :=
  -- `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`), here and below
  (LinearMap.id : P.obj Λ →ₗ[R] P.obj Λ).baseChangeₛₗ g.commutes

theorem baseChangeMap_apply (g : S →ₐ[R] S') (Λ : D.Lattice) (x : S ⊗[R] P.obj Λ) :
    P.baseChangeMap g Λ x = g.toLinearMap.rTensor (P.obj Λ) x :=
  congrFun (LinearMap.coe_baseChangeₛₗ_id g) x

@[simp]
theorem baseChangeMap_tmul (g : S →ₐ[R] S') (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    P.baseChangeMap g Λ (s ⊗ₜ[R] m) = g s ⊗ₜ[R] m :=
  (P.baseChangeMap_apply g Λ _).trans (LinearMap.rTensor_tmul ..)

@[simp]
theorem baseChangeMap_toBaseChange (g : S →ₐ[R] S') (Λ : D.Lattice) (m : P.obj Λ) :
    P.baseChangeMap g Λ (P.toBaseChange S Λ m) = P.toBaseChange S' Λ m := by
  rw [toBaseChange_apply, toBaseChange_apply, baseChangeMap_tmul, _root_.map_one]

@[simp]
theorem baseChangeMap_id (Λ : D.Lattice) (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap (.id R S) Λ x = x :=
  -- The vector `x` lies in `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`), so the equations are
  -- composed, not rewritten.
  (P.baseChangeMap_apply (.id R S) Λ x).trans (LinearMap.rTensor_id_apply (P.obj Λ) S x)

@[simp]
theorem baseChangeMap_baseChangeMap (g : S →ₐ[R] S') (g' : S' →ₐ[R] S'') (Λ : D.Lattice)
    (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap g' Λ (P.baseChangeMap g Λ x) = P.baseChangeMap (g'.comp g) Λ x := by
  induction x using baseChange_induction with
  | smul s m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem baseChangeMap_map (g : S →ₐ[R] S') (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ')
    (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap g Λ' ((P.baseChange S).map b h x) =
      (P.baseChange S').map b h (P.baseChangeMap g Λ x) := by
  induction x using baseChange_induction with
  | smul s m => simp [← toBaseChange_map]
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem baseChangeMap_transition (g : S →ₐ[R] S') {Λ Λ' : D.Lattice} (h : Λ ≤ Λ')
    (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap g Λ' ((P.baseChange S).transition h x) =
      (P.baseChange S').transition h (P.baseChangeMap g Λ x) := by
  rw [transition_apply, transition_apply, baseChangeMap_map]

@[simp]
theorem baseChangeMap_periodicity (g : S →ₐ[R] S') (b : D.normalizer) (Λ : D.Lattice)
    (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap g (b • Λ) ((P.baseChange S).periodicity b Λ x) =
      (P.baseChange S').periodicity b Λ (P.baseChangeMap g Λ x) := by
  rw [periodicity_apply, periodicity_apply, baseChangeMap_map]

@[simp]
theorem baseChangeMap_action (g : S →ₐ[R] S') (Λ : D.Lattice) (a : D.order)
    (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap g Λ ((P.baseChange S).action Λ a x) =
      (P.baseChange S').action Λ a (P.baseChangeMap g Λ x) := by
  induction x using baseChange_induction with
  | smul s m => simp [← toBaseChange_action]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Under `R ⊗ M_Λ ≃ M_Λ`, the map `M_Λ → S ⊗ M_Λ` is the extension of scalars along `R → S`. -/
theorem toBaseChange_baseChangeSelfIso_equiv (Λ : D.Lattice) (x : (P.baseChange R).obj Λ) :
    P.toBaseChange S Λ (P.baseChangeSelfIso.equiv Λ x) =
      P.baseChangeMap (Algebra.ofId R S) Λ x := by
  obtain ⟨m, rfl⟩ : ∃ m, P.toBaseChange R Λ m = x :=
    ⟨_, (P.baseChangeSelfIso.equiv Λ).injective (P.baseChangeSelfIso_equiv_toBaseChange Λ _)⟩
  rw [baseChangeSelfIso_equiv_toBaseChange, baseChangeMap_toBaseChange]

end Vectors

section Hom

variable {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
  {T : PeriodicSystem.{u, w''} D R}

namespace Hom

/-- The extension of scalars along a homomorphism `g : S → S'` of `R`-algebras of a homomorphism
`f : S ⊗ P → S ⊗ Q`. -/
def mapAlgHom (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (P.baseChange S').Hom (Q.baseChange S') :=
  haveI : RingHomCompTriple (algebraMap R S) (g : S →+* S') (algebraMap R S') :=
    ⟨g.comp_algebraMap⟩
  liftBaseChange (fun Λ ↦ Q.baseChangeMap g Λ ∘ₛₗ (f.hom Λ).toLinearMap ∘ₛₗ P.toBaseChange S Λ)
    (fun Λ a m ↦ by simp) fun b Λ Λ' h m ↦ by simp

@[simp]
theorem mapAlgHom_hom_toBaseChange (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S))
    (Λ : D.Lattice) (m : P.obj Λ) :
    (f.mapAlgHom g).hom Λ (P.toBaseChange S' Λ m) =
      Q.baseChangeMap g Λ (f.hom Λ (P.toBaseChange S Λ m)) :=
  liftBaseChange_hom_toBaseChange ..

@[simp]
theorem mapAlgHom_hom_tmul (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S))
    (Λ : D.Lattice) (s : S') (m : P.obj Λ) :
    (f.mapAlgHom g).hom Λ (s ⊗ₜ[R] m) =
      s • Q.baseChangeMap g Λ (f.hom Λ (P.toBaseChange S Λ m)) :=
  liftBaseChange_hom_tmul ..

@[simp]
theorem mapAlgHom_hom_baseChangeMap (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S))
    (Λ : D.Lattice) (x : (P.baseChange S).obj Λ) :
    (f.mapAlgHom g).hom Λ (P.baseChangeMap g Λ x) = Q.baseChangeMap g Λ (f.hom Λ x) := by
  induction x using baseChange_induction with
  | smul s m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem mapAlgHom_algHomId (f : (P.baseChange S).Hom (Q.baseChange S)) :
    f.mapAlgHom (.id R S) = f :=
  baseChange_hom_ext fun Λ m ↦ by rw [mapAlgHom_hom_toBaseChange, baseChangeMap_id]

@[simp]
theorem mapAlgHom_mapAlgHom (g : S →ₐ[R] S') (g' : S' →ₐ[R] S'')
    (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (f.mapAlgHom g).mapAlgHom g' = f.mapAlgHom (g'.comp g) :=
  baseChange_hom_ext fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_id (g : S →ₐ[R] S') :
    (Hom.id (P.baseChange S)).mapAlgHom g = .id (P.baseChange S') :=
  baseChange_hom_ext fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_comp (g : S →ₐ[R] S') (f' : (Q.baseChange S).Hom (T.baseChange S))
    (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (f'.comp f).mapAlgHom g = (f'.mapAlgHom g).comp (f.mapAlgHom g) :=
  baseChange_hom_ext fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_one (g : S →ₐ[R] S') :
    (1 : (P.baseChange S).Hom (P.baseChange S)).mapAlgHom g = 1 := by
  rw [one_def, one_def, mapAlgHom_id]

@[simp]
theorem mapAlgHom_mul (g : S →ₐ[R] S') (f f' : (P.baseChange S).Hom (P.baseChange S)) :
    (f * f').mapAlgHom g = f.mapAlgHom g * f'.mapAlgHom g := by
  rw [mul_def, mul_def, mapAlgHom_comp]

@[simp]
theorem mapAlgHom_baseChange (g : S →ₐ[R] S') (f : P.Hom Q) :
    (f.baseChange S).mapAlgHom g = f.baseChange S' :=
  baseChange_hom_ext fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_zero (g : S →ₐ[R] S') :
    (0 : (P.baseChange S).Hom (Q.baseChange S)).mapAlgHom g = 0 :=
  baseChange_hom_ext fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_add (g : S →ₐ[R] S') (f f' : (P.baseChange S).Hom (Q.baseChange S)) :
    (f + f').mapAlgHom g = f.mapAlgHom g + f'.mapAlgHom g :=
  baseChange_hom_ext fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_neg (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (-f).mapAlgHom g = -f.mapAlgHom g :=
  baseChange_hom_ext fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_sub (g : S →ₐ[R] S') (f f' : (P.baseChange S).Hom (Q.baseChange S)) :
    (f - f').mapAlgHom g = f.mapAlgHom g - f'.mapAlgHom g :=
  baseChange_hom_ext fun Λ m ↦ by simp

/-- Extension of scalars of homomorphisms along `g` is semilinear over `g`. -/
@[simp]
theorem mapAlgHom_smul (g : S →ₐ[R] S') (s : S) (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (s • f).mapAlgHom g = g s • f.mapAlgHom g :=
  baseChange_hom_ext fun Λ m ↦ by simp

end Hom

namespace Iso

/-- The extension of scalars along a homomorphism `g : S → S'` of `R`-algebras of an isomorphism
`e : S ⊗ P ≃ S ⊗ Q`. -/
def mapAlgHom (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S)) :
    (P.baseChange S').Iso (Q.baseChange S') :=
  .ofHom (e.toHom.mapAlgHom g) (e.symm.toHom.mapAlgHom g)
    (by rw [← Hom.mapAlgHom_comp, toHom_symm_comp_toHom, Hom.mapAlgHom_id])
    (by rw [← Hom.mapAlgHom_comp, toHom_comp_toHom_symm, Hom.mapAlgHom_id])

@[simp]
theorem toHom_mapAlgHom (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S)) :
    (e.mapAlgHom g).toHom = e.toHom.mapAlgHom g :=
  toHom_ofHom ..

@[simp]
theorem mapAlgHom_equiv_baseChangeMap (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S))
    (Λ : D.Lattice) (x : (P.baseChange S).obj Λ) :
    (e.mapAlgHom g).equiv Λ (P.baseChangeMap g Λ x) = Q.baseChangeMap g Λ (e.equiv Λ x) := by
  rw [mapAlgHom, ofHom_equiv_apply, Hom.mapAlgHom_hom_baseChangeMap]
  simp

@[simp]
theorem mapAlgHom_equiv_toBaseChange (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S))
    (Λ : D.Lattice) (m : P.obj Λ) :
    (e.mapAlgHom g).equiv Λ (P.toBaseChange S' Λ m) =
      Q.baseChangeMap g Λ (e.equiv Λ (P.toBaseChange S Λ m)) := by
  rw [← mapAlgHom_equiv_baseChangeMap, baseChangeMap_toBaseChange]

@[simp]
theorem mapAlgHom_equiv_tmul (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S))
    (Λ : D.Lattice) (s : S') (m : P.obj Λ) :
    (e.mapAlgHom g).equiv Λ (s ⊗ₜ[R] m) =
      s • Q.baseChangeMap g Λ (e.equiv Λ (P.toBaseChange S Λ m)) := by
  rw [← smul_toBaseChange, map_smul, mapAlgHom_equiv_toBaseChange]

@[simp]
theorem mapAlgHom_equiv_symm_baseChangeMap (g : S →ₐ[R] S')
    (e : (P.baseChange S).Iso (Q.baseChange S)) (Λ : D.Lattice) (x : (Q.baseChange S).obj Λ) :
    ((e.mapAlgHom g).equiv Λ).symm (Q.baseChangeMap g Λ x) =
      P.baseChangeMap g Λ ((e.equiv Λ).symm x) :=
  ((e.mapAlgHom g).equiv Λ).injective <| by simp

@[simp]
theorem mapAlgHom_equiv_symm_toBaseChange (g : S →ₐ[R] S')
    (e : (P.baseChange S).Iso (Q.baseChange S)) (Λ : D.Lattice) (m : Q.obj Λ) :
    ((e.mapAlgHom g).equiv Λ).symm (Q.toBaseChange S' Λ m) =
      P.baseChangeMap g Λ ((e.equiv Λ).symm (Q.toBaseChange S Λ m)) := by
  rw [← mapAlgHom_equiv_symm_baseChangeMap, baseChangeMap_toBaseChange]

@[simp]
theorem mapAlgHom_equiv_symm_tmul (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S))
    (Λ : D.Lattice) (s : S') (m : Q.obj Λ) :
    ((e.mapAlgHom g).equiv Λ).symm (s ⊗ₜ[R] m) =
      s • P.baseChangeMap g Λ ((e.equiv Λ).symm (Q.toBaseChange S Λ m)) := by
  rw [← smul_toBaseChange, map_smul, mapAlgHom_equiv_symm_toBaseChange]

@[simp]
theorem mapAlgHom_algHomId (e : (P.baseChange S).Iso (Q.baseChange S)) :
    e.mapAlgHom (.id R S) = e :=
  toHom_injective <| by rw [toHom_mapAlgHom, Hom.mapAlgHom_algHomId]

@[simp]
theorem mapAlgHom_mapAlgHom (g : S →ₐ[R] S') (g' : S' →ₐ[R] S'')
    (e : (P.baseChange S).Iso (Q.baseChange S)) :
    (e.mapAlgHom g).mapAlgHom g' = e.mapAlgHom (g'.comp g) :=
  toHom_injective <| by simp only [toHom_mapAlgHom, Hom.mapAlgHom_mapAlgHom]

@[simp]
theorem mapAlgHom_refl (g : S →ₐ[R] S') :
    (refl (P.baseChange S)).mapAlgHom g = refl (P.baseChange S') :=
  toHom_injective <| by simp

@[simp]
theorem mapAlgHom_symm (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S)) :
    e.symm.mapAlgHom g = (e.mapAlgHom g).symm :=
  -- `e.mapAlgHom g` is defined by `ofHom` from the extensions of scalars of `e` and `e.symm`
  toHom_injective <| (toHom_mapAlgHom ..).trans (toHom_symm_ofHom ..).symm

@[simp]
theorem mapAlgHom_trans (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S))
    (e' : (Q.baseChange S).Iso (T.baseChange S)) :
    (e.trans e').mapAlgHom g = (e.mapAlgHom g).trans (e'.mapAlgHom g) :=
  toHom_injective <| by simp

@[simp]
theorem mapAlgHom_one (g : S →ₐ[R] S') :
    (1 : (P.baseChange S).Iso (P.baseChange S)).mapAlgHom g = 1 := by
  rw [one_def, one_def, mapAlgHom_refl]

@[simp]
theorem mapAlgHom_mul (g : S →ₐ[R] S') (e e' : (P.baseChange S).Iso (P.baseChange S)) :
    (e * e').mapAlgHom g = e.mapAlgHom g * e'.mapAlgHom g := by
  rw [mul_def, mul_def, mapAlgHom_trans]

@[simp]
theorem mapAlgHom_inv (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (P.baseChange S)) :
    e⁻¹.mapAlgHom g = (e.mapAlgHom g)⁻¹ := by
  rw [inv_def, inv_def, mapAlgHom_symm]

@[simp]
theorem mapAlgHom_baseChange (g : S →ₐ[R] S') (e : P.Iso Q) :
    (e.baseChange S).mapAlgHom g = e.baseChange S' :=
  toHom_injective <| by simp

variable (P) in
/-- Extension of scalars along `g : S → S'`, as a homomorphism between the groups of automorphisms
of `S ⊗ P` and of `S' ⊗ P`. -/
def mapAlgHomMonoidHom (g : S →ₐ[R] S') :
    (P.baseChange S).Iso (P.baseChange S) →* (P.baseChange S').Iso (P.baseChange S') where
  toFun := mapAlgHom g
  map_one' := mapAlgHom_one g
  map_mul' := mapAlgHom_mul g

@[simp]
theorem mapAlgHomMonoidHom_apply (g : S →ₐ[R] S')
    (e : (P.baseChange S).Iso (P.baseChange S)) : mapAlgHomMonoidHom P g e = e.mapAlgHom g :=
  (rfl)

/-- The isomorphism `P ≃ Q` which is the value of an isomorphism `e : S ⊗ P ≃ S ⊗ Q` at an
`R`-point `g : S → R` of the `R`-algebra `S`. -/
def ofPoint (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S)) : P.Iso Q :=
  P.baseChangeSelfIso.symm.trans ((e.mapAlgHom g).trans Q.baseChangeSelfIso)

@[simp]
theorem ofPoint_equiv_apply (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S))
    (Λ : D.Lattice) (m : P.obj Λ) : (ofPoint g e).equiv Λ m =
      Q.baseChangeSelfIso.equiv Λ (Q.baseChangeMap g Λ (e.equiv Λ (P.toBaseChange S Λ m))) := by
  rw [← mapAlgHom_equiv_toBaseChange]
  simp [ofPoint]

/-- The value at an `R`-point `g` of the extension of scalars of `e : P ≃ Q` is `e`. -/
@[simp]
theorem ofPoint_baseChange (g : S →ₐ[R] R) (e : P.Iso Q) : ofPoint g (e.baseChange S) = e := by
  ext Λ m
  rw [ofPoint_equiv_apply, baseChange_equiv_toBaseChange, baseChangeMap_toBaseChange,
    baseChangeSelfIso_equiv_toBaseChange]

/-- The extension of scalars to `S'` of the value of `e` at an `R`-point `g : S → R` is the
extension of scalars of `e` along the composite `S → R → S'`. -/
@[simp]
theorem baseChange_ofPoint (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S)) :
    (ofPoint g e).baseChange S' = e.mapAlgHom ((Algebra.ofId R S').comp g) :=
  Iso.ext_baseChange fun Λ m ↦ by
    -- both sides are images of `e (1 ⊗ m)`, along `S → R` and `R → S'` and along the composite
    simpa [toBaseChange_baseChangeSelfIso_equiv] using
      Q.baseChangeMap_baseChangeMap g (Algebra.ofId R S') Λ (e.equiv Λ (P.toBaseChange S Λ m))

/-- The value at an `R`-point `g'` of the extension of scalars of `e` along `g` is the value of `e`
at the composite `S → S' → R`. -/
@[simp]
theorem ofPoint_mapAlgHom (g : S →ₐ[R] S') (g' : S' →ₐ[R] R)
    (e : (P.baseChange S).Iso (Q.baseChange S)) :
    ofPoint g' (e.mapAlgHom g) = ofPoint (g'.comp g) e := by
  simp [ofPoint]

@[simp]
theorem ofPoint_refl (g : S →ₐ[R] R) : ofPoint g (refl (P.baseChange S)) = refl P := by
  simp [ofPoint]

@[simp]
theorem ofPoint_symm (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S)) :
    ofPoint g e.symm = (ofPoint g e).symm := by
  simp [ofPoint]

@[simp]
theorem ofPoint_equiv_symm_apply (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S))
    (Λ : D.Lattice) (m : Q.obj Λ) : ((ofPoint g e).equiv Λ).symm m =
      P.baseChangeSelfIso.equiv Λ
        (P.baseChangeMap g Λ ((e.equiv Λ).symm (Q.toBaseChange S Λ m))) := by
  simpa using ofPoint_equiv_apply g e.symm Λ m

@[simp]
theorem ofPoint_trans (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S))
    (e' : (Q.baseChange S).Iso (T.baseChange S)) :
    ofPoint g (e.trans e') = (ofPoint g e).trans (ofPoint g e') := by
  simp [ofPoint]

@[simp]
theorem ofPoint_one (g : S →ₐ[R] R) :
    ofPoint g (1 : (P.baseChange S).Iso (P.baseChange S)) = 1 := by
  rw [one_def, one_def, ofPoint_refl]

@[simp]
theorem ofPoint_mul (g : S →ₐ[R] R) (e e' : (P.baseChange S).Iso (P.baseChange S)) :
    ofPoint g (e * e') = ofPoint g e * ofPoint g e' := by
  rw [mul_def, mul_def, ofPoint_trans]

@[simp]
theorem ofPoint_inv (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (P.baseChange S)) :
    ofPoint g e⁻¹ = (ofPoint g e)⁻¹ := by
  rw [inv_def, inv_def, ofPoint_symm]

end Iso

end Hom

section Tower

variable {T : Type v''} [CommRing T] [Algebra O T] [Algebra R T] [IsScalarTower O R T]
  [Algebra S T] [IsScalarTower O S T] [IsScalarTower R S T]
  {T' : Type w'''} [CommRing T'] [Algebra O T'] [Algebra R T'] [IsScalarTower O R T']
  [Algebra S T'] [IsScalarTower O S T'] [IsScalarTower R S T']
  {P : PeriodicSystem.{u, w} D R}

/-- Under `T ⊗ (S ⊗ P) ≃ T ⊗ P`, the map `S ⊗ M_Λ → T ⊗ (S ⊗ M_Λ)` is the extension of scalars along
`S → T`. -/
@[simp]
theorem baseChangeTowerIso_equiv_toBaseChange (Λ : D.Lattice) (x : (P.baseChange S).obj Λ) :
    (P.baseChangeTowerIso S T).equiv Λ ((P.baseChange S).toBaseChange T Λ x) =
      P.baseChangeMap (IsScalarTower.toAlgHom R S T) Λ x := by
  rw [toBaseChange_apply]
  -- the component of the isomorphism is `Representation.baseChangeTowerEquiv` by definition
  exact (Representation.baseChangeTowerEquiv_apply (P.rep Λ) _).trans <|
    (AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor 1 x).trans <|
      (one_smul T _).trans (P.baseChangeMap_apply _ Λ x).symm

/-- The inverse of `T ⊗ (S ⊗ P) ≃ T ⊗ P` is `1 ⊗ m ↦ 1 ⊗ (1 ⊗ m)`. -/
@[simp]
theorem baseChangeTowerIso_equiv_symm_toBaseChange (Λ : D.Lattice) (m : P.obj Λ) :
    ((P.baseChangeTowerIso S T).equiv Λ).symm (P.toBaseChange T Λ m) =
      (P.baseChange S).toBaseChange T Λ (P.toBaseChange S Λ m) :=
  ((P.baseChangeTowerIso S T).equiv Λ).injective <| by simp

/-- The identification `T ⊗ (S ⊗ P) ≃ T ⊗ P` is natural in the `S`-algebra `T`. -/
@[simp]
theorem baseChangeTowerIso_equiv_baseChangeMap (g : T →ₐ[S] T') (Λ : D.Lattice)
    (x : ((P.baseChange S).baseChange T).obj Λ) :
    (P.baseChangeTowerIso S T').equiv Λ ((P.baseChange S).baseChangeMap g Λ x) =
      P.baseChangeMap (g.restrictScalars R) Λ ((P.baseChangeTowerIso S T).equiv Λ x) := by
  have hcancel : AlgebraTensorModule.cancelBaseChange R S T' T' (P.obj Λ)
      (g.toLinearMap.rTensor (S ⊗[R] P.obj Λ) x) =
        (g.restrictScalars R).toLinearMap.rTensor (P.obj Λ)
          (AlgebraTensorModule.cancelBaseChange R S T T (P.obj Λ) x) := by
    rw [AlgHom.toLinearMap_restrictScalars]
    exact AlgebraTensorModule.cancelBaseChange_rTensor T T' g.toLinearMap x
  -- the components of the isomorphisms are `Representation.baseChangeTowerEquiv` by definition
  exact (congrArg _ ((P.baseChange S).baseChangeMap_apply g Λ x)).trans <|
    (Representation.baseChangeTowerEquiv_apply (P.rep Λ) _).trans <|
      hcancel.trans <|
        (congrArg _ (Representation.baseChangeTowerEquiv_apply (P.rep Λ) x).symm).trans
          (P.baseChangeMap_apply (g.restrictScalars R) Λ _).symm

/-- The identification of the automorphisms of `T ⊗ (S ⊗ P)` and of `T ⊗ P` is natural in the
`S`-algebra `T`. -/
theorem Iso.mapAlgHom_autCongr_baseChangeTowerIso_symm (g : T →ₐ[S] T')
    (e : (P.baseChange T).Iso (P.baseChange T)) :
    ((P.baseChangeTowerIso S T).symm.autCongr e).mapAlgHom g =
      (P.baseChangeTowerIso S T').symm.autCongr (e.mapAlgHom (g.restrictScalars R)) := by
  refine Iso.ext_baseChange fun Λ m ↦
    EquivLike.injective ((P.baseChangeTowerIso S T').equiv Λ) ?_
  have h := baseChangeTowerIso_equiv_baseChangeMap g Λ ((P.baseChange S).toBaseChange T Λ m)
  rw [baseChangeMap_toBaseChange] at h
  -- Let `y` be the image of `1 ⊗ m` in `T ⊗ M_Λ`. By `h` and the naturality of the tower
  -- isomorphism the goal is that the extension of scalars of `e` along `g` maps the image of `y` in
  -- `T' ⊗ M_Λ` to the image of `e y`.
  simpa [h] using
    (mapAlgHom_equiv_baseChangeMap (g.restrictScalars R) e Λ
      ((P.baseChangeTowerIso S T).equiv Λ ((P.baseChange S).toBaseChange T Λ m))).symm

end Tower

end TauCeti.ELDatum.PeriodicSystem
