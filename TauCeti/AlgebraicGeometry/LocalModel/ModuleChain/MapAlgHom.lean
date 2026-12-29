/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Hom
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

* `TauCeti.ELDatum.PeriodicSystem.toBaseChange P S Λ`: the map `M_Λ → S ⊗ M_Λ`, `m ↦ 1 ⊗ m`.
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
* `TauCeti.ELDatum.PeriodicSystem.Iso.ofPoint_baseChange` and
  `TauCeti.ELDatum.PeriodicSystem.Iso.baseChange_ofPoint`: the values at `R`-points and the
  extensions of scalars determine each other.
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
    (P.baseChange S).obj Λ →ₛₗ[(g : S →+* S')] (P.baseChange S').obj Λ where
  toFun := g.toLinearMap.rTensor (P.obj Λ)
  map_add' := map_add (g.toLinearMap.rTensor (P.obj Λ))
  -- `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`)
  map_smul' := g.rTensor_toLinearMap_apply_smul

theorem baseChangeMap_apply (g : S →ₐ[R] S') (Λ : D.Lattice) (x : S ⊗[R] P.obj Λ) :
    P.baseChangeMap g Λ x = g.toLinearMap.rTensor (P.obj Λ) x :=
  (rfl)

@[simp]
theorem baseChangeMap_tmul (g : S →ₐ[R] S') (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    P.baseChangeMap g Λ (s ⊗ₜ[R] m) = g s ⊗ₜ[R] m :=
  LinearMap.rTensor_tmul ..

@[simp]
theorem baseChangeMap_id (Λ : D.Lattice) (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap (.id R S) Λ x = x :=
  LinearMap.rTensor_id_apply (P.obj Λ) S x

@[simp]
theorem baseChangeMap_baseChangeMap (g : S →ₐ[R] S') (g' : S' →ₐ[R] S'') (Λ : D.Lattice)
    (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap g' Λ (P.baseChangeMap g Λ x) = P.baseChangeMap (g'.comp g) Λ x :=
  (LinearMap.rTensor_comp_apply (P.obj Λ) g'.toLinearMap g.toLinearMap x).symm

theorem baseChangeMap_map (g : S →ₐ[R] S') (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ')
    (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap g Λ' ((P.baseChange S).map b h x) =
      (P.baseChange S').map b h (P.baseChangeMap g Λ x) :=
  -- the structure maps of the extensions of scalars are extensions of scalars (`baseChange_map`)
  LinearMap.rTensor_baseChange g x (P.map b h)

@[simp]
theorem baseChangeMap_action (g : S →ₐ[R] S') (Λ : D.Lattice) (a : D.order)
    (x : (P.baseChange S).obj Λ) :
    P.baseChangeMap g Λ ((P.baseChange S).action Λ a x) =
      (P.baseChange S').action Λ a (P.baseChangeMap g Λ x) := by
  rw [baseChange_action, baseChange_action]
  exact LinearMap.rTensor_baseChange g x (P.action Λ a)

variable (S) in
/-- The map `M_Λ → S ⊗ M_Λ`, `m ↦ 1 ⊗ m`, into the extension of scalars of a periodic system. -/
def toBaseChange (Λ : D.Lattice) : P.obj Λ →ₛₗ[algebraMap R S] (P.baseChange S).obj Λ where
  toFun m := 1 ⊗ₜ[R] m
  map_add' := tmul_add 1
  map_smul' r m := (tmul_smul r 1 m).trans (algebraMap_smul S r _).symm

theorem toBaseChange_apply (Λ : D.Lattice) (m : P.obj Λ) :
    P.toBaseChange S Λ m = 1 ⊗ₜ[R] m :=
  (rfl)

@[simp]
theorem toBaseChange_action (Λ : D.Lattice) (a : D.order) (m : P.obj Λ) :
    P.toBaseChange S Λ (P.action Λ a m) = (P.baseChange S).action Λ a (P.toBaseChange S Λ m) :=
  (P.baseChange_action_tmul S Λ a 1 m).symm

theorem toBaseChange_map (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (m : P.obj Λ) :
    P.toBaseChange S Λ' (P.map b h m) = (P.baseChange S).map b h (P.toBaseChange S Λ m) :=
  -- the structure map is `(P.map b h).baseChange S` by `baseChange_map`
  (LinearMap.baseChange_tmul ..).symm

@[simp]
theorem baseChangeMap_toBaseChange (g : S →ₐ[R] S') (Λ : D.Lattice) (m : P.obj Λ) :
    P.baseChangeMap g Λ (P.toBaseChange S Λ m) = P.toBaseChange S' Λ m :=
  (P.baseChangeMap_tmul g Λ 1 m).trans (congrArg (· ⊗ₜ[R] m) (_root_.map_one g))

variable (S) in
theorem smul_toBaseChange (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    s • P.toBaseChange S Λ m = s ⊗ₜ[R] m :=
  (smul_tmul' s 1 m).trans (congrArg (· ⊗ₜ[R] m) (mul_one s))

variable {P} in
/-- The module `S ⊗ M_Λ` is generated by the vectors `1 ⊗ m`. -/
@[elab_as_elim]
theorem baseChange_induction {Λ : D.Lattice} {motive : (P.baseChange S).obj Λ → Prop}
    (smul : ∀ (s : S) (m : P.obj Λ), motive (s • P.toBaseChange S Λ m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : (P.baseChange S).obj Λ) : motive x :=
  TensorProduct.inductionOn (motive := motive) x
    (fun s m ↦ P.smul_toBaseChange S Λ s m ▸ smul s m) add

theorem baseChangeSelfIso_equiv_toBaseChange (Λ : D.Lattice) (m : P.obj Λ) :
    P.baseChangeSelfIso.equiv Λ (P.toBaseChange R Λ m) = m :=
  (P.baseChangeSelfIso_equiv_tmul Λ 1 m).trans (one_smul R m)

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

/-- A homomorphism out of `S ⊗ P` is determined by its values on the vectors `1 ⊗ m`. -/
theorem ext_toBaseChange {T : PeriodicSystem.{v, w''} D S} {f g : (P.baseChange S).Hom T}
    (h : ∀ Λ (m : P.obj Λ), f.hom Λ (P.toBaseChange S Λ m) = g.hom Λ (P.toBaseChange S Λ m)) :
    f = g :=
  baseChange_hom_ext h

@[simp]
theorem baseChange_hom_toBaseChange (f : P.Hom Q) (Λ : D.Lattice) (m : P.obj Λ) :
    (f.baseChange S).hom Λ (P.toBaseChange S Λ m) = Q.toBaseChange S Λ (f.hom Λ m) :=
  f.baseChange_hom_tmul S Λ 1 m

@[simp]
theorem liftBaseChange_hom_toBaseChange {T : PeriodicSystem.{v, w''} D S}
    (g : ∀ Λ, P.obj Λ →ₛₗ[algebraMap R S] T.obj Λ)
    (g_action : ∀ Λ (a : D.order) (m : P.obj Λ), g Λ (P.action Λ a m) = T.action Λ a (g Λ m))
    (g_map : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (m : P.obj Λ),
      g Λ' (P.map b h m) = T.map b h (g Λ m)) (Λ : D.Lattice) (m : P.obj Λ) :
    (liftBaseChange g g_action g_map).hom Λ (P.toBaseChange S Λ m) = g Λ m :=
  (liftBaseChange_hom_tmul g g_action g_map Λ 1 m).trans (one_smul S _)

/-- The extension of scalars along a homomorphism `g : S → S'` of `R`-algebras of a homomorphism
`f : S ⊗ P → S ⊗ Q`. -/
def mapAlgHom (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (P.baseChange S').Hom (Q.baseChange S') :=
  haveI : RingHomCompTriple (algebraMap R S) (g : S →+* S') (algebraMap R S') :=
    ⟨g.comp_algebraMap⟩
  liftBaseChange (fun Λ ↦ Q.baseChangeMap g Λ ∘ₛₗ (f.hom Λ).toLinearMap ∘ₛₗ P.toBaseChange S Λ)
    (fun Λ a m ↦ by simp) fun b Λ Λ' h m ↦ by
      simp only [LinearMap.comp_apply, toBaseChange_map, baseChangeMap_map,
        Representation.IntertwiningMap.coe_toLinearMap, hom_map]

@[simp]
theorem mapAlgHom_hom_toBaseChange (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S))
    (Λ : D.Lattice) (m : P.obj Λ) :
    (f.mapAlgHom g).hom Λ (P.toBaseChange S' Λ m) =
      Q.baseChangeMap g Λ (f.hom Λ (P.toBaseChange S Λ m)) :=
  liftBaseChange_hom_toBaseChange ..

@[simp]
theorem mapAlgHom_hom_baseChangeMap (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S))
    (Λ : D.Lattice) (x : (P.baseChange S).obj Λ) :
    (f.mapAlgHom g).hom Λ (P.baseChangeMap g Λ x) = Q.baseChangeMap g Λ (f.hom Λ x) := by
  induction x using baseChange_induction with
  | smul s m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem mapAlgHom_id (f : (P.baseChange S).Hom (Q.baseChange S)) : f.mapAlgHom (.id R S) = f :=
  ext_toBaseChange fun Λ m ↦ by rw [mapAlgHom_hom_toBaseChange, baseChangeMap_id]

theorem mapAlgHom_mapAlgHom (g : S →ₐ[R] S') (g' : S' →ₐ[R] S'')
    (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (f.mapAlgHom g).mapAlgHom g' = f.mapAlgHom (g'.comp g) :=
  ext_toBaseChange fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_hom_id (g : S →ₐ[R] S') :
    (Hom.id (P.baseChange S)).mapAlgHom g = .id (P.baseChange S') :=
  ext_toBaseChange fun Λ m ↦ by simp

theorem mapAlgHom_comp (g : S →ₐ[R] S') (f' : (Q.baseChange S).Hom (T.baseChange S))
    (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (f'.comp f).mapAlgHom g = (f'.mapAlgHom g).comp (f.mapAlgHom g) :=
  ext_toBaseChange fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_baseChange (g : S →ₐ[R] S') (f : P.Hom Q) :
    (f.baseChange S).mapAlgHom g = f.baseChange S' :=
  ext_toBaseChange fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_zero (g : S →ₐ[R] S') :
    (0 : (P.baseChange S).Hom (Q.baseChange S)).mapAlgHom g = 0 :=
  ext_toBaseChange fun Λ m ↦ by simp

theorem mapAlgHom_add (g : S →ₐ[R] S') (f f' : (P.baseChange S).Hom (Q.baseChange S)) :
    (f + f').mapAlgHom g = f.mapAlgHom g + f'.mapAlgHom g :=
  ext_toBaseChange fun Λ m ↦ by simp

@[simp]
theorem mapAlgHom_neg (g : S →ₐ[R] S') (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (-f).mapAlgHom g = -f.mapAlgHom g :=
  ext_toBaseChange fun Λ m ↦ by simp

theorem mapAlgHom_sub (g : S →ₐ[R] S') (f f' : (P.baseChange S).Hom (Q.baseChange S)) :
    (f - f').mapAlgHom g = f.mapAlgHom g - f'.mapAlgHom g :=
  ext_toBaseChange fun Λ m ↦ by simp

/-- Extension of scalars of homomorphisms along `g` is semilinear over `g`. -/
@[simp]
theorem mapAlgHom_smul (g : S →ₐ[R] S') (s : S) (f : (P.baseChange S).Hom (Q.baseChange S)) :
    (s • f).mapAlgHom g = g s • f.mapAlgHom g :=
  ext_toBaseChange fun Λ m ↦ by simp

end Hom

namespace Iso

/-- The isomorphism of periodic systems given by two homomorphisms which are inverse to each
other. -/
def ofHom (f : P.Hom Q) (f' : Q.Hom P) (h : f'.comp f = .id P) (h' : f.comp f' = .id Q) :
    P.Iso Q :=
  .ofBijective f fun Λ ↦ Function.bijective_iff_has_inverse.2
    ⟨f'.hom Λ, fun m ↦ by simpa using congr(($h).hom Λ m),
      fun m ↦ by simpa using congr(($h').hom Λ m)⟩

@[simp]
theorem ofHom_equiv_apply (f : P.Hom Q) (f' : Q.Hom P) (h : f'.comp f = .id P)
    (h' : f.comp f' = .id Q) (Λ : D.Lattice) (m : P.obj Λ) :
    (ofHom f f' h h').equiv Λ m = f.hom Λ m :=
  ofBijective_equiv_apply ..

@[simp]
theorem toHom_ofHom (f : P.Hom Q) (f' : Q.Hom P) (h : f'.comp f = .id P) (h' : f.comp f' = .id Q) :
    (ofHom f f' h h').toHom = f :=
  toHom_ofBijective _ _

@[simp]
theorem toHom_symm_ofHom (f : P.Hom Q) (f' : Q.Hom P) (h : f'.comp f = .id P)
    (h' : f.comp f' = .id Q) : (ofHom f f' h h').symm.toHom = f' := by
  ext Λ m
  refine ((ofHom f f' h h').equiv Λ).injective ?_
  simpa using congr(($h').hom Λ m).symm

@[simp]
theorem equiv_toBaseChange_baseChange (e : P.Iso Q) (Λ : D.Lattice) (m : P.obj Λ) :
    (e.baseChange S).equiv Λ (P.toBaseChange S Λ m) = Q.toBaseChange S Λ (e.equiv Λ m) :=
  e.baseChange_equiv_tmul S Λ 1 m

@[simp]
theorem baseChange_refl : (refl P).baseChange S = refl (P.baseChange S) :=
  toHom_injective <| Hom.ext_toBaseChange fun Λ m ↦ by simp

theorem baseChange_trans (e : P.Iso Q) (e' : Q.Iso T) :
    (e.trans e').baseChange S = (e.baseChange S).trans (e'.baseChange S) :=
  toHom_injective <| Hom.ext_toBaseChange fun Λ m ↦ by simp

@[simp]
theorem baseChange_symm (e : P.Iso Q) : e.symm.baseChange S = (e.baseChange S).symm := by
  rw [← refl_trans (e.symm.baseChange S), ← symm_trans_self (e.baseChange S), trans_assoc,
    ← baseChange_trans, self_trans_symm, baseChange_refl, trans_refl]

/-- The extension of scalars along a homomorphism `g : S → S'` of `R`-algebras of an isomorphism
`e : S ⊗ P ≃ S ⊗ Q`. -/
def mapAlgHom (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S)) :
    (P.baseChange S').Iso (Q.baseChange S') :=
  .ofHom (e.toHom.mapAlgHom g) (e.symm.toHom.mapAlgHom g)
    (by rw [← Hom.mapAlgHom_comp, toHom_symm_comp_toHom, Hom.mapAlgHom_hom_id])
    (by rw [← Hom.mapAlgHom_comp, toHom_comp_toHom_symm, Hom.mapAlgHom_hom_id])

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

theorem mapAlgHom_id (e : (P.baseChange S).Iso (Q.baseChange S)) : e.mapAlgHom (.id R S) = e :=
  toHom_injective <| by rw [toHom_mapAlgHom, Hom.mapAlgHom_id]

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
  toHom_injective <| (toHom_mapAlgHom ..).trans (toHom_symm_ofHom ..).symm

theorem mapAlgHom_trans (g : S →ₐ[R] S') (e : (P.baseChange S).Iso (Q.baseChange S))
    (e' : (Q.baseChange S).Iso (T.baseChange S)) :
    (e.trans e').mapAlgHom g = (e.mapAlgHom g).trans (e'.mapAlgHom g) :=
  toHom_injective <| by simp [Hom.mapAlgHom_comp]

@[simp]
theorem mapAlgHom_baseChange (g : S →ₐ[R] S') (e : P.Iso Q) :
    (e.baseChange S).mapAlgHom g = e.baseChange S' :=
  toHom_injective <| by simp

variable (P) in
/-- Extension of scalars along `g : S → S'`, as a homomorphism between the groups of automorphisms
of `S ⊗ P` and of `S' ⊗ P`. -/
@[expose, simps]
def mapAlgHomMonoidHom (g : S →ₐ[R] S') :
    (P.baseChange S).Iso (P.baseChange S) →* (P.baseChange S').Iso (P.baseChange S') where
  toFun := mapAlgHom g
  map_one' := mapAlgHom_refl g
  map_mul' e e' := mapAlgHom_trans g e' e

/-- The isomorphism `P ≃ Q` which is the value of an isomorphism `e : S ⊗ P ≃ S ⊗ Q` at an
`R`-point `g : S → R` of the `R`-algebra `S`. -/
def ofPoint (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S)) : P.Iso Q :=
  P.baseChangeSelfIso.symm.trans ((e.mapAlgHom g).trans Q.baseChangeSelfIso)

theorem ofPoint_equiv_apply (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S))
    (Λ : D.Lattice) (m : P.obj Λ) : (ofPoint g e).equiv Λ m =
      Q.baseChangeSelfIso.equiv Λ (Q.baseChangeMap g Λ (e.equiv Λ (P.toBaseChange S Λ m))) := by
  rw [ofPoint, trans_equiv, trans_equiv, symm_equiv, Representation.Equiv.trans_apply,
    Representation.Equiv.trans_apply]
  -- `1 ⊗ₜ m` and `P.toBaseChange R Λ m` are the same vector, in types which agree by definition
  exact congrArg (Q.baseChangeSelfIso.equiv Λ) <|
    (congrArg ((e.mapAlgHom g).equiv Λ) (baseChangeSelfIso_equiv_symm_apply P Λ m)).trans
      (mapAlgHom_equiv_toBaseChange g e Λ m)

/-- The value at an `R`-point `g` of the extension of scalars of `e : P ≃ Q` is `e`. -/
@[simp]
theorem ofPoint_baseChange (g : S →ₐ[R] R) (e : P.Iso Q) : ofPoint g (e.baseChange S) = e := by
  ext Λ m
  rw [ofPoint_equiv_apply, equiv_toBaseChange_baseChange, baseChangeMap_toBaseChange,
    baseChangeSelfIso_equiv_toBaseChange]

/-- The extension of scalars to `S'` of the value of `e` at an `R`-point `g : S → R` is the
extension of scalars of `e` along the composite `S → R → S'`. -/
@[simp]
theorem baseChange_ofPoint (g : S →ₐ[R] R) (e : (P.baseChange S).Iso (Q.baseChange S)) :
    (ofPoint g e).baseChange S' = e.mapAlgHom ((Algebra.ofId R S').comp g) :=
  toHom_injective <| Hom.ext_toBaseChange fun Λ m ↦ by
    rw [toHom_hom, toHom_hom, Representation.Equiv.coe_toIntertwiningMap,
      Representation.Equiv.coe_toIntertwiningMap, equiv_toBaseChange_baseChange,
      mapAlgHom_equiv_toBaseChange, ofPoint_equiv_apply, toBaseChange_baseChangeSelfIso_equiv,
      baseChangeMap_baseChangeMap]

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
theorem baseChangeTowerIso_equiv_toBaseChange (Λ : D.Lattice) (x : (P.baseChange S).obj Λ) :
    (P.baseChangeTowerIso S T).equiv Λ ((P.baseChange S).toBaseChange T Λ x) =
      P.baseChangeMap (IsScalarTower.toAlgHom R S T) Λ x := by
  induction x using baseChange_induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul s m =>
    rw [map_smulₛₗ, map_smul, map_smulₛₗ (P.baseChangeMap _ Λ), baseChangeMap_toBaseChange]
    refine congrArg (algebraMap S T s • ·) ?_
    -- both sides are `1 ⊗ₜ m`, by the formula for the equivalence on `1 ⊗ₜ (1 ⊗ₜ m)`
    exact (Representation.baseChangeTowerEquiv_tmul (P.rep Λ) 1 1 m).trans
      (congrArg (· ⊗ₜ[R] m) (one_smul S 1))

/-- The identification `T ⊗ (S ⊗ P) ≃ T ⊗ P` is natural in the `S`-algebra `T`. -/
theorem baseChangeTowerIso_equiv_baseChangeMap (g : T →ₐ[S] T') (Λ : D.Lattice)
    (x : ((P.baseChange S).baseChange T).obj Λ) :
    (P.baseChangeTowerIso S T').equiv Λ ((P.baseChange S).baseChangeMap g Λ x) =
      P.baseChangeMap (g.restrictScalars R) Λ ((P.baseChangeTowerIso S T).equiv Λ x) := by
  induction x using baseChange_induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul t y =>
    rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, baseChangeMap_toBaseChange,
      baseChangeTowerIso_equiv_toBaseChange, baseChangeTowerIso_equiv_toBaseChange,
      baseChangeMap_baseChangeMap]
    exact congrArg (fun f ↦ g t • P.baseChangeMap f Λ y) (AlgHom.ext fun s ↦ (g.commutes s).symm)

/-- The identification of the automorphisms of `T ⊗ (S ⊗ P)` and of `T ⊗ P` is natural in the
`S`-algebra `T`. -/
theorem Iso.mapAlgHom_autCongr_baseChangeTowerIso_symm (g : T →ₐ[S] T')
    (e : (P.baseChange T).Iso (P.baseChange T)) :
    ((P.baseChangeTowerIso S T).symm.autCongr e).mapAlgHom g =
      (P.baseChangeTowerIso S T').symm.autCongr (e.mapAlgHom (g.restrictScalars R)) := by
  refine toHom_injective <| Hom.ext_toBaseChange fun Λ m ↦
    EquivLike.injective ((P.baseChangeTowerIso S T').equiv Λ) ?_
  rw [toHom_mapAlgHom, Hom.mapAlgHom_hom_toBaseChange, baseChangeTowerIso_equiv_baseChangeMap]
  simp only [toHom_hom, Representation.Equiv.coe_toIntertwiningMap, autCongr_apply, symm_symm,
    trans_equiv, symm_equiv, Representation.Equiv.trans_apply,
    Representation.Equiv.apply_symm_apply]
  rw [← mapAlgHom_equiv_baseChangeMap, ← baseChangeTowerIso_equiv_baseChangeMap,
    baseChangeMap_toBaseChange]

end Tower

end TauCeti.ELDatum.PeriodicSystem
