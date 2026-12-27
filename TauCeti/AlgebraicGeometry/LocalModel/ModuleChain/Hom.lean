/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.PeriodicSystem

/-!
# Homomorphisms of periodic systems of modules

A homomorphism `P → Q` of periodic systems of modules is a family of maps `M_Λ → N_Λ` which are
linear over `R` and `O_B` and commute with the maps lying over the elements `b`, equivalently with
the transition maps and the periodicity isomorphisms. A homomorphism all of whose components are
bijective is an isomorphism. Homomorphisms out of an extension of scalars `Λ ↦ S ⊗ M_Λ` are the same
as semilinear families of maps out of `Λ ↦ M_Λ`, which is how they are constructed.

## Main definitions

* `TauCeti.ELDatum.PeriodicSystem.Hom`: homomorphisms of periodic systems.
* `TauCeti.ELDatum.PeriodicSystem.Iso.ofBijective`: a bijective homomorphism as an isomorphism.
* `TauCeti.ELDatum.PeriodicSystem.Hom.baseChange`: extension of scalars of homomorphisms.
* `TauCeti.ELDatum.PeriodicSystem.Hom.liftBaseChange`: the homomorphism out of an extension of
  scalars given by a semilinear family of maps.
-/

public section

open TensorProduct

universe u v w w' w''

namespace TauCeti.ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V} {R : Type u} [CommRing R]
  [Algebra O R]

/-- A homomorphism of periodic systems: a family of `R`-linear and `O_B`-linear maps `M_Λ → N_Λ`
which commute with the maps lying over all the elements `b`. -/
@[ext]
structure Hom (P : PeriodicSystem.{u, w} D R) (Q : PeriodicSystem.{u, w'} D R) where
  /-- The map `M_Λ → N_Λ`. -/
  hom : ∀ Λ, (P.rep Λ).IntertwiningMap (Q.rep Λ)
  /-- The maps commute with the structure maps. -/
  hom_map : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (m : P.obj Λ),
    hom Λ' (P.map b h m) = Q.map b h (hom Λ m)

namespace Hom

variable {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
  {T : PeriodicSystem.{u, w''} D R}

attribute [simp] hom_map

/-- The components of a homomorphism of periodic systems are linear over `O_B`. -/
@[simp]
theorem hom_action (f : P.Hom Q) (Λ : D.Lattice) (a : D.order) (m : P.obj Λ) :
    f.hom Λ (P.action Λ a m) = Q.action Λ a (f.hom Λ m) := by
  simpa only [rep_apply] using (f.hom Λ).isIntertwining _ _ a m

/-- A homomorphism of periodic systems commutes with the transition maps. -/
@[simp]
theorem hom_transition (f : P.Hom Q) {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ) :
    f.hom Λ' (P.transition h m) = Q.transition h (f.hom Λ m) := by
  simp only [transition_apply, f.hom_map]

/-- A homomorphism of periodic systems commutes with the periodicity isomorphisms. -/
@[simp]
theorem hom_periodicity (f : P.Hom Q) (b : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ) :
    f.hom (b • Λ) (P.periodicity b Λ m) = Q.periodicity b Λ (f.hom Λ m) := by
  simp only [periodicity_apply, f.hom_map]

/-- The identity homomorphism of a periodic system. -/
@[expose, simps]
def id (P : PeriodicSystem.{u, w} D R) : P.Hom P where
  hom Λ := .id (P.rep Λ)
  hom_map b Λ Λ' h m := by simp

/-- The composite of two homomorphisms of periodic systems. -/
@[expose, simps]
def comp (g : Q.Hom T) (f : P.Hom Q) : P.Hom T where
  hom Λ := (g.hom Λ).comp (f.hom Λ)
  hom_map b Λ Λ' h m := by simp

end Hom

/-- The homomorphism underlying an isomorphism of periodic systems. -/
@[expose, simps]
def Iso.toHom {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R} (e : P.Iso Q) :
    P.Hom Q where
  hom Λ := (e.equiv Λ).toIntertwiningMap
  hom_map b Λ Λ' h m := by simp

/-- A homomorphism of periodic systems with bijective components is an isomorphism. -/
noncomputable def Iso.ofBijective {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (f : P.Hom Q) (hf : ∀ Λ, Function.Bijective (f.hom Λ)) : P.Iso Q where
  equiv Λ := Representation.IntertwiningMap.ofBijective (f.hom Λ) (hf Λ)
  equiv_map b _ _ h m := f.hom_map b h m

@[simp]
theorem Iso.ofBijective_equiv_apply {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (f : P.Hom Q) (hf : ∀ Λ, Function.Bijective (f.hom Λ)) (Λ : D.Lattice) (m : P.obj Λ) :
    (Iso.ofBijective f hf).equiv Λ m = f.hom Λ m :=
  (rfl)

section BaseChange

variable (S : Type v) [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S]

/-- Homomorphisms of periodic systems extend along maps of base rings. -/
@[expose, simps]
noncomputable def Hom.baseChange {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (f : P.Hom Q) : (P.baseChange S).Hom (Q.baseChange S) where
  -- The representations agree with `(P.rep Λ).baseChange S` and `(Q.rep Λ).baseChange S` by
  -- definition (`baseChange_rep`), and the square is checked on the tensors `1 ⊗ₜ m`.
  hom Λ := (f.hom Λ).baseChange S
  hom_map b Λ Λ' h := LinearMap.congr_fun
      (f := ((f.hom Λ').baseChange S).toLinearMap ∘ₗ (P.map b h).baseChange S)
      (g := (Q.map b h).baseChange S ∘ₗ ((f.hom Λ).baseChange S).toLinearMap) <| by
    ext m
    simp

variable {S}

section Lift

variable {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{v, w'} D S}
  (g : ∀ Λ, P.obj Λ →ₛₗ[algebraMap R S] Q.obj Λ)
  (g_action : ∀ Λ (a : D.order) (m : P.obj Λ), g Λ (P.action Λ a m) = Q.action Λ a (g Λ m))

/-- The component at `Λ` of `Hom.liftBaseChange`. -/
private noncomputable def liftBaseChangeComponent (Λ : D.Lattice) :
    ((P.baseChange S).rep Λ).IntertwiningMap (Q.rep Λ) :=
  -- `R` acts on `N_Λ` through `S`, and then `g Λ` is linear over `R`.
  letI := Module.compHom (Q.obj Λ) (algebraMap R S)
  haveI : IsScalarTower R S (Q.obj Λ) := .of_algebraMap_smul fun _ _ ↦ rfl
  letI g' : P.obj Λ →ₗ[R] Q.obj Λ := { g Λ with map_smul' := (g Λ).map_smulₛₗ }
  (g'.liftBaseChange S).intertwiningMap_of_isIntertwiningMap _ _
    ((LinearMap.isIntertwiningMap_liftBaseChange_iff (P.rep Λ) (Q.rep Λ) g').2
      (g_action Λ)).isIntertwining

private theorem liftBaseChangeComponent_tmul (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    liftBaseChangeComponent g g_action Λ (s ⊗ₜ[R] m) = s • g Λ m :=
  letI := Module.compHom (Q.obj Λ) (algebraMap R S)
  haveI : IsScalarTower R S (Q.obj Λ) := .of_algebraMap_smul fun _ _ ↦ rfl
  letI g' : P.obj Λ →ₗ[R] Q.obj Λ := { g Λ with map_smul' := (g Λ).map_smulₛₗ }
  g'.liftBaseChange_tmul S s m

variable (g_map : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (m : P.obj Λ),
  g Λ' (P.map b h m) = Q.map b h (g Λ m))

/-- The homomorphism `S ⊗ M_Λ → N_Λ`, `s ⊗ m ↦ s g(m)`, out of the extension of scalars of a
periodic system, given by a family of maps `g : M_Λ → N_Λ` which are semilinear over `R → S`, linear
over `O_B`, and commute with the maps lying over the elements `b`. -/
noncomputable def Hom.liftBaseChange : (P.baseChange S).Hom Q where
  hom := liftBaseChangeComponent g g_action
  hom_map b Λ Λ' h := LinearMap.congr_fun
      -- `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`).
      (f := (liftBaseChangeComponent g g_action Λ').toLinearMap ∘ₗ (P.map b h).baseChange S)
      (g := Q.map b h ∘ₗ (liftBaseChangeComponent g g_action Λ).toLinearMap) <| by
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      calc _ = s • g Λ' (P.map b h m) :=
            liftBaseChangeComponent_tmul g g_action Λ' s (P.map b h m)
        _ = Q.map b h (s • g Λ m) := by rw [g_map, map_smul]
        _ = _ := congrArg (Q.map b h) (liftBaseChangeComponent_tmul g g_action Λ s m).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]

@[simp]
theorem Hom.liftBaseChange_hom_tmul (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    (Hom.liftBaseChange g g_action g_map).hom Λ (s ⊗ₜ[R] m) = s • g Λ m :=
  liftBaseChangeComponent_tmul g g_action Λ s m

end Lift

end BaseChange

end TauCeti.ELDatum.PeriodicSystem
