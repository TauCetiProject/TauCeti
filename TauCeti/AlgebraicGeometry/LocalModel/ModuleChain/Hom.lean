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

The homomorphisms `P → Q` over `R` form an `R`-module, and the endomorphisms of `P` form an
`R`-algebra, whose units are the automorphisms of `P`. Extension of scalars gives a linear map
`S ⊗ Hom(P, Q) → Hom(S ⊗ P, S ⊗ Q)`, which for `P = Q` is a homomorphism of algebras.

## Main definitions

* `TauCeti.ELDatum.PeriodicSystem.Hom`: homomorphisms of periodic systems.
* `TauCeti.ELDatum.PeriodicSystem.Hom.ofTransition`: a homomorphism from its compatibility with the
  transition maps and the periodicity isomorphisms.
* `TauCeti.ELDatum.PeriodicSystem.Iso.ofBijective`: a bijective homomorphism as an isomorphism.
* `TauCeti.ELDatum.PeriodicSystem.Iso.ofHom`: the isomorphism given by two homomorphisms which are
  inverse to each other.
* `TauCeti.ELDatum.PeriodicSystem.Iso.unitsHomEquiv`: the automorphisms of a periodic system are the
  units of its endomorphism algebra.
* `TauCeti.ELDatum.PeriodicSystem.Hom.baseChange`: extension of scalars of homomorphisms.
* `TauCeti.ELDatum.PeriodicSystem.Hom.tensorProduct`,
  `TauCeti.ELDatum.PeriodicSystem.Hom.tensorProductEnd`: the maps
  `S ⊗ Hom(P, Q) → Hom(S ⊗ P, S ⊗ Q)` and `S ⊗ End(P) → End(S ⊗ P)`.
* `TauCeti.ELDatum.PeriodicSystem.Hom.liftBaseChange`: the homomorphism out of an extension of
  scalars given by a semilinear family of maps.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.Hom.bijective_of_isUnit`: if an element of the maximal ideal of a
  discrete valuation ring `O` is invertible in `R`, a homomorphism which is bijective at one lattice
  is bijective at all lattices.
* `TauCeti.ELDatum.PeriodicSystem.baseChange_hom_ext`: a homomorphism out of an extension of scalars
  is determined by its values on the tensors `1 ⊗ m`.
-/

public section

open TensorProduct

universe u v w w' w'' w'''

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

/-- A family of `R`-linear and `O_B`-linear maps which commutes with the transition maps and with
the periodicity isomorphisms is a homomorphism of periodic systems. -/
@[expose, simps]
def ofTransition (hom : ∀ Λ, (P.rep Λ).IntertwiningMap (Q.rep Λ))
    (hom_transition : ∀ {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ),
      hom Λ' (P.transition h m) = Q.transition h (hom Λ m))
    (hom_periodicity : ∀ (b : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ),
      hom (b • Λ) (P.periodicity b Λ m) = Q.periodicity b Λ (hom Λ m)) : P.Hom Q where
  hom := hom
  hom_map b Λ Λ' h m := by
    rw [map_eq_transition_periodicity, map_eq_transition_periodicity, hom_transition,
      hom_periodicity]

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

@[simp]
theorem comp_id (f : P.Hom Q) : f.comp (.id P) = f := by
  ext
  simp

@[simp]
theorem id_comp (f : P.Hom Q) : (Hom.id Q).comp f = f := by
  ext
  simp

/-- Composition of homomorphisms of periodic systems is associative. -/
theorem comp_assoc {U : PeriodicSystem.{u, w'''} D R} (h : T.Hom U) (g : Q.Hom T) (f : P.Hom Q) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext
  simp

/-- If an element of the maximal ideal of `O` is invertible in `R`, a homomorphism of periodic
systems over `R` which is bijective at one lattice is bijective at all lattices. -/
theorem bijective_of_isUnit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {c : O}
    (hc : c ∈ IsLocalRing.maximalIdeal O) (hcu : IsUnit (algebraMap O R c)) (f : P.Hom Q)
    {Λ₀ : D.Lattice} (h₀ : Function.Bijective (f.hom Λ₀)) (Λ : D.Lattice) :
    Function.Bijective (f.hom Λ) := by
  have key {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) :
      Function.Bijective (f.hom Λ') ↔ Function.Bijective (f.hom Λ) := by
    rw [← (Q.transition_bijective_of_isUnit hc hcu h).of_comp_iff',
      ← Function.Bijective.of_comp_iff (f.hom Λ) (P.transition_bijective_of_isUnit hc hcu h),
      show ⇑(f.hom Λ) ∘ P.transition h = Q.transition h ∘ f.hom Λ' from funext (f.hom_transition h)]
  exact (le_total Λ₀ Λ).elim (fun h ↦ (key h).1 h₀) fun h ↦ (key h).2 h₀

end Hom

namespace Iso

variable {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
  {T : PeriodicSystem.{u, w''} D R}

/-- The homomorphism underlying an isomorphism of periodic systems. -/
@[expose, simps]
def toHom (e : P.Iso Q) : P.Hom Q where
  hom Λ := (e.equiv Λ).toIntertwiningMap
  hom_map b Λ Λ' h m := by simp

@[simp]
theorem toHom_refl : (refl P).toHom = .id P := by
  ext
  simp

@[simp]
theorem toHom_trans (e : P.Iso Q) (e' : Q.Iso T) :
    (e.trans e').toHom = e'.toHom.comp e.toHom := by
  ext
  simp

@[simp]
theorem toHom_symm_comp_toHom (e : P.Iso Q) : e.symm.toHom.comp e.toHom = .id P := by
  ext
  simp

@[simp]
theorem toHom_comp_toHom_symm (e : P.Iso Q) : e.toHom.comp e.symm.toHom = .id Q := by
  ext
  simp

/-- A homomorphism of periodic systems with bijective components is an isomorphism. -/
noncomputable def ofBijective (f : P.Hom Q) (hf : ∀ Λ, Function.Bijective (f.hom Λ)) :
    P.Iso Q where
  equiv Λ := Representation.IntertwiningMap.ofBijective (f.hom Λ) (hf Λ)
  equiv_map b _ _ h m := by
    simpa only [Representation.IntertwiningMap.coe_ofBijective] using f.hom_map b h m

@[simp]
theorem ofBijective_equiv_apply (f : P.Hom Q) (hf : ∀ Λ, Function.Bijective (f.hom Λ))
    (Λ : D.Lattice) (m : P.obj Λ) : (ofBijective f hf).equiv Λ m = f.hom Λ m :=
  (rfl)

/-- The homomorphism underlying the isomorphism given by a bijective homomorphism `f` is `f`. -/
@[simp]
theorem toHom_ofBijective (f : P.Hom Q) (hf : ∀ Λ, Function.Bijective (f.hom Λ)) :
    (ofBijective f hf).toHom = f := by
  ext
  simp

/-- The isomorphism of periodic systems given by two homomorphisms which are inverse to each
other. -/
noncomputable def ofHom (f : P.Hom Q) (f' : Q.Hom P) (h : f'.comp f = .id P)
    (h' : f.comp f' = .id Q) : P.Iso Q :=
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

end Iso

section Algebra

variable {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
  {T : PeriodicSystem.{u, w''} D R}

namespace Hom

theorem hom_injective :
    Function.Injective (hom : P.Hom Q → ∀ Λ, (P.rep Λ).IntertwiningMap (Q.rep Λ)) :=
  fun _ _ ↦ Hom.ext

instance : Zero (P.Hom Q) := ⟨⟨0, by simp⟩⟩

instance : Add (P.Hom Q) := ⟨fun f g ↦ ⟨f.hom + g.hom, by simp⟩⟩

instance : Neg (P.Hom Q) := ⟨fun f ↦ ⟨-f.hom, by simp⟩⟩

instance : Sub (P.Hom Q) := ⟨fun f g ↦ ⟨f.hom - g.hom, by simp⟩⟩

instance : SMul R (P.Hom Q) := ⟨fun r f ↦ ⟨r • f.hom, by simp⟩⟩

instance : SMul ℕ (P.Hom Q) := ⟨fun n f ↦ ⟨n • f.hom, by simp⟩⟩

instance : SMul ℤ (P.Hom Q) := ⟨fun n f ↦ ⟨n • f.hom, by simp⟩⟩

/-- The homomorphisms between two periodic systems form an additive group. -/
instance : AddCommGroup (P.Hom Q) := fast_instance%
  hom_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl

@[simp]
theorem zero_hom (Λ : D.Lattice) : (0 : P.Hom Q).hom Λ = 0 :=
  (rfl)

@[simp]
theorem add_hom (f g : P.Hom Q) (Λ : D.Lattice) : (f + g).hom Λ = f.hom Λ + g.hom Λ :=
  (rfl)

@[simp]
theorem neg_hom (f : P.Hom Q) (Λ : D.Lattice) : (-f).hom Λ = -f.hom Λ :=
  (rfl)

@[simp]
theorem sub_hom (f g : P.Hom Q) (Λ : D.Lattice) : (f - g).hom Λ = f.hom Λ - g.hom Λ :=
  (rfl)

@[simp]
theorem smul_hom (r : R) (f : P.Hom Q) (Λ : D.Lattice) : (r • f).hom Λ = r • f.hom Λ :=
  (rfl)

/-- The homomorphisms between two periodic systems over `R` form an `R`-module. -/
instance : Module R (P.Hom Q) := fast_instance%
  hom_injective.module R (⟨⟨hom, rfl⟩, fun _ _ ↦ rfl⟩ : P.Hom Q →+ _) fun _ _ ↦ rfl

/-- The value of a homomorphism of periodic systems at a vector `m ∈ M_Λ`, as a linear map in the
homomorphism. -/
def evalₗ (Λ : D.Lattice) (m : P.obj Λ) : P.Hom Q →ₗ[R] Q.obj Λ where
  toFun f := f.hom Λ m
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp]
theorem evalₗ_apply (Λ : D.Lattice) (m : P.obj Λ) (f : P.Hom Q) : evalₗ Λ m f = f.hom Λ m :=
  (rfl)

instance : Mul (P.Hom P) := ⟨comp⟩

instance : One (P.Hom P) := ⟨.id P⟩

@[simp]
theorem one_hom_apply (Λ : D.Lattice) (m : P.obj Λ) : (1 : P.Hom P).hom Λ m = m :=
  (rfl)

@[simp]
theorem mul_hom_apply (f g : P.Hom P) (Λ : D.Lattice) (m : P.obj Λ) :
    (f * g).hom Λ m = f.hom Λ (g.hom Λ m) :=
  (rfl)

theorem mul_def (f g : P.Hom P) : f * g = f.comp g :=
  (rfl)

theorem one_def : (1 : P.Hom P) = .id P :=
  (rfl)

/-- The endomorphisms of a periodic system form a ring, with composition as multiplication. -/
instance : Ring (P.Hom P) where
  __ := (inferInstance : AddCommGroup (P.Hom P))
  mul_assoc := comp_assoc
  one_mul := id_comp
  mul_one := comp_id
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  left_distrib _ _ _ := by ext; simp
  right_distrib _ _ _ := by ext; simp

/-- The endomorphisms of a periodic system over `R` form an `R`-algebra. -/
instance : Algebra R (P.Hom P) :=
  .ofModule (fun _ _ _ ↦ by ext; simp) fun _ _ _ ↦ by ext; simp

@[simp]
theorem algebraMap_hom_apply (r : R) (Λ : D.Lattice) (m : P.obj Λ) :
    (algebraMap R (P.Hom P) r).hom Λ m = r • m := by
  simp [Algebra.algebraMap_eq_smul_one]

end Hom

namespace Iso

@[simp]
theorem toHom_one : (1 : P.Iso P).toHom = 1 :=
  toHom_refl

@[simp]
theorem toHom_mul (e e' : P.Iso P) : (e * e').toHom = e.toHom * e'.toHom :=
  toHom_trans e' e

theorem toHom_injective : Function.Injective (toHom : P.Iso Q → P.Hom Q) := fun e e' h ↦ by
  ext Λ m
  simpa using congr(($h).hom Λ m)

variable (P) in
/-- The automorphisms of a periodic system are the units of its endomorphism ring. -/
noncomputable def unitsHomEquiv : (P.Hom P)ˣ ≃* P.Iso P where
  toFun u := .ofBijective u.val fun Λ ↦ Function.bijective_iff_has_inverse.2
    ⟨(u⁻¹).val.hom Λ, fun m ↦ by simp [← Hom.mul_hom_apply], fun m ↦ by simp [← Hom.mul_hom_apply]⟩
  invFun e := ⟨e.toHom, e⁻¹.toHom, e.toHom_comp_toHom_symm, e.toHom_symm_comp_toHom⟩
  left_inv u := Units.ext <| toHom_ofBijective ..
  right_inv e := toHom_injective <| toHom_ofBijective ..
  map_mul' u u' := toHom_injective <| by ext; simp

@[simp]
theorem unitsHomEquiv_equiv_apply (u : (P.Hom P)ˣ) (Λ : D.Lattice) (m : P.obj Λ) :
    (unitsHomEquiv P u).equiv Λ m = u.val.hom Λ m :=
  (rfl)

@[simp]
theorem val_unitsHomEquiv_symm_apply (e : P.Iso P) : ((unitsHomEquiv P).symm e).val = e.toHom :=
  (rfl)

end Iso

end Algebra

section BaseChange

variable (S : Type v) [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S]

variable {S} in
/-- A homomorphism out of the extension of scalars of a periodic system is determined by its values
on the tensors `1 ⊗ m`. This is the uniqueness of `Hom.liftBaseChange`. -/
theorem baseChange_hom_ext {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{v, w'} D S}
    {f g : (P.baseChange S).Hom Q}
    (h : ∀ Λ (m : P.obj Λ), f.hom Λ (1 ⊗ₜ[R] m) = g.hom Λ (1 ⊗ₜ[R] m)) : f = g :=
  Hom.ext <| funext fun Λ ↦ Representation.IntertwiningMap.toLinearMap_injective _ _ <|
    baseChange_linearMap_ext (h Λ)

variable {S} in
/-- A homomorphism out of `S ⊗ P` is determined by its values on the vectors `1 ⊗ m`, written as
the images of the vectors `m` under `toBaseChange`. -/
theorem Hom.ext_toBaseChange {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{v, w'} D S}
    {f g : (P.baseChange S).Hom Q}
    (h : ∀ Λ (m : P.obj Λ), f.hom Λ (P.toBaseChange S Λ m) = g.hom Λ (P.toBaseChange S Λ m)) :
    f = g :=
  baseChange_hom_ext fun Λ m ↦ (congrArg (f.hom Λ) (P.toBaseChange_apply S Λ m)).symm.trans <|
    (h Λ m).trans (congrArg (g.hom Λ) (P.toBaseChange_apply S Λ m))

/-- Homomorphisms of periodic systems extend along maps of base rings. -/
@[expose, simps -isSimp]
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

/-- The extension of scalars of a homomorphism of periodic systems is `s ⊗ m ↦ s ⊗ f m`. -/
@[simp]
theorem Hom.baseChange_hom_tmul {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (f : P.Hom Q) (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    (f.baseChange S).hom Λ (s ⊗ₜ[R] m) = s ⊗ₜ[R] f.hom Λ m :=
  -- The component is `(f.hom Λ).baseChange S` by definition (`Hom.baseChange_hom`).
  (f.hom Λ).baseChange_tmul S s m

@[simp]
theorem Hom.baseChange_hom_toBaseChange {P : PeriodicSystem.{u, w} D R}
    {Q : PeriodicSystem.{u, w'} D R} (f : P.Hom Q) (Λ : D.Lattice) (m : P.obj Λ) :
    (f.baseChange S).hom Λ (P.toBaseChange S Λ m) = Q.toBaseChange S Λ (f.hom Λ m) :=
  (congrArg ((f.baseChange S).hom Λ) (P.toBaseChange_apply S Λ m)).trans <|
    (f.baseChange_hom_tmul S Λ 1 m).trans (Q.toBaseChange_apply S Λ (f.hom Λ m)).symm

/-- Extension of scalars preserves identity homomorphisms. -/
@[simp]
theorem Hom.baseChange_id (P : PeriodicSystem.{u, w} D R) :
    (Hom.id P).baseChange S = .id (P.baseChange S) :=
  -- The tensor `1 ⊗ₜ m` is an element of `(P.baseChange S).obj Λ` by definition (`baseChange_obj`),
  -- here and in the proof of `Iso.toHom_baseChange`.
  baseChange_hom_ext fun Λ m ↦ (Hom.id P).baseChange_hom_tmul S Λ 1 m

/-- Extension of scalars preserves composition of homomorphisms. -/
@[simp]
theorem Hom.baseChange_comp {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    {T : PeriodicSystem.{u, w''} D R} (g : Q.Hom T) (f : P.Hom Q) :
    (g.comp f).baseChange S = (g.baseChange S).comp (f.baseChange S) :=
  -- The representations are `(P.rep Λ).baseChange S` etc. by definition, as in `Hom.baseChange`.
  Hom.ext <| funext fun Λ ↦ (g.hom Λ).baseChange_comp (f.hom Λ) S

@[simp]
theorem Hom.baseChange_zero {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R} :
    (0 : P.Hom Q).baseChange S = 0 :=
  -- Here and in the lemmas on `f + g`, `-f` and `r • f` below, `1 ⊗ₜ m` lies in
  -- `(P.baseChange S).obj Λ` only by definition, so `zero_hom`, `add_hom` etc. cannot be rewritten
  -- at it. The operations on homomorphisms are the operations on their values by definition.
  baseChange_hom_ext fun Λ m ↦
    ((0 : P.Hom Q).baseChange_hom_tmul S Λ 1 m).trans (tmul_zero _ _)

@[simp]
theorem Hom.baseChange_add {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (f g : P.Hom Q) : (f + g).baseChange S = f.baseChange S + g.baseChange S :=
  baseChange_hom_ext fun Λ m ↦
    ((f + g).baseChange_hom_tmul S Λ 1 m).trans <| (tmul_add _ _ _).trans <|
      congr_arg₂ (· + ·) (f.baseChange_hom_tmul S Λ 1 m).symm (g.baseChange_hom_tmul S Λ 1 m).symm

@[simp]
theorem Hom.baseChange_neg {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (f : P.Hom Q) : (-f).baseChange S = -f.baseChange S :=
  baseChange_hom_ext fun Λ m ↦
    ((-f).baseChange_hom_tmul S Λ 1 m).trans <| (tmul_neg _ _).trans <|
      congrArg Neg.neg (f.baseChange_hom_tmul S Λ 1 m).symm

@[simp]
theorem Hom.baseChange_sub {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (f g : P.Hom Q) : (f - g).baseChange S = f.baseChange S - g.baseChange S := by
  simp only [sub_eq_add_neg, Hom.baseChange_add, Hom.baseChange_neg]

/-- Extension of scalars of homomorphisms is semilinear over `R → S`. -/
@[simp]
theorem Hom.baseChange_smul {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (r : R) (f : P.Hom Q) : (r • f).baseChange S = algebraMap R S r • f.baseChange S :=
  baseChange_hom_ext fun Λ m ↦
    ((r • f).baseChange_hom_tmul S Λ 1 m).trans <| (tmul_smul _ _ _).trans <|
      (algebraMap_smul S r _).symm.trans <|
        congr_arg (algebraMap R S r • ·) (f.baseChange_hom_tmul S Λ 1 m).symm

@[simp]
theorem Hom.baseChange_one {P : PeriodicSystem.{u, w} D R} : (1 : P.Hom P).baseChange S = 1 :=
  -- `1` is `.id P` and `f * g` is `f.comp g` by definition (`one_def`, `mul_def`)
  Hom.baseChange_id S P

@[simp]
theorem Hom.baseChange_mul {P : PeriodicSystem.{u, w} D R} (f g : P.Hom P) :
    (f * g).baseChange S = f.baseChange S * g.baseChange S :=
  f.baseChange_comp S g

/-- The map `S ⊗ Hom(P, Q) → Hom(S ⊗ P, S ⊗ Q)`, `s ⊗ f ↦ s (1 ⊗ f)`. -/
noncomputable def Hom.tensorProduct (P : PeriodicSystem.{u, w} D R)
    (Q : PeriodicSystem.{u, w'} D R) :
    S ⊗[R] P.Hom Q →ₗ[S] (P.baseChange S).Hom (Q.baseChange S) :=
  -- `R` acts on the homomorphisms over `S` through `S`.
  letI := Module.compHom ((P.baseChange S).Hom (Q.baseChange S)) (algebraMap R S)
  haveI : IsScalarTower R S ((P.baseChange S).Hom (Q.baseChange S)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.liftBaseChange S
    { toFun f := f.baseChange S
      map_add' := Hom.baseChange_add S
      map_smul' r f := (f.baseChange_smul S r).trans (algebraMap_smul S r _) }

@[simp]
theorem Hom.tensorProduct_tmul {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (s : S) (f : P.Hom Q) : Hom.tensorProduct S P Q (s ⊗ₜ f) = s • f.baseChange S :=
  (rfl)

/-- The homomorphism given by `s ⊗ f` is `1 ⊗ m ↦ s ⊗ f m`. -/
theorem Hom.tensorProduct_tmul_hom_one_tmul {P : PeriodicSystem.{u, w} D R}
    {Q : PeriodicSystem.{u, w'} D R} (s : S) (f : P.Hom Q) (Λ : D.Lattice) (m : P.obj Λ) :
    (Hom.tensorProduct S P Q (s ⊗ₜ f)).hom Λ (1 ⊗ₜ[R] m) = s ⊗ₜ[R] f.hom Λ m := by
  rw [Hom.tensorProduct_tmul]
  -- `(P.baseChange S).obj Λ` is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`)
  exact (congrArg (s • ·) (f.baseChange_hom_tmul S Λ 1 m)).trans <|
    (TensorProduct.smul_tmul' s 1 _).trans <| by rw [smul_eq_mul, mul_one]

/-- The map `S ⊗ End(P) → End(S ⊗ P)`, `s ⊗ f ↦ s (1 ⊗ f)`, as a map of `S`-algebras. -/
noncomputable def Hom.tensorProductEnd (P : PeriodicSystem.{u, w} D R) :
    S ⊗[R] P.Hom P →ₐ[S] (P.baseChange S).Hom (P.baseChange S) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct (Hom.tensorProduct S P P)
    (fun s t f g ↦ by simp [mul_comm s t, mul_smul])
    (by simp)

/-- The map on `S ⊗ End(P)` is the case `Q = P` of the map on `S ⊗ Hom(P, Q)`. -/
theorem Hom.coe_tensorProductEnd (P : PeriodicSystem.{u, w} D R) :
    ⇑(Hom.tensorProductEnd S P) = Hom.tensorProduct S P P :=
  (rfl)

@[simp]
theorem Hom.tensorProductEnd_tmul {P : PeriodicSystem.{u, w} D R} (s : S) (f : P.Hom P) :
    Hom.tensorProductEnd S P (s ⊗ₜ f) = s • f.baseChange S :=
  Hom.tensorProduct_tmul S s f

/-- The homomorphism underlying the extension of scalars of an isomorphism. -/
@[simp]
theorem Iso.toHom_baseChange {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (e : P.Iso Q) : (e.baseChange S).toHom = e.toHom.baseChange S :=
  baseChange_hom_ext fun Λ m ↦ (e.baseChange_equiv_tmul S Λ 1 m).trans
    (e.toHom.baseChange_hom_tmul S Λ 1 m).symm

variable {S}

section Lift

variable {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{v, w'} D S}
  (g : ∀ Λ, P.obj Λ →ₛₗ[algebraMap R S] Q.obj Λ)
  (g_action : ∀ Λ (a : D.order) (m : P.obj Λ), g Λ (P.action Λ a m) = Q.action Λ a (g Λ m))

/-- The component at `Λ` of `Hom.liftBaseChange`. -/
private noncomputable def liftBaseChangeComponent (Λ : D.Lattice) :
    ((P.baseChange S).rep Λ).IntertwiningMap (Q.rep Λ) :=
  -- `R` acts on `N_Λ` through `S`, and then `g Λ` is linear over `R`. The representations are
  -- the actions by definition (`rep_apply`), so `g_action Λ` says that this map intertwines them.
  letI := Module.compHom (Q.obj Λ) (algebraMap R S)
  haveI : IsScalarTower R S (Q.obj Λ) := .of_algebraMap_smul fun _ _ ↦ rfl
  letI g' : P.obj Λ →ₗ[R] Q.obj Λ := { g Λ with map_smul' := (g Λ).map_smulₛₗ }
  (g'.liftBaseChange S).intertwiningMap_of_isIntertwiningMap _ _
    ((LinearMap.isIntertwiningMap_liftBaseChange_iff (P.rep Λ) (Q.rep Λ) g').2
      (g_action Λ)).isIntertwining

private theorem liftBaseChangeComponent_tmul (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    liftBaseChangeComponent g g_action Λ (s ⊗ₜ[R] m) = s • g Λ m :=
  -- These are the instances and the map `g'` in the definition of `liftBaseChangeComponent`, which
  -- is repeated here so that the equation for `g'` applies after unfolding this definition.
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
    refine baseChange_linearMap_ext fun m ↦ ?_
    calc _ = (1 : S) • g Λ' (P.map b h m) :=
          -- `P.map b h` is extended to `1 ⊗ₜ m ↦ 1 ⊗ₜ P.map b h m`
          liftBaseChangeComponent_tmul g g_action Λ' 1 (P.map b h m)
      _ = Q.map b h ((1 : S) • g Λ m) := by rw [g_map, map_smul]
      _ = _ := congrArg (Q.map b h) (liftBaseChangeComponent_tmul g g_action Λ 1 m).symm

@[simp]
theorem Hom.liftBaseChange_hom_tmul (Λ : D.Lattice) (s : S) (m : P.obj Λ) :
    (Hom.liftBaseChange g g_action g_map).hom Λ (s ⊗ₜ[R] m) = s • g Λ m :=
  liftBaseChangeComponent_tmul g g_action Λ s m

@[simp]
theorem Hom.liftBaseChange_hom_toBaseChange (Λ : D.Lattice) (m : P.obj Λ) :
    (Hom.liftBaseChange g g_action g_map).hom Λ (P.toBaseChange S Λ m) = g Λ m :=
  (congrArg _ (P.toBaseChange_apply S Λ m)).trans <|
    (Hom.liftBaseChange_hom_tmul g g_action g_map Λ 1 m).trans (one_smul S _)

end Lift

end BaseChange

end TauCeti.ELDatum.PeriodicSystem
