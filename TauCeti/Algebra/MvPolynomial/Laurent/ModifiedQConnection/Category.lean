/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.ModifiedQConnection.Basic
public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
import TauCeti.Algebra.Group.FreeAbelianCharacter.Basic

/-!
# The category of modified `q`-connections and torus descent

Let `B` be a commutative ring with a unit `q`, and let `C = B[x_i^{±1} : i ∈ K]` be the Laurent
ring, on which the lattice `ℤ^(K) = K →₀ ℤ` acts by the integer coordinate scalings
`x^m ↦ q ^ ⟨a, m⟩ x^m` (`TauCeti.LaurentRing.ScalingLattice`). A modified `q`-connection on a
`C`-module `M` (`TauCeti.LaurentRing.ModifiedQConnection`) is a family of commuting invertible
operators `Γ_i`, each semilinear over the `q`-shift `σ_i` of the `i`-th coordinate.

Since the `Γ_i` commute and `ℤ^(K)` is free abelian on the standard generators, they extend
uniquely to an action `a ↦ Γ^a = ∏ᵢ Γ_i ^ (a i)` of the lattice on `M`
(`TauCeti.LaurentRing.ModifiedQConnection.latticeAut`), and `Γ^a` is semilinear over the scaling
by `a`. Conversely an action of the lattice on a `C`-module that is semilinear over the scalings
restricts on the generators to a modified `q`-connection
(`TauCeti.LaurentRing.ModifiedQConnection.ofSMul`). Morphisms of modified `q`-connections are the
`C`-linear maps intertwining the `Γ_i`; they then intertwine every `Γ^a`.

This file proves that the functor `X ↦ (X, a ↦ Γ^a)` from modified `q`-connections to
`ℤ^(K)`-equivariant `C`-modules is an equivalence of categories
(`TauCeti.LaurentRing.ModifiedQConnectionCat.equivalenceEquivariantModuleCat`), with inverse the
functor `Y ↦ (Y, Γ_i = e_i • -)`; neither functor changes the underlying modules or maps, and the
unit and counit are the identity maps. Composed with the
equivalence between equivariant modules and modules over the skew monoid algebra
(`TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`), the category of modified
`q`-connections is the category of left modules over the skew group ring `C ⋊ ℤ^(K)`
(`TauCeti.LaurentRing.ModifiedQConnectionCat.equivalenceModuleSkewMonoidAlgebra`), on which
`single a f` acts by `m ↦ f • Γ^a m`. Geometrically this is the abelian category of
quasi-coherent sheaves on the quotient `[Spec C / ℤ^(K)]` by the lattice action, which need not be
free: at `q = 1` every point has stabilizer `ℤ^(K)`.

## Main definitions

* `TauCeti.LaurentRing.ModifiedQConnection.latticeAut`: the action `a ↦ Γ^a` of the lattice of
  integer coordinate scalings determined by a modified `q`-connection.
* `TauCeti.LaurentRing.ModifiedQConnection.ofSMul`: the modified `q`-connection of an equivariant
  module, `Γ_i m = e_i • m`.
* `TauCeti.LaurentRing.ModifiedQConnectionCat K q`: the category of modified `q`-connections, with
  the `C`-linear maps intertwining the `Γ_i` as morphisms, and
  `TauCeti.LaurentRing.ModifiedQConnectionCat.of K q M Γ` its object given by `Γ` on `M`.
* `TauCeti.LaurentRing.ModifiedQConnectionCat.toEquivariantModuleCat`,
  `TauCeti.LaurentRing.ModifiedQConnectionCat.ofEquivariantModuleCat`: the functors between modified
  `q`-connections and `ℤ^(K)`-equivariant `C`-modules.
* `TauCeti.LaurentRing.ModifiedQConnectionCat.equivalenceEquivariantModuleCat`: the equivalence
  with `ℤ^(K)`-equivariant `C`-modules.
* `TauCeti.LaurentRing.ModifiedQConnectionCat.equivalenceModuleSkewMonoidAlgebra`: the equivalence
  with left modules over the skew group ring `C ⋊ ℤ^(K)`.

## Main results

* `TauCeti.LaurentRing.ModifiedQConnection.latticeAut_of`,
  `TauCeti.LaurentRing.ModifiedQConnection.latticeAut_unique`: `Γ^a` is the unique lattice action
  with `Γ^(e_i) = Γ_i`.
* `TauCeti.LaurentRing.ModifiedQConnection.latticeAut_smul`: `Γ^a (f • m) = (a • f) • Γ^a m`.
* `TauCeti.LaurentRing.ModifiedQConnection.map_latticeAut`: a map intertwining the `Γ_i`
  intertwines every `Γ^a`.
* `TauCeti.LaurentRing.ModifiedQConnection.unit_latticeAut`: on the unit, `Γ^a` is the integer
  coordinate scaling by `a`.
* `TauCeti.LaurentRing.ModifiedQConnectionCat.single_smul`: `single a f` acts on a modified
  `q`-connection by `m ↦ f • Γ^a m`.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 (`q`-connections) and §8 (the coordinate torus action).
* J. Lurie, *Derived Algebraic Geometry VIII: Quasi-Coherent Sheaves and Tannaka Duality
  Theorems*, §2.7, for quasi-coherent sheaves on a quotient by a group action as descent data.
-/

public noncomputable section

open CategoryTheory

universe v u w

namespace TauCeti

namespace LaurentRing

variable {B : Type u} [CommRing B] {K : Type w} [DecidableEq K] {q : Bˣ}

/-! ### The lattice action of a modified `q`-connection -/

namespace ModifiedQConnection

variable {M N : Type*} [AddCommGroup M] [Module (LaurentRing B K) M] [AddCommGroup N]
  [Module (LaurentRing B K) N] (Γ : ModifiedQConnection K q M)

/-- The action `a ↦ Γ^a = ∏ᵢ Γ_i ^ (a i)` of the lattice of integer coordinate scalings determined
by a modified `q`-connection: the unique homomorphism with `Γ^(e_i) = Γ_i`
(`TauCeti.LaurentRing.ModifiedQConnection.latticeAut_of`). It is the lift
`TauCeti.freeAbelianLift` of the commuting family `Γ_i` from the free abelian lattice, and `Γ^a` is
semilinear over the integer coordinate scaling by `a`
(`TauCeti.LaurentRing.ModifiedQConnection.latticeAut_smul`). -/
def latticeAut : ScalingLattice K q →* (M ≃ₗ[ℤ] M) :=
  (freeAbelianLift (fun i ↦ (Γ.gamma i).toAddEquiv.toIntLinearEquiv) fun i j ↦
    -- `*` on `M ≃ₗ[ℤ] M` is composition, so `Γ_i * Γ_j = Γ_j * Γ_i` is `gamma_comm` pointwise.
    (commute_iff_eq _ _).2 <| LinearEquiv.ext fun m ↦ Γ.gamma_comm i j m).comp
    (ScalingLattice.equiv K q).toMonoidHom

/-- The standard generator `e_i` acts by `Γ_i`. -/
@[simp]
theorem latticeAut_of (i : K) (m : M) : Γ.latticeAut (ScalingLattice.of q i) m = Γ.gamma i m := by
  simp [latticeAut]

/-- A lattice action agreeing with the `Γ_i` on the standard generators is `Γ^a`. -/
theorem latticeAut_unique (ρ : ScalingLattice K q →* (M ≃ₗ[ℤ] M))
    (h : ∀ i m, ρ (ScalingLattice.of q i) m = Γ.gamma i m) : ρ = Γ.latticeAut :=
  MonoidHom.eq_of_eqOn_dense (ScalingLattice.closure_range_of q) <| by
    rintro _ ⟨i, rfl⟩
    exact LinearEquiv.ext fun m ↦ by rw [h, latticeAut_of]

/-- `Γ^a` is semilinear over the integer coordinate scaling by `a`:
`Γ^a (f • m) = (a • f) • Γ^a m`. -/
theorem latticeAut_smul (a : ScalingLattice K q) (f : LaurentRing B K) (m : M) :
    Γ.latticeAut a (f • m) = (a • f) • Γ.latticeAut a m := by
  induction a using ScalingLattice.induction_on generalizing f m with
  | gen i => rw [latticeAut_of, latticeAut_of, ScalingLattice.of_smul, gamma_smul]
  | one => simp
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, hb, ha, mul_smul]
  | inv a ha =>
    -- Apply the injective map `Γ^a` to both sides.
    apply (Γ.latticeAut a).injective
    simp only [map_inv, ← mul_apply_eq_comp, mul_inv_cancel, ha, smul_inv_smul,
      FunLike.coe_one_eq_id, id_eq]

/-- A map intertwining the operators `Γ_i` of two modified `q`-connections intertwines their
lattice actions: `φ (Γ^a m) = Γ'^a (φ m)`. -/
theorem map_latticeAut (Γ' : ModifiedQConnection K q N) (φ : M → N)
    (h : ∀ i m, φ (Γ.gamma i m) = Γ'.gamma i (φ m)) (a : ScalingLattice K q) (m : M) :
    φ (Γ.latticeAut a m) = Γ'.latticeAut a (φ m) := by
  induction a using ScalingLattice.induction_on generalizing m with
  | gen i => rw [latticeAut_of, latticeAut_of, h]
  | one => simp
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]
  | inv a ha =>
    -- Apply the injective map `Γ'^a` to both sides.
    apply (Γ'.latticeAut a).injective
    simp only [← ha, map_inv, ← mul_apply_eq_comp, mul_inv_cancel, FunLike.coe_one_eq_id, id_eq]

/-- On the unit `C` with `Γ_i = σ_i`, the lattice acts by the integer coordinate scalings. -/
@[simp]
theorem unit_latticeAut (a : ScalingLattice K q) (f : LaurentRing B K) :
    (unit K q).latticeAut a f = a • f := by
  rw [← (unit K q).latticeAut_unique (DistribMulAction.toModuleAut ℤ _) fun i f ↦ by simp]
  simp

section ofSMul

variable [DistribMulAction (ScalingLattice K q) M]
  [SMulDistribClass (ScalingLattice K q) (LaurentRing B K) M]

variable (K q M) in
/-- The modified `q`-connection of a `C`-module with an action of the lattice of integer
coordinate scalings that is semilinear over the scalings: `Γ_i` is the action of the standard
generator `e_i`. Its lattice action is the given one
(`TauCeti.LaurentRing.ModifiedQConnection.ofSMul_latticeAut`). -/
def ofSMul : ModifiedQConnection K q M where
  gamma i :=
    { toFun m := ScalingLattice.of q i • m
      invFun m := (ScalingLattice.of q i)⁻¹ • m
      map_add' := smul_add _
      map_smul' f m := by simp [smul_distrib_smul]
      left_inv := inv_smul_smul _
      right_inv := smul_inv_smul _ }
  gamma_comm i j m := by
    -- Both sides are the action of the product of the standard generators `e_i` and `e_j`.
    exact (smul_smul _ _ m).trans <| (congrArg (· • m) (mul_comm _ _)).trans (smul_smul _ _ m).symm

/-- The operator `Γ_i` of `TauCeti.LaurentRing.ModifiedQConnection.ofSMul` is the action of the
standard generator `e_i`. -/
@[simp]
theorem ofSMul_gamma (i : K) (m : M) : (ofSMul K q M).gamma i m = ScalingLattice.of q i • m :=
  (rfl)

/-- The lattice action of `TauCeti.LaurentRing.ModifiedQConnection.ofSMul` is the given action. -/
@[simp]
theorem ofSMul_latticeAut (a : ScalingLattice K q) (m : M) :
    (ofSMul K q M).latticeAut a m = a • m := by
  rw [← latticeAut_unique _ (DistribMulAction.toModuleAut ℤ M) fun i m ↦ rfl]
  simp

end ofSMul

end ModifiedQConnection

/-! ### The category of modified `q`-connections -/

variable (K q) in
/-- The category of **modified `q`-connections** on modules over the Laurent ring
`C = B[x_i^{±1} : i ∈ K]`: an object is a `C`-module with a modified `q`-connection, and a morphism
is a `C`-linear map intertwining the operators `Γ_i`. It is equivalent to the category of left
modules over the skew group ring `C ⋊ ℤ^(K)`
(`TauCeti.LaurentRing.ModifiedQConnectionCat.equivalenceModuleSkewMonoidAlgebra`). -/
structure ModifiedQConnectionCat where
  /-- The underlying type. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module (LaurentRing B K) carrier]
  /-- The modified `q`-connection. -/
  conn : ModifiedQConnection K q carrier

attribute [instance] ModifiedQConnectionCat.isAddCommGroup ModifiedQConnectionCat.isModule

namespace ModifiedQConnectionCat

instance : CoeSort (ModifiedQConnectionCat.{v} K q) (Type v) :=
  ⟨carrier⟩

attribute [coe] carrier

variable (K q) in
/-- The object of the category of modified `q`-connections given by the modified `q`-connection
`Γ` on the `C`-module `M`. -/
abbrev of (M : Type v) [AddCommGroup M] [Module (LaurentRing B K) M]
    (Γ : ModifiedQConnection K q M) : ModifiedQConnectionCat.{v} K q :=
  ⟨M, Γ⟩

@[simp]
theorem coe_of (M : Type v) [AddCommGroup M] [Module (LaurentRing B K) M]
    (Γ : ModifiedQConnection K q M) : (of K q M Γ : Type v) = M :=
  rfl

@[simp]
theorem of_conn (M : Type v) [AddCommGroup M] [Module (LaurentRing B K) M]
    (Γ : ModifiedQConnection K q M) : (of K q M Γ).conn = Γ :=
  rfl

/-- The lattice of integer coordinate scalings acts on a modified `q`-connection by
`a • m = Γ^a m`. -/
instance (X : ModifiedQConnectionCat.{v} K q) : DistribMulAction (ScalingLattice K q) X :=
  DistribMulAction.compHom X X.conn.latticeAut

theorem smul_def (X : ModifiedQConnectionCat.{v} K q) (a : ScalingLattice K q) (x : X) :
    a • x = X.conn.latticeAut a x :=
  (rfl)

/-- The action of the lattice on a modified `q`-connection is semilinear over the integer
coordinate scalings. -/
instance (X : ModifiedQConnectionCat.{v} K q) :
    SMulDistribClass (ScalingLattice K q) (LaurentRing B K) X :=
  ⟨X.conn.latticeAut_smul⟩

/-- A morphism of modified `q`-connections: a `C`-linear map intertwining the operators `Γ_i`. -/
structure Hom (X Y : ModifiedQConnectionCat.{v} K q) where
  /-- The underlying `C`-linear map. -/
  hom : X →ₗ[LaurentRing B K] Y
  /-- The underlying map intertwines the operators `Γ_i`. -/
  comm (i : K) (x : X) : hom (X.conn.gamma i x) = Y.conn.gamma i (hom x)

attribute [simp] Hom.comm

instance : Category (ModifiedQConnectionCat.{v} K q) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun _ _ ↦ by simp⟩

/-- Two morphisms of modified `q`-connections agree when their underlying linear maps agree. -/
@[ext]
theorem hom_ext {X Y : ModifiedQConnectionCat.{v} K q} {f g : X ⟶ Y} (h : f.hom = g.hom) :
    f = g := by
  cases f; cases g; congr

@[simp]
theorem id_hom (X : ModifiedQConnectionCat.{v} K q) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem comp_hom {X Y Z : ModifiedQConnectionCat.{v} K q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  (rfl)

/-- The morphism of modified `q`-connections given by a `C`-linear map intertwining the
operators `Γ_i`. -/
abbrev homMk {X Y : ModifiedQConnectionCat.{v} K q} (f : X →ₗ[LaurentRing B K] Y)
    (hf : ∀ (i : K) (x : X), f (X.conn.gamma i x) = Y.conn.gamma i (f x)) : X ⟶ Y :=
  ⟨f, hf⟩

/-- The isomorphism of modified `q`-connections given by a `C`-linear equivalence intertwining the
operators `Γ_i`. -/
def isoMk {X Y : ModifiedQConnectionCat.{v} K q} (e : X ≃ₗ[LaurentRing B K] Y)
    (he : ∀ (i : K) (x : X), e (X.conn.gamma i x) = Y.conn.gamma i (e x)) : X ≅ Y where
  hom := homMk e.toLinearMap he
  inv := homMk e.symm.toLinearMap fun i y ↦ e.injective (by simp [he])
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
theorem isoMk_hom_hom {X Y : ModifiedQConnectionCat.{v} K q} (e : X ≃ₗ[LaurentRing B K] Y)
    (he : ∀ (i : K) (x : X), e (X.conn.gamma i x) = Y.conn.gamma i (e x)) :
    (isoMk e he).hom.hom = e.toLinearMap :=
  (rfl)

@[simp]
theorem isoMk_inv_hom {X Y : ModifiedQConnectionCat.{v} K q} (e : X ≃ₗ[LaurentRing B K] Y)
    (he : ∀ (i : K) (x : X), e (X.conn.gamma i x) = Y.conn.gamma i (e x)) :
    (isoMk e he).inv.hom = e.symm.toLinearMap :=
  (rfl)

/-- A morphism of modified `q`-connections commutes with the action of the lattice of integer
coordinate scalings. -/
@[simp]
theorem hom_smul {X Y : ModifiedQConnectionCat.{v} K q} (f : X ⟶ Y) (a : ScalingLattice K q)
    (x : X) : f.hom (a • x) = a • f.hom x :=
  X.conn.map_latticeAut Y.conn f.hom f.comm a x

/-! ### Modified `q`-connections as equivariant modules -/

variable (K q) in
-- Exposed so that the equivariant module has the modified `q`-connection as its underlying type.
/-- The functor from modified `q`-connections to `ℤ^(K)`-equivariant `C`-modules, letting the
lattice act by `a • m = Γ^a m`. -/
@[expose]
def toEquivariantModuleCat : ModifiedQConnectionCat.{v} K q ⥤
    EquivariantModuleCat.{v} (LaurentRing B K) (ScalingLattice K q) where
  obj X := EquivariantModuleCat.of _ _ X
  map f := EquivariantModuleCat.homMk f.hom (hom_smul f)

@[simp]
theorem toEquivariantModuleCat_obj (X : ModifiedQConnectionCat.{v} K q) :
    (toEquivariantModuleCat K q).obj X = EquivariantModuleCat.of _ _ X :=
  (rfl)

/-- On the equivariant module of a modified `q`-connection the lattice acts by `a • m = Γ^a m`. -/
@[simp]
theorem toEquivariantModuleCat_obj_smul (X : ModifiedQConnectionCat.{v} K q)
    (a : ScalingLattice K q) (x : (toEquivariantModuleCat K q).obj X) :
    a • x = X.conn.latticeAut a x :=
  (rfl)

@[simp]
theorem toEquivariantModuleCat_map_hom {X Y : ModifiedQConnectionCat.{v} K q} (f : X ⟶ Y) :
    ((toEquivariantModuleCat K q).map f).hom = f.hom :=
  (rfl)

variable (K q) in
-- Exposed so that the modified `q`-connection has the equivariant module as its underlying type.
/-- The functor from `ℤ^(K)`-equivariant `C`-modules to modified `q`-connections, sending an
equivariant module to its modified `q`-connection `Γ_i = e_i • -`
(`TauCeti.LaurentRing.ModifiedQConnection.ofSMul`); a morphism of equivariant modules intertwines
the `Γ_i`, since `Γ_i` is the action of the standard generator `e_i`. -/
@[expose]
def ofEquivariantModuleCat :
    EquivariantModuleCat.{v} (LaurentRing B K) (ScalingLattice K q) ⥤
      ModifiedQConnectionCat.{v} K q where
  obj Y := of K q Y (ModifiedQConnection.ofSMul K q Y)
  map g := homMk g.hom fun i y ↦ by simp

@[simp]
theorem ofEquivariantModuleCat_obj
    (Y : EquivariantModuleCat.{v} (LaurentRing B K) (ScalingLattice K q)) :
    (ofEquivariantModuleCat K q).obj Y = of K q Y (ModifiedQConnection.ofSMul K q Y) :=
  (rfl)

@[simp]
theorem ofEquivariantModuleCat_map_hom
    {Y Y' : EquivariantModuleCat.{v} (LaurentRing B K) (ScalingLattice K q)} (g : Y ⟶ Y') :
    ((ofEquivariantModuleCat K q).map g).hom = g.hom :=
  (rfl)

variable (K q) in
-- Exposed so that the components of the unit and counit have the named functors' objects as
-- their types, and are stated to be identity maps below.
/-- **Modified `q`-connections are `ℤ^(K)`-equivariant modules.** The category of modified
`q`-connections on modules over the Laurent ring `C` is equivalent to the category of `C`-modules
with an action of the lattice of integer coordinate scalings that is semilinear over the scalings:
a modified `q`-connection gives the action `a ↦ Γ^a`
(`TauCeti.LaurentRing.ModifiedQConnectionCat.toEquivariantModuleCat`), and an action gives the
operators `Γ_i = e_i • -` (`TauCeti.LaurentRing.ModifiedQConnectionCat.ofEquivariantModuleCat`).
The unit and counit are the identity maps: `Γ^(e_i) = Γ_i`
(`TauCeti.LaurentRing.ModifiedQConnection.latticeAut_of`), and the lattice action of `e_i • -` is
the given action (`TauCeti.LaurentRing.ModifiedQConnection.ofSMul_latticeAut`). -/
@[expose]
def equivalenceEquivariantModuleCat : ModifiedQConnectionCat.{v} K q ≌
    EquivariantModuleCat.{v} (LaurentRing B K) (ScalingLattice K q) where
  functor := toEquivariantModuleCat K q
  inverse := ofEquivariantModuleCat K q
  -- The tactic block elaborates the proof privately, where `ofSMul` unfolds to `e_i • -`.
  unitIso := NatIso.ofComponents
    (fun X ↦ isoMk (LinearEquiv.refl _ X) fun i x ↦ by exact (X.conn.latticeAut_of i x).symm)
    fun _ ↦ by ext; rfl
  counitIso := NatIso.ofComponents
    (fun Y ↦
      { hom := EquivariantModuleCat.homMk LinearMap.id fun a y ↦
          ModifiedQConnection.ofSMul_latticeAut (M := Y) a y
        inv := EquivariantModuleCat.homMk LinearMap.id fun a y ↦
          (ModifiedQConnection.ofSMul_latticeAut (M := Y) a y).symm
        hom_inv_id := by ext; rfl
        inv_hom_id := by ext; rfl })
    fun _ ↦ by ext; rfl
  functor_unitIso_comp _ := by ext; rfl

@[simp]
theorem equivalenceEquivariantModuleCat_functor :
    (equivalenceEquivariantModuleCat.{v} K q).functor = toEquivariantModuleCat K q :=
  (rfl)

@[simp]
theorem equivalenceEquivariantModuleCat_inverse :
    (equivalenceEquivariantModuleCat.{v} K q).inverse = ofEquivariantModuleCat K q :=
  (rfl)

@[simp]
theorem equivalenceEquivariantModuleCat_unitIso_hom_app_hom (X : ModifiedQConnectionCat.{v} K q) :
    ((equivalenceEquivariantModuleCat K q).unitIso.hom.app X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem equivalenceEquivariantModuleCat_unitIso_inv_app_hom (X : ModifiedQConnectionCat.{v} K q) :
    ((equivalenceEquivariantModuleCat K q).unitIso.inv.app X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem equivalenceEquivariantModuleCat_counitIso_hom_app_hom
    (Y : EquivariantModuleCat.{v} (LaurentRing B K) (ScalingLattice K q)) :
    ((equivalenceEquivariantModuleCat K q).counitIso.hom.app Y).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem equivalenceEquivariantModuleCat_counitIso_inv_app_hom
    (Y : EquivariantModuleCat.{v} (LaurentRing B K) (ScalingLattice K q)) :
    ((equivalenceEquivariantModuleCat K q).counitIso.inv.app Y).hom = LinearMap.id :=
  (rfl)

instance : (toEquivariantModuleCat.{v} K q).IsEquivalence :=
  (equivalenceEquivariantModuleCat K q).isEquivalence_functor

instance : (ofEquivariantModuleCat.{v} K q).IsEquivalence :=
  (equivalenceEquivariantModuleCat K q).isEquivalence_inverse

/-! ### Modified `q`-connections as modules over the skew group ring -/

variable (K q) in
/-- **Torus descent for modified `q`-connections.** The category of modified `q`-connections on
modules over the Laurent ring `C` is equivalent to the category of left modules over the skew group
ring `C ⋊ ℤ^(K)` of the lattice of integer coordinate scalings, on which `single a f` acts by
`m ↦ f • Γ^a m` (`TauCeti.LaurentRing.ModifiedQConnectionCat.single_smul`). -/
def equivalenceModuleSkewMonoidAlgebra : ModifiedQConnectionCat.{v} K q ≌
    ModuleCat.{v} (SkewMonoidAlgebra (LaurentRing B K) (ScalingLattice K q)) :=
  (equivalenceEquivariantModuleCat K q).trans
    (EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra _ _)

@[simp]
theorem equivalenceModuleSkewMonoidAlgebra_functor :
    (equivalenceModuleSkewMonoidAlgebra.{v} K q).functor =
      toEquivariantModuleCat K q ⋙ EquivariantModuleCat.toModuleSkewMonoidAlgebra _ _ := by
  rw [equivalenceModuleSkewMonoidAlgebra, Equivalence.trans_functor,
    equivalenceEquivariantModuleCat_functor,
    EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra_functor]

@[simp]
theorem equivalenceModuleSkewMonoidAlgebra_inverse :
    (equivalenceModuleSkewMonoidAlgebra.{v} K q).inverse =
      EquivariantModuleCat.ofModuleSkewMonoidAlgebra _ _ ⋙ ofEquivariantModuleCat K q := by
  rw [equivalenceModuleSkewMonoidAlgebra, Equivalence.trans_inverse,
    equivalenceEquivariantModuleCat_inverse,
    EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra_inverse]

/-- On the module over the skew group ring `C ⋊ ℤ^(K)` attached to a modified `q`-connection,
`single a f` acts by `m ↦ f • Γ^a m`. -/
theorem single_smul (X : ModifiedQConnectionCat.{v} K q) (a : ScalingLattice K q)
    (f : LaurentRing B K) (x : (toEquivariantModuleCat K q).obj X) :
    SkewMonoidAlgebra.single a f • x = f • X.conn.latticeAut a x :=
  EquivariantModuleCat.single_smul _ a f x

end ModifiedQConnectionCat

end LaurentRing

end TauCeti
