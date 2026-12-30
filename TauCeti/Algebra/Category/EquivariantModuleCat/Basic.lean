/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.Algebra.GroupAction.QuotientAddGroup
public import TauCeti.Algebra.SkewMonoidAlgebra.Action
import TauCeti.RepresentationTheory.Semilinear.Schur

/-!
# Equivariant modules and modules over the skew monoid algebra

Let a monoid `Γ` act on a ring `A` by ring endomorphisms (`MulSemiringAction Γ A`). A
*`Γ`-equivariant `A`-module* is an `A`-module `M` with a distributive action of `Γ` satisfying
`g • (a • m) = (g • a) • (g • m)`, Mathlib's `SMulDistribClass Γ A M`; its morphisms are the
`A`-linear maps commuting with the action of `Γ`. They form the category
`TauCeti.EquivariantModuleCat A Γ`.

The *skew monoid algebra* `A ⋊ Γ` is Mathlib's `SkewMonoidAlgebra A Γ`, with multiplication
`single g a * single h b = single (g * h) (a * g • b)`. This file proves that equivariant modules
are exactly the left modules over `A ⋊ Γ`:

* an equivariant module `M` is an `A ⋊ Γ`-module by `single g a • m = a • g • m`;
* conversely a left `A ⋊ Γ`-module `M` is an `A`-module through `a ↦ single 1 a` and carries an
  action of `Γ` through `g ↦ single g 1`; the identity
  `single g 1 * single 1 a = single 1 (g • a) * single g 1` is the compatibility
  `g • (a • m) = (g • a) • (g • m)`.

These two constructions are inverse equivalences of categories
`TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`. For the trivial action of `Γ`
on a commutative ring `k`, `k ⋊ Γ` is the monoid algebra `k[Γ]` and an equivariant module is a
representation of `Γ`; the construction follows Mathlib's equivalence between representations
and `k[Γ]`-modules, `Rep.equivalenceModuleMonoidAlgebra`.

## Main definitions

* `TauCeti.EquivariantModuleCat A Γ`: the category of `Γ`-equivariant `A`-modules.
* The `Module (SkewMonoidAlgebra A Γ)` instance on an equivariant module, through the action
  `SkewMonoidAlgebra.toAddMonoidEnd` of `A ⋊ Γ`.
* `TauCeti.EquivariantModuleCat.ofModule`: a module over `A ⋊ Γ` as an equivariant module, with
  `TauCeti.EquivariantModuleCat.ofModuleAddEquiv` its identification with the module.
* `TauCeti.EquivariantModuleCat.toModuleSkewMonoidAlgebra`: the functor to modules over `A ⋊ Γ`.
* `TauCeti.EquivariantModuleCat.ofModuleSkewMonoidAlgebra`: the functor from modules over `A ⋊ Γ`.
* `TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`: the equivalence of categories
  between equivariant `A`-modules and left modules over `A ⋊ Γ`.
* `TauCeti.EquivariantModuleCat.submodule` gives a stable submodule the restricted action.
  The inclusion is `TauCeti.EquivariantModuleCat.subtype`. A morphism with image in the submodule
  factors through this inclusion via `TauCeti.EquivariantModuleCat.codRestrict`.
* `TauCeti.EquivariantModuleCat.quotient`: the quotient of an equivariant module by a stable
  submodule, with projection `TauCeti.EquivariantModuleCat.mkQ` and its universal property
  `TauCeti.EquivariantModuleCat.liftQ`.
* `TauCeti.EquivariantModuleCat.directSum`: the direct sum of a family of equivariant modules, with
  the componentwise action, the inclusions `TauCeti.EquivariantModuleCat.directSum.ι` of the
  summands and the universal property `TauCeti.EquivariantModuleCat.directSum.desc`.

## Main results

* `TauCeti.EquivariantModuleCat.single_smul`: `single g a • m = a • g • m`.
* `TauCeti.EquivariantModuleCat.ofModuleAddEquiv_smul_eq_single_one_smul` and
  `TauCeti.EquivariantModuleCat.ofModuleAddEquiv_smul_eq_of_smul`: on a module over `A ⋊ Γ`, `a`
  acts by `single 1 a` and `g` by `single g 1`.

## References

* I. Reiten and C. Riedtmann, *Skew group algebras in the representation theory of Artin
  algebras*, J. Algebra 92 (1985), 224–282.
-/

public noncomputable section

open CategoryTheory

universe t v u w

namespace TauCeti

variable (A : Type u) (Γ : Type w) [Ring A] [Monoid Γ] [MulSemiringAction Γ A]

/-- A *`Γ`-equivariant `A`-module*: an `A`-module with a distributive action of `Γ` satisfying
`g • (a • m) = (g • a) • (g • m)`. With the `A`-linear maps commuting with `Γ` as morphisms these
form a category, equivalent to the category of left modules over the skew monoid algebra
`SkewMonoidAlgebra A Γ` (`TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`). -/
structure EquivariantModuleCat where
  /-- The underlying type. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module A carrier]
  [isDistribMulAction : DistribMulAction Γ carrier]
  [isSMulDistribClass : SMulDistribClass Γ A carrier]

attribute [instance] EquivariantModuleCat.isAddCommGroup EquivariantModuleCat.isModule
  EquivariantModuleCat.isDistribMulAction EquivariantModuleCat.isSMulDistribClass

namespace EquivariantModuleCat

variable {A Γ}

instance : CoeSort (EquivariantModuleCat.{v} A Γ) (Type v) :=
  ⟨carrier⟩

attribute [coe] carrier

variable (A Γ) in
/-- The equivariant module with underlying type `M`. -/
abbrev of (M : Type v) [AddCommGroup M] [Module A M] [DistribMulAction Γ M]
    [SMulDistribClass Γ A M] : EquivariantModuleCat.{v} A Γ :=
  ⟨M⟩

@[simp]
theorem coe_of (M : Type v) [AddCommGroup M] [Module A M] [DistribMulAction Γ M]
    [SMulDistribClass Γ A M] : (of A Γ M : Type v) = M :=
  rfl

/-- A morphism of equivariant modules: an `A`-linear map commuting with the action of `Γ`. -/
structure Hom (X Y : EquivariantModuleCat.{v} A Γ) where
  /-- The underlying `A`-linear map. -/
  hom : X →ₗ[A] Y
  /-- The underlying map commutes with the action of `Γ`. -/
  comm (g : Γ) (x : X) : hom (g • x) = g • hom x

attribute [simp] Hom.comm

instance : Category (EquivariantModuleCat.{v} A Γ) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun _ _ ↦ by simp⟩

/-- Two morphisms of equivariant modules agree when their underlying linear maps agree. -/
@[ext]
theorem hom_ext {X Y : EquivariantModuleCat.{v} A Γ} {f g : X ⟶ Y} (h : f.hom = g.hom) :
    f = g := by
  cases f; cases g; congr

@[simp]
theorem id_hom (X : EquivariantModuleCat.{v} A Γ) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem comp_hom {X Y Z : EquivariantModuleCat.{v} A Γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  (rfl)

/-- The morphism of equivariant modules given by an `A`-linear map commuting with `Γ`. -/
abbrev homMk {X Y : EquivariantModuleCat.{v} A Γ} (f : X →ₗ[A] Y)
    (hf : ∀ (g : Γ) (x : X), f (g • x) = g • f x) : X ⟶ Y :=
  ⟨f, hf⟩

/-- The isomorphism of equivariant modules given by an `A`-linear equivalence commuting with
`Γ`. -/
def isoMk {X Y : EquivariantModuleCat.{v} A Γ} (e : X ≃ₗ[A] Y)
    (he : ∀ (g : Γ) (x : X), e (g • x) = g • e x) : X ≅ Y where
  hom := homMk e.toLinearMap he
  inv := homMk e.symm.toLinearMap fun g y ↦ e.injective (by simp [he])
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
theorem isoMk_hom_hom {X Y : EquivariantModuleCat.{v} A Γ} (e : X ≃ₗ[A] Y)
    (he : ∀ (g : Γ) (x : X), e (g • x) = g • e x) : (isoMk e he).hom.hom = e.toLinearMap :=
  (rfl)

@[simp]
theorem isoMk_inv_hom {X Y : EquivariantModuleCat.{v} A Γ} (e : X ≃ₗ[A] Y)
    (he : ∀ (g : Γ) (x : X), e (g • x) = g • e x) : (isoMk e he).inv.hom = e.symm.toLinearMap :=
  (rfl)

/-! ### Stable submodules -/

/-- The kernel of an equivariant map is stable under the action. -/
theorem Hom.smul_mem_ker {X Y : EquivariantModuleCat.{v} A Γ} (f : X ⟶ Y)
    (g : Γ) (x : X) (hx : x ∈ LinearMap.ker f.hom) : g • x ∈ LinearMap.ker f.hom :=
  LinearMap.smul_mem_ker_of_equivariant f.hom f.comm g hx

section Submodule

variable (X : EquivariantModuleCat.{v} A Γ) (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N)

/-- A stable submodule with the restricted action. The exposed carrier is the usual subtype. -/
@[expose]
def submodule (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) : EquivariantModuleCat.{v} A Γ :=
  letI : DistribMulAction Γ N := N.toAddSubgroup.restrictDistribMulAction hN
  haveI : SMulDistribClass Γ A N :=
    ⟨fun g a x ↦ Subtype.ext (smul_distrib_smul g a x.val)⟩
  of A Γ N

/-- The equivariant inclusion of a stable submodule. -/
def subtype : X.submodule N hN ⟶ X :=
  homMk N.subtype fun g x ↦ N.toAddSubgroup.restrictDistribMulAction_coe_smul hN g x

/-- The inclusion acts by the underlying subtype projection. -/
theorem subtype_hom_apply (x : X.submodule N hN) :
    (X.subtype N hN).hom x = (x : N).val := (rfl)

/-- The inclusion of a stable submodule is injective. -/
theorem subtype_hom_injective : Function.Injective (X.subtype N hN).hom := by
  intro x y h
  rw [subtype_hom_apply, subtype_hom_apply] at h
  exact Subtype.ext h

instance : Mono (X.subtype N hN) where
  right_cancellation _ _ h := hom_ext <|
    (LinearMap.cancel_left (X.subtype_hom_injective N hN)).1 congr(($h).hom)

variable {X} {Y : EquivariantModuleCat.{v} A Γ} (f : Y ⟶ X) (hf : ∀ y, f.hom y ∈ N)

/-- Corestrict an equivariant map whose image lies in a stable submodule. -/
def codRestrict : Y ⟶ X.submodule N hN :=
  homMk (f.hom.codRestrict N hf) fun g y ↦ Subtype.ext (f.comm g y)

/-- The underlying value of a corestriction is the original value. -/
theorem codRestrict_hom_apply (y : Y) :
    ((codRestrict N hN f hf).hom y : N).val = f.hom y := (rfl)

/-- The corestriction followed by the inclusion evaluates as the original map. -/
@[simp]
theorem subtype_codRestrict_apply (y : Y) :
    (X.subtype N hN).hom ((codRestrict N hN f hf).hom y) = f.hom y := (rfl)

/-- Composing a corestriction with the inclusion recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem codRestrict_subtype : codRestrict N hN f hf ≫ X.subtype N hN = f :=
  hom_ext (LinearMap.ext (subtype_codRestrict_apply N hN f hf))

end Submodule

/-! ### Quotients and direct sums -/

-- The bodies of `quotient` and `directSum` are exposed so that their underlying modules are the
-- quotient and the direct sum of the underlying modules. They are not abbreviations, because the
-- action of `Γ` is found through the equivariant module and not on the bare quotient or direct sum.
/-- The quotient of an equivariant module by a submodule stable under the action of `Γ`, with
`g • [x] = [g • x]`. -/
@[expose]
def quotient (X : EquivariantModuleCat.{v} A Γ) (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) : EquivariantModuleCat.{v} A Γ :=
  -- The quotient by a submodule is the quotient by its underlying additive subgroup.
  letI : DistribMulAction Γ (X ⧸ N) := N.toAddSubgroup.quotientDistribMulAction hN
  haveI : SMulDistribClass Γ A (X ⧸ N) := ⟨fun g a x ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x
    exact congrArg (Submodule.Quotient.mk (p := N)) (smul_distrib_smul g a x)⟩
  of A Γ (X ⧸ N)

/-- The action on the quotient by a stable submodule is `g • [x] = [g • x]`. -/
@[simp]
theorem quotient_smul_mk (X : EquivariantModuleCat.{v} A Γ) (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) (g : Γ) (x : X) :
    g • (show X.quotient N hN from Submodule.Quotient.mk x) = Submodule.Quotient.mk (g • x) :=
  (rfl)

/-- The projection of an equivariant module onto its quotient by a stable submodule. -/
def mkQ (X : EquivariantModuleCat.{v} A Γ) (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) : X ⟶ X.quotient N hN :=
  homMk N.mkQ fun g x ↦ (X.quotient_smul_mk N hN g x).symm

/-- The projection onto the quotient by a stable submodule sends an element to its class. -/
@[simp]
theorem mkQ_hom_apply (X : EquivariantModuleCat.{v} A Γ) (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) (x : X) :
    (X.mkQ N hN).hom x = Submodule.Quotient.mk x :=
  (rfl)

theorem mkQ_hom_surjective (X : EquivariantModuleCat.{v} A Γ) (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) : Function.Surjective (X.mkQ N hN).hom :=
  N.mkQ_surjective

instance (X : EquivariantModuleCat.{v} A Γ) (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) : Epi (X.mkQ N hN) where
  left_cancellation _ _ h := hom_ext <|
    (LinearMap.cancel_right (X.mkQ_hom_surjective N hN)).1 congr(($h).hom)

/-- A morphism of equivariant modules that vanishes on a stable submodule descends to the
quotient. -/
def liftQ {X Y : EquivariantModuleCat.{v} A Γ} (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) (f : X ⟶ Y) (hf : N ≤ LinearMap.ker f.hom) :
    X.quotient N hN ⟶ Y :=
  homMk (N.liftQ f.hom hf) fun g x ↦ by
    obtain ⟨x, rfl⟩ := X.mkQ_hom_surjective N hN x
    exact (N.liftQ_apply f.hom (g • x)).trans <|
      (f.comm g x).trans (congrArg (g • ·) (N.liftQ_apply f.hom x).symm)

@[simp]
theorem liftQ_hom_mk {X Y : EquivariantModuleCat.{v} A Γ} (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) (f : X ⟶ Y) (hf : N ≤ LinearMap.ker f.hom) (x : X) :
    (liftQ N hN f hf).hom (Submodule.Quotient.mk x : X ⧸ N) = f.hom x :=
  (rfl)

@[reassoc (attr := simp)]
theorem mkQ_liftQ {X Y : EquivariantModuleCat.{v} A Γ} (N : Submodule A X)
    (hN : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) (f : X ⟶ Y) (hf : N ≤ LinearMap.ker f.hom) :
    X.mkQ N hN ≫ liftQ N hN f hf = f :=
  hom_ext (N.liftQ_mkQ f.hom hf)

open DirectSum in
/-- The direct sum of a family of equivariant modules, on which `Γ` acts componentwise. -/
@[expose]
def directSum {ι : Type t} (X : ι → EquivariantModuleCat.{v} A Γ) :
    EquivariantModuleCat.{max t v} A Γ :=
  -- The direct sum is the type of finitely supported dependent functions.
  letI : DistribMulAction Γ (⨁ i, X i) := inferInstanceAs (DistribMulAction Γ (Π₀ i, X i))
  haveI : SMulDistribClass Γ A (⨁ i, X i) := ⟨fun g a x ↦
    DFinsupp.ext fun i ↦ smul_distrib_smul g a (x i)⟩
  of A Γ (⨁ i, X i)

/-- The projections of a direct sum of equivariant modules commute with the action of `Γ`. -/
@[simp]
theorem directSum_component_smul {ι : Type t} (X : ι → EquivariantModuleCat.{v} A Γ) (i : ι)
    (g : Γ) (x : directSum X) :
    DirectSum.component A ι (fun i ↦ X i) i (g • x) =
      g • DirectSum.component A ι (fun i ↦ X i) i x :=
  (rfl)

/-- The inclusions of the summands of a direct sum of equivariant modules commute with the action
of `Γ`. -/
@[simp]
theorem directSum_smul_lof {ι : Type t} [DecidableEq ι] (X : ι → EquivariantModuleCat.{v} A Γ)
    (i : ι) (g : Γ) (x : X i) :
    g • (show directSum X from DirectSum.lof A ι (fun i ↦ X i) i x) =
      DirectSum.lof A ι (fun i ↦ X i) i (g • x) :=
  (DFinsupp.single_smul (β := fun i ↦ X i) g x).symm

-- A morphism has source and target in the same universe, so from here on the universe of the
-- summands contains that of the index type.
/-- The inclusion of a summand in a direct sum of equivariant modules. -/
def directSum.ι {ι : Type t} [DecidableEq ι] (X : ι → EquivariantModuleCat.{max t v} A Γ) (i : ι) :
    X i ⟶ directSum.{t, max t v} X :=
  homMk (DirectSum.lof A ι (fun i ↦ X i) i) fun g x ↦ (directSum_smul_lof X i g x).symm

@[simp]
theorem directSum.ι_hom_apply {ι : Type t} [DecidableEq ι]
    (X : ι → EquivariantModuleCat.{max t v} A Γ) (i : ι) (x : X i) :
    (directSum.ι.{t, v} X i).hom x = DirectSum.lof A ι (fun i ↦ X i) i x :=
  (rfl)

/-- Two morphisms out of a direct sum of equivariant modules agree when they agree on the
summands. -/
@[ext]
theorem directSum.hom_ext {ι : Type t} [DecidableEq ι]
    {X : ι → EquivariantModuleCat.{max t v} A Γ} {Y : EquivariantModuleCat.{max t v} A Γ}
    {f g : directSum.{t, max t v} X ⟶ Y}
    (h : ∀ i, directSum.ι.{t, v} X i ≫ f = directSum.ι.{t, v} X i ≫ g) : f = g :=
  EquivariantModuleCat.hom_ext <| DirectSum.linearMap_ext A fun i ↦ congr(($(h i)).hom)

/-- The morphism out of a direct sum of equivariant modules given by morphisms out of the
summands. -/
def directSum.desc {ι : Type t} [DecidableEq ι] {X : ι → EquivariantModuleCat.{max t v} A Γ}
    {Y : EquivariantModuleCat.{max t v} A Γ} (f : ∀ i, X i ⟶ Y) :
    directSum.{t, max t v} X ⟶ Y :=
  homMk (DirectSum.toModule A ι Y fun i ↦ (f i).hom) fun g x ↦ by
    let φ : directSum.{t, max t v} X →ₗ[A] Y := DirectSum.toModule A ι Y fun i ↦ (f i).hom
    have hφ (i : ι) (x : X i) : φ (DirectSum.lof A ι (fun i ↦ X i) i x) = (f i).hom x :=
      DirectSum.toModule_lof (φ := fun i ↦ (f i).hom) A i x
    -- Both sides are additive in `x`, so it suffices to compare them on the summands.
    have h : φ.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom (directSum.{t, max t v} X) g) =
        (DistribSMul.toAddMonoidHom Y g).comp φ.toAddMonoidHom :=
      DirectSum.addHom_ext fun i x ↦ (congrArg φ (directSum_smul_lof X i g x)).trans <|
        (hφ i (g • x)).trans <| ((f i).comm g x).trans (congrArg (g • ·) (hφ i x).symm)
    exact DFunLike.congr_fun h x

@[simp]
theorem directSum.desc_hom_lof {ι : Type t} [DecidableEq ι]
    {X : ι → EquivariantModuleCat.{max t v} A Γ} {Y : EquivariantModuleCat.{max t v} A Γ}
    (f : ∀ i, X i ⟶ Y) (i : ι) (x : X i) :
    (directSum.desc.{t, v} f).hom (DirectSum.lof A ι (fun i ↦ X i) i x) = (f i).hom x :=
  DirectSum.toModule_lof (φ := fun i ↦ (f i).hom) A i x

@[reassoc (attr := simp)]
theorem directSum.ι_desc {ι : Type t} [DecidableEq ι]
    {X : ι → EquivariantModuleCat.{max t v} A Γ} {Y : EquivariantModuleCat.{max t v} A Γ}
    (f : ∀ i, X i ⟶ Y) (i : ι) :
    directSum.ι.{t, v} X i ≫ directSum.desc.{t, v} f = f i :=
  EquivariantModuleCat.hom_ext <| LinearMap.ext fun x ↦ directSum.desc_hom_lof f i x

variable (A Γ) in
/-- Forget the action of `Γ`, retaining the underlying `A`-module and linear maps. -/
-- Keep the carrier visible so that maps into and out of the underlying module apply to elements.
@[expose, simps obj map]
def forget : EquivariantModuleCat.{v} A Γ ⥤ ModuleCat.{v} A where
  obj X := ModuleCat.of A X
  map f := ModuleCat.ofHom f.hom

instance : (forget.{v} A Γ).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-! ### Equivariant modules as modules over the skew monoid algebra -/

/-- An equivariant module is a left module over the skew monoid algebra `A ⋊ Γ`, with
`single g a • x = a • g • x` (`TauCeti.EquivariantModuleCat.single_smul`). -/
instance (X : EquivariantModuleCat.{v} A Γ) : Module (SkewMonoidAlgebra A Γ) X :=
  Module.compHom X (SkewMonoidAlgebra.toAddMonoidEnd X)

theorem smul_def (X : EquivariantModuleCat.{v} A Γ) (f : SkewMonoidAlgebra A Γ) (x : X) :
    f • x = SkewMonoidAlgebra.toAddMonoidEnd X f x :=
  (rfl)

/-- The action of `single g a` on an equivariant module is `x ↦ a • g • x`. -/
@[simp]
theorem single_smul (X : EquivariantModuleCat.{v} A Γ) (g : Γ) (a : A) (x : X) :
    SkewMonoidAlgebra.single g a • x = a • g • x := by
  rw [smul_def, SkewMonoidAlgebra.toAddMonoidEnd_single]

/-- The action of `A` on an equivariant module factors through `A ⋊ Γ`. -/
instance (X : EquivariantModuleCat.{v} A Γ) : IsScalarTower A (SkewMonoidAlgebra A Γ) X where
  smul_assoc a f x := by
    induction f using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | single g b => simp [SkewMonoidAlgebra.smul_single, mul_smul]
    | add f₁ f₂ h₁ h₂ => simp [smul_add, add_smul, h₁, h₂]

/-- A morphism of equivariant modules is linear over the skew monoid algebra. -/
@[simp]
theorem hom_smul {X Y : EquivariantModuleCat.{v} A Γ} (f : X ⟶ Y) (s : SkewMonoidAlgebra A Γ)
    (x : X) : f.hom (s • x) = s • f.hom x := by
  induction s using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a => simp
  | add s₁ s₂ h₁ h₂ => simp [add_smul, h₁, h₂]

variable (A Γ) in
-- Exposed so that the module over `A ⋊ Γ` has the equivariant module as its underlying type.
/-- The functor from equivariant `A`-modules to left modules over the skew monoid algebra
`A ⋊ Γ`, on which `single g a` acts by `x ↦ a • g • x`. -/
@[expose]
def toModuleSkewMonoidAlgebra :
    EquivariantModuleCat.{v} A Γ ⥤ ModuleCat.{v} (SkewMonoidAlgebra A Γ) where
  obj X := ModuleCat.of _ X
  map f := ModuleCat.ofHom
    { toFun := f.hom
      map_add' := f.hom.map_add
      map_smul' := hom_smul f }

@[simp]
theorem toModuleSkewMonoidAlgebra_obj (X : EquivariantModuleCat.{v} A Γ) :
    (toModuleSkewMonoidAlgebra A Γ).obj X = ModuleCat.of (SkewMonoidAlgebra A Γ) X :=
  (rfl)

@[simp]
theorem toModuleSkewMonoidAlgebra_map_hom_apply {X Y : EquivariantModuleCat.{v} A Γ}
    (f : X ⟶ Y) (x : X) : ((toModuleSkewMonoidAlgebra A Γ).map f).hom x = f.hom x :=
  (rfl)

/-! ### Modules over the skew monoid algebra as equivariant modules -/

variable (A Γ) in
/-- A left module over the skew monoid algebra `A ⋊ Γ` as an equivariant `A`-module: `a : A` acts
by `single 1 a` and `g : Γ` by `single g 1`. -/
def ofModule (M : Type v) [AddCommGroup M] [Module (SkewMonoidAlgebra A Γ) M] :
    EquivariantModuleCat.{v} A Γ :=
  letI : Module A M := Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (G := Γ))
  letI : DistribMulAction Γ M := DistribMulAction.compHom M (SkewMonoidAlgebra.of A Γ)
  haveI : SMulDistribClass Γ A M := ⟨fun g a m ↦ by
    -- By definition `g` acts by `single g 1` and `a` by `single 1 a`.
    change (SkewMonoidAlgebra.single g 1 : SkewMonoidAlgebra A Γ) •
        (SkewMonoidAlgebra.single 1 a : SkewMonoidAlgebra A Γ) • m =
      (SkewMonoidAlgebra.single 1 (g • a) : SkewMonoidAlgebra A Γ) •
        (SkewMonoidAlgebra.single g 1 : SkewMonoidAlgebra A Γ) • m
    simp [← mul_smul]⟩
  of A Γ M

section ofModule

variable {M : Type v} [AddCommGroup M] [Module (SkewMonoidAlgebra A Γ) M]

/-- The identity map from the equivariant module `TauCeti.EquivariantModuleCat.ofModule A Γ M` to
the module `M` over `A ⋊ Γ`, as an additive equivalence. -/
def ofModuleAddEquiv : ofModule A Γ M ≃+ M :=
  AddEquiv.refl M

/-- On a module over `A ⋊ Γ`, viewed as an equivariant module, `a : A` acts by `single 1 a`. -/
@[simp]
theorem ofModuleAddEquiv_smul_eq_single_one_smul (a : A) (m : ofModule A Γ M) :
    ofModuleAddEquiv (a • m) =
      (SkewMonoidAlgebra.single 1 a : SkewMonoidAlgebra A Γ) • ofModuleAddEquiv m :=
  (rfl)

/-- On a module over `A ⋊ Γ`, viewed as an equivariant module, `g : Γ` acts by
`SkewMonoidAlgebra.of A Γ g = single g 1`. -/
@[simp]
theorem ofModuleAddEquiv_smul_eq_of_smul (g : Γ) (m : ofModule A Γ M) :
    ofModuleAddEquiv (g • m) = SkewMonoidAlgebra.of A Γ g • ofModuleAddEquiv m :=
  (rfl)

/-- Pulled back to the equivariant module `TauCeti.EquivariantModuleCat.ofModule A Γ M`, the action
of `single g a` on a module `M` over `A ⋊ Γ` is `m ↦ a • g • m`. -/
@[simp]
theorem ofModuleAddEquiv_symm_single_smul (g : Γ) (a : A) (m : M) :
    (ofModuleAddEquiv (A := A) (Γ := Γ)).symm (SkewMonoidAlgebra.single g a • m) =
      a • g • ofModuleAddEquiv.symm m :=
  ofModuleAddEquiv.injective <| by simp [← mul_smul]

end ofModule

variable (A Γ) in
/-- The functor from left modules over the skew monoid algebra `A ⋊ Γ` to equivariant `A`-modules,
sending a module to `TauCeti.EquivariantModuleCat.ofModule`. -/
@[expose]
def ofModuleSkewMonoidAlgebra :
    ModuleCat.{v} (SkewMonoidAlgebra A Γ) ⥤ EquivariantModuleCat.{v} A Γ where
  obj M := ofModule A Γ M
  map f :=
    homMk
      { toFun m := ofModuleAddEquiv.symm (f.hom (ofModuleAddEquiv m))
        map_add' _ _ := by simp
        map_smul' _ _ := ofModuleAddEquiv.injective (by simp) }
      fun _ _ ↦ ofModuleAddEquiv.injective (by simp)

@[simp]
theorem ofModuleSkewMonoidAlgebra_obj (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    (ofModuleSkewMonoidAlgebra A Γ).obj M = ofModule A Γ M :=
  (rfl)

@[simp]
theorem ofModuleSkewMonoidAlgebra_map_hom_apply {M N : ModuleCat.{v} (SkewMonoidAlgebra A Γ)}
    (f : M ⟶ N) (m : ofModule A Γ M) :
    ofModuleAddEquiv (((ofModuleSkewMonoidAlgebra A Γ).map f).hom m) =
      f.hom (ofModuleAddEquiv m) :=
  (rfl)

/-! ### The equivalence -/

/-- The unit of `TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`: an equivariant
module is isomorphic, by the identity map, to the equivariant module obtained from its module
structure over `A ⋊ Γ`. -/
def unitIso (X : EquivariantModuleCat.{v} A Γ) : X ≅ ofModule A Γ X :=
  isoMk
    ((ofModuleAddEquiv (A := A) (Γ := Γ) (M := X)).symm.toLinearEquiv fun a x ↦
      ofModuleAddEquiv.injective (by simp))
    fun g x ↦ ofModuleAddEquiv.injective (by simp)

@[simp]
theorem unitIso_hom_hom_apply (X : EquivariantModuleCat.{v} A Γ) (x : X) :
    ofModuleAddEquiv ((unitIso X).hom.hom x) = x :=
  (rfl)

@[simp]
theorem unitIso_inv_hom_apply (X : EquivariantModuleCat.{v} A Γ) (m : ofModule A Γ X) :
    (unitIso X).inv.hom m = ofModuleAddEquiv m :=
  (rfl)

/-- The counit of `TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`: a module over
`A ⋊ Γ` is isomorphic, by the identity map, to the module over `A ⋊ Γ` obtained from its
equivariant module structure. -/
def counitIso (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    ModuleCat.of (SkewMonoidAlgebra A Γ) (ofModule A Γ M) ≅ M :=
  LinearEquiv.toModuleIso <| ofModuleAddEquiv.toLinearEquiv fun f m ↦ by
    induction f using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | single g a => simp [← mul_smul]
    | add f₁ f₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]

@[simp]
theorem counitIso_hom_hom_apply (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ))
    (m : ofModule A Γ M) : (counitIso M).hom.hom m = ofModuleAddEquiv m :=
  (rfl)

@[simp]
theorem counitIso_inv_hom_apply (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) (m : M) :
    ofModuleAddEquiv ((counitIso M).inv.hom m) = m :=
  (rfl)

variable (A Γ) in
/-- The round trip from equivariant modules through modules over `A ⋊ Γ` is the identity functor,
up to the natural isomorphism with components `TauCeti.EquivariantModuleCat.unitIso`. -/
def unitNatIso :
    𝟭 (EquivariantModuleCat.{v} A Γ) ≅
      toModuleSkewMonoidAlgebra A Γ ⋙ ofModuleSkewMonoidAlgebra A Γ :=
  NatIso.ofComponents unitIso fun _ ↦ by exact rfl

/-- The components of `unitNatIso` are those of `unitIso`. -/
@[simp]
theorem unitNatIso_hom_app (X : EquivariantModuleCat.{v} A Γ) :
    (unitNatIso A Γ).hom.app X = (unitIso X).hom :=
  (rfl)

/-- The inverse components of `unitNatIso` are those of `unitIso`. -/
@[simp]
theorem unitNatIso_inv_app (X : EquivariantModuleCat.{v} A Γ) :
    (unitNatIso A Γ).inv.app X = (unitIso X).inv :=
  (rfl)

variable (A Γ) in
/-- The round trip from modules over `A ⋊ Γ` through equivariant modules is the identity functor,
up to the natural isomorphism with components `TauCeti.EquivariantModuleCat.counitIso`. -/
def counitNatIso :
    ofModuleSkewMonoidAlgebra.{v} A Γ ⋙ toModuleSkewMonoidAlgebra A Γ ≅
      𝟭 (ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :=
  NatIso.ofComponents counitIso fun _ ↦ by exact rfl

open TauCeti TauCeti.EquivariantModuleCat in
/-- The components of `counitNatIso` are those of `counitIso`. -/
@[simp]
theorem _root_.ModuleCat.counitNatIso_hom_app (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    (counitNatIso A Γ).hom.app M = (counitIso M).hom :=
  (rfl)

open TauCeti TauCeti.EquivariantModuleCat in
/-- The inverse components of `counitNatIso` are those of `counitIso`. -/
@[simp]
theorem _root_.ModuleCat.counitNatIso_inv_app (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    (counitNatIso A Γ).inv.app M = (counitIso M).inv :=
  (rfl)

variable (A Γ) in
/-- **Equivariant modules are modules over the skew monoid algebra.** The category of
`Γ`-equivariant `A`-modules is equivalent to the category of left modules over `A ⋊ Γ`: an
equivariant module becomes an `A ⋊ Γ`-module by `single g a • x = a • g • x`, and an
`A ⋊ Γ`-module becomes equivariant through `a ↦ single 1 a` and `g ↦ single g 1`. -/
def equivalenceModuleSkewMonoidAlgebra :
    EquivariantModuleCat.{v} A Γ ≌ ModuleCat.{v} (SkewMonoidAlgebra A Γ) where
  functor := toModuleSkewMonoidAlgebra A Γ
  inverse := ofModuleSkewMonoidAlgebra A Γ
  unitIso := unitNatIso A Γ
  counitIso := counitNatIso A Γ
  functor_unitIso_comp _ := by exact rfl

@[simp]
theorem equivalenceModuleSkewMonoidAlgebra_functor :
    (equivalenceModuleSkewMonoidAlgebra.{v} A Γ).functor = toModuleSkewMonoidAlgebra A Γ :=
  (rfl)

@[simp]
theorem equivalenceModuleSkewMonoidAlgebra_inverse :
    (equivalenceModuleSkewMonoidAlgebra.{v} A Γ).inverse = ofModuleSkewMonoidAlgebra A Γ :=
  (rfl)

variable (A Γ) in
/-- The skew monoid algebra comparison as an adjunction between the named functors. -/
def adjunctionModuleSkewMonoidAlgebra :
    toModuleSkewMonoidAlgebra.{v} A Γ ⊣ ofModuleSkewMonoidAlgebra.{v} A Γ :=
  (equivalenceModuleSkewMonoidAlgebra A Γ).toAdjunction

/-- The adjunction unit at an equivariant module is the canonical round-trip comparison. -/
@[simp] theorem adjunctionModuleSkewMonoidAlgebra_unit_app
    (X : EquivariantModuleCat.{v} A Γ) :
    (adjunctionModuleSkewMonoidAlgebra A Γ).unit.app X = (unitIso X).hom :=
  (rfl)

/-- The adjunction counit at a skew monoid algebra module is the canonical round-trip comparison. -/
@[simp] theorem adjunctionModuleSkewMonoidAlgebra_counit_app
    (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    (adjunctionModuleSkewMonoidAlgebra A Γ).counit.app M = (counitIso M).hom :=
  (rfl)

variable (A Γ) in
/-- The skew monoid algebra comparison as an adjunction in the other direction: a module over
`A ⋊ Γ` as an equivariant module is also the left adjoint. -/
def adjunctionOfModuleSkewMonoidAlgebra :
    ofModuleSkewMonoidAlgebra.{v} A Γ ⊣ toModuleSkewMonoidAlgebra.{v} A Γ :=
  (equivalenceModuleSkewMonoidAlgebra A Γ).symm.toAdjunction

open TauCeti TauCeti.EquivariantModuleCat in
/-- The unit of this adjunction is the inverse of the canonical round-trip comparison. -/
@[simp] theorem _root_.ModuleCat.adjunctionOfModuleSkewMonoidAlgebra_unit_app
    (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    (adjunctionOfModuleSkewMonoidAlgebra A Γ).unit.app M = (counitIso M).inv :=
  (rfl)

/-- The counit of this adjunction is the inverse of the canonical round-trip comparison. -/
@[simp] theorem adjunctionOfModuleSkewMonoidAlgebra_counit_app
    (X : EquivariantModuleCat.{v} A Γ) :
    (adjunctionOfModuleSkewMonoidAlgebra A Γ).counit.app X = (unitIso X).inv :=
  (rfl)

instance : (toModuleSkewMonoidAlgebra.{v} A Γ).IsEquivalence := by
  rw [← equivalenceModuleSkewMonoidAlgebra_functor]
  exact (equivalenceModuleSkewMonoidAlgebra A Γ).isEquivalence_functor

instance : (ofModuleSkewMonoidAlgebra.{v} A Γ).IsEquivalence := by
  rw [← equivalenceModuleSkewMonoidAlgebra_inverse]
  exact (equivalenceModuleSkewMonoidAlgebra A Γ).isEquivalence_inverse

end EquivariantModuleCat

end TauCeti
