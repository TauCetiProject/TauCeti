/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.Basic

/-!
# Modules over the enveloping algebra of a Lie–Rinehart algebra

Let `(A, L)` be a Lie–Rinehart algebra over `R` and `M` an `A`-module. A representation of `(A, L)`
on `M` is a map of Lie algebras `ρ : L →ₗ⁅R⁆ Module.End R M` that is `A`-linear in `L` and satisfies
the Leibniz rule `ρ x (a • m) = a • ρ x m + ⁅x, a⁆ • m`; for `L = Derivation R A A` this is a
covariant derivative that respects brackets. This file proves that the representations of `(A, L)`
on `M` are the module structures on `M` over the enveloping algebra `V(A, L)` that extend the given
`A`-module structure.

The action of `L` on `A` is a representation. It makes `A` a module over `V(A, L)`, and since
`a : A` acts by multiplication, the canonical map from `A` to `V(A, L)` is injective.

## Main definitions

* `TauCeti.LieRinehartAlgebra.Representation R A L M`: representations of `(A, L)` on `M`.
* `TauCeti.LieRinehartAlgebra.Representation.toAlgHom`: the action of `V(A, L)` on `M` given by a
  representation.
* `TauCeti.LieRinehartAlgebra.Representation.moduleEquiv`: the bijection between the
  `V(A, L)`-module structures on `M` that extend its `A`-module structure and the representations of
  `(A, L)` on `M`.
* `TauCeti.LieRinehartAlgebra.Representation.finsupp`: direct sums of copies of a representation.
* `TauCeti.LieRinehartAlgebra.Representation.self`: the representation of `(A, L)` on `A`.

## Main results

* `TauCeti.LieRinehartAlgebra.Representation.map_toAlgHom`: an `A`-linear map intertwining two
  representations intertwines the induced actions of `V(A, L)`.
* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.ιAlg_injective`: `A` embeds in `V(A, L)`.

## References

* G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc.
  108 (1963), 195–222, Section 2.
-/

public section

noncomputable section

namespace TauCeti.LieRinehartAlgebra

open EnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A L M : Type*) [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- A representation of a Lie–Rinehart algebra `(A, L)` on an `A`-module `M`: an action of the Lie
algebra `L` on `M` by `R`-linear maps that is `A`-linear in `L` and satisfies the Leibniz rule for
the scalar multiplication of `A` on `M`. -/
structure Representation extends L →ₗ⁅R⁆ Module.End R M where
  /-- The action is `A`-linear in `L`. -/
  toLieHom_smul (a : A) (x : L) : toLieHom (a • x) = a • toLieHom x
  /-- The Leibniz rule. -/
  toLieHom_apply_smul (x : L) (a : A) (m : M) :
    toLieHom x (a • m) = a • toLieHom x m + ⁅x, a⁆ • m

namespace Representation

attribute [simp] toLieHom_smul toLieHom_apply_smul

variable {R A L M}

/-- A representation is determined by its underlying map of Lie algebras. -/
theorem toLieHom_injective :
    Function.Injective (toLieHom : Representation R A L M → L →ₗ⁅R⁆ Module.End R M)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- A representation is determined by its values. -/
@[ext]
theorem ext {ρ ρ' : Representation R A L M} (h : ∀ x m, ρ.toLieHom x m = ρ'.toLieHom x m) :
    ρ = ρ' :=
  toLieHom_injective (LieHom.ext fun x ↦ LinearMap.ext (h x))

/-! ## From representations to modules -/

/-- The action of the enveloping algebra `V(A, L)` on `M` given by a representation of `(A, L)`:
`a : A` acts by scalar multiplication and `x : L` acts by the representation. -/
def toAlgHom (ρ : Representation R A L M) : EnvelopingAlgebra R A L →ₐ[R] Module.End R M :=
  lift
    { algHom := Algebra.lsmul R R M
      lieHom := ρ.toLieHom
      algHom_mul_lieHom a x := by ext m; simp
      lieHom_mul_algHom_sub x a := by ext m; simp }

@[simp]
theorem toAlgHom_ιAlg (ρ : Representation R A L M) (a : A) :
    ρ.toAlgHom (ιAlg R A L a) = Algebra.lsmul R R M a :=
  lift_ιAlg _ a

@[simp]
theorem toAlgHom_ιLie (ρ : Representation R A L M) (x : L) :
    ρ.toAlgHom (ιLie R A L x) = ρ.toLieHom x :=
  lift_ιLie _ x

/-- An `A`-linear map intertwining two representations of `(A, L)` intertwines the induced
actions of the enveloping algebra `V(A, L)`. -/
theorem map_toAlgHom {N : Type*} [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (ρ : Representation R A L M) (ρ' : Representation R A L N)
    (f : M →ₗ[A] N) (hf : ∀ x m, f (ρ.toLieHom x m) = ρ'.toLieHom x (f m))
    (v : EnvelopingAlgebra R A L) (m : M) :
    f (ρ.toAlgHom v m) = ρ'.toAlgHom v (f m) := by
  induction v using EnvelopingAlgebra.induction generalizing m with
  | ιAlg a => simp [map_smul]
  | ιLie x => simp [hf x m]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | mul u v hu hv => simp only [map_mul, mul_apply_eq_comp, hu, hv]

/-- The module structure over the enveloping algebra `V(A, L)` given by a representation of
`(A, L)`. -/
abbrev module (ρ : Representation R A L M) : Module (EnvelopingAlgebra R A L) M :=
  Module.compHom M (ρ.toAlgHom : EnvelopingAlgebra R A L →+* Module.End R M)

/-- The module structure given by a representation is the one of the action `toAlgHom`. -/
theorem module_smul_def (ρ : Representation R A L M) (v : EnvelopingAlgebra R A L) (m : M) :
    letI := ρ.module
    v • m = ρ.toAlgHom v m :=
  (rfl)

/-- In the module structure given by a representation, elements of `A` act by the scalar
multiplication of `M`. -/
@[simp]
theorem module_ιAlg_smul (ρ : Representation R A L M) (a : A) (m : M) :
    letI := ρ.module
    ιAlg R A L a • m = a • m := by
  rw [module_smul_def, toAlgHom_ιAlg, Algebra.lsmul_apply]

/-- In the module structure given by a representation, elements of `L` act by the representation. -/
@[simp]
theorem module_ιLie_smul (ρ : Representation R A L M) (x : L) (m : M) :
    letI := ρ.module
    ιLie R A L x • m = ρ.toLieHom x m := by
  rw [module_smul_def, toAlgHom_ιLie]

/-! ## From modules to representations -/

section OfModule

variable [Module (EnvelopingAlgebra R A L) M]

/-- A module structure over `V(A, L)` that extends the `A`-module structure of `M` also extends its
`R`-module structure. -/
theorem isScalarTower_of_ιAlg_smul (h : ∀ (a : A) (m : M), ιAlg R A L a • m = a • m) :
    IsScalarTower R (EnvelopingAlgebra R A L) M :=
  .of_algebraMap_smul fun r m ↦ by rw [← (ιAlg R A L).commutes, h, algebraMap_smul]

/-- The representation of `(A, L)` given by a module structure over the enveloping algebra `V(A, L)`
that extends the `A`-module structure of `M`. -/
def ofModule (h : ∀ (a : A) (m : M), ιAlg R A L a • m = a • m) : Representation R A L M :=
  haveI := isScalarTower_of_ιAlg_smul h
  { toLieHom :=
      (Algebra.lsmul R R M : EnvelopingAlgebra R A L →ₐ[R] _).toLieHom.comp (ιLie R A L)
    toLieHom_smul a x := by
      ext m
      simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, Algebra.lsmul_apply,
        LinearMap.smul_apply, ← ιAlg_mul_ιLie, mul_smul, h]
    toLieHom_apply_smul x a m := by
      simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, Algebra.lsmul_apply]
      rw [← h a m, ← mul_smul, ιLie_mul_ιAlg, add_smul, mul_smul, h, h] }

@[simp]
theorem ofModule_toLieHom_apply (h : ∀ (a : A) (m : M), ιAlg R A L a • m = a • m) (x : L) (m : M) :
    (ofModule h).toLieHom x m = ιLie R A L x • m :=
  (rfl)

@[simp]
theorem toAlgHom_ofModule_apply (h : ∀ (a : A) (m : M), ιAlg R A L a • m = a • m)
    (v : EnvelopingAlgebra R A L) (m : M) : (ofModule h).toAlgHom v m = v • m := by
  have := isScalarTower_of_ιAlg_smul h
  have hlsmul : (ofModule h).toAlgHom = Algebra.lsmul R R M := by ext <;> simp [h]
  rw [hlsmul, Algebra.lsmul_apply]

end OfModule

variable (R A L M) in
/-- The module structures on `M` over the enveloping algebra `V(A, L)` that extend the given
`A`-module structure correspond to the representations of `(A, L)` on `M`. -/
def moduleEquiv :
    { _i : Module (EnvelopingAlgebra R A L) M // ∀ (a : A) (m : M), ιAlg R A L a • m = a • m } ≃
      Representation R A L M where
  toFun i := letI := i.val; ofModule i.property
  invFun ρ := ⟨ρ.module, ρ.module_ιAlg_smul⟩
  left_inv i := Subtype.ext <| Module.ext' _ _ fun v m ↦ by
    let := i.val
    exact toAlgHom_ofModule_apply i.property v m
  right_inv ρ := ext ρ.module_ιLie_smul

@[simp]
theorem moduleEquiv_apply_toLieHom_apply
    (i : { _i : Module (EnvelopingAlgebra R A L) M // ∀ (a : A) (m : M), ιAlg R A L a • m = a • m })
    (x : L) (m : M) :
    (moduleEquiv R A L M i).toLieHom x m = letI := i.val; ιLie R A L x • m :=
  (rfl)

@[simp]
theorem moduleEquiv_symm_apply_coe (ρ : Representation R A L M) :
    ((moduleEquiv R A L M).symm ρ : Module (EnvelopingAlgebra R A L) M) = ρ.module :=
  (rfl)

/-! ## Direct sums of copies of a representation -/

section Finsupp

variable (κ : Type*)

/-- The direct sum `κ →₀ M` of copies of a representation `M`, on which `L` acts componentwise. -/
protected def finsupp (ρ : Representation R A L M) : Representation R A L (κ →₀ M) where
  toFun x := Finsupp.mapRange.linearMap (ρ.toLieHom x)
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp
  map_lie' {x y} := by ext; simp [LieRing.of_associative_ring_bracket]
  toLieHom_smul a x := by ext; simp
  toLieHom_apply_smul x a m := by ext; simp

@[simp]
theorem finsupp_toLieHom_apply_apply (ρ : Representation R A L M) (x : L) (m : κ →₀ M) (k : κ) :
    (ρ.finsupp κ).toLieHom x m k = ρ.toLieHom x (m k) :=
  (rfl)

end Finsupp

/-! ## The representation on the base algebra -/

section Self

variable (R A L) [LieRinehartRing A L] [LieModule R L A]

/-- The representation of a Lie–Rinehart algebra `(A, L)` on `A` by the action of `L`. -/
protected def self : Representation R A L A where
  toLieHom := LieModule.toEnd R L A
  toLieHom_smul a x := by ext b; simp
  toLieHom_apply_smul x a b := by simp

variable {R A L}

@[simp]
theorem self_toLieHom_apply (x : L) (a : A) :
    (Representation.self R A L).toLieHom x a = ⁅x, a⁆ :=
  (rfl)

/-- In the representation of the derivations of `A` on `A`, a derivation acts as itself. -/
@[simp]
theorem self_toLieHom_derivation (δ : Derivation R A A) :
    (Representation.self R A (Derivation R A A)).toLieHom δ = (δ : A →ₗ[R] A) :=
  LinearMap.ext fun a ↦ by simp

end Self

end Representation

namespace EnvelopingAlgebra

variable {R A L} [LieRinehartRing A L] [LieModule R L A]

/-- The algebra `A` is a module over the enveloping algebra `V(A, L)`: elements of `A` act by
multiplication and elements of `L` by their given action on `A`. -/
instance instModuleSelf : Module (EnvelopingAlgebra R A L) A :=
  (Representation.self R A L).module

/-- Elements of `A` act on `A` by multiplication. This is not a `simp` lemma, since `simp` proves it
from `Representation.module_ιAlg_smul`. -/
theorem ιAlg_smul (a b : A) : ιAlg R A L a • b = a * b :=
  (Representation.self R A L).module_ιAlg_smul a b

/-- Elements of `L` act on `A` by their given action. This is not a `simp` lemma, since `simp`
proves it from `Representation.module_ιLie_smul`. -/
theorem ιLie_smul (x : L) (a : A) : ιLie R A L x • a = ⁅x, a⁆ :=
  (Representation.self R A L).module_ιLie_smul x a

instance instIsScalarTowerSelf : IsScalarTower R (EnvelopingAlgebra R A L) A :=
  Representation.isScalarTower_of_ιAlg_smul ιAlg_smul

variable (R A L) in
/-- The algebra `A` embeds in the enveloping algebra `V(A, L)`. -/
theorem ιAlg_injective : Function.Injective (ιAlg R A L) :=
  Function.LeftInverse.injective (g := fun v ↦ v • (1 : A)) fun a ↦ by simp

instance [Nontrivial A] : Nontrivial (EnvelopingAlgebra R A L) :=
  (ιAlg_injective R A L).nontrivial

end EnvelopingAlgebra

end TauCeti.LieRinehartAlgebra
