/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Semilinear maps and scalars acting through a ring homomorphism

Let `σ : R →+* S` be a ring homomorphism. A map semilinear along `σ` kills `ker σ • P`
(`LinearMap.map_eq_zero_of_mem_ker_smul_top`). When `R` acts on `S`-modules through `σ`, a
`σ`-semilinear map into such a module is `R`-linear (`LinearMap.toLinearMapOfCompHom`, with inverse
`LinearMap.toSemilinearMapOfCompHom`), and an
`S`-linear map between such modules restricts to an `R`-linear map through Mathlib's
`LinearMap.restrictScalars` (`LinearMap.CompatibleSMul.of_compHom`). In these results the action
of `R` is given by hypotheses `a • m = σ a • m` rather than by `Module.compHom`, so they also apply
to modules whose `R`-module structure is already present.

Finally, when `R` acts on an `S`-module `M` through a representation `ρ : R →+* End_S(M)`, that is
under the module structure `Module.compHom M ρ`, the element `a ∈ R` acts as the `S`-linear map
`ρ a` (`DistribSMul.toLinearMap_compHom`).

## Main definitions

* `LinearMap.toLinearMapOfCompHom`: a `σ`-semilinear map into a module on which `R` acts through
  `σ`, as an `R`-linear map.
* `LinearMap.toSemilinearMapOfCompHom`: the inverse conversion, viewing an `R`-linear map into a
  module on which `R` acts through `σ` as a `σ`-semilinear map.
* `LinearMap.changeRingHom`: changes a map semilinear along `τ` to one semilinear along
  `σ` when the two homomorphisms induce the same action of the source scalars on the target.
* `LinearMap.semilinearEquivLinearOfCompHom`: the bundled `K`-linear equivalence
  `(P →ₛₗ[σ] M) ≃ₗ[K] (P →ₗ[R] M)` for any commuting scalar action of `K`.
* `LinearMap.toLinearMapOfMapAlgebraMap`: a `σ`-semilinear map, for `σ` compatible with the
  `F`-algebra structures, as an `F`-linear map.

## Main results

* `LinearMap.map_eq_zero_of_mem_ker_smul_top`: a map semilinear along `σ` kills `ker σ • P`.
* `LinearMap.CompatibleSMul.of_compHom`: `S`-linear maps between modules on which `R` acts through
  `σ` commute with the action of `R`.
* `LinearMap.map_smul_of_tower_of_map_algebraMap`: a `σ`-semilinear map commutes with the
  scalars of `F` when `σ` is compatible with the `F`-algebra structures.
* `DistribSMul.toLinearMap_compHom`: under the module structure `Module.compHom M ρ` given by a
  representation `ρ : R →+* End_S(M)`, whose action commutes with that of `S`
  (`SMul.comp.smulCommClass`), `a ∈ R` acts as `ρ a`.
-/

public section

namespace LinearMap

variable {R S T M N : Type*} [Semiring R] [Semiring S] [Semiring T]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] [Module T N]

/-- View a map semilinear along `τ` as a map semilinear along `σ` when both homomorphisms
induce the same action of the source scalars on the target. -/
def changeRingHom {τ : R →+* T} (σ : R →+* S)
    (h : ∀ (r : R) (n : N), τ r • n = σ r • n) (f : M →ₛₗ[τ] N) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := map_add f
  map_smul' r x := by rw [map_smulₛₗ, h]

/-- Changing the semilinearity ring homomorphism preserves the value at each input. -/
@[simp]
theorem changeRingHom_apply {τ : R →+* T} (σ : R →+* S)
    (h : ∀ (r : R) (n : N), τ r • n = σ r • n) (f : M →ₛₗ[τ] N)
    (x : M) : changeRingHom σ h f x = f x :=
  (rfl)

/-- Changing the semilinearity ring homomorphism preserves the underlying function. -/
@[simp]
theorem coe_changeRingHom {τ : R →+* T} (σ : R →+* S)
    (h : ∀ (r : R) (n : N), τ r • n = σ r • n) (f : M →ₛₗ[τ] N) :
    ⇑(changeRingHom σ h f) = f := (rfl)

end LinearMap

namespace LinearMap

variable {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  {P : Type*} [AddCommMonoid P] [Module R P]
  {M N : Type*} [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]

/-- A map semilinear along `σ` kills `ker σ • P`. -/
theorem map_eq_zero_of_mem_ker_smul_top (h : P →ₛₗ[σ] M) {x : P}
    (hx : x ∈ RingHom.ker σ • (⊤ : Submodule R P)) : h x = 0 :=
  Submodule.smul_induction_on hx (fun r hr n _ ↦ by rw [h.map_smulₛₗ, hr, zero_smul])
    fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero]

variable [Module R M] [Module R N]

/-- A map semilinear along `σ` into a module on which `R` acts through `σ`, as an `R`-linear
map. -/
def toLinearMapOfCompHom (g : P →ₛₗ[σ] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    P →ₗ[R] M :=
  changeRingHom (RingHom.id R) (fun a m ↦ (hM a m).symm) g

@[simp]
theorem coe_toLinearMapOfCompHom (g : P →ₛₗ[σ] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    ⇑(g.toLinearMapOfCompHom hM) = g :=
  (rfl)

/-- An `R`-linear map into a module on which `R` acts through `σ`, as a `σ`-semilinear map. -/
def toSemilinearMapOfCompHom (g : P →ₗ[R] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    P →ₛₗ[σ] M :=
  changeRingHom (τ := RingHom.id R) σ hM g

@[simp]
theorem coe_toSemilinearMapOfCompHom (g : P →ₗ[R] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    ⇑(g.toSemilinearMapOfCompHom hM) = g :=
  (rfl)

@[simp]
theorem toSemilinearMapOfCompHom_toLinearMapOfCompHom (g : P →ₛₗ[σ] M)
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    (g.toLinearMapOfCompHom hM).toSemilinearMapOfCompHom hM = g :=
  LinearMap.ext fun _ ↦ rfl

@[simp]
theorem toLinearMapOfCompHom_toSemilinearMapOfCompHom (g : P →ₗ[R] M)
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    (g.toSemilinearMapOfCompHom hM).toLinearMapOfCompHom hM = g :=
  LinearMap.ext fun _ ↦ rfl

/-- When `R` acts on `M` through `σ` and `K` acts on `M` commuting with both `S` and `R`,
`LinearMap.toLinearMapOfCompHom` and `LinearMap.toSemilinearMapOfCompHom` form a `K`-linear
equivalence `(P →ₛₗ[σ] M) ≃ₗ[K] (P →ₗ[R] M)`. -/
def semilinearEquivLinearOfCompHom (K : Type*) [Semiring K] [Module K M]
    [SMulCommClass S K M] [SMulCommClass R K M]
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    (P →ₛₗ[σ] M) ≃ₗ[K] (P →ₗ[R] M) where
  toFun g := g.toLinearMapOfCompHom hM
  invFun g := g.toSemilinearMapOfCompHom hM
  left_inv g := toSemilinearMapOfCompHom_toLinearMapOfCompHom g hM
  right_inv g := toLinearMapOfCompHom_toSemilinearMapOfCompHom g hM
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [coe_toLinearMapOfCompHom]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [coe_toLinearMapOfCompHom]

@[simp]
theorem semilinearEquivLinearOfCompHom_apply (K : Type*) [Semiring K] [Module K M]
    [SMulCommClass S K M] [SMulCommClass R K M]
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) (g : P →ₛₗ[σ] M) (x : P) :
    semilinearEquivLinearOfCompHom K hM g x = g x :=
  (rfl)

@[simp]
theorem semilinearEquivLinearOfCompHom_symm_apply (K : Type*) [Semiring K] [Module K M]
    [SMulCommClass S K M] [SMulCommClass R K M]
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) (g : P →ₗ[R] M) (x : P) :
    (semilinearEquivLinearOfCompHom K hM).symm g x = g x :=
  (rfl)

/-- An `S`-linear map between modules on which `R` acts through `σ` commutes with the action of
`R`, so it restricts to an `R`-linear map (`LinearMap.restrictScalars`). -/
theorem CompatibleSMul.of_compHom (hM : ∀ (a : R) (m : M), a • m = σ a • m)
    (hN : ∀ (a : R) (n : N), a • n = σ a • n) : CompatibleSMul M N R S :=
  ⟨fun g a m ↦ by rw [hM, hN, g.map_smul]⟩

end LinearMap

namespace LinearMap

variable {F E E₂ M N : Type*} [CommSemiring F] [Semiring E] [Semiring E₂] [Algebra F E]
  [Algebra F E₂] [AddCommMonoid M] [Module E M] [Module F M] [IsScalarTower F E M]
  [AddCommMonoid N] [Module E₂ N] [Module F N] [IsScalarTower F E₂ N] {σ : E →+* E₂}

/-- A `σ`-semilinear map commutes with the scalars of `F` when `σ` is compatible with the
`F`-algebra structures, for instance when `σ` is an `F`-algebra homomorphism. -/
theorem map_smul_of_tower_of_map_algebraMap (f : M →ₛₗ[σ] N)
    (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E₂ a) (a : F) (x : M) :
    f (a • x) = a • f x := by
  rw [← algebraMap_smul E a x, f.map_smulₛₗ, hσ, algebraMap_smul]

/-- A `σ`-semilinear map, for `σ` compatible with the `F`-algebra structures, as an `F`-linear
map (`LinearMap.map_smul_of_tower_of_map_algebraMap`). -/
def toLinearMapOfMapAlgebraMap (f : M →ₛₗ[σ] N)
    (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E₂ a) : M →ₗ[F] N where
  toFun := f
  map_add' := map_add f
  map_smul' := f.map_smul_of_tower_of_map_algebraMap hσ

/-- `f.toLinearMapOfMapAlgebraMap hσ` has the same underlying function as `f`. -/
@[simp]
theorem coe_toLinearMapOfMapAlgebraMap (f : M →ₛₗ[σ] N)
    (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E₂ a) :
    ⇑(f.toLinearMapOfMapAlgebraMap hσ) = f :=
  (rfl)

end LinearMap

namespace DistribSMul

variable {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module S M]

/-- Under the `R`-module structure `Module.compHom M ρ` given by a representation
`ρ : R →+* End_S(M)`, `a ∈ R` acts on `M` as `ρ a`. -/
theorem toLinearMap_compHom (ρ : R →+* Module.End S M) (a : R) :
    letI := Module.compHom M ρ
    haveI := SMul.comp.smulCommClass (α := M) (β := S) ρ
    DistribSMul.toLinearMap S M a = ρ a :=
  -- `Module.compHom` defines `a • m` as `ρ a m`.
  rfl

end DistribSMul
