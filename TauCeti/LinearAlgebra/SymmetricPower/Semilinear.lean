/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
public import TauCeti.LinearAlgebra.SymmetricPower.Lift

/-!
# Semilinear functoriality of symmetric powers

For a homomorphism `a : R →+* R'` of commutative semirings, an `a`-semilinear map
`f : M →ₛₗ[a] M'` induces an `a`-semilinear map `Symⁿ M → Symⁿ M'`, `v₁ ⋯ vₙ ↦ f v₁ ⋯ f vₙ`. For a
linear map it is `SymmetricPower.map`. For `f : M → S ⊗[R] M`, `m ↦ 1 ⊗ₜ m`
(`TensorProduct.mkSemilinear R S`), it is the map from
the symmetric power of `M` to that of its scalar extension, so a construction that is natural for
semilinear maps commutes with extension of scalars.

The map is the restriction to degree `n` of the ring homomorphism `SymmetricAlgebra.mapₛₗ f`,
transported from the homogeneous submodule along `SymmetricPower.equivHomogeneous`. The exterior
counterpart is `exteriorPower.semilinearMap`.

## Main declarations

* `SymmetricPower.mapₛₗ n f`: the map `Symⁿ M → Symⁿ M'` induced by `f`.
* `SymmetricPower.mapₛₗ_tprod`: its value on a pure symmetric tensor.
* `SymmetricPower.mapₛₗ_linearMap`: for a linear map it is `SymmetricPower.map`.
-/

public section

open scoped TensorProduct

namespace SymmetricPower

variable {R R' R'' M M' M'' : Type*} [CommSemiring R] [CommSemiring R'] [CommSemiring R'']
  [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid M''] [Module R M] [Module R' M']
  [Module R'' M''] {a : R →+* R'}

/-- The `a`-semilinear map `Symⁿ M → Symⁿ M'`, `v₁ ⋯ vₙ ↦ f v₁ ⋯ f vₙ`, induced by an
`a`-semilinear map `f : M → M'`. -/
noncomputable def mapₛₗ (n : ℕ) (f : M →ₛₗ[a] M') : Sym[R]^n M →ₛₗ[a] Sym[R']^n M' :=
  (equivHomogeneous n).symm.toLinearMap ∘ₛₗ
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ f n ∘ₛₗ (equivHomogeneous n).toLinearMap)

/-- In the symmetric algebra, the induced map is `SymmetricAlgebra.mapₛₗ f`. -/
@[simp]
theorem toSymmetricAlgebra_mapₛₗ (n : ℕ) (f : M →ₛₗ[a] M') (x : Sym[R]^n M) :
    toSymmetricAlgebra R' M' n (mapₛₗ n f x) =
      SymmetricAlgebra.mapₛₗ f (toSymmetricAlgebra R M n x) := by
  rw [← coe_equivHomogeneous_apply, mapₛₗ]
  simp

/-- The induced map applies `f` to each factor of a pure symmetric tensor. -/
@[simp]
theorem mapₛₗ_tprod (n : ℕ) (f : M →ₛₗ[a] M') (v : Fin n → M) :
    mapₛₗ n f (⨂ₛ[R] i, v i) = ⨂ₛ[R'] i, f (v i) :=
  toSymmetricAlgebra_injective n (by simp)

/-- The induced map is compatible with multiplication by one more factor. -/
@[simp]
theorem mapₛₗ_consMul (n : ℕ) (f : M →ₛₗ[a] M') (m : M) (x : Sym[R]^n M) :
    mapₛₗ (n + 1) f (consMul R M n m x) = consMul R' M' n (f m) (mapₛₗ n f x) := by
  suffices h : mapₛₗ (n + 1) f ∘ₛₗ consMul R M n m = consMul R' M' n (f m) ∘ₛₗ mapₛₗ n f from
    LinearMap.congr_fun h x
  refine LinearMap.ext_on_range (span_tprod_eq_top R _ M) fun v ↦ ?_
  simp only [LinearMap.comp_apply, consMul_tprod, mapₛₗ_tprod]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

/-- For a linear map, the induced map is `SymmetricPower.map`. -/
@[simp]
theorem mapₛₗ_linearMap [Module R M'] (n : ℕ) (f : M →ₗ[R] M') : mapₛₗ n f = map f :=
  SymmetricPower.ext fun v ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
theorem mapₛₗ_comp {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c] (n : ℕ)
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') :
    mapₛₗ n (g ∘ₛₗ f) = mapₛₗ n g ∘ₛₗ mapₛₗ n f :=
  LinearMap.ext_on_range (span_tprod_eq_top R _ M) fun v ↦ by simp

end SymmetricPower
