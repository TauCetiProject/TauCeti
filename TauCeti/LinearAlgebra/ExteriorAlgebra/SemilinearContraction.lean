/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

/-!
# Semilinear functoriality and contraction on exterior algebras

For a ring homomorphism `a : R →+* R'` between commutative rings and an `a`-semilinear map
`f : M →ₛₗ[a] M'` between modules, `TauCeti.ExteriorAlgebra.semilinearMap f` is the induced ring
homomorphism `⋀[R] M →+* ⋀[R'] M'` extending `a` on scalars and `f` on degree-one generators.

For a semilinear map `φ : M →ₛₗ[a] R' × M'` with scalar component `φ₀` and module component `φ₁`,
`TauCeti.ExteriorAlgebra.semilinearContraction φ : ⋀[R] M →ₛₗ[a] ⋀[R'] M'` maps `⋀[R] M` into
`⋀[R'] (R' × M')`, contracts from the left with the first projection `LinearMap.fst`, and projects
along `LinearMap.snd` to `⋀[R'] M'`. It satisfies the graded Leibniz rule
`semilinearContraction φ (x * y) = involute (semilinearMap (snd ∘ₛₗ φ) x) *
semilinearContraction φ y + semilinearContraction φ x * semilinearMap (snd ∘ₛₗ φ) y`.

## Main definitions and results

* `TauCeti.ExteriorAlgebra.ringHom_ext`: specialization of `CliffordAlgebra.ringHom_ext` to
  `ExteriorAlgebra R M` in terms of `ExteriorAlgebra.ι R`.
* `TauCeti.ExteriorAlgebra.semilinearMap`, `TauCeti.ExteriorAlgebra.semilinearMap_algebraMap`,
  `TauCeti.ExteriorAlgebra.semilinearMap_ι`, `TauCeti.ExteriorAlgebra.semilinearMap_smul`,
  `TauCeti.ExteriorAlgebra.semilinearMap_linearMap`, `TauCeti.ExteriorAlgebra.semilinearMap_id`,
  `TauCeti.ExteriorAlgebra.semilinearMap_comp`, `TauCeti.ExteriorAlgebra.semilinearMap_comp_apply`,
  `TauCeti.ExteriorAlgebra.map_semilinearMap`,
  `TauCeti.ExteriorAlgebra.semilinearMap_involute`,
  `TauCeti.ExteriorAlgebra.algebraMapInv_semilinearMap`: semilinear functoriality of
  `ExteriorAlgebra` and its compatibility with `ExteriorAlgebra.map`, identity, composition, and
  `algebraMapInv`.
* `TauCeti.ExteriorAlgebra.semilinearContraction`,
  `TauCeti.ExteriorAlgebra.semilinearContraction_apply`,
  `TauCeti.ExteriorAlgebra.semilinearContraction_one`,
  `TauCeti.ExteriorAlgebra.semilinearContraction_algebraMap`,
  `TauCeti.ExteriorAlgebra.semilinearContraction_ι`,
  `TauCeti.ExteriorAlgebra.semilinearContraction_ι_mul`,
  `TauCeti.ExteriorAlgebra.semilinearContraction_mul`: semilinear contraction on exterior algebras
  and its graded Leibniz rule.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.exteriorRingHom_ext`, `New.Variety.exteriorMap`, `New.Variety.exteriorMap_iota`,
`New.Variety.exteriorMap_smul`) and `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`New.Variety.algebraMapInv_exteriorMap`, `New.Variety.contraction`, `New.Variety.contraction_one`,
`New.Variety.contraction_ι_mul`, `New.Variety.contraction_mul`).
-/

public section

open CliffordAlgebra

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace TauCeti.ExteriorAlgebra

section RingHomExt

variable {R : Type u₁} {M : Type v₁} [CommRing R] [AddCommGroup M] [Module R M]

/-- A ring homomorphism out of an exterior algebra is determined by its values on scalars and on
the degree-one generators `ExteriorAlgebra.ι R v`. -/
theorem ringHom_ext {S : Type u₃} [Semiring S] {f g : _root_.ExteriorAlgebra R M →+* S}
    (h_scalar : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h_gen : ∀ v : M, f (_root_.ExteriorAlgebra.ι R v) = g (_root_.ExteriorAlgebra.ι R v)) :
    f = g :=
  CliffordAlgebra.ringHom_ext h_scalar h_gen

end RingHomExt

section Semilinear

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

/-- The ring homomorphism `ExteriorAlgebra R M →+* ExteriorAlgebra R' M'` induced by an
`a`-semilinear map `f : M →ₛₗ[a] M'`. -/
noncomputable def semilinearMap (f : M →ₛₗ[a] M') :
    _root_.ExteriorAlgebra R M →+* _root_.ExteriorAlgebra R' M' :=
  -- Under `Algebra.compHom _ a`, `r • y = a r • y` definitionally, so `ι R' ∘ₛₗ f` is `R`-linear.
  let : Algebra R (_root_.ExteriorAlgebra R' M') := Algebra.compHom _ a
  (_root_.ExteriorAlgebra.lift R
    ⟨⟨(_root_.ExteriorAlgebra.ι R' ∘ₛₗ f).toAddHom,
      (_root_.ExteriorAlgebra.ι R' ∘ₛₗ f).map_smul'⟩, by simp⟩).toRingHom

/-- `semilinearMap f` extends `a` on scalars. -/
@[simp]
theorem semilinearMap_algebraMap (f : M →ₛₗ[a] M') (r : R) :
    semilinearMap f (algebraMap R _ r) = algebraMap R' _ (a r) := by
  -- Under `Algebra.compHom _ a`, `algebraMap R _ r` is `a r` embedded into the target.
  let : Algebra R (_root_.ExteriorAlgebra R' M') := Algebra.compHom _ a
  exact (_root_.ExteriorAlgebra.lift R _).commutes r

/-- `semilinearMap f` sends a generator `ι R v` to `ι R' (f v)`. -/
@[simp]
theorem semilinearMap_ι (f : M →ₛₗ[a] M') (v : M) :
    semilinearMap f (_root_.ExteriorAlgebra.ι R v) = _root_.ExteriorAlgebra.ι R' (f v) := by
  simp [semilinearMap]

/-- `semilinearMap f` is `a`-semilinear on scalar multiplication. -/
@[simp]
theorem semilinearMap_smul (f : M →ₛₗ[a] M') (r : R) (x : _root_.ExteriorAlgebra R M) :
    semilinearMap f (r • x) = a r • semilinearMap f x := by
  rw [Algebra.smul_def, map_mul, semilinearMap_algebraMap, ← Algebra.smul_def]

/-- Composition law for `semilinearMap` on two composable semilinear maps. -/
theorem semilinearMap_comp {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') :
    semilinearMap (g ∘ₛₗ f) = (semilinearMap g).comp (semilinearMap f) :=
  ringHom_ext
    (fun r ↦ by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b) (σ₁₃ := c)])
    (fun v ↦ by simp)

/-- Applied composition law for `semilinearMap`. -/
theorem semilinearMap_comp_apply {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') (x : _root_.ExteriorAlgebra R M) :
    semilinearMap (g ∘ₛₗ f) x = semilinearMap g (semilinearMap f x) :=
  DFunLike.congr_fun (semilinearMap_comp g f) x

/-- `semilinearMap f` commutes with the grade involution `CliffordAlgebra.involute`. -/
@[simp]
theorem semilinearMap_involute (f : M →ₛₗ[a] M') (x : _root_.ExteriorAlgebra R M) :
    semilinearMap f (involute x) = involute (semilinearMap f x) := by
  have h : (semilinearMap f).comp involute.toRingHom =
      involute.toRingHom.comp (semilinearMap f) :=
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  exact DFunLike.congr_fun h x

/-- `semilinearMap f` acts on the scalar (degree-zero) component via `a`. -/
@[simp]
theorem algebraMapInv_semilinearMap (f : M →ₛₗ[a] M') (x : _root_.ExteriorAlgebra R M) :
    _root_.ExteriorAlgebra.algebraMapInv (semilinearMap f x) =
      a (_root_.ExteriorAlgebra.algebraMapInv x) := by
  have h : (_root_.ExteriorAlgebra.algebraMapInv (R := R') (M := M')).toRingHom.comp
        (semilinearMap f) =
      a.comp (_root_.ExteriorAlgebra.algebraMapInv (R := R) (M := M)).toRingHom :=
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp [_root_.ExteriorAlgebra.algebraMapInv_ι])
  exact DFunLike.congr_fun h x

end Semilinear

section Linear

variable {R : Type u₁} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- On an `R`-linear map, `semilinearMap` agrees with Mathlib's `ExteriorAlgebra.map`. -/
@[simp]
theorem semilinearMap_linearMap (f : M →ₗ[R] M') :
    semilinearMap f = (_root_.ExteriorAlgebra.map f).toRingHom :=
  ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

end Linear

section LinearComp

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂} {M'' : Type v₃}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R' M'] [Module R' M''] {a : R →+* R'}

/-- Postcomposing `semilinearMap f` with `ExteriorAlgebra.map g` gives `semilinearMap (g ∘ₛₗ f)`. -/
@[simp]
theorem map_semilinearMap (g : M' →ₗ[R'] M'') (f : M →ₛₗ[a] M') (x : _root_.ExteriorAlgebra R M) :
    _root_.ExteriorAlgebra.map g (semilinearMap f x) = semilinearMap (g ∘ₛₗ f) x := by
  simpa [semilinearMap_linearMap] using (semilinearMap_comp_apply g f x).symm

end LinearComp

section Id

variable {R : Type u₁} {M : Type v₁} [CommRing R] [AddCommGroup M] [Module R M]

/-- The identity linear map induces the identity ring homomorphism on `ExteriorAlgebra R M`. -/
@[simp]
theorem semilinearMap_id :
    semilinearMap (LinearMap.id : M →ₗ[R] M) = RingHom.id (_root_.ExteriorAlgebra R M) := by
  simp [semilinearMap_linearMap]

end Id

section Contraction

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

/-- Contraction attached to a semilinear map `φ : M →ₛₗ[a] R' × M'`: apply `semilinearMap φ`
into `⋀[R'] (R' × M')`, contract on the left with `LinearMap.fst`, and project via
`LinearMap.snd` to `⋀[R'] M'`. -/
noncomputable def semilinearContraction (φ : M →ₛₗ[a] R' × M') :
    _root_.ExteriorAlgebra R M →ₛₗ[a] _root_.ExteriorAlgebra R' M' where
  toFun x :=
    _root_.ExteriorAlgebra.map (LinearMap.snd R' R' M')
      (contractLeft (LinearMap.fst R' R' M') (semilinearMap φ x))
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Defining formula for `semilinearContraction φ`. -/
theorem semilinearContraction_apply (φ : M →ₛₗ[a] R' × M') (x : _root_.ExteriorAlgebra R M) :
    semilinearContraction φ x =
      _root_.ExteriorAlgebra.map (LinearMap.snd R' R' M')
        (contractLeft (LinearMap.fst R' R' M') (semilinearMap φ x)) := by
  simp [semilinearContraction]

/-- Contraction vanishes on `1`. -/
@[simp]
theorem semilinearContraction_one (φ : M →ₛₗ[a] R' × M') :
    semilinearContraction φ 1 = 0 := by
  simp [semilinearContraction_apply]

/-- Contraction vanishes on scalars `algebraMap R _ r`. -/
@[simp]
theorem semilinearContraction_algebraMap (φ : M →ₛₗ[a] R' × M') (r : R) :
    semilinearContraction φ (algebraMap R _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, semilinearContraction_one, smul_zero]

/-- Contraction on a product `ι R m * x` extracts the scalar component `(φ m).fst` and shifts the
contraction past `ι R' (φ m).snd` with a minus sign. -/
@[simp]
theorem semilinearContraction_ι_mul (φ : M →ₛₗ[a] R' × M') (m : M)
    (x : _root_.ExteriorAlgebra R M) :
    semilinearContraction φ (_root_.ExteriorAlgebra.ι R m * x) =
      (φ m).fst • semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x -
        _root_.ExteriorAlgebra.ι R' (φ m).snd * semilinearContraction φ x := by
  simp [semilinearContraction_apply, contractLeft_ι_mul]

/-- Contraction on a single generator `ι R m` extracts the scalar component `(φ m).fst`. -/
@[simp]
theorem semilinearContraction_ι (φ : M →ₛₗ[a] R' × M') (m : M) :
    semilinearContraction φ (_root_.ExteriorAlgebra.ι R m) = algebraMap R' _ (φ m).fst := by
  simpa [Algebra.algebraMap_eq_smul_one] using semilinearContraction_ι_mul φ m 1

/-- The graded Leibniz rule for `semilinearContraction φ` along the ring homomorphism
`semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ)`. -/
theorem semilinearContraction_mul (φ : M →ₛₗ[a] R' × M') (x y : _root_.ExteriorAlgebra R M) :
    semilinearContraction φ (x * y) =
      involute (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) * semilinearContraction φ y +
        semilinearContraction φ x * semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) y := by
  simp only [semilinearContraction_apply, map_mul, contractLeft_mul, map_add,
    _root_.ExteriorAlgebra.map_involute, map_semilinearMap]
  rw [add_comm]

end Contraction

end TauCeti.ExteriorAlgebra
