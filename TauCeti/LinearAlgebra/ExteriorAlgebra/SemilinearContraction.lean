/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality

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

* `TauCeti.ExteriorAlgebra.ringHom_ext`: a ring homomorphism out of `ExteriorAlgebra R M` is
  determined by its values on scalars and degree-one generators.
* `TauCeti.ExteriorAlgebra.semilinearMap`, `TauCeti.ExteriorAlgebra.semilinearMap_algebraMap`,
  `TauCeti.ExteriorAlgebra.semilinearMap_ι`, `TauCeti.ExteriorAlgebra.semilinearMap_smul`,
  `TauCeti.ExteriorAlgebra.map_semilinearMap`,
  `TauCeti.ExteriorAlgebra.algebraMapInv_semilinearMap`: semilinear functoriality of
  `ExteriorAlgebra` and its compatibility with linear maps and `algebraMapInv`.
* `TauCeti.ExteriorAlgebra.semilinearContraction`,
  `TauCeti.ExteriorAlgebra.semilinearContraction_apply`,
  `TauCeti.ExteriorAlgebra.semilinearContraction_one`,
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
    f = g := by
  refine RingHom.ext fun x ↦ ?_
  induction x using _root_.ExteriorAlgebra.induction <;> simp_all

end RingHomExt

section Semilinear

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

/-- The ring homomorphism `ExteriorAlgebra R M →+* ExteriorAlgebra R' M'` induced by an
`a`-semilinear map `f : M →ₛₗ[a] M'`. -/
noncomputable def semilinearMap (f : M →ₛₗ[a] M') :
    _root_.ExteriorAlgebra R M →+* _root_.ExteriorAlgebra R' M' :=
  let : Algebra R (_root_.ExteriorAlgebra R' M') := Algebra.compHom _ a
  (_root_.ExteriorAlgebra.lift R
    ⟨⟨(_root_.ExteriorAlgebra.ι R' ∘ₛₗ f).toAddHom,
      (_root_.ExteriorAlgebra.ι R' ∘ₛₗ f).map_smul'⟩, by simp⟩).toRingHom

/-- `semilinearMap f` extends `a` on scalars. -/
@[simp]
theorem semilinearMap_algebraMap (f : M →ₛₗ[a] M') (r : R) :
    semilinearMap f (algebraMap R _ r) = algebraMap R' _ (a r) := by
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
  let : Algebra R (_root_.ExteriorAlgebra R' M') := Algebra.compHom _ a
  exact map_smul (_root_.ExteriorAlgebra.lift R _) r x

/-- Postcomposing `semilinearMap f` with `ExteriorAlgebra.map g` gives `semilinearMap (g ∘ₛₗ f)`. -/
@[simp]
theorem map_semilinearMap {M'' : Type v₃} [AddCommGroup M''] [Module R' M'']
    (g : M' →ₗ[R'] M'') (f : M →ₛₗ[a] M') (x : _root_.ExteriorAlgebra R M) :
    _root_.ExteriorAlgebra.map g (semilinearMap f x) = semilinearMap (g ∘ₛₗ f) x := by
  have h : (_root_.ExteriorAlgebra.map g).toRingHom.comp (semilinearMap f) =
      semilinearMap (g ∘ₛₗ f) :=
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
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp [_root_.ExteriorAlgebra.algebraMapInv])
  exact DFunLike.congr_fun h x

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

/-- Contraction on a product `ι R m * x` extracts the scalar component `(φ m).fst` and shifts the
contraction past `ι R' (φ m).snd` with a minus sign. -/
@[simp]
theorem semilinearContraction_ι_mul (φ : M →ₛₗ[a] R' × M') (m : M)
    (x : _root_.ExteriorAlgebra R M) :
    semilinearContraction φ (_root_.ExteriorAlgebra.ι R m * x) =
      (φ m).fst • semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x -
        _root_.ExteriorAlgebra.ι R' (φ m).snd * semilinearContraction φ x := by
  simp [semilinearContraction_apply, contractLeft_ι_mul]

/-- The graded Leibniz rule for `semilinearContraction φ` along the ring homomorphism
`semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ)`. -/
theorem semilinearContraction_mul (φ : M →ₛₗ[a] R' × M') (x y : _root_.ExteriorAlgebra R M) :
    semilinearContraction φ (x * y) =
      involute (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) * semilinearContraction φ y +
        semilinearContraction φ x * semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) y := by
  simp only [semilinearContraction_apply, map_mul, contractLeft_mul, map_add,
    _root_.ExteriorAlgebra.map_involute, map_semilinearMap, add_comm]

end Semilinear

end TauCeti.ExteriorAlgebra
