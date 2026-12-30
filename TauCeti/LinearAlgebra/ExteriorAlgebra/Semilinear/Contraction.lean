/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Semilinear contraction on exterior algebras

For a ring homomorphism `a : R →+* R'` between commutative rings and an `a`-semilinear map
`φ : M →ₛₗ[a] R' × M'` with scalar component `φ₀` and module component `φ₁`,
`ExteriorAlgebra.semilinearContraction φ : ⋀[R] M →ₛₗ[a] ⋀[R'] M'` maps `⋀[R] M` into
`⋀[R'] (R' × M')` via `ExteriorAlgebra.semilinearMap φ`, contracts from the left with the
first projection `LinearMap.fst`, and projects along `LinearMap.snd` to `⋀[R'] M'`. It satisfies
the graded Leibniz rule
`semilinearContraction φ (x * y) = involute (semilinearMap (snd ∘ₛₗ φ) x) *
semilinearContraction φ y + semilinearContraction φ x * semilinearMap (snd ∘ₛₗ φ) y`.

## Main definitions and results

* `ExteriorAlgebra.semilinearMap_contractLeft`: naturality of `CliffordAlgebra.contractLeft`
  under `ExteriorAlgebra.semilinearMap`.
* `ExteriorAlgebra.semilinearContraction`,
  `ExteriorAlgebra.semilinearContraction_apply`,
  `ExteriorAlgebra.semilinearContraction_one`,
  `ExteriorAlgebra.semilinearContraction_algebraMap`,
  `ExteriorAlgebra.semilinearContraction_ι`,
  `ExteriorAlgebra.semilinearContraction_ι_mul`,
  `ExteriorAlgebra.semilinearContraction_mul`,
  `ExteriorAlgebra.semilinearContraction_add`,
  `ExteriorAlgebra.semilinearContraction_smul`,
  `ExteriorAlgebra.involute_semilinearContraction`,
  `ExteriorAlgebra.semilinearContraction_mem_exteriorPower`,
  `ExteriorAlgebra.semilinearContraction_eq_semilinearMap_contractLeft`,
  `ExteriorAlgebra.semilinearContraction_eq_zero_of_fst_eq_zero`,
  `ExteriorAlgebra.semilinearContraction_inr_comp`,
  `ExteriorAlgebra.semilinearContraction_inr`,
  `ExteriorAlgebra.semilinearContraction_map`,
  `ExteriorAlgebra.semilinearContraction_map_smul`: semilinear contraction on exterior algebras,
  its graded Leibniz rule, parity, lowering of the exterior degree by one, vanishing when the
  scalar component is zero, precomposition with `ExteriorAlgebra.map`, and weight-1 scaling
  equivariance.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`New.Variety.contraction`, `New.Variety.contraction_one`, `New.Variety.contraction_ι_mul`,
`New.Variety.contraction_mul`) and `src/Lib/PadicComparison/HodgeTate/Map.lean`
(`New.Variety.HodgeTatePair.scaleModule_comp_contractionPow`).
-/

public section

open CliffordAlgebra

universe u₁ u₂ v₁ v₂ v₃

namespace ExteriorAlgebra

section Contraction

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

/-- **Naturality of left contraction under semilinear maps of exterior algebras.** If
`f : M →ₛₗ[a] M'` intertwines linear forms `d : Module.Dual R M` and `d' : Module.Dual R' M'`
via `d' (f m) = a (d m)`, then `ExteriorAlgebra.semilinearMap f` intertwines `contractLeft d`
and `contractLeft d'`. -/
theorem semilinearMap_contractLeft (f : M →ₛₗ[a] M') {d : Module.Dual R M}
    {d' : Module.Dual R' M'} (h : ∀ m, d' (f m) = a (d m)) (x : ExteriorAlgebra R M) :
    semilinearMap f (contractLeft (Q := (0 : QuadraticForm R M)) d x) =
      contractLeft (Q := (0 : QuadraticForm R' M')) d' (semilinearMap f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [h m]
  | mul x y ihx ihy =>
    simp only [contractLeft_mul, map_add, map_mul, ihx, ihy, semilinearMap_involute]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- Contraction attached to a semilinear map `φ : M →ₛₗ[a] R' × M'`: apply `semilinearMap φ`
into `⋀[R'] (R' × M')`, contract on the left with `LinearMap.fst`, and project via
`LinearMap.snd` to `⋀[R'] M'`. -/
noncomputable def semilinearContraction (φ : M →ₛₗ[a] R' × M') :
    ExteriorAlgebra R M →ₛₗ[a] ExteriorAlgebra R' M' where
  toFun x :=
    ExteriorAlgebra.map (LinearMap.snd R' R' M')
      (contractLeft (LinearMap.fst R' R' M') (semilinearMap φ x))
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Defining formula for `semilinearContraction φ`. -/
theorem semilinearContraction_apply (φ : M →ₛₗ[a] R' × M') (x : ExteriorAlgebra R M) :
    semilinearContraction φ x =
      ExteriorAlgebra.map (LinearMap.snd R' R' M')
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
    (x : ExteriorAlgebra R M) :
    semilinearContraction φ (ExteriorAlgebra.ι R m * x) =
      (φ m).fst • semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x -
        ExteriorAlgebra.ι R' (φ m).snd * semilinearContraction φ x := by
  simp [semilinearContraction_apply, contractLeft_ι_mul]

/-- Contraction on a single generator `ι R m` extracts the scalar component `(φ m).fst`. -/
@[simp]
theorem semilinearContraction_ι (φ : M →ₛₗ[a] R' × M') (m : M) :
    semilinearContraction φ (ExteriorAlgebra.ι R m) = algebraMap R' _ (φ m).fst := by
  simpa [Algebra.algebraMap_eq_smul_one] using semilinearContraction_ι_mul φ m 1

/-- The graded Leibniz rule for `semilinearContraction φ` along the ring homomorphism
`semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ)`. -/
theorem semilinearContraction_mul (φ : M →ₛₗ[a] R' × M') (x y : ExteriorAlgebra R M) :
    semilinearContraction φ (x * y) =
      involute (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) * semilinearContraction φ y +
        semilinearContraction φ x * semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) y := by
  simp only [semilinearContraction_apply, map_mul, contractLeft_mul, map_add,
    ExteriorAlgebra.map_involute, map_semilinearMap]
  rw [add_comm]

/-- With the second component fixed, contraction is additive in the scalar component. -/
theorem semilinearContraction_add (φ ψ χ : M →ₛₗ[a] R' × M')
    (h : ∀ m, (φ m).1 = (ψ m).1 + (χ m).1)
    (hψ : ∀ m, (φ m).2 = (ψ m).2) (hχ : ∀ m, (φ m).2 = (χ m).2)
    (x : ExteriorAlgebra R M) :
    semilinearContraction φ x = semilinearContraction ψ x + semilinearContraction χ x := by
  have eψ : LinearMap.snd R' R' M' ∘ₛₗ ψ = LinearMap.snd R' R' M' ∘ₛₗ φ :=
    LinearMap.ext fun m ↦ (hψ m).symm
  have eχ : LinearMap.snd R' R' M' ∘ₛₗ χ = LinearMap.snd R' R' M' ∘ₛₗ φ :=
    LinearMap.ext fun m ↦ (hχ m).symm
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [h m]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    exact add_add_add_comm ..
  | mul x y hx hy =>
    simp only [semilinearContraction_mul, eψ, eχ, hx, hy, add_mul, mul_add]
    exact add_add_add_comm ..

/-- With the second component fixed, scaling the scalar component scales contraction. -/
theorem semilinearContraction_smul (t : R') (φ ψ : M →ₛₗ[a] R' × M')
    (h : ∀ m, (φ m).1 = t * (ψ m).1) (hψ : ∀ m, (φ m).2 = (ψ m).2)
    (x : ExteriorAlgebra R M) :
    semilinearContraction φ x = t • semilinearContraction ψ x := by
  have eψ : LinearMap.snd R' R' M' ∘ₛₗ ψ = LinearMap.snd R' R' M' ∘ₛₗ φ :=
    LinearMap.ext fun m ↦ (hψ m).symm
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp only [semilinearContraction_ι, h, map_mul, Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | mul x y hx hy =>
    simp only [semilinearContraction_mul, eψ, hx, hy, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Semilinear contraction anticommutes with the grade involution. -/
@[simp]
theorem involute_semilinearContraction (φ : M →ₛₗ[a] R' × M') (x : ExteriorAlgebra R M) :
    involute (Q := (0 : QuadraticForm R' M')) (semilinearContraction φ x) =
      -semilinearContraction φ (involute (Q := (0 : QuadraticForm R M)) x) := by
  rw [semilinearContraction_apply, semilinearContraction_apply, semilinearMap_involute,
    ← ExteriorAlgebra.map_involute, involute_contractLeft, map_neg]

/-- Semilinear contraction lowers the exterior degree by one. -/
theorem semilinearContraction_mem_exteriorPower (φ : M →ₛₗ[a] R' × M') {n : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n + 1) M) :
    semilinearContraction φ x ∈ ⋀[R']^n M' := by
  rw [semilinearContraction_apply]
  exact LinearMap.exteriorAlgebra_map_mem_exteriorPower _
    (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _
      (semilinearMap_mem_exteriorPower φ hx))

/-- If the scalar component is the image of a functional on the source, contract
by this functional before applying the semilinear map on the vector component. -/
theorem semilinearContraction_eq_semilinearMap_contractLeft (φ : M →ₛₗ[a] R' × M')
    (d : Module.Dual R M) (h : ∀ m, (φ m).1 = a (d m)) (x : ExteriorAlgebra R M) :
    semilinearContraction φ x =
      semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d x) := by
  have h' (m : M) : LinearMap.fst R' R' M' (φ m) = a (d m) := by rw [LinearMap.fst_apply, h]
  rw [semilinearContraction_apply, ← semilinearMap_contractLeft φ h', map_semilinearMap]

/-- Semilinear contraction vanishes whenever the scalar component `(φ m).fst` vanishes
for all `m`. -/
theorem semilinearContraction_eq_zero_of_fst_eq_zero (φ : M →ₛₗ[a] R' × M')
    (hφ : ∀ m, (φ m).fst = 0) (x : ExteriorAlgebra R M) :
    semilinearContraction φ x = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [hφ m]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [semilinearContraction_mul, hx, hy]

/-- Semilinear contraction along `LinearMap.inr R' R' M' ∘ₛₗ f` vanishes identically. -/
@[simp]
theorem semilinearContraction_inr_comp (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearContraction (LinearMap.inr R' R' M' ∘ₛₗ f) x = 0 :=
  semilinearContraction_eq_zero_of_fst_eq_zero _ (fun _ ↦ rfl) x

/-- Semilinear contraction along `LinearMap.inr R R M` (`m ↦ (0, m)`) vanishes identically. -/
@[simp]
theorem semilinearContraction_inr (x : ExteriorAlgebra R M) :
    semilinearContraction (LinearMap.inr R R M) x = 0 :=
  semilinearContraction_eq_zero_of_fst_eq_zero _ (fun _ ↦ rfl) x

/-- Precomposing `semilinearContraction φ` with `ExteriorAlgebra.map g` gives
`semilinearContraction (φ ∘ₛₗ g)`. -/
@[simp]
theorem semilinearContraction_map {M₁ : Type v₃} [AddCommGroup M₁] [Module R M₁]
    (φ : M₁ →ₛₗ[a] R' × M') (g : M →ₗ[R] M₁) (x : ExteriorAlgebra R M) :
    semilinearContraction φ (ExteriorAlgebra.map g x) =
      semilinearContraction (φ ∘ₛₗ g) x := by
  simp [semilinearContraction_apply]

/-- **Weight-1 scaling equivariance for semilinear exterior contraction.** Precomposing
`semilinearContraction φ` with the exterior algebra endomorphism induced by `m ↦ r • m` equals
postcomposing with `a r • ExteriorAlgebra.map (a r • LinearMap.id)`. -/
theorem semilinearContraction_map_smul (φ : M →ₛₗ[a] R' × M') (r : R)
    (x : ExteriorAlgebra R M) :
    semilinearContraction φ (ExteriorAlgebra.map (r • LinearMap.id) x) =
      a r • ExteriorAlgebra.map (a r • LinearMap.id) (semilinearContraction φ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => simp
  | ι m => simp [Algebra.algebraMap_eq_smul_one]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂, smul_add]
  | mul x y hx hy =>
    simp only [map_mul, semilinearContraction_mul, semilinearMap_map_smul, hx, hy, map_add,
      ExteriorAlgebra.map_involute, smul_add, mul_smul_comm, smul_mul_assoc]

end Contraction

end ExteriorAlgebra
