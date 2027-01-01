/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Lie.Reductive.Enveloping.Center
public import TauCeti.Algebra.Lie.Reductive.WithCentralWeight
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-!
# Specializing the centre of a reductive enveloping algebra to a central weight

Let `L` be a finite-dimensional reductive Lie algebra over a field `K` of characteristic zero, so
that `U(L) ≃ Sym(z(L)) ⊗ U([L, L])`
(`TauCeti.UniversalEnvelopingAlgebra.reductiveEnveloping`). A linear form `ζ` on the centre `z(L)`
extends to an algebra homomorphism `Sym(z(L)) → K`, and tensoring it with the identity of
`U([L, L])` gives the algebra homomorphism

`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ : U(L) → U([L, L])`,

which sends a central element `z` to the scalar `ζ z` and is the identity on `U([L, L])`.

Restriction of scalars along it is the module-theoretic form of
`TauCeti.WithCentralWeight`: a `U([L, L])`-module restricted along `centralWeightHom ζ` is a
`U(L)`-module on which the centre acts through `ζ`, and for a module over the derived ideal it is
`WithCentralWeight ζ M` with its canonical `U(L)`-module structure
(`TauCeti.WithCentralWeight.restrictScalarsIso`). This turns complexes of `U([L, L])`-modules,
such as the Bernstein–Gelfand–Gelfand complex of the derived ideal, into complexes of
`U(L)`-modules without changing their underlying maps, so exactness passes between the two.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`: the algebra homomorphism
  `U(L) → U([L, L])` specializing the centre to `ζ`.
* `TauCeti.WithCentralWeight.restrictScalarsIso`: `WithCentralWeight ζ M` is the restriction of
  scalars of `M` along `centralWeightHom ζ`, as `U(L)`-modules.
* `TauCeti.WithCentralWeight.restrictScalarsDirectSumIso`: the same for a direct sum, summand by
  summand.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom_ι`: the value on a generator `x`, the scalar
  `ζ` of its central component plus its component in the derived ideal.
* `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom_map_incl_derivedSeries`: `centralWeightHom ζ`
  is a retraction of the inclusion `U([L, L]) → U(L)`; in particular it is surjective.
* `TauCeti.UniversalEnvelopingAlgebra.restrictScalars_centralWeightHom_ι_center_smul`: the centre
  acts through `ζ` on every module restricted along `centralWeightHom ζ`.
* `TauCeti.WithCentralWeight.asModule_smul_of`: on `WithCentralWeight ζ M`, an element `u` of
  `U(L)` acts through `centralWeightHom ζ u`.

## References

* J. Dixmier, *Enveloping Algebras*, §§1.6 and 2.2.
* S. Orlik and M. Strauch, *On Jordan–Hölder series of some locally analytic representations*,
  J. Amer. Math. Soc. 28 (2015), §2.5.
-/

public section

open LieAlgebra CategoryTheory

open scoped DirectSum

universe u v w x

namespace TauCeti

namespace UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

variable (K : Type u) (L : Type v) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L] (ζ : Module.Dual K (center K L))

local notation "UL" => _root_.UniversalEnvelopingAlgebra K L
local notation "UD" => _root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)

/-- **Specializing the centre to a central weight**: the algebra homomorphism `U(L) → U([L, L])`
which sends a central element `z` to the scalar `ζ z` and is the identity on `U([L, L])`. It is
`ζ ⊗ id` on `U(L) ≃ Sym(z(L)) ⊗ U([L, L])`
(`TauCeti.UniversalEnvelopingAlgebra.reductiveEnveloping`), followed by `K ⊗ U([L, L]) ≃ U([L, L])`.
-/
noncomputable def centralWeightHom : UL →ₐ[K] UD :=
  ((Algebra.TensorProduct.lid K UD).toAlgHom.comp
    (Algebra.TensorProduct.map (SymmetricAlgebra.lift ζ) (AlgHom.id K UD))).comp
    (reductiveEnveloping K L).toAlgHom

/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` sends a generator `x` to the scalar `ζ`
of its central component plus its component in the derived ideal. -/
theorem centralWeightHom_ι (x : L) :
    centralWeightHom K L ζ (ι K x) =
      algebraMap K UD (ζ (centerDerivedEquiv K L x).1) + ι K (centerDerivedEquiv K L x).2 := by
  rw [centralWeightHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, reductiveEnveloping_ι]
  simp [Algebra.smul_def]

/-- The `simp`-normal form of `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom_ι`, stated for
the canonical generators as `simp` writes them. -/
@[simp]
theorem centralWeightHom_ι' (x : L) :
    centralWeightHom K L ζ (mkAlgHom K L (TensorAlgebra.ι K x)) =
      algebraMap K UD (ζ (centerDerivedEquiv K L x).1) +
        mkAlgHom K (derivedSeries K L 1) (TensorAlgebra.ι K (centerDerivedEquiv K L x).2) := by
  simpa only [ι_apply] using centralWeightHom_ι K L ζ x

-- This and the next lemma are not `simp` lemmas: `simp` rewrites `ι K x` into
-- `mkAlgHom K L (TensorAlgebra.ι K x)`, and the `simp`-normal form is `centralWeightHom_ι'`.
/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` sends a central generator `z` to the
scalar `ζ z`. -/
theorem centralWeightHom_ι_center (z : center K L) :
    centralWeightHom K L ζ (ι K (z : L)) = algebraMap K UD (ζ z) := by
  rw [centralWeightHom_ι, centerDerivedEquiv_center, map_zero, add_zero]

/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is the identity on the generators of the
derived ideal. -/
theorem centralWeightHom_ι_derivedSeries (d : derivedSeries K L 1) :
    centralWeightHom K L ζ (ι K (d : L)) = ι K d := by
  rw [centralWeightHom_ι, centerDerivedEquiv_derivedSeries, map_zero, map_zero, zero_add]

/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is a retraction of the inclusion
`U([L, L]) → U(L)`. -/
@[simp]
theorem centralWeightHom_map_incl_derivedSeries (u : UD) :
    centralWeightHom K L ζ (map K (derivedSeries K L 1).incl u) = u := by
  induction u using induction_ι with
  | ι d => rw [map_ι, LieIdeal.incl_apply, centralWeightHom_ι_derivedSeries]
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv]

/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is surjective. -/
theorem centralWeightHom_surjective : Function.Surjective (centralWeightHom K L ζ) :=
  fun u ↦ ⟨_, centralWeightHom_map_incl_derivedSeries K L ζ u⟩

variable {K L} in
/-- **The centre acts through `ζ` on a module restricted along
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`**: a central element `z` acts as the scalar
`ζ z`. -/
theorem restrictScalars_centralWeightHom_ι_center_smul {N : ModuleCat.{w} UD} (z : center K L)
    (x : (ModuleCat.restrictScalars.{w} (centralWeightHom K L ζ : UL →+* UD)).obj N) :
    (ι K (z : L) : UL) • x = algebraMap K UL (ζ z) • x := by
  rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
  congr 1
  simp only [RingHom.coe_coe, centralWeightHom_ι_center, AlgHom.commutes]

end UniversalEnvelopingAlgebra

namespace WithCentralWeight

open _root_.TauCeti.UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L] (ζ : Module.Dual K (center K L))
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule (derivedSeries K L 1) M]
  [LieModule K (derivedSeries K L 1) M]
  [Module (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) M]
  [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) M]

local notation "UL" => _root_.UniversalEnvelopingAlgebra K L
local notation "UD" => _root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)

/-- **On `WithCentralWeight ζ M`, an element `u` of `U(L)` acts through
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ u`**, for the canonical `U(L)`-module
structure `TauCeti.UniversalEnvelopingAlgebra.asModule` of `WithCentralWeight ζ M` and any
`U([L, L])`-module structure on `M` compatible with its Lie action. -/
theorem asModule_smul_of
    (hM : ∀ (d : derivedSeries K L 1) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (u : UL) (m : M) :
    letI := asModule K L (WithCentralWeight ζ M)
    u • of ζ m = of ζ (centralWeightHom K L ζ u • m) := by
  let := asModule K L (WithCentralWeight ζ M)
  have := isScalarTower_asModule K L (WithCentralWeight ζ M)
  induction u using induction_ι generalizing m with
  | ι x =>
    rw [asModule_ι_smul, lie_of_eq_derivedSeriesProj, centralWeightHom_ι, add_smul,
      algebraMap_smul, hM, derivedSeriesProj_apply]
  | algebraMap r => rw [algebraMap_smul, AlgHom.commutes, algebraMap_smul, map_smul]
  | add u v hu hv => rw [add_smul, hu, hv, map_add, add_smul, map_add]
  | mul u v hu hv => rw [mul_smul, hv, hu, map_mul, mul_smul]

/-- **`WithCentralWeight ζ M` is the restriction of scalars of `M` along
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`**: the identification
`TauCeti.WithCentralWeight.of` is an isomorphism of `U(L)`-modules, for the canonical `U(L)`-module
structure `TauCeti.UniversalEnvelopingAlgebra.asModule` of `WithCentralWeight ζ M` and any
`U([L, L])`-module structure on `M` compatible with its Lie action. -/
noncomputable def restrictScalarsIso
    (hM : ∀ (d : derivedSeries K L 1) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆) :
    letI := asModule K L (WithCentralWeight ζ M)
    (ModuleCat.restrictScalars.{w} (centralWeightHom K L ζ : UL →+* UD)).obj
        (ModuleCat.of (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) M) ≅
      ModuleCat.of UL (WithCentralWeight ζ M) :=
  letI := asModule K L (WithCentralWeight ζ M)
  LinearEquiv.toModuleIso (X₁ := (ModuleCat.restrictScalars.{w}
      (centralWeightHom K L ζ : UL →+* UD)).obj
        (ModuleCat.of (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) M))
    (m₁ := ModuleCat.isModule _)
    { toFun m := of (M := M) ζ m
      invFun m := (of (M := M) ζ).symm m
      map_add' := map_add (of (M := M) ζ)
      map_smul' u m := (asModule_smul_of (M := M) ζ hM u m).symm
      left_inv := (of (M := M) ζ).symm_apply_apply
      right_inv := (of (M := M) ζ).apply_symm_apply }

/-- `TauCeti.WithCentralWeight.restrictScalarsIso` is `TauCeti.WithCentralWeight.of`. -/
@[simp]
theorem restrictScalarsIso_hom_apply
    (hM : ∀ (d : derivedSeries K L 1) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (m : M) :
    letI := asModule K L (WithCentralWeight ζ M)
    (restrictScalarsIso ζ hM).hom m = of ζ m :=
  (rfl)

/-- The inverse of `TauCeti.WithCentralWeight.restrictScalarsIso` is the inverse of
`TauCeti.WithCentralWeight.of`. -/
@[simp]
theorem restrictScalarsIso_inv_apply
    (hM : ∀ (d : derivedSeries K L 1) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (m : WithCentralWeight ζ M) :
    letI := asModule K L (WithCentralWeight ζ M)
    (restrictScalarsIso ζ hM).inv m = (of ζ).symm m :=
  (rfl)

section DirectSum

variable {ι : Type x} (M : ι → Type w) [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
  [∀ j, LieRingModule (derivedSeries K L 1) (M j)] [∀ j, LieModule K (derivedSeries K L 1) (M j)]
  [∀ j, Module (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) (M j)]
  [∀ j, IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) (M j)]

private theorem congrLinearEquiv_of_smul
    (hM : ∀ j (d : derivedSeries K L 1) (m : M j),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (u : UL) (x : ⨁ j, M j) :
    letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
    DirectSum.congrLinearEquiv (fun j ↦ of (M := M j) ζ) (centralWeightHom K L ζ u • x) =
      u • DirectSum.congrLinearEquiv (fun j ↦ of (M := M j) ζ) x := by
  classical
  let := fun j ↦ asModule K L (WithCentralWeight ζ (M j))
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | of j m =>
    rw [← DirectSum.of_smul, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of,
      DirectSum.lmap_of, ← DirectSum.of_smul, LinearEquiv.coe_toLinearMap,
      asModule_smul_of ζ (hM j)]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- **A direct sum restricted along `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is the
direct sum of the modules with central weight `ζ`**: the identifications
`TauCeti.WithCentralWeight.of` of the summands give an isomorphism of `U(L)`-modules, for the
canonical `U(L)`-module structures `TauCeti.UniversalEnvelopingAlgebra.asModule` of the
`WithCentralWeight ζ (M j)` and any `U([L, L])`-module structures on the `M j` compatible with their
Lie actions. -/
noncomputable def restrictScalarsDirectSumIso
    (hM : ∀ j (d : derivedSeries K L 1) (m : M j),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆) :
    letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
    (ModuleCat.restrictScalars.{max w x} (centralWeightHom K L ζ : UL →+* UD)).obj
        (ModuleCat.of (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) (⨁ j, M j)) ≅
      ModuleCat.of UL (⨁ j, WithCentralWeight ζ (M j)) :=
  letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
  LinearEquiv.toModuleIso (X₁ := (ModuleCat.restrictScalars.{max w x}
      (centralWeightHom K L ζ : UL →+* UD)).obj
        (ModuleCat.of (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) (⨁ j, M j)))
    (m₁ := ModuleCat.isModule _)
    { toAddEquiv := (DirectSum.congrLinearEquiv fun j ↦ of (M := M j) ζ).toAddEquiv
      map_smul' u x := congrLinearEquiv_of_smul ζ M hM u x }

/-- `TauCeti.WithCentralWeight.restrictScalarsDirectSumIso` is `TauCeti.WithCentralWeight.of` on
each component. -/
@[simp]
theorem restrictScalarsDirectSumIso_hom_apply
    (hM : ∀ j (d : derivedSeries K L 1) (m : M j),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (x : ⨁ j, M j) (j : ι) :
    letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
    (restrictScalarsDirectSumIso ζ M hM).hom x j = of ζ (x j) :=
  (rfl)

end DirectSum

end WithCentralWeight

end TauCeti
