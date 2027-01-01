/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Lie.Reductive.Enveloping.Center
public import TauCeti.Algebra.Lie.Reductive.WithCentralWeight
public import TauCeti.Algebra.Lie.UniversalEnveloping.ComplementaryIdeals.Specialization
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Algebra.Tower

/-!
# Specializing the centre of a reductive enveloping algebra to a central weight

Let `L` be a finite-dimensional reductive Lie algebra over a field `K` of characteristic zero, so
that `U(L) ≃ Sym(z(L)) ⊗ U([L, L])`
(`TauCeti.UniversalEnvelopingAlgebra.reductiveEnveloping`). A linear form `ζ` on the centre `z(L)`
extends to an algebra homomorphism `Sym(z(L)) → K`, and tensoring it with the identity of
`U([L, L])` gives the algebra homomorphism

`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ : U(L) → U([L, L])`,

which sends a central element `z` to the scalar `ζ z` and is the identity on `U([L, L])`. It is the
case of the complementary ideals `z(L)` and `[L, L]` of
`TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl`.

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
* `UniversalEnvelopingAlgebra.centralWeightHom_reductiveEnveloping_symm_tmul`: `centralWeightHom ζ`
  is `ζ ⊗ id` on `U(L) ≃ Sym(z(L)) ⊗ U([L, L])`.
* `UniversalEnvelopingAlgebra.centralWeightHom_map_incl_center`: on `U(z(L))`,
  `centralWeightHom ζ` is the extension of `ζ` to `Sym(z(L))`.
* `UniversalEnvelopingAlgebra.centralWeightHom_map_incl_derivedSeries`: `centralWeightHom ζ` is a
  retraction of the inclusion `U([L, L]) → U(L)`; in particular it is surjective.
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

open scoped DirectSum TensorProduct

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
`TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl` for the central/derived splitting, that
is, `ζ ⊗ id` on `U(L) ≃ Sym(z(L)) ⊗ U([L, L])`
(`TauCeti.UniversalEnvelopingAlgebra.reductiveEnveloping`), followed by `K ⊗ U([L, L]) ≃ U([L, L])`.
-/
noncomputable def centralWeightHom : UL →ₐ[K] UD :=
  specializationOfIsCompl K (center K L) (derivedSeries K L 1) (isCompl_center_derivedSeries K L) ζ

/-- The definition of `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom`, for use outside this
module. -/
theorem centralWeightHom_def :
    centralWeightHom K L ζ = specializationOfIsCompl K (center K L) (derivedSeries K L 1)
      (isCompl_center_derivedSeries K L) ζ :=
  (rfl)

/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` sends a generator `x` to the scalar `ζ`
of its central component plus its component in the derived ideal. -/
theorem centralWeightHom_ι (x : L) :
    centralWeightHom K L ζ (ι K x) =
      algebraMap K UD (ζ (centerDerivedEquiv K L x).1) + ι K (centerDerivedEquiv K L x).2 := by
  rw [centralWeightHom, specializationOfIsCompl_ι, centerDerivedEquiv_def]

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
  rw [centralWeightHom, specializationOfIsCompl_ι_left]

/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is the identity on the generators of the
derived ideal. -/
theorem centralWeightHom_ι_derivedSeries (d : derivedSeries K L 1) :
    centralWeightHom K L ζ (ι K (d : L)) = ι K d := by
  rw [centralWeightHom, specializationOfIsCompl_ι_right]

-- Not a `simp` lemma: `simp` first rewrites the argument by
-- `UniversalEnvelopingAlgebra.reductiveEnveloping_symm_tmul`.
/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is `ζ ⊗ id` on
`U(L) ≃ Sym(z(L)) ⊗ U([L, L])`: it sends the pure tensor `a ⊗ u` to `ζ(a) • u`, for the extension
of `ζ` to `Sym(z(L))`. -/
theorem _root_.UniversalEnvelopingAlgebra.centralWeightHom_reductiveEnveloping_symm_tmul
    (a : SymmetricAlgebra K (center K L)) (u : UD) :
    centralWeightHom K L ζ ((reductiveEnveloping K L).symm (a ⊗ₜ[K] u)) =
      SymmetricAlgebra.lift ζ a • u := by
  rw [centralWeightHom, reductiveEnveloping_def,
    specializationOfIsCompl_envelopingEquivOfIsCompl_symm_tmul]

/-- On the inclusion of the centre, `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is the
extension of `ζ` to `Sym(z(L))`, through the abelian comparison `U(z(L)) ≃ Sym(z(L))`. -/
@[simp]
theorem _root_.UniversalEnvelopingAlgebra.centralWeightHom_map_incl_center
    (a : _root_.UniversalEnvelopingAlgebra K (center K L)) :
    centralWeightHom K L ζ (map K (center K L).incl a) =
      algebraMap K UD (SymmetricAlgebra.lift ζ ((symmetricAlgebraEquiv K (center K L)).symm a)) :=
  a.specializationOfIsCompl_map_incl_left K _ _ (isCompl_center_derivedSeries K L) ζ

/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is a retraction of the inclusion
`U([L, L]) → U(L)`. -/
@[simp]
theorem _root_.UniversalEnvelopingAlgebra.centralWeightHom_map_incl_derivedSeries (u : UD) :
    centralWeightHom K L ζ (map K (derivedSeries K L 1).incl u) = u :=
  u.specializationOfIsCompl_map_incl_right K _ _ (isCompl_center_derivedSeries K L) ζ

/-- `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is surjective. -/
theorem centralWeightHom_surjective : Function.Surjective (centralWeightHom K L ζ) :=
  specializationOfIsCompl_surjective K _ _ _ ζ

variable {K L} in
/-- **The centre acts through `ζ` on a module restricted along
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`**: a central element `z` acts as the scalar
`ζ z`. -/
theorem restrictScalars_centralWeightHom_ι_center_smul {N : ModuleCat.{w} UD} (z : center K L)
    (x : (ModuleCat.restrictScalars.{w} (centralWeightHom K L ζ : UL →+* UD)).obj N) :
    (ι K (z : L) : UL) • x = algebraMap K UL (ζ z) • x :=
  restrictScalars_specializationOfIsCompl_ι_left_smul _ ζ z x

end UniversalEnvelopingAlgebra

namespace WithCentralWeight

open _root_.TauCeti.UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L] (ζ : Module.Dual K (center K L))
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule (derivedSeries K L 1) M]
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
    letI := lieModule_of_ι_smul hM
    letI := asModule K L (WithCentralWeight ζ M)
    u • of ζ m = of ζ (centralWeightHom K L ζ u • m) := by
  let := lieModule_of_ι_smul hM
  let := asModule K L (WithCentralWeight ζ M)
  have := isScalarTower_asModule K L (WithCentralWeight ζ M)
  -- `U(L)` acts on `M` through `centralWeightHom ζ`; for this action `of ζ` is `U(L)`-linear, as
  -- it is equivariant for the generators.
  let : Module UL M := Module.compHom M (centralWeightHom K L ζ).toRingHom
  have := (centralWeightHom K L ζ).isScalarTower_compHom (M := M)
  refine (map_smul_of_map_ι_smul (of (M := M) ζ).toLinearMap (fun x m ↦ ?_) u m).symm
  rw [LinearEquiv.coe_toLinearMap, asModule_ι_smul, lie_of_eq_derivedSeriesProj,
    derivedSeriesProj_apply, ← hM]
  simp [MulAction.compHom_smul_def, add_smul, algebraMap_smul]

/-- **`WithCentralWeight ζ M` is the restriction of scalars of `M` along
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`**: the identification
`TauCeti.WithCentralWeight.of` is an isomorphism of `U(L)`-modules, for the canonical `U(L)`-module
structure `TauCeti.UniversalEnvelopingAlgebra.asModule` of `WithCentralWeight ζ M` and any
`U([L, L])`-module structure on `M` compatible with its Lie action. -/
noncomputable def restrictScalarsIso
    (hM : ∀ (d : derivedSeries K L 1) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆) :
    letI := lieModule_of_ι_smul hM
    letI := asModule K L (WithCentralWeight ζ M)
    (ModuleCat.restrictScalars.{w} (centralWeightHom K L ζ : UL →+* UD)).obj
        (ModuleCat.of (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) M) ≅
      ModuleCat.of UL (WithCentralWeight ζ M) :=
  letI := lieModule_of_ι_smul hM
  letI := asModule K L (WithCentralWeight ζ M)
  RingHom.restrictScalarsIsoOfAddEquiv (centralWeightHom K L ζ : UL →+* UD)
    (Z := ModuleCat.of UD M) (W := ModuleCat.of UL (WithCentralWeight ζ M))
    (of (M := M) ζ).toAddEquiv fun u m ↦ (asModule_smul_of ζ hM u m).symm

/-- `TauCeti.WithCentralWeight.restrictScalarsIso` is `TauCeti.WithCentralWeight.of`. -/
@[simp]
theorem restrictScalarsIso_hom_apply
    (hM : ∀ (d : derivedSeries K L 1) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (m : M) :
    letI := lieModule_of_ι_smul hM
    letI := asModule K L (WithCentralWeight ζ M)
    (restrictScalarsIso ζ hM).hom m = of ζ m := by
  rw [restrictScalarsIso]
  exact RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _

/-- The inverse of `TauCeti.WithCentralWeight.restrictScalarsIso` is the inverse of
`TauCeti.WithCentralWeight.of`. -/
@[simp]
theorem restrictScalarsIso_inv_apply
    (hM : ∀ (d : derivedSeries K L 1) (m : M),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (m : WithCentralWeight ζ M) :
    letI := lieModule_of_ι_smul hM
    letI := asModule K L (WithCentralWeight ζ M)
    (restrictScalarsIso ζ hM).inv m = (of ζ).symm m := by
  rw [restrictScalarsIso]
  exact RingHom.restrictScalarsIsoOfAddEquiv_inv_apply _ _ _ _

section DirectSum

variable {ι : Type x} (M : ι → Type w) [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
  [∀ j, LieRingModule (derivedSeries K L 1) (M j)]
  [∀ j, Module (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) (M j)]
  [∀ j, IsScalarTower K (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) (M j)]

private theorem congrLinearEquiv_of_smul
    (hM : ∀ j (d : derivedSeries K L 1) (m : M j),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (u : UL) (x : ⨁ j, M j) :
    letI (j : ι) := lieModule_of_ι_smul (hM j)
    letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
    DirectSum.congrLinearEquiv (fun j ↦ of (M := M j) ζ) (centralWeightHom K L ζ u • x) =
      u • DirectSum.congrLinearEquiv (fun j ↦ of (M := M j) ζ) x :=
  DirectSum.ext fun j ↦ by
    simp only [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply, DirectSum.smul_apply,
      LinearEquiv.coe_toLinearMap, asModule_smul_of ζ (hM j)]

/-- **A direct sum restricted along `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ` is the
direct sum of the modules with central weight `ζ`**: the identifications
`TauCeti.WithCentralWeight.of` of the summands give an isomorphism of `U(L)`-modules, for the
canonical `U(L)`-module structures `TauCeti.UniversalEnvelopingAlgebra.asModule` of the
`WithCentralWeight ζ (M j)` and any `U([L, L])`-module structures on the `M j` compatible with their
Lie actions. -/
noncomputable def restrictScalarsDirectSumIso
    (hM : ∀ j (d : derivedSeries K L 1) (m : M j),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆) :
    letI (j : ι) := lieModule_of_ι_smul (hM j)
    letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
    (ModuleCat.restrictScalars.{max w x} (centralWeightHom K L ζ : UL →+* UD)).obj
        (ModuleCat.of (_root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)) (⨁ j, M j)) ≅
      ModuleCat.of UL (⨁ j, WithCentralWeight ζ (M j)) :=
  letI (j : ι) := lieModule_of_ι_smul (hM j)
  letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
  RingHom.restrictScalarsIsoOfAddEquiv (centralWeightHom K L ζ : UL →+* UD)
    (Z := ModuleCat.of UD (⨁ j, M j)) (W := ModuleCat.of UL (⨁ j, WithCentralWeight ζ (M j)))
    (DirectSum.congrLinearEquiv fun j ↦ of (M := M j) ζ).toAddEquiv
      (congrLinearEquiv_of_smul ζ M hM)

/-- `TauCeti.WithCentralWeight.restrictScalarsDirectSumIso` is `TauCeti.WithCentralWeight.of` on
each component. -/
@[simp]
theorem restrictScalarsDirectSumIso_hom_apply
    (hM : ∀ j (d : derivedSeries K L 1) (m : M j),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (x : ⨁ j, M j) (j : ι) :
    letI (j : ι) := lieModule_of_ι_smul (hM j)
    letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
    (restrictScalarsDirectSumIso ζ M hM).hom x j = of ζ (x j) := by
  have h : DirectSum.congrLinearEquiv (fun j ↦ of (M := M j) ζ) x j = of ζ (x j) := by
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap]
  rw [restrictScalarsDirectSumIso]
  exact (congrArg (fun y : ⨁ j, WithCentralWeight ζ (M j) ↦ y j)
    (RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _)).trans h

/-- The inverse of `TauCeti.WithCentralWeight.restrictScalarsDirectSumIso` is the inverse of
`TauCeti.WithCentralWeight.of` on each component. -/
@[simp]
theorem restrictScalarsDirectSumIso_inv_apply
    (hM : ∀ j (d : derivedSeries K L 1) (m : M j),
      _root_.UniversalEnvelopingAlgebra.ι K d • m = ⁅d, m⁆)
    (x : ⨁ j, WithCentralWeight ζ (M j)) (j : ι) :
    letI (j : ι) := lieModule_of_ι_smul (hM j)
    letI (j : ι) := asModule K L (WithCentralWeight ζ (M j))
    DFunLike.coe (F := ⨁ j, M j) ((restrictScalarsDirectSumIso ζ M hM).inv x) j =
      (of ζ).symm (x j) := by
  let (j : ι) := lieModule_of_ι_smul (hM j)
  let (j : ι) := asModule K L (WithCentralWeight ζ (M j))
  rw [LinearEquiv.eq_symm_apply]
  exact (restrictScalarsDirectSumIso_hom_apply ζ M hM _ j).symm.trans
    (congrArg (fun y : ⨁ j, WithCentralWeight ζ (M j) ↦ y j)
      (Iso.inv_hom_id_apply (restrictScalarsDirectSumIso ζ M hM) x))

end DirectSum

end WithCentralWeight

end TauCeti
