/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Lie.UniversalEnveloping.ComplementaryIdeals

/-!
# Specializing an abelian ideal with a complementary ideal to a linear form

Let `I` and `J` be complementary ideals of a Lie algebra `L` over a commutative ring `R`, with `I`
abelian, so that `U(L) ≃ Sym(I) ⊗ U(J)`
(`TauCeti.UniversalEnvelopingAlgebra.envelopingEquivOfIsCompl`). A linear form `ζ` on `I` extends to
an algebra homomorphism `Sym(I) → R`, and tensoring it with the identity of `U(J)` gives the algebra
homomorphism

`TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl R I J h ζ : U(L) → U(J)`,

which sends an element `z` of `I` to the scalar `ζ z` and is the identity on `U(J)`. On a
`U(J)`-module with scalars restricted along it, `I` acts through `ζ`.

For the centre and the derived ideal of a reductive Lie algebra this is
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom`.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl`: the algebra homomorphism
  `U(L) → U(J)` specializing `I` to `ζ`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl_ι`: the value on a generator.
* `UniversalEnvelopingAlgebra.specializationOfIsCompl_envelopingEquivOfIsCompl_symm_tmul`: the
  specialization is `ζ ⊗ id` on `U(L) ≃ Sym(I) ⊗ U(J)`.
* `UniversalEnvelopingAlgebra.specializationOfIsCompl_map_incl_left`: on `U(I)` the specialization
  is the extension of `ζ` to `Sym(I)`.
* `UniversalEnvelopingAlgebra.specializationOfIsCompl_map_incl_right`: the specialization is a
  retraction of the inclusion `U(J) → U(L)`; in particular it is surjective.
* `TauCeti.UniversalEnvelopingAlgebra.restrictScalars_specializationOfIsCompl_ι_left_smul`: `I` acts
  through `ζ` on every module restricted along the specialization.

## References

* J. Dixmier, *Enveloping Algebras*, §1.6.
-/

public section

universe u v w

namespace TauCeti.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra
open scoped TensorProduct

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  (I J : LieIdeal R L) (h : IsCompl I J) [IsLieAbelian I] (ζ : Module.Dual R I)

local notation "UL" => _root_.UniversalEnvelopingAlgebra R L
local notation "UJ" => _root_.UniversalEnvelopingAlgebra R J

/-- **Specializing an abelian ideal to a linear form**: for complementary ideals `I` and `J` with
`I` abelian, the algebra homomorphism `U(L) → U(J)` which sends an element `z` of `I` to the scalar
`ζ z` and is the identity on `U(J)`. It is `ζ ⊗ id` on `U(L) ≃ Sym(I) ⊗ U(J)`
(`TauCeti.UniversalEnvelopingAlgebra.envelopingEquivOfIsCompl`), followed by `R ⊗ U(J) ≃ U(J)`. -/
noncomputable def specializationOfIsCompl : UL →ₐ[R] UJ :=
  ((Algebra.TensorProduct.lid R UJ).toAlgHom.comp
    (Algebra.TensorProduct.map (SymmetricAlgebra.lift ζ) (AlgHom.id R UJ))).comp
    (envelopingEquivOfIsCompl R I J h).toAlgHom

/-- `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl` sends a generator `x` to the scalar
`ζ` of its component in `I` plus its component in `J`. -/
theorem specializationOfIsCompl_ι (x : L) :
    specializationOfIsCompl R I J h ζ (ι R x) =
      algebraMap R UJ (ζ ((LieIdeal.prodEquivOfIsCompl I J h).symm x).1) +
        ι R ((LieIdeal.prodEquivOfIsCompl I J h).symm x).2 := by
  rw [specializationOfIsCompl, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    envelopingEquivOfIsCompl_ι]
  simp [Algebra.smul_def]

/-- The `simp`-normal form of `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl_ι`, stated
for the canonical generators as `simp` writes them. -/
@[simp]
theorem specializationOfIsCompl_ι' (x : L) :
    specializationOfIsCompl R I J h ζ (mkAlgHom R L (TensorAlgebra.ι R x)) =
      algebraMap R UJ (ζ ((LieIdeal.prodEquivOfIsCompl I J h).symm x).1) +
        mkAlgHom R J (TensorAlgebra.ι R ((LieIdeal.prodEquivOfIsCompl I J h).symm x).2) := by
  simpa only [ι_apply] using specializationOfIsCompl_ι R I J h ζ x

-- This and the next lemma are not `simp` lemmas: `simp` rewrites `ι R x` into
-- `mkAlgHom R L (TensorAlgebra.ι R x)`, and the `simp`-normal form is
-- `specializationOfIsCompl_ι'`.
/-- `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl` sends a generator `z` in `I` to the
scalar `ζ z`. -/
theorem specializationOfIsCompl_ι_left (z : I) :
    specializationOfIsCompl R I J h ζ (ι R (z : L)) = algebraMap R UJ (ζ z) := by
  rw [specializationOfIsCompl_ι, LieIdeal.prodEquivOfIsCompl_symm_apply_left, map_zero, add_zero]

/-- `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl` is the identity on the generators
in `J`. -/
theorem specializationOfIsCompl_ι_right (d : J) :
    specializationOfIsCompl R I J h ζ (ι R (d : L)) = ι R d := by
  rw [specializationOfIsCompl_ι, LieIdeal.prodEquivOfIsCompl_symm_apply_right, map_zero, map_zero,
    zero_add]

-- Not a `simp` lemma: `simp` first rewrites the argument by
-- `UniversalEnvelopingAlgebra.envelopingEquivOfIsCompl_symm_tmul`.
/-- `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl` is `ζ ⊗ id` on
`U(L) ≃ Sym(I) ⊗ U(J)`: it sends the pure tensor `a ⊗ u` to `ζ(a) • u`, for the extension of `ζ` to
`Sym(I)`. -/
theorem _root_.UniversalEnvelopingAlgebra.specializationOfIsCompl_envelopingEquivOfIsCompl_symm_tmul
    (a : SymmetricAlgebra R I) (u : UJ) :
    specializationOfIsCompl R I J h ζ ((envelopingEquivOfIsCompl R I J h).symm (a ⊗ₜ[R] u)) =
      SymmetricAlgebra.lift ζ a • u := by
  simp [specializationOfIsCompl, -envelopingEquivOfIsCompl_symm_tmul]

/-- On the inclusion of `I`, `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl` is the
extension of `ζ` to `Sym(I)`, through the abelian comparison `U(I) ≃ Sym(I)`. -/
@[simp]
theorem _root_.UniversalEnvelopingAlgebra.specializationOfIsCompl_map_incl_left
    (a : _root_.UniversalEnvelopingAlgebra R I) :
    specializationOfIsCompl R I J h ζ (map R I.incl a) =
      algebraMap R UJ (SymmetricAlgebra.lift ζ ((symmetricAlgebraEquiv R I).symm a)) := by
  simp [specializationOfIsCompl, Algebra.algebraMap_eq_smul_one]

/-- `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl` is a retraction of the inclusion
`U(J) → U(L)`. -/
@[simp]
theorem _root_.UniversalEnvelopingAlgebra.specializationOfIsCompl_map_incl_right (u : UJ) :
    specializationOfIsCompl R I J h ζ (map R J.incl u) = u := by
  simp [specializationOfIsCompl]

/-- `TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl` is surjective. -/
theorem specializationOfIsCompl_surjective :
    Function.Surjective (specializationOfIsCompl R I J h ζ) :=
  fun u ↦ ⟨_, u.specializationOfIsCompl_map_incl_right R I J h ζ⟩

variable {R I J} in
/-- **The ideal `I` acts through `ζ` on a module restricted along
`TauCeti.UniversalEnvelopingAlgebra.specializationOfIsCompl`**: an element `z` of `I` acts as the
scalar `ζ z`. -/
theorem restrictScalars_specializationOfIsCompl_ι_left_smul {N : ModuleCat.{w} UJ} (z : I)
    (x : (ModuleCat.restrictScalars.{w}
      (specializationOfIsCompl R I J h ζ : UL →+* UJ)).obj N) :
    (ι R (z : L) : UL) • x = algebraMap R UL (ζ z) • x := by
  rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
  congr 1
  simp only [RingHom.coe_coe, specializationOfIsCompl_ι_left, AlgHom.commutes]

end TauCeti.UniversalEnvelopingAlgebra
