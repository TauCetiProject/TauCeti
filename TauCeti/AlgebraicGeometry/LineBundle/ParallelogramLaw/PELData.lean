/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.NumberTheory.NumberField.CMField.PELData

/-!
# The laws of the class of a theta embedding for PEL data

Let `D` be PEL data over a CM field `E` (`TauCeti.PELData`), with its integer `β` satisfying
`conj β = 1 - β`, and let `G` be a commutative group scheme over `S` with an action
`ρ : 𝓞 E →+* End (CommGrp.mk G)` of `𝓞_E`, as for abelian schemes with `𝓞_E`-action (see
`TauCeti.AlgebraicGeometry.AbelianScheme.endBaseChange`). The endomorphism `ρ a` acts on
`T`-points by `x ↦ x ≫ (ρ a).asHom.hom.hom.hom`, written `a x` below. A class `c` of line bundles
on `G` (for instance the class of the line bundle of a projective embedding by theta coordinates)
*has the class laws for `D`* (`TauCeti.PELData.HasClassLaws`) if

* `c` satisfies the parallelogram law
  (`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw`);
* `1 - β`, the conjugate of `β`, is adjoint to `β` for the pairing of `c`:
  `⟨β x, y⟩_c = ⟨x, (1 - β) y⟩_c`;
* the pairing determines the pull-backs of `c` up to its pull-back along the unit point:
  `y^*c = ⟨β y, y⟩_c + 0^*c`.

These are the conditions on the class `[N]` of the projective embedding of a theta family. The
Picard group is written multiplicatively in the code, so `+` above is `*` there.

## Main results

* `TauCeti.PELData.HasClassLaws.pairing_pow_beta`: `⟨βᵏ x, y⟩_c = ⟨x, (1 - β)ᵏ y⟩_c`.

## Provenance

The definition follows `New.PEL.HasClassLaws` (with `New.PEL.HasClassLaws.parallelogramLaw`,
`pairing_smul_beta` and `atPoint_eq`) in `Lib/Shimura/ThetaModuli/PELThetaTori.lean` of the folder
`grh` of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
(Apache 2.0, Copyright 2026 Anthropic, PBC). The derived identities are new.
-/

public section

open CategoryTheory MonObj NumberField

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace PELData

open AlgebraicGeometry.LineBundleClass

universe u v w

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type v} [Fintype n]

/-- **The class laws for PEL data.** A line bundle class `c` on a commutative group scheme `G`
over `S` with an action `ρ` of `𝓞_E` has the class laws for the PEL data `D` if it satisfies the
parallelogram law, `1 - β` is adjoint to `β` for its pairing, `⟨β x, y⟩_c = ⟨x, (1 - β) y⟩_c`,
and its pull-back along every point `y` is `⟨β y, y⟩_c + 0^*c`, for all points `x, y` with values
in any scheme over `S`. -/
structure HasClassLaws (D : PELData E Φ φ₀ n) {S : AlgebraicGeometry.Scheme.{w}} {G : Over S}
    [GrpObj G] [IsCommMonObj G] (ρ : 𝓞 E →+* End (CommGrp.mk G))
    (c : AlgebraicGeometry.LineBundleClass G.left) : Prop where
  /-- The class satisfies the parallelogram law. -/
  parallelogramLaw : ParallelogramLaw c
  /-- `1 - β`, the conjugate of `β`, is adjoint to `β` for the pairing of the class. -/
  pairing_beta {T : Over S} (x y : T ⟶ G) :
    pairing c (x ≫ (ρ D.beta).asHom.hom.hom.hom) y =
      pairing c x (y ≫ (ρ (1 - D.beta)).asHom.hom.hom.hom)
  /-- The pull-back along a point `y` is `⟨β y, y⟩` plus the pull-back along the unit point. -/
  pullback_eq {T : Over S} (y : T ⟶ G) :
    pullback y.left c =
      pairing c (y ≫ (ρ D.beta).asHom.hom.hom.hom) y * pullback (1 : T ⟶ G).left c

namespace HasClassLaws

variable {D : PELData E Φ φ₀ n} {S : AlgebraicGeometry.Scheme.{w}} {G : Over S} [GrpObj G]
  [IsCommMonObj G] {ρ : 𝓞 E →+* End (CommGrp.mk G)} {c : AlgebraicGeometry.LineBundleClass G.left}

/-- `(1 - β)ᵏ` is adjoint to `βᵏ` for the pairing: `⟨βᵏ x, y⟩_c = ⟨x, (1 - β)ᵏ y⟩_c`. -/
theorem pairing_pow_beta (h : D.HasClassLaws ρ c) {T : Over S} (k : ℕ) (x y : T ⟶ G) :
    pairing c (x ≫ (ρ (D.beta ^ k)).asHom.hom.hom.hom) y =
      pairing c x (y ≫ (ρ ((1 - D.beta) ^ k)).asHom.hom.hom.hom) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, map_one, End.one_asHom]
    -- `(𝟙 _).hom.hom.hom` is `𝟙 G` by definition; there is no simp lemma through all three layers
    rfl
  | succ k ih =>
    -- the action of a product is the composite of the actions, the right factor first
    have hmul (a b : 𝓞 E) : (ρ (a * b)).asHom.hom.hom.hom =
        (ρ b).asHom.hom.hom.hom ≫ (ρ a).asHom.hom.hom.hom := by
      rw [map_mul, End.mul_asHom]
      -- the three `.hom` projections of a composite are the composite by definition
      rfl
    rw [pow_succ, hmul, ← Category.assoc, ih, h.pairing_beta, pow_succ', hmul, Category.assoc]

end HasClassLaws

end PELData

end TauCeti
