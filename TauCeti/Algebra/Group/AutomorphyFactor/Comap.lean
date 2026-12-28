/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Basic
import TauCeti.Algebra.GroupAction.TypeTags

/-!
# Pulling back an automorphy factor

Let `J` be an automorphy factor for the action of a monoid `G'` on `X'`. A monoid homomorphism
`ρ : G → G'` and a map `F : X → X'` with `F (g • x) = ρ g • F x` pull `J` back to the automorphy
factor `(g, x) ↦ J (ρ g) (F x)` for the action of `G` on `X`
(`TauCeti.AutomorphicBundles.AutomorphyFactor.comap`).

For the translations of modules `V` and `V'` by submodules `L` and `L'`, the equivariance reads
`F (z + l) = F z + f l` for a homomorphism `f : L → L'`
(`TauCeti.AutomorphicBundles.AutomorphyFactor.comapTranslation`). This is the case of a map of
complex tori `V / L → V' / L'` and its lift `F` to the universal covers.

## Main definitions

* `TauCeti.AutomorphicBundles.AutomorphyFactor.comap`: the pull-back along an equivariant map.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.comapTranslation`: the pull-back of a factor for
  the translations by a submodule.
-/

public section

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

section Comap

variable {G G' G'' X X' X'' H : Type*} [Monoid G] [MulAction G X] [Monoid G'] [MulAction G' X']
  [Monoid G''] [MulAction G'' X'']

/-- The pull-back `(g, x) ↦ J (ρ g) (F x)` of an automorphy factor along a map `F` that is
equivariant for a monoid homomorphism `ρ`. -/
def comap [Monoid H] (J : AutomorphyFactor G' X' H) (ρ : G →* G') (F : X → X')
    (hF : ∀ g x, F (g • x) = ρ g • F x) : AutomorphyFactor G X H where
  toFun g x := J (ρ g) (F x)
  map_one' x := by simp
  map_mul' g h x := by simp [hF]

@[simp]
theorem comap_apply [Monoid H] (J : AutomorphyFactor G' X' H) (ρ : G →* G') (F : X → X')
    (hF : ∀ g x, F (g • x) = ρ g • F x) (g : G) (x : X) :
    J.comap ρ F hF g x = J (ρ g) (F x) := (rfl)

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem comap_id [Monoid H] (J : AutomorphyFactor G X H) :
    J.comap (MonoidHom.id G) id (fun _ _ ↦ rfl) = J := by
  ext; simp

/-- Pulling back twice is pulling back along the composites. -/
@[simp]
theorem comap_comap [Monoid H] (J : AutomorphyFactor G'' X'' H) (ρ' : G' →* G'') (F' : X' → X'')
    (hF' : ∀ g x, F' (g • x) = ρ' g • F' x) (ρ : G →* G') (F : X → X')
    (hF : ∀ g x, F (g • x) = ρ g • F x) :
    (J.comap ρ' F' hF').comap ρ F hF =
      J.comap (ρ'.comp ρ) (F' ∘ F) (fun g x ↦ by simp [hF, hF']) := by
  ext; simp

/-- The pull-back of the trivial automorphy factor is trivial. -/
@[simp]
theorem one_comap [Monoid H] (ρ : G →* G') (F : X → X') (hF : ∀ g x, F (g • x) = ρ g • F x) :
    (1 : AutomorphyFactor G' X' H).comap ρ F hF = 1 := by
  ext; simp

/-- Pull-back is multiplicative in the automorphy factor. -/
@[simp]
theorem mul_comap [CommMonoid H] (J J' : AutomorphyFactor G' X' H) (ρ : G →* G') (F : X → X')
    (hF : ∀ g x, F (g • x) = ρ g • F x) :
    (J * J').comap ρ F hF = J.comap ρ F hF * J'.comap ρ F hF := by
  ext; simp

end Comap

section Translation

open Multiplicative

variable {R V V' H : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid V']
  [Module R V'] {L : Submodule R V} {L' : Submodule R V'} [Monoid H]

/-- The pull-back of an automorphy factor for the translations of `V'` by `L'`, along a map
`F : V → V'` that carries translation by `l ∈ L` to translation by `f l ∈ L'`. -/
def comapTranslation (J : AutomorphyFactor (Multiplicative L') V' H) (f : L →+ L') (F : V → V')
    (hF : ∀ (l : L) (z : V), F (z + l) = F z + f l) : AutomorphyFactor (Multiplicative L) V H :=
  J.comap f.toMultiplicative F fun g z ↦ by
    rw [Submodule.multiplicative_smul_eq_add, Submodule.multiplicative_smul_eq_add,
      add_comm _ z, hF, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
      Function.comp_apply, toAdd_ofAdd, add_comm]

/-- The values of the pull-back, written additively. -/
@[simp]
theorem comapTranslation_apply_ofAdd (J : AutomorphyFactor (Multiplicative L') V' H)
    (f : L →+ L') (F : V → V') (hF : ∀ (l : L) (z : V), F (z + l) = F z + f l) (l : L) (z : V) :
    J.comapTranslation f F hF (ofAdd l) z = J (ofAdd (f l)) (F z) := (rfl)

end Translation

end TauCeti.AutomorphicBundles.AutomorphyFactor
