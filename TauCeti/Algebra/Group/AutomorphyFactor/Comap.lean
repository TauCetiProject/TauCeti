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

variable (ρ : G →* G') (F : X → X') (hF : ∀ g x, F (g • x) = ρ g • F x)

@[simp]
theorem pow_comap [CommMonoid H] (J : AutomorphyFactor G' X' H) (n : ℕ) :
    (J ^ n).comap ρ F hF = J.comap ρ F hF ^ n :=
  ext fun _ _ ↦ rfl

@[simp]
theorem inv_comap [CommGroup H] (J : AutomorphyFactor G' X' H) :
    (J⁻¹).comap ρ F hF = (J.comap ρ F hF)⁻¹ :=
  ext fun _ _ ↦ rfl

@[simp]
theorem div_comap [CommGroup H] (J K : AutomorphyFactor G' X' H) :
    (J / K).comap ρ F hF = J.comap ρ F hF / K.comap ρ F hF :=
  ext fun _ _ ↦ rfl

@[simp]
theorem zpow_comap [CommGroup H] (J : AutomorphyFactor G' X' H) (k : ℤ) :
    (J ^ k).comap ρ F hF = J.comap ρ F hF ^ k :=
  ext fun _ _ ↦ rfl

/-- A frame change pulls back by precomposing the frame with the base map. -/
@[simp]
theorem comap_changeFrame [Group H] (J : AutomorphyFactor G' X' H) (u : X' → H) :
    (J.changeFrame u).comap ρ F hF = (J.comap ρ F hF).changeFrame (u ∘ F) := by
  ext g x
  simp [hF]

/-- Pull-back detects equality of factors when both maps are surjective. -/
theorem comap_injective [Monoid H] (hρ : Function.Surjective ρ) (hF' : Function.Surjective F) :
    Function.Injective (fun J : AutomorphyFactor G' X' H ↦ J.comap ρ F hF) := by
  intro J K h
  apply ext
  simp only [hρ.forall, hF'.forall]
  exact fun g x ↦ congrArg (fun L : AutomorphyFactor G X H ↦ L g x) h

/-- A function is a section exactly when its pull-back along two surjections is a section. -/
theorem comp_mem_sections_comap_iff [Monoid H] (J : AutomorphyFactor G' X' H)
    (hρ : Function.Surjective ρ) (hF' : Function.Surjective F) {R V : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] [DistribMulAction H V] [SMulCommClass H R V] {f : X' → V} :
    f ∘ F ∈ (J.comap ρ F hF).sections R V ↔ f ∈ J.sections R V := by
  simp only [mem_sections_iff, Function.comp_apply, hF, comap_apply, hρ.forall, hF'.forall]

end Comap

section Restriction

variable {G Q X H : Type*} [Monoid G] [Monoid Q] [MulAction G X] [MulAction Q X] [Monoid H]
  (K : AutomorphyFactor Q X H) (q : G →* Q) (hact : ∀ g (x : X), q g • x = g • x)

/-- Restriction along a surjection does not change the transformation law on functions. -/
@[simp]
theorem sections_comap (hq : Function.Surjective q) (R V : Type*) [Semiring R]
    [AddCommMonoid V] [Module R V] [DistribMulAction H V] [SMulCommClass H R V] :
    (K.comap q id (fun g x ↦ (hact g x).symm)).sections R V = K.sections R V := by
  ext f
  exact comp_mem_sections_comap_iff q id (fun g x ↦ (hact g x).symm) K hq
    Function.surjective_id (f := f)

end Restriction

section Translation

open Multiplicative

variable {R V V' H : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid V']
  [Module R V'] {L : Submodule R V} {L' : Submodule R V'} [Monoid H]

/-- The pull-back of an automorphy factor for the translations of `V'` by `L'`, along a map
`F : V → V'` that carries translation by `l ∈ L` to translation by `f l ∈ L'`. -/
def comapTranslation (J : AutomorphyFactor (Multiplicative L') V' H) (f : L →+ L') (F : V → V')
    (hF : ∀ (l : L) (z : V), F (z + l) = F z + f l) : AutomorphyFactor (Multiplicative L) V H :=
  J.comap f.toMultiplicative F fun g z ↦ by
    simpa [Submodule.vadd_def, add_comm] using hF (toAdd g) z

/-- The values of the pull-back, written additively. -/
@[simp]
theorem comapTranslation_apply_ofAdd (J : AutomorphyFactor (Multiplicative L') V' H)
    (f : L →+ L') (F : V → V') (hF : ∀ (l : L) (z : V), F (z + l) = F z + f l) (l : L) (z : V) :
    J.comapTranslation f F hF (ofAdd l) z = J (ofAdd (f l)) (F z) := (rfl)

end Translation

end TauCeti.AutomorphicBundles.AutomorphyFactor
