/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Basic

/-!
# Mapping and restricting automorphy factors

A homomorphism of coefficient monoids sends an automorphy factor to an automorphy factor.
This commutes with change of frame. In particular, inversion as a homomorphism to the
opposite group lets one use noncommutative right cocycles with the existing section API.

Restriction along a homomorphism of acting monoids compatible with the base actions
commutes with coefficient maps and changes of frame. For a surjective homomorphism,
restriction preserves the space of equivariant sections.
-/

public section

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

section Map

variable {G X H H' H'' : Type*} [Monoid G] [MulAction G X]
  [Monoid H] [Monoid H'] [Monoid H'']

/-- Apply a homomorphism to the values of an automorphy factor. -/
def map (J : AutomorphyFactor G X H) (φ : H →* H') : AutomorphyFactor G X H' where
  toFun g x := φ (J g x)
  map_one' x := by simp
  map_mul' g h x := by simp

@[simp]
theorem map_apply (J : AutomorphyFactor G X H) (φ : H →* H') (g : G) (x : X) :
    J.map φ g x = φ (J g x) := (rfl)

@[simp]
theorem map_id (J : AutomorphyFactor G X H) : J.map (MonoidHom.id H) = J := by
  ext; simp

@[simp]
theorem map_map (J : AutomorphyFactor G X H) (φ : H →* H') (ψ : H' →* H'') :
    (J.map φ).map ψ = J.map (ψ.comp φ) := by
  ext; simp

@[simp]
theorem one_map (φ : H →* H') : (1 : AutomorphyFactor G X H).map φ = 1 := by
  ext; simp

section Group

variable {C D : Type*} [Group C] [Group D]

/-- Applying a homomorphism to a factor also applies it to its frame changes. -/
@[simp]
theorem map_changeFrame (J : AutomorphyFactor G X C) (φ : C →* D) (b : X → C) :
    (J.changeFrame b).map φ = (J.map φ).changeFrame (φ ∘ b) := by
  ext; simp

end Group

end Map

section Comap

variable {G Q X H : Type*} [Monoid G] [Monoid Q] [MulAction G X] [MulAction Q X] [Monoid H]
  (K : AutomorphyFactor Q X H) (q : G →* Q) (hact : ∀ g (x : X), q g • x = g • x)

/-- Restrict an automorphy factor along a homomorphism compatible with the base actions. -/
def comap : AutomorphyFactor G X H where
  toFun g := K (q g)
  map_one' x := by simp
  map_mul' g h x := by simp [hact]

@[simp]
theorem comap_apply (g : G) : K.comap q hact g = K (q g) := (rfl)

/-- A factor is the restriction of a specified factor exactly when their values agree
on lifts. -/
theorem comap_eq_iff {J : AutomorphyFactor G X H} :
    K.comap q hact = J ↔ ∀ g x, K (q g) x = J g x := by
  constructor
  · rintro rfl g x
    rw [comap_apply]
  · exact fun h ↦ ext fun g x ↦ by rw [comap_apply, h]

@[simp]
theorem comap_id : K.comap (MonoidHom.id Q) (fun _ _ ↦ rfl) = K :=
  ext fun _ _ ↦ rfl

@[simp]
theorem comap_comap {L : Type*} [Monoid L] [MulAction L X] (p : L →* G)
    (hp : ∀ l (x : X), p l • x = l • x) :
    (K.comap q hact).comap p hp =
      K.comap (q.comp p) (fun l x ↦ (hact (p l) x).trans (hp l x)) :=
  ext fun _ _ ↦ rfl

@[simp]
theorem map_comap {H' : Type*} [Monoid H'] (φ : H →* H') :
    (K.comap q hact).map φ = (K.map φ).comap q hact :=
  ext fun _ _ ↦ by simp

@[simp]
theorem changeFrame_comap {C : Type*} [Group C] (K : AutomorphyFactor Q X C) (u : X → C) :
    (K.comap q hact).changeFrame u = (K.changeFrame u).comap q hact := by
  ext g x
  simp [hact]

@[simp]
theorem comap_one : (1 : AutomorphyFactor Q X H).comap q hact = 1 :=
  ext fun _ _ ↦ rfl

@[simp]
theorem comap_mul {C : Type*} [CommMonoid C] (K L : AutomorphyFactor Q X C) :
    (K * L).comap q hact = K.comap q hact * L.comap q hact :=
  ext fun _ _ ↦ rfl

@[simp]
theorem comap_pow {C : Type*} [CommMonoid C] (K : AutomorphyFactor Q X C) (n : ℕ) :
    (K ^ n).comap q hact = K.comap q hact ^ n :=
  ext fun _ _ ↦ rfl

@[simp]
theorem comap_inv {C : Type*} [CommGroup C] (K : AutomorphyFactor Q X C) :
    (K⁻¹).comap q hact = (K.comap q hact)⁻¹ :=
  ext fun _ _ ↦ rfl

@[simp]
theorem comap_div {C : Type*} [CommGroup C] (K L : AutomorphyFactor Q X C) :
    (K / L).comap q hact = K.comap q hact / L.comap q hact :=
  ext fun _ _ ↦ rfl

@[simp]
theorem comap_zpow {C : Type*} [CommGroup C] (K : AutomorphyFactor Q X C) (k : ℤ) :
    (K ^ k).comap q hact = K.comap q hact ^ k :=
  ext fun _ _ ↦ rfl

/-- Restriction along a surjection detects equality of factors. -/
theorem comap_injective (hq : Function.Surjective q) :
    Function.Injective (fun K : AutomorphyFactor Q X H ↦ K.comap q hact) := by
  intro K K' h
  apply DFunLike.coe_injective
  exact hq.injective_comp_right (congrArg DFunLike.coe h)

/-- Restriction along a surjection does not change the transformation law on functions. -/
@[simp]
theorem sections_comap (hq : Function.Surjective q) (R V : Type*) [Semiring R]
    [AddCommMonoid V] [Module R V] [DistribMulAction H V] [SMulCommClass H R V] :
    (K.comap q hact).sections R V = K.sections R V := by
  ext f
  simp only [mem_sections_iff, hq.forall, comap_apply, hact]

end Comap

end TauCeti.AutomorphicBundles.AutomorphyFactor
