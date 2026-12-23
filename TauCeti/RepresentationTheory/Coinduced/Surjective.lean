/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Restricting coinduction along a surjection

Let `ι : R →* M` be a homomorphism, `σ` a representation of `R` and `φ : P →* M` a homomorphism.
For a commutative square `φ ∘ j = ι ∘ π` with `j : S →* P` and `π : S →* R`, composition with `φ`
sends functions on `M` that are covariant under `R` to functions on `P` that are covariant under
`S`. This map commutes with right translation by `P`.

If `φ` is surjective, the map is injective. If moreover `P` is a group and `S` maps onto the fibre
product of `P` and `R` over `M`, the map is bijective: a function on `P` that is covariant under `S`
is constant on the cosets of the kernel of `φ`, so it comes from `M`. For a topological quotient map
`φ`, and without a condition on `S`, a coinduced function on `M` is smooth exactly when its
composite with `φ` is smooth.

`TauCeti.RepresentationTheory.Coinduced.Supplement` treats the restriction of coinduction to a
subgroup, that is, along an injection.

## Main definitions

* `Representation.coindCompHom`: composition with `φ`, from the coinduction along `ι`, restricted
  along `φ`, to the coinduction along `j`.
* `Representation.coindCompEquiv`: this map is an isomorphism when `φ` is surjective and `S` maps
  onto the fibre product of `P` and `R` over `M`.

## Main results

* `Representation.coindCompHom_injective`, `Representation.coindCompHom_bijective`: the injectivity
  and the bijectivity.
* `Representation.coindCompHom_mem_smoothVectors_iff`,
  `Representation.coindCompEquiv_mem_smoothVectors_iff`: for a quotient map `φ`, a coinduced
  function on `M` is smooth exactly when its composite with `φ` is smooth.
-/

public section

open Topology

namespace Representation

variable {A V R M S P : Type*} [Semiring A] [AddCommMonoid V] [Module A V]
  [Monoid R] [Monoid M] [Monoid S] {ι : R →* M} {π : S →* R}

section Hom

variable [Monoid P] {j : S →* P} {φ : P →* M}

/-- For a commutative square `φ ∘ j = ι ∘ π` of monoid homomorphisms, composition with `φ` sends
functions on `M` that are covariant under `R` to functions on `P` that are covariant under `S`. -/
def coindCompHom (σ : Representation A R V) (h : ∀ s, φ (j s) = ι (π s)) :
    IntertwiningMap ((coind ι σ).comp φ) (coind j (σ.comp π)) where
  toLinearMap := (LinearMap.funLeft A V φ).restrict fun f hf s p ↦ by
    simp [LinearMap.funLeft_apply, h, mem_coindV.1 hf]
  isIntertwining' p := LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦
    congrArg f.val (map_mul φ x p).symm

/-- `coindCompHom` is composition with `φ`. -/
@[simp]
theorem coindCompHom_apply_val (σ : Representation A R V) (h : ∀ s, φ (j s) = ι (π s))
    (f : σ.coindV ι) (p : P) : (coindCompHom σ h f).val p = f.val (φ p) :=
  (rfl)

/-- If `φ` is surjective, then composition with `φ` is injective on the coinduced module. -/
theorem coindCompHom_injective (σ : Representation A R V) (h : ∀ s, φ (j s) = ι (π s))
    (hφ : Function.Surjective φ) : Function.Injective (coindCompHom σ h) := fun _ _ hf ↦
  Subtype.ext (LinearMap.funLeft_injective_of_surjective A V φ hφ (congrArg Subtype.val hf))

end Hom

variable [Group P] {j : S →* P} {φ : P →* M}

/-- If `φ` is surjective and `S` maps onto the fibre product of `P` and `R` over `M`, then
composition with `φ` is a bijection of the coinduced modules. -/
theorem coindCompHom_bijective (σ : Representation A R V) (h : ∀ s, φ (j s) = ι (π s))
    (hφ : Function.Surjective φ) (hS : ∀ p r, φ p = ι r → ∃ s, j s = p ∧ π s = r) :
    Function.Bijective (coindCompHom σ h) := by
  refine ⟨coindCompHom_injective σ h hφ, fun f ↦ ?_⟩
  -- `f` is constant on the fibres of `φ`, since `p * p'⁻¹` comes from an `s` with `π s = 1`.
  have key : Function.FactorsThrough f.val φ := fun p p' hp ↦ by
    obtain ⟨s, hs, hs'⟩ := hS (p * p'⁻¹) 1 (by
      rw [map_mul, hp, ← map_mul, mul_inv_cancel, map_one, map_one])
    simpa [hs, hs'] using f.property s p'
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff f.val).mp key
  refine ⟨⟨g, fun r m ↦ ?_⟩, Subtype.ext hg.symm⟩
  obtain ⟨p, hp⟩ := hφ (ι r)
  obtain ⟨s, rfl, rfl⟩ := hS p r hp
  obtain ⟨q, rfl⟩ := hφ m
  rw [← hp, ← map_mul]
  simpa only [hg, Function.comp_apply, MonoidHom.comp_apply] using mem_coindV.1 f.property s q

/-- **Coinduction commutes with restriction along a surjection.** If `φ : P →* M` is surjective and
`S` maps onto the fibre product of `P` and `R` over `M`, then the coinduction from `R` to `M`,
restricted along `φ`, is the coinduction from `S` to `P` of the restriction to `S`. The isomorphism
is composition with `φ`. -/
noncomputable def coindCompEquiv (σ : Representation A R V) (h : ∀ s, φ (j s) = ι (π s))
    (hφ : Function.Surjective φ) (hS : ∀ p r, φ p = ι r → ∃ s, j s = p ∧ π s = r) :
    Equiv ((coind ι σ).comp φ) (coind j (σ.comp π)) :=
  .mk (.ofBijective (coindCompHom σ h).toLinearMap (coindCompHom_bijective σ h hφ hS))
    (coindCompHom σ h).isIntertwining'

/-- The function underlying `coindCompEquiv` is `coindCompHom`. -/
theorem coe_coindCompEquiv (σ : Representation A R V) (h : ∀ s, φ (j s) = ι (π s))
    (hφ : Function.Surjective φ) (hS : ∀ p r, φ p = ι r → ∃ s, j s = p ∧ π s = r) :
    ⇑(coindCompEquiv σ h hφ hS) = ⇑(coindCompHom σ h) :=
  (rfl)

/-- `coindCompEquiv` is composition with `φ`. -/
@[simp]
theorem coindCompEquiv_apply_val (σ : Representation A R V) (h : ∀ s, φ (j s) = ι (π s))
    (hφ : Function.Surjective φ) (hS : ∀ p r, φ p = ι r → ∃ s, j s = p ∧ π s = r)
    (f : σ.coindV ι) (p : P) : (coindCompEquiv σ h hφ hS f).val p = f.val (φ p) :=
  (rfl)

/-- The inverse of `coindCompEquiv` sends `f` to the function with value `f p` at `φ p`. -/
@[simp]
theorem coindCompEquiv_symm_apply_val (σ : Representation A R V) (h : ∀ s, φ (j s) = ι (π s))
    (hφ : Function.Surjective φ) (hS : ∀ p r, φ p = ι r → ∃ s, j s = p ∧ π s = r)
    (f : coindV j (σ.comp π)) (p : P) :
    ((coindCompEquiv σ h hφ hS).symm f).val (φ p) = f.val p := by
  rw [← coindCompEquiv_apply_val σ h hφ hS, Equiv.apply_symm_apply]

end Representation

namespace Representation

variable {A V R M S P : Type*} [Semiring A] [AddCommMonoid V] [Module A V]
  [Monoid R] [Monoid S] {π : S →* R}
  [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  [Group P] [TopologicalSpace P] [SeparatelyContinuousMul P]
  {ι : R →* M} {j : S →* P} {φ : P →* M}

/-- For a quotient map `φ`, a coinduced function on `M` is a smooth vector exactly when its
composite with `φ` is a smooth vector. Only the commutative square is needed. -/
theorem coindCompHom_mem_smoothVectors_iff (σ : Representation A R V)
    (h : ∀ s, φ (j s) = ι (π s)) (hφ : IsQuotientMap φ) {f : σ.coindV ι} :
    coindCompHom σ h f ∈ (coind j (σ.comp π)).smoothVectors ↔ f ∈ (σ.coind ι).smoothVectors := by
  rw [(coindCompHom σ h).mem_smoothVectors_apply_iff (coindCompHom_injective σ h hφ.surjective),
    mem_smoothVectors_iff, mem_smoothVectors_iff, stabilizer_comp, Subgroup.coe_comap,
    hφ.isOpen_preimage]

/-- For a quotient map `φ`, the isomorphism `coindCompEquiv` preserves and reflects smooth
vectors. -/
theorem coindCompEquiv_mem_smoothVectors_iff (σ : Representation A R V)
    (h : ∀ s, φ (j s) = ι (π s)) (hφ : IsQuotientMap φ)
    (hS : ∀ p r, φ p = ι r → ∃ s, j s = p ∧ π s = r) {f : σ.coindV ι} :
    coindCompEquiv σ h hφ.surjective hS f ∈ (coind j (σ.comp π)).smoothVectors ↔
      f ∈ (σ.coind ι).smoothVectors := by
  rw [coe_coindCompEquiv, coindCompHom_mem_smoothVectors_iff σ h hφ]

end Representation
