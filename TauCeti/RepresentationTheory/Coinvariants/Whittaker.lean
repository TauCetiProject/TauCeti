/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.CharTwist

/-!
# Whittaker coinvariants

Let `ρ` be a representation of a monoid `U` on a module `V` over a commutative ring `k`, and let
`ψ : U →* kˣ` be a character. The module of **Whittaker coinvariants**, or twisted Jacquet module,

`V_{U,ψ} = V ⧸ ⟨ρ(u) v - ψ(u) v⟩`

is the largest quotient of `V` on which `U` acts through `ψ`. Its linear forms are the
`ψ`-equivariant forms on `V`. The Whittaker coinvariants are the coinvariants of the twist of `ρ` by
`ψ⁻¹`, so they are right exact in `V`.

The name comes from the case of a unipotent radical `U` of a Borel subgroup of a reductive group and
a nondegenerate character `ψ`. That case is treated for `GLₙ` in
`TauCeti.RepresentationTheory.Whittaker.Coinvariants`, and smooth representations in
`TauCeti.RepresentationTheory.Smooth.Coinvariants.Whittaker`.

## Main definitions

* `Representation.WhittakerCoinvariants ρ ψ`: the module `V_{U,ψ}`, with the projection
  `Representation.WhittakerCoinvariants.mk ρ ψ` from `V`.
* `Representation.WhittakerCoinvariants.lift`, `Representation.WhittakerCoinvariants.map`: its
  universal property and its functoriality.
* `Representation.WhittakerCoinvariants.dualEquiv`: the linear forms on `V_{U,ψ}` are the
  equivariant maps from `ρ` to the line of `ψ`.

## Main results

* `Representation.WhittakerCoinvariants.mk_eq_zero_iff`: the kernel of the projection is the span of
  the vectors `ρ u v - ψ u • v`.
* `Representation.WhittakerCoinvariants.exact_map`,
  `Representation.WhittakerCoinvariants.map_surjective`: right exactness.
* `Representation.WhittakerCoinvariants.subsingleton_of_forall_apply_eq_smul`: a criterion for
  `V_{U,ψ} = 0`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §1.8.
-/

public section

open Module

namespace Representation

section General

variable {k U V W X : Type*} [CommRing k] [Monoid U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  (ρ : Representation k U V) (ψ : U →* kˣ)

/-- The **Whittaker coinvariants** `V_{U,ψ}` of a representation `ρ` of `U` on `V` for a character
`ψ` of `U`: the quotient of `V` by the span of the vectors `ρ u v - ψ u • v`. They are the
coinvariants of the twist of `ρ` by `ψ⁻¹`. -/
abbrev WhittakerCoinvariants : Type _ :=
  Coinvariants (charTwist ψ⁻¹ ρ)

namespace WhittakerCoinvariants

/-- The projection of `V` onto the Whittaker coinvariants `V_{U,ψ}`. -/
abbrev mk : V →ₗ[k] ρ.WhittakerCoinvariants ψ :=
  Coinvariants.mk (charTwist ψ⁻¹ ρ)

/-- The group acts on the Whittaker coinvariants through `ψ`. -/
@[simp]
theorem mk_self_apply (u : U) (v : V) : mk ρ ψ (ρ u v) = (ψ u : k) • mk ρ ψ v := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Coinvariants.mk_eq_zero]
  exact apply_sub_smul_mem_coinvariantsKer_charTwist_inv u v

/-- The class of `ρ u v - v` in `V_{U,ψ}` is `ψ u - 1` times the class of `v`. -/
theorem mk_self_apply_sub (u : U) (v : V) :
    mk ρ ψ (ρ u v - v) = ((ψ u : k) - 1) • mk ρ ψ v := by
  rw [map_sub, mk_self_apply, sub_smul, one_smul]

/-- The class of `v` in `V_{U,ψ}` is zero exactly when `v` lies in the span of the vectors
`ρ u w - ψ u • w`. -/
theorem mk_eq_zero_iff {v : V} :
    mk ρ ψ v = 0 ↔
      v ∈ Submodule.span k (Set.range fun p : U × V ↦ ρ p.1 p.2 - (ψ p.1 : k) • p.2) := by
  rw [Coinvariants.mk_eq_zero, coinvariantsKer_charTwist_inv_eq_span]

variable {ρ ψ}

/-- For the trivial character, two vectors have the same class in the Whittaker coinvariants exactly
when they have the same class in the coinvariants. -/
theorem mk_one_eq_mk_one_iff {v v' : V} :
    mk ρ 1 v = mk ρ 1 v' ↔ Coinvariants.mk ρ v = Coinvariants.mk ρ v' := by
  have h : (1 : U →* kˣ)⁻¹ = 1 := by ext; simp
  rw [Coinvariants.mk_eq_iff, Coinvariants.mk_eq_iff, h, charTwist_one]

/-- **The universal property of the Whittaker coinvariants**: a linear map `f` with
`f (ρ u v) = ψ u • f v` factors through `V_{U,ψ}`. -/
def lift (f : V →ₗ[k] W) (hf : ∀ u v, f (ρ u v) = (ψ u : k) • f v) :
    ρ.WhittakerCoinvariants ψ →ₗ[k] W :=
  Coinvariants.lift _ f fun u ↦ LinearMap.ext fun v ↦ by
    simp [hf, smul_smul]

@[simp]
theorem lift_mk (f : V →ₗ[k] W) (hf : ∀ u v, f (ρ u v) = (ψ u : k) • f v) (v : V) :
    lift f hf (mk ρ ψ v) = f v :=
  Coinvariants.lift_mk ..

/-- If some `u` in `U` acts on `V` by a scalar `r` with `r - ψ u` a unit, then `V_{U,ψ} = 0`. -/
theorem subsingleton_of_forall_apply_eq_smul {u : U} {r : k} (hu : ∀ v, ρ u v = r • v)
    (hr : IsUnit (r - ψ u)) : Subsingleton (ρ.WhittakerCoinvariants ψ) :=
  -- In the twist by `ψ⁻¹` the element `u` acts by `(ψ u)⁻¹ * r`.
  subsingleton_coinvariants_of_smul_eq _ (g := u) (r := ((ψ u)⁻¹ : kˣ) * r)
    (fun v ↦ by simp [hu, smul_smul])
    (by simpa [mul_sub] using (ψ u)⁻¹.isUnit.mul hr)

variable {σ : Representation k U W} {τ : Representation k U X}

variable (ψ) in
/-- The map of Whittaker coinvariants induced by an intertwining map. -/
noncomputable def map (f : IntertwiningMap ρ σ) :
    ρ.WhittakerCoinvariants ψ →ₗ[k] σ.WhittakerCoinvariants ψ :=
  Coinvariants.map _ _ (IntertwiningMap.charTwistLinearEquiv ψ⁻¹ f)

@[simp]
theorem map_mk (f : IntertwiningMap ρ σ) (v : V) : map ψ f (mk ρ ψ v) = mk σ ψ (f v) := by
  simp [map]

@[simp]
theorem map_id : map ψ (IntertwiningMap.id ρ) = LinearMap.id :=
  Coinvariants.hom_ext (LinearMap.ext fun v ↦ by simp)

@[simp]
theorem map_comp (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ) :
    map ψ g ∘ₗ map ψ f = map ψ (g.comp f) :=
  Coinvariants.hom_ext (LinearMap.ext fun v ↦ by simp)

/-- A surjective intertwining map is surjective on Whittaker coinvariants. -/
theorem map_surjective {f : IntertwiningMap ρ σ} (hf : Function.Surjective f) :
    Function.Surjective (map ψ f) :=
  IntertwiningMap.coinvariantsMap_surjective (by simpa using hf)

/-- **Whittaker coinvariants are right exact**: if `V → W → X → 0` is exact, then so is
`V_{U,ψ} → W_{U,ψ} → X_{U,ψ}`. The last map is surjective by
`Representation.WhittakerCoinvariants.map_surjective`. -/
theorem exact_map {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ τ} (h : Function.Exact f g)
    (hg : Function.Surjective g) : Function.Exact (map ψ f) (map ψ g) :=
  IntertwiningMap.exact_coinvariantsMap (by simpa using h) (by simpa using hg)

end WhittakerCoinvariants

end General

section Dual

variable {k U V : Type*} [CommRing k] [Monoid U] [AddCommGroup V] [Module k V]

/-- **Linear forms on the Whittaker coinvariants**: the dual of `V_{U,ψ}` is the space of
`U`-equivariant maps from `V` to the line of `ψ`, that is, of linear forms `ℓ` with
`ℓ (ρ u v) = ψ u * ℓ v`. -/
def WhittakerCoinvariants.dualEquiv (ρ : Representation k U V) (ψ : U →* kˣ) :
    Dual k (ρ.WhittakerCoinvariants ψ) ≃ₗ[k] IntertwiningMap ρ (ofLinearCharacter ψ) where
  toFun ℓ := (ℓ ∘ₗ mk ρ ψ).intertwiningMap_of_isIntertwiningMap _ _ fun u v ↦ by
    simp
  invFun f := lift f.toLinearMap fun u v ↦ by
    simpa using f.isIntertwining _ _ u v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Coinvariants.hom_ext (LinearMap.ext fun v ↦ by simp)
  right_inv _ := IntertwiningMap.ext (LinearMap.ext fun v ↦ by simp)

@[simp]
theorem WhittakerCoinvariants.dualEquiv_apply_apply (ρ : Representation k U V) (ψ : U →* kˣ)
    (ℓ : Dual k (ρ.WhittakerCoinvariants ψ)) (v : V) : dualEquiv ρ ψ ℓ v = ℓ (mk ρ ψ v) :=
  (rfl)

@[simp]
theorem WhittakerCoinvariants.dualEquiv_symm_apply_mk (ρ : Representation k U V) (ψ : U →* kˣ)
    (f : IntertwiningMap ρ (ofLinearCharacter ψ)) (v : V) :
    (dualEquiv ρ ψ).symm f (mk ρ ψ v) = f v :=
  lift_mk f.toLinearMap (fun u v ↦ by simpa using f.isIntertwining _ _ u v) v

end Dual

end Representation
