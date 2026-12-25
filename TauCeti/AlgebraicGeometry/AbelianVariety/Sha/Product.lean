/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
public import TauCeti.AlgebraicGeometry.AbelianVariety.Sha.Basic

/-!
# The Tate–Shafarevich group of a product of abelian varieties

Let `A` and `B` be abelian varieties over a number field `K`. The projections of `A × B` induce an
isomorphism `Sha(A × B/K) ≃ Sha(A/K) × Sha(B/K)`, whose inverse is the sum of the maps induced by
the inclusions `A ⟶ A × B` and `B ⟶ A × B` of the two factors. More generally, for a finite family
`f` of abelian varieties, the projections of the categorical product `∏ᶜ f` induce an isomorphism
`Sha(∏ᶜ f/K) ≃ ∏ⱼ Sha(f j/K)`.

Both isomorphisms are formal consequences of the functoriality and additivity of the push-forward
`TauCeti.AlgebraicGeometry.AbelianVariety.shaMap` on `Sha`: the projections and the inclusions are
homomorphisms of abelian varieties (not isogenies), an inclusion followed by the projection to the
same factor is the identity and to another factor is zero, and the composites of the projections
with the inclusions multiply to the identity of the product, for the pointwise group law.

Consequently `Sha` of a finite product is killed by the least common multiple of integers killing
the `Sha` of the factors, its exponent is the least common multiple of the exponents of the `Sha` of
the factors, and it has finite exponent exactly when each factor's `Sha` does.

## Main definitions

* `AbelianVariety.shaProdEquiv`: `Sha(A × B/K) ≃+ Sha(A/K) × Sha(B/K)`, through the projections.
* `AbelianVariety.shaPiEquiv`: `Sha(∏ᶜ f/K) ≃+ ∀ j, Sha(f j/K)` for a finite family `f`, through
  the projections.

## Main results

* `AbelianVariety.shaMap_finset_prod`: a finite product of homomorphisms, for the pointwise group
  law, induces the sum of their maps on `Sha`.
* `AbelianVariety.nsmul_sha_prod_eq_zero` and `AbelianVariety.nsmul_sha_piObj_eq_zero`: the least
  common multiple of integers killing the factors kills `Sha` of the product.
* `AbelianVariety.exponent_sha_prod` and `AbelianVariety.exponent_sha_piObj`: the exponent of `Sha`
  of a product is the least common multiple of the exponents.
* `AbelianVariety.exponentExists_sha_prod_iff` and `AbelianVariety.exponentExists_sha_piObj_iff`:
  `Sha` of a product has finite exponent exactly when `Sha` of every factor does.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §6.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u v

variable {K : Type u} [Field K] [NumberField K]

/-- **A finite product of homomorphisms induces the sum of their maps on `Sha`**, for the
pointwise group law on homomorphisms. -/
@[simp]
theorem shaMap_finset_prod {A B : AbelianVariety K} {J : Type*} (s : Finset J) (g : J → (A ⟶ B)) :
    shaMap (∏ j ∈ s, g j) = ∑ j ∈ s, shaMap (g j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih => rw [Finset.prod_cons, Finset.sum_cons, shaMap_mul, ih]

/-! ### Products of two abelian varieties -/

section Prod

variable (A B : AbelianVariety K)

/-- **`Sha(A × B/K) ≃ Sha(A/K) × Sha(B/K)`**: the maps induced by the two projections identify the
Tate–Shafarevich group of a product with the product of the Tate–Shafarevich groups. The inverse is
the sum of the maps induced by the inclusions of the factors (`shaProdEquiv_symm_apply`). -/
def shaProdEquiv : (prod A B).sha ≃+ A.sha × B.sha where
  toFun x := (shaMap (prod.fst A B) x, shaMap (prod.snd A B) x)
  invFun p := shaMap (prod.lift (𝟙 A) 1) p.1 + shaMap (prod.lift 1 (𝟙 B)) p.2
  left_inv x := by
    simp only [← AddMonoidHom.comp_apply, ← shaMap_comp, ← add_apply, ← shaMap_mul,
      prod.fst_comp_lift_mul_snd_comp_lift, shaMap_id, AddMonoidHom.id_apply]
  right_inv p := by
    ext <;> simp only [map_add, ← AddMonoidHom.comp_apply, ← shaMap_comp, prod.lift_fst,
      prod.lift_snd, shaMap_id, shaMap_one, AddMonoidHom.id_apply, zero_apply, add_zero, zero_add]
  map_add' x y := by simp only [map_add, Prod.mk_add_mk]

/-- `Sha(A × B/K) ≃ Sha(A/K) × Sha(B/K)` is given by the maps induced by the two projections. -/
@[simp]
theorem shaProdEquiv_apply (x : (prod A B).sha) :
    shaProdEquiv A B x = (shaMap (prod.fst A B) x, shaMap (prod.snd A B) x) :=
  (rfl)

/-- The inverse of `Sha(A × B/K) ≃ Sha(A/K) × Sha(B/K)` is the sum of the maps induced by the
inclusions `A ⟶ A × B` and `B ⟶ A × B` of the two factors. -/
@[simp]
theorem shaProdEquiv_symm_apply (p : A.sha × B.sha) :
    (shaProdEquiv A B).symm p =
      shaMap (prod.lift (𝟙 A) 1) p.1 + shaMap (prod.lift 1 (𝟙 B)) p.2 :=
  (rfl)

/-- **The exponent of `Sha(A × B/K)`** is the least common multiple of the exponents of `Sha(A/K)`
and `Sha(B/K)`. -/
theorem exponent_sha_prod :
    AddMonoid.exponent (prod A B).sha =
      lcm (AddMonoid.exponent A.sha) (AddMonoid.exponent B.sha) :=
  (AddMonoid.exponent_eq_of_addEquiv (shaProdEquiv A B)).trans AddMonoid.exponent_prod

/-- **`Sha(A × B/K)` has finite exponent exactly when both `Sha(A/K)` and `Sha(B/K)` do.** -/
theorem exponentExists_sha_prod_iff :
    AddMonoid.ExponentExists (prod A B).sha ↔
      AddMonoid.ExponentExists A.sha ∧ AddMonoid.ExponentExists B.sha := by
  simp only [← AddMonoid.exponent_ne_zero, exponent_sha_prod, ne_eq, lcm_eq_zero_iff, not_or]

variable {A B} in
/-- If `e₁` kills `Sha(A/K)` and `e₂` kills `Sha(B/K)`, then `lcm e₁ e₂` kills `Sha(A × B/K)`. -/
theorem nsmul_sha_prod_eq_zero {e₁ e₂ : ℕ} (h₁ : ∀ y : A.sha, e₁ • y = 0)
    (h₂ : ∀ z : B.sha, e₂ • z = 0) (x : (prod A B).sha) : lcm e₁ e₂ • x = 0 := by
  refine AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp ?_ x
  rw [exponent_sha_prod]
  exact lcm_dvd_lcm (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h₁)
    (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h₂)

end Prod

/-! ### Finite products of abelian varieties -/

section Pi

variable {J : Type v} [Fintype J] [DecidableEq J] (f : J → AbelianVariety K)

/-- **`Sha(∏ᶜ f/K) ≃ ∏ⱼ Sha(f j/K)`** for a finite family `f` of abelian varieties: the maps
induced by the projections identify the Tate–Shafarevich group of the product with the product of
the Tate–Shafarevich groups. The inverse is the sum of the maps induced by the inclusions
`TauCeti.AlgebraicGeometry.AbelianVariety.piι` of the factors (`shaPiEquiv_symm_apply`). -/
def shaPiEquiv : (∏ᶜ f).sha ≃+ ∀ j, (f j).sha where
  toFun x j := shaMap (Pi.π f j) x
  invFun y := ∑ j, shaMap (piι f j) (y j)
  left_inv x := by
    simp only [← AddMonoidHom.comp_apply, ← shaMap_comp, ← sum_apply,
      ← shaMap_finset_prod, finset_prod_π_comp_piι, shaMap_id, AddMonoidHom.id_apply]
  right_inv y := by
    funext k
    dsimp only
    rw [map_sum, Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (by simp)]
    · rw [← AddMonoidHom.comp_apply, ← shaMap_comp, piι_π_self, shaMap_id,
        AddMonoidHom.id_apply]
    · rw [← AddMonoidHom.comp_apply, ← shaMap_comp, piι_π_of_ne f hjk, shaMap_one,
        zero_apply]
  map_add' x y := by
    funext j
    simp only [map_add, Pi.add_apply]

/-- The `j`-th component of `Sha(∏ᶜ f/K) ≃ ∏ⱼ Sha(f j/K)` is the map induced by the `j`-th
projection. -/
@[simp]
theorem shaPiEquiv_apply (x : (∏ᶜ f).sha) (j : J) :
    shaPiEquiv f x j = shaMap (Pi.π f j) x :=
  (rfl)

/-- The inverse of `Sha(∏ᶜ f/K) ≃ ∏ⱼ Sha(f j/K)` is the sum of the maps induced by the inclusions
of the factors. -/
@[simp]
theorem shaPiEquiv_symm_apply (y : ∀ j, (f j).sha) :
    (shaPiEquiv f).symm y = ∑ j, shaMap (piι f j) (y j) :=
  (rfl)

end Pi

section PiExponent

variable {J : Type v} (f : J → AbelianVariety K)

/-- **The exponent of `Sha(∏ᶜ f/K)`** is the least common multiple of the exponents of the
`Sha(f j/K)`. -/
theorem exponent_sha_piObj [Fintype J] :
    AddMonoid.exponent (∏ᶜ f).sha = Finset.univ.lcm fun j ↦ AddMonoid.exponent (f j).sha := by
  classical
  exact (AddMonoid.exponent_eq_of_addEquiv (shaPiEquiv f)).trans AddMonoid.exponent_pi

/-- **`Sha(∏ᶜ f/K)` has finite exponent exactly when every `Sha(f j/K)` does.** -/
theorem exponentExists_sha_piObj_iff [Finite J] :
    AddMonoid.ExponentExists (∏ᶜ f).sha ↔ ∀ j, AddMonoid.ExponentExists (f j).sha := by
  have := Fintype.ofFinite J
  simp only [← AddMonoid.exponent_ne_zero, exponent_sha_piObj, ne_eq, Finset.lcm_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

variable {f} in
/-- If `e j` kills `Sha(f j/K)` for every `j`, then the least common multiple of the `e j` kills
`Sha(∏ᶜ f/K)`. -/
theorem nsmul_sha_piObj_eq_zero [Fintype J] {e : J → ℕ} (he : ∀ j, ∀ y : (f j).sha, e j • y = 0)
    (x : (∏ᶜ f).sha) : (Finset.univ.lcm e) • x = 0 := by
  refine AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp ?_ x
  rw [exponent_sha_piObj]
  exact Finset.lcm_mono_fun fun j _ ↦ AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero (he j)

end PiExponent

end TauCeti.AlgebraicGeometry.AbelianVariety
