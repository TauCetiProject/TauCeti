/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange

import TauCeti.Algebra.Ring.Opposite

/-!
# Functoriality of the projective `K₀` of a ring

A ring homomorphism `f : R →+* S` of possibly noncommutative rings induces a homomorphism

```text
K₀(f) : K₀(R) →+ K₀(S),   [P] ↦ [P ⊗_R S],
```

of the projective `K₀`-groups of finitely generated projective right modules
(`TauCeti.KZero`). A right `R`-module is a left `Rᵐᵒᵖ`-module, and `P ⊗_R S` is the balanced
extension of scalars `Sᵐᵒᵖ ⊗_{Rᵐᵒᵖ} P` along `fᵐᵒᵖ : Rᵐᵒᵖ →+* Sᵐᵒᵖ`; extension of scalars
preserves finitely generated projective modules without any flatness hypothesis, and it is
additive, so it descends to split Grothendieck groups. The construction is covariantly functorial:
`K₀(id) = id` and `K₀(g ∘ f) = K₀(g) ∘ K₀(f)`. The composition law comes from the natural
isomorphism `RingHom.finiteProjectiveModulesExtendScalarsCompIso` comparing the two ways of
extending around a commuting square of ring homomorphisms; this isomorphism also glues the two
extensions of a module over a fibre product of rings in Milnor's patching construction.

On generators, `K₀(f)` sends the free module of rank one `[R]` (`TauCeti.KZero.regular R`) to `[S]`.
Its action on idempotent matrices (`TauCeti.KZero.map_kZeroEquiv_of_mk`) is proved downstream in
`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Idempotent`.

## Main definitions

* `TauCeti.KZero.map f`: the homomorphism `K₀(R) →+ K₀(S)` induced by a ring homomorphism `f`.

## Main results

* `TauCeti.KZero.map_of_linearEquiv`: `K₀(f)` sends `[P]` to the class of any module isomorphic to
  `P ⊗_R S`.
* `TauCeti.KZero.map_id`, `TauCeti.KZero.map_comp`: functoriality.
* `TauCeti.KZero.map_of_finiteProjectiveModulesRegular`, `TauCeti.KZero.map_regular`: `[R] ↦ [S]`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter II, §2.8 and
  Example 2.8.1, pp. 12–13, for the functoriality of `K₀` by extension of scalars.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory _root_.Algebra

universe u

namespace KZero

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]

/-- **The homomorphism of `K₀` induced by a ring homomorphism** `f : R →+* S`. It sends the class
of a finitely generated projective right `R`-module `P` to the class of `P ⊗_R S`, the extension
of scalars of the left `Rᵐᵒᵖ`-module `P` along `fᵐᵒᵖ : Rᵐᵒᵖ →+* Sᵐᵒᵖ`
(`TauCeti.KZero.map_of_linearEquiv`). -/
def map (f : R →+* S) : KZero R →+ KZero S :=
  SplitK0.map.{u, u} (RingHom.op f).finiteProjectiveModulesExtendScalars

/-- `TauCeti.KZero.map` is `TauCeti.SplitK0.map` of extension of scalars along `RingHom.op f`. -/
theorem map_eq_splitK0Map (f : R →+* S) :
    map f = SplitK0.map.{u, u} (RingHom.op f).finiteProjectiveModulesExtendScalars := by
  rfl

/-- `K₀(f)` sends the class of `P` to the class of its extension of scalars. -/
@[simp]
theorem map_of (f : R →+* S) (P : FiniteProjectiveRight R) :
    map f (SplitK0.of P) =
      SplitK0.of.{u} ((RingHom.op f).finiteProjectiveModulesExtendScalars.obj P) :=
  SplitK0.map_of.{u, u} _ P

/-- `K₀(f)` sends the class of `P` to the class of any finitely generated projective right
`S`-module isomorphic to `P ⊗_R S`, the balanced extension along `fᵐᵒᵖ`. -/
theorem map_of_linearEquiv (f : R →+* S) (P : FiniteProjectiveRight R)
    (Q : FiniteProjectiveRight S) (θ : BalancedExtension (RingHom.op f) P.obj ≃ₗ[Sᵐᵒᵖ] Q.obj) :
    map f (SplitK0.of P) = SplitK0.of.{u} Q :=
  (map_of f P).trans (SplitK0.of_extendScalars_obj θ)

variable (R) in
/-- Extension of scalars along the identity induces the identity on `K₀`. -/
@[simp]
theorem map_id : map (RingHom.id R) = AddMonoidHom.id (KZero R) := by
  simpa only [map_eq_splitK0Map, RingHom.op_id] using
    SplitK0.map_finiteProjectiveModulesExtendScalars_id (R := Rᵐᵒᵖ)

/-- Extension of scalars along a composite `g ∘ f` induces the composite of the maps induced by
`f` and by `g`. -/
theorem map_comp (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) := by
  simpa only [map_eq_splitK0Map, RingHom.op_comp] using
    SplitK0.map_finiteProjectiveModulesExtendScalars_comp (f := RingHom.op f) (RingHom.op g)

/-- Applying the maps induced by `f` and then by `g` is applying the map induced by `g ∘ f`. -/
@[simp]
theorem map_map (f : R →+* S) (g : S →+* T) (x : KZero R) :
    map g (map f x) = map (g.comp f) x := by
  rw [map_comp, AddMonoidHom.comp_apply]

-- Not `@[simp]`: `simp` proves it from `TauCeti.KZero.map_of` and
-- `TauCeti.SplitK0.of_extendScalars_obj_finiteProjectiveModulesRegular`.
/-- `K₀(f)` sends the class `[R]` of the free right module of rank one to `[S]`. -/
theorem map_of_finiteProjectiveModulesRegular (f : R →+* S) :
    map f (SplitK0.of (finiteProjectiveModulesRegular Rᵐᵒᵖ)) =
      SplitK0.of.{u} (finiteProjectiveModulesRegular Sᵐᵒᵖ) :=
  (map_of f _).trans (SplitK0.of_extendScalars_obj_finiteProjectiveModulesRegular _)

/-- Extension of scalars along `f : R →+* S` sends the rank-one free right-module class `[R]`
(`TauCeti.KZero.regular R`) to `[S]` (`TauCeti.KZero.regular S`). -/
@[simp] theorem map_regular (f : R →+* S) : map f (regular R) = regular S := by
  simp [regular_def]

end KZero

end TauCeti
