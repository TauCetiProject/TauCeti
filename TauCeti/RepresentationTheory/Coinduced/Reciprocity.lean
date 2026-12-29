/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced

/-!
# Frobenius reciprocity for coinduced representations

Let `φ : H →* G` be a homomorphism of monoids, `ρ` a representation of `G` on `V` and `σ` a
representation of `H` on `W`. An `H`-equivariant map `f` from the restriction of `ρ` along `φ` to
`σ` gives the `G`-equivariant map

`V → σ.coind φ`, `v ↦ (g ↦ f (ρ g v))`,

and every `G`-equivariant map from `ρ` to the coinduced representation arises in this way from
exactly one `f`, its composite with evaluation at `1`. Mathlib has this bijection as
`Rep.resCoindHomEquiv`, for objects of the category `Rep k G` over a commutative ring and in one
universe. Here it is stated for unbundled representations over a semiring. The semilinear analogue,
for actions given by type classes and the inclusion of a submonoid, is in
`TauCeti.RepresentationTheory.Coinduced.Semilinear.Reciprocity`.

If `ρ` is irreducible and `f ≠ 0`, the corresponding map to the coinduced representation is
injective, so it realizes `ρ` as a space of functions on `G`. Whittaker models are of this kind.

## Main definitions

* `Representation.IntertwiningMap.coindLift`: the map `v ↦ (g ↦ f (ρ g v))`.
* `Representation.coindLiftEquiv`: Frobenius reciprocity, as a linear equivalence.

## Main results

* `Representation.IntertwiningMap.coindEvalOne_comp_coindLift` and
  `Representation.IntertwiningMap.coindLift_coindEvalOne_comp`: composition with evaluation at `1`
  is inverse to the lift.
* `Representation.IntertwiningMap.ker_coindLift_le`: the kernel of the lift lies in the kernel
  of `f`.
* `Representation.IntertwiningMap.coindLift_injective_of_ne_zero`: for irreducible `ρ`, the lift
  of a nonzero map is injective.
-/

public section

namespace Representation

section Semiring

variable {A G H V V' W : Type*} [Semiring A] [Monoid G] [Monoid H]
  [AddCommMonoid V] [Module A V] [AddCommMonoid V'] [Module A V'] [AddCommMonoid W] [Module A W]
  {φ : H →* G} {ρ : Representation A G V} {ρ' : Representation A G V'}
  {σ : Representation A H W}

namespace IntertwiningMap

/-- **The lift of an `H`-map to the coinduced representation**: an `H`-equivariant map `f` from the
restriction of `ρ` along `φ : H →* G` to `σ` gives the `G`-equivariant map
`v ↦ (g ↦ f (ρ g v))` from `ρ` to the representation coinduced from `σ`. -/
def coindLift (f : IntertwiningMap (ρ.comp φ) σ) : IntertwiningMap ρ (σ.coind φ) where
  toLinearMap := (LinearMap.pi fun g ↦ f.toLinearMap ∘ₗ ρ g).codRestrict _ fun v ↦
    mem_coindV.2 fun h g ↦ by simpa using f.isIntertwining _ _ h (ρ g v)
  isIntertwining' g := by
    ext v x
    simp

/-- The value of the lift of `f` at `v` is the function `g ↦ f (ρ g v)`. -/
@[simp]
theorem coindLift_apply_apply (f : IntertwiningMap (ρ.comp φ) σ) (v : V) (g : G) :
    (f.coindLift v).val g = f (ρ g v) :=
  (rfl)

/-- Evaluating the lift of `f` at `1` gives back `f`. -/
@[simp]
theorem coindEvalOne_comp_coindLift (f : IntertwiningMap (ρ.comp φ) σ) :
    (σ.coindEvalOne φ).comp (f.coindLift.res φ) = f := by
  ext v
  simp

/-- A `G`-map to a coinduced representation is the lift of its composite with evaluation
at `1`. -/
@[simp]
theorem coindLift_coindEvalOne_comp (Φ : IntertwiningMap ρ (σ.coind φ)) :
    ((σ.coindEvalOne φ).comp (Φ.res φ)).coindLift = Φ := by
  ext v g
  simp [Φ.isIntertwining]

/-- The lift of `f` is natural in the representation of `G`. -/
theorem coindLift_comp_res (f : IntertwiningMap (ρ.comp φ) σ) (Ψ : IntertwiningMap ρ' ρ) :
    (f.comp (Ψ.res φ)).coindLift = f.coindLift.comp Ψ := by
  ext v g
  simp [Ψ.isIntertwining]

/-- The kernel of the lift of `f` is contained in the kernel of `f`; it is the largest
`G`-stable submodule there (`Representation.IntertwiningMap.le_ker_coindLift_iff`). -/
theorem ker_coindLift_le (f : IntertwiningMap (ρ.comp φ) σ) :
    f.coindLift.ker.toSubmodule ≤ LinearMap.ker f.toLinearMap := fun v hv ↦ by
  simpa using congrArg (fun F : σ.coindV φ ↦ F.val 1) ((mem_ker _ _ _ v).1 hv)

/-- A subrepresentation lies in the kernel of the lift of `f` exactly when `f` vanishes on it. -/
theorem le_ker_coindLift_iff (f : IntertwiningMap (ρ.comp φ) σ) {P : Subrepresentation ρ} :
    P ≤ f.coindLift.ker ↔ ∀ v ∈ P, f v = 0 :=
  ⟨fun h _ hv ↦ f.ker_coindLift_le (h hv), fun h _ hv ↦ (mem_ker _ _ _ _).2 <|
    Subtype.ext <| funext fun g ↦ h _ (P.apply_mem_toSubmodule g hv)⟩

end IntertwiningMap

end Semiring

section CommSemiring

variable {k G H V W : Type*} [CommSemiring k] [Monoid G] [Monoid H] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W]

/-- **Frobenius reciprocity for coinduction**: the `H`-equivariant maps from the restriction of `ρ`
along `φ : H →* G` to `σ` correspond to the `G`-equivariant maps from `ρ` to `σ.coind φ`, by
`f ↦ (v ↦ (g ↦ f (ρ g v)))` and composition with evaluation at `1`. -/
def coindLiftEquiv (φ : H →* G) (ρ : Representation k G V) (σ : Representation k H W) :
    IntertwiningMap (ρ.comp φ) σ ≃ₗ[k] IntertwiningMap ρ (σ.coind φ) where
  toFun f := f.coindLift
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Φ := (σ.coindEvalOne φ).comp (Φ.res φ)
  left_inv f := f.coindEvalOne_comp_coindLift
  right_inv Φ := Φ.coindLift_coindEvalOne_comp

variable {φ : H →* G} {ρ : Representation k G V} {σ : Representation k H W}

@[simp]
theorem coindLiftEquiv_apply (f : IntertwiningMap (ρ.comp φ) σ) :
    coindLiftEquiv φ ρ σ f = f.coindLift :=
  (rfl)

@[simp]
theorem coindLiftEquiv_symm_apply (Φ : IntertwiningMap ρ (σ.coind φ)) :
    (coindLiftEquiv φ ρ σ).symm Φ = (σ.coindEvalOne φ).comp (Φ.res φ) :=
  (rfl)

end CommSemiring

section Irreducible

variable {k G H V W : Type*} [Field k] [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {φ : H →* G} {ρ : Representation k G V}
  {σ : Representation k H W}

/-- **An irreducible representation embeds in the coinduction of each of its nonzero quotients
under a submonoid**: if `ρ` is irreducible and `f ≠ 0`, then `v ↦ (g ↦ f (ρ g v))` is injective. -/
theorem IntertwiningMap.coindLift_injective_of_ne_zero [ρ.IsIrreducible]
    {f : IntertwiningMap (ρ.comp φ) σ} (hf : f ≠ 0) : Function.Injective f.coindLift :=
  (IsIrreducible.injective_or_eq_zero _).resolve_right fun h ↦
    hf ((coindLiftEquiv φ ρ σ).map_eq_zero_iff.1 h)

end Irreducible

end Representation
