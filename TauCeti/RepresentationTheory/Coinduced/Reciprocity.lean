/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.FiniteIndex
import TauCeti.RepresentationTheory.Induction.Basic

/-!
# Frobenius reciprocity for coinduced representations

Let `φ : H →* G` be a homomorphism of monoids, `ρ` a representation of `G` on `V` and `σ` a
representation of `H` on `W`. An `H`-equivariant map `f` from the restriction of `ρ` along `φ` to
`σ` gives the `G`-equivariant map

`V → σ.coind φ`, `v ↦ (g ↦ f (ρ g v))`,

and every `G`-equivariant map from `ρ` to the coinduced representation arises in this way from
exactly one `f`, its composite with evaluation at `1`. Mathlib has this bijection as
`Rep.resCoindHomEquiv`, for objects of the category `Rep k G` over a commutative ring and in one
universe. Here it is stated for unbundled representations over a commutative semiring, and the lift
itself over any semiring. The semilinear analogue, for actions given by type classes and the
inclusion of a submonoid, is in `TauCeti.RepresentationTheory.Coinduced.Semilinear.Reciprocity`.

For a subgroup `S` of finite index the coinduced representation is also the induced one
(`Representation.indCoindEquiv`), which gives the reciprocity on the other side: a `G`-equivariant
map from `σ.coind S.subtype` to `τ` is determined by its composite with the map `W → σ.coind`
sending `w` to the function supported on `S` with the value `w` at `1`, and every `S`-equivariant
map from `σ` to the restriction of `τ` arises in this way. Mathlib has the adjunction
`Rep.coindResAdjunction` between the categories of representations.

## Main definitions

* `Representation.IntertwiningMap.coindLift`: the map `v ↦ (g ↦ f (ρ g v))`.
* `Representation.coindLiftEquiv`: Frobenius reciprocity, as a linear equivalence.
* `Representation.coindResHomEquiv`: for a subgroup of finite index, Frobenius reciprocity for maps
  out of a coinduced representation.

## Main results

* `Representation.IntertwiningMap.coindEvalOne_comp_coindLift` and
  `Representation.IntertwiningMap.coindLift_coindEvalOne_comp`: composition with evaluation at `1`
  is inverse to the lift.
* `Representation.coindResHomEquiv_apply`,
  `Representation.coindResHomEquiv_symm_apply_indCoindEquiv_mk`: the two directions of
  `Representation.coindResHomEquiv` on the functions supported on one right coset of `S`.
* `Representation.IntertwiningMap.ker_coindLift_le`: the kernel of the lift lies in the kernel
  of `f`.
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
    Subtype.ext <| funext fun g ↦ by simpa using h _ (P.apply_mem_toSubmodule g hv)⟩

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

section FiniteIndex

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {S : Subgroup G} [S.FiniteIndex]

/-- **Frobenius reciprocity for maps out of a coinduced representation**: for a subgroup `S` of
finite index in `G`, the `G`-equivariant maps from `ρ.coind S.subtype` to `τ` correspond to the
`S`-equivariant maps from `ρ` to the restriction of `τ`. A map `F` corresponds to `v ↦ F f`, where
`f` is the function supported on `S` with the value `v` at `1`
(`Representation.coindResHomEquiv_apply_val_one`). -/
noncomputable def coindResHomEquiv (ρ : Representation k S V) (τ : Representation k G W) :
    IntertwiningMap (ρ.coind S.subtype) τ ≃ₗ[k] IntertwiningMap ρ (τ.comp S.subtype) :=
  letI := Classical.decRel (QuotientGroup.rightRel S)
  (Equiv.intertwiningMapCongr (indCoindEquiv ρ).symm (Equiv.refl τ)).trans
    { toFun F := ⟨F.toLinearMap ∘ₗ IndV.mk S.subtype ρ 1, fun s ↦ LinearMap.ext fun v ↦
        (congrArg F (ind_apply_map_mk_one S.subtype ρ s v)).symm.trans (F.isIntertwining _ _ _ _)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := ⟨IndV.lift S.subtype f.toLinearMap f.isIntertwining',
        IndV.lift_comp_ind S.subtype f.toLinearMap f.isIntertwining'⟩
      left_inv F := IntertwiningMap.ext <| IndV.hom_ext_of_comp_mk_one S.subtype
        (IndV.lift_comp_ind S.subtype _ _) F.isIntertwining' <| LinearMap.ext fun v ↦
          (IndV.lift_mk S.subtype _ _ 1 v).trans (by simp)
      right_inv f := IntertwiningMap.ext <| LinearMap.ext fun v ↦
        (IndV.lift_mk S.subtype _ _ 1 v).trans (by simp) }

section Generators

variable [DecidableRel (QuotientGroup.rightRel S)]

/-- The map corresponding to `F` takes at `v` the value of `F` at the function supported on `S` with
the value `v` at `1`, which is the image `indCoindEquiv ρ ⟦1 ⊗ v⟧` of a generator of the induced
representation (`Representation.indCoindEquiv_mk_apply_of_mem`,
`Representation.indCoindEquiv_mk_apply_of_notMem`). -/
theorem coindResHomEquiv_apply (ρ : Representation k S V) (τ : Representation k G W)
    (F : IntertwiningMap (ρ.coind S.subtype) τ) (v : V) :
    coindResHomEquiv ρ τ F v = F (indCoindEquiv ρ (IndV.mk S.subtype ρ 1 v)) := by
  cases Subsingleton.elim ‹DecidableRel (QuotientGroup.rightRel S)› (Classical.decRel _)
  let _ := Classical.decRel (QuotientGroup.rightRel S)
  -- By definition the left side is `F` after `indCoindEquiv ρ`, at the generator `⟦1 ⊗ v⟧`.
  exact Equiv.intertwiningMapCongr_apply (indCoindEquiv ρ).symm (Equiv.refl τ) F _

/-- The map out of the coinduced representation corresponding to `f` sends the function
`indCoindEquiv ρ ⟦g ⊗ v⟧`, which is supported on `S g` with the value `v` at `g`, to
`τ g⁻¹ (f v)`. -/
theorem coindResHomEquiv_symm_apply_indCoindEquiv_mk (ρ : Representation k S V)
    (τ : Representation k G W) (f : IntertwiningMap ρ (τ.comp S.subtype)) (g : G) (v : V) :
    (coindResHomEquiv ρ τ).symm f (indCoindEquiv ρ (IndV.mk S.subtype ρ g v)) = τ g⁻¹ (f v) := by
  obtain ⟨F, rfl⟩ := (coindResHomEquiv ρ τ).surjective f
  have h := (indCoindEquiv ρ).toIntertwiningMap.isIntertwining _ _ g⁻¹ (IndV.mk S.subtype ρ 1 v)
  rw [ind_mk, one_mul, inv_inv] at h
  rw [LinearEquiv.symm_apply_apply, coindResHomEquiv_apply, ← F.isIntertwining]
  exact congrArg F h

end Generators

/-- The map corresponding to `F` takes at `f 1` the value `F f`, for a function `f` supported
on `S`. -/
theorem coindResHomEquiv_apply_val_one (ρ : Representation k S V) (τ : Representation k G W)
    (F : IntertwiningMap (ρ.coind S.subtype) τ) {f : ρ.coindV S.subtype}
    (hf : ∀ x ∉ S, f.val x = 0) : coindResHomEquiv ρ τ F (f.val 1) = F f := by
  let _ := Classical.decRel (QuotientGroup.rightRel S)
  rw [coindResHomEquiv_apply]
  refine congrArg F (Subtype.ext (funext fun x ↦ ?_))
  by_cases hx : x ∈ S
  · rw [indCoindEquiv_mk_apply_of_mem ρ (g := 1) (x := x) _ (by simpa using hx)]
    simpa using (f.property ⟨x, hx⟩ 1).symm
  · rw [indCoindEquiv_mk_apply_of_notMem ρ (g := 1) (x := x) _ (by simpa using hx), hf x hx]

end FiniteIndex

end Representation
