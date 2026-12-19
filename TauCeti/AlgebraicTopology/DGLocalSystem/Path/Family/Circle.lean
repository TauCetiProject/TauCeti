/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Regular
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy

/-!
# Pulling the regular DG local system of the circle back along a map of degree `d`

The homology of the regular DG local system `C_*(Ω_a S¹; R)` of the circle is the group ring
`R[π₁(S¹, a)] = R[t, t⁻¹]` with the left regular representation
(`TauCeti.regularCohomologyRepresentationEquiv`), where `t` is the element of winding number one
of `π₁(S¹, a)`, as a monomial of the group ring. This identification inverts group elements: the
monomial `tⁱ` is the homology class of a loop of winding number `-i`
(`TauCeti.regularCohomologyRepresentationEquiv_single`). Let `f : S¹ → S¹` be a map of degree
`d`, that is, multiplying winding numbers by `d` on fundamental groups, `y` a point and `δ` a
Moore path from `a` to `f y`. The pullback of the regular system along `f`, with its basepoint
changed to `f y` along `δ` as
`TauCeti.DGLocalSystemFamily.pullbackBasepointChange` does, has homology `R[t, t⁻¹]` as a module
through `t ↦ tᵈ` (`TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`). For `d ≠ 0`
this is free of rank `|d|` over `R[π₁(S¹, y)]`, with basis `1, t, …, t^{|d| - 1}`
(`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularCircleFreeEquiv`), from
`Representation.freeEquivLeftRegularCompOfZPowers`: every integer is uniquely `d k + i` with
`0 ≤ i < |d|`. For `d = 2` this is the basis `1, t`.

No condition relates `f` to the basepoints: the map may move the basepoint `a`, and changing the
basepoint along `δ` preserves winding numbers
(`AddCircle.windingNumberIso_fundamentalGroupMulEquivOfPath`), so the answer depends only on the
degree. The case of `z ↦ z²` on the unit circle, which fixes the basepoint, is
`TauCeti.Circle.bijective_cohomologyMap_loopChainMap_sq_add_mul`.

## Main definitions

* `TauCeti.DGLocalSystem.pullbackBasepointChangeCircleFreeEquiv`: the pullback along a map of
  degree `d ≠ 0` of a DG local system on the circle with regular homology is free of rank `|d|`.
* `TauCeti.DGLocalSystem.pullbackBasepointChangeRegularCircleFreeEquiv`: the case of the regular
  DG local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

open CategoryTheory MonoidAlgebra

namespace TauCeti

namespace DGLocalSystem

universe v

variable {p : ℝ} [Fact (0 < p)] {R : Type} [CommRing R] (f : C(AddCircle p, AddCircle p))
  (y : AddCircle p) {a : AddCircle p}

/-- **The pullback along a map of degree `d` of a DG local system on the circle with regular
homology is free of rank `|d|`.** Let `M` be a DG local system at `a` on the circle whose homology
is the left regular representation of `π₁(S¹, a)`, through `σ`. Let `f` be a map of the circle of
degree `d ≠ 0`, `y` a point and `δ` a Moore path from `a` to `f y`. Changing the basepoint of `M`
to `f y` and pulling back along `f` gives a DG local system at `y` whose homology is the free
representation of `π₁(S¹, y)` on `Fin |d|`. The generator `i` corresponds to the monomial `tⁱ`
of `R[π₁(S¹, a)]`, for `t` the element of winding number one of `π₁(S¹, a)`
(`TauCeti.DGLocalSystem.pullbackBasepointChangeCircleFreeEquiv_single`). -/
def pullbackBasepointChangeCircleFreeEquiv
    (M : DGRightModuleCat.{0, 0, v} (loopChain_isDGAlgebra (AddCircle p) a R))
    (σ : (Representation.leftRegular R (FundamentalGroup (AddCircle p) a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (δ : MoorePathBetween (AddCircle p) a (f y)) {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ g, AddCircle.windingNumber (FundamentalGroup.map f y g) =
      d * AddCircle.windingNumber g) :
    (Representation.free R (FundamentalGroup (AddCircle p) y) (Fin d.natAbs)).Equiv
      (((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj M)).isDGRightModule).cohomologyRepresentation :=
  (Representation.freeEquivLeftRegularCompOfZPowers R
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
      (FundamentalGroup.map f y)) (AddCircle.windingNumberIso y) (AddCircle.windingNumberIso a)
      hd fun g ↦ by
        -- Changing the basepoint along `δ` preserves winding numbers.
        have h := AddCircle.windingNumberIso_fundamentalGroupMulEquivOfPath (p := p) δ.toPath
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
            (FundamentalGroup.map f y g))
        rw [MulEquiv.apply_symm_apply] at h
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← h]
        exact hf g).trans
    (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)

/-- The generator `single i (single g r)` of the free representation corresponds to the monomial
`r ψ(g) tⁱ` of `R[π₁(S¹, a)]`, where `ψ = (δ-conjugation) ∘ f_*` and `t` is the element of
winding number one of `π₁(S¹, a)`. -/
@[simp]
theorem pullbackBasepointChangeCircleFreeEquiv_single
    (M : DGRightModuleCat.{0, 0, v} (loopChain_isDGAlgebra (AddCircle p) a R))
    (σ : (Representation.leftRegular R (FundamentalGroup (AddCircle p) a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (δ : MoorePathBetween (AddCircle p) a (f y)) {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ g, AddCircle.windingNumber (FundamentalGroup.map f y g) =
      d * AddCircle.windingNumber g) (i : Fin d.natAbs) (g : FundamentalGroup (AddCircle p) y)
    (r : R) :
    pullbackBasepointChangeCircleFreeEquiv f y M σ δ hd hf (Finsupp.single i (single g r)) =
      pullbackBasepointChangeLeftRegularEquiv f y M δ σ
        (single ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
          (FundamentalGroup.map f y g) * (AddCircle.windingNumberIso a).symm (.ofAdd (i : ℤ)))
          r) := by
  -- The equivalence is a composite (`Representation.Equiv.trans_apply`), whose first factor sends
  -- the generator to the monomial at the transversal point `ψ g * tⁱ`.
  exact congrArg (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)
    (Representation.freeEquivLeftRegularCompOfZPowers_single R _ _ _ hd _ i g r)

/-- **The pullback of the regular DG local system of the circle along a map of degree `d`.** Let
`f` be a map of the circle of degree `d ≠ 0`, `y` a point and `δ` a Moore path from `a` to `f y`.
Changing the basepoint of the regular DG local system `C_*(Ω_a S¹; R)` to `f y` and pulling back
along `f` gives a DG local system at `y` whose homology is the free representation of
`π₁(S¹, y)` on `Fin |d|`: the module `R[t, t⁻¹]` through `t ↦ tᵈ`, free with basis
`1, t, …, t^{|d| - 1}`, for `t` the element of winding number one of `π₁(S¹, a)`. Through
`TauCeti.regularCohomologyRepresentationEquiv`, the generator `single i (single 1 1)` is the
class of `[ℓ] ⊗ [δ]` in the homology of the pullback, for `ℓ` a loop at `a` of winding number
`-i`, that is, the image of the class of `ℓ` under `m ↦ m ⊗ [δ]`
(`TauCeti.tensorPathChainPointCohomologyEquiv`,
`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularCircleFreeEquiv_single`). -/
def pullbackBasepointChangeRegularCircleFreeEquiv (δ : MoorePathBetween (AddCircle p) a (f y))
    {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ g, AddCircle.windingNumber (FundamentalGroup.map f y g) =
      d * AddCircle.windingNumber g) :
    (Representation.free R (FundamentalGroup (AddCircle p) y) (Fin d.natAbs)).Equiv
      (IsDGRightModule.cohomologyRepresentation ((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj (DGRightModuleCat.of
          (loopChain_isDGAlgebra (AddCircle p) a R).isDGRightModule))).isDGRightModule) :=
  pullbackBasepointChangeCircleFreeEquiv f y _
    (regularCohomologyRepresentationEquiv R fun _ ↦ inferInstance) δ hd hf

/-- The generator `single i (single g r)` of the free representation corresponds to the monomial
`r ψ(g) tⁱ` of `R[π₁(S¹, a)]`, where `ψ = (δ-conjugation) ∘ f_*` and `t` is the element of
winding number one of `π₁(S¹, a)`; by `TauCeti.regularCohomologyRepresentationEquiv_single`, it is
`r` times the class of `[ℓ] ⊗ [δ]` in the homology of the pullback, for `ℓ` a loop at `a` of class
`t⁻ⁱ ψ(g)⁻¹`. -/
@[simp]
theorem pullbackBasepointChangeRegularCircleFreeEquiv_single
    (δ : MoorePathBetween (AddCircle p) a (f y)) {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ g, AddCircle.windingNumber (FundamentalGroup.map f y g) =
      d * AddCircle.windingNumber g) (i : Fin d.natAbs) (g : FundamentalGroup (AddCircle p) y)
    (r : R) :
    pullbackBasepointChangeRegularCircleFreeEquiv (R := R) f y δ hd hf
        (Finsupp.single i (single g r)) =
      pullbackBasepointChangeLeftRegularEquiv f y _ δ
        (regularCohomologyRepresentationEquiv R fun _ ↦ inferInstance)
        (single ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
          (FundamentalGroup.map f y g) * (AddCircle.windingNumberIso a).symm (.ofAdd (i : ℤ)))
          r) :=
  pullbackBasepointChangeCircleFreeEquiv_single f y _ _ δ hd hf i g r

end DGLocalSystem

end TauCeti
