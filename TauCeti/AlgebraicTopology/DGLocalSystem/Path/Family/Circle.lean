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
`R[π₁(S¹, a)] = R[t, t⁻¹]` with the left regular representation, `t` the class of winding number
one. Let `f : S¹ → S¹` be a map of degree `d`, that is, multiplying winding numbers by `d` on
fundamental groups, `y` a point and `δ` a Moore path from `a` to `f y`. The pullback of the regular
system along `f`, with its basepoint changed to `f y` along `δ` as
`TauCeti.DGLocalSystemFamily.pullbackBasepointChange` does, has homology `R[t, t⁻¹]` as a module
through `t ↦ tᵈ` (`TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`). For `d ≠ 0`
this is free of rank `|d|` over `R[π₁(S¹, y)]`, with basis `1, t, …, t^{|d| - 1}`
(`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularCircleFreeEquiv`): every integer is uniquely
`d k + i` with `0 ≤ i < |d|`. For `d = 2` this is the basis `1, t`.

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

section Transversal

variable {M N : Type*} [Group M] [Group N] (WM : M ≃* Multiplicative ℤ)
  (WN : N ≃* Multiplicative ℤ) (ψ : M →* N) {d : ℤ}

private theorem toAdd_mul_powers (hψ : ∀ g, (WN (ψ g)).toAdd = d * (WM g).toAdd) (i : ℕ) (m : M) :
    (WN (ψ m * WN.symm (.ofAdd (i : ℤ)))).toAdd = d * (WM m).toAdd + i := by
  rw [map_mul, MulEquiv.apply_symm_apply, toAdd_mul, hψ, toAdd_ofAdd]

/-- The transversal `(i, m) ↦ ψ m * tⁱ`, `0 ≤ i < |d|`, of the image of `ψ`, where `t` generates
`N ≅ ℤ` and `ψ` multiplies the integers by `d`. -/
private def powersTransversal (hd : d ≠ 0) (hψ : ∀ g, (WN (ψ g)).toAdd = d * (WM g).toAdd) :
    (Σ _ : Fin d.natAbs, M) ≃ N :=
  Equiv.ofBijective (fun im ↦ ψ im.2 * WN.symm (.ofAdd (im.1 : ℤ))) <| by
    refine ⟨fun ⟨i, m⟩ ⟨j, m'⟩ h ↦ ?_, fun n ↦ ?_⟩
    · have h' := congrArg (fun n ↦ (WN n).toAdd) h
      simp only [toAdd_mul_powers WM WN ψ hψ] at h'
      have key (k : Fin d.natAbs) : ((k : ℕ) : ℤ) % d = k := by
        rw [← Int.emod_abs]
        exact Int.emod_eq_of_lt (by positivity) (by rw [Int.abs_eq_natAbs]; exact_mod_cast k.isLt)
      have hij : (i : ℕ) = j := by
        have := congrArg (· % d) h'
        simp only [Int.mul_add_emod_self_left, key] at this
        exact_mod_cast this
      obtain rfl : i = j := Fin.ext hij
      have hm : (WM m).toAdd = (WM m').toAdd := by
        rw [hij] at h'
        exact mul_left_cancel₀ hd (add_right_cancel h')
      rw [WM.injective (Multiplicative.toAdd.injective hm)]
    · set z := (WN n).toAdd
      have h0 : 0 ≤ z % d := Int.emod_nonneg z hd
      have hlt : (z % d).toNat < d.natAbs := by
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
        exact Int.emod_lt z hd
      refine ⟨⟨⟨(z % d).toNat, hlt⟩, WM.symm (.ofAdd (z / d))⟩, WN.injective ?_⟩
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul_powers WM WN ψ hψ, MulEquiv.apply_symm_apply, toAdd_ofAdd,
        Int.toNat_of_nonneg h0, Int.mul_ediv_add_emod]

private theorem powersTransversal_apply (hd : d ≠ 0)
    (hψ : ∀ g, (WN (ψ g)).toAdd = d * (WM g).toAdd) (i : Fin d.natAbs) (m : M) :
    powersTransversal WM WN ψ hd hψ ⟨i, m⟩ = ψ m * WN.symm (.ofAdd (i : ℤ)) :=
  rfl

variable (R : Type*) [CommRing R] in
/-- **`R[t, t⁻¹]` over itself through `t ↦ tᵈ` is free with basis `1, t, …, t^{|d| - 1}`**: for
`ψ : M →* N` multiplying the integers by `d ≠ 0` under `M ≅ ℤ ≅ N`, the regular representation of
`N` restricted along `ψ` is the free representation of `M` on `Fin |d|`, the generator `i`
corresponding to the monomial `tⁱ`. -/
private def freeEquivLeftRegularCompPowers (hd : d ≠ 0)
    (hψ : ∀ g, (WN (ψ g)).toAdd = d * (WM g).toAdd) :
    (Representation.free R M (Fin d.natAbs)).Equiv ((Representation.leftRegular R N).comp ψ) :=
  Representation.freeEquivOfBasis _ (MonoidAlgebra.basis N R) (powersTransversal WM WN ψ hd hψ)
    fun g h i ↦ by simp [powersTransversal_apply, mul_assoc]

end Transversal

namespace DGLocalSystem

universe v

variable {p : ℝ} [Fact (0 < p)] {R : Type} [CommRing R] (f : C(AddCircle p, AddCircle p))
  (y : AddCircle p) {a : AddCircle p}

/-- **The pullback along a map of degree `d` of a DG local system on the circle with regular
homology is free of rank `|d|`.** Let `M` be a DG local system at `a` on the circle whose homology
is the left regular representation of `π₁(S¹, a)`, through `σ`. Let `f` be a map of the circle of
degree `d ≠ 0`, `y` a point and `δ` a Moore path from `a` to `f y`. Changing the basepoint of `M`
to `f y` and pulling back along `f` gives a DG local system at `y` whose homology is the free
representation of `π₁(S¹, y)` on `Fin |d|`. The generator `i` corresponds to the monomial `tⁱ`,
for `t` the class of winding number one at `a`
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
  (freeEquivLeftRegularCompPowers (AddCircle.windingNumberIso y) (AddCircle.windingNumberIso a)
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
      (FundamentalGroup.map f y)) R hd fun g ↦ by
        -- Changing the basepoint along `δ` preserves winding numbers.
        have h := AddCircle.windingNumberIso_fundamentalGroupMulEquivOfPath (p := p) δ.toPath
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
            (FundamentalGroup.map f y g))
        rw [MulEquiv.apply_symm_apply] at h
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← h]
        exact hf g).trans
    (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)

/-- The generator `single i (single g r)` of the free representation corresponds to the monomial
`r ψ(g) tⁱ` of `R[π₁(S¹, a)]`, where `ψ = (δ-conjugation) ∘ f_*` and `t` is the class of winding
number one at `a`. -/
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
  exact congrArg (pullbackBasepointChangeLeftRegularEquiv f y M δ σ) <|
    (Representation.freeEquivOfBasis_single _ _ _ _ i g r).trans <| by
      rw [powersTransversal_apply, basis_apply, smul_single, smul_eq_mul, mul_one,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- **The pullback of the regular DG local system of the circle along a map of degree `d`.** Let
`f` be a map of the circle of degree `d ≠ 0`, `y` a point and `δ` a Moore path from `a` to `f y`.
Changing the basepoint of the regular DG local system `C_*(Ω_a S¹; R)` to `f y` and pulling back
along `f` gives a DG local system at `y` whose homology is the free representation of
`π₁(S¹, y)` on `Fin |d|`: the module `R[t, t⁻¹]` through `t ↦ tᵈ`, free with basis
`1, t, …, t^{|d| - 1}`. The generators are described by
`TauCeti.DGLocalSystem.pullbackBasepointChangeCircleFreeEquiv_single`. -/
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

end DGLocalSystem

end TauCeti
