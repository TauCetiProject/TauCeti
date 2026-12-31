/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Topology.Homotopy.Isotopy.Prod

/-!
# Products of diffeotopies

Two diffeotopies `φ_t` of `M` and `ψ_t` of `N` run simultaneously give the diffeotopy

`(φ × ψ)_t (x, y) = (φ_t x, ψ_t y)`

of the product manifold `M × N` (`TauCeti.Diffeotopy.prodCongr`), the smooth counterpart of the
product of ambient isotopies `TauCeti.AmbientIsotopy.prodCongr`. Its time slices are the products
`φ_t × ψ_t` of the time slices (`TauCeti.Diffeotopy.timeSlice_prodCongr`). The two projections
intertwine it with its factors: `pr₁ ∘ (φ × ψ)_t = φ_t ∘ pr₁` and `pr₂ ∘ (φ × ψ)_t = ψ_t ∘ pr₂`
(`TauCeti.Diffeotopy.semiconj_fst_timeSlice_prodCongr`,
`TauCeti.Diffeotopy.semiconj_snd_timeSlice_prodCongr`). These identities transport invariants of
diffeotopies that are natural under such intertwining maps, for instance the flux, from the
factors to the product.

The product is compatible with the group operations on diffeotopies: the product of constant
diffeotopies is constant, and products commute with pointwise composition and inversion.

A diffeotopy of one factor can also be run for a time that depends on the other factor. For a
`C^n` function `τ : N → [0, 1]`, the map `(x, y) ↦ (Φ (τ y, x), y)` is a `C^n` diffeomorphism of
`M × N` (`TauCeti.Diffeotopy.sliceProdLeft`), with inverse `(x, y) ↦ (φ_{τ y}⁻¹ x, y)`. It is the
identity over the zeros of `τ` and the final diffeomorphism of `Φ` where `τ` is one, so a cut-off
function `τ` confines the motion of `Φ` to a neighbourhood of a subset of `N`.

## Main definitions

* `TauCeti.Diffeotopy.prodCongr Φ Ψ`: the product diffeotopy
  `(t, (x, y)) ↦ (Φ (t, x), Ψ (t, y))`.
* `TauCeti.Diffeotopy.sliceProdLeft Φ hτ`, `TauCeti.Diffeotopy.sliceProdRight Ψ hρ`: the
  diffeomorphisms `(x, y) ↦ (Φ (τ y, x), y)` and `(x, y) ↦ (x, Ψ (ρ x, y))` of `M × N`.

## Main results

* `TauCeti.Diffeotopy.timeSlice_prodCongr`, `TauCeti.Diffeotopy.final_prodCongr`: the time slices
  and the final diffeomorphism of a product are products.
* `TauCeti.Diffeotopy.semiconj_fst_timeSlice_prodCongr`,
  `TauCeti.Diffeotopy.semiconj_snd_timeSlice_prodCongr`: the projections intertwine the product
  with its factors.
* `TauCeti.Diffeotopy.refl_prodCongr_refl`, `TauCeti.Diffeotopy.prodCongr_trans_prodCongr`,
  `TauCeti.Diffeotopy.prodCongr_symm`: compatibility with the constant diffeotopy, pointwise
  composition and inversion.
* `TauCeti.Diffeotopy.toAmbientIsotopy_prodCongr`: forgetting smoothness gives the product of
  ambient isotopies.
* `TauCeti.Diffeotopy.sliceProdLeft_apply_of_eq_zero`,
  `TauCeti.Diffeotopy.sliceProdLeft_apply_of_eq_one`,
  `TauCeti.Diffeotopy.sliceProdLeft_apply_of_forall_eq` and their `sliceProdRight` counterparts:
  the sliced motion is the identity where the time vanishes, the final diffeomorphism where it is
  one, and fixes the points that the diffeotopy fixes at all times.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2.
-/

public section

noncomputable section

namespace TauCeti

namespace Diffeotopy

open unitInterval
open scoped Manifold ContDiff

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} (Φ : Diffeotopy J n M) (Ψ : Diffeotopy J' n N)

/-- The **product** of two diffeotopies, `(t, (x, y)) ↦ (Φ (t, x), Ψ (t, y))`: the two motions
run simultaneously on the product manifold. -/
def prodCongr : Diffeotopy (J.prod J') n (M × N) where
  toDiffeomorph :=
    { toFun := fun p ↦ (p.1, Φ (p.1, p.2.1), Ψ (p.1, p.2.2))
      invFun := fun p ↦
        (p.1, (Φ.toDiffeomorph.symm (p.1, p.2.1)).2, (Ψ.toDiffeomorph.symm (p.1, p.2.2)).2)
      left_inv := fun p ↦ Prod.ext rfl <| Prod.ext (Φ.symm_apply_apply (p.1, p.2.1))
        (Ψ.symm_apply_apply (p.1, p.2.2))
      right_inv := fun p ↦ Prod.ext rfl <| Prod.ext (Φ.apply_symm_apply (p.1, p.2.1))
        (Ψ.apply_symm_apply (p.1, p.2.2))
      contMDiff_toFun :=
        contMDiff_fst.prodMk
          ((Φ.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
            (Ψ.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
      contMDiff_invFun :=
        contMDiff_fst.prodMk
          (((contMDiff_snd.comp Φ.toDiffeomorph.symm.contMDiff).comp
              (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
            ((contMDiff_snd.comp Ψ.toDiffeomorph.symm.contMDiff).comp
              (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))) }
  fst_apply _ := rfl
  snd_apply_zero' p := by
    -- The motions of the factors start at the identity.
    exact Prod.ext (Φ.apply_zero p.1) (Ψ.apply_zero p.2)

/-- The product diffeotopy moves each coordinate by its own diffeotopy. -/
@[simp]
theorem prodCongr_apply (p : I × M × N) :
    Φ.prodCongr Ψ p = (Φ (p.1, p.2.1), Ψ (p.1, p.2.2)) :=
  (rfl)

/-- The motion of a product diffeotopy on the cylinder is the pair of motions of its factors. -/
theorem cylinderMap_prodCongr (p : (M × N) × I) :
    (Φ.prodCongr Ψ).cylinderMap p =
      (Φ.cylinderMap (p.1.1, p.2), Ψ.cylinderMap (p.1.2, p.2)) := by
  simp only [cylinderMap_apply, prodCongr_apply]

/-- The time slices of a product diffeotopy are the products of the time slices. -/
@[simp]
theorem timeSlice_prodCongr (t : I) :
    (Φ.prodCongr Ψ).timeSlice t = (Φ.timeSlice t).prodCongr (Ψ.timeSlice t) :=
  Diffeomorph.ext fun ⟨_, _⟩ ↦ by
    simp only [timeSlice_apply, prodCongr_apply, Diffeomorph.coe_prodCongr, Prod.map_apply]

/-- The final diffeomorphism of a product diffeotopy is the product of the final
diffeomorphisms. -/
@[simp]
theorem final_prodCongr : (Φ.prodCongr Ψ).final = Φ.final.prodCongr Ψ.final := by
  rw [final_def, final_def, final_def, timeSlice_prodCongr]

/-- The first projection intertwines the product diffeotopy with its first factor:
`pr₁ ∘ (φ × ψ)_t = φ_t ∘ pr₁`. -/
theorem semiconj_fst_timeSlice_prodCongr (t : I) :
    Function.Semiconj Prod.fst ((Φ.prodCongr Ψ).timeSlice t) (Φ.timeSlice t) :=
  fun _ ↦ by simp only [timeSlice_apply, prodCongr_apply]

/-- The second projection intertwines the product diffeotopy with its second factor:
`pr₂ ∘ (φ × ψ)_t = ψ_t ∘ pr₂`. -/
theorem semiconj_snd_timeSlice_prodCongr (t : I) :
    Function.Semiconj Prod.snd ((Φ.prodCongr Ψ).timeSlice t) (Ψ.timeSlice t) :=
  fun _ ↦ by simp only [timeSlice_apply, prodCongr_apply]

/-- The product of the constant diffeotopies is the constant diffeotopy. -/
@[simp]
theorem refl_prodCongr_refl : (refl J n M).prodCongr (refl J' n N) = refl (J.prod J') n (M × N) :=
  ext fun _ ↦ by simp only [prodCongr_apply, refl_apply]

/-- Products of diffeotopies commute with pointwise composition. -/
@[simp]
theorem prodCongr_trans_prodCongr (Φ' : Diffeotopy J n M) (Ψ' : Diffeotopy J' n N) :
    (Φ.prodCongr Ψ).trans (Φ'.prodCongr Ψ') = (Φ.trans Φ').prodCongr (Ψ.trans Ψ') :=
  ext fun _ ↦ by simp only [trans_apply, prodCongr_apply]

/-- The pointwise inverse of a product diffeotopy is the product of the pointwise inverses. -/
@[simp]
theorem prodCongr_symm : (Φ.prodCongr Ψ).symm = Φ.symm.prodCongr Ψ.symm :=
  ext fun p ↦ by
    rw [symm_apply, prodCongr_apply, symm_apply, symm_apply]
    -- The inverse of the product's total diffeomorphism is its `invFun`, the pair of inverses.
    rfl

/-- Forgetting smoothness turns the product of diffeotopies into the product of ambient
isotopies. -/
@[simp]
theorem toAmbientIsotopy_prodCongr :
    (Φ.prodCongr Ψ).toAmbientIsotopy = Φ.toAmbientIsotopy.prodCongr Ψ.toAmbientIsotopy :=
  AmbientIsotopy.ext fun p ↦ by
    rw [toAmbientIsotopy_apply, AmbientIsotopy.prodCongr_apply, toAmbientIsotopy_apply,
      toAmbientIsotopy_apply, prodCongr_apply]


/-! ### Motions run for a time depending on the other factor -/

section Slice

variable {τ : N → I} (hτ : ContMDiff J' (𝓡∂ 1) n τ) {ρ : M → I} (hρ : ContMDiff J (𝓡∂ 1) n ρ)

/-- **A motion of the first factor run for a time depending on the second.** For a `C^n` function
`τ : N → [0, 1]`, the diffeomorphism `(x, y) ↦ (Φ (τ y, x), y)` of `M × N`: over each `y`, the
time slice of `Φ` at time `τ y`. Its inverse is `(x, y) ↦ (φ_{τ y}⁻¹ x, y)`. -/
def sliceProdLeft : (M × N) ≃ₘ^n⟮J.prod J', J.prod J'⟯ (M × N) where
  toFun p := (Φ (τ p.2, p.1), p.2)
  invFun p := (Φ.symm (τ p.2, p.1), p.2)
  left_inv p := Prod.ext (Φ.symm_apply_mk_apply (τ p.2) p.1) rfl
  right_inv p := Prod.ext (Φ.apply_mk_symm_apply (τ p.2) p.1) rfl
  contMDiff_toFun :=
    (Φ.contMDiff.comp ((hτ.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd
  contMDiff_invFun :=
    (Φ.symm.contMDiff.comp ((hτ.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd

@[simp]
theorem sliceProdLeft_apply (p : M × N) : Φ.sliceProdLeft hτ p = (Φ (τ p.2, p.1), p.2) :=
  (rfl)

theorem sliceProdLeft_symm_apply (p : M × N) :
    (Φ.sliceProdLeft hτ).symm p = (Φ.symm (τ p.2, p.1), p.2) :=
  (rfl)

/-- The inverse of a sliced motion is the sliced inverse motion. -/
@[simp]
theorem sliceProdLeft_symm : (Φ.sliceProdLeft hτ).symm = Φ.symm.sliceProdLeft hτ :=
  _root_.Diffeomorph.ext fun _ ↦ rfl

/-- Slicing the constant diffeotopy gives the identity. -/
@[simp]
theorem refl_sliceProdLeft : (refl J n M).sliceProdLeft hτ = _root_.Diffeomorph.refl _ _ _ :=
  _root_.Diffeomorph.ext fun _ ↦ by simp only [sliceProdLeft_apply, refl_apply,
    _root_.Diffeomorph.coe_refl, id]

/-- Slicing commutes with pointwise composition of diffeotopies. -/
@[simp]
theorem sliceProdLeft_trans (Φ' : Diffeotopy J n M) :
    (Φ.sliceProdLeft hτ).trans (Φ'.sliceProdLeft hτ) = (Φ.trans Φ').sliceProdLeft hτ :=
  _root_.Diffeomorph.ext fun _ ↦ by simp only [_root_.Diffeomorph.coe_trans, Function.comp_apply,
    sliceProdLeft_apply, trans_apply]

/-- `Φ.sliceProdLeft hτ` fixes the points over which `τ` vanishes. -/
theorem sliceProdLeft_apply_of_eq_zero {p : M × N} (hp : τ p.2 = 0) :
    Φ.sliceProdLeft hτ p = p := by
  rw [sliceProdLeft_apply, hp, apply_zero]

/-- Over the points where `τ` is one, `Φ.sliceProdLeft hτ` is the final diffeomorphism of `Φ`. -/
theorem sliceProdLeft_apply_of_eq_one {p : M × N} (hp : τ p.2 = 1) :
    Φ.sliceProdLeft hτ p = (Φ.final p.1, p.2) := by
  rw [sliceProdLeft_apply, hp, final_apply]

/-- `Φ.sliceProdLeft hτ` fixes the points whose first coordinate `Φ` fixes at all times. -/
theorem sliceProdLeft_apply_of_forall_eq {p : M × N} (hp : ∀ t, Φ (t, p.1) = p.1) :
    Φ.sliceProdLeft hτ p = p := by
  rw [sliceProdLeft_apply, hp]

/-- **A motion of the second factor run for a time depending on the first.** For a `C^n` function
`ρ : M → [0, 1]`, the diffeomorphism `(x, y) ↦ (x, Ψ (ρ x, y))` of `M × N`: over each `x`, the
time slice of `Ψ` at time `ρ x`. Its inverse is `(x, y) ↦ (x, ψ_{ρ x}⁻¹ y)`. -/
def sliceProdRight : (M × N) ≃ₘ^n⟮J.prod J', J.prod J'⟯ (M × N) where
  toFun p := (p.1, Ψ (ρ p.1, p.2))
  invFun p := (p.1, Ψ.symm (ρ p.1, p.2))
  left_inv p := Prod.ext rfl (Ψ.symm_apply_mk_apply (ρ p.1) p.2)
  right_inv p := Prod.ext rfl (Ψ.apply_mk_symm_apply (ρ p.1) p.2)
  contMDiff_toFun :=
    contMDiff_fst.prodMk (Ψ.contMDiff.comp ((hρ.comp contMDiff_fst).prodMk contMDiff_snd))
  contMDiff_invFun :=
    contMDiff_fst.prodMk (Ψ.symm.contMDiff.comp ((hρ.comp contMDiff_fst).prodMk contMDiff_snd))

@[simp]
theorem sliceProdRight_apply (p : M × N) : Ψ.sliceProdRight hρ p = (p.1, Ψ (ρ p.1, p.2)) :=
  (rfl)

theorem sliceProdRight_symm_apply (p : M × N) :
    (Ψ.sliceProdRight hρ).symm p = (p.1, Ψ.symm (ρ p.1, p.2)) :=
  (rfl)

/-- The inverse of a sliced motion is the sliced inverse motion. -/
@[simp]
theorem sliceProdRight_symm : (Ψ.sliceProdRight hρ).symm = Ψ.symm.sliceProdRight hρ :=
  _root_.Diffeomorph.ext fun _ ↦ rfl

/-- Slicing the constant diffeotopy gives the identity. -/
@[simp]
theorem refl_sliceProdRight : (refl J' n N).sliceProdRight hρ = _root_.Diffeomorph.refl _ _ _ :=
  _root_.Diffeomorph.ext fun _ ↦ by simp only [sliceProdRight_apply, refl_apply,
    _root_.Diffeomorph.coe_refl, id]

/-- Slicing commutes with pointwise composition of diffeotopies. -/
@[simp]
theorem sliceProdRight_trans (Ψ' : Diffeotopy J' n N) :
    (Ψ.sliceProdRight hρ).trans (Ψ'.sliceProdRight hρ) = (Ψ.trans Ψ').sliceProdRight hρ :=
  _root_.Diffeomorph.ext fun _ ↦ by simp only [_root_.Diffeomorph.coe_trans, Function.comp_apply,
    sliceProdRight_apply, trans_apply]

/-- `Ψ.sliceProdRight hρ` fixes the points over which `ρ` vanishes. -/
theorem sliceProdRight_apply_of_eq_zero {p : M × N} (hp : ρ p.1 = 0) :
    Ψ.sliceProdRight hρ p = p := by
  rw [sliceProdRight_apply, hp, apply_zero]

/-- Over the points where `ρ` is one, `Ψ.sliceProdRight hρ` is the final diffeomorphism of `Ψ`. -/
theorem sliceProdRight_apply_of_eq_one {p : M × N} (hp : ρ p.1 = 1) :
    Ψ.sliceProdRight hρ p = (p.1, Ψ.final p.2) := by
  rw [sliceProdRight_apply, hp, final_apply]

/-- `Ψ.sliceProdRight hρ` fixes the points whose second coordinate `Ψ` fixes at all times. -/
theorem sliceProdRight_apply_of_forall_eq {p : M × N} (hp : ∀ t, Ψ (t, p.2) = p.2) :
    Ψ.sliceProdRight hρ p = p := by
  rw [sliceProdRight_apply, hp]

end Slice

end Diffeotopy

end TauCeti
