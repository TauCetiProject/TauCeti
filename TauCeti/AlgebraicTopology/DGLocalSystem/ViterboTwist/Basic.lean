/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Orientation.Viterbo
public import TauCeti.AlgebraicTopology.DGLocalSystem.TorusSign

/-!
# The degree-zero Viterbo twist on the free loop space

Let `M` be a topological manifold of dimension `d`, `R` a commutative ring and
`c : H₂(M; ℤ) → ℤ/2` an additive map. The Viterbo isomorphism with DG coefficients for the
cotangent bundle of `M` identifies symplectic homology with the homology of the free loop space
`𝓛M` twisted by the degree-zero rank-one local system

`η₀ = σ ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})`

of Barraud–Damian–Humilière–Oancea (§§1.5 and 4.1), where `σ` is the sign system along which a
loop of free loops acts by `(-1) ^ ⟨w₂(TM), a⟩` for the class `a` of the torus it sweeps out,
`o_M` is the orientation local system and `w(γ)` is `0` on loops preserving the local orientations
and `-1` on the others. This file defines the twist for an arbitrary `c` in place of the pairing
with the second Stiefel–Whitney class (`TauCeti.RankOneLocalSystem.viterboTwist`), as the product
of the torus sign of `c` (`TauCeti.RankOneLocalSystem.torusSign`) with the orientation part
(`TauCeti.RankOneLocalSystem.viterboOrientationTwist`); for `c = ⟨w₂(TM), -⟩` it is `η₀`.

The laws of the two factors combine:

* on the component of a loop `γ` preserving the orientation the twist is `σ_c ⊗ ev₀^* o_M`
  (`TauCeti.RankOneLocalSystem.viterboTwist_eq_torusSign_mul_pullback_of_orientationSign_eq_one`),
  and a loop `Λ` of free loops acts on it by `(-1) ^ c(a)`, for the torus class `a` of `Λ`, times
  the orientation character of the loop traced by the base points
  (`TauCeti.RankOneLocalSystem.viterboTwist_ρ_apply_of_orientationSign_eq_one`);
* on the component of a loop reversing the orientation the twist is the torus sign `σ_c`
  (`TauCeti.RankOneLocalSystem.viterboTwist_eq_torusSign_of_orientationSign_ne_one`), on which `Λ`
  acts by `(-1) ^ c(a)` alone
  (`TauCeti.RankOneLocalSystem.viterboTwist_ρ_apply_of_orientationSign_ne_one`);
* along the constant loops the twist is the orientation local system of `M`,
  `i_M^* η₀ = o_M` (`TauCeti.RankOneLocalSystem.pullback_constMap_viterboTwist`), since the torus
  sign is trivial there;
* it is trivial along the rotation of every loop
  (`TauCeti.RankOneLocalSystem.viterboTwist_ρ_rotationLoop`). Rotating a loop `γ` once around
  itself sweeps out the torus `(s, t) ↦ γ(s + t)`, which factors through the circle, so `c`
  vanishes on its class; and the factor `ev₀^*(o_M^{-w})` cancels the orientation sign of `γ` by
  which `ev₀^* o_M` alone acts along it. This is the source's check on `ℝP²`: on the component of
  an orientation-reversing loop `η₀ = σ`, and it has monodromy `+1` along the rotation;
* it is its own inverse (`TauCeti.RankOneLocalSystem.inv_viterboTwist`), and it is trivial over a
  ring in which `2 = 0` (`TauCeti.RankOneLocalSystem.viterboTwist_eq_one_of_two_eq_zero`);
* it is defined over `ℤ`: extending its coefficients along a ring homomorphism `R →+* R'` gives
  the twist with coefficients in `R'` (`TauCeti.RankOneLocalSystem.mapRingHom_viterboTwist`), since
  both factors act by signs `±1`
  (`TauCeti.RankOneLocalSystem.mapRingHom_torusSign`,
  `TauCeti.RankOneLocalSystem.mapRingHom_viterboOrientationTwist`). So the twist over any
  commutative ring is the extension of coefficients of the twist over `ℤ`;
* it is additive in the class through the torus sign, `η₀(c + c') = η₀(c) ⊗ σ_{c'}`
  (`TauCeti.RankOneLocalSystem.viterboTwist_add`);
* on an orientable manifold it is the torus sign
  (`TauCeti.HomologicalOrientation.viterboTwist_eq_torusSign`), so it is trivial exactly when `c`
  vanishes on the torus classes or `2 = 0`
  (`TauCeti.HomologicalOrientation.viterboTwist_eq_one_iff`); for `c = 0`, the case of an
  orientable spin manifold, it is trivial;
* it is natural under free loop maps: along the free loop map of `f : P → M` it pulls back to the
  torus sign of `c ∘ f_*` times the twist of the orientation characters of `M` pulled back along
  `f` (`TauCeti.RankOneLocalSystem.pullback_map_viterboTwist`).

The Viterbo isomorphism with DG coefficients pairs a DG local system `𝓕` on `𝓛M` with the local
system `(𝓛π)^*(𝓕 ⊗ η₀)` on the free loops of the cotangent bundle, pulled back along the free loop
map of the projection `π` (Corollary 4.17 of Barraud–Damian–Humilière–Oancea). Along the constant
loops of the total space, and for any map `f : P → M` in place of `π`, this transfer is
`f^*(i_M^* 𝓕 ⊗ o_M)`, naturally in `𝓕`
(`TauCeti.RankOneLocalSystem.viterboTwistTensorPullbackMapConstMapIso`), since `i_P^* (𝓛f)^* η₀`
is `f^* o_M` (`TauCeti.RankOneLocalSystem.pullback_constMap_pullback_map_viterboTwist`). This is
the twisted local system `i_M^* 𝓕 ⊗ o_M` of the zero-energy part of the Viterbo isomorphism, read
on the cotangent bundle.

The torus sign, and so the twist, is defined for manifolds `M` in the lowest universe.

## Main definitions

* `TauCeti.RankOneLocalSystem.viterboTwist R hd c γ`: the degree-zero Viterbo twist
  `σ_c ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})` on the free loop space based at `γ`.

## Main results

* `TauCeti.RankOneLocalSystem.viterboTwist_eq_torusSign_mul_pullback_of_orientationSign_eq_one`,
  `TauCeti.RankOneLocalSystem.viterboTwist_eq_torusSign_of_orientationSign_ne_one`: the twist is
  `σ_c ⊗ ev₀^* o_M` on the component of a loop preserving the orientation and `σ_c` on the
  component of a loop reversing it.
* `TauCeti.RankOneLocalSystem.viterboTwist_ρ_apply_of_orientationSign_eq_one`,
  `TauCeti.RankOneLocalSystem.viterboTwist_ρ_apply_of_orientationSign_ne_one`: its monodromy on
  each kind of component.
* `TauCeti.RankOneLocalSystem.pullback_constMap_viterboTwist`: `i_M^* η₀ = o_M`.
* `TauCeti.RankOneLocalSystem.viterboTwist_ρ_rotationLoop`: the twist is trivial along the rotation
  of every loop.
* `TauCeti.RankOneLocalSystem.inv_viterboTwist`: the twist is its own inverse.
* `TauCeti.RankOneLocalSystem.mapRingHom_viterboTwist`: the twist is compatible with extension of
  coefficients.
* `TauCeti.RankOneLocalSystem.viterboTwist_add`: `η₀(c + c') = η₀(c) ⊗ σ_{c'}`.
* `TauCeti.RankOneLocalSystem.pullback_map_viterboTwist`: the twist is natural under free loop
  maps.
* `TauCeti.RankOneLocalSystem.pullback_constMap_pullback_map_viterboTwist`,
  `TauCeti.RankOneLocalSystem.viterboTwistTensorPullbackMapConstMapIso`: along the constant loops,
  `i_P^* (𝓛f)^* η₀ = f^* o_M` and `i_P^* (𝓛f)^*(𝓕 ⊗ η₀) ≅ f^*(i_M^* 𝓕 ⊗ o_M)`.
* `TauCeti.HomologicalOrientation.viterboTwist_eq_one_iff`: on an orientable manifold the twist is
  trivial exactly when `c` vanishes on the torus classes or `2 = 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1, and Corollary 4.17.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, EMS (2015), §§5–6.
-/

public section

noncomputable section

open Module

namespace TauCeti

open MooreFreeLoopSpace

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
  (R : Type*) [CommRing R] (hd : finrank ℝ E = d)
  (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ZMod 2)

namespace RankOneLocalSystem

/-- The **degree-zero Viterbo twist** `σ_c ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})` on the free loop
space of a manifold `M`, based at a free loop `γ`: the product of the torus sign of an additive map
`c : H₂(M; ℤ) → ℤ/2` with the orientation part of the twist. For `c` the pairing with the second
Stiefel–Whitney class of `M` it is the twist `η₀` of the Viterbo isomorphism with DG coefficients
for the cotangent bundle of `M`. -/
def viterboTwist (γ : MooreFreeLoopSpace M) : RankOneLocalSystem (MooreFreeLoopSpace M) γ R :=
  torusSign R c γ * viterboOrientationTwist R hd γ

variable {R}

theorem viterboTwist_def (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd c γ = torusSign R c γ * viterboOrientationTwist R hd γ :=
  (rfl)

/-- A loop of free loops acts on the Viterbo twist by the product of its actions on the torus sign
and on the orientation part. -/
theorem viterboTwist_ρ_apply (γ : MooreFreeLoopSpace M)
    (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (viterboTwist R hd c γ).ρ Λ = (torusSign R c γ).ρ Λ * (viterboOrientationTwist R hd γ).ρ Λ := by
  rw [viterboTwist_def, mul_ρ, MonoidHom.mul_apply]

/-! ### The two kinds of components -/

/-- **On the component of a loop preserving the orientation, the Viterbo twist is
`σ_c ⊗ ev₀^* o_M`.** -/
theorem viterboTwist_eq_torusSign_mul_pullback_of_orientationSign_eq_one
    {γ : MooreFreeLoopSpace M} (h : orientationSign hd γ = 1) :
    viterboTwist R hd c γ =
      torusSign R c γ *
        pullback (basepointMap M) (basepointMap_apply γ) (orientation R hd γ.basepoint) := by
  rw [viterboTwist_def, viterboOrientationTwist_eq_pullback_of_orientationSign_eq_one hd h]

/-- **On the component of a loop reversing the orientation, the Viterbo twist is the torus sign**
`σ_c`: there the two orientation factors cancel. -/
theorem viterboTwist_eq_torusSign_of_orientationSign_ne_one {γ : MooreFreeLoopSpace M}
    (h : orientationSign hd γ ≠ 1) : viterboTwist R hd c γ = torusSign R c γ := by
  rw [viterboTwist_def, viterboOrientationTwist_eq_one_of_orientationSign_ne_one hd h, mul_one]

/-- **The action on the Viterbo twist on the component of a loop preserving the orientation**: a
loop `Λ` of free loops acts by `(-1) ^ c(a)`, for the torus class `a` of `Λ`, times the orientation
character of the loop `ev₀ ∘ Λ` traced by the base points. -/
theorem viterboTwist_ρ_apply_of_orientationSign_eq_one {γ : MooreFreeLoopSpace M}
    (h : orientationSign hd γ = 1) (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (viterboTwist R hd c γ).ρ Λ =
      Units.map (Int.castRingHom R).toMonoidHom
        ((-1 : ℤˣ) ^ c (γ.torusClassHom (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ))) *
          orientationCharacter hd γ.basepoint (MooreLoopSpace.fundamentalGroupHom γ.basepoint
            (MooreLoopSpace.map (basepointMap M) (basepointMap_apply γ) Λ))) := by
  rw [viterboTwist_ρ_apply, torusSign_ρ_apply, viterboOrientationTwist_ρ_apply, map_mul]
  simp only [h, ↓reduceIte]

/-- **The action on the Viterbo twist on the component of a loop reversing the orientation**: a
loop `Λ` of free loops acts by `(-1) ^ c(a)` alone, for the torus class `a` of `Λ`. -/
theorem viterboTwist_ρ_apply_of_orientationSign_ne_one {γ : MooreFreeLoopSpace M}
    (h : orientationSign hd γ ≠ 1) (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (viterboTwist R hd c γ).ρ Λ =
      Units.map (Int.castRingHom R).toMonoidHom
        ((-1 : ℤˣ) ^
          c (γ.torusClassHom (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ)))) := by
  rw [viterboTwist_eq_torusSign_of_orientationSign_ne_one hd c h, torusSign_ρ_apply]

/-- For `c = 0` the Viterbo twist is its orientation part. -/
@[simp]
theorem viterboTwist_zero (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd 0 γ = viterboOrientationTwist R hd γ := by
  rw [viterboTwist_def, torusSign_zero, one_mul]

/-- **The Viterbo twist is trivial along the rotation of every loop.** Rotating a loop once around
itself sweeps out a torus that factors through the circle, so the torus sign is trivial along it
(`TauCeti.RankOneLocalSystem.torusSign_ρ_rotationLoop`), and so is the orientation part
(`TauCeti.RankOneLocalSystem.viterboOrientationTwist_ρ_rotationLoop`). -/
@[simp]
theorem viterboTwist_ρ_rotationLoop (γ : MooreFreeLoopSpace M) :
    (viterboTwist R hd c γ).ρ γ.rotationLoop = 1 := by
  rw [viterboTwist_ρ_apply, torusSign_ρ_rotationLoop, viterboOrientationTwist_ρ_rotationLoop,
    mul_one]

/-- **The Viterbo twist is its own inverse.** -/
@[simp]
theorem inv_viterboTwist (γ : MooreFreeLoopSpace M) :
    (viterboTwist R hd c γ)⁻¹ = viterboTwist R hd c γ := by
  rw [viterboTwist_def, mul_inv, inv_torusSign, viterboOrientationTwist_eq_freeLoopTwist,
    inv_freeLoopTwist]

/-- **Over a ring of characteristic two the Viterbo twist is trivial.** -/
theorem viterboTwist_eq_one_of_two_eq_zero (h2 : (2 : R) = 0) (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd c γ = 1 := by
  rw [viterboTwist_def, torusSign_eq_one_of_two_eq_zero c h2,
    viterboOrientationTwist_eq_freeLoopTwist, freeLoopTwist_eq_one_of_two_eq_zero h2, one_mul]

/-- **The Viterbo twist is defined over `ℤ`**: extending its coefficients along a ring
homomorphism `φ : R →+* R'` gives the Viterbo twist with coefficients in `R'`. Taking for `φ` the
map `ℤ →+* R`, the twist over any commutative ring is the extension of coefficients of the twist
over `ℤ`. -/
@[simp]
theorem mapRingHom_viterboTwist {R' : Type*} [CommRing R'] (φ : R →+* R')
    (γ : MooreFreeLoopSpace M) : mapRingHom φ (viterboTwist R hd c γ) = viterboTwist R' hd c γ := by
  rw [viterboTwist_def, viterboTwist_def, map_mul, mapRingHom_torusSign,
    mapRingHom_viterboOrientationTwist]

/-- **The tensor law of the Viterbo twist in the class**: replacing `c` by `c + c'` tensors the
twist with the torus sign of `c'`, `η₀(c + c') = η₀(c) ⊗ σ_{c'}`. -/
theorem viterboTwist_add
    (c' : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ZMod 2) (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd (c + c') γ = viterboTwist R hd c γ * torusSign R c' γ := by
  rw [viterboTwist_def, viterboTwist_def, torusSign_add, mul_right_comm]

/-- **Along the constant loops the Viterbo twist is the orientation local system**:
`i_M^* η₀ = o_M`, since the torus sign is trivial along the constant loops. -/
@[simp]
theorem pullback_constMap_viterboTwist (x : M) :
    pullback (constMap M) (constMap_apply x) (viterboTwist R hd c (const x)) =
      orientation R hd x := by
  rw [viterboTwist_def, map_mul, pullback_constMap_torusSign,
    pullback_constMap_viterboOrientationTwist, one_mul]

/-! ### Free loop maps and the transfer of local systems -/

/-- **The Viterbo twist is natural under free loop maps**: its pullback along the free loop map of
`f : P → M` is the torus sign of `c ∘ f_*`, where `f_*` is the push-forward on `H₂(-; ℤ)`, times
the twist of the orientation characters of `M` pulled back along `f`. -/
theorem pullback_map_viterboTwist {P : Type} [TopologicalSpace P] (f : C(P, M))
    {γ : MooreFreeLoopSpace P} {δ : MooreFreeLoopSpace M} (hf : map f γ = δ) :
    pullback (map f) hf (viterboTwist R hd c δ) =
      torusSign R (c.comp (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom.toAddMonoidHom) γ *
        freeLoopTwist R (fun p ↦ (orientationCharacter hd (f p)).comp (FundamentalGroup.map f p))
          γ := by
  rw [viterboTwist_def, map_mul, pullback_map_torusSign, pullback_map_viterboOrientationTwist]

/-- **Along the constant loops, the Viterbo twist pulled back along a free loop map is the
pulled-back orientation local system**: `i_P^* (𝓛f)^* η₀ = f^* o_M` for `f : P → M`, where
`i_P : P → 𝓛P` is the inclusion of the constant loops. For the projection of the cotangent bundle
of `M`, this is the twist that the transferred local systems carry on the constant loops. -/
theorem pullback_constMap_pullback_map_viterboTwist {P : Type*} [TopologicalSpace P]
    (f : C(P, M)) (x : P) :
    pullback (constMap P) (constMap_apply x)
        (pullback (map f) (map_const f x) (viterboTwist R hd c (const (f x)))) =
      pullback f rfl (orientation R hd (f x)) := by
  rw [pullback_constMap_pullback_map, pullback_constMap_viterboTwist]

open CategoryTheory

universe uM

/-- **The transfer `(𝓛f)^*(𝓕 ⊗ η₀)` along the constant loops**: for a map `f : P → M` and a DG
local system `𝓕` on `𝓛M`, the DG local system `𝓕 ⊗ η₀` pulled back along the free loop map of `f`
and then along the constant loops of `P` is `i_M^* 𝓕 ⊗ o_M` pulled back along `f`, naturally in
`𝓕`. For the projection `π` of the cotangent bundle of `M`, `(𝓛π)^*(𝓕 ⊗ η₀)` is the local system
on the free loops of the cotangent bundle that the Viterbo isomorphism with DG coefficients pairs
with `𝓕`, and `i_M^* 𝓕 ⊗ o_M` is the twisted local system of its zero-energy part. -/
def viterboTwistTensorPullbackMapConstMapIso {P : Type*} [TopologicalSpace P] (f : C(P, M))
    (x : P) :
    (viterboTwist R hd c (const (f x))).tensor.{uM} ⋙
        DGLocalSystem.pullback R (map f) (map_const f x) ⋙
          DGLocalSystem.pullback R (constMap P) (constMap_apply x) ≅
      DGLocalSystem.pullback R (constMap M) (constMap_apply (f x)) ⋙
        (orientation R hd (f x)).tensor ⋙ DGLocalSystem.pullback R f rfl :=
  tensorPullbackMapConstMapIso f x _ ≪≫ eqToIso (by rw [pullback_constMap_viterboTwist])

/-- The component of `viterboTwistTensorPullbackMapConstMapIso` at `𝓕`. -/
@[simp]
theorem viterboTwistTensorPullbackMapConstMapIso_hom_app {P : Type*} [TopologicalSpace P]
    (f : C(P, M)) (x : P) (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) (const (f x)) R) :
    (viterboTwistTensorPullbackMapConstMapIso hd c f x).hom.app 𝓕 =
      (tensorPullbackMapConstMapIso f x _).hom.app 𝓕 ≫
        eqToHom (by rw [pullback_constMap_viterboTwist]) := by
  rw [viterboTwistTensorPullbackMapConstMapIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app]

/-- The component of the inverse of `viterboTwistTensorPullbackMapConstMapIso` at `𝓕`. -/
@[simp]
theorem viterboTwistTensorPullbackMapConstMapIso_inv_app {P : Type*} [TopologicalSpace P]
    (f : C(P, M)) (x : P) (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) (const (f x)) R) :
    (viterboTwistTensorPullbackMapConstMapIso hd c f x).inv.app 𝓕 =
      eqToHom (by rw [pullback_constMap_viterboTwist]) ≫
        (tensorPullbackMapConstMapIso f x _).inv.app 𝓕 := by
  rw [viterboTwistTensorPullbackMapConstMapIso, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv,
    eqToHom_app]

end RankOneLocalSystem

namespace HomologicalOrientation

open RankOneLocalSystem

variable {R}

/-- **On an orientable manifold the Viterbo twist is the torus sign.** -/
theorem viterboTwist_eq_torusSign (o : HomologicalOrientation M E d) (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd c γ = torusSign R c γ := by
  rw [viterboTwist_def, o.viterboOrientationTwist_eq_one R hd γ, mul_one]

/-- **On an orientable manifold the Viterbo twist is trivial exactly when `c` vanishes on the
torus classes at `γ`, or `2 = 0` in `R`.** In particular it is trivial for `c = 0`, the case of an
orientable spin manifold. -/
theorem viterboTwist_eq_one_iff (o : HomologicalOrientation M E d) (γ : MooreFreeLoopSpace M) :
    viterboTwist R hd c γ = 1 ↔
      (∀ g, c (γ.torusClassHom (Additive.ofMul g)) = 0) ∨ (2 : R) = 0 := by
  rw [o.viterboTwist_eq_torusSign, torusSign_eq_one_iff]

end HomologicalOrientation

end TauCeti
