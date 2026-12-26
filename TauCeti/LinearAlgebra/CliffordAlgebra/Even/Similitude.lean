/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.BaseChange
public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Scaling
import TauCeti.LinearAlgebra.QuadraticForm.Isometry.OfSimilitude

/-!
# The isomorphism of even Clifford algebras of a similitude

Let `Q₁` and `Q₂` be quadratic forms on modules `M₁` and `M₂` over a commutative ring `R`. A
similitude from `Q₁` to `Q₂` with multiplier `c ∈ Rˣ` is a linear isomorphism `g : M₁ ≃ M₂` with
`Q₂(g v) = c Q₁(v)`. It need not induce a map between the Clifford algebras, but it induces an
isomorphism of the even Clifford algebras by

`v w ↦ c⁻¹ g(v) g(w)`,

since `c⁻¹ g(v) g(v) = c⁻¹ Q₂(g v) = Q₁(v)`. This is `CliffordAlgebra.evenEquivOfSimilitude`: the
composite of the isomorphism `C₀(Q₁) ≃ C₀(c Q₁)` (`TauCeti.CliffordAlgebra.evenEquivEvenSMul`) with
the isomorphism induced by `g`, an isometry from `c Q₁` to `Q₂`
(`QuadraticMap.IsometryEquiv.ofSimilitude`). In particular the similitudes of a quadratic form act
on its even Clifford algebra.

## Main definitions

* `CliffordAlgebra.evenEquivOfSimilitude`: the isomorphism `C₀(Q₁) ≃ C₀(Q₂)` attached to a
  similitude.

## Main results

* `CliffordAlgebra.evenEquivOfSimilitude_ι`: its value on a product of two vectors.
* `CliffordAlgebra.evenEquivOfSimilitude_one`: for an isometry it is
  `CliffordAlgebra.evenEquivOfIsometry`.
* `CliffordAlgebra.evenEquivOfSimilitude_trans`: compatibility with composition.
* `CliffordAlgebra.evenEquivOfSimilitude_symm`: its inverse is attached to the inverse similitude.
* `CliffordAlgebra.evenEquivOfSimilitude_eq_of_eq_smul` and
  `CliffordAlgebra.evenEquivOfSimilitude_eq_refl`: scalars act trivially.
* `TauCeti.evenBaseChange_evenEquivOfSimilitude`: compatibility with base change, up to scalars.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, for the action of similitudes on the even
  Clifford algebra.
-/

public section

namespace CliffordAlgebra

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
  {Q₃ : QuadraticForm R M₃}

/-- **The isomorphism of even Clifford algebras attached to a similitude** `g` with multiplier
`c`: it sends `v w` to `c⁻¹ g(v) g(w)`. -/
noncomputable def evenEquivOfSimilitude (g : M₁ ≃ₗ[R] M₂) (c : Rˣ)
    (h : ∀ v, Q₂ (g v) = c * Q₁ v) : even Q₁ ≃ₐ[R] even Q₂ :=
  (TauCeti.CliffordAlgebra.evenEquivEvenSMul Q₁ c).trans
    (evenEquivOfIsometry (.ofSimilitude g (c : R) h))

/-- The isomorphism attached to a similitude sends `v w` to `c⁻¹ g(v) g(w)`. -/
@[simp]
theorem evenEquivOfSimilitude_ι (g : M₁ ≃ₗ[R] M₂) (c : Rˣ) (h : ∀ v, Q₂ (g v) = c * Q₁ v)
    (v w : M₁) :
    evenEquivOfSimilitude g c h ((even.ι Q₁).bilin v w) =
      (↑c⁻¹ : R) • (even.ι Q₂).bilin (g v) (g w) := by
  rw [evenEquivOfSimilitude, AlgEquiv.trans_apply,
    TauCeti.CliffordAlgebra.evenEquivEvenSMul_ι, map_smul, evenEquivOfIsometry_ι,
    QuadraticMap.IsometryEquiv.ofSimilitude_apply, QuadraticMap.IsometryEquiv.ofSimilitude_apply]

/-- A similitude with multiplier `1` is an isometry, and its isomorphism of even Clifford algebras
is the one induced by functoriality. -/
@[simp]
theorem evenEquivOfSimilitude_one (e : Q₁.IsometryEquiv Q₂) :
    evenEquivOfSimilitude e.toLinearEquiv 1 (fun v ↦ by simp) = evenEquivOfIsometry e :=
  even.algEquiv_ext fun v w ↦ by
    rw [evenEquivOfSimilitude_ι, evenEquivOfIsometry_ι, inv_one, Units.val_one, one_smul,
      QuadraticMap.IsometryEquiv.coe_toLinearEquiv]

/-- The composite of the isomorphisms attached to two similitudes is the isomorphism attached to
their composite. -/
@[simp]
theorem evenEquivOfSimilitude_trans (g : M₁ ≃ₗ[R] M₂) (g' : M₂ ≃ₗ[R] M₃) (c c' : Rˣ)
    (h : ∀ v, Q₂ (g v) = c * Q₁ v) (h' : ∀ v, Q₃ (g' v) = c' * Q₂ v) :
    (evenEquivOfSimilitude g c h).trans (evenEquivOfSimilitude g' c' h') =
      evenEquivOfSimilitude (g.trans g') (c' * c)
        (fun v ↦ by rw [LinearEquiv.trans_apply, h', h, Units.val_mul, mul_assoc]) :=
  even.algEquiv_ext fun v w ↦ by
    simp [smul_smul, mul_comm]

/-- The inverse of the isomorphism attached to a similitude `g` with multiplier `c` is the
isomorphism attached to `g⁻¹`, with multiplier `c⁻¹`. -/
@[simp]
theorem evenEquivOfSimilitude_symm (g : M₁ ≃ₗ[R] M₂) (c : Rˣ) (h : ∀ v, Q₂ (g v) = c * Q₁ v) :
    (evenEquivOfSimilitude g c h).symm = evenEquivOfSimilitude g.symm c⁻¹
      (fun v ↦ by rw [Units.eq_inv_mul_iff_mul_eq, ← h, LinearEquiv.apply_symm_apply]) :=
  even.algEquiv_ext fun v w ↦ by
    rw [AlgEquiv.symm_apply_eq]
    simp [smul_smul]

/-- **Scalars act trivially on the even Clifford algebra**: a similitude `g'` which is `s` times a
similitude `g` gives the same isomorphism as `g`. -/
theorem evenEquivOfSimilitude_eq_of_eq_smul {g g' : M₁ ≃ₗ[R] M₂} {c c' s : Rˣ}
    (hg : ∀ v, g' v = (s : R) • g v) (hc : c' = s ^ 2 * c) (h : ∀ v, Q₂ (g v) = c * Q₁ v)
    (h' : ∀ v, Q₂ (g' v) = c' * Q₁ v) :
    evenEquivOfSimilitude g' c' h' = evenEquivOfSimilitude g c h :=
  even.algEquiv_ext fun v w ↦ by
    have hs : (↑c'⁻¹ : R) * (s * s) = ↑c⁻¹ := by
      rw [← Units.val_mul, ← Units.val_mul, hc]
      congr 1
      group
    simp only [evenEquivOfSimilitude_ι, hg, map_smul, LinearMap.smul_apply, smul_smul]
    rw [hs]

/-- The similitude `v ↦ s v`, with multiplier `s²`, acts trivially on the even Clifford algebra. -/
theorem evenEquivOfSimilitude_eq_refl {g : M₁ ≃ₗ[R] M₁} {c s : Rˣ} (hg : ∀ v, g v = (s : R) • v)
    (hc : c = s ^ 2) (h : ∀ v, Q₁ (g v) = c * Q₁ v) :
    evenEquivOfSimilitude g c h = AlgEquiv.refl := by
  rw [evenEquivOfSimilitude_eq_of_eq_smul (g := (QuadraticMap.IsometryEquiv.refl Q₁).toLinearEquiv)
    (c := 1) hg (by rw [hc, mul_one]) (fun v ↦ by simp) h, evenEquivOfSimilitude_one,
    evenEquivOfIsometry_refl]

end CliffordAlgebra

namespace TauCeti

open _root_.CliffordAlgebra

variable {R S M₁ M₂ N₁ N₂ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup N₁] [Module S N₁] [Module R N₁] [IsScalarTower R S N₁]
  [AddCommGroup N₂] [Module S N₂] [Module R N₂] [IsScalarTower R S N₂]
  {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
  {P₁ : QuadraticForm S N₁} {P₂ : QuadraticForm S N₂}

/-- **The isomorphism attached to a similitude is compatible with base change, up to scalars.** If
the similitude `G` over `R`, with multiplier `c`, becomes `s` times the similitude `g` over `S`,
with multiplier `d`, then the isomorphism of even Clifford algebras attached to `G` becomes the one
attached to `g`. -/
theorem evenBaseChange_evenEquivOfSimilitude {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂}
    (hf₁ : ∀ m, P₁ (f₁ m) = algebraMap R S (Q₁ m)) (hf₂ : ∀ m, P₂ (f₂ m) = algebraMap R S (Q₂ m))
    (G : M₁ ≃ₗ[R] M₂) (c : Rˣ) (hG : ∀ v, Q₂ (G v) = c * Q₁ v)
    (g : N₁ ≃ₗ[S] N₂) (d : Sˣ) (hg : ∀ v, P₂ (g v) = d * P₁ v) {s : Sˣ}
    (hs : Units.map (algebraMap R S : R →* S) c = s ^ 2 * d)
    (hGg : ∀ v, f₂ (G v) = (s : S) • g (f₁ v)) (x : even Q₁) :
    evenBaseChange f₂ hf₂ (evenEquivOfSimilitude G c hG x) =
      evenEquivOfSimilitude g d hg (evenBaseChange f₁ hf₁ x) := by
  have hs' : algebraMap R S ↑c⁻¹ * (s * s) = ↑d⁻¹ := by
    have h : Units.map (algebraMap R S : R →* S) c⁻¹ * (s * s) = d⁻¹ := by
      rw [map_inv, hs]
      group
    simpa using congrArg Units.val h
  have hcomm : (evenBaseChange f₂ hf₂).comp
        (evenEquivOfSimilitude G c hG : even Q₁ →ₐ[R] even Q₂) =
      ((evenEquivOfSimilitude g d hg : even P₁ →ₐ[S] even P₂).restrictScalars R).comp
        (evenBaseChange f₁ hf₁) := by
    refine even.algHom_ext _ (EvenHom.ext (LinearMap.ext₂ fun v w ↦ ?_))
    simp only [EvenHom.compr₂_bilin, LinearMap.compr₂_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.coe_restrictScalars',
      evenEquivOfSimilitude_ι, evenBaseChange_ι, map_smul, hGg, LinearMap.smul_apply, smul_smul]
    rw [← algebraMap_smul S, smul_smul, hs']
  exact DFunLike.congr_fun hcomm x

end TauCeti
