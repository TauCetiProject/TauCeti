/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Scaling

/-!
# The automorphism of the even Clifford algebra of a similitude

Let `Q` be a quadratic form on a module `M` over a commutative ring `R`. A similitude of `Q` with
multiplier `c ∈ Rˣ` is a linear automorphism `g` of `M` with `Q(g v) = c Q(v)`. It need not act on
the Clifford algebra of `Q`, but it acts on the even Clifford algebra by

`v w ↦ c⁻¹ g(v) g(w)`,

since `c⁻¹ g(v) g(v) = c⁻¹ Q(g v) = Q(v)`. This is `CliffordAlgebra.evenEquivOfSimilitude`: the
composite of the isomorphism `C₀(Q) ≃ C₀(c Q)` (`TauCeti.CliffordAlgebra.evenEquivEvenSMul`) with
the isomorphism induced by `g`, an isometry from `c Q` to `Q`.

## Main definitions

* `CliffordAlgebra.evenEquivOfSimilitude`: the automorphism of `C₀(Q)` attached to a similitude.

## Main results

* `CliffordAlgebra.evenEquivOfSimilitude_ι`: its value on a product of two vectors.
* `CliffordAlgebra.evenEquivOfSimilitude_one`: for an isometry it is
  `CliffordAlgebra.evenEquivOfIsometry`.
* `CliffordAlgebra.evenEquivOfSimilitude_trans`: compatibility with composition.
* `CliffordAlgebra.evenEquivOfSimilitude_eq_of_eq_smul` and
  `CliffordAlgebra.evenEquivOfSimilitude_eq_refl`: scalars act trivially.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, for the action of similitudes on the even
  Clifford algebra.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- A similitude of `Q` with multiplier `c` is an isometry from `c Q` to `Q`. -/
private def similitudeIsometryEquiv (g : M ≃ₗ[R] M) (c : Rˣ) (h : ∀ v, Q (g v) = c * Q v) :
    ((c : R) • Q).IsometryEquiv Q :=
  { g with map_app' := h }

/-- **The automorphism of the even Clifford algebra attached to a similitude** `g` with multiplier
`c`: it sends `v w` to `c⁻¹ g(v) g(w)`. -/
noncomputable def evenEquivOfSimilitude (g : M ≃ₗ[R] M) (c : Rˣ) (h : ∀ v, Q (g v) = c * Q v) :
    even Q ≃ₐ[R] even Q :=
  (TauCeti.CliffordAlgebra.evenEquivEvenSMul Q c).trans
    (evenEquivOfIsometry (similitudeIsometryEquiv g c h))

/-- The automorphism attached to a similitude sends `v w` to `c⁻¹ g(v) g(w)`. -/
@[simp]
theorem evenEquivOfSimilitude_ι (g : M ≃ₗ[R] M) (c : Rˣ) (h : ∀ v, Q (g v) = c * Q v) (v w : M) :
    evenEquivOfSimilitude g c h ((even.ι Q).bilin v w) =
      (↑c⁻¹ : R) • (even.ι Q).bilin (g v) (g w) := by
  rw [evenEquivOfSimilitude, AlgEquiv.trans_apply,
    TauCeti.CliffordAlgebra.evenEquivEvenSMul_ι, map_smul, evenEquivOfIsometry_ι]
  rfl

/-- Two automorphisms of the even Clifford algebra which agree on products of two vectors are
equal. -/
private theorem evenEquiv_ext {e e' : even Q ≃ₐ[R] even Q}
    (h : ∀ v w, e ((even.ι Q).bilin v w) = e' ((even.ι Q).bilin v w)) : e = e' := by
  have h' : (e : even Q →ₐ[R] even Q) = e' :=
    even.algHom_ext Q (EvenHom.ext (LinearMap.ext₂ fun v w ↦ h v w))
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun h' x

/-- A similitude with multiplier `1` is an isometry, and its automorphism of the even Clifford
algebra is the one induced by functoriality. -/
theorem evenEquivOfSimilitude_one (e : Q.IsometryEquiv Q) :
    evenEquivOfSimilitude e.toLinearEquiv 1 (fun v ↦ by simp) = evenEquivOfIsometry e :=
  evenEquiv_ext fun v w ↦ by
    rw [evenEquivOfSimilitude_ι, evenEquivOfIsometry_ι, inv_one, Units.val_one, one_smul]
    rfl

/-- The automorphism attached to a composite of similitudes is the composite of the
automorphisms. -/
theorem evenEquivOfSimilitude_trans (g g' : M ≃ₗ[R] M) (c c' : Rˣ) (h : ∀ v, Q (g v) = c * Q v)
    (h' : ∀ v, Q (g' v) = c' * Q v) :
    (evenEquivOfSimilitude g c h).trans (evenEquivOfSimilitude g' c' h') =
      evenEquivOfSimilitude (g.trans g') (c' * c)
        (fun v ↦ by rw [LinearEquiv.trans_apply, h', h, Units.val_mul, mul_assoc]) :=
  evenEquiv_ext fun v w ↦ by
    rw [AlgEquiv.trans_apply, evenEquivOfSimilitude_ι, map_smul, evenEquivOfSimilitude_ι,
      evenEquivOfSimilitude_ι, smul_smul, mul_inv, Units.val_mul, mul_comm (↑c⁻¹ : R)]
    simp only [LinearEquiv.trans_apply]

/-- **Scalars act trivially on the even Clifford algebra**: a similitude `g'` which is `s` times a
similitude `g` gives the same automorphism as `g`. -/
theorem evenEquivOfSimilitude_eq_of_eq_smul {g g' : M ≃ₗ[R] M} {c c' s : Rˣ}
    (hg : ∀ v, g' v = (s : R) • g v) (hc : c' = s ^ 2 * c) (h : ∀ v, Q (g v) = c * Q v)
    (h' : ∀ v, Q (g' v) = c' * Q v) :
    evenEquivOfSimilitude g' c' h' = evenEquivOfSimilitude g c h :=
  evenEquiv_ext fun v w ↦ by
    have hs : (↑c'⁻¹ : R) * (s * s) = ↑c⁻¹ := by
      rw [← Units.val_mul, ← Units.val_mul, hc]
      congr 1
      group
    simp only [evenEquivOfSimilitude_ι, hg, map_smul, LinearMap.smul_apply, smul_smul]
    rw [hs]

/-- The similitude `v ↦ s v`, with multiplier `s²`, acts trivially on the even Clifford algebra. -/
theorem evenEquivOfSimilitude_eq_refl {g : M ≃ₗ[R] M} {c s : Rˣ} (hg : ∀ v, g v = (s : R) • v)
    (hc : c = s ^ 2) (h : ∀ v, Q (g v) = c * Q v) :
    evenEquivOfSimilitude g c h = AlgEquiv.refl :=
  evenEquiv_ext fun v w ↦ by
    have hs : (↑c⁻¹ : R) * (s * s) = 1 := by
      rw [← Units.val_mul, ← Units.val_mul, hc, pow_two, inv_mul_cancel, Units.val_one]
    simp only [evenEquivOfSimilitude_ι, hg, map_smul, LinearMap.smul_apply, smul_smul]
    rw [hs, one_smul, AlgEquiv.coe_refl, id_eq]

end CliffordAlgebra
