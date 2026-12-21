/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero

/-!
# The homology of a retract of a complex

Let `(M, d)` and `(N, e)` be modules with square-zero endomorphisms, and let `i : N → M` and
`r : M → N` be chain maps with `r ∘ i = 1`, so that `(N, e)` is a retract of `(M, d)`, such as a
direct summand of a complex preserved by the differential. Then the map induced by `i` on homology
is injective, with left inverse the map induced by `r`
(`LinearMap.homologyMap_homologyMap_of_comp_eq_id`,
`LinearMap.homologyMap_injective_of_comp_eq_id`), and its image is the image of the map induced
by the idempotent chain map `i ∘ r` (`LinearMap.range_homologyMap_eq_range_homologyMap_comp`). So
the homology of the retract is identified with that image, the summand of the homology of `(M, d)`
cut out by the idempotent `i ∘ r` (`LinearMap.homologyEquivRange`). These are the statements of
`TauCeti.Algebra.Homology.ModuleCat.IdempotentRetract` for complexes of modules, here for the
homology `LinearMap.homology` of a square-zero endomorphism, which is not graded.
-/

public section

namespace LinearMap

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N} {hd : d ∘ₗ d = 0} {he : e ∘ₗ e = 0} {i : N →ₗ[S] M}
  {r : M →ₗ[S] N} {hi : i ∘ₗ e = d ∘ₗ i}

/-- If `r ∘ i = 1` for chain maps `i` and `r`, then the map induced by `r` on homology is a left
inverse of the map induced by `i`. -/
theorem homologyMap_homologyMap_of_comp_eq_id (hr : r ∘ₗ d = e ∘ₗ r)
    (hri : r ∘ₗ i = LinearMap.id) (c : e.homology he) :
    homologyMap r hd he hr (homologyMap i he hd hi c) = c := by
  rw [homologyMap_homologyMap_of_comp_eq
    (hk := (LinearMap.id_comp _).trans (LinearMap.comp_id _).symm) hri, homologyMap_id,
    LinearMap.id_apply]

/-- **A chain map with a chain retraction is injective on homology**: if `r ∘ i = 1` for chain
maps `i` and `r`, the map induced by `r` is a left inverse of the map induced by `i`. -/
theorem homologyMap_injective_of_comp_eq_id (hr : r ∘ₗ d = e ∘ₗ r)
    (hri : r ∘ₗ i = LinearMap.id) :
    Function.Injective (homologyMap i he hd hi) :=
  Function.LeftInverse.injective (homologyMap_homologyMap_of_comp_eq_id hr hri)

/-- **The image on homology of a chain map with a chain retraction**: if `r ∘ i = 1` for chain
maps `i` and `r`, the map induced by `i` has the image of the map induced by the idempotent chain
map `i ∘ r`. -/
theorem range_homologyMap_eq_range_homologyMap_comp (he : e ∘ₗ e = 0) (hd : d ∘ₗ d = 0)
    (hi : i ∘ₗ e = d ∘ₗ i) (hr : r ∘ₗ d = e ∘ₗ r) (hri : r ∘ₗ i = LinearMap.id) :
    range (homologyMap i he hd hi) =
      range (homologyMap (i ∘ₗ r) hd hd
        (by rw [comp_assoc, hr, ← comp_assoc, hi, comp_assoc])) := by
  rw [homologyMap_comp i r hd he hd hr hi, range_comp_of_range_eq_top]
  exact range_eq_top.mpr fun c => ⟨_, homologyMap_homologyMap_of_comp_eq_id (hi := hi) hr hri c⟩

/-- **The homology of a retract of a complex**: if `r ∘ i = 1` for chain maps `i` and `r`, the map
induced by `i` identifies the homology of `(N, e)` with the image of the map induced by the
idempotent chain map `i ∘ r` (`LinearMap.coe_homologyEquivRange_apply`). -/
noncomputable def homologyEquivRange (he : e ∘ₗ e = 0) (hd : d ∘ₗ d = 0) (hi : i ∘ₗ e = d ∘ₗ i)
    (hr : r ∘ₗ d = e ∘ₗ r) (hri : r ∘ₗ i = LinearMap.id) :
    e.homology he ≃ₗ[S] range (homologyMap (i ∘ₗ r) hd hd
      (by rw [comp_assoc, hr, ← comp_assoc, hi, comp_assoc])) :=
  (LinearEquiv.ofInjective _ (homologyMap_injective_of_comp_eq_id (hi := hi) hr hri)).trans
    (LinearEquiv.ofEq _ _ (range_homologyMap_eq_range_homologyMap_comp he hd hi hr hri))

/-- The identification of the homology of a retract with the image of `i ∘ r` is the map induced
by `i`. -/
@[simp]
theorem coe_homologyEquivRange_apply (he : e ∘ₗ e = 0) (hd : d ∘ₗ d = 0) (hi : i ∘ₗ e = d ∘ₗ i)
    (hr : r ∘ₗ d = e ∘ₗ r) (hri : r ∘ₗ i = LinearMap.id) (c : e.homology he) :
    (homologyEquivRange he hd hi hr hri c : d.homology hd) =
      homologyMap i he hd hi c :=
  (rfl)

end LinearMap
