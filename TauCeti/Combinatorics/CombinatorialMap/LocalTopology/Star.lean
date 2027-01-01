/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocalTopology.Ball
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Balls of rooted stars

The star with a positive number of pendant edges has a rotation cycling the darts at its
center and fixing each dart at a leaf. When rooted at its center, this map is its own ball of
radius one. Varying the number of edges gives infinitely many such rooted maps.
-/

open Equiv Set

public section

namespace TauCeti.CombinatorialMap

/-- The star with `n + 1` edges. The left darts form the center vertex and each right dart
is at its own leaf. -/
def star (n : ℕ) : CombinatorialMap (Fin (n + 1) ⊕ Fin (n + 1)) where
  σ := (finRotate (n + 1)).sumCongr 1
  α := Equiv.sumComm _ _
  α_involutive := by rintro (i | i) <;> rfl
  α_free := by rintro (i | i) <;> simp

/-- The rotation of the star cycles the center darts and fixes the leaf darts. -/
@[simp]
theorem star_σ {n : ℕ} : (star n).σ = (finRotate (n + 1)).sumCongr 1 := (rfl)

/-- Each edge of a star joins a left dart and the corresponding right dart. -/
@[simp]
theorem star_α {n : ℕ} : (star n).α = Equiv.sumComm _ _ := (rfl)

/-- Every left dart of a star is at the center. -/
theorem vertexOf_star_inl {n : ℕ} {i : Fin (n + 1)} :
    (star n).vertexOf (.inl 0) = (star n).vertexOf (.inl i) :=
  Fin.apply_eq_apply_of_forall_apply_finRotate_eq (x := fun j ↦ (star n).vertexOf (.inl j))
    (fun j ↦ by simpa only [star_σ, Equiv.sumCongr_apply, Sum.map_inl] using
      (star n).vertexOf_σ (.inl j)) 0 i

/-- The radius-one ball of the star at its center retains every dart. -/
@[simp]
theorem ballDarts_star {n : ℕ} :
    (star n).ballDarts (.inl 0) 1 = univ := by
  have hleft (i : Fin (n + 1)) : Sum.inl i ∈ (star n).ballDarts (.inl 0) 1 := by
    have hz := (rootDist_eq_zero_iff (M := star n)).2 (vertexOf_star_inl (i := i))
    exact mem_ballDarts_iff_rootDist_lt.2 (Or.inl (by simp [hz]))
  apply eq_univ_of_forall
  rintro (i | i)
  · exact hleft i
  · have h := (α_mem_ballDarts_iff (M := star n)).2 (hleft i)
    simpa using h

/-- The star is connected, since every dart lies in the radius-one ball about its center. -/
theorem isConnected_star {n : ℕ} : (star n).IsConnected := by
  have h := (star n).isSubmapOn_univ
  rw [← ballDarts_star (n := n)] at h
  exact h.isConnected_of_ballDarts (by decide)

end TauCeti.CombinatorialMap

namespace TauCeti.RootedMap

open CombinatorialMap (RootedClass isConnected_transport_iff ballDarts_transport)

/-- The rooted star with `n + 1` edges, with its center as the root vertex. -/
def star (n : ℕ) : RootedMap :=
  .ofClass (n := n) (RootedClass.mk (rootDart n)
    ⟨(CombinatorialMap.star n).transport (finSumFinEquiv.trans (finCongr (by omega))),
      (isConnected_transport_iff _ _).2 CombinatorialMap.isConnected_star⟩)

/-- The rooted star is the rooted class obtained by enumerating the center darts first. -/
theorem star_def {n : ℕ} : star n =
    .ofClass (n := n) (RootedClass.mk (rootDart n)
      ⟨(CombinatorialMap.star n).transport (finSumFinEquiv.trans (finCongr (by omega))),
        (isConnected_transport_iff _ _).2 CombinatorialMap.isConnected_star⟩) := (rfl)

/-- The radius-one ball of a finite star rooted at its center is the whole star. -/
@[simp]
theorem ball_one_star {n : ℕ} : RootedMap.ball 1 (star n) = star n := by
  rw [star_def, RootedMap.ball_ofClass_mk_eq_self_iff, ballDarts_transport]
  have hroot :
      (finSumFinEquiv.trans (finCongr (by omega :
        (n + 1) + (n + 1) = 2 * (n + 1)))).symm (rootDart n) = Sum.inl 0 := by
    apply (Equiv.symm_apply_eq _).2
    apply Fin.ext
    simp [rootDart]
  rw [hroot, CombinatorialMap.ballDarts_star, preimage_univ]

/-- The rooted stars have distinct numbers of edges. -/
theorem star_injective : Function.Injective star := by
  intro m n h
  rw [star_def (n := m), star_def (n := n)] at h
  exact RootedMap.ofClass.inj h |>.1

end TauCeti.RootedMap
