/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootDatum
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.RootDatum
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The root data of the split special orthogonal groups on the character lattice of a split torus

The character lattice of a split torus of rank `m` is `ULift (Fin m) →₀ ℤ`. The root datum of
`SO_{2m+1}` (`TauCeti.soOddRootDatum`) has the weight lattice `ULift (Fin m) → ℤ`, and that of
`SO_{2m}` (`TauCeti.DynkinType.typeDClassicalRootDatum`) has the weight lattice `Fin m → ℤ`. This
file transports both to `ULift (Fin m) →₀ ℤ`.

In both cases the coroot `α^∨` of a root `α` is given by `(α · α) ⟨x, α^∨⟩ = 2 (x · α)`, for the dot
product of coordinate vectors. The roots are the vectors of squared length `1` or `2` for
`SO_{2m+1}`, and those of squared length `2` for `SO_{2m}`.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `oddRootDatum` and `evenRootDatum`: the root data of `SO_{2m+1}` and of `SO_{2m}`.
* `exists_oddRootDatum_root_eq_iff` and `exists_evenRootDatum_root_eq_iff`: their roots.
* `dotProduct_self_mul_oddRootDatum_toLinearMap_coroot` and
  `dotProduct_self_mul_evenRootDatum_toLinearMap_coroot`: their coroots.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plates II and IV.
-/

public section

open Matrix TauCeti.DynkinType

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u

variable {m : ℕ}

/-- An integral vector of squared length `2` is `e_a - e_b`, `e_a + e_b` or `-(e_a + e_b)`, for
distinct `a` and `b`. -/
theorem exists_eq_single_sub_or_add_or_neg_add {x : ULift.{u} (Fin m) → ℤ} (hx : x ⬝ᵥ x = 2) :
    ∃ a b : Fin m, a ≠ b ∧ (x = Pi.single (ULift.up a) 1 - Pi.single (ULift.up b) 1 ∨
      x = Pi.single (ULift.up a) 1 + Pi.single (ULift.up b) 1 ∨
      x = -(Pi.single (ULift.up a) 1 + Pi.single (ULift.up b) 1)) := by
  have hy : (fun k ↦ x (ULift.up k)) ⬝ᵥ (fun k ↦ x (ULift.up k)) = 2 := by
    rw [← hx]
    exact Equiv.ulift.symm.sum_comp fun k ↦ x k * x k
  obtain ⟨a, b, hab, h⟩ :=
    TypeDRoot.exists_eq_single_sub_or_add_or_neg_add ⟨fun k ↦ x (ULift.up k), hy⟩
  have hs (k c : Fin m) : (Pi.single k 1 : Fin m → ℤ) c =
      (Pi.single (ULift.up k) 1 : ULift.{u} (Fin m) → ℤ) (ULift.up c) := by
    simp only [Pi.single_apply, ULift.up_inj]
  refine ⟨a, b, hab, h.imp ?_ (Or.imp ?_ ?_)⟩
  all_goals
    intro h
    funext ⟨c⟩
    have h' := congrFun h c
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, hs] at h' ⊢
    exact h'

/-! ### Odd rank -/

section Odd

variable (m)

/-- **The root datum of `SO_{2m+1}`** on the character lattice `ULift (Fin m) →₀ ℤ` of a split torus
of rank `m`. -/
noncomputable def oddRootDatum :
    RootDatum (GLSymplecticFin.RootSubgroupIndex m) (ULift.{u} (Fin m) →₀ ℤ)
      (ULift.{u} (Fin m) →₀ ℤ) :=
  (soOddRootDatum.{u} m).map (Equiv.refl _) (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm
    (LinearEquiv.refl ℤ _)

variable {m}

/-- The coordinates of a root of `oddRootDatum` are those of the root of `soOddRootDatum`. -/
@[simp]
theorem coe_oddRootDatum_root (i : GLSymplecticFin.RootSubgroupIndex m) :
    ⇑((oddRootDatum.{u} m).root i) = (Symplectic.diagonalRootDatum.{u} m).coroot i := by
  rw [← soOddRootDatum_root]
  rfl

/-- The coroots of `oddRootDatum` are those of `soOddRootDatum`. -/
@[simp]
theorem oddRootDatum_coroot (i : GLSymplecticFin.RootSubgroupIndex m) :
    (oddRootDatum.{u} m).coroot i = (Symplectic.diagonalRootDatum.{u} m).root i := by
  rw [← soOddRootDatum_coroot]
  rfl

/-- The pairing of `oddRootDatum` is the split-torus dot pairing. -/
theorem oddRootDatum_toLinearMap_apply (x y : ULift.{u} (Fin m) →₀ ℤ) :
    (oddRootDatum.{u} m).toLinearMap x y = SplitTorus.dotPairing y ⇑x := by
  rw [← soOddRootDatum_toLinearMap_apply]
  rfl

/-- **The coroots of `SO_{2m+1}`**: `(α · α) ⟨x, α^∨⟩ = 2 (x · α)`. -/
theorem dotProduct_self_mul_oddRootDatum_toLinearMap_coroot
    (i : GLSymplecticFin.RootSubgroupIndex m) (x : ULift.{u} (Fin m) →₀ ℤ) :
    (⇑((oddRootDatum.{u} m).root i) ⬝ᵥ ⇑((oddRootDatum.{u} m).root i)) *
        (oddRootDatum.{u} m).toLinearMap x ((oddRootDatum.{u} m).coroot i) =
      2 * (⇑x ⬝ᵥ ⇑((oddRootDatum.{u} m).root i)) := by
  rw [oddRootDatum_toLinearMap_apply, coe_oddRootDatum_root, oddRootDatum_coroot]
  cases i with
  | positiveLong i => simp
  | negativeLong i => simp
  | difference i j hij => simp [hij, hij.symm]
  | positiveSum i j hij => simp [hij.ne, hij.ne']
  | negativeSum i j hij => simp [hij.ne, hij.ne']

/-- **The roots of `SO_{2m+1}`** are the integral vectors of squared length `1` or `2`. -/
theorem exists_oddRootDatum_root_eq_iff {x : ULift.{u} (Fin m) → ℤ} :
    (∃ i, ⇑((oddRootDatum.{u} m).root i) = x) ↔ x ⬝ᵥ x = 2 ∨ x ⬝ᵥ x = 1 := by
  simp only [coe_oddRootDatum_root]
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | positiveLong i => simp
    | negativeLong i => simp
    | difference i j hij => simp [hij, hij.symm]
    | positiveSum i j hij => simp [hij.ne, hij.ne']
    | negativeSum i j hij => simp [hij.ne, hij.ne']
  · rintro (hx | hx)
    · obtain ⟨a, b, hab, rfl | rfl | rfl⟩ := exists_eq_single_sub_or_add_or_neg_add hx
      · exact ⟨.difference a b hab, by simp⟩
      · rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨.positiveSum a b h, by simp⟩
        · exact ⟨.positiveSum b a h, by simp [add_comm]⟩
      · rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨.negativeSum a b h, by simp⟩
        · exact ⟨.negativeSum b a h, by simp [add_comm]⟩
    · obtain ⟨⟨a⟩, rfl | rfl⟩ := mem_signedCoordinateVectors.mp
        (mem_signedCoordinateVectors_iff_dotProduct_self_eq_one.mpr hx)
      · exact ⟨.positiveLong a, by simp⟩
      · exact ⟨.negativeLong a, by simp⟩

end Odd

/-! ### Even rank -/

section Even

variable (m)

/-- **The root datum of `SO_{2m}`** on the character lattice `ULift (Fin m) →₀ ℤ` of a split torus
of rank `m`. -/
noncomputable def evenRootDatum : RootDatum (TypeDRoot m) (ULift.{u} (Fin m) →₀ ℤ) (Fin m → ℤ) :=
  (typeDClassicalRootDatum m).map (Equiv.refl _)
    ((LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm)
    (LinearEquiv.refl ℤ _)

variable {m}

/-- The coordinates of the root `x` of `evenRootDatum` are those of the vector `x`. -/
@[simp]
theorem evenRootDatum_root_apply (x : TypeDRoot m) (k : ULift.{u} (Fin m)) :
    (evenRootDatum.{u} m).root x k = x.val k.down := by
  rw [← typeDClassicalRootDatum_root]
  rfl

/-- The coroot of the root `x` of `evenRootDatum` is the vector `x`. -/
@[simp]
theorem evenRootDatum_coroot (x : TypeDRoot m) : (evenRootDatum.{u} m).coroot x = x.val := by
  rw [← typeDClassicalRootDatum_coroot]
  rfl

/-- The pairing of `evenRootDatum` is the dot product. -/
@[simp]
theorem evenRootDatum_toLinearMap_apply (x : ULift.{u} (Fin m) →₀ ℤ) (y : Fin m → ℤ) :
    (evenRootDatum.{u} m).toLinearMap x y = (fun k ↦ x (ULift.up k)) ⬝ᵥ y := by
  rw [← typeDClassicalRootDatum_toLinearMap_apply]
  rfl

/-- The dot product of a vector with a root of `evenRootDatum`. -/
private theorem dotProduct_evenRootDatum_root (y : ULift.{u} (Fin m) → ℤ) (x : TypeDRoot m) :
    y ⬝ᵥ ⇑((evenRootDatum.{u} m).root x) = (fun k ↦ y (ULift.up k)) ⬝ᵥ x.val := by
  simp only [dotProduct, evenRootDatum_root_apply]
  exact (Equiv.ulift.symm.sum_comp fun k : ULift.{u} (Fin m) ↦ y k * x.val k.down).symm

/-- The roots of `evenRootDatum` have squared length `2`. -/
@[simp]
theorem evenRootDatum_root_dotProduct_self (x : TypeDRoot m) :
    ⇑((evenRootDatum.{u} m).root x) ⬝ᵥ ⇑((evenRootDatum.{u} m).root x) = 2 := by
  rw [dotProduct_evenRootDatum_root]
  simpa only [evenRootDatum_root_apply] using x.property

/-- **The coroots of `SO_{2m}`**: `(α · α) ⟨x, α^∨⟩ = 2 (x · α)`. -/
theorem dotProduct_self_mul_evenRootDatum_toLinearMap_coroot (i : TypeDRoot m)
    (x : ULift.{u} (Fin m) →₀ ℤ) :
    (⇑((evenRootDatum.{u} m).root i) ⬝ᵥ ⇑((evenRootDatum.{u} m).root i)) *
        (evenRootDatum.{u} m).toLinearMap x ((evenRootDatum.{u} m).coroot i) =
      2 * (⇑x ⬝ᵥ ⇑((evenRootDatum.{u} m).root i)) := by
  rw [evenRootDatum_root_dotProduct_self, evenRootDatum_toLinearMap_apply, evenRootDatum_coroot,
    dotProduct_evenRootDatum_root]

/-- **The roots of `SO_{2m}`** are the integral vectors of squared length `2`. -/
theorem exists_evenRootDatum_root_eq_iff {x : ULift.{u} (Fin m) → ℤ} :
    (∃ i, ⇑((evenRootDatum.{u} m).root i) = x) ↔ x ⬝ᵥ x = 2 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact evenRootDatum_root_dotProduct_self i
  · intro hx
    refine ⟨⟨fun k ↦ x (ULift.up k), ?_⟩, funext fun k ↦ evenRootDatum_root_apply _ k⟩
    rw [← hx]
    exact Equiv.ulift.symm.sum_comp fun k ↦ x k * x k

end Even

end TauCeti.AntidiagonalSpecialOrthogonal
