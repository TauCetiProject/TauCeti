/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Twisted
import Mathlib.FieldTheory.Galois.Basic

/-!
# Points of the torsor of a crossed cocycle

Let `L/k` be a finite Galois extension with group `Γ`, let `M` be an abelian group with an integral
representation of `Γ`, and let `c` be a crossed cocycle of `Γ` with values in
`T(L) = (Multiplicative M →* Lˣ)`. The twisted invariants `B` of `c` are the coordinate algebra of a
right `T`-torsor over `k` (`TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Twisted.Torsor`).

This file finds the points of the torsor. The points over `L` correspond to `T(L)`, and `σ ∈ Γ`
sends the point of `t` to the point of `c_σ σ(t) = t · (t⁻¹ c_σ σ(t))`. So a point `s` of the torsor
gives back the cocycle by `σ(s) = s · c'_σ`, where `c'` is the gauge transform of `c` by `t⁻¹`. The
torsor has a point over `k` if and only if `c` is a coboundary.

## Main declarations

* `TauCeti.GaloisDescent.twistedInvariantsPointsEquiv`: the points of the torsor over `L`.
* `TauCeti.GaloisDescent.algEquiv_comp_twistedInvariantsPointsEquiv`: the action of `Γ` on them.
* `TauCeti.GaloisDescent.nonempty_algHom_groupAlgebraTwistedInvariants_iff`: the torsor has a point
  over `k` if and only if `c` is a gauge transform of the unit cocycle.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.2 and III.1.
-/

public section

namespace TauCeti.GaloisDescent

section Gauge

variable {Γ H : Type*} [Monoid Γ] [Group H] {α : Γ →* MulAut H}

private theorem mul_inv_smul_apply (c : CrossedCocycle α) (h : H) (γ : Γ) :
    h * (h⁻¹ • c) γ = c γ * α γ h := by
  simp [CrossedCocycle.smul_apply, mul_assoc]

private theorem apply_eq_smul_one_apply_iff (c : CrossedCocycle α) (h : H) (γ : Γ) :
    c γ = (h • (1 : CrossedCocycle α)) γ ↔ c γ * α γ h = h := by
  rw [CrossedCocycle.smul_apply, CrossedCocycle.one_apply, mul_one, eq_mul_inv_iff_mul_eq]

end Gauge

variable {k L M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
  [FiniteDimensional k L] [IsGalois k L] {rho : Representation ℤ (L ≃ₐ[k] L) M}
  (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)

/-- **The points over `L` of the torsor of a crossed cocycle.** The character `t` gives the
evaluation at `t`. -/
noncomputable def twistedInvariantsPointsEquiv :
    (Multiplicative M →* Lˣ) ≃ (groupAlgebraTwistedInvariants c →ₐ[k] L) :=
  MonoidHom.toHomUnitsMulEquiv.symm.toEquiv.trans <|
    (MonoidAlgebra.lift L L (Multiplicative M)).trans <|
      ((groupAlgebraTwistedInvariantsBaseChangeEquiv c).symm.arrowCongr AlgEquiv.refl).trans
        (AlgHom.liftEquiv k L (groupAlgebraTwistedInvariants c) L).symm

/-- The point of `t` is the evaluation at `t`. -/
theorem twistedInvariantsPointsEquiv_apply (t : Multiplicative M →* Lˣ)
    (x : groupAlgebraTwistedInvariants c) :
    twistedInvariantsPointsEquiv c t x =
      MonoidAlgebra.lift L L (Multiplicative M) ((Units.coeHom L).comp t) x.val := by
  have h : (MonoidHom.toHomUnitsMulEquiv.symm t : Multiplicative M →* L) =
      (Units.coeHom L).comp t := MonoidHom.ext fun _ ↦ by simp
  simp [twistedInvariantsPointsEquiv, h]

/-- **The Galois action on the points.** The automorphism `σ` sends the point of `t` to the point of
`c_σ σ(t)`. -/
theorem algEquiv_comp_twistedInvariantsPointsEquiv (σ : L ≃ₐ[k] L) (t : Multiplicative M →* Lˣ) :
    σ.toAlgHom.comp (twistedInvariantsPointsEquiv c t) =
      twistedInvariantsPointsEquiv c (c σ * rho.diagonalizablePointsAction σ t) := by
  ext x
  have hx := (mem_groupAlgebraTwistedInvariants_iff c x.val).1 x.property σ
  simp only [AlgHom.comp_apply, twistedInvariantsPointsEquiv_apply]
  exact (lift_groupAlgebraTwistedAction c σ t x.val).symm.trans (by rw [hx])

/-- **The cocycle of a point.** The automorphism `σ` moves the point of `t` by the value at `σ` of
the gauge transform of `c` by `t⁻¹`. -/
theorem algEquiv_comp_twistedInvariantsPointsEquiv_eq_mul_smul (σ : L ≃ₐ[k] L)
    (t : Multiplicative M →* Lˣ) :
    σ.toAlgHom.comp (twistedInvariantsPointsEquiv c t) =
      twistedInvariantsPointsEquiv c (t * (t⁻¹ • c) σ) := by
  rw [algEquiv_comp_twistedInvariantsPointsEquiv]
  exact congrArg _ (mul_inv_smul_apply c t σ).symm

/-- The Galois group fixes the point of `t` if and only if `c` is the gauge transform by `t` of the
unit cocycle. -/
theorem forall_algEquiv_comp_twistedInvariantsPointsEquiv_eq_iff (t : Multiplicative M →* Lˣ) :
    (∀ σ : L ≃ₐ[k] L, σ.toAlgHom.comp (twistedInvariantsPointsEquiv c t) =
      twistedInvariantsPointsEquiv c t) ↔ c = t • 1 := by
  rw [CrossedCocycle.ext_iff]
  refine forall_congr' fun σ ↦ ?_
  rw [algEquiv_comp_twistedInvariantsPointsEquiv, EmbeddingLike.apply_eq_iff_eq]
  exact (apply_eq_smul_one_apply_iff c t σ).symm

/-- **The torsor of a crossed cocycle is trivial if and only if the cocycle is a coboundary.** The
twisted invariants of `c` have a point over `k` if and only if `c` is a gauge transform of the unit
cocycle. -/
theorem nonempty_algHom_groupAlgebraTwistedInvariants_iff :
    Nonempty (groupAlgebraTwistedInvariants c →ₐ[k] k) ↔
      ∃ t : Multiplicative M →* Lˣ, c = t • 1 := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · refine ⟨(twistedInvariantsPointsEquiv c).symm ((Algebra.ofId k L).comp f),
      (forall_algEquiv_comp_twistedInvariantsPointsEquiv_eq_iff c _).1 fun σ ↦ ?_⟩
    rw [Equiv.apply_symm_apply]
    ext x
    simp [Algebra.ofId_apply]
  · have hfix := (forall_algEquiv_comp_twistedInvariantsPointsEquiv_eq_iff c t).2 ht
    have hbot (x : groupAlgebraTwistedInvariants c) :
        twistedInvariantsPointsEquiv c t x ∈ (⊥ : Subalgebra k L) :=
      Algebra.mem_bot.2 <| IntermediateField.mem_bot.1 <|
        (IsGalois.mem_bot_iff_fixed _).2 fun σ ↦ DFunLike.congr_fun (hfix σ) x
    exact ⟨(Algebra.botEquiv k L).toAlgHom.comp
      ((twistedInvariantsPointsEquiv c t).codRestrict ⊥ hbot)⟩

end TauCeti.GaloisDescent
