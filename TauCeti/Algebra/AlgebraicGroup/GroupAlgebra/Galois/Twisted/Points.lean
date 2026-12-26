/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Twisted.Torsor
public import TauCeti.Algebra.GroupAction.AlgHom
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.Algebra.Subalgebra.CodRestrictBase
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic

/-!
# Points of the torsor of a crossed cocycle

Let `L/k` be a finite Galois extension with group `Γ`, let `M` be an abelian group with an integral
representation of `Γ`, and let `c` be a crossed cocycle of `Γ` with values in
`T(L) = (Multiplicative M →* Lˣ)`. The twisted invariants `B` of `c` are the coordinate algebra of a
right `T`-torsor over `k` (`TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Twisted.Torsor`).

This file finds the points of the torsor. Over a commutative `L`-algebra `A` they correspond to
`T(A) = (Multiplicative M →* Aˣ)`, and the right action of `T` is the multiplication of characters.
An automorphism `σ ∈ Γ` sends the point of `t ∈ T(L)` to the point of
`c_σ σ(t) = t · (t⁻¹ c_σ σ(t))`. So a point `s` of the torsor gives back the cocycle by
`σ(s) = s · c'_σ`, where `c'` is the gauge transform of `c` by `t⁻¹`. The torsor has a point over
`k` if and only if `c` is a coboundary.

## Main declarations

* `TauCeti.GaloisDescent.groupAlgebraTwistedInvariantsPointsEquiv`: the points of the torsor over an
  `L`-algebra.
* `TauCeti.GaloisDescent.comp_groupAlgebraTwistedInvariantsPointsEquiv`: they are natural in the
  algebra.
* `TauCeti.GaloisDescent.lift_coact_groupAlgebraTwistedInvariantsPointsEquiv`: the right action of
  the group on the points.
* `TauCeti.GaloisDescent.smul_groupAlgebraTwistedInvariantsPointsEquiv`: the action of `Γ` on the
  points over `L`.
* `TauCeti.GaloisDescent.nonempty_algHom_groupAlgebraTwistedInvariants_iff`: the torsor has a point
  over `k` if and only if `c` is a gauge transform of the unit cocycle.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.2 and III.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {k L M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
  [FiniteDimensional k L] [IsGalois k L] {rho : Representation ℤ (L ≃ₐ[k] L) M}
  (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)

section Points

variable {A : Type*} [Semiring A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]

/-- **The points of the torsor of a crossed cocycle** over an algebra `A` over `L`. The character
`t` gives the evaluation at `t`. -/
noncomputable def groupAlgebraTwistedInvariantsPointsEquiv :
    (Multiplicative M →* Aˣ) ≃ (groupAlgebraTwistedInvariants c →ₐ[k] A) :=
  (DiagonalizableGroup.pointEquiv (R := L) (A := A) (G := Multiplicative M)).symm.trans <|
    ((groupAlgebraTwistedInvariantsBaseChangeEquiv c).symm.arrowCongr AlgEquiv.refl).trans
      (AlgHom.liftEquiv k L (groupAlgebraTwistedInvariants c) A).symm

/-- The point of `t` is the evaluation at `t`. -/
@[simp]
theorem groupAlgebraTwistedInvariantsPointsEquiv_apply (t : Multiplicative M →* Aˣ)
    (x : groupAlgebraTwistedInvariants c) :
    groupAlgebraTwistedInvariantsPointsEquiv c t x =
      DiagonalizableGroup.point (R := L) t x.val := by
  simp [groupAlgebraTwistedInvariantsPointsEquiv]

/-- **The points are natural in the value algebra.** Composition with a map `φ` of `L`-algebras
sends the point of `t` to the point of the image of `t` under `φ`. -/
theorem comp_groupAlgebraTwistedInvariantsPointsEquiv {B : Type*} [Semiring B] [Algebra k B]
    [Algebra L B] [IsScalarTower k L B] (φ : A →ₐ[L] B) (t : Multiplicative M →* Aˣ) :
    (φ.restrictScalars k).comp (groupAlgebraTwistedInvariantsPointsEquiv c t) =
      groupAlgebraTwistedInvariantsPointsEquiv c ((Units.map (φ : A →* B)).comp t) := by
  ext x
  simp [← DiagonalizableGroup.comp_point]

/-- The character of a point `f` is the restriction to `Multiplicative M` of the extension of `f` to
`L[Multiplicative M]`. -/
theorem groupAlgebraTwistedInvariantsPointsEquiv_symm_apply
    (f : groupAlgebraTwistedInvariants c →ₐ[k] A) (m : Multiplicative M) :
    ((groupAlgebraTwistedInvariantsPointsEquiv c).symm f m : A) =
      AlgHom.liftEquiv k L _ A f
        ((groupAlgebraTwistedInvariantsBaseChangeEquiv c).symm (MonoidAlgebra.single m 1)) := by
  simp [groupAlgebraTwistedInvariantsPointsEquiv, DiagonalizableGroup.charOfPoint_apply_coe]

/-- **The right action on the points.** The point of `t` and the point `s` of the group, composed
with the coaction, give the point of `t * s`. -/
theorem lift_coact_groupAlgebraTwistedInvariantsPointsEquiv {A : Type*} [CommSemiring A]
    [Algebra k A] [Algebra L A] [IsScalarTower k L A] (t s : Multiplicative M →* Aˣ)
    (x : groupAlgebraTwistedInvariants c) :
    Algebra.TensorProduct.lift (groupAlgebraTwistedInvariantsPointsEquiv c t)
        (((DiagonalizableGroup.point (R := L) s).restrictScalars k).comp
          (groupAlgebraInvariants rho).val) (fun _ _ ↦ Commute.all _ _)
        (Comodule.coact (R := k) (C := groupAlgebraInvariants rho) x) =
      groupAlgebraTwistedInvariantsPointsEquiv c (t * s) x := by
  let Φ := Algebra.TensorProduct.lift (DiagonalizableGroup.point (R := L) t)
    (DiagonalizableGroup.point (R := L) s) fun _ _ ↦ Commute.all _ _
  have hΦ (y : groupAlgebraTwistedInvariants c ⊗[k] groupAlgebraInvariants rho) :
      Algebra.TensorProduct.lift (groupAlgebraTwistedInvariantsPointsEquiv c t)
          (((DiagonalizableGroup.point (R := L) s).restrictScalars k).comp
            (groupAlgebraInvariants rho).val) (fun _ _ ↦ Commute.all _ _) y =
        Φ (Algebra.TensorProduct.mapOfCompatibleSMul L k k _ _
          (Algebra.TensorProduct.map (groupAlgebraTwistedInvariants c).val
            (groupAlgebraInvariants rho).val y)) := by
    induction y with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul y z => simp [Φ]
  have hcomul : Φ.comp (Bialgebra.comulAlgHom L (MonoidAlgebra L (Multiplicative M))) =
      DiagonalizableGroup.point (R := L) (t * s) :=
    MonoidAlgebra.algHom_ext (fun m ↦ by simp [Φ]) (by ext)
  rw [hΦ, mapOfCompatibleSMul_map_coact_groupAlgebraTwistedInvariants,
    groupAlgebraTwistedInvariantsPointsEquiv_apply, ← hcomul]
  rfl

end Points

/-- **The Galois action on the points.** The automorphism `σ` sends the point of `t` to the point of
`c_σ σ(t)`. -/
theorem smul_groupAlgebraTwistedInvariantsPointsEquiv (σ : L ≃ₐ[k] L) (t : Multiplicative M →* Lˣ) :
    σ • groupAlgebraTwistedInvariantsPointsEquiv c t =
      groupAlgebraTwistedInvariantsPointsEquiv c (c σ * rho.diagonalizablePointsAction σ t) := by
  ext x
  have hx := (mem_groupAlgebraTwistedInvariants_iff c x.val).1 x.property σ
  simp only [AlgEquiv.smul_algHom_apply, groupAlgebraTwistedInvariantsPointsEquiv_apply]
  exact (point_groupAlgebraTwistedAction c σ t x.val).symm.trans (by rw [hx])

/-- **The cocycle of a point.** The automorphism `σ` moves the point of `t` by the value at `σ` of
the gauge transform of `c` by `t⁻¹`. By `lift_coact_groupAlgebraTwistedInvariantsPointsEquiv`, the
multiplication on the right by this value is the action of the group on the torsor. -/
theorem smul_groupAlgebraTwistedInvariantsPointsEquiv_eq_mul_smul (σ : L ≃ₐ[k] L)
    (t : Multiplicative M →* Lˣ) :
    σ • groupAlgebraTwistedInvariantsPointsEquiv c t =
      groupAlgebraTwistedInvariantsPointsEquiv c (t * (t⁻¹ • c) σ) :=
  (smul_groupAlgebraTwistedInvariantsPointsEquiv c σ t).trans
    (congrArg _ (CrossedCocycle.mul_inv_smul_apply t c σ).symm)

/-- The Galois group fixes the point of `t` if and only if `c` is the gauge transform by `t` of the
unit cocycle. -/
theorem forall_smul_groupAlgebraTwistedInvariantsPointsEquiv_eq_iff (t : Multiplicative M →* Lˣ) :
    (∀ σ : L ≃ₐ[k] L, σ • groupAlgebraTwistedInvariantsPointsEquiv c t =
      groupAlgebraTwistedInvariantsPointsEquiv c t) ↔ c = t • 1 := by
  simp only [smul_groupAlgebraTwistedInvariantsPointsEquiv, EmbeddingLike.apply_eq_iff_eq,
    CrossedCocycle.eq_smul_one_iff]

/-- **The torsor of a crossed cocycle is trivial if and only if the cocycle is a coboundary.** The
twisted invariants of `c` have a point over `k` if and only if `c` is a gauge transform of the unit
cocycle. -/
theorem nonempty_algHom_groupAlgebraTwistedInvariants_iff :
    Nonempty (groupAlgebraTwistedInvariants c →ₐ[k] k) ↔
      ∃ t : Multiplicative M →* Lˣ, c = t • 1 := by
  have : Algebra.IsInvariant k L (L ≃ₐ[k] L) := ⟨fun x hx ↦ IntermediateField.mem_bot.1 <|
    (IsGalois.mem_bot_iff_fixed x).2 hx⟩
  simp only [← forall_smul_groupAlgebraTwistedInvariantsPointsEquiv_eq_iff,
    ← AlgHom.exists_ofId_comp_eq_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨_, f, (Equiv.apply_symm_apply (groupAlgebraTwistedInvariantsPointsEquiv c)
    ((Algebra.ofId k L).comp f)).symm⟩, fun ⟨_, f, _⟩ ↦ ⟨f⟩⟩

end TauCeti.GaloisDescent
