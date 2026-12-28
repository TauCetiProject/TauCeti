/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.BaseChange
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Scalar extension of sesquilinear isometries and similitudes

For a form over `K`, extend its automorphisms along `K → L` compatibly with the endomorphisms
of the coefficient rings. For unitary similitudes the multiplier lives over the ground ring,
so we allow a separate extension `S → T` with both paths from `S` to `L` agreeing.
The multiplier is transported as a unit even when the form vanishes.

The homomorphisms `LinearMap.isometryGroupBaseChangeSesq` and
`LinearMap.similitudeGroupBaseChangeSesq` commute with the inclusion of isometries.
-/

public noncomputable section

namespace LinearMap

variable {K L V : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
  [AddCommMonoid V] [Module K V] {σ : K →+* K} {τ : L →+* L}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (h : ∀ k, τ (algebraMap K L k) = algebraMap K L (σ k))

/-- Extend an isometry to the scalar extension of the form. -/
def isometryGroupBaseChangeSesq : B.isometryGroup →* (B.baseChangeSesq L τ h).isometryGroup where
  -- The underlying map of the extended equivalence is the extension of its linear map.
  toFun e := ⟨e.val.baseChange K L V V, mem_isometryGroup_iff.mpr
    (baseChangeSesq_baseChange_apply_baseChange h (f := e.val.toLinearMap)
      (B₁ := B) (B₂ := B) (B.isometryGroup_map_app e))⟩
  map_one' := Subtype.ext (LinearEquiv.baseChange_one K L V)
  map_mul' e f := Subtype.ext (LinearEquiv.baseChange_mul K L V e.val f.val)

@[simp]
theorem coe_isometryGroupBaseChangeSesq (e : B.isometryGroup) :
    (B.isometryGroupBaseChangeSesq h e).val = e.val.baseChange K L V V := (rfl)

variable {S : Type*} (T : Type*) [CommSemiring S] [CommSemiring T] [Algebra S K]
  [Algebra S T] [Algebra S L] [Algebra T L] [IsScalarTower S K L] [IsScalarTower S T L]

/-- Extend a similitude along a commuting square of ground and coefficient rings. -/
def similitudeGroupBaseChangeSesq :
    B.similitudeGroup S →* (B.baseChangeSesq L τ h).similitudeGroup T where
  toFun g := ⟨(g.val.1.baseChange K L V V, Units.map (algebraMap S T).toMonoidHom g.val.2),
    mem_similitudeGroup_iff.mpr fun u v ↦ by
      have he :=
        baseChangeSesq_baseChange_apply_baseChange h (f := g.val.1.toLinearMap)
          (B₁ := algebraMap S K g.val.2 • B) (B₂ := B)
          (B.similitudeGroup_map_app_eq_algebraMap_mul g) u v
      rw [baseChangeSesq_smul] at he
      -- The extended equivalence acts by the base change of its underlying linear map.
      simpa [Units.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply S K L,
        ← IsScalarTower.algebraMap_apply S T L] using! he⟩
  map_one' := Subtype.ext (Prod.ext (LinearEquiv.baseChange_one K L V)
    (map_one (Units.map (algebraMap S T).toMonoidHom)))
  map_mul' g g' := Subtype.ext (Prod.ext (LinearEquiv.baseChange_mul K L V g.val.1 g'.val.1)
    (map_mul (Units.map (algebraMap S T).toMonoidHom) g.val.2 g'.val.2))

@[simp]
theorem coe_similitudeGroupBaseChangeSesq (g : B.similitudeGroup S) :
    (B.similitudeGroupBaseChangeSesq h T g).val =
      (g.val.1.baseChange K L V V, Units.map (algebraMap S T).toMonoidHom g.val.2) := (rfl)

/-- Extension of scalars preserves the inclusion of the multiplier-one subgroup. -/
@[simp]
theorem similitudeGroupBaseChangeSesq_isometryToSimilitude (e : B.isometryGroup) :
    B.similitudeGroupBaseChangeSesq h T (B.isometryToSimilitude S e) =
      (B.baseChangeSesq L τ h).isometryToSimilitude T (B.isometryGroupBaseChangeSesq h e) := by
  apply Subtype.ext
  simp

end LinearMap
