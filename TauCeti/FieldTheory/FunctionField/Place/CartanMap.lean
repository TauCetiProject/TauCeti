/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Cartan
public import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Transport of local Smith types

A field equivalence transports both integral factors in a Cartan decomposition and sends
the chosen uniformizer to a uniformizer at the image place.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Place

variable {k F E : Type*} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  {n : ℕ} (e : F ≃ₐ[k] E) (P : Place k F)

/-- The ordered Smith exponents are unchanged under simultaneous transport of a matrix
and its place. -/
theorem cartanExponents_map (g : GL (Fin n) F) :
    (Matrix.GeneralLinearGroup.map (e : F →+* E) g).cartanExponents (P.map e).integers =
      g.cartanExponents P.integers := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have he : (P.map e).valuation.IsUniformizer (e t) := by
    rw [isUniformizer_iff_ord_eq_one, ord_map_apply]
    exact P.isUniformizer_iff_ord_eq_one.mp ht
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  obtain ⟨ψ, hψ, hτ⟩ := (P.map e).exists_irreducible_algebraMap_eq_mk0_of_isUniformizer he
  have hmap (x : GL (Fin n) P.integers) :
      Matrix.GeneralLinearGroup.map (e : F →+* E)
          (Matrix.GeneralLinearGroup.map (algebraMap P.integers F) x) =
        Matrix.GeneralLinearGroup.map (algebraMap (P.map e).integers E)
          (Matrix.GeneralLinearGroup.map (integersEquivMap e P).toRingHom x) := by
    ext i j
    exact (coe_integersEquivMap e P (x.val i j)).symm
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  conv_lhs => rw [hg, map_mul, map_mul, hmap, hmap, map_diagGL]
  rw [cartanExponents_mul_map_right, cartanExponents_mul_map_left]
  have hu : Units.map ((e : F →+* E) : F →* E) (Units.mk0 t ht.ne_zero) =
      Units.mk0 (e t) he.ne_zero := Units.ext rfl
  simp_rw [map_zpow, hu]
  exact cartanExponents_diagGL_zpow hψ hτ
    (g.monotone_cartanExponents (R := P.integers))

end TauCeti.Place
