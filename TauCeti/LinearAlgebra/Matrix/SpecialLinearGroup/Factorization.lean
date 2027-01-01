/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Two-factor decompositions in the special linear group

For two rings mapping to a common ring, a determinant-one matrix factors over the two
rings exactly when its underlying invertible matrix does. This extends
`comap_toGL_range_map` to products of images, in particular to the Laurent-polynomial
and power-series images in the Laurent-series group.
-/

public section

namespace Matrix.SpecialLinearGroup

open TauCeti (det_diagGL_mulSingle map_diagGL)

/-- A factorization in `GL` over two coefficient rings can be taken in `SL` if the product
has determinant one. Neither coefficient map needs to be injective. -/
theorem exists_map_mul_map_iff_toGL {ι A B C : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [CommRing C] (f : A →+* C) (h : B →+* C)
    (g : SpecialLinearGroup ι C) :
    (∃ (p : SpecialLinearGroup ι A) (q : SpecialLinearGroup ι B), map f p * map h q = g) ↔
      ∃ (p : GL ι A) (q : GL ι B),
        GeneralLinearGroup.map f p * GeneralLinearGroup.map h q = toGL g := by
  constructor
  · rintro ⟨p, q, rfl⟩
    exact ⟨toGL p, toGL q, by rw [map_mul, toGL_map, toGL_map]⟩
  rintro ⟨p, q, hpq⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨1, 1, Subsingleton.elim _ _⟩
  -- The two diagonal corrections cancel over C.
  have hd : Units.map (f : A →* C) p.det = (Units.map (h : B →* C) q.det)⁻¹ := by
    rw [← GeneralLinearGroup.map_det, ← GeneralLinearGroup.map_det, eq_inv_iff_mul_eq_one,
      ← map_mul, hpq, coeToGL_det]
  obtain ⟨a, ha⟩ : p * GeneralLinearGroup.diagonal (Pi.mulSingle i p.det⁻¹) ∈
      (toGL (n := ι) (R := A)).range := by
    rw [range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul, det_diagGL_mulSingle, mul_inv_cancel]
  have hb : (map f a)⁻¹ * g ∈ (map (n := ι) h).range := by
    rw [← comap_toGL_range_map, Subgroup.mem_comap]
    simp only [map_mul, map_inv, toGL_map, ha,
      ← hpq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    refine ⟨GeneralLinearGroup.diagonal (Pi.mulSingle i q.det)⁻¹ * q, ?_⟩
    simp only [map_mul, map_inv, map_diagGL]
    congr 3
    funext j
    by_cases hij : j = i <;> simp [hij, hd]
  obtain ⟨b, hb⟩ := hb
  exact ⟨a, b, by rw [hb, mul_inv_cancel_left]⟩

end Matrix.SpecialLinearGroup
