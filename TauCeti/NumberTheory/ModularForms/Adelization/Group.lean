/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Components

/-!
# The adelic group `GL₂(𝔸)` over `ℚ`

The adele ring of `ℚ` is the product of `ℝ` and the finite adele ring `𝔸_f`, so `GL₂(𝔸)` is the
product of `GL₂(ℝ)` and `GL₂(𝔸_f)`. This file fixes the maps `ofRat`, `ofReal` and `ofFinite` from
`GL₂(ℚ)`, `GL₂(ℝ)` and `GL₂(𝔸_f)` to `GL₂(𝔸)`, and proves the decomposition

`GL₂(𝔸) = GL₂(ℚ) · (GL₂⁺(ℝ) × J)`

for every open subgroup `J` of `GL₂(𝔸_f)` whose determinants contain the everywhere-integral units
`Ô^×`, for instance `GL₂(Ô)`, `K₀(N)` and `K₁(N)`. Two decompositions of one element differ by an
element of `GL₂(ℚ)^+` whose finite part lies in `J`.

## Main definitions

* `TauCeti.AdelicGL2.adeleRingEquiv`: the ring isomorphism `𝔸 ≃ ℝ × 𝔸_f` for `ℚ`.
* `TauCeti.AdelicGL2.glEquiv`: the group isomorphism `GL₂(𝔸) ≃ GL₂(ℝ) × GL₂(𝔸_f)`.
* `TauCeti.AdelicGL2.ideleEquiv`: the group isomorphism `𝔸^× ≃ ℝ^× × 𝔸_f^×`.
* `TauCeti.AdelicGL2.ofRat`, `TauCeti.AdelicGL2.ofReal`, `TauCeti.AdelicGL2.ofFinite`: the diagonal
  embedding of `GL₂(ℚ)` and the embeddings of the two factors.

## Main results

* `TauCeti.AdelicGL2.exists_ofRat_mul_ofReal_mul_ofFinite_eq`: the decomposition.
* `TauCeti.AdelicGL2.ofRat_mul_ofReal_mul_ofFinite_eq_iff`: when two products agree.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped MatrixGroups

namespace TauCeti

namespace AdelicGL2

/-- The adele ring of `ℚ` is `ℝ × 𝔸_f`: the only infinite place of `ℚ` is real. -/
def adeleRingEquiv : AdeleRing ℤ ℚ ≃+* ℝ × FiniteAdeleRing ℤ ℚ :=
  RingEquiv.prodCongr
    ((RingEquiv.piUnique fun v : InfinitePlace ℚ ↦ v.Completion).trans
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace))
    (RingEquiv.refl _)

/-- The isomorphism `𝔸 ≃ ℝ × 𝔸_f` is diagonal on `ℚ`. -/
@[simp]
theorem adeleRingEquiv_algebraMap (q : ℚ) :
    adeleRingEquiv (algebraMap ℚ (AdeleRing ℤ ℚ) q) =
      ((q : ℝ), algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q) :=
  Prod.ext (eq_ratCast (((RingHom.fst _ _).comp adeleRingEquiv.toRingHom).comp
    (algebraMap ℚ (AdeleRing ℤ ℚ))) q) (rfl)

/-- The second coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the finite part. -/
@[simp]
theorem adeleRingEquiv_snd (x : AdeleRing ℤ ℚ) : (adeleRingEquiv x).2 = x.2 :=
  (rfl)

/-- **`GL₂(𝔸) = GL₂(ℝ) × GL₂(𝔸_f)`** over `ℚ`. -/
def glEquiv : GL (Fin 2) (AdeleRing ℤ ℚ) ≃* GL (Fin 2) ℝ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ) :=
  (GeneralLinearGroup.mapEquiv (Fin 2) adeleRingEquiv).trans (prodEquivGL _ _ _)

/-- The entries of the two components of an element of `GL₂(𝔸)`. -/
theorem glEquiv_apply (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (i j : Fin 2) :
    ((glEquiv x).1 i j, (glEquiv x).2 i j) = adeleRingEquiv (x i j) :=
  Prod.ext (by simp [glEquiv]) (by simp [glEquiv])

/-- The diagonal embedding `GL₂(ℚ) → GL₂(𝔸)`. -/
def ofRat : GL (Fin 2) ℚ →* GL (Fin 2) (AdeleRing ℤ ℚ) :=
  GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ))

/-- `ofRat` is the entrywise image under `ℚ → 𝔸`. -/
theorem ofRat_def : ofRat = GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) :=
  (rfl)

/-- The embedding `GL₂(ℝ) → GL₂(𝔸)` with trivial finite part. -/
def ofReal : GL (Fin 2) ℝ →* GL (Fin 2) (AdeleRing ℤ ℚ) :=
  glEquiv.symm.toMonoidHom.comp (MonoidHom.inl _ _)

/-- The embedding `GL₂(𝔸_f) → GL₂(𝔸)` with trivial real part. -/
def ofFinite : GL (Fin 2) (FiniteAdeleRing ℤ ℚ) →* GL (Fin 2) (AdeleRing ℤ ℚ) :=
  glEquiv.symm.toMonoidHom.comp (MonoidHom.inr _ _)

/-- The components of a rational matrix are its images in `GL₂(ℝ)` and `GL₂(𝔸_f)`. -/
@[simp]
theorem glEquiv_ofRat (γ : GL (Fin 2) ℚ) :
    glEquiv (ofRat γ) = (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ) := by
  have h (i j : Fin 2) := (glEquiv_apply (ofRat γ) i j).trans (adeleRingEquiv_algebraMap (γ i j))
  exact Prod.ext (Units.ext (Matrix.ext fun i j ↦ congrArg Prod.fst (h i j)))
    (Units.ext (Matrix.ext fun i j ↦ congrArg Prod.snd (h i j)))

/-- The components of `ofReal g` are `g` and `1`. -/
@[simp]
theorem glEquiv_ofReal (g : GL (Fin 2) ℝ) : glEquiv (ofReal g) = (g, 1) :=
  glEquiv.apply_symm_apply _

/-- The components of `ofFinite u` are `1` and `u`. -/
@[simp]
theorem glEquiv_ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    glEquiv (ofFinite u) = (1, u) :=
  glEquiv.apply_symm_apply _

/-- The ideles of `ℚ` are `ℝ^× × 𝔸_f^×`. -/
def ideleEquiv : (AdeleRing ℤ ℚ)ˣ ≃* ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ :=
  (Units.mapEquiv adeleRingEquiv.toMulEquiv).trans MulEquiv.prodUnits

/-- The components of an idele are those of the underlying adele. -/
theorem ideleEquiv_apply (z : (AdeleRing ℤ ℚ)ˣ) :
    (((ideleEquiv z).1 : ℝ), ((ideleEquiv z).2 : FiniteAdeleRing ℤ ℚ)) =
      adeleRingEquiv (z : AdeleRing ℤ ℚ) :=
  (rfl)

/-- The components of a rational idele are its images in `ℝ^×` and `𝔸_f^×`. -/
@[simp]
theorem ideleEquiv_unitEmbedding (q : ℚˣ) :
    ideleEquiv (IdeleGroup.unitEmbedding ℤ ℚ q) =
      (Units.map (algebraMap ℚ ℝ) q, unitEmbedding ℤ ℚ q) := by
  have h : _ = ((q : ℝ), algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q) :=
    (ideleEquiv_apply (IdeleGroup.unitEmbedding ℤ ℚ q)).trans (adeleRingEquiv_algebraMap q)
  exact Prod.ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h))

/-- The components of the scalar matrix of an idele are the scalar matrices of its components. -/
@[simp]
theorem glEquiv_scalar (z : (AdeleRing ℤ ℚ)ˣ) :
    glEquiv (GeneralLinearGroup.scalar (Fin 2) z) =
      (GeneralLinearGroup.scalar (Fin 2) (ideleEquiv z).1,
        GeneralLinearGroup.scalar (Fin 2) (ideleEquiv z).2) := by
  have h (i j : Fin 2) : adeleRingEquiv (GeneralLinearGroup.scalar (Fin 2) z i j) =
      (GeneralLinearGroup.scalar (Fin 2) (ideleEquiv z).1 i j,
        GeneralLinearGroup.scalar (Fin 2) (ideleEquiv z).2 i j) := by
    by_cases hij : i = j
    · simpa [hij] using (ideleEquiv_apply z).symm
    · simp [Matrix.diagonal_apply_ne _ hij, Prod.zero_eq_mk]
  have h' (i j : Fin 2) := (glEquiv_apply _ i j).trans (h i j)
  exact Prod.ext (Units.ext (Matrix.ext fun i j ↦ congrArg Prod.fst (h' i j)))
    (Units.ext (Matrix.ext fun i j ↦ congrArg Prod.snd (h' i j)))

/-- `GL₂(ℝ)` and `GL₂(𝔸_f)` commute in `GL₂(𝔸)`. -/
theorem commute_ofReal_ofFinite (g : GL (Fin 2) ℝ) (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    Commute (ofReal g) (ofFinite u) :=
  glEquiv.injective (by simp)

/-- A rational matrix is the product of its real and finite parts. -/
theorem ofRat_eq (γ : GL (Fin 2) ℚ) :
    ofRat γ = ofReal (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) *
      ofFinite (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ) :=
  glEquiv.injective (by simp)

/-- The determinant of the real image of a rational matrix. -/
theorem det_map_algebraMap_real (γ : GL (Fin 2) ℚ) :
    (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ).det.val = ((γ.det.val : ℚ) : ℝ) := by
  rw [GeneralLinearGroup.map_det]
  simp

/-- Two products `γ g u` and `γ' g' u'` in `GL₂(𝔸)` agree exactly when the rational matrix
`δ = γ'⁻¹γ` satisfies `g' = δ g` in `GL₂(ℝ)` and `u' = δ u` in `GL₂(𝔸_f)`. -/
theorem ofRat_mul_ofReal_mul_ofFinite_eq_iff {γ γ' : GL (Fin 2) ℚ} {g g' : GL (Fin 2) ℝ}
    {u u' : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    ofRat γ * ofReal g * ofFinite u = ofRat γ' * ofReal g' * ofFinite u' ↔
      g' = GeneralLinearGroup.map (algebraMap ℚ ℝ) (γ'⁻¹ * γ) * g ∧
        u' = GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (γ'⁻¹ * γ) * u := by
  rw [← glEquiv.injective.eq_iff]
  simp only [map_mul, map_inv, glEquiv_ofRat, glEquiv_ofReal, glEquiv_ofFinite, Prod.mk_mul_mk,
    mul_one, one_mul, Prod.mk.injEq, mul_assoc, eq_inv_mul_iff_mul_eq]
  exact and_congr eq_comm eq_comm

/-- **`GL₂(𝔸) = GL₂(ℚ) · (GL₂⁺(ℝ) × J)`** for every open subgroup `J` of `GL₂(𝔸_f)` whose
determinants contain the everywhere-integral units `Ô^×`. -/
theorem exists_ofRat_mul_ofReal_mul_ofFinite_eq
    {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    ∃ (γ : GL (Fin 2) ℚ) (g : GL (Fin 2) ℝ) (u : J), 0 < g.det.val ∧
      ofRat γ * ofReal g * ofFinite u = x := by
  obtain ⟨⟨a, b⟩, rfl⟩ := glEquiv.symm.surjective x
  -- A rational matrix whose determinant has the sign of `det a`.
  obtain ⟨δ, hδ⟩ : ∃ δ : GL (Fin 2) ℚ, 0 < ((δ.det.val : ℚ) : ℝ) * a.det.val := by
    rcases a.det.ne_zero.lt_or_gt with ha | ha
    · refine ⟨GeneralLinearGroup.diagonal ![-1, 1], ?_⟩
      simpa [GeneralLinearGroup.val_det_apply] using ha
    · exact ⟨1, by simpa using ha⟩
  obtain ⟨q, hq, u, hu, hqu⟩ := AdelicExamples.GL2.exists_glpos_mul_eq hJ hdet
    ((GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) δ)⁻¹ * b)
  refine ⟨δ * q, (GeneralLinearGroup.map (algebraMap ℚ ℝ) (δ * q))⁻¹ * a, ⟨u, hu⟩, ?_, ?_⟩
  · have hq' : (0 : ℝ) < (q.det.val : ℚ) := by exact_mod_cast (mem_glpos _).mp hq
    have hδ0 : ((δ.det.val : ℚ) : ℝ) ≠ 0 := by exact_mod_cast δ.det.ne_zero
    rw [map_mul, map_inv, Units.val_mul, ← map_inv, ← map_inv, det_map_algebraMap_real, map_inv,
      map_mul, Units.val_inv_eq_inv_val, Units.val_mul, Rat.cast_inv, Rat.cast_mul]
    have : ((δ.det.val : ℚ) * (q.det.val : ℚ) : ℝ)⁻¹ * a.det.val =
        ((δ.det.val : ℚ) * a.det.val : ℝ) * ((q.det.val : ℚ) : ℝ)⁻¹ *
          (((δ.det.val : ℚ) : ℝ) ^ 2)⁻¹ := by
      field_simp
    rw [this]
    positivity
  · refine glEquiv.injective ?_
    rw [map_mul, map_mul, glEquiv_ofRat, glEquiv_ofReal, glEquiv_ofFinite,
      MulEquiv.apply_symm_apply, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one,
      mul_inv_cancel_left, map_mul, mul_assoc, hqu, mul_inv_cancel_left]

end AdelicGL2

end TauCeti
