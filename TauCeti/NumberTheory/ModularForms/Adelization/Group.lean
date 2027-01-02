/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Components
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Rat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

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

* `TauCeti.AdelicGL2.glEquiv`: the group isomorphism `GL₂(𝔸) ≃ GL₂(ℝ) × GL₂(𝔸_f)`.
* `TauCeti.AdelicGL2.ofRat`, `TauCeti.AdelicGL2.ofReal`, `TauCeti.AdelicGL2.ofFinite`: the diagonal
  embedding of `GL₂(ℚ)` and the embeddings of the two factors.

## Main results

* `TauCeti.AdelicGL2.continuous_glEquiv`, `TauCeti.AdelicGL2.continuous_glEquiv_symm`: the
  isomorphism `glEquiv` is a homeomorphism.
* `TauCeti.AdelicGL2.discreteTopology_range_ofRat`: `GL₂(ℚ)` is discrete in `GL₂(𝔸)`.
* `TauCeti.AdelicGL2.upperRightHom_eq_ofReal_mul_ofFinite`: the real and finite parts of an adelic
  matrix `[[1, a], [0, 1]]`.
* `TauCeti.AdelicGL2.glEquiv_ofRat_mul_ofReal_mul_ofFinite`: the components of a product `γ g u`.
* `TauCeti.AdelicGL2.exists_ofRat_mul_ofReal_mul_ofFinite_eq`: the decomposition.
* `TauCeti.AdelicGL2.ofRat_mul_ofReal_mul_ofFinite_eq_iff`: when two products agree.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped MatrixGroups

namespace TauCeti

namespace AdelicGL2

/-- **`GL₂(𝔸) = GL₂(ℝ) × GL₂(𝔸_f)`** over `ℚ`. -/
def glEquiv : GL (Fin 2) (AdeleRing ℤ ℚ) ≃* GL (Fin 2) ℝ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ) :=
  (GeneralLinearGroup.mapEquiv (Fin 2) AdeleRing.ratEquiv).trans (prodEquivGL _ _ _)

/-- The isomorphism `GL₂(𝔸) ≃ GL₂(ℝ) × GL₂(𝔸_f)` is continuous. -/
@[fun_prop]
theorem continuous_glEquiv : Continuous glEquiv :=
  continuous_prodEquivGL.comp
    (GeneralLinearGroup.continuous_mapEquiv _ AdeleRing.continuous_ratEquiv)

/-- The inverse of the isomorphism `GL₂(𝔸) ≃ GL₂(ℝ) × GL₂(𝔸_f)` is continuous. -/
@[fun_prop]
theorem continuous_glEquiv_symm : Continuous glEquiv.symm :=
  (GeneralLinearGroup.continuous_mapEquiv AdeleRing.ratEquiv.symm
    AdeleRing.continuous_ratEquiv_symm).comp continuous_prodEquivGL_symm

/-- The entries of the real component of an element of `GL₂(𝔸)` are the real components of its
entries. -/
@[simp]
theorem glEquiv_fst_apply (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (i j : Fin 2) :
    (glEquiv x).1 i j = AdeleRing.ratRealComponent (x i j) := by
  simp [glEquiv]

/-- The entries of the finite component of an element of `GL₂(𝔸)` are the finite parts of its
entries. -/
@[simp]
theorem glEquiv_snd_apply (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (i j : Fin 2) :
    (glEquiv x).2 i j = (x i j).2 := by
  simp [glEquiv]

/-- The components of an element of `GL₂(𝔸)` are determined by its entries. -/
theorem glEquiv_eq_of_apply {x : GL (Fin 2) (AdeleRing ℤ ℚ)} {a : GL (Fin 2) ℝ}
    {b : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (h : ∀ i j, AdeleRing.ratEquiv (x i j) = (a i j, b i j)) : glEquiv x = (a, b) :=
  Prod.ext
    (Units.ext (Matrix.ext fun i j ↦ by
      rw [glEquiv_fst_apply, ← AdeleRing.ratEquiv_fst, h i j]))
    (Units.ext (Matrix.ext fun i j ↦ by
      rw [glEquiv_snd_apply, ← AdeleRing.ratEquiv_snd, h i j]))

/-- The diagonal embedding `GL₂(ℚ) → GL₂(𝔸)`. -/
def ofRat : GL (Fin 2) ℚ →* GL (Fin 2) (AdeleRing ℤ ℚ) :=
  GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ))

/-- `ofRat` is the entrywise image under `ℚ → 𝔸`. -/
theorem ofRat_def : ofRat = GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) :=
  (rfl)

/-- `GL₂(ℚ)` is discrete in `GL₂(𝔸)`. -/
instance discreteTopology_range_ofRat : DiscreteTopology ofRat.range := by
  rw [ofRat_def]
  infer_instance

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
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ) :=
  glEquiv_eq_of_apply fun i j ↦ by
    simp only [ofRat_def, GeneralLinearGroup.map_apply, AdeleRing.ratEquiv_algebraMap, eq_ratCast]

/-- The components of `ofReal g` are `g` and `1`. -/
@[simp]
theorem glEquiv_ofReal (g : GL (Fin 2) ℝ) : glEquiv (ofReal g) = (g, 1) := by
  simp [ofReal]

/-- The components of `ofFinite u` are `1` and `u`. -/
@[simp]
theorem glEquiv_ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    glEquiv (ofFinite u) = (1, u) := by
  simp [ofFinite]

/-- The components of the adelic matrix `[[1, a], [0, 1]]`. -/
-- Not a simp lemma: Mathlib's simp lemma `upperRightHom_apply` unfolds the left-hand side.
theorem glEquiv_upperRightHom (a : AdeleRing ℤ ℚ) :
    glEquiv (GeneralLinearGroup.upperRightHom a) =
      (GeneralLinearGroup.upperRightHom (AdeleRing.ratRealComponent a),
        GeneralLinearGroup.upperRightHom a.2) :=
  glEquiv_eq_of_apply fun i j ↦ by
    fin_cases i <;> fin_cases j <;> ext <;> simp

/-- The rational matrix `[[1, q], [0, 1]]` in `GL₂(𝔸)`. -/
-- Not a simp lemma, for the same reason.
theorem ofRat_upperRightHom (q : ℚ) :
    ofRat (GeneralLinearGroup.upperRightHom q) =
      GeneralLinearGroup.upperRightHom (algebraMap ℚ (AdeleRing ℤ ℚ) q) := by
  rw [ofRat_def, GeneralLinearGroup.map_upperRightHom]

/-- The adelic matrix `[[1, a], [0, 1]]` is the product of its real and finite parts. -/
theorem upperRightHom_eq_ofReal_mul_ofFinite (a : AdeleRing ℤ ℚ) :
    GeneralLinearGroup.upperRightHom a =
      ofReal (GeneralLinearGroup.upperRightHom (AdeleRing.ratRealComponent a)) *
        ofFinite (GeneralLinearGroup.upperRightHom a.2) :=
  glEquiv.injective <| by
    rw [map_mul, glEquiv_ofReal, glEquiv_ofFinite, glEquiv_upperRightHom, Prod.mk_mul_mk, mul_one,
      one_mul]

/-- The components of the product `γ g u` are `γ g` in `GL₂(ℝ)` and `γ u` in `GL₂(𝔸_f)`. -/
theorem glEquiv_ofRat_mul_ofReal_mul_ofFinite (γ : GL (Fin 2) ℚ) (g : GL (Fin 2) ℝ)
    (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    glEquiv (ofRat γ * ofReal g * ofFinite u) =
      (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * g,
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * u) := by
  simp only [map_mul, glEquiv_ofRat, glEquiv_ofReal, glEquiv_ofFinite, Prod.mk_mul_mk, mul_one]

/-- The components of the scalar matrix of an idele are the scalar matrices of its components. -/
@[simp]
theorem glEquiv_scalar (z : (AdeleRing ℤ ℚ)ˣ) :
    glEquiv (GeneralLinearGroup.scalar (Fin 2) z) =
      (GeneralLinearGroup.scalar (Fin 2) (IdeleGroup.ratEquiv z).1,
        GeneralLinearGroup.scalar (Fin 2) (IdeleGroup.toFiniteIdele ℤ ℚ z)) := by
  refine glEquiv_eq_of_apply fun i j ↦ ?_
  by_cases hij : i = j
  · exact Prod.ext (by simp [hij]) (by simp [hij])
  · simp [Matrix.diagonal_apply_ne _ hij, Prod.zero_eq_mk]

/-- The scalar matrix of a finite idele, as a matrix of finite part. -/
@[simp]
theorem ofFinite_scalar (z : (FiniteAdeleRing ℤ ℚ)ˣ) :
    ofFinite (GeneralLinearGroup.scalar (Fin 2) z) =
      GeneralLinearGroup.scalar (Fin 2) (IdeleGroup.ofFiniteIdele ℤ ℚ z) :=
  glEquiv.injective (by simp)

/-- `GL₂(ℝ)` and `GL₂(𝔸_f)` commute in `GL₂(𝔸)`. -/
theorem commute_ofReal_ofFinite (g : GL (Fin 2) ℝ) (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    Commute (ofReal g) (ofFinite u) :=
  glEquiv.injective (by simp)

/-- Right translation of `γ g u` by a real matrix changes the real factor only. -/
theorem ofRat_mul_ofReal_mul_ofFinite_mul_ofReal (γ : GL (Fin 2) ℚ) (g h : GL (Fin 2) ℝ)
    (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ofRat γ * ofReal g * ofFinite u * ofReal h = ofRat γ * ofReal (g * h) * ofFinite u := by
  rw [mul_assoc, ← (commute_ofReal_ofFinite h u).eq, map_mul]
  simp only [mul_assoc]

/-- A rational matrix is the product of its real and finite parts. -/
theorem ofRat_eq (γ : GL (Fin 2) ℚ) :
    ofRat γ = ofReal (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) *
      ofFinite (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ) :=
  glEquiv.injective (by simp)

/-- Two products `γ g u` and `γ' g' u'` in `GL₂(𝔸)` agree exactly when the rational matrix
`δ = γ'⁻¹γ` satisfies `g' = δ g` in `GL₂(ℝ)` and `u' = δ u` in `GL₂(𝔸_f)`. -/
theorem ofRat_mul_ofReal_mul_ofFinite_eq_iff {γ γ' : GL (Fin 2) ℚ} {g g' : GL (Fin 2) ℝ}
    {u u' : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    ofRat γ * ofReal g * ofFinite u = ofRat γ' * ofReal g' * ofFinite u' ↔
      g' = GeneralLinearGroup.map (algebraMap ℚ ℝ) (γ'⁻¹ * γ) * g ∧
        u' = GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (γ'⁻¹ * γ) * u := by
  rw [← glEquiv.injective.eq_iff, glEquiv_ofRat_mul_ofReal_mul_ofFinite,
    glEquiv_ofRat_mul_ofReal_mul_ofFinite, Prod.mk.injEq]
  simp only [map_mul, map_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
  exact and_congr eq_comm eq_comm

/-- For every `a ∈ GL₂(ℝ)` there is `δ ∈ GL₂(ℚ)` whose determinant has the sign of `det a`. -/
theorem exists_rat_det_mul_det_pos (a : GL (Fin 2) ℝ) :
    ∃ δ : GL (Fin 2) ℚ, 0 < ((δ.det.val : ℚ) : ℝ) * a.det.val := by
  rcases a.det.ne_zero.lt_or_gt with ha | ha
  · refine ⟨GeneralLinearGroup.diagonal ![-1, 1], ?_⟩
    simpa [GeneralLinearGroup.val_det_apply] using ha
  · exact ⟨1, by simpa using ha⟩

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
  obtain ⟨δ, hδ⟩ := exists_rat_det_mul_det_pos a
  obtain ⟨q, hq, u, hu, hqu⟩ := AdelicExamples.GL2.exists_glpos_mul_eq hJ hdet
    ((GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) δ)⁻¹ * b)
  refine ⟨δ * q, (GeneralLinearGroup.map (algebraMap ℚ ℝ) (δ * q))⁻¹ * a, ⟨u, hu⟩, ?_, ?_⟩
  · have hdet_eq : ((GeneralLinearGroup.map (algebraMap ℚ ℝ) (δ * q))⁻¹ * a).det.val =
        ((q.det.val : ℚ) : ℝ)⁻¹ * (((δ.det.val : ℚ) : ℝ)⁻¹ * a.det.val) := by
      simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        GeneralLinearGroup.val_det_map, eq_ratCast, mul_inv, mul_assoc, mul_left_comm]
    -- `det δ` has the sign of `det a`, and `det q > 0`.
    have hq' : (0 : ℝ) < (q.det.val : ℚ) := by exact_mod_cast (mem_glpos _).mp hq
    have hδa : 0 < ((δ.det.val : ℚ) : ℝ)⁻¹ * a.det.val := by
      simpa only [mul_pos_iff, inv_pos, inv_lt_zero] using hδ
    rw [hdet_eq]
    exact mul_pos (inv_pos.mpr hq') hδa
  · refine glEquiv.injective ?_
    simp [mul_assoc, hqu]

end AdelicGL2

end TauCeti
