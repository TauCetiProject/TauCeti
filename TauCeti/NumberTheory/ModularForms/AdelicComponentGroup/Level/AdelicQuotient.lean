/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.UpperLowerHalfPlane
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Map
public import TauCeti.NumberTheory.ModularForms.Adelization.Group
public import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The level space for `GL₂` over `ℚ` as an adelic double quotient

Let `K_∞ = ℝ^× SO(2)`, the stabilizer of `i` for the Möbius action of `GL₂(ℝ)` on `ℂ ∖ ℝ`. For a
subgroup `U` of `GL₂(𝔸_f)` this file identifies the double quotient

`GL₂(ℚ)\GL₂(𝔸)/K_∞U`

with its model `X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)` (`TauCeti.AdelicExamples.GL2.LevelSpace`). The
homeomorphism sends the class of `(g_∞, g_f)` with `det g_∞ > 0` to the class of `(g_∞ i, g_f)`.
Every class has such a representative, since `GL₂(ℚ)` contains matrices of negative determinant; for
an arbitrary `x` and `γ ∈ GL₂(ℚ)` with `det γ · det x_∞ > 0`, the class of `x` goes to that of
`(γ x_∞ i, γ x_f)`. No hypothesis on `U` is needed.

The homeomorphism is compatible with change of level and with right translation by `GL₂(𝔸_f)`.
Combined with the decomposition of `X_U`, it gives for open `U` the homeomorphism
`GL₂(ℚ)\GL₂(𝔸)/K_∞U ≃ ⊔_c Γ_c\ℍ`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.adelicLevel U`: the subgroup `K_∞ × U` of `GL₂(𝔸)`.
* `TauCeti.AdelicExamples.GL2.AdelicQuotient U`: the space `GL₂(ℚ)\GL₂(𝔸)/K_∞U`.
* `TauCeti.AdelicExamples.GL2.adelicQuotientHomeomorph U`: the homeomorphism onto `X_U`.
* `TauCeti.AdelicExamples.GL2.adelicTranslate U h`: right translation by `h ∈ GL₂(𝔸_f)`.
* `TauCeti.AdelicExamples.GL2.adelicComponentHomeomorph`: the homeomorphism
  `⊔_c Γ_{g_c,U}\ℍ ≃ GL₂(ℚ)\GL₂(𝔸)/K_∞U`.

## Main results

* `TauCeti.AdelicExamples.GL2.adelicQuotientHomeomorph_mk`: the value on a class with
  `det g_∞ > 0`.
* `TauCeti.AdelicExamples.GL2.adelicQuotientHomeomorph_mk_of_rat`: the value on any class.
* `TauCeti.AdelicExamples.GL2.adelicQuotientHomeomorph_quotientMapOfLERight`: compatibility with
  change of level.
* `TauCeti.AdelicExamples.GL2.adelicQuotientHomeomorph_adelicTranslate`: compatibility with right
  translation.
* `TauCeti.AdelicExamples.GL2.t2Space_adelicQuotient`: for compact open `U`, the space
  `GL₂(ℚ)\GL₂(𝔸)/K_∞U` is Hausdorff.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.11,
  p. 56, and Lemma 5.13, p. 57.
-/

public noncomputable section

open IsDedekindDomain Matrix MulAction NumberField Topology
open TauCeti.AdelicGL2 TauCeti.UpperLowerHalfPlane
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicExamples.GL2

variable (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))
  {U' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-! ### The double quotient -/

/-- **The subgroup `K_∞ × U` of `GL₂(𝔸)`**, for `K_∞ = ℝ^× SO(2)`. Here `K_∞` is the stabilizer of
`i` for the Möbius action of `GL₂(ℝ)` on `ℂ ∖ ℝ`; see
`TauCeti.UpperLowerHalfPlane.mem_stabilizer_I_iff_exists_specialOrthogonalGroup`. -/
def adelicLevel : Subgroup (GL (Fin 2) (AdeleRing ℤ ℚ)) :=
  ((stabilizer (GL (Fin 2) ℝ) UpperLowerHalfPlane.I).prod U).comap glEquiv.toMonoidHom

variable {U}

/-- An element of `GL₂(𝔸)` lies in `K_∞ × U` exactly when its real component fixes `i` in `ℂ ∖ ℝ`
and its finite component lies in `U`. -/
@[simp]
theorem mem_adelicLevel_iff {x : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    x ∈ adelicLevel U ↔
      (glEquiv x).1 • UpperLowerHalfPlane.I = UpperLowerHalfPlane.I ∧ (glEquiv x).2 ∈ U :=
  Iff.rfl

/-- An element of `GL₂(𝔸)` lies in `K_∞ × U` exactly when its real component is a real multiple of
an element of `SO(2)` and its finite component lies in `U`. -/
theorem mem_adelicLevel_iff_exists_specialOrthogonalGroup {x : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    x ∈ adelicLevel U ↔
      (∃ r : ℝˣ, ∃ k ∈ specialOrthogonalGroup (Fin 2) ℝ,
        ((glEquiv x).1 : Matrix (Fin 2) (Fin 2) ℝ) = (r : ℝ) • k) ∧ (glEquiv x).2 ∈ U := by
  rw [← mem_stabilizer_I_iff_exists_specialOrthogonalGroup, mem_stabilizer_iff, mem_adelicLevel_iff]

/-- The subgroup `K_∞ × U` grows with `U`. -/
theorem adelicLevel_mono (h : U' ≤ U) : adelicLevel U' ≤ adelicLevel U :=
  fun _ hx ↦ mem_adelicLevel_iff.2 ⟨(mem_adelicLevel_iff.1 hx).1, h (mem_adelicLevel_iff.1 hx).2⟩

variable (U) in
/-- **The adelic double quotient** `GL₂(ℚ)\GL₂(𝔸)/K_∞U` for `K_∞ = ℝ^× SO(2)`, with the quotient
topology. The class of `x` is `DoubleCoset.mk ofRat.range (adelicLevel U) x`. -/
abbrev AdelicQuotient : Type :=
  DoubleCoset.Quotient (ofRat.range : Set (GL (Fin 2) (AdeleRing ℤ ℚ))) (adelicLevel U)

/-- Let `p` be a point of a set on which `GL₂(ℝ)` acts, with stabilizer `K_∞`. Two elements `x` and
`y` of `GL₂(𝔸)` have the same class in `GL₂(ℚ)\GL₂(𝔸)/K_∞U` exactly when some `γ ∈ GL₂(ℚ)` and
`u ∈ U` satisfy `y_∞ p = γ x_∞ p` and `y_f = γ x_f u`. -/
theorem mk_comap_stabilizer_prod_eq_mk_iff {X : Type*} [MulAction (GL (Fin 2) ℝ) X] (p : X)
    {x y : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    DoubleCoset.mk ofRat.range
          (((stabilizer (GL (Fin 2) ℝ) p).prod U).comap glEquiv.toMonoidHom) x =
        DoubleCoset.mk ofRat.range
          (((stabilizer (GL (Fin 2) ℝ) p).prod U).comap glEquiv.toMonoidHom) y ↔
      ∃ γ : GL (Fin 2) ℚ, ∃ u ∈ U,
        (glEquiv y).1 • p = GeneralLinearGroup.map (algebraMap ℚ ℝ) γ • (glEquiv x).1 • p ∧
          (glEquiv y).2 =
            GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * (glEquiv x).2 * u := by
  have hmem {k : GL (Fin 2) (AdeleRing ℤ ℚ)} :
      k ∈ ((stabilizer (GL (Fin 2) ℝ) p).prod U).comap glEquiv.toMonoidHom ↔
        (glEquiv k).1 • p = p ∧ (glEquiv k).2 ∈ U := Iff.rfl
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩
    obtain ⟨hk₁, hk₂⟩ := hmem.1 hk
    exact ⟨γ, _, hk₂, by simp [mul_smul, hk₁], by simp⟩
  · rintro ⟨γ, u, hu, h₁, h₂⟩
    refine ⟨_, ⟨γ, rfl⟩, (ofRat γ * x)⁻¹ * y, hmem.2 ⟨?_, ?_⟩, (mul_inv_cancel_left _ _).symm⟩
    · simp [mul_smul, h₁]
    · simpa [h₂, mul_assoc] using hu

/-- Two elements `x` and `y` of `GL₂(𝔸)` have the same class exactly when some `γ ∈ GL₂(ℚ)` and
`u ∈ U` satisfy `y_∞ i = γ x_∞ i` in `ℂ ∖ ℝ` and `y_f = γ x_f u`. -/
theorem adelicQuotient_mk_eq_mk_iff {x y : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    DoubleCoset.mk ofRat.range (adelicLevel U) x = DoubleCoset.mk ofRat.range (adelicLevel U) y ↔
      ∃ γ : GL (Fin 2) ℚ, ∃ u ∈ U,
        (glEquiv y).1 • UpperLowerHalfPlane.I =
            GeneralLinearGroup.map (algebraMap ℚ ℝ) γ • (glEquiv x).1 • UpperLowerHalfPlane.I ∧
          (glEquiv y).2 =
            GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * (glEquiv x).2 * u := by
  rw [adelicLevel, mk_comap_stabilizer_prod_eq_mk_iff]

/-- For every subgroup `K` of `GL₂(𝔸)`, the class of `γ x` in `GL₂(ℚ)\GL₂(𝔸)/K` is that of `x` for
`γ ∈ GL₂(ℚ)`. -/
@[simp]
theorem mk_ofRat_mul (K : Subgroup (GL (Fin 2) (AdeleRing ℤ ℚ))) (γ : GL (Fin 2) ℚ)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    DoubleCoset.mk ofRat.range K (ofRat γ * x) = DoubleCoset.mk ofRat.range K x :=
  DoubleCoset.mk_mem_mul (H := ofRat.range) ⟨ofRat γ, γ, rfl⟩ x

/-- Every class in `GL₂(ℚ)\GL₂(𝔸)/K_∞U` has a representative whose real component has positive
determinant. -/
theorem exists_det_pos_mk_eq (q : AdelicQuotient U) :
    ∃ x : GL (Fin 2) (AdeleRing ℤ ℚ), 0 < (glEquiv x).1.det.val ∧
      DoubleCoset.mk ofRat.range (adelicLevel U) x = q := by
  induction q using Quotient.inductionOn with | _ x
  obtain ⟨γ, hγ⟩ := exists_rat_det_mul_det_pos (glEquiv x).1
  exact ⟨ofRat γ * x, by simpa only [map_mul, glEquiv_ofRat, Prod.fst_mul,
    Units.val_mul, GeneralLinearGroup.val_det_map, eq_ratCast] using hγ,
    mk_ofRat_mul _ γ x⟩

/-! ### The homeomorphism with the level space -/

/-- For real components of positive determinant, the classes of `x` and `y` agree exactly when
`(x_∞ i, x_f)` and `(y_∞ i, y_f)` are related in `ℍ × GL₂(𝔸_f)`: a rational matrix carrying one
point of `ℍ` to another for the Möbius action has positive determinant. -/
theorem adelicQuotient_mk_eq_mk_iff_levelSetoid {x y : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hx : 0 < (glEquiv x).1.det.val) (hy : 0 < (glEquiv y).1.det.val) :
    DoubleCoset.mk ofRat.range (adelicLevel U) x = DoubleCoset.mk ofRat.range (adelicLevel U) y ↔
      levelSetoid U ((glEquiv x).1 • UpperHalfPlane.I, (glEquiv x).2)
        ((glEquiv y).1 • UpperHalfPlane.I, (glEquiv y).2) := by
  rw [adelicQuotient_mk_eq_mk_iff, levelSetoid_def, ← ofUpperHalfPlane_I,
    ← ofUpperHalfPlane_smul_of_det_pos hx, ← ofUpperHalfPlane_smul_of_det_pos hy]
  refine exists_congr fun γ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu, h₁, h₂⟩
    have hγ : 0 < (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ).det.val := by
      have h := (im_smul_pos_iff (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ)
        (ofUpperHalfPlane ((glEquiv x).1 • UpperHalfPlane.I))).1
          (by rw [← h₁, coe_ofUpperHalfPlane]; exact UpperHalfPlane.im_pos _)
      rw [coe_ofUpperHalfPlane] at h
      exact pos_of_mul_pos_left h (UpperHalfPlane.im_pos _).le
    refine ⟨(GeneralLinearGroup.map_mem_glpos_iff (algebraMap_mono ℝ)).1 ((mem_glpos _).2 hγ), u,
      hu, ofUpperHalfPlane_injective ?_, h₂⟩
    rw [h₁, ofUpperHalfPlane_smul_of_det_pos hγ]
  · rintro ⟨hγ, u, hu, h₁, h₂⟩
    refine ⟨u, hu, ?_, h₂⟩
    dsimp only at h₁
    rw [h₁, ofUpperHalfPlane_smul_of_det_pos ((mem_glpos _).1
      ((GeneralLinearGroup.map_mem_glpos_iff (algebraMap_mono ℝ)).2 hγ))]

variable (U) in
/-- The map `X_U → GL₂(ℚ)\GL₂(𝔸)/K_∞U` sending the class of `(x + i y, a)` to that of
`(!![y, x; 0, 1], a)`. -/
private def ofLevelSpace : LevelSpace U → AdelicQuotient U :=
  Quotient.lift (fun p ↦ DoubleCoset.mk ofRat.range (adelicLevel U)
    (glEquiv.symm (sectionGL (ofUpperHalfPlane p.1), p.2))) fun p q hpq ↦
      (adelicQuotient_mk_eq_mk_iff_levelSetoid
        (by simpa using det_sectionGL_ofUpperHalfPlane_pos p.1)
        (by simpa using det_sectionGL_ofUpperHalfPlane_pos q.1)).2 <| by
          simpa only [MulEquiv.apply_symm_apply, sectionGL_ofUpperHalfPlane_smul_I] using hpq

/-- `ofLevelSpace` sends the class of `(x_∞ i, x_f)` to that of `x` when `det x_∞ > 0`. -/
private theorem ofLevelSpace_mk {x : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hx : 0 < (glEquiv x).1.det.val) :
    ofLevelSpace U (Quotient.mk _ ((glEquiv x).1 • UpperHalfPlane.I, (glEquiv x).2)) =
      DoubleCoset.mk ofRat.range (adelicLevel U) x :=
  (adelicQuotient_mk_eq_mk_iff_levelSetoid
    (by simpa using det_sectionGL_ofUpperHalfPlane_pos _) hx).2 <| by
    simpa only [MulEquiv.apply_symm_apply, sectionGL_ofUpperHalfPlane_smul_I] using
      (levelSetoid U).refl _

private theorem continuous_ofLevelSpace : Continuous (ofLevelSpace U) :=
  ((DoubleCoset.isOpenQuotientMap_mk _ _).continuous.comp <| continuous_glEquiv_symm.comp <|
    (continuous_sectionGL.comp (continuous_ofUpperHalfPlane.comp continuous_fst)).prodMk
      continuous_snd).quotient_lift _

/- The image of an open set `W` is the image of the open set of `x ∈ GL₂(𝔸)` with `det x_∞ > 0` and
`(x_∞ i, x_f)` representing a point of `W`. -/
private theorem isOpenMap_ofLevelSpace : IsOpenMap (ofLevelSpace U) := by
  intro W hW
  have hact : Continuous fun x : GL (Fin 2) (AdeleRing ℤ ℚ) ↦
      (((glEquiv x).1 • UpperHalfPlane.I, (glEquiv x).2) :
        ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) := by
    fun_prop
  have hdet : Continuous fun x : GL (Fin 2) (AdeleRing ℤ ℚ) ↦ (glEquiv x).1.det.val :=
    Units.continuous_val.comp
      (GeneralLinearGroup.continuous_det.comp (continuous_fst.comp continuous_glEquiv))
  have key : ofLevelSpace U '' W = DoubleCoset.mk ofRat.range (adelicLevel U) ''
      ({x | 0 < (glEquiv x).1.det.val} ∩
        {x | Quotient.mk (levelSetoid U)
          ((glEquiv x).1 • UpperHalfPlane.I, (glEquiv x).2) ∈ W}) := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      induction w using Quotient.inductionOn with | _ p
      exact ⟨glEquiv.symm (sectionGL (ofUpperHalfPlane p.1), p.2),
        ⟨by simpa using det_sectionGL_ofUpperHalfPlane_pos p.1,
          by simpa [sectionGL_ofUpperHalfPlane_smul_I] using hw⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
      exact ⟨_, hxW, ofLevelSpace_mk hx⟩
  rw [key]
  exact (DoubleCoset.isOpenQuotientMap_mk _ _).isOpenMap _
    ((isOpen_lt continuous_const hdet).inter (hW.preimage (continuous_quotient_mk'.comp hact)))

private theorem bijective_ofLevelSpace : Function.Bijective (ofLevelSpace U) := by
  constructor
  · intro v w hvw
    induction v using Quotient.inductionOn with | _ p
    induction w using Quotient.inductionOn with | _ q
    refine Quotient.sound ?_
    simpa only [MulEquiv.apply_symm_apply, sectionGL_ofUpperHalfPlane_smul_I] using
      (adelicQuotient_mk_eq_mk_iff_levelSetoid
        (by simpa using det_sectionGL_ofUpperHalfPlane_pos p.1)
        (by simpa using det_sectionGL_ofUpperHalfPlane_pos q.1)).1 hvw
  · intro q
    obtain ⟨x, hx, rfl⟩ := exists_det_pos_mk_eq q
    exact ⟨_, ofLevelSpace_mk hx⟩

variable (U) in
/-- **The level space is the adelic double quotient.** For every subgroup `U` of `GL₂(𝔸_f)`, the
homeomorphism `GL₂(ℚ)\GL₂(𝔸)/K_∞U ≃ GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)`, for `K_∞ = ℝ^× SO(2)`, sending the
class of `(g_∞, g_f)` with `det g_∞ > 0` to the class of `(g_∞ i, g_f)`. -/
def adelicQuotientHomeomorph : AdelicQuotient U ≃ₜ LevelSpace U :=
  ((Equiv.ofBijective _ bijective_ofLevelSpace).toHomeomorphOfContinuousOpen
    continuous_ofLevelSpace isOpenMap_ofLevelSpace).symm

/-- `adelicQuotientHomeomorph` sends the class of `x` with `det x_∞ > 0` to the class of
`(x_∞ i, x_f)`. -/
theorem adelicQuotientHomeomorph_mk {x : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hx : 0 < (glEquiv x).1.det.val) :
    adelicQuotientHomeomorph U (DoubleCoset.mk ofRat.range (adelicLevel U) x) =
      Quotient.mk (levelSetoid U) ((glEquiv x).1 • UpperHalfPlane.I, (glEquiv x).2) := by
  rw [adelicQuotientHomeomorph, Homeomorph.symm_apply_eq]
  exact (ofLevelSpace_mk hx).symm

/-- `adelicQuotientHomeomorph` on an arbitrary class: if `γ ∈ GL₂(ℚ)` and `det γ · det x_∞ > 0`, the
class of `x` goes to the class of `(γ x_∞ i, γ x_f)`. The rational matrix acts on the finite
component as well. -/
theorem adelicQuotientHomeomorph_mk_of_rat (γ : GL (Fin 2) ℚ) {x : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hx : 0 < (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * (glEquiv x).1).det.val) :
    adelicQuotientHomeomorph U (DoubleCoset.mk ofRat.range (adelicLevel U) x) =
      Quotient.mk (levelSetoid U)
        ((GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * (glEquiv x).1) • UpperHalfPlane.I,
          GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * (glEquiv x).2) := by
  rw [← mk_ofRat_mul _ γ x, adelicQuotientHomeomorph_mk (by simpa using hx)]
  simp only [map_mul, glEquiv_ofRat, Prod.fst_mul, Prod.snd_mul]

/-- The inverse of `adelicQuotientHomeomorph` sends the class of `(g i, a)` to that of `(g, a)`, for
`g ∈ GL₂(ℝ)` of positive determinant. -/
theorem adelicQuotientHomeomorph_symm_mk_smul_I {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (adelicQuotientHomeomorph U).symm (Quotient.mk _ (g • UpperHalfPlane.I, a)) =
      DoubleCoset.mk ofRat.range (adelicLevel U) (glEquiv.symm (g, a)) := by
  rw [Homeomorph.symm_apply_eq, adelicQuotientHomeomorph_mk (by simpa using hg),
    MulEquiv.apply_symm_apply]

/-- The inverse of `adelicQuotientHomeomorph` sends the class of `(x + i y, a)` to that of
`(!![y, x; 0, 1], a)`. -/
@[simp]
theorem adelicQuotientHomeomorph_symm_mk (z : ℍ) (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (adelicQuotientHomeomorph U).symm (Quotient.mk _ (z, a)) =
      DoubleCoset.mk ofRat.range (adelicLevel U)
        (glEquiv.symm (sectionGL (ofUpperHalfPlane z), a)) := by
  rw [← adelicQuotientHomeomorph_symm_mk_smul_I (det_sectionGL_ofUpperHalfPlane_pos z),
    sectionGL_ofUpperHalfPlane_smul_I]

/-- `adelicQuotientHomeomorph` sends the class of `(!![y, x; 0, 1], a)` to that of `(x + i y, a)`,
for `y > 0`. -/
@[simp]
theorem adelicQuotientHomeomorph_mk_sectionGL (z : ℍ) (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    adelicQuotientHomeomorph U (DoubleCoset.mk ofRat.range (adelicLevel U)
        (glEquiv.symm (sectionGL (ofUpperHalfPlane z), a))) =
      Quotient.mk _ (z, a) := by
  rw [← adelicQuotientHomeomorph_symm_mk, Homeomorph.apply_symm_apply]

/-! ### Change of level and right translation -/

/-- **`adelicQuotientHomeomorph` commutes with change of level**: the map
`GL₂(ℚ)\GL₂(𝔸)/K_∞U' → GL₂(ℚ)\GL₂(𝔸)/K_∞U`, `[x] ↦ [x]`, corresponds to `levelMap`. -/
theorem adelicQuotientHomeomorph_quotientMapOfLERight (h : U' ≤ U) (q : AdelicQuotient U') :
    adelicQuotientHomeomorph U
        (DoubleCoset.quotientMapOfLERight ofRat.range (adelicLevel_mono h) q) =
      levelMap h (adelicQuotientHomeomorph U' q) := by
  obtain ⟨x, hx, rfl⟩ := exists_det_pos_mk_eq q
  rw [DoubleCoset.quotientMapOfLERight_apply_mk, adelicQuotientHomeomorph_mk hx,
    adelicQuotientHomeomorph_mk hx, levelMap_mk]

variable (U) in
/-- **Right translation** `GL₂(ℚ)\GL₂(𝔸)/K_∞U ≃ GL₂(ℚ)\GL₂(𝔸)/K_∞(h⁻¹Uh)` by `h ∈ GL₂(𝔸_f)`, sending
the class of `x` to that of `x h`. -/
def adelicTranslate (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    AdelicQuotient U ≃ₜ AdelicQuotient (U.map (MulAut.conj h⁻¹ : _ →* _)) :=
  DoubleCoset.quotientMulRightHomeomorph _ (ofFinite h) fun k ↦ by
    simp [Subgroup.mem_map, mul_assoc]

/-- Right translation by `h` sends the class of `x` to that of `x h`. -/
@[simp]
theorem adelicTranslate_mk (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    adelicTranslate U h (DoubleCoset.mk ofRat.range (adelicLevel U) x) =
      DoubleCoset.mk ofRat.range (adelicLevel _) (x * ofFinite h) :=
  DoubleCoset.quotientMulRightHomeomorph_apply_mk _ _ _ x

/-- The inverse of right translation by `h` sends the class of `x` to that of `x h⁻¹`. -/
@[simp]
theorem adelicTranslate_symm_mk (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    (adelicTranslate U h).symm (DoubleCoset.mk ofRat.range (adelicLevel _) x) =
      DoubleCoset.mk ofRat.range (adelicLevel U) (x * (ofFinite h)⁻¹) :=
  DoubleCoset.quotientMulRightHomeomorph_symm_apply_mk _ _ _ x

/-- **`adelicQuotientHomeomorph` commutes with right translation** by `GL₂(𝔸_f)`. -/
theorem adelicQuotientHomeomorph_adelicTranslate (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (q : AdelicQuotient U) :
    adelicQuotientHomeomorph _ (adelicTranslate U h q) =
      translate U h (adelicQuotientHomeomorph U q) := by
  obtain ⟨x, hx, rfl⟩ := exists_det_pos_mk_eq q
  rw [adelicTranslate_mk, adelicQuotientHomeomorph_mk (by simpa using hx),
    adelicQuotientHomeomorph_mk hx, translate_mk]
  simp

/-! ### The decomposition into quotients of the upper half-plane -/

/-- **The upper half-plane decomposition of the adelic quotient.** For open `U` and representatives
`rep c` of the double cosets `c ∈ GL₂(ℚ)^+\GL₂(𝔸_f)/U`, the disjoint union of the quotients
`Γ_{rep c,U}\ℍ` is homeomorphic to `GL₂(ℚ)\GL₂(𝔸)/K_∞U`. By `componentsEquiv` the index set is
`𝔸_f^×/ℚ_{>0} det U`. -/
def adelicComponentHomeomorph (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) :
    (Σ c : Components U, orbitRel.Quotient (componentGroupReal U (rep c)) ℍ) ≃ₜ
      AdelicQuotient U :=
  (componentHomeomorph hU rep hrep).trans (adelicQuotientHomeomorph U).symm

/-- `adelicComponentHomeomorph` followed by the homeomorphism onto the level space is
`componentHomeomorph`. -/
@[simp]
theorem adelicQuotientHomeomorph_adelicComponentHomeomorph
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c)
    (x : Σ c : Components U, orbitRel.Quotient (componentGroupReal U (rep c)) ℍ) :
    adelicQuotientHomeomorph U (adelicComponentHomeomorph hU rep hrep x) =
      componentHomeomorph hU rep hrep x :=
  (adelicQuotientHomeomorph U).apply_symm_apply _

/-- `adelicComponentHomeomorph` sends the orbit of `g i` in the component `c` to the class of
`(g, rep c)`, for `g ∈ GL₂(ℝ)` of positive determinant. -/
theorem adelicComponentHomeomorph_mk_smul_I
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) (c : Components U) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) :
    adelicComponentHomeomorph hU rep hrep ⟨c, Quotient.mk _ (g • UpperHalfPlane.I)⟩ =
      DoubleCoset.mk ofRat.range (adelicLevel U) (glEquiv.symm (g, rep c)) := by
  rw [adelicComponentHomeomorph, Homeomorph.trans_apply, componentHomeomorph_mk,
    adelicQuotientHomeomorph_symm_mk_smul_I hg]

/-- For compact open `U`, the space `GL₂(ℚ)\GL₂(𝔸)/K_∞U` is Hausdorff. -/
theorem t2Space_adelicQuotient (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    T2Space (AdelicQuotient U) :=
  have := t2Space_levelSpace hU hU'
  (adelicQuotientHomeomorph U).symm.t2Space

end AdelicExamples.GL2

end TauCeti
