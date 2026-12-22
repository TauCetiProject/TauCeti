/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.StrongApproximation
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The components of the adelic quotients for `GL₂` over `ℚ`

For an open subgroup `U` of `GL₂(𝔸_f)`, the components of `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U` are indexed by
the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U` (`TauCeti.AdelicExamples.GL2.Components`). Strong
approximation for `SL₂` shows that the determinant classifies them: it induces a bijection

`GL₂(ℚ)^+\GL₂(𝔸_f)/U ≃ 𝔸_f^×/ℚ_{>0} det U`.

Since `𝔸_f^× = ℚ_{>0} Ô^×`, there is a single component, `GL₂(𝔸_f) = GL₂(ℚ)^+ U`, as soon as `det U`
contains the everywhere-integral units `Ô^×`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.ratPos`: the subgroup `GL₂(ℚ)^+` of `GL₂(𝔸_f)`.
* `TauCeti.AdelicExamples.GL2.Components U`: the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U`.
* `TauCeti.AdelicExamples.GL2.ideleRatPos`: the subgroup `ℚ_{>0}` of `𝔸_f^×`.
* `TauCeti.AdelicExamples.GL2.componentsEquiv`: the bijection `Components U ≃ 𝔸_f^×/ℚ_{>0} det U`
  induced by the determinant, for open `U`.

## Main results

* `TauCeti.AdelicExamples.GL2.mk_eq_mk_iff_det`: two elements lie in the same double coset exactly
  when their determinants agree modulo `ℚ_{>0} det U`.
* `TauCeti.AdelicExamples.GL2.subsingleton_components`,
  `TauCeti.AdelicExamples.GL2.exists_glpos_mul_eq`: a single component when `Ô^× ⊆ det U`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped MatrixGroups

namespace TauCeti

namespace AdelicExamples.GL2

/-- The group `GL₂(ℚ)^+` of rational matrices of positive determinant, embedded diagonally in
`GL₂(𝔸_f)`. -/
def ratPos : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
  (GLPos (Fin 2) ℚ).map (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)))

/-- An element of `GL₂(𝔸_f)` lies in `ratPos` exactly when it is the diagonal image of a rational
matrix of positive determinant. -/
@[simp]
theorem mem_ratPos_iff {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    g ∈ ratPos ↔ ∃ q ∈ GLPos (Fin 2) ℚ,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q = g :=
  Subgroup.mem_map

/-- The components of the adelic quotient of level `U`: the double cosets
`GL₂(ℚ)^+\GL₂(𝔸_f)/U`. -/
abbrev Components (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) : Type :=
  DoubleCoset.Quotient (ratPos : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) U

/-- The group `ℚ_{>0}` of positive rational numbers, embedded diagonally in the finite ideles
`𝔸_f^×`. -/
def ideleRatPos : Subgroup (FiniteAdeleRing ℤ ℚ)ˣ :=
  (Units.posSubgroup ℚ).map (unitEmbedding ℤ ℚ)

/-- A finite idele lies in `ideleRatPos` exactly when it is a positive rational number. -/
@[simp]
theorem mem_ideleRatPos_iff {x : (FiniteAdeleRing ℤ ℚ)ˣ} :
    x ∈ ideleRatPos ↔ ∃ q : ℚˣ, 0 < (q : ℚ) ∧ unitEmbedding ℤ ℚ q = x :=
  Subgroup.mem_map

/-- The determinant of the diagonal image of a rational matrix. -/
theorem det_map_algebraMap (q : GL (Fin 2) ℚ) :
    GeneralLinearGroup.det
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q) =
      unitEmbedding ℤ ℚ (GeneralLinearGroup.det q) :=
  GeneralLinearGroup.map_det _ _

/-- Every finite idele of `ℚ` is a positive rational number times an everywhere-integral unit:
`ℚ_{>0} Ô^× = 𝔸_f^×`. -/
theorem ideleRatPos_sup_integralUnits : ideleRatPos ⊔ integralUnits ℤ ℚ = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  obtain ⟨q, hq, ε, hε⟩ := exists_pos_eq_algebraMap_mul_integralAdeles a
  have ha : a = unitEmbedding ℤ ℚ (Units.mk0 q hq.ne') *
      Units.map ((integralAdeles ℤ ℚ).val.toRingHom : integralAdeles ℤ ℚ →* _) ε := Units.ext hε
  rw [ha]
  refine Subgroup.mul_mem_sup (mem_ideleRatPos_iff.2 ⟨_, hq, rfl⟩) ?_
  rw [← range_units_map_val_eq_integralUnits]
  exact ⟨ε, rfl⟩

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-- **Strong approximation in a double coset.** For open `U`, two elements of `GL₂(𝔸_f)` with the
same determinant differ by an element of `SL₂(ℚ)` on the left and one of `U` on the right. -/
theorem exists_specialLinearGroup_mul_mul_eq
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    {g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hgh : GeneralLinearGroup.det g = GeneralLinearGroup.det h) :
    ∃ γ : SL(2, ℚ), ∃ u ∈ U,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ.toGL * g * u = h := by
  -- `h g⁻¹` has determinant `1`; approximate it modulo the open subgroup `gUg⁻¹`.
  obtain ⟨s, hs⟩ : h * g⁻¹ ∈ (SpecialLinearGroup.toGL (n := Fin 2)
      (R := FiniteAdeleRing ℤ ℚ)).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul, map_inv, hgh,
      mul_inv_cancel]
  have hV : IsOpen ((U.map (MulAut.conj g).toMonoidHom).comap
      (SpecialLinearGroup.toGL (n := Fin 2) (R := FiniteAdeleRing ℤ ℚ)) :
        Set (SpecialLinearGroup (Fin 2) (FiniteAdeleRing ℤ ℚ))) :=
    ((Subgroup.isOpen_map_conj_iff g).2 hU).preimage SpecialLinearGroup.continuous_toGL
  obtain ⟨γ, v, hv, hγv⟩ := exists_specialLinearGroup_map_mul_eq hV s
  obtain ⟨u, hu, huv⟩ := Subgroup.mem_comap.1 hv
  have hγ : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ.toGL =
      SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ) := by
    ext i j
    simp
  refine ⟨γ, u, hu, ?_⟩
  rw [← mul_left_inj g⁻¹, ← hs, ← hγv, map_mul, ← huv, hγ]
  simp [mul_assoc]

/-- **The determinant classifies the components.** For open `U`, two elements of `GL₂(𝔸_f)` lie in
the same double coset of `GL₂(ℚ)^+` and `U` exactly when their determinants agree modulo
`ℚ_{>0} det U`. -/
theorem mk_eq_mk_iff_det (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    {g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    DoubleCoset.mk ratPos U g = DoubleCoset.mk ratPos U h ↔
      (GeneralLinearGroup.det g)⁻¹ * GeneralLinearGroup.det h ∈
        ideleRatPos ⊔ U.map GeneralLinearGroup.det := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨_, hq', u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := mem_ratPos_iff.1 hq'
    rw [map_mul, map_mul, det_map_algebraMap, mul_right_comm, mul_comm, mul_inv_cancel_right]
    exact Subgroup.mul_mem_sup (mem_ideleRatPos_iff.2 ⟨_, hq, rfl⟩) (Subgroup.mem_map_of_mem _ hu)
  · intro hgh
    obtain ⟨_, hq', _, ⟨u, hu, rfl⟩, hqu⟩ := Subgroup.mem_sup.1 hgh
    obtain ⟨q, hq, rfl⟩ := mem_ideleRatPos_iff.1 hq'
    -- After multiplication by `diag(q, 1)` and `u` the determinants agree.
    let d : GL (Fin 2) ℚ := GeneralLinearGroup.diagonal ![q, 1]
    have hd : GeneralLinearGroup.det d = q := by
      ext
      simp [d]
    obtain ⟨γ, w, hw, hγw⟩ := exists_specialLinearGroup_mul_mul_eq hU
      (g := GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) d * g * u) (h := h) <| by
        rw [map_mul, map_mul, det_map_algebraMap, hd, mul_right_comm, hqu, mul_comm,
          mul_inv_cancel_left]
    refine ⟨_, mem_ratPos_iff.2 ⟨γ.toGL * d, ?_, rfl⟩, u * w, mul_mem hu hw, ?_⟩
    · rw [mem_glpos, map_mul, hd]
      simpa using hq
    · rw [← hγw, map_mul]
      simp only [mul_assoc]

/-- **The components are indexed by the ideles modulo `ℚ_{>0} det U`.** For an open subgroup `U` of
`GL₂(𝔸_f)` the determinant induces a bijection from the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U` to
`𝔸_f^×/ℚ_{>0} det U`. -/
def componentsEquiv (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    Components U ≃ (FiniteAdeleRing ℤ ℚ)ˣ ⧸ (ideleRatPos ⊔ U.map GeneralLinearGroup.det) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ (GeneralLinearGroup.det g : _ ⧸ (ideleRatPos ⊔ U.map _)))
      fun _ _ h ↦ QuotientGroup.eq.2 ((mk_eq_mk_iff_det hU).1 (Quotient.sound h))) <| by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact (mk_eq_mk_iff_det hU).2 (QuotientGroup.eq.1 hgh)
    · rintro ⟨x⟩
      obtain ⟨g, rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) x
      exact ⟨DoubleCoset.mk ratPos U g, rfl⟩

/-- The bijection `componentsEquiv` sends the double coset of `g` to the class of `det g`. -/
@[simp]
theorem componentsEquiv_mk (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    componentsEquiv hU (DoubleCoset.mk ratPos U g) = (GeneralLinearGroup.det g : _ ⧸ _) :=
  (rfl)

/-- **A single component.** If `U` is open and `det U` contains the everywhere-integral units, then
`GL₂(ℚ)^+\GL₂(𝔸_f)/U` has only one element. -/
theorem subsingleton_components (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det) : Subsingleton (Components U) := by
  refine ⟨?_⟩
  rintro ⟨g⟩ ⟨h⟩
  refine (mk_eq_mk_iff_det hU).2 ?_
  rw [eq_top_iff.2 (ideleRatPos_sup_integralUnits.symm.le.trans (sup_le_sup_left hdet _))]
  exact Subgroup.mem_top _

/-- **`GL₂(𝔸_f) = GL₂(ℚ)^+ U`** for every open subgroup `U` whose determinants contain the
everywhere-integral units, for instance `GL₂(Ô)`, `K₀(N)` and `K₁(N)`. -/
theorem exists_glpos_mul_eq (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ∃ q ∈ GLPos (Fin 2) ℚ, ∃ u ∈ U,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * u = g := by
  have := subsingleton_components hU hdet
  obtain ⟨_, hq', u, hu, h⟩ := DoubleCoset.eq.1
    (Subsingleton.elim (DoubleCoset.mk ratPos U 1) (DoubleCoset.mk ratPos U g))
  obtain ⟨q, hq, rfl⟩ := mem_ratPos_iff.1 hq'
  exact ⟨q, hq, u, hu, by rw [h, mul_one]⟩

end AdelicExamples.GL2

end TauCeti
