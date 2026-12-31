/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.NumberTheory.ModularForms.VectorValued.InputDatum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.NumberTheory.ModularForms.PrincipalParts.Unitary

/-!
# A classification relative to a catalogue with one entry

Consider the input data of rank one and weight zero with trivial representation, whose
normalization asks that no exponent with negative real part occurs and that the coefficient at
exponent zero is not zero. Such a datum has any nonzero number as eigenbasis and any integer as
exponent. All of them have a transport to the one with eigenbasis `1` and exponent `0`, for which
the normalized forms are the nonzero constants. Hence the normalized forms for all these data are
classified by one representative, the constant `1`, up to transport and the scaling action of `ℂˣ`.
-/

open Matrix TauCeti.PrincipalPartsOfVectorValuedModularForms TauCeti.VectorValuedModularForm
open scoped ComplexOrder MatrixGroups UpperHalfPlane

public noncomputable section

namespace TauCeti.Examples.RankOneInputDatum

/-- No exponent with negative real part, and a nonzero coefficient at exponent zero. -/
def regular (x : ℂ) : Set (Fin 1 → ℂ) := {v | (x.re < 0 → v = 0) ∧ (x = 0 → v ≠ 0)}

/-- The data of rank one and weight zero with trivial representation and this normalization. -/
def Allowed (d : InputDatum (Fin 1)) : Prop :=
  d.rep = 1 ∧ d.weight = 0 ∧ d.space = ⊤ ∧ d.normalization = regular

/-- The entry with eigenbasis `1` and exponent `0`. -/
def entry : InputDatum (Fin 1) where
  rep := 1
  weight := 0
  space := ⊤
  space_mem_invtSubmodule := by
    simp [Representation.mem_invtSubmodule]
  space_le_eigenspace v _ := by simp [Representation.ofGL_apply]
  basis := 1
  exponent := 0
  inv_basis_mul_mul_basis := by simp
  normalization := regular

/-- An invertible matrix preserves the normalization. -/
private theorem image_regular (P : GL (Fin 1) ℂ) (x : ℂ) :
    ((P : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ ·) '' regular x = regular x := by
  have h0 (Q : GL (Fin 1) ℂ) (v : Fin 1 → ℂ) :
      (Q : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v = 0 ↔ v = 0 :=
    (mulVec_injective_of_isUnit Q.isUnit).eq_iff' (mulVec_zero _)
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [regular, h0] using hu
  · intro hv
    exact ⟨(P⁻¹ : GL (Fin 1) ℂ) *ᵥ v,
      by simpa only [regular, Set.mem_ofPred_eq, ne_eq, h0] using hv,
      GeneralLinearGroup.mulVec_inv_mulVec P v⟩

private theorem exists_transport {d : InputDatum (Fin 1)} (h : Allowed d) :
    Nonempty (d.Transport entry) :=
  ⟨{ toGL := 1
     weight_eq := h.2.1
     semiconjBy_S := by simp [h.1, entry]
     semiconjBy_T := by simp [h.1, entry]
     map_space := by simp [h.2.2.1, entry]
     image_normalization := fun x ↦ by simp [h.2.2.2, entry] }⟩

private theorem allowed_of_transport {d : InputDatum (Fin 1)} (w : d.Transport entry) :
    Allowed d := by
  refine ⟨MonoidHom.ker_eq_top_iff.1 (w.ker_rep_eq.trans MonoidHom.ker_one), w.weight_eq, ?_, ?_⟩
  · rw [← w.symm.map_space]
    simpa [entry] using LinearMap.range_eq_top.2
      (mulVec_surjective_iff_isUnit.2 w.symm.toGL.isUnit)
  · funext x
    rw [← w.symm.image_normalization]
    exact image_regular _ x

/-- The constant `1`. -/
def oneForm : entry.forms :=
  ⟨fun _ ↦ 1, InputDatum.mem_forms_iff.2
    ⟨isVectorWeakForm_const (ρ := 1) fun _ ↦ by simp, fun _ ↦ Submodule.mem_top⟩⟩

/-- With eigenbasis `1`, the coefficient vector at an integer exponent. -/
private theorem exponentCoeff_one_zero (F : ℍ → Fin 1 → ℂ) (n : ℤ) (j : Fin 1) :
    exponentCoeff 1 0 F n j = gaugeCoeff 0 F j n := by
  simpa using exponentCoeff_one_add_intCast 0 F j n

private theorem exponentCoeff_const (v : Fin 1 → ℂ) (x : ℂ) :
    exponentCoeff 1 0 (fun _ : ℍ ↦ v) x = if x = 0 then v else 0 := by
  funext j
  by_cases hx : ∃ n : ℤ, (n : ℂ) = x
  · obtain ⟨n, rfl⟩ := hx
    rw [exponentCoeff_one_zero, gaugeCoeff_zero_const]
    split_ifs <;> simp_all
  · push Not at hx
    have h := inv_mulVec_exponentCoeff_eq_zero (r := 0) 1 (fun _ : ℍ ↦ v) (j := j) (x := x)
      (by simpa using hx)
    rw [ite_eq_right fun h0 ↦ hx 0 (by simp [h0])]
    simpa using h

private theorem isNormalized_entry_iff_forall (F : ℍ → Fin 1 → ℂ) :
    entry.IsNormalized F ↔ ∀ x, exponentCoeff 1 0 F x ∈ regular x :=
  InputDatum.isNormalized_iff

/-- The normalized forms of the entry are the nonzero constants. -/
theorem isNormalized_entry_iff (F : entry.forms) :
    entry.IsNormalized F ↔ ∃ _ : Unit, ∃ g : ℂˣ, F = g • oneForm := by
  constructor
  · intro h
    have hF : IsVectorWeakForm 0 1 (F : ℍ → Fin 1 → ℂ) := (InputDatum.mem_forms_iff.1 F.property).1
    let v := exponentCoeff 1 0 (F : ℍ → Fin 1 → ℂ) 0
    have hv : v ≠ 0 := ((isNormalized_entry_iff_forall _).1 h 0).2 rfl
    have hFv : (F : ℍ → Fin 1 → ℂ) = fun _ ↦ v := by
      refine hF.eq_of_gaugeCoeff_eq (isVectorWeakForm_const fun _ ↦ by simp) le_rfl
        isExponent_one_zero Matrix.PosDef.one (fun _ ↦ by simp) fun j n hn ↦ ?_
      rw [gaugeCoeff_zero_const, ← exponentCoeff_one_zero]
      have hn' : n ≤ 0 := by simpa using hn
      rcases hn'.lt_or_eq with hn | rfl
      · have h0 := ((isNormalized_entry_iff_forall _).1 h n).1 (by simpa using hn)
        rw [ite_eq_right hn.ne]
        exact congrFun h0 j
      · simp [v]
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by rw [Subsingleton.elim j 0, h0]; rfl)
    refine ⟨(), Units.mk0 (v 0) hv0, Subtype.ext ?_⟩
    rw [hFv]
    funext τ j
    simp [oneForm, Units.smul_def, Subsingleton.elim j 0]
  · rintro ⟨-, g, rfl⟩
    refine (isNormalized_entry_iff_forall _).2 fun x ↦ ?_
    have : ((g • oneForm : entry.forms) : ℍ → Fin 1 → ℂ) = fun _ _ ↦ (g : ℂ) := by
      funext τ j
      simp [oneForm, Units.smul_def]
    rw [this, exponentCoeff_const]
    refine ⟨fun hx ↦ ite_eq_right fun h0 ↦ by simp [h0] at hx, fun hx ↦ ?_⟩
    rw [ite_eq_left hx]
    exact fun h ↦ g.ne_zero (congrFun h 0)

/-- The classification of the normalized forms for all these data. -/
theorem allowed_and_isNormalized_iff_exists (d : InputDatum (Fin 1)) (F : d.forms) :
    Allowed d ∧ d.IsNormalized F ↔
      ∃ _ : Unit, ∃ w : d.Transport entry, ∃ _ : Unit, ∃ g : ℂˣ, w.formsEquiv F = g • oneForm :=
  InputDatum.allowed_and_isNormalized_iff (catalogue := fun _ : Unit ↦ entry)
    (G := fun _ ↦ ℂˣ) (fun _ _ ↦ oneForm) (fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩)
    (fun _ h ↦ ⟨(), exists_transport h⟩) (fun w _ ↦ allowed_of_transport w)
    (fun _ F ↦ isNormalized_entry_iff F) d F

end TauCeti.Examples.RankOneInputDatum
