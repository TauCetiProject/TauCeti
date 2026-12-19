/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Transporting algebraic endomorphisms along isomorphisms

A change of Weierstrass variables identifies algebraic endomorphism rings by conjugation
(`WeierstrassCurve.VariableChange.endRingEquiv`). This identification preserves degree,
including the zero endomorphism, and the scalar action on invariant differentials.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.
-/

public noncomputable section

namespace WeierstrassCurve.VariableChange

open TauCeti.Isogeny WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W W' : WeierstrassCurve.Affine F}
  [W.IsElliptic]

/-- A change of Weierstrass variables identifies algebraic endomorphism rings by conjugation. -/
def endRingEquiv (C : VariableChange F) (h : C • W = W') :
    letI : W'.IsElliptic := h ▸ (inferInstance : (C • W).IsElliptic)
    Hom W W ≃+* Hom W' W' := by
  letI : W'.IsElliptic := h ▸ (inferInstance : (C • W).IsElliptic)
  let f := Hom.ofIsogeny (variableChangeIsogeny C h)
  let g : Hom W' W := Hom.ofIsogeny
    (variableChangeIsogeny C⁻¹ (by rw [← h, inv_smul_smul]))
  have hgf : g.comp f = Hom.id W := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, ← Hom.id_def]
  have hfg : f.comp g = Hom.id W' := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.id_def]
    apply congrArg Hom.ofIsogeny
    simpa only [inv_inv] using variableChangeIsogeny_inv_comp C⁻¹
      (by rw [← h, inv_smul_smul]) (by simpa using h)
  exact
    { toFun a := f.comp (a.comp g)
      invFun b := g.comp (b.comp f)
      left_inv a := by simp only [Hom.comp_assoc, ← Hom.comp_assoc g f, hgf,
        Hom.id_comp, Hom.comp_id]
      right_inv b := by simp only [Hom.comp_assoc, ← Hom.comp_assoc f g, hfg,
        Hom.id_comp, Hom.comp_id]
      map_mul' a b := by
        simp only [Hom.mul_def, Hom.comp_assoc, ← Hom.comp_assoc g f, hgf, Hom.id_comp]
      map_add' a b := by rw [Hom.add_comp, Hom.comp_add] }

/-- The induced ring equivalence is conjugation by the isogenies of `C` and `C⁻¹`. -/
@[simp]
theorem endRingEquiv_apply (C : VariableChange F) (h : C • W = W') (a : Hom W W) :
    C.endRingEquiv h a = (Hom.ofIsogeny (variableChangeIsogeny C h)).comp
      (a.comp (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ (by rw [← h, inv_smul_smul])))) := (rfl)

/-- The inverse ring equivalence conjugates by `C⁻¹`. -/
@[simp]
theorem endRingEquiv_symm_apply (C : VariableChange F) (h : C • W = W') (b : Hom W' W') :
    letI : W'.IsElliptic := h ▸ (inferInstance : (C • W).IsElliptic)
    (C.endRingEquiv h).symm b =
      (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ (by rw [← h, inv_smul_smul]))).comp
        (b.comp (Hom.ofIsogeny (variableChangeIsogeny C h))) := (rfl)

/-- Conjugation by a change of Weierstrass variables preserves endomorphism degree. -/
theorem degree_endRingEquiv (C : VariableChange F) (h : C • W = W') (a : Hom W W) :
    (C.endRingEquiv h a).degree = a.degree := by
  simp only [endRingEquiv_apply, Hom.degree_comp, Hom.degree_ofIsogeny,
    degree_variableChangeIsogeny, mul_one, one_mul]

/-- Conjugation preserves the scalar by which an endomorphism acts on invariant differentials. -/
theorem pullbackDifferential_endRingEquiv_invariantDifferential
    (C : VariableChange F) (h : C • W = W') (a : Hom W W) {c : F}
    (hc : a.pullbackDifferential (invariantDifferential W) = c • invariantDifferential W) :
    (C.endRingEquiv h a).pullbackDifferential (invariantDifferential W') =
      c • invariantDifferential W' := by
  let : W'.IsElliptic := h ▸ (inferInstance : (C • W).IsElliptic)
  rcases a.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · have hc0 : c = 0 := smul_left_injective F (invariantDifferential_ne_zero W)
      (by simpa using hc.symm)
    simp [hc0]
  · rw [endRingEquiv_apply, Hom.ofIsogeny_comp_ofIsogeny,
      Hom.ofIsogeny_comp_ofIsogeny, Hom.pullbackDifferential_ofIsogeny]
    simpa using pullbackDifferential_variableChangeIsogeny_comp_eq_smul (C₁ := C) (C₂ := C) φ
      (by simpa using hc) (by rw [← h, inv_smul_smul]) h

end WeierstrassCurve.VariableChange
