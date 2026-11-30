/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.ToQuadraticForm
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.LinearAlgebra.QuadraticForm.TensorProduct
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Jacobson's theorem for Hermitian forms

Let `E/F` be a quadratic field extension of characteristic different from two, with nontrivial
conjugation `σ`. Half the trace of the diagonal values of a Hermitian form is a quadratic form on
the underlying base-field vector space (`TauCeti.SignedHermitianSpace.toQuadraticForm`). For this
conjugation it is regular and detects isotropy; see
`TauCeti/LinearAlgebra/SesquilinearForm/SignedHermitianSpace/ToQuadraticForm.lean`.

* `TauCeti.SignedHermitianSpace.equivalent_iff_toQuadraticForm_equivalent` (**Jacobson's
  theorem**): two finite-dimensional Hermitian spaces for `σ` are isometric exactly when their
  quadratic forms are.
* `TauCeti.SignedHermitianSpace.toQuadraticForm_equivalent_tmul`: for `E = F(√d)` with `d` a
  nonsquare of `F`, and a finite orthogonal basis of the Hermitian space with diagonal coefficients
  `a₁, …, aₙ ∈ F`, the quadratic form is isometric to the tensor product `⟨1, -d⟩ ⊗ ⟨a₁, …, aₙ⟩` of
  the norm form of `E/F` with the diagonal form.

The converse in Jacobson's theorem is proved by induction on the dimension: split off the line
spanned by an anisotropic vector `x` and by its image `y` under the quadratic isometry, which has
the same Hermitian value, and cancel the isometric quadratic forms of these lines by Witt
cancellation for quadratic forms, `TauCeti.equivalent_of_equivalent_prod`.

## Reference

N. Jacobson, *A note on Hermitian forms*, Bull. Amer. Math. Soc. 46 (1940), 264–268.
-/

public section

open Module QuadraticMap

namespace TauCeti.SignedHermitianSpace

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
  [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]
  (H : SignedHermitianSpace E V (σ : E →+* E) 1) [Algebra.IsQuadraticExtension F E]

section Jacobson

variable [NeZero (2 : F)]

open Submodule in
/-- If the quadratic forms of two Hermitian spaces are isometric and two anisotropic lines have
equal Hermitian values, the quadratic forms of their orthogonal complements are isometric, by
Witt cancellation of the isometric lines. -/
private theorem equivalent_toQuadraticForm_orthogonalBilin
    (H' : SignedHermitianSpace E W (σ : E →+* E) 1) (hσ : σ ≠ 1) {x : V} {y : W}
    (hx : H.form x x ≠ 0) (hy : H'.form y y ≠ 0) (hxy : H.form x x = H'.form y y)
    (hc : (H.form.domRestrict₁₂ ((E ∙ x).orthogonalBilin H.form)
      ((E ∙ x).orthogonalBilin H.form)).SeparatingLeft)
    (hc' : (H'.form.domRestrict₁₂ ((E ∙ y).orthogonalBilin H'.form)
      ((E ∙ y).orthogonalBilin H'.form)).SeparatingLeft)
    (hq : (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm) :
    ((H.restrict ((E ∙ x).orthogonalBilin H.form) hc).toQuadraticForm (F := F)).Equivalent
      (H'.restrict ((E ∙ y).orthogonalBilin H'.form) hc').toQuadraticForm := by
  have := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F E hσ
  let _ : RingHomSurjective (σ : E →+* E) := ⟨σ.surjective⟩
  have hl := H.separatingLeft_domRestrict_span_singleton hx
  have hl' := H'.separatingLeft_domRestrict_span_singleton hy
  have hprod := (H.equivalent_restrict_prod_orthogonalBilin hl).toQuadraticForm.symm.trans
    (hq.trans (H'.equivalent_restrict_prod_orthogonalBilin hl').toQuadraticForm)
  rw [toQuadraticForm_prod, toQuadraticForm_prod] at hprod
  have hcancel := hprod.trans
    ((H.equivalent_restrict_span_singleton H' hx hy hxy).symm.toQuadraticForm.prod
      (QuadraticMap.Equivalent.refl _))
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  let _ : FiniteDimensional F (E ∙ x) := FiniteDimensional.trans F E (E ∙ x)
  exact TauCeti.equivalent_of_equivalent_prod
    (H.restrict (E ∙ x) hl).nondegenerate_toQuadraticForm hcancel

/-- A Hermitian space whose quadratic form is isometric to that of a finite-dimensional Hermitian
space is finite-dimensional. -/
private theorem finiteDimensional_of_toQuadraticForm_equivalent [FiniteDimensional E V]
    {H' : SignedHermitianSpace E W (σ : E →+* E) 1}
    (h : (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm) : FiniteDimensional E W := by
  obtain ⟨e⟩ := h
  have : FiniteDimensional F V := FiniteDimensional.trans F E V
  have : FiniteDimensional F W := e.toLinearEquiv.finiteDimensional
  exact Module.Finite.of_restrictScalars_finite F E W

open Submodule in
/-- **Jacobson's theorem.** Let `E/F` be a quadratic extension of characteristic different from
two with nontrivial conjugation `σ`. Two Hermitian spaces for `σ`, the first finite-dimensional,
are isometric exactly when their quadratic forms are isometric. The forward direction is
`TauCeti.SignedHermitianSpace.Equivalent.toQuadraticForm`; the converse splits off anisotropic
lines and cancels them with Witt cancellation for quadratic forms,
`TauCeti.equivalent_of_equivalent_prod`. -/
theorem equivalent_iff_toQuadraticForm_equivalent [FiniteDimensional E V]
    (H' : SignedHermitianSpace E W (σ : E →+* E) 1) (hσ : σ ≠ 1) :
    H.Equivalent H' ↔ (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm := by
  refine ⟨Equivalent.toQuadraticForm, ?_⟩
  suffices ∀ n, finrank E V = n →
      (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm → H.Equivalent H' from
    this _ rfl
  intro n hn
  induction n generalizing V W with
  | zero =>
    intro h
    have := H.finiteDimensional_of_toQuadraticForm_equivalent h
    obtain ⟨e⟩ := h
    have hdim := e.toLinearEquiv.finrank_eq
    rw [Algebra.IsQuadraticExtension.finrank_eq_two_mul_finrank F E V,
      Algebra.IsQuadraticExtension.finrank_eq_two_mul_finrank F E W] at hdim
    have := (Module.finrank_zero_iff (R := E) (M := V)).mp hn
    refine IsometryEquiv.equivalent ⟨LinearEquiv.ofFinrankEq V W (by omega), fun x y ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  | succ n ih =>
    rintro ⟨e⟩
    have hmove : ∃ z, σ z ≠ z := by
      by_contra! h
      exact hσ (AlgEquiv.ext h)
    let _ : RingHomSurjective (σ : E →+* E) := ⟨σ.surjective⟩
    obtain ⟨b, _, hb⟩ := H.exists_isOrthoᵢ_basis hmove
    let x := b ⟨0, by omega⟩
    let y := e x
    have hx : H.form x x ≠ 0 := hb _
    have hxy : H.form x x = H'.form y y := by
      rw [← H.algebraMap_toQuadraticForm hσ x, ← H'.algebraMap_toQuadraticForm hσ y,
        e.map_app x]
    have hy : H'.form y y ≠ 0 := hxy ▸ hx
    have hl := H.separatingLeft_domRestrict_span_singleton hx
    have hl' := H'.separatingLeft_domRestrict_span_singleton hy
    have hsplit := H.equivalent_restrict_prod_orthogonalBilin hl
    have hdim : finrank E V = finrank E ((E ∙ x) × (E ∙ x).orthogonalBilin H.form) :=
      hsplit.nonempty.some.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_span_singleton (b.ne_zero _)] at hdim
    have hB := H.equivalent_toQuadraticForm_orthogonalBilin H' hσ hx hy hxy
      (H.separatingLeft_domRestrict_orthogonalBilin hl)
      (H'.separatingLeft_domRestrict_orthogonalBilin hl') ⟨e⟩
    exact hsplit.trans (((H.equivalent_restrict_span_singleton H' hx hy hxy).prod
      (ih _ _ (by omega) hB)).trans (H'.equivalent_restrict_prod_orthogonalBilin hl').symm)

end Jacobson

/-! ### The tensor-product model -/

/-- For `s` with `σ s = -s`, the restriction-of-scalars basis `b i, s • b i` of a Hermitian
orthogonal basis `b` is orthogonal for the polar form of the quadratic form: the mixed values
`Tr (s h (b i) (b i))` vanish because `s h (b i) (b i)` is negated by `σ`. -/
private theorem isOrthoᵢ_associated_toQuadraticForm_smulTower [Invertible (2 : F)] (hσ : σ ≠ 1)
    {s : E} (hs' : s ∉ Set.range (algebraMap F E)) (hsneg : σ s = -s)
    {ι : Type*} (b : Basis ι E V) (hb : H.form.IsOrthoᵢ b) :
    (associated (H.toQuadraticForm (F := F))).IsOrthoᵢ
      ((quadraticExtensionBasis F E hs'
        (Algebra.IsQuadraticExtension.finrank_eq_two F E)).smulTower b) := by
  have := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F E hσ
  rw [LinearMap.isOrthoᵢ_def]
  rintro ⟨r, i⟩ ⟨t, j⟩ hne
  rw [H.associated_toQuadraticForm, LinearMap.smul_apply, LinearMap.smul_apply,
    H.traceForm_apply _ σ.commutes]
  simp only [Basis.smulTower_apply, LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    have hrt : r ≠ t := fun h ↦ hne (Prod.ext h rfl)
    have hfixed : σ (H.form (b i) (b i)) = H.form (b i) (b i) := by
      simpa using H.apply_form_self (b i)
    have ht : Algebra.trace F E (s * H.form (b i) (b i)) = 0 :=
      Algebra.trace_eq_zero_of_apply_eq_neg hσ
        (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ)
        (by rw [map_mul, hsneg, hfixed, neg_mul])
    have ht' : Algebra.trace F E (σ s * H.form (b i) (b i)) = 0 := by
      rw [hsneg, neg_mul, map_neg, ht, neg_zero]
    fin_cases r <;> fin_cases t
    · exact (hrt rfl).elim
    · simp [Fin.mk_one, mul_comm, ht]
    · simp [Fin.mk_one, ht']
    · exact (hrt rfl).elim
  · simp [hb hij]

/-- For `s ^ 2 = d` with `s ∉ F`, the quadratic form takes the value `a i` on `b i` and the value
`N(s) a i = -d * a i` on `s • b i`. -/
private theorem toQuadraticForm_smulTower [NeZero (2 : F)] (hσ : σ ≠ 1) {d : F} {s : E}
    (hs' : s ∉ Set.range (algebraMap F E)) (hs : s ^ 2 = algebraMap F E d)
    {ι : Type*} (b : Basis ι E V) (a : ι → F)
    (ha : ∀ i, H.form (b i) (b i) = algebraMap F E (a i)) (p : Fin 2 × ι) :
    H.toQuadraticForm (F := F) ((quadraticExtensionBasis F E hs'
        (Algebra.IsQuadraticExtension.finrank_eq_two F E)).smulTower b p) =
      ![1, -d] p.1 * a p.2 := by
  obtain ⟨r, i⟩ := p
  apply (algebraMap F E).injective
  rw [H.algebraMap_toQuadraticForm hσ, map_mul]
  simp only [Basis.smulTower_apply, LinearMap.map_smulₛₗ₂, map_smul, ha, smul_eq_mul]
  fin_cases r
  · simp
  · simp only [Fin.mk_one, quadraticExtensionBasis_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      RingHom.coe_coe]
    rw [← mul_assoc, ← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ,
      Algebra.IsQuadraticExtension.norm_eq_neg_of_sq_eq hs' hs]

/-- **The tensor-product model.** Let `E = F(√d)` for a nonsquare `d` of `F`, so that `s ^ 2 = d`,
and let `σ` be the nontrivial conjugation. If a Hermitian space has a finite orthogonal basis `b`
with diagonal coefficients `a i ∈ F`, its quadratic form is isometric to `⟨1, -d⟩ ⊗ ⟨a₁, …, aₙ⟩`,
the tensor product of the norm form of `E/F` in the basis `1, s` with the diagonal form. -/
theorem toQuadraticForm_equivalent_tmul [Invertible (2 : F)] (hσ : σ ≠ 1)
    {d : F} (hd : ¬IsSquare d) {s : E} (hs : s ^ 2 = algebraMap F E d)
    {ι : Type*} [Fintype ι] (b : Basis ι E V) (hb : H.form.IsOrthoᵢ b)
    (a : ι → F) (ha : ∀ i, H.form (b i) (b i) = algebraMap F E (a i)) :
    (H.toQuadraticForm (F := F)).Equivalent
      (QuadraticForm.tmul (weightedSumSquares F ![1, -d]) (weightedSumSquares F a)) := by
  classical
  have hs' := TauCeti.notMem_range_algebraMap_of_sq_eq_of_not_isSquare hd hs
  have hsneg : σ s = -s := by
    have h := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ s
    rw [Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hs' hs, map_zero, add_comm] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  let v := (quadraticExtensionBasis F E hs'
    (Algebra.IsQuadraticExtension.finrank_eq_two F E)).smulTower b
  let t := (Pi.basisFun F (Fin 2)).tensorProduct (Pi.basisFun F ι)
  let T := QuadraticForm.tmul (weightedSumSquares F ![1, -d]) (weightedSumSquares F a)
  -- Both forms are diagonal, with the same coefficients, in the bases `v` and `t`.
  have hrepr : (H.toQuadraticForm (F := F)).basisRepr v = T.basisRepr t := by
    rw [basisRepr_eq_of_iIsOrtho _ _
        (H.isOrthoᵢ_associated_toQuadraticForm_smulTower hσ hs' hsneg b hb),
      QuadraticForm.basisRepr_tmul_tensorProduct
        (isOrthoᵢ_associated_weightedSumSquares _) (isOrthoᵢ_associated_weightedSumSquares _)]
    simp only [H.toQuadraticForm_smulTower hσ hs' hs b a ha, Pi.basisFun_apply,
      weightedSumSquares_apply_single, smul_eq_mul, mul_one]
  exact ⟨((H.toQuadraticForm (F := F)).isometryEquivBasisRepr v).trans
    (hrepr.symm ▸ (T.isometryEquivBasisRepr t).symm)⟩

end TauCeti.SignedHermitianSpace
