/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.SkewHermitian
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Jacobson's theorem for Hermitian forms

Over a separable quadratic field extension of characteristic different from two, the diagonal
values of a Hermitian form define a quadratic form on the underlying base-field vector space.
The quadratic form is regular, detects isotropy, and determines the Hermitian isometry class.
In a square-root basis of the extension, its model is the tensor product of the norm plane with
the diagonal form on the Hermitian coefficients.

## Reference

N. Jacobson, *A note on Hermitian forms*, Bull. Amer. Math. Soc. 46 (1940), 264–268.
-/

public section

open Module QuadraticMap

namespace TauCeti.SignedHermitianSpace

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
  [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]

/-- The quadratic form of an ordinary Hermitian space on the underlying base-field space,
defined by half the field trace of the Hermitian form on the diagonal. For a quadratic extension
with nontrivial conjugation `σ`, `algebraMap_toQuadraticForm` shows that its values map to the
Hermitian diagonal values. -/
noncomputable def toQuadraticForm [NeZero (2 : F)]
    (H : SignedHermitianSpace E V (σ : E →+* E) 1) :
    QuadraticForm F V :=
  letI := invertibleOfNonzero (NeZero.ne (2 : F))
  ⅟(2 : F) • (H.traceForm (Algebra.trace F E) σ.commutes).toQuadraticMap

variable (H : SignedHermitianSpace E V (σ : E →+* E) 1)

private theorem associated_traceForm [Invertible (2 : F)] :
    associated (H.traceForm (Algebra.trace F E) σ.commutes).toQuadraticMap =
      H.traceForm (Algebra.trace F E) σ.commutes := by
  refine associated_left_inverse F fun x y ↦ ?_
  rw [H.traceForm_apply _ σ.commutes x y, H.traceForm_apply _ σ.commutes y x,
    H.form_swap x y, one_smul]
  exact (Algebra.trace_eq_of_algEquiv σ _).symm

/-- The quadratic form of a Hermitian space for a finite separable extension is nondegenerate
when the base field has characteristic different from two. -/
theorem nondegenerate_toQuadraticForm [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [NeZero (2 : F)] : (H.toQuadraticForm (F := F)).Nondegenerate := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  rw [toQuadraticForm,
    nondegenerate_smul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero (NeZero.ne _))),
    ← nondegenerate_associated_iff, H.associated_traceForm]
  exact H.nondegenerate_traceForm_trace

variable [Algebra.IsQuadraticExtension F E]

/-- An `n`-dimensional Hermitian space over a quadratic extension has underlying
base-field dimension `2n`. -/
theorem finrank_restrictScalars : finrank F V = 2 * finrank E V := by
  rw [← Module.finrank_mul_finrank F E V, Algebra.IsQuadraticExtension.finrank_eq_two F E]

section

variable [NeZero (2 : F)]

/-- In a quadratic extension, the algebra-map image of the normalized quadratic value is exactly
the Hermitian diagonal value. -/
@[simp]
theorem algebraMap_toQuadraticForm (hσ : σ ≠ 1) (x : V) :
    algebraMap F E (H.toQuadraticForm x) = H.form x x := by
  have htwo : (2 : E) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap F E).injective.ne (NeZero.ne (2 : F))
  have hfixed : σ (H.form x x) = H.form x x := by simpa using H.apply_form_self x
  rw [toQuadraticForm, smul_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    H.traceForm_apply _ σ.commutes x x]
  simp only [smul_eq_mul, map_mul, invOf_eq_inv, map_inv₀, map_ofNat,
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ, hfixed, ← two_mul,
    inv_mul_cancel_left₀ htwo]

/-- Hermitian and quadratic isotropy have the same nonzero witnesses over a quadratic
extension. -/
theorem isIsotropic_iff_toQuadraticForm (hσ : σ ≠ 1) {x : V} :
    H.IsIsotropic x ↔ H.toQuadraticForm x = 0 ∧ x ≠ 0 := by
  rw [isIsotropic_iff, ← H.algebraMap_toQuadraticForm hσ x, map_eq_zero]

/-- A Hermitian space is isotropic exactly when its underlying quadratic form is isotropic. -/
theorem exists_isIsotropic_iff_not_anisotropic (hσ : σ ≠ 1) :
    (∃ x, H.IsIsotropic x) ↔ ¬(H.toQuadraticForm (F := F)).Anisotropic := by
  simp only [not_anisotropic_iff_exists, H.isIsotropic_iff_toQuadraticForm hσ,
    and_comm]

private theorem equivalent_toQuadraticForm
    {H' : SignedHermitianSpace E W (σ : E →+* E) 1} (hσ : σ ≠ 1)
    (h : H.Equivalent H') : (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm := by
  obtain ⟨e⟩ := h.nonempty
  refine ⟨⟨e.toLinearEquiv.restrictScalars F, fun x ↦ (algebraMap F E).injective ?_⟩⟩
  exact (H'.algebraMap_toQuadraticForm hσ (e x)).trans
    ((e.map_app x x).trans (H.algebraMap_toQuadraticForm hσ x).symm)

private theorem toQuadraticForm_prod
    (H' : SignedHermitianSpace E W (σ : E →+* E) 1) (hσ : σ ≠ 1) :
    (H.prod H').toQuadraticForm = (H.toQuadraticForm (F := F)).prod H'.toQuadraticForm := by
  ext p
  apply (algebraMap F E).injective
  rw [QuadraticMap.prod_apply, map_add, (H.prod H').algebraMap_toQuadraticForm hσ,
    H.algebraMap_toQuadraticForm hσ, H'.algebraMap_toQuadraticForm hσ, prod_form_apply]

open Submodule in
omit [Module F V] [IsScalarTower F E V] [Algebra.IsQuadraticExtension F E] [NeZero (2 : F)] in
private theorem separatingLeft_span {x : V} (hx : H.form x x ≠ 0) :
    (H.form.domRestrict₁₂ (E ∙ x) (E ∙ x)).SeparatingLeft := by
  intro z hz
  obtain ⟨a, ha⟩ := mem_span_singleton.mp z.property
  have hax : H.form (a • x) x = 0 := by
    rw [ha]
    exact hz ⟨x, mem_span_singleton_self x⟩
  rw [LinearMap.map_smulₛₗ₂, smul_eq_mul, mul_eq_zero] at hax
  have ha₀ : a = 0 := (σ : E →+* E).map_eq_zero_iff.mp (hax.resolve_right hx)
  exact Subtype.ext (by simpa [ha₀] using ha.symm)

open Submodule in
omit [Module F V] [IsScalarTower F E V] [Module F W] [IsScalarTower F E W]
  [Algebra.IsQuadraticExtension F E] [NeZero (2 : F)] in
private theorem equivalent_restrict_span
    (H' : SignedHermitianSpace E W (σ : E →+* E) 1) {x : V} {y : W}
    (hx : H.form x x ≠ 0) (hy : H'.form y y ≠ 0) (hxy : H.form x x = H'.form y y) :
    (H.restrict (E ∙ x) (H.separatingLeft_span hx)).Equivalent
      (H'.restrict (E ∙ y) (H'.separatingLeft_span hy)) := by
  let ex := LinearEquiv.toSpanNonzeroSingleton E V x (by rintro rfl; simp at hx)
  let ey := LinearEquiv.toSpanNonzeroSingleton E W y (by rintro rfl; simp at hy)
  refine IsometryEquiv.equivalent ⟨ex.symm.trans ey, fun u v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ex.surjective u
  obtain ⟨b, rfl⟩ := ex.surjective v
  rw [H'.restrict_form_apply, H.restrict_form_apply]
  -- The isometry is stored through its underlying `toFun`; restate it as the composite
  -- `ey ∘ ex.symm` so that `symm_apply_apply` applies.
  change H'.form (ey (ex.symm (ex a))) (ey (ex.symm (ex b))) = H.form (ex a) (ex b)
  rw [ex.symm_apply_apply a, ex.symm_apply_apply b]
  simp only [ex, ey,
    LinearEquiv.toSpanNonzeroSingleton_apply, LinearMap.map_smulₛₗ₂, map_smul, hxy]

open Submodule in
/-- If the quadratic forms of two Hermitian spaces are isometric and two anisotropic lines have
equal Hermitian values, the quadratic forms of their orthogonal complements are isometric, by
Witt cancellation of the isometric lines. -/
private theorem equivalent_toQuadraticForm_orthogonalBilin [Algebra.IsSeparable F E]
    [RingHomSurjective (σ : E →+* E)]
    (H' : SignedHermitianSpace E W (σ : E →+* E) 1) (hσ : σ ≠ 1) {x : V} {y : W}
    (hx : H.form x x ≠ 0) (hy : H'.form y y ≠ 0) (hxy : H.form x x = H'.form y y)
    (hq : (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm) :
    ((H.restrict ((E ∙ x).orthogonalBilin H.form)
        (H.separatingLeft_domRestrict_orthogonalBilin (H.separatingLeft_span hx))).toQuadraticForm
          (F := F)).Equivalent
      (H'.restrict ((E ∙ y).orthogonalBilin H'.form)
        (H'.separatingLeft_domRestrict_orthogonalBilin (H'.separatingLeft_span hy))).toQuadraticForm
    := by
  have hl := H.separatingLeft_span hx
  have hl' := H'.separatingLeft_span hy
  let A := H.restrict (E ∙ x) hl
  have hsplit := H.equivalent_restrict_prod_orthogonalBilin hl
  have hsplit' := H'.equivalent_restrict_prod_orthogonalBilin hl'
  have hprod := (H.equivalent_toQuadraticForm hσ hsplit).symm.trans
    (hq.trans (H'.equivalent_toQuadraticForm hσ hsplit'))
  rw [toQuadraticForm_prod _ _ hσ, toQuadraticForm_prod _ _ hσ] at hprod
  have hcancel := hprod.trans
    (((H'.restrict (E ∙ y) hl').equivalent_toQuadraticForm hσ
      (H.equivalent_restrict_span H' hx hy hxy).symm).prod (QuadraticMap.Equivalent.refl _))
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  let _ : FiniteDimensional F (E ∙ x) := FiniteDimensional.trans F E (E ∙ x)
  exact TauCeti.equivalent_of_equivalent_prod A.nondegenerate_toQuadraticForm hcancel

open Submodule in
/-- **Jacobson's theorem.** Over a separable quadratic extension of characteristic different
from two, two Hermitian spaces are isometric exactly when their quadratic forms are isometric. -/
theorem equivalent_iff_toQuadraticForm [Algebra.IsSeparable F E] [FiniteDimensional E V]
    [FiniteDimensional E W] (H' : SignedHermitianSpace E W (σ : E →+* E) 1) (hσ : σ ≠ 1) :
    H.Equivalent H' ↔ (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm := by
  refine ⟨H.equivalent_toQuadraticForm hσ, ?_⟩
  suffices ∀ n, finrank E V = n →
      (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm → H.Equivalent H' from
    this _ rfl
  intro n hn
  induction n generalizing V W with
  | zero =>
    rintro ⟨e⟩
    have hdim := e.toLinearEquiv.finrank_eq
    rw [finrank_restrictScalars (F := F) (E := E) (V := V),
      finrank_restrictScalars (F := F) (E := E) (V := W)] at hdim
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
    let i : Fin (finrank E V) := ⟨0, by omega⟩
    let x := b i
    let y := e x
    have hx : H.form x x ≠ 0 := hb i
    have hxy : H.form x x = H'.form y y := by
      rw [← H.algebraMap_toQuadraticForm hσ x, ← H'.algebraMap_toQuadraticForm hσ y,
        e.map_app x]
    have hy : H'.form y y ≠ 0 := hxy ▸ hx
    have hl := H.separatingLeft_span hx
    have hl' := H'.separatingLeft_span hy
    have hsplit := H.equivalent_restrict_prod_orthogonalBilin hl
    have hdim : finrank E V = finrank E ((E ∙ x) × (E ∙ x).orthogonalBilin H.form) :=
      hsplit.nonempty.some.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_span_singleton (b.ne_zero i)] at hdim
    have hB := H.equivalent_toQuadraticForm_orthogonalBilin H' hσ hx hy hxy ⟨e⟩
    exact hsplit.trans (((H.equivalent_restrict_span H' hx hy hxy).prod
      (ih _ _ (by omega) hB)).trans (H'.equivalent_restrict_prod_orthogonalBilin hl').symm)

end

/-- For `s` of trace zero, the restriction-of-scalars basis `b i, s • b i` of a Hermitian
orthogonal basis `b` is orthogonal for the polar form of the quadratic form. -/
private theorem isOrthoᵢ_associated_toQuadraticForm_smulTower [Invertible (2 : F)] {s : E}
    (hs' : s ∉ Set.range (algebraMap F E)) (htrace : Algebra.trace F E s = 0) (hsneg : σ s = -s)
    {ι : Type*} (b : Basis ι E V) (hb : H.form.IsOrthoᵢ b)
    (a : ι → F) (ha : ∀ i, H.form (b i) (b i) = algebraMap F E (a i)) :
    (associated (H.toQuadraticForm (F := F))).IsOrthoᵢ
      ((quadraticExtensionBasis F E hs'
        (Algebra.IsQuadraticExtension.finrank_eq_two F E)).smulTower b) := by
  set c := quadraticExtensionBasis F E hs' (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  rintro ⟨r, i⟩ ⟨t, j⟩ hne
  -- `IsOrthoᵢ` is pointwise vanishing on distinct indices; state it for these basis vectors.
  change associated (H.toQuadraticForm (F := F)) (c.smulTower b (r, i)) (c.smulTower b (t, j)) = 0
  rw [toQuadraticForm, map_smul, H.associated_traceForm,
    LinearMap.smul_apply, LinearMap.smul_apply, H.traceForm_apply _ σ.commutes]
  simp only [Basis.smulTower_apply, LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    have hrt : r ≠ t := fun h ↦ hne (Prod.ext h rfl)
    have ht : Algebra.trace F E (s * algebraMap F E (a i)) = 0 := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, htrace, smul_zero]
    fin_cases r <;> fin_cases t
    · exact (hrt rfl).elim
    · simp [c, Fin.mk_one, ha, ht]
    · simp [c, Fin.mk_one, ha, hsneg, ht]
    · exact (hrt rfl).elim
  · simp [hb hij]

/-- For `s ^ 2 = d` with `σ s = -s`, the quadratic form takes the value `a i` on `b i` and
`-d * a i` on `s • b i`. -/
private theorem toQuadraticForm_smulTower [NeZero (2 : F)] (hσ : σ ≠ 1) {d : F} {s : E}
    (hs' : s ∉ Set.range (algebraMap F E)) (hs : s ^ 2 = algebraMap F E d) (hsneg : σ s = -s)
    {ι : Type*} (b : Basis ι E V) (a : ι → F)
    (ha : ∀ i, H.form (b i) (b i) = algebraMap F E (a i)) (p : Fin 2 × ι) :
    H.toQuadraticForm (F := F) ((quadraticExtensionBasis F E hs'
        (Algebra.IsQuadraticExtension.finrank_eq_two F E)).smulTower b p) =
      ![1, -d] p.1 * a p.2 := by
  set c := quadraticExtensionBasis F E hs' (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  obtain ⟨r, i⟩ := p
  apply (algebraMap F E).injective
  rw [H.algebraMap_toQuadraticForm hσ, map_mul]
  simp only [Basis.smulTower_apply, LinearMap.map_smulₛₗ₂, map_smul, ha, smul_eq_mul]
  fin_cases r
  · simp [c]
  · -- `fin_cases` leaves the index as `⟨1, _⟩`; restate with `c 1` and `![1, -d] 1 = -d`.
    change c 1 * (σ (c 1) * algebraMap F E (a i)) =
      algebraMap F E (-d) * algebraMap F E (a i)
    rw [show c 1 = s from quadraticExtensionBasis_one .., hsneg,
      ← mul_assoc, mul_neg, ← pow_two, hs, map_neg]

/-- In a square-root extension the quadratic form of a Hermitian space with orthogonal
basis of diagonal coefficients `aᵢ` is isometric to `⟨1, -d⟩ ⊗ ⟨a₁, …, aₙ⟩`. -/
theorem toQuadraticForm_equivalent_tmul [Invertible (2 : F)] (hσ : σ ≠ 1)
    {d : F} (hd : ¬IsSquare d) {s : E} (hs : s ^ 2 = algebraMap F E d)
    {ι : Type*} [Fintype ι] (b : Basis ι E V) (hb : H.form.IsOrthoᵢ b)
    (a : ι → F) (ha : ∀ i, H.form (b i) (b i) = algebraMap F E (a i)) :
    (H.toQuadraticForm (F := F)).Equivalent
      (QuadraticForm.tmul (weightedSumSquares F ![1, -d]) (weightedSumSquares F a)) := by
  classical
  have hs' : s ∉ Set.range (algebraMap F E) := by
    rintro ⟨z, rfl⟩
    exact hd ⟨z, (algebraMap F E).injective (by simpa only [map_mul, pow_two] using hs.symm)⟩
  have htrace := Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hs' hs
  have hsneg : σ s = -s := by
    have h := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ s
    rw [htrace, map_zero, add_comm] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  let c := quadraticExtensionBasis F E hs' (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  let v := c.smulTower b
  let w : Fin 2 → F := ![1, -d]
  let T := QuadraticForm.tmul (weightedSumSquares F w) (weightedSumSquares F a)
  let t := (Pi.basisFun F (Fin 2)).tensorProduct (Pi.basisFun F ι)
  let Q := H.toQuadraticForm (F := F)
  -- The restriction-of-scalars basis consists of the pairs `b i, s • b i`.
  have hv : (associated Q).IsOrthoᵢ v :=
    H.isOrthoᵢ_associated_toQuadraticForm_smulTower hs' htrace hsneg b hb a ha
  have hdiag (p : Fin 2 × ι) : Q (v p) = w p.1 * a p.2 :=
    H.toQuadraticForm_smulTower hσ hs' hs hsneg b a ha p
  -- The tensor product has the same orthogonal coordinates and the same diagonal entries.
  have ht : (associated T).IsOrthoᵢ t := by
    rintro ⟨r, i⟩ ⟨s, j⟩ hne
    -- `IsOrthoᵢ` is pointwise vanishing on distinct indices; state it for these basis vectors.
    change associated T (t (r, i)) (t (s, j)) = 0
    dsimp only [T, t]
    rw [QuadraticForm.associated_tmul, Basis.tensorProduct_apply', Basis.tensorProduct_apply',
      LinearMap.BilinForm.tensorDistrib_tmul]
    by_cases hrs : r = s
    · rw [isOrthoᵢ_associated_weightedSumSquares a (fun hij ↦ hne (Prod.ext hrs hij)), zero_smul]
    · rw [isOrthoᵢ_associated_weightedSumSquares w hrs, smul_zero]
  have hdiag' (p : Fin 2 × ι) : T (t p) = w p.1 * a p.2 := by
    dsimp only [T, t]
    rw [Basis.tensorProduct_apply', QuadraticForm.tensorDistrib_tmul]
    simp only [Pi.basisFun_apply, weightedSumSquares_apply_single, mul_one, smul_eq_mul]
    exact mul_comm _ _
  have hrepr : Q.basisRepr v = T.basisRepr t := by
    rw [basisRepr_eq_of_iIsOrtho _ _ hv, basisRepr_eq_of_iIsOrtho _ _ ht]
    simp only [hdiag, hdiag']
  -- `Q` and `T` abbreviate the two sides of the goal.
  change Q.Equivalent T
  exact ⟨(Q.isometryEquivBasisRepr v).trans
    (hrepr.symm ▸ (T.isometryEquivBasisRepr t).symm)⟩

end TauCeti.SignedHermitianSpace
