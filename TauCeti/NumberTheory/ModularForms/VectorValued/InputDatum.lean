/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Intertwiner
public import TauCeti.NumberTheory.ModularForms.VectorValued.CentralParity
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Data.Set.Classification
import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.NumberTheory.Modular.Representation

/-!
# Input data for vector-valued weak forms, and classification relative to a catalogue

A classification of vector-valued modular forms starts from input data: a representation `ρ` of
`SL₂(ℤ)` on `ℂ^ι`, a weight `k`, an invariant subspace `U` on which `-1` acts by `(-1)^k`, an
eigenbasis of `ρ(T)` with chosen lifts `r_j` of the exponents, so that its eigenvalues are
`exp (2πi r_j)`, and a normalization, that is, a condition on the Fourier coefficients. The same
forms occur for many data: one may change the coordinates of `ℂ^ι`, the eigenbasis, or the lifts
`r_j`. This file makes these changes precise and
uses them to reduce a classification over a class of input data to one over a catalogue.

The coefficient vector `c_F(x)` of a form `F` for a datum at the exponent `x ∈ ℂ` always lies in the
subspace `U_x` of the vectors `v ∈ U` with `ρ(T) v = exp (2πi x) v`. The normalization of a datum
`d` is a subset `d.normalization x` of `U_x` for every `x`, and `F` is normalized if `c_F(x)` lies
in that set for every `x`. A singleton prescribes the coefficient vector, `{0}` forbids the
exponent, and the whole of `U_x` imposes nothing.

A transport from `d` to `e` is an invertible matrix `P` that intertwines `ρ(S)` and `ρ(T)` with
their counterparts and carries the subspace and the normalization of `d` to those of `e`. Then
`F ↦ P F` is a linear isomorphism between the forms for `d` and for `e`, and `F` is normalized
exactly when `P F` is. The two eigenbases need not correspond under `P`: in these bases `P` can mix
eigenvectors with equal eigenvalues, and at each nonzero entry the two lifts differ by an integer.

Neither the existence of a transport from every datum of interest to a catalogue nor the
classification over a catalogue entry is proved here; both are hypotheses of the final theorem.

## Main declarations

* `TauCeti.VectorValuedModularForm.InputDatum`: the input data.
* `TauCeti.VectorValuedModularForm.InputDatum.forms`, `InputDatum.IsNormalized`: the weak forms of a
  datum, and the condition imposed by its normalization.
* `TauCeti.VectorValuedModularForm.InputDatum.Transport`: transports of input data, with
  `Transport.refl`, `Transport.symm` and `Transport.trans`.
* `TauCeti.VectorValuedModularForm.InputDatum.Transport.formsEquiv`: the isomorphism `F ↦ P F`.
* `TauCeti.VectorValuedModularForm.InputDatum.Transport.isNormalized_formsEquiv_iff`: transports
  preserve and reflect the normalization.
* `TauCeti.VectorValuedModularForm.InputDatum.allowed_and_isNormalized_iff`: the classification
  relative to a catalogue.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, Contrib. Math. Comput. Sci. 8,
  Springer, 2014, 247–286 (arXiv:1310.4458), §2, for the compatibility of the weight with
  `ρ(-1)` and the choice of exponents.
-/

public noncomputable section

open Complex Matrix ModularGroup TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups Real UpperHalfPlane

namespace TauCeti.VectorValuedModularForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- Input data for vector-valued weak forms on `SL₂(ℤ)` with values in `ℂ^ι`. -/
@[ext]
structure InputDatum where
  /-- The representation `ρ` of `SL₂(ℤ)`. -/
  rep : SL(2, ℤ) →* GL ι ℂ
  /-- The weight `k`. -/
  weight : ℤ
  /-- The subspace `U` in which the forms take their values. -/
  space : Submodule ℂ (ι → ℂ)
  /-- `U` is invariant under `ρ`. -/
  space_mem_invtSubmodule : space ∈ (Representation.ofGL rep).invtSubmodule
  /-- `-1` acts on `U` by `(-1)^k`. -/
  space_le_eigenspace :
    space ≤ Module.End.eigenspace (Representation.ofGL rep (-1)) (VectorValued.weightSign weight)
  /-- An invertible matrix `E` whose columns are eigenvectors of `ρ(T)`. -/
  basis : GL ι ℂ
  /-- The chosen lifts `r_j` of the exponents. -/
  exponent : ι → ℂ
  /-- The `j`-th column of `E` has eigenvalue `exp (2πi r_j)`. -/
  inv_basis_mul_mul_basis : (↑basis⁻¹ : Matrix ι ι ℂ) * (rep T : Matrix ι ι ℂ) * basis =
    diagonal fun j ↦ cexp (2 * π * I * exponent j)
  /-- The coefficient vectors allowed at each exponent `x ∈ ℂ`. -/
  normalization : ℂ → Set (ι → ℂ)
  /-- The vectors allowed at `x` lie in `U` and satisfy `ρ(T) v = exp (2πi x) v`, as the coefficient
  vectors of all forms do. -/
  normalization_subset (x : ℂ) : normalization x ⊆
    {v | v ∈ space ∧ (rep T : Matrix ι ι ℂ) *ᵥ v = cexp (2 * π * I * x) • v}

namespace InputDatum

variable {d e f : InputDatum ι}

/-- The weak forms of a datum: those of its weight and representation with values in its
subspace. -/
def forms (d : InputDatum ι) : Submodule ℂ (ℍ → ι → ℂ) :=
  vectorWeakForms d.weight d.rep ⊓ Submodule.pi Set.univ fun _ ↦ d.space

@[simp]
theorem mem_forms_iff {F : ℍ → ι → ℂ} :
    F ∈ d.forms ↔ IsVectorWeakForm d.weight d.rep F ∧ ∀ τ, F τ ∈ d.space := by
  simp [forms, Submodule.mem_pi]

/-- The coefficient vector at `x` of a form for `d` lies in the subspace of `d` and satisfies
`ρ(T) v = exp (2πi x) v`. So a normalization that allows all such vectors at `x` imposes no
condition there. -/
theorem exponentCoeff_mem_of_mem_forms {F : ℍ → ι → ℂ} (hF : F ∈ d.forms) (x : ℂ) :
    exponentCoeff d.basis d.exponent F x ∈
      {v | v ∈ d.space ∧ (d.rep T : Matrix ι ι ℂ) *ᵥ v = cexp (2 * π * I * x) • v} := by
  rw [mem_forms_iff] at hF
  refine ⟨hF.1.exponentCoeff_mem d.inv_basis_mul_mul_basis (fun v hv ↦ ?_) hF.2 x,
    mulVec_exponentCoeff d.inv_basis_mul_mul_basis F x⟩
  simpa [Representation.ofGL_apply] using
    (Representation.mem_invtSubmodule _).1 d.space_mem_invtSubmodule T hv

/-- `F` is normalized for `d` if its coefficient vector at every exponent `x` is one of those
allowed by `d`. -/
def IsNormalized (d : InputDatum ι) (F : ℍ → ι → ℂ) : Prop :=
  ∀ x, exponentCoeff d.basis d.exponent F x ∈ d.normalization x

theorem isNormalized_iff {F : ℍ → ι → ℂ} :
    d.IsNormalized F ↔ ∀ x, exponentCoeff d.basis d.exponent F x ∈ d.normalization x := Iff.rfl

/-- A transport of input data from `d` to `e`: an invertible matrix `P` that intertwines the actions
of the generators `S` and `T`, and carries the subspace and the normalization of `d` to those
of `e`. The weights are equal. -/
@[ext]
structure Transport (d e : InputDatum ι) where
  /-- The invertible matrix `P`. -/
  toGL : GL ι ℂ
  /-- The two weights agree. -/
  weight_eq : d.weight = e.weight
  /-- `P ρ_d(S) = ρ_e(S) P`. -/
  semiconjBy_S : SemiconjBy toGL (d.rep S) (e.rep S)
  /-- `P ρ_d(T) = ρ_e(T) P`. -/
  semiconjBy_T : SemiconjBy toGL (d.rep T) (e.rep T)
  /-- `P` maps the subspace of `d` onto that of `e`. -/
  map_space : d.space.map (toGL : Matrix ι ι ℂ).mulVecLin = e.space
  /-- `P` maps the coefficient vectors allowed by `d` onto those allowed by `e`. -/
  image_normalization (x : ℂ) :
    ((toGL : Matrix ι ι ℂ) *ᵥ ·) '' d.normalization x = e.normalization x

namespace Transport

/-- The identity transport. -/
def refl (d : InputDatum ι) : Transport d d where
  toGL := 1
  weight_eq := rfl
  semiconjBy_S := SemiconjBy.one_left _
  semiconjBy_T := SemiconjBy.one_left _
  map_space := by simp
  image_normalization x := by simp

@[simp]
theorem refl_toGL (d : InputDatum ι) : (refl d).toGL = 1 := (rfl)

/-- The composite of two transports, given by the matrix product. -/
def trans (w : Transport d e) (v : Transport e f) : Transport d f where
  toGL := v.toGL * w.toGL
  weight_eq := w.weight_eq.trans v.weight_eq
  semiconjBy_S := v.semiconjBy_S.mul_left w.semiconjBy_S
  semiconjBy_T := v.semiconjBy_T.mul_left w.semiconjBy_T
  map_space := by
    rw [Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp, w.map_space, v.map_space]
  image_normalization x := by
    rw [← v.image_normalization, ← w.image_normalization, Set.image_image]
    simp [mulVec_mulVec]

@[simp]
theorem trans_toGL (w : Transport d e) (v : Transport e f) :
    (w.trans v).toGL = v.toGL * w.toGL := (rfl)

/-- The inverse transport, given by the inverse matrix. -/
def symm (w : Transport d e) : Transport e d where
  toGL := w.toGL⁻¹
  weight_eq := w.weight_eq.symm
  semiconjBy_S := w.semiconjBy_S.inv_symm_left
  semiconjBy_T := w.semiconjBy_T.inv_symm_left
  map_space := by
    rw [← w.map_space, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, Units.inv_mul,
      Matrix.mulVecLin_one, Submodule.map_id]
  image_normalization x := by
    rw [← w.image_normalization, Set.image_image]
    simp only [GeneralLinearGroup.inv_mulVec_mulVec, Set.image_id']

@[simp]
theorem symm_toGL (w : Transport d e) : w.symm.toGL = w.toGL⁻¹ := (rfl)

/-- The matrix of a transport intertwines the two representations. -/
theorem semiconjBy_rep (w : Transport d e) (γ : SL(2, ℤ)) :
    SemiconjBy w.toGL (d.rep γ) (e.rep γ) :=
  Units.ext <| (MonoidHom.forall_mul_eq_mul_iff_S_T d.rep e.rep w.toGL).2
    ⟨congrArg Units.val w.semiconjBy_S, congrArg Units.val w.semiconjBy_T⟩ γ

/-- Data related by a transport have representations with the same kernel. In particular, a
condition on the kernel, such as finite image or triviality on a principal congruence subgroup,
holds for one exactly when it holds for the other. -/
theorem ker_rep_eq (w : Transport d e) : d.rep.ker = e.rep.ker := by
  ext γ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  have h := (w.semiconjBy_rep γ).eq
  constructor <;> intro h1 <;> simpa [h1] using h

/-- **The lifts of the exponents under a transport.** In the two eigenbases, the matrix `P` of a
transport becomes `Q = E_e⁻¹ P E_d`. If `Q_lj ≠ 0`, the lifts `r_j` of `d` and `s_l` of `e`
differ by an integer. -/
theorem exists_exponent_eq_add_intCast (w : Transport d e) {l j : ι}
    (h : ((↑e.basis⁻¹ : Matrix ι ι ℂ) * (w.toGL : Matrix ι ι ℂ) *
      (d.basis : Matrix ι ι ℂ)) l j ≠ 0) :
    ∃ m : ℤ, d.exponent j = e.exponent l + m :=
  (Matrix.mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal_exp d.inv_basis_mul_mul_basis
    e.inv_basis_mul_mul_basis _).1 (congrArg Units.val w.semiconjBy_T.eq) l j h

/-- Data related by a transport have the same exponents, up to a permutation and integers. -/
theorem exists_perm_exponent_eq_add_intCast (w : Transport d e) :
    ∃ q : Equiv.Perm ι, ∀ j, ∃ m : ℤ, d.exponent j = e.exponent (q j) + m :=
  Matrix.exists_perm_exists_int_of_mul_eq_mul d.inv_basis_mul_mul_basis
    e.inv_basis_mul_mul_basis (GeneralLinearGroup.det_ne_zero _)
    (congrArg Units.val w.semiconjBy_T.eq)

/-- A transport with matrix `P` sends a form `F` for `d` to the form `P F` for `e`. -/
theorem mulVec_mem_forms (w : Transport d e) {F : ℍ → ι → ℂ} (hF : F ∈ d.forms) :
    (fun τ ↦ (w.toGL : Matrix ι ι ℂ) *ᵥ F τ) ∈ e.forms := by
  rw [mem_forms_iff] at hF ⊢
  refine ⟨?_, fun τ ↦ ?_⟩
  · rw [← w.weight_eq]
    exact hF.1.mulVec fun γ ↦ congrArg Units.val (w.semiconjBy_rep γ).eq
  · rw [← w.map_space]
    exact Submodule.mem_map_of_mem (f := (w.toGL : Matrix ι ι ℂ).mulVecLin) (hF.2 τ)

/-- The isomorphism `F ↦ P F` from the forms for `d` to the forms for `e` given by a transport with
matrix `P`. -/
def formsEquiv (w : Transport d e) : d.forms ≃ₗ[ℂ] e.forms where
  toFun F := ⟨fun τ ↦ (w.toGL : Matrix ι ι ℂ) *ᵥ (F : ℍ → ι → ℂ) τ, w.mulVec_mem_forms F.property⟩
  map_add' F G := Subtype.ext <| funext fun τ ↦ mulVec_add _ _ _
  map_smul' c F := Subtype.ext <| by funext τ; simp [mulVec_smul]
  invFun F := ⟨fun τ ↦ (w.symm.toGL : Matrix ι ι ℂ) *ᵥ (F : ℍ → ι → ℂ) τ,
    w.symm.mulVec_mem_forms F.property⟩
  left_inv F := Subtype.ext <| funext fun τ ↦ GeneralLinearGroup.inv_mulVec_mulVec _ _
  right_inv F := Subtype.ext <| funext fun τ ↦ GeneralLinearGroup.mulVec_inv_mulVec _ _

@[simp]
theorem coe_formsEquiv_apply (w : Transport d e) (F : d.forms) :
    (w.formsEquiv F : ℍ → ι → ℂ) = fun τ ↦ (w.toGL : Matrix ι ι ℂ) *ᵥ (F : ℍ → ι → ℂ) τ := (rfl)

@[simp]
theorem coe_formsEquiv_symm_apply (w : Transport d e) (F : e.forms) :
    (w.formsEquiv.symm F : ℍ → ι → ℂ) =
      fun τ ↦ (↑w.toGL⁻¹ : Matrix ι ι ℂ) *ᵥ (F : ℍ → ι → ℂ) τ := (rfl)

@[simp]
theorem formsEquiv_refl (d : InputDatum ι) : (refl d).formsEquiv = LinearEquiv.refl ℂ d.forms := by
  ext F
  simp

@[simp]
theorem formsEquiv_symm (w : Transport d e) : w.symm.formsEquiv = w.formsEquiv.symm := (rfl)

@[simp]
theorem formsEquiv_trans (w : Transport d e) (v : Transport e f) :
    (w.trans v).formsEquiv = w.formsEquiv.trans v.formsEquiv := by
  ext F
  simp [mulVec_mulVec]

/-- **Transports preserve and reflect the normalization**: `F` is normalized for `d` exactly when
`P F` is normalized for `e`. -/
theorem isNormalized_formsEquiv_iff (w : Transport d e) (F : d.forms) :
    e.IsNormalized (w.formsEquiv F) ↔ d.IsNormalized F := by
  refine forall_congr' fun x ↦ ?_
  rw [coe_formsEquiv_apply, (mem_forms_iff.1 F.property).1.exponentCoeff_mulVec
    d.inv_basis_mul_mul_basis e.inv_basis_mul_mul_basis (congrArg Units.val w.semiconjBy_T.eq),
    ← w.image_normalization]
  exact (mulVec_injective_of_isUnit w.toGL.isUnit).mem_set_image

end Transport

/-- **Classification of normalized forms relative to a catalogue.** Let `Allowed` be a class of
input data and let `catalogue` be a family of allowed data such that every allowed datum has a
transport to a catalogue entry, and every datum with a transport to a catalogue entry is allowed.
Suppose that the normalized forms of each entry `i` are the translates `g • r i j` of given
representatives. Then `d` is allowed and the form `F` for `d` is normalized exactly when a transport
to a catalogue entry carries `F` to a translate of a representative. -/
theorem allowed_and_isNormalized_iff {I : Type*} {catalogue : I → InputDatum ι} {J G : I → Type*}
    [∀ i, SMul (G i) (catalogue i).forms] {Allowed : InputDatum ι → Prop}
    (r : ∀ i, J i → (catalogue i).forms) (hsound : ∀ i, Allowed (catalogue i))
    (hcover : ∀ d, Allowed d → ∃ i, Nonempty (Transport d (catalogue i)))
    (hallowed : ∀ {d i}, Transport d (catalogue i) → Allowed (catalogue i) → Allowed d)
    (hentry : ∀ i (F : (catalogue i).forms),
      (catalogue i).IsNormalized F ↔ ∃ j, ∃ g : G i, F = g • r i j)
    (d : InputDatum ι) (F : d.forms) :
    Allowed d ∧ d.IsNormalized F ↔
      ∃ i, ∃ w : Transport d (catalogue i), ∃ j, ∃ g : G i, w.formsEquiv F = g • r i j :=
  and_iff_exists_transport_eq_smul (X := fun d : InputDatum ι ↦ d.forms)
    (Target := fun d F ↦ d.IsNormalized F) (fun w ↦ w.formsEquiv) r hsound hcover hallowed
    (fun w F ↦ (w.isNormalized_formsEquiv_iff F).symm) hentry d F

end InputDatum

end TauCeti.VectorValuedModularForm
