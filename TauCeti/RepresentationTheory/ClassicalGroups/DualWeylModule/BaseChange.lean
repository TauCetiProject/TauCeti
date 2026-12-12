/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LinearDual
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of the dual Weyl and Weyl modules

Let `R → S` be a homomorphism of commutative rings, making `S` an `R`-algebra. Changing the
coefficients of polynomials maps the dual Weyl module `∇_R = dualWeylModule R N d` of the `N × n`
matrix of variables into `∇_S` (`TauCeti.DualWeylModule.map_mem_dualWeylModule`); this is the
`R`-linear map `TauCeti.DualWeylModule.baseChangeMap`. It intertwines the actions of square
matrices, `f ↦ f(aᵀ x)` over `R` and `f ↦ f((φ a)ᵀ x)` over `S`, and the evaluation forms.

For the row lengths `d s = μ.rowLen s` of a Young diagram `μ` with at most `n` rows, it sends the
standard bideterminant basis of `∇_R` to that of `∇_S`, so `∇_S` is the base change of `∇_R`:
`TauCeti.DualWeylModule.isBaseChange_baseChangeMap`, and `S ⊗[R] ∇_R ≃ₗ[S] ∇_S`
(`TauCeti.DualWeylModule.baseChangeEquiv`). For `R = ℤ` this is `∇_S = ∇_ℤ ⊗ S`: the dual Weyl
module over every commutative ring is the base change of the dual Weyl lattice. The equivalence
carries the base change of the action of a square matrix `a` over `R` to the action of `φ a`
over `S` (`TauCeti.DualWeylModule.baseChangeEquiv_comp_baseChange_dualWeylRep`).

Dually, the Weyl module `W_S = Module.Dual S ∇_S` of the polynomial model is the base change of
`W_R` along the map `TauCeti.DualWeylModule.weylBaseChangeMap`, which extends a form over `R`
`S`-linearly (`TauCeti.DualWeylModule.isBaseChange_weylBaseChangeMap`), and this map intertwines
the actions of square matrices on the Weyl modules
(`TauCeti.DualWeylModule.weylBaseChangeMap_polynomialWeylRep`) and sends evaluation forms to
evaluation forms (`TauCeti.DualWeylModule.weylBaseChangeMap_evalForm`).

The same holds at several places: the products over the places of standard bideterminants are a
basis of the multi-place dual Weyl module over every commutative ring
(`TauCeti.DualWeylModule.multiStandardBasis`), so it is the base change of the one over `R`
(`TauCeti.DualWeylModule.isBaseChange_multiBaseChangeMap`,
`TauCeti.DualWeylModule.multiBaseChangeEquiv`).

## Main definitions

* `TauCeti.DualWeylModule.baseChangeMap`: change of coefficients `∇_R → ∇_S`.
* `TauCeti.DualWeylModule.baseChangeEquiv`: the isomorphism `S ⊗[R] ∇_R ≃ₗ[S] ∇_S`.
* `TauCeti.DualWeylModule.weylBaseChangeMap`: the `S`-linear extension of forms, `W_R → W_S`.
* `TauCeti.DualWeylModule.multiBaseChangeMap`, `TauCeti.DualWeylModule.multiBaseChangeEquiv`:
  the same at several places.

## Main results

* `TauCeti.DualWeylModule.baseChangeMap_standardBasis`: the standard basis over `R` is sent to the
  standard basis over `S`.
* `TauCeti.DualWeylModule.isBaseChange_baseChangeMap`: `∇_S` is the base change of `∇_R`.
* `TauCeti.DualWeylModule.isBaseChange_weylBaseChangeMap`: `W_S` is the base change of `W_R`.
* `TauCeti.DualWeylModule.isBaseChange_multiBaseChangeMap`: the multi-place dual Weyl module over
  `S` is the base change of the one over `R`.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.8 (the induced modules commute with base change).
-/

public section

open MvPolynomial
open scoped TensorProduct

namespace TauCeti

namespace DualWeylModule

section Semiring

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (N : ℕ) {n : ℕ}
  (d : Fin n → ℕ)

/-- **Change of coefficients on the dual Weyl module**: the `R`-linear map from the dual Weyl
module over `R` to the one over the `R`-algebra `S` that applies `algebraMap R S` to the
coefficients (`TauCeti.DualWeylModule.map_mem_dualWeylModule`). -/
noncomputable def baseChangeMap : dualWeylModule R N d →ₗ[R] dualWeylModule S N d where
  toFun f := ⟨map (algebraMap R S) f, map_mem_dualWeylModule _ f.property⟩
  map_add' f g := by ext1; simp
  map_smul' r f := by
    ext1
    simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

variable {R S N d}

@[simp]
theorem coe_baseChangeMap_apply (f : dualWeylModule R N d) :
    (baseChangeMap R S N d f : MvPolynomial (Fin N × Fin n) S) = map (algebraMap R S) f :=
  (rfl)

/-- The change of coefficients carries the action of a square matrix `a` over `R` to the action
of its image over `S`. -/
theorem baseChangeMap_dualWeylRep (a : Matrix (Fin N) (Fin N) R) (f : dualWeylModule R N d) :
    baseChangeMap R S N d (dualWeylRep R N d a f) =
      dualWeylRep S N d (a.map (algebraMap R S)) (baseChangeMap R S N d f) := by
  ext1
  simp [Matrix.map_mvPolynomialMulLeft, Matrix.transpose_map]

/-- The change of coefficients carries the substitution `f ↦ f(z x)` by an `N' × N` matrix `z`
over `R` to the substitution by its image over `S`. -/
theorem baseChangeMap_mulLeftMap {N' : ℕ} (z : Matrix (Fin N') (Fin N) R)
    (f : dualWeylModule R N' d) :
    baseChangeMap R S N d (mulLeftMap z f) =
      mulLeftMap (z.map (algebraMap R S)) (baseChangeMap R S N' d f) := by
  ext1
  simp [Matrix.map_mvPolynomialMulLeft]

/-- Evaluating the image of `f` at the image of a matrix `y` is the image of the value of `f` at
`y`. -/
theorem evalForm_map_baseChangeMap (y : Matrix (Fin N) (Fin n) R) (f : dualWeylModule R N d) :
    evalForm (y.map (algebraMap R S)) (baseChangeMap R S N d f) =
      algebraMap R S (evalForm y f) := by
  simp only [evalForm_apply, coe_baseChangeMap_apply, eval_map]
  rw [eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

end Semiring

section Ring

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (N : ℕ) {n : ℕ}
  {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)

/-- The change of coefficients sends the standard bideterminant basis over `R` to the standard
bideterminant basis over `S`. -/
@[simp]
theorem baseChangeMap_standardBasis (T : BoundedSSYT N μ) :
    baseChangeMap R S N (fun s : Fin n => μ.rowLen s) (standardBasis R N hμ T) =
      standardBasis S N hμ T := by
  ext1
  simp [map_bideterminant]

include hμ in
/-- **Base change of the dual Weyl module.** For the row lengths of a Young diagram `μ` with at
most `n` rows, the dual Weyl module over an `R`-algebra `S` is the base change of the dual Weyl
module over `R`, along the change of coefficients. For `R = ℤ`: the dual Weyl module over every
commutative ring is the base change of the dual Weyl lattice. -/
theorem isBaseChange_baseChangeMap :
    IsBaseChange S (baseChangeMap R S N fun s : Fin n => μ.rowLen s) :=
  (standardBasis R N hμ).isBaseChange_of_map_basis (standardBasis S N hμ) _
    (baseChangeMap_standardBasis R S N hμ)

/-- **The base change isomorphism** `S ⊗[R] ∇_R ≃ₗ[S] ∇_S` of the dual Weyl modules of the row
lengths of `μ`, sending `s ⊗ f` to `s` times the image of `f`. -/
noncomputable def baseChangeEquiv :
    S ⊗[R] dualWeylModule R N (fun s : Fin n => μ.rowLen s) ≃ₗ[S]
      dualWeylModule S N (fun s : Fin n => μ.rowLen s) :=
  (isBaseChange_baseChangeMap R S N hμ).equiv

variable {R S N}

@[simp]
theorem baseChangeEquiv_tmul (s : S) (f : dualWeylModule R N fun s : Fin n => μ.rowLen s) :
    baseChangeEquiv R S N hμ (s ⊗ₜ f) = s • baseChangeMap R S N _ f :=
  IsBaseChange.equiv_tmul _ s f

/-- **The base change isomorphism is equivariant**: it carries the base change of the action of
a square matrix `a` over `R` to the action of the image of `a` over `S`. -/
theorem baseChangeEquiv_comp_baseChange_dualWeylRep (a : Matrix (Fin N) (Fin N) R) :
    (baseChangeEquiv R S N hμ).toLinearMap ∘ₗ
        (dualWeylRep R N (fun s : Fin n => μ.rowLen s) a).baseChange S =
      dualWeylRep S N _ (a.map (algebraMap R S)) ∘ₗ (baseChangeEquiv R S N hμ).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun s f => ?_
  simp [baseChangeMap_mulLeftMap, Matrix.transpose_map]

variable (R S N)

/-- **Change of coefficients on the Weyl module**: a linear form `φ` on the dual Weyl module over
`R` extends uniquely to an `S`-linear form on the dual Weyl module over `S` taking the value
`algebraMap R S (φ f)` at the image of `f`
(`TauCeti.DualWeylModule.weylBaseChangeMap_apply_baseChangeMap`). -/
noncomputable def weylBaseChangeMap :
    Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s) →ₗ[R]
      Module.Dual S (dualWeylModule S N fun s : Fin n => μ.rowLen s) :=
  (isBaseChange_baseChangeMap R S N hμ).toDual

variable {R S N}

@[simp]
theorem weylBaseChangeMap_apply_baseChangeMap
    (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s))
    (f : dualWeylModule R N fun s : Fin n => μ.rowLen s) :
    weylBaseChangeMap R S N hμ φ (baseChangeMap R S N _ f) = algebraMap R S (φ f) :=
  IsBaseChange.toDual_comp_apply _ φ f

variable (R S N) in
/-- **Base change of the Weyl module.** The Weyl module `W_S = Module.Dual S ∇_S` of the polynomial
model over an `R`-algebra `S` is the base change of `W_R`. For `R = ℤ`: the Weyl module over every
commutative ring is the base change of the Weyl lattice. -/
theorem isBaseChange_weylBaseChangeMap : IsBaseChange S (weylBaseChangeMap R S N hμ) :=
  haveI := Module.Free.of_basis (standardBasis R N hμ)
  haveI := Module.Finite.of_basis (standardBasis R N hμ)
  (isBaseChange_baseChangeMap R S N hμ).dual

/-- The change of coefficients on the Weyl modules carries the action of a square matrix `g` over
`R` to the action of its image over `S`. -/
theorem weylBaseChangeMap_polynomialWeylRep (g : Matrix (Fin N) (Fin N) R)
    (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s)) :
    weylBaseChangeMap R S N hμ (polynomialWeylRep R N _ g φ) =
      polynomialWeylRep S N _ (g.map (algebraMap R S)) (weylBaseChangeMap R S N hμ φ) := by
  refine (isBaseChange_baseChangeMap R S N hμ).algHom_ext _ _ fun f => ?_
  rw [polynomialWeylRep_apply_apply, ← Matrix.transpose_map, ← baseChangeMap_dualWeylRep,
    weylBaseChangeMap_apply_baseChangeMap, weylBaseChangeMap_apply_baseChangeMap,
    polynomialWeylRep_apply_apply]

/-- The change of coefficients on the Weyl modules sends the evaluation form at a matrix `y` over
`R` to the evaluation form at its image over `S`. -/
@[simp]
theorem weylBaseChangeMap_evalForm (y : Matrix (Fin N) (Fin n) R) :
    weylBaseChangeMap R S N hμ (evalForm y) = evalForm (y.map (algebraMap R S)) := by
  refine (isBaseChange_baseChangeMap R S N hμ).algHom_ext _ _ fun f => ?_
  rw [weylBaseChangeMap_apply_baseChangeMap, evalForm_map_baseChangeMap]

end Ring

section MultiPlace

variable (R S : Type*) {Φ : Type*} [DecidableEq Φ] (N : Φ → ℕ) {n : Φ → ℕ}

/-- **Change of coefficients on the multi-place dual Weyl module**: the `R`-linear map from the
multi-place dual Weyl module over `R` to the one over the `R`-algebra `S` that applies
`algebraMap R S` to the coefficients (`TauCeti.DualWeylModule.map_mem_multiDualWeylModule`). -/
noncomputable def multiBaseChangeMap [CommSemiring R] [CommSemiring S] [Algebra R S]
    (d : ∀ τ, Fin (n τ) → ℕ) :
    multiDualWeylModule R N d →ₗ[R] multiDualWeylModule S N d where
  toFun f := ⟨map (algebraMap R S) f, map_mem_multiDualWeylModule _ f.property⟩
  map_add' f g := by ext1; simp
  map_smul' r f := by
    ext1
    simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

@[simp]
theorem coe_multiBaseChangeMap_apply [CommSemiring R] [CommSemiring S] [Algebra R S]
    {d : ∀ τ, Fin (n τ) → ℕ} (f : multiDualWeylModule R N d) :
    (multiBaseChangeMap R S N d f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) S) =
      map (algebraMap R S) f :=
  (rfl)

variable [CommRing R] [CommRing S] [Algebra R S] {μ : Φ → YoungDiagram}
  (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)

/-- The change of coefficients sends the multi-place standard basis over `R` to the one over
`S`. -/
@[simp]
theorem multiBaseChangeMap_multiStandardBasis [Fintype Φ] (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    multiBaseChangeMap R S N (fun τ s ↦ (μ τ).rowLen s) (multiStandardBasis R N hμ T) =
      multiStandardBasis S N hμ T := by
  ext1
  simp [map_prod, map_rename, map_bideterminant]

include hμ in
/-- **Base change of the multi-place dual Weyl module.** For the row lengths of Young diagrams
`μ τ` with at most `n τ` rows, the multi-place dual Weyl module over an `R`-algebra `S` is the
base change of the one over `R`, along the change of coefficients. -/
theorem isBaseChange_multiBaseChangeMap [Finite Φ] :
    IsBaseChange S (multiBaseChangeMap R S N (n := n) fun τ s ↦ (μ τ).rowLen s) :=
  have := Fintype.ofFinite Φ
  (multiStandardBasis R N hμ).isBaseChange_of_map_basis (multiStandardBasis S N hμ) _
    (multiBaseChangeMap_multiStandardBasis R S N hμ)

/-- **The multi-place base change isomorphism** `S ⊗[R] ∇_R ≃ₗ[S] ∇_S` of the multi-place dual
Weyl modules of the row lengths of `μ`, sending `s ⊗ f` to `s` times the image of `f`. -/
noncomputable def multiBaseChangeEquiv [Finite Φ] :
    S ⊗[R] multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s) ≃ₗ[S]
      multiDualWeylModule (n := n) S N (fun τ s ↦ (μ τ).rowLen s) :=
  (isBaseChange_multiBaseChangeMap R S N hμ).equiv

variable {R S N}

@[simp]
theorem multiBaseChangeEquiv_tmul [Finite Φ] (s : S)
    (f : multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s) :
    multiBaseChangeEquiv R S N hμ (s ⊗ₜ f) = s • multiBaseChangeMap R S N _ f :=
  IsBaseChange.equiv_tmul _ s f

end MultiPlace

end DualWeylModule

end TauCeti
