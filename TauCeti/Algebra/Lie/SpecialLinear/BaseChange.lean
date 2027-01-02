/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.RestrictScalars
public import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
public import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.Algebra.Lie.BaseChange.Basic

/-!
# Extension of scalars of the special linear Lie algebra

A homomorphism `f : A → B` of commutative `R`-algebras applies entrywise to trace-zero matrices, and
gives a homomorphism `sl n A → sl n B` of Lie algebras over `R` (`LieAlgebra.SpecialLinear.map`).

For a commutative `R`-algebra `B`, the extension of scalars `B ⊗[R] sl n R` of the Lie algebra of
trace-zero matrices over `R` is the Lie algebra `sl n B`, by `b ⊗ x ↦ b x`
(`LieAlgebra.SpecialLinear.baseChangeEquiv`). This needs no hypothesis on `R` or on the matrix size:
a matrix unit `Eᵢᵢ` splits the trace, so `sl n R` is a direct summand of the matrices. The
isomorphism is the restriction of `B ⊗[R] Matrix n n R ≃ Matrix n n B`
(`LieAlgebra.SpecialLinear.coe_baseChangeEquiv`). It is natural in `B`
(`LieAlgebra.SpecialLinear.coe_baseChangeEquiv_map`), also for linear maps such as the derivations
of `B` (`LieAlgebra.SpecialLinear.coe_baseChangeEquiv_rTensor`).
-/

public section

noncomputable section

open Matrix
open scoped TensorProduct

namespace LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

section Map

variable {R A B C n : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
  [Algebra R B] [Algebra R C] [Fintype n] [DecidableEq n]

/-- **The entrywise map on trace-zero matrices**: the homomorphism `sl n A → sl n B` of Lie algebras
over `R` which applies a homomorphism `f : A → B` of `R`-algebras to the entries. -/
def map (f : A →ₐ[R] B) : sl n A →ₗ⁅R⁆ sl n B where
  toFun x := ⟨(x : Matrix n n A).map f, by
    rw [mem_sl_iff, ← AddMonoidHom.map_trace, mem_sl_iff.1 x.property, map_zero]⟩
  map_add' x y := Subtype.ext (map_add f.mapMatrix x.val y.val)
  map_smul' r x := Subtype.ext (map_smul f.mapMatrix r x.val)
  map_lie' {x y} := Subtype.ext (by simp [Ring.lie_def, Matrix.map_sub, Matrix.map_mul])

/-- The matrix of `map f x` is obtained by applying `f` to the entries of `x`. -/
@[simp]
theorem coe_map (f : A →ₐ[R] B) (x : sl n A) :
    (map f x : Matrix n n B) = (x : Matrix n n A).map f :=
  (rfl)

/-- The entrywise map along the identity is the identity. -/
@[simp]
theorem map_id : map (n := n) (AlgHom.id R A) = LieHom.id :=
  LieHom.ext fun x ↦ Subtype.ext (by simp)

/-- The entrywise map along a composite is the composite of the entrywise maps. -/
theorem map_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    map (n := n) (g.comp f) = (map g).comp (map f) :=
  LieHom.ext fun x ↦ Subtype.ext (by simp [Matrix.map_map])

/-- The matrix of the image of `x` under the entrywise map along `R → B`. -/
theorem coe_map_ofId (x : sl n R) :
    (map (Algebra.ofId R B) x : Matrix n n B) = (x : Matrix n n R).map (algebraMap R B) :=
  Matrix.ext fun i j ↦ by simp [Algebra.ofId_apply]

end Map

variable (R B n : Type*) [CommRing R] [CommRing B] [Algebra R B] [Fintype n] [DecidableEq n]

variable {R B n} in
/-- The matrix of the image of a tensor under the `B`-linear extension of the entrywise map. -/
private theorem coe_liftBaseChange_map (u : B ⊗[R] sl n R) :
    ((map (n := n) (Algebra.ofId R B)).liftBaseChange B u : Matrix n n B) =
      TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n
        (((sl n R).incl : sl n R →ₗ[R] Matrix n n R).baseChange B u) := by
  induction u with
  | add u v hu hv => simp only [map_add, AddMemClass.coe_add, hu, hv]
  | tmul b x => simp [-coe_map, coe_map_ofId]

private theorem bijective_liftBaseChange_map :
    Function.Bijective ((map (n := n) (Algebra.ofId R B)).liftBaseChange B) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · have := (inferInstance : Subsingleton (sl n R))
    exact ⟨Function.injective_of_subsingleton _, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  -- `r x = x - tr x • Eᵢᵢ` is a retraction of the matrices onto the trace-zero matrices.
  let j : sl n R →ₗ[R] Matrix n n R := (sl n R).incl
  let r : Matrix n n R →ₗ[R] sl n R :=
    (LinearMap.id - (singleLinearMap R i i).comp (traceLinearMap n R R)).codRestrict
      (sl n R).toSubmodule fun x ↦ by simp [mem_sl_iff]
  have hr (x : Matrix n n R) : (r x : Matrix n n R) = x - Matrix.single i i x.trace :=
    -- by definition of `r`, with values in `sl n R`
    rfl
  have hrj : r ∘ₗ j = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext <| by
    simp [j, hr, mem_sl_iff.1 x.property]
  have h (A : B ⊗[R] Matrix n n R) :
      ((map (Algebra.ofId R B)).liftBaseChange B (r.baseChange B A) : Matrix n n B) =
        TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n A -
          Matrix.single i i (TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n A).trace := by
    induction A with
    | add A A' hA hA' =>
      simp only [map_add, AddMemClass.coe_add, hA, hA', trace_add, single_add]
      abel
    | tmul b x => simp [-coe_map, coe_map_ofId, hr, smul_sub, ← AddMonoidHom.map_trace,
      Matrix.map_sub]
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun X ↦
    ⟨r.baseChange B ((TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n).symm X), Subtype.ext ?_⟩⟩
  · have hu' : j.baseChange B u = 0 := by
      have hE := coe_liftBaseChange_map u
      rw [hu] at hE
      exact (map_eq_zero_iff _ (TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n).injective).1 hE.symm
    rw [← LinearMap.id_apply (R := B) u, ← LinearMap.baseChange_id, ← hrj,
      LinearMap.baseChange_comp, LinearMap.comp_apply, hu', map_zero]
  · rw [h, AlgEquiv.apply_symm_apply, mem_sl_iff.1 X.property, Matrix.single_zero, sub_zero]

/-- **Extension of scalars of trace-zero matrices**: `B ⊗[R] sl n R ≃ sl n B`, by
`b ⊗ x ↦ b x`. -/
def baseChangeEquiv : B ⊗[R] sl n R ≃ₗ⁅B⁆ sl n B :=
  LieEquiv.ofBijective _ (bijective_liftBaseChange_map R B n)

variable {R B n}

/-- The extension of scalars of `sl n R` is compatible with that of all matrices: the matrix of an
element of `B ⊗ sl n R` is that of its image in `B ⊗ Matrix n n R`. -/
-- Not a `simp` lemma: it would preempt the more specific `simp` lemmas on this matrix below.
theorem coe_baseChangeEquiv (u : B ⊗[R] sl n R) :
    (baseChangeEquiv R B n u : Matrix n n B) =
      TauCeti.Algebra.matrixBaseChangeAlgEquiv R B n
        (((sl n R).incl : sl n R →ₗ[R] Matrix n n R).baseChange B u) :=
  -- by definition, `baseChangeEquiv` is the extension of the entrywise map
  coe_liftBaseChange_map u

/-- The matrix of `b ⊗ x` is `b x`. -/
@[simp]
theorem coe_baseChangeEquiv_tmul (b : B) (x : sl n R) :
    (baseChangeEquiv R B n (b ⊗ₜ x) : Matrix n n B) =
      b • (x : Matrix n n R).map (algebraMap R B) := by
  simp [coe_baseChangeEquiv]

/-- On `1 ⊗ x` the extension of scalars is the entrywise map along `R → B`. -/
theorem baseChangeEquiv_one_tmul (x : sl n R) :
    baseChangeEquiv R B n (1 ⊗ₜ x) = map (Algebra.ofId R B) x :=
  Subtype.ext (by rw [coe_baseChangeEquiv_tmul, one_smul, coe_map_ofId])

/-- Let `g : B → B'` be an `R`-linear map between commutative `R`-algebras, for instance a
derivation of `B`. The matrix over `B'` of the image of `u` under `B ⊗ sl n R → B' ⊗ sl n R` is
obtained by applying `g` to the entries of the matrix of `u`. -/
@[simp]
theorem coe_baseChangeEquiv_rTensor {B' : Type*} [CommRing B'] [Algebra R B'] (g : B →ₗ[R] B')
    (u : B ⊗[R] sl n R) :
    (baseChangeEquiv R B' n (g.rTensor (sl n R) u) : Matrix n n B') =
      (baseChangeEquiv R B n u : Matrix n n B).map g := by
  have h := LieHom.baseChange_rTensor (sl n R).incl g u
  simp only [← LieHom.coe_toLinearMap, LieHom.coe_baseChange] at h
  rw [coe_baseChangeEquiv, h, TauCeti.Algebra.matrixBaseChangeAlgEquiv_rTensor, coe_baseChangeEquiv]

/-- **Naturality in the coefficient algebra**: for a homomorphism `g : B → B'` of `R`-algebras, the
matrix over `B'` of the image of `u` under `B ⊗ sl n R → B' ⊗ sl n R` is obtained by applying `g` to
the entries of the matrix of `u`. -/
@[simp]
theorem coe_baseChangeEquiv_map {B' : Type*} [CommRing B'] [Algebra R B'] (g : B →ₐ[R] B')
    (u : B ⊗[R] sl n R) :
    (baseChangeEquiv R B' n (ExtendScalars.map g LieHom.id u) : Matrix n n B') =
      (baseChangeEquiv R B n u : Matrix n n B).map g := by
  rw [ExtendScalars.map_lieHomId_eq_rTensor, coe_baseChangeEquiv_rTensor, AlgHom.coe_toLinearMap]

/-- The `B`-bilinear extension of the trace form of `sl n R` is the trace of the product of matrices
over `B`. -/
theorem baseChange_traceForm_apply (u v : B ⊗[R] sl n R) :
    (traceForm R n).baseChange B u v =
      ((baseChangeEquiv R B n u : Matrix n n B) * baseChangeEquiv R B n v).trace := by
  induction u with
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | tmul b x =>
    induction v with
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂, mul_add]
    | tmul c y =>
      simp only [LinearMap.BilinForm.baseChange_tmul, traceForm_apply, coe_baseChangeEquiv_tmul,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, trace_smul, ← AddMonoidHom.map_trace,
        smul_eq_mul]
      rw [Algebra.smul_def]
      ring

/-- The image in `sl n B` of a trace-zero matrix `x` over `R` corresponds to `1 ⊗ x`. -/
@[simp]
theorem baseChangeEquiv_symm_map (x : sl n R) :
    (baseChangeEquiv R B n).symm (map (Algebra.ofId R B) x) = 1 ⊗ₜ x := by
  rw [LieEquiv.symm_apply_eq, baseChangeEquiv_one_tmul]

end LieAlgebra.SpecialLinear
