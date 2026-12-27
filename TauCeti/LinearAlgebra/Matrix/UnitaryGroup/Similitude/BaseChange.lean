/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Similitude
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.Trace.BaseChange

/-!
# Change of rings for similitude groups of a sesquilinear form

Let `σ` be a ring endomorphism of a commutative `K`-algebra `A` and `Q` a square matrix over `A`. A
ring homomorphism `f : A → A'` which commutes with endomorphisms `σ`, `σ'` and is compatible with
`φ : K → K'` maps the similitudes `(g, c)` of `Q` to similitudes `(f(g), φ(c))` of `f(Q)`
(`Matrix.similitudeGroupOf.map`).

For a `K`-algebra `R` and `A' = R ⊗[K] A`, with `σ' = 1 ⊗ σ`, the trace form
`(x, y) ↦ Tr_{A'/R}(σ'(x)ᵀ Q y)` is the extension of scalars of the trace form of `A / K`
(`Matrix.sesqTraceForm_baseChange`). So for a finite separable extension of fields `F / K` the
similitudes of `Q` over `R ⊗[K] F` with multiplier in `Rˣ` are detected by the extended `R`-valued
trace form (`Matrix.mem_similitudeGroupOf_baseChange_iff_sesqTraceForm`), although `R ⊗[K] F` is in
general not a field. This describes the `R`-points of a unitary similitude group.

## Main definitions

* `Matrix.similitudeGroupOf.map`: change of rings for similitudes.

## Main results

* `Matrix.sesqTraceForm_baseChange`: trace forms commute with extension of scalars.
* `Matrix.mem_similitudeGroupOf_baseChange_iff_sesqTraceForm`: similitudes over `R ⊗[K] F` are
  detected by the trace form.
-/

public section

open Algebra.TensorProduct (includeRight lTensor)
open scoped TensorProduct

namespace Matrix

/-! ### Change of rings -/

namespace similitudeGroupOf

variable {n K K' A A' : Type*} [Fintype n] [DecidableEq n] [CommSemiring K] [CommSemiring K']
  [CommRing A] [CommRing A'] [Algebra K A] [Algebra K' A'] {σ : A →+* A} {σ' : A' →+* A'}
  {Q : Matrix n n A} {Q' : Matrix n n A'}

/-- **Change of rings for similitudes.** Let `f : A → A'` commute with `σ` and `σ'`, be compatible
with `φ : K → K'`, and send `Q` to `Q'`. Then a similitude `(g, c)` of `Q` is sent to the similitude
`(f(g), φ(c))` of `Q'`. -/
def map (f : A →+* A') (φ : K →+* K') (hφ : ∀ k, f (algebraMap K A k) = algebraMap K' A' (φ k))
    (hσ : ∀ a, f (σ a) = σ' (f a)) (hQ : Q.map f = Q') :
    similitudeGroupOf K σ Q →* similitudeGroupOf K' σ' Q' where
  toFun p := ⟨(GeneralLinearGroup.map f (p : GL n A × Kˣ).1,
      Units.map (φ : K →* K') (p : GL n A × Kˣ).2), by
    have h := congrArg (Matrix.map · f) (mem_similitudeGroupOf_iff.mp p.property)
    have hσ' : f ∘ σ = σ' ∘ f := funext hσ
    simp only [Matrix.map_mul, transpose_map, map_map, hσ'] at h
    rw [mem_similitudeGroupOf_iff, ← hQ]
    simp only [GeneralLinearGroup.val_map_apply, Units.coe_map, MonoidHom.coe_ofClass, map_map]
    rw [h, ← algebraMap_smul A, Matrix.map_smul' _ _ _ (map_mul f), hφ, algebraMap_smul]⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_mul' p q := Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))

variable {f : A →+* A'} {φ : K →+* K'} {hφ : ∀ k, f (algebraMap K A k) = algebraMap K' A' (φ k)}
  {hσ : ∀ a, f (σ a) = σ' (f a)} {hQ : Q.map f = Q'}

@[simp]
theorem coe_map (p : similitudeGroupOf K σ Q) :
    (similitudeGroupOf.map f φ hφ hσ hQ p : GL n A' × K'ˣ) =
      (GeneralLinearGroup.map f (p : GL n A × Kˣ).1,
        Units.map (φ : K →* K') (p : GL n A × Kˣ).2) :=
  (rfl)

/-- Change of rings commutes with the multiplier. -/
-- Not `@[simp]`: `multiplier_apply` rewrites the left-hand side first.
theorem multiplier_map (p : similitudeGroupOf K σ Q) :
    multiplier K' σ' Q' (similitudeGroupOf.map f φ hφ hσ hQ p) =
       Units.map (φ : K →* K') (multiplier K σ Q p) := by
  simp

/-- Change of rings along the identity is the identity. -/
@[simp]
theorem map_id {hφ : ∀ k, RingHom.id A (algebraMap K A k) = algebraMap K A (RingHom.id K k)}
    {hσ : ∀ a, RingHom.id A (σ a) = σ (RingHom.id A a)} {hQ : Q.map (RingHom.id A) = Q} :
    similitudeGroupOf.map (RingHom.id A) (RingHom.id K) hφ hσ hQ = MonoidHom.id _ :=
  MonoidHom.ext fun p ↦ Subtype.ext <| Prod.ext (by ext; simp) (by ext; simp)

/-- Change of rings along a composite is the composite of the changes of rings. -/
theorem map_comp {K'' A'' : Type*} [CommSemiring K''] [CommRing A''] [Algebra K'' A'']
    {σ'' : A'' →+* A''} {Q'' : Matrix n n A''} {g : A' →+* A''} {ψ : K' →+* K''}
    {hψ : ∀ k, g (algebraMap K' A' k) = algebraMap K'' A'' (ψ k)}
    {hσ' : ∀ a, g (σ' a) = σ'' (g a)} {hQ' : Q'.map g = Q''}
    {hψφ : ∀ k, g.comp f (algebraMap K A k) = algebraMap K'' A'' (ψ.comp φ k)}
    {hσ'' : ∀ a, g.comp f (σ a) = σ'' (g.comp f a)} {hQ'' : Q.map (g.comp f) = Q''} :
    similitudeGroupOf.map (g.comp f) (ψ.comp φ) hψφ hσ'' hQ'' =
      (similitudeGroupOf.map g ψ hψ hσ' hQ').comp (similitudeGroupOf.map f φ hφ hσ hQ) :=
  MonoidHom.ext fun p ↦ Subtype.ext <| Prod.ext (by ext; simp) (by ext; simp)

end similitudeGroupOf

/-! ### Trace forms -/

section Trace

variable {n K : Type*} [Fintype n] (R : Type*) [CommRing K] [CommRing R] [Algebra K R]

/-- **Trace forms commute with extension of scalars.** For a `K`-algebra `A` which is free as a
module, the trace form of `Q` over `R ⊗[K] A`, with `1 ⊗ σ` in place of `σ`, is the extension of
scalars to `R` of the trace form of `Q` over `A`, under `R ⊗[K] (n → A) ≃ (n → R ⊗[K] A)`. -/
theorem sesqTraceForm_baseChange [DecidableEq n] {A : Type*} [CommRing A] [Algebra K A]
    [Module.Free K A] (σ : A →ₐ[K] A) (Q : Matrix n n A) (x y : R ⊗[K] (n → A)) :
    sesqTraceForm R (lTensor (S := R) R σ)
        (Q.map (includeRight : A →ₐ[K] R ⊗[K] A))
        (TensorProduct.piRight K R R (fun _ ↦ A) x) (TensorProduct.piRight K R R (fun _ ↦ A) y) =
      (sesqTraceForm K σ Q).baseChange R x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul s y =>
      have h : (lTensor (S := R) R σ ∘ TensorProduct.piRight K R R (fun _ ↦ A) (r ⊗ₜ x)) ⬝ᵥ
          (Q.map (includeRight : A →ₐ[K] R ⊗[K] A) *ᵥ
            TensorProduct.piRight K R R (fun _ ↦ A) (s ⊗ₜ y)) =
          (r * s) ⊗ₜ[K] ((σ ∘ x) ⬝ᵥ (Q *ᵥ y)) := by
        simp [dotProduct, mulVec, TensorProduct.tmul_sum, Finset.mul_sum]
      rw [sesqTraceForm_apply, h, TauCeti.Algebra.trace_tmul,
        LinearMap.BilinForm.baseChange_tmul, sesqTraceForm_apply, Algebra.smul_def, mul_comm]

/-- **Similitudes over `R ⊗[K] F` are detected by the trace form.** Let `F / K` be a finite
separable extension of fields, `σ` a `K`-algebra endomorphism of `F` and `R` a commutative
`K`-algebra. A pair `(g, c)` of an invertible matrix over `R ⊗[K] F` and a unit of `R` is a
similitude of `Q` for `1 ⊗ σ` exactly when it scales the `R`-valued trace form by `c`. -/
theorem mem_similitudeGroupOf_baseChange_iff_sesqTraceForm {K : Type*} [Field K] [Algebra K R]
    [DecidableEq n] {F : Type*} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra.IsSeparable K F] {σ : F →ₐ[K] F} {Q : Matrix n n (R ⊗[K] F)}
    {p : GL n (R ⊗[K] F) × Rˣ} :
    p ∈ similitudeGroupOf R (lTensor (S := R) R σ : R ⊗[K] F →+* R ⊗[K] F) Q ↔
      ∀ x y : n → R ⊗[K] F,
        sesqTraceForm R (lTensor (S := R) R σ) Q ((p.1 : Matrix n n (R ⊗[K] F)) *ᵥ x)
            ((p.1 : Matrix n n (R ⊗[K] F)) *ᵥ y) =
          (p.2 : R) • sesqTraceForm R (lTensor (S := R) R σ) Q x y :=
  mem_similitudeGroupOf_iff_sesqTraceForm_of_nondegenerate <| by
    rw [TauCeti.Algebra.traceForm_baseChange]
    exact (traceForm_nondegenerate K F).baseChange R

end Trace

end Matrix
