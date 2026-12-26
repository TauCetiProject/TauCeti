/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.IdempotentSum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.Basic

/-!
# Homomorphisms out of the modified form

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra, `U_R` the specialization of Lusztig's integral form,
and `⨁_μ U_R 1_μ` its modified form. Let `B` be an `R`-algebra, in general without a unit, with
orthogonal idempotents `e μ` indexed by the weight lattice. Suppose that `U_R` acts on the sum of
the right ideals `e μ B` such that `e μ B` has weight `μ` and the action commutes with right
multiplication by `B`. Then there is exactly one homomorphism of `R`-algebras from the modified form
to `B` with `u 1_μ ↦ u (e μ)`.

The construction works for any module `M` with a weight grading in place of the sum of the `e μ B`.
The data are vectors `q μ ∈ M` of weight `μ`, a map `j : M → B`, and `U_R`-linear maps `r b : M → M`
that play the role of the right multiplications: `j (r b m) = j m * b`, and `r (j m) (q μ)` is the
component of `m` of weight `μ`. The map is then `u 1_μ ↦ j (u q_μ)`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.liftRingHom`: the ring homomorphism for an
  additive map `j`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.liftAlgHom`: the homomorphism of `R`-algebras for
  an `R`-linear map `j`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.addMonoidHom_ext`: an additive map out of the
  modified form is determined by its values on the `u 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.existsUnique_algHom_of_idempotentSum`: the
  statement for orthogonal idempotents of `B`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §23.1.
-/

public section

open LaurentPolynomial DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- An additive map out of the modified form is determined by its values on the `u 1_μ`. -/
theorem addMonoidHom_ext {B : Type*} [AddZeroClass B] {f g : ModifiedForm D R →+ B}
    (h : ∀ (u : IntegralFormBaseChange D R) (μ : X), f (u • idem D R μ) = g (u • idem D R μ)) :
    f = g := by
  ext x
  induction x using induction_on with
  | smul_idem μ u => exact h u μ
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-! ### The construction from a module with a weight grading -/

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M] {G : InternalGrading R M X}
  (hG : IsWeightGrading D G) (q : X → M) (hq : ∀ μ, q μ ∈ G.piece μ)

/-- The `U_R`-linear map with `1_μ ↦ q μ`. -/
private noncomputable def liftAux : ModifiedForm D R →ₗ[IntegralFormBaseChange D R] M :=
  lift M fun μ => (weightQuotientHomEquiv M μ).symm ⟨q μ, hG.piece_le μ (hq μ)⟩

private theorem liftAux_idem (μ : X) : liftAux hG q hq (idem D R μ) = q μ := by
  rw [liftAux, idem_def, lift_of, weightQuotientHomEquiv_symm_apply_weightGenerator]

variable {B : Type*} [NonUnitalNonAssocSemiring B] (r : B → M →ₗ[IntegralFormBaseChange D R] M)

private theorem liftAux_mul (j : M →+ B) (hr : ∀ μ m, r (j m) (q μ) = decompose G.piece m μ)
    (x y : ModifiedForm D R) :
    liftAux hG q hq (x * y) = r (j (liftAux hG q hq y)) (liftAux hG q hq x) := by
  -- Both sides are `U_R`-linear in `x`, so take `x = 1_μ`.
  have h : liftAux hG q hq ∘ₗ (isWeightGrading_grading D R).act y =
      r (j (liftAux hG q hq y)) ∘ₗ liftAux hG q hq := by
    ext μ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← mul_def, liftAux_idem, idem_mul, hr]
    exact DirectSum.map_decompose_shift (grading D R).piece G.piece
      (liftAux hG q hq).toAddMonoidHom id Function.injective_id
      (fun _ _ hx => (isWeightGrading_grading D R).map_mem_piece hG (liftAux hG q hq) hx) μ y
  exact LinearMap.congr_fun h x

/-- **Ring homomorphisms out of the modified form.** Let `M` have a weight grading, let `q μ` have
weight `μ`, and let `j : M → B` be additive. Suppose that the `U_R`-linear maps `r b` on `M` satisfy
`j (r b m) = j m * b`, and that `r (j m) (q μ)` is the component of `m` of weight `μ`. Then
`u 1_μ ↦ j (u q_μ)` is a ring homomorphism. -/
noncomputable def liftRingHom (j : M →+ B) (hj : ∀ b m, j (r b m) = j m * b)
    (hr : ∀ μ m, r (j m) (q μ) = decompose G.piece m μ) : ModifiedForm D R →ₙ+* B where
  toFun x := j (liftAux hG q hq x)
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]
  map_mul' x y := by rw [liftAux_mul hG q hq r j hr, hj]

private theorem liftRingHom_apply (j : M →+ B) (hj : ∀ b m, j (r b m) = j m * b)
    (hr : ∀ μ m, r (j m) (q μ) = decompose G.piece m μ) (x : ModifiedForm D R) :
    liftRingHom hG q hq r j hj hr x = j (liftAux hG q hq x) := (rfl)

@[simp]
theorem liftRingHom_smul_idem (j : M →+ B) (hj : ∀ b m, j (r b m) = j m * b)
    (hr : ∀ μ m, r (j m) (q μ) = decompose G.piece m μ) (u : IntegralFormBaseChange D R) (μ : X) :
    liftRingHom hG q hq r j hj hr (u • idem D R μ) = j (u • q μ) := by
  rw [liftRingHom_apply, map_smul, liftAux_idem]

@[simp]
theorem liftRingHom_idem (j : M →+ B) (hj : ∀ b m, j (r b m) = j m * b)
    (hr : ∀ μ m, r (j m) (q μ) = decompose G.piece m μ) (μ : X) :
    liftRingHom hG q hq r j hj hr (idem D R μ) = j (q μ) := by
  simpa using liftRingHom_smul_idem hG q hq r j hj hr 1 μ

variable [Module R B]

/-- **Homomorphisms of `R`-algebras out of the modified form.** This is `liftRingHom` for an
`R`-linear map `j`. -/
noncomputable def liftAlgHom (j : M →ₗ[R] B) (hj : ∀ b m, j (r b m) = j m * b)
    (hr : ∀ μ m, r (j m) (q μ) = decompose G.piece m μ) : ModifiedForm D R →ₙₐ[R] B :=
  { liftRingHom hG q hq r j.toAddMonoidHom hj hr with
    map_smul' := fun c x => by
      -- The function of `liftRingHom` is by definition `j ∘ liftAux`.
      change j (liftAux hG q hq (c • x)) = c • j (liftAux hG q hq x)
      rw [LinearMap.map_smul_of_tower, map_smul] }

@[simp]
theorem liftAlgHom_smul_idem (j : M →ₗ[R] B) (hj : ∀ b m, j (r b m) = j m * b)
    (hr : ∀ μ m, r (j m) (q μ) = decompose G.piece m μ) (u : IntegralFormBaseChange D R) (μ : X) :
    liftAlgHom hG q hq r j hj hr (u • idem D R μ) = j (u • q μ) :=
  liftRingHom_smul_idem hG q hq r j.toAddMonoidHom hj hr u μ

@[simp]
theorem liftAlgHom_idem (j : M →ₗ[R] B) (hj : ∀ b m, j (r b m) = j m * b)
    (hr : ∀ μ m, r (j m) (q μ) = decompose G.piece m μ) (μ : X) :
    liftAlgHom hG q hq r j hj hr (idem D R μ) = j (q μ) :=
  liftRingHom_idem hG q hq r j.toAddMonoidHom hj hr μ

/-! ### Orthogonal idempotents -/

/-- **The universal property of the modified form for orthogonal idempotents.** Let `e μ` be
orthogonal idempotents of an `R`-algebra `B` without unit. Let `U_R` act on the sum of the right
ideals `e μ B` such that `e μ B` has weight `μ` and the action commutes with right multiplication by
`B`. Then exactly one homomorphism of `R`-algebras maps `u 1_μ` to `u (e μ)` for all `u` and
`μ`. -/
theorem existsUnique_algHom_of_idempotentSum {B : Type*} [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] {e : X → B} (he : ∀ μ, e μ * e μ = e μ)
    (hne : ∀ μ ν, μ ≠ ν → e μ * e ν = 0)
    [Module (IntegralFormBaseChange D R) (idempotentSum R e)]
    [IsScalarTower R (IntegralFormBaseChange D R) (idempotentSum R e)]
    (hG : IsWeightGrading D (idempotentGrading R hne))
    (hr : ∀ (b : B) (u : IntegralFormBaseChange D R) (x : idempotentSum R e),
      idempotentMulRight b (u • x) = u • idempotentMulRight b x) :
    ∃! f : ModifiedForm D R →ₙₐ[R] B, ∀ (u : IntegralFormBaseChange D R) (μ : X),
      f (u • idem D R μ) = (u • (⟨e μ, idempotentPiece_le_idempotentSum μ
        (mem_idempotentPiece.2 (he μ))⟩ : idempotentSum R e) : idempotentSum R e) := by
  let q (μ : X) : idempotentSum R e :=
    ⟨e μ, idempotentPiece_le_idempotentSum μ (mem_idempotentPiece.2 (he μ))⟩
  let r (b : B) : idempotentSum R e →ₗ[IntegralFormBaseChange D R] idempotentSum R e :=
    { idempotentMulRight b with map_smul' := hr b }
  let f : ModifiedForm D R →ₙₐ[R] B := liftAlgHom hG q
    (fun μ => (mem_idempotentGrading_piece hne).2 (mem_idempotentPiece.2 (he μ))) r
    (idempotentSum R e).subtype (fun b m => coe_idempotentMulRight b m) fun μ m =>
      Subtype.ext ((coe_idempotentMulRight _ _).trans
        (coe_decompose_idempotentGrading hne m μ).symm)
  have hf (u : IntegralFormBaseChange D R) (μ : X) : f (u • idem D R μ) = (u • q μ :) :=
    liftAlgHom_smul_idem ..
  refine ⟨f, hf, fun g hg => ?_⟩
  have h : (g : ModifiedForm D R →+ B) = f := addMonoidHom_ext fun u μ =>
    (hg u μ).trans (hf u μ).symm
  exact NonUnitalAlgHom.ext fun x => DFunLike.congr_fun h x

end TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm
