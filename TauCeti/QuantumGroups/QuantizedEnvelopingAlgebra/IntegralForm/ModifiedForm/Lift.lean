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
multiplication by the elements of this sum. Then there is exactly one homomorphism of `R`-algebras
from the modified form to `B` with `u 1_μ ↦ u (e μ)`.

The construction works for any module `M` with a weight grading in place of the sum of the `e μ B`.
The data are vectors `q μ ∈ M` of weight `μ`, a map `j : M → B`, and `U_R`-linear maps `r n : M → M`
for `n ∈ M` that play the role of the right multiplications: `j (r n m) = j m * j n`, and
`r m (q μ)` is the component of `m` of weight `μ`. The map is then `u 1_μ ↦ j (u q_μ)`. The image of
`j` need not be a right ideal of `B`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.liftNonUnitalRingHom`: the ring homomorphism
  for an additive map `j`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.liftNonUnitalAlgHom`: the homomorphism of
  `R`-algebras for an `R`-linear map `j`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.existsUnique_nonUnitalAlgHom_of_idempotentSum`:
  the statement for orthogonal idempotents of `B`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §23.1.
-/

public section

open LaurentPolynomial DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-! ### The construction from a module with a weight grading -/

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M] {G : InternalGrading R M X}
  (hG : IsWeightGrading D G) (q : X → M) (hq : ∀ μ, q μ ∈ G.piece μ)

/-- The `U_R`-linear map with `1_μ ↦ q μ`. -/
private noncomputable def liftAux : ModifiedForm D R →ₗ[IntegralFormBaseChange D R] M :=
  lift M fun μ => (weightQuotientHomEquiv M μ).symm ⟨q μ, hG.piece_le μ (hq μ)⟩

private theorem liftAux_idem (μ : X) : liftAux hG q hq (idem D R μ) = q μ := by
  rw [liftAux, idem_def, lift_of, weightQuotientHomEquiv_symm_apply_weightGenerator]

variable (r : M → M →ₗ[IntegralFormBaseChange D R] M)

private theorem liftAux_mul (hr : ∀ μ m, r m (q μ) = decompose G.piece m μ)
    (x y : ModifiedForm D R) :
    liftAux hG q hq (x * y) = r (liftAux hG q hq y) (liftAux hG q hq x) := by
  -- Both sides are `U_R`-linear in `x`, so take `x = 1_μ`.
  have h : liftAux hG q hq ∘ₗ (isWeightGrading_grading D R).act y =
      r (liftAux hG q hq y) ∘ₗ liftAux hG q hq := by
    ext μ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← mul_def, liftAux_idem, idem_mul, hr]
    exact DirectSum.map_decompose_shift (grading D R).piece G.piece
      (liftAux hG q hq).toAddMonoidHom id Function.injective_id
      (fun _ _ hx => (isWeightGrading_grading D R).map_mem_piece hG (liftAux hG q hq) hx) μ y
  exact LinearMap.congr_fun h x

variable {B : Type*} [NonUnitalNonAssocSemiring B]

/-- **Ring homomorphisms out of the modified form.** Let `M` have a weight grading, let `q μ` have
weight `μ`, and let `j : M → B` be additive. Suppose that the `U_R`-linear maps `r n` on `M`, for
`n ∈ M`, satisfy `j (r n m) = j m * j n`, and that `r m (q μ)` is the component of `m` of weight
`μ`. Then `u 1_μ ↦ j (u q_μ)` is a ring homomorphism. -/
noncomputable def liftNonUnitalRingHom (j : M →+ B) (hj : ∀ n m, j (r n m) = j m * j n)
    (hr : ∀ μ m, r m (q μ) = decompose G.piece m μ) : ModifiedForm D R →ₙ+* B :=
  { j.comp (liftAux hG q hq).toAddMonoidHom with
    map_mul' := fun x y => (congrArg j (liftAux_mul hG q hq r hr x y)).trans (hj _ _) }

private theorem liftNonUnitalRingHom_apply (j : M →+ B) (hj : ∀ n m, j (r n m) = j m * j n)
    (hr : ∀ μ m, r m (q μ) = decompose G.piece m μ) (x : ModifiedForm D R) :
    liftNonUnitalRingHom hG q hq r j hj hr x = j (liftAux hG q hq x) := (rfl)

@[simp]
theorem liftNonUnitalRingHom_smul_idem (j : M →+ B) (hj : ∀ n m, j (r n m) = j m * j n)
    (hr : ∀ μ m, r m (q μ) = decompose G.piece m μ) (u : IntegralFormBaseChange D R) (μ : X) :
    liftNonUnitalRingHom hG q hq r j hj hr (u • idem D R μ) = j (u • q μ) := by
  rw [liftNonUnitalRingHom_apply, map_smul, liftAux_idem]

@[simp]
theorem liftNonUnitalRingHom_idem (j : M →+ B) (hj : ∀ n m, j (r n m) = j m * j n)
    (hr : ∀ μ m, r m (q μ) = decompose G.piece m μ) (μ : X) :
    liftNonUnitalRingHom hG q hq r j hj hr (idem D R μ) = j (q μ) := by
  simpa using liftNonUnitalRingHom_smul_idem hG q hq r j hj hr 1 μ

variable [Module R B]

/-- **Homomorphisms of `R`-algebras out of the modified form.** This is `liftNonUnitalRingHom` for
an `R`-linear map `j`. -/
noncomputable def liftNonUnitalAlgHom (j : M →ₗ[R] B) (hj : ∀ n m, j (r n m) = j m * j n)
    (hr : ∀ μ m, r m (q μ) = decompose G.piece m μ) : ModifiedForm D R →ₙₐ[R] B :=
  { liftNonUnitalRingHom hG q hq r j.toAddMonoidHom hj hr with
    map_smul' := map_smul (j ∘ₗ (liftAux hG q hq).restrictScalars R) }

@[simp]
theorem liftNonUnitalAlgHom_smul_idem (j : M →ₗ[R] B) (hj : ∀ n m, j (r n m) = j m * j n)
    (hr : ∀ μ m, r m (q μ) = decompose G.piece m μ) (u : IntegralFormBaseChange D R) (μ : X) :
    liftNonUnitalAlgHom hG q hq r j hj hr (u • idem D R μ) = j (u • q μ) :=
  liftNonUnitalRingHom_smul_idem hG q hq r j.toAddMonoidHom hj hr u μ

@[simp]
theorem liftNonUnitalAlgHom_idem (j : M →ₗ[R] B) (hj : ∀ n m, j (r n m) = j m * j n)
    (hr : ∀ μ m, r m (q μ) = decompose G.piece m μ) (μ : X) :
    liftNonUnitalAlgHom hG q hq r j hj hr (idem D R μ) = j (q μ) :=
  liftNonUnitalRingHom_idem hG q hq r j.toAddMonoidHom hj hr μ

/-! ### Orthogonal idempotents -/

/-- **The universal property of the modified form for orthogonal idempotents.** Let `e μ` be
orthogonal idempotents of an `R`-algebra `B` without unit. Let `U_R` act on the sum of the right
ideals `e μ B` such that `e μ B` has weight `μ` and the action commutes with right multiplication by
the elements of this sum. Then exactly one homomorphism of `R`-algebras maps `u 1_μ` to `u (e μ)`
for all `u` and `μ`. -/
theorem existsUnique_nonUnitalAlgHom_of_idempotentSum {B : Type*} [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] {e : X → B} (he : ∀ μ, e μ * e μ = e μ)
    (hne : ∀ μ ν, μ ≠ ν → e μ * e ν = 0)
    [Module (IntegralFormBaseChange D R) (idempotentSum R e)]
    [IsScalarTower R (IntegralFormBaseChange D R) (idempotentSum R e)]
    (hG : IsWeightGrading D (idempotentGrading R hne))
    (hr : ∀ (n : idempotentSum R e) (u : IntegralFormBaseChange D R) (x : idempotentSum R e),
      idempotentMulRight (n : B) (u • x) = u • idempotentMulRight (n : B) x) :
    ∃! f : ModifiedForm D R →ₙₐ[R] B, ∀ (u : IntegralFormBaseChange D R) (μ : X),
      f (u • idem D R μ) = (u • (⟨e μ, idempotentPiece_le_idempotentSum μ
        (mem_idempotentPiece.2 (he μ))⟩ : idempotentSum R e) : idempotentSum R e) := by
  let q (μ : X) : idempotentSum R e :=
    ⟨e μ, idempotentPiece_le_idempotentSum μ (mem_idempotentPiece.2 (he μ))⟩
  let r (n : idempotentSum R e) :
      idempotentSum R e →ₗ[IntegralFormBaseChange D R] idempotentSum R e :=
    { idempotentMulRight (n : B) with map_smul' := hr n }
  let f : ModifiedForm D R →ₙₐ[R] B := liftNonUnitalAlgHom hG q
    (fun μ => (mem_idempotentGrading_piece hne).2 (mem_idempotentPiece.2 (he μ))) r
    (idempotentSum R e).subtype (fun n m => coe_idempotentMulRight (n : B) m) fun μ m =>
      Subtype.ext ((coe_idempotentMulRight _ _).trans
        (coe_decompose_idempotentGrading hne m μ).symm)
  have hf (u : IntegralFormBaseChange D R) (μ : X) : f (u • idem D R μ) = (u • q μ :) :=
    liftNonUnitalAlgHom_smul_idem ..
  refine ⟨f, hf, fun g hg => ?_⟩
  have h : (g : ModifiedForm D R →+ B) = f := addMonoidHom_ext fun u μ =>
    (hg u μ).trans (hf u μ).symm
  exact NonUnitalAlgHom.ext fun x => DFunLike.congr_fun h x

end TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm
