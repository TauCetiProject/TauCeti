/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.MatrixPairing
public import TauCeti.Algebra.TemperleyLieb.Category.Rescale

/-!
# The evaluation functors from the Temperley–Lieb category to modules

Let `M` be a module over a commutative ring `R` with a basis `b` indexed by `Fin 2`. A self-duality
of `M` with closed circle `δ` determines an `R`-linear strong monoidal functor from the
Temperley–Lieb category `TauCeti.TLCat R δ` to `R`-modules, which sends `n` boundary points to the
`n`-th tensor power of `M`. This file treats two families of self-dualities.

* For a unit `q` and `δ = q + q⁻¹`, the functor `TauCeti.TLCat.evaluationFunctor` sends the cap to
  the bilinear form with matrix `!![0, q; 1, 0]`.
* For a unit `A` and `δ = -A² - A⁻²`, the functor `TauCeti.TLCat.evaluationFunctorNeg` sends the cap
  to the bilinear form with matrix `!![0, A; -A⁻¹, 0]`. For `A = 1` this form is alternating, and
  the functor is the one underlying the evaluation functor
  `TauCeti.SpecialLinear.evaluationFunctor` to the representations of `SL₂`.

At `q = -A²` the two loop values agree, and the second self-duality is the first one rescaled by
`-A`. So on the morphisms from `of n` to `of m` the first functor is `(-A) ^ ((n - m) / 2)` times
the second, and both give the same action of the Temperley–Lieb algebras on the tensor powers of
`M`.

The loop values are given by hypotheses `δ = q + q⁻¹` and `δ = -A² - A⁻²`, so that the functors can
be compared at `q = -A²`, where the two expressions are equal but not by definition.

## Main definitions

* `TauCeti.TLCat.evaluationFunctor`, `TauCeti.TLCat.evaluationFunctorNeg`: the two functors.
* `TauCeti.TLCat.evaluationFunctorObjIso`, `TauCeti.TLCat.evaluationFunctorNegObjIso`: their values
  on one boundary point are `M`.

The values on `n` boundary points and the actions of the diagram algebras are obtained from these
isomorphisms by `TauCeti.TLCat.objIsoTensorPow` and `TauCeti.TLCat.tensorPowAlgHom`.

## Main results

* `TauCeti.TLCat.evaluationFunctor_unique`, `TauCeti.TLCat.evaluationFunctorNeg_unique`: the
  functors are determined by the self-dualities of `M`.
* `TauCeti.TLCat.exists_rescaleFunctor_comp_evaluationFunctor_iso`,
  `TauCeti.TLCat.objIsoTensorPow_conj_evaluationFunctor_map`,
  `TauCeti.TLCat.tensorPowAlgHom_evaluationFunctor`: the comparison at `q = -A²`.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*,
  [arXiv:1002.0555](https://arxiv.org/abs/1002.0555), for the two sign conventions.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R} {M : Type u} [AddCommGroup M] [Module R M]
  (b : Module.Basis (Fin 2) R M)

section Pos

variable (q : Rˣ) (h : δ = q + ((q⁻¹ : Rˣ) : R))

include h in
private theorem finTwoPairing_circle :
    letI := b.finTwoPairing q
    η_ (ModuleCat.of R M) (ModuleCat.of R M) ≫ ε_ (ModuleCat.of R M) (ModuleCat.of R M) =
      δ • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [h]
  exact b.finTwoPairing_coevaluation_comp_evaluation q

/-- **The evaluation functor** at loop value `δ = q + q⁻¹`: the `R`-linear strong monoidal functor
determined by the self-duality `Module.Basis.finTwoPairing` of `M`, whose evaluation has the matrix
`!![0, q; 1, 0]`. -/
noncomputable def evaluationFunctor : TLCat R δ ⥤ ModuleCat.{u} R :=
  letI := b.finTwoPairing q
  lift R δ (ModuleCat.of R M) (finTwoPairing_circle b q h)

@[no_expose]
noncomputable instance : (evaluationFunctor b q h).Monoidal :=
  letI := b.finTwoPairing q
  inferInstanceAs (lift R δ (ModuleCat.of R M) (finTwoPairing_circle b q h)).Monoidal

instance : (evaluationFunctor b q h).Additive :=
  letI := b.finTwoPairing q
  inferInstanceAs (lift R δ (ModuleCat.of R M) (finTwoPairing_circle b q h)).Additive

instance : (evaluationFunctor b q h).Linear R :=
  letI := b.finTwoPairing q
  inferInstanceAs ((lift R δ (ModuleCat.of R M) (finTwoPairing_circle b q h)).Linear R)

/-- The value of `evaluationFunctor` at one boundary point is `M`. -/
noncomputable def evaluationFunctorObjIso :
    (evaluationFunctor b q h).obj (of 1) ≅ ModuleCat.of R M :=
  letI := b.finTwoPairing q
  liftObjIso R δ (ModuleCat.of R M) (finTwoPairing_circle b q h)

/-- The functor `evaluationFunctor` sends the self-duality of one boundary point, by the cup and the
cap, to the self-duality `Module.Basis.finTwoPairing` of `M`. -/
theorem evaluationFunctor_sendsSelfDuality :
    letI := b.finTwoPairing q
    SendsSelfDuality (evaluationFunctor b q h) (ModuleCat.of R M)
      (evaluationFunctorObjIso b q h) :=
  letI := b.finTwoPairing q
  lift_sendsSelfDuality R δ (ModuleCat.of R M) (finTwoPairing_circle b q h)

/-- **Uniqueness of `evaluationFunctor`**: an additive `R`-linear strong monoidal functor that sends
the self-duality of one boundary point to `Module.Basis.finTwoPairing` is monoidally isomorphic to
it, compatibly with the identifications of the images of the boundary point with `M`. -/
theorem evaluationFunctor_unique (G : TLCat R δ ⥤ ModuleCat.{u} R) [G.Monoidal] [G.Additive]
    [G.Linear R] (e : G.obj (of 1) ≅ ModuleCat.of R M)
    (he : letI := b.finTwoPairing q; SendsSelfDuality G (ModuleCat.of R M) e) :
    ∃ i : G ≅ evaluationFunctor b q h, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom ≫ (evaluationFunctorObjIso b q h).inv :=
  letI := b.finTwoPairing q
  lift_unique R δ (ModuleCat.of R M) (finTwoPairing_circle b q h) G e he

end Pos

section Neg

variable (A : Rˣ) (h : δ = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)

include h in
private theorem finTwoPairingNeg_circle :
    letI := b.finTwoPairingNeg A
    η_ (ModuleCat.of R M) (ModuleCat.of R M) ≫ ε_ (ModuleCat.of R M) (ModuleCat.of R M) =
      δ • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [h]
  exact b.finTwoPairingNeg_coevaluation_comp_evaluation A

/-- **The evaluation functor** at loop value `δ = -A² - A⁻²`: the `R`-linear strong monoidal functor
determined by the self-duality `Module.Basis.finTwoPairingNeg` of `M`, whose evaluation has the
matrix `!![0, A; -A⁻¹, 0]`. -/
noncomputable def evaluationFunctorNeg : TLCat R δ ⥤ ModuleCat.{u} R :=
  letI := b.finTwoPairingNeg A
  lift R δ (ModuleCat.of R M) (finTwoPairingNeg_circle b A h)

@[no_expose]
noncomputable instance : (evaluationFunctorNeg b A h).Monoidal :=
  letI := b.finTwoPairingNeg A
  inferInstanceAs (lift R δ (ModuleCat.of R M) (finTwoPairingNeg_circle b A h)).Monoidal

instance : (evaluationFunctorNeg b A h).Additive :=
  letI := b.finTwoPairingNeg A
  inferInstanceAs (lift R δ (ModuleCat.of R M) (finTwoPairingNeg_circle b A h)).Additive

instance : (evaluationFunctorNeg b A h).Linear R :=
  letI := b.finTwoPairingNeg A
  inferInstanceAs ((lift R δ (ModuleCat.of R M) (finTwoPairingNeg_circle b A h)).Linear R)

/-- The value of `evaluationFunctorNeg` at one boundary point is `M`. -/
noncomputable def evaluationFunctorNegObjIso :
    (evaluationFunctorNeg b A h).obj (of 1) ≅ ModuleCat.of R M :=
  letI := b.finTwoPairingNeg A
  liftObjIso R δ (ModuleCat.of R M) (finTwoPairingNeg_circle b A h)

/-- The functor `evaluationFunctorNeg` sends the self-duality of one boundary point, by the cup and
the cap, to the self-duality `Module.Basis.finTwoPairingNeg` of `M`. -/
theorem evaluationFunctorNeg_sendsSelfDuality :
    letI := b.finTwoPairingNeg A
    SendsSelfDuality (evaluationFunctorNeg b A h) (ModuleCat.of R M)
      (evaluationFunctorNegObjIso b A h) :=
  letI := b.finTwoPairingNeg A
  lift_sendsSelfDuality R δ (ModuleCat.of R M) (finTwoPairingNeg_circle b A h)

/-- **Uniqueness of `evaluationFunctorNeg`**: an additive `R`-linear strong monoidal functor that
sends the self-duality of one boundary point to `Module.Basis.finTwoPairingNeg` is monoidally
isomorphic to it, compatibly with the identifications of the images of the boundary point with
`M`. -/
theorem evaluationFunctorNeg_unique (G : TLCat R δ ⥤ ModuleCat.{u} R) [G.Monoidal] [G.Additive]
    [G.Linear R] (e : G.obj (of 1) ≅ ModuleCat.of R M)
    (he : letI := b.finTwoPairingNeg A; SendsSelfDuality G (ModuleCat.of R M) e) :
    ∃ i : G ≅ evaluationFunctorNeg b A h, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom ≫ (evaluationFunctorNegObjIso b A h).inv :=
  letI := b.finTwoPairingNeg A
  lift_unique R δ (ModuleCat.of R M) (finTwoPairingNeg_circle b A h) G e he

end Neg

/-! ### Comparison at `q = -A²` -/

section Comparison

variable (A : Rˣ) (h : δ = ((-A ^ 2 : Rˣ) : R) + (((-A ^ 2)⁻¹ : Rˣ) : R))
  (h' : δ = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)

private theorem evaluationFunctorNeg_sendsSelfDuality_rescale :
    @SendsSelfDuality _ _ _ _ _ _ (of 1) _ (evaluationFunctorNeg b A h') _ (ModuleCat.of R M)
      ((b.finTwoPairing (-A ^ 2)).rescale (-A)) (evaluationFunctorNegObjIso b A h') :=
  b.finTwoPairingNeg_eq_rescale A ▸ evaluationFunctorNeg_sendsSelfDuality b A h'

/-- **The two evaluation functors at `q = -A²`** differ by the rescaling functor which multiplies
the cup by `-A` and the cap by `(-A)⁻¹`: there is a monoidal isomorphism, compatible with the
identifications of the images of one boundary point with `M`. -/
theorem exists_rescaleFunctor_comp_evaluationFunctor_iso :
    ∃ i : rescaleFunctor (-A) ⋙ evaluationFunctor b (-A ^ 2) h ≅ evaluationFunctorNeg b A h',
      NatTrans.IsMonoidal i.hom ∧
        i.hom.app (of 1) =
          (evaluationFunctorObjIso b (-A ^ 2) h).hom ≫ (evaluationFunctorNegObjIso b A h').inv :=
  letI := b.finTwoPairing (-A ^ 2)
  exists_rescaleFunctor_comp_iso (evaluationFunctor_sendsSelfDuality b (-A ^ 2) h)
    (evaluationFunctorNeg_sendsSelfDuality_rescale b A h')

/-- **The factor between the two evaluation functors at `q = -A²`.** After the identification of the
values on `of n` and `of m` with tensor powers of `M`, a morphism from `of n` to `of m` is sent by
`evaluationFunctor` to `(-A) ^ ((n - m) / 2)` times its image under `evaluationFunctorNeg`. -/
theorem objIsoTensorPow_conj_evaluationFunctor_map {n m : ℕ} (f : (of n : TLCat R δ) ⟶ of m) :
    (objIsoTensorPow _ (evaluationFunctorObjIso b (-A ^ 2) h) n).inv ≫
        (evaluationFunctor b (-A ^ 2) h).map f ≫
          (objIsoTensorPow _ (evaluationFunctorObjIso b (-A ^ 2) h) m).hom =
      (((-A) ^ (((n : ℤ) - m) / 2) : Rˣ) : R) •
        ((objIsoTensorPow _ (evaluationFunctorNegObjIso b A h') n).inv ≫
          (evaluationFunctorNeg b A h').map f ≫
            (objIsoTensorPow _ (evaluationFunctorNegObjIso b A h') m).hom) := by
  let := b.finTwoPairing (-A ^ 2)
  by_cases hnm : Even (n + m)
  · have hexp : ((n : ℤ) - m) / 2 + ((m : ℤ) - n) / 2 = 0 := by
      rw [Nat.even_iff] at hnm
      omega
    rw [objIsoTensorPow_conj_map_of_rescale (evaluationFunctor_sendsSelfDuality b (-A ^ 2) h)
      (evaluationFunctorNeg_sendsSelfDuality_rescale b A h') f, smul_smul, ← Units.val_mul,
      ← zpow_add, hexp, zpow_zero, Units.val_one, one_smul]
  · simp [hom_eq_zero_of_not_even hnm f]

/-- **The two evaluation functors at `q = -A²` give the same action** of the Temperley–Lieb algebra
on the tensor powers of `M`. -/
theorem tensorPowAlgHom_evaluationFunctor (n : ℕ) :
    tensorPowAlgHom _ (evaluationFunctorObjIso b (-A ^ 2) h) n =
      tensorPowAlgHom _ (evaluationFunctorNegObjIso b A h') n :=
  letI := b.finTwoPairing (-A ^ 2)
  (tensorPowAlgHom_eq_of_rescale (evaluationFunctor_sendsSelfDuality b (-A ^ 2) h)
    (evaluationFunctorNeg_sendsSelfDuality_rescale b A h') n).symm

end Comparison

end TauCeti.TLCat
