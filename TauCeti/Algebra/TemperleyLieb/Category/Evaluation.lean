/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.MatrixPairing
public import TauCeti.Algebra.TemperleyLieb.Category.Rescale
public import TauCeti.Algebra.TemperleyLieb.JonesDelta

/-!
# The evaluation functors from the Temperley–Lieb category to modules

Let `M` be a module over a commutative ring `R` with a basis `b` indexed by `Fin 2`. A self-duality
of `M` with closed circle `δ` determines an `R`-linear strong monoidal functor from the
Temperley–Lieb category `TauCeti.TLCat R δ` to `R`-modules, which sends `n` boundary points to the
`n`-th tensor power of `M`. This file treats two families of self-dualities.

* For a unit `q` and `δ = q + q⁻¹`, the functor `Module.Basis.temperleyLiebFunctor` sends the cap to
  the bilinear form with matrix `!![0, q; 1, 0]`.
* For a unit `A` and `δ = -A² - A⁻²`, the functor `Module.Basis.temperleyLiebFunctorNeg` sends the
  cap to the bilinear form with matrix `!![0, A; -A⁻¹, 0]`. For `A = 1` this form is alternating,
  and the functor is the one underlying the evaluation functor
  `TauCeti.SpecialLinear.evaluationFunctor` to the representations of `SL₂`.

At `q = -A²` the two loop values agree, and the second self-duality is the first one rescaled by
`-A`. So on the morphisms from `of n` to `of m` the first functor is `(-A) ^ ((n - m) / 2)` times
the second, and both give the same action of the Temperley–Lieb algebras on the tensor powers of
`M`.

The loop values are given by hypotheses `δ = q + q⁻¹` and `δ = -A² - A⁻²`, so that the functors can
be compared at `q = -A²`, where the two expressions are equal
(`Units.val_neg_sq_add_val_inv_neg_sq`) but not by definition.

## Main definitions

* `Module.Basis.temperleyLiebFunctor`, `Module.Basis.temperleyLiebFunctorNeg`: the two functors.
* `Module.Basis.temperleyLiebFunctorObjIso`, `Module.Basis.temperleyLiebFunctorNegObjIso`: their
  values on one boundary point are `M`.

The values on `n` boundary points and the actions of the diagram algebras are obtained from these
isomorphisms by `CategoryTheory.Functor.temperleyLiebObjIso` and
`CategoryTheory.Functor.temperleyLiebAlgHom`.

## Main results

* `Module.Basis.temperleyLiebFunctor_unique`, `Module.Basis.temperleyLiebFunctorNeg_unique`: the
  functors are determined by the self-dualities of `M`.
* `Module.Basis.exists_temperleyLiebRescale_comp_temperleyLiebFunctor_iso`,
  `Module.Basis.temperleyLiebObjIso_conj_temperleyLiebFunctor_map`,
  `Module.Basis.temperleyLiebAlgHom_temperleyLiebFunctor`: the comparison at `q = -A²`.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*,
  [arXiv:1002.0555](https://arxiv.org/abs/1002.0555), for the two sign conventions.
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.TLCat

namespace Module.Basis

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
noncomputable def temperleyLiebFunctor : TLCat R δ ⥤ ModuleCat.{u} R :=
  letI := b.finTwoPairing q
  TLCat.lift R δ (ModuleCat.of R M) (b.finTwoPairing_circle q h)

-- `b.temperleyLiebFunctor q h` is `TLCat.lift _ _ _ _` by definition. The instances, the value at
-- one boundary point, the self-duality and the uniqueness below are those of `TLCat.lift`.

@[no_expose]
noncomputable instance : (b.temperleyLiebFunctor q h).Monoidal :=
  letI := b.finTwoPairing q
  inferInstanceAs (TLCat.lift R δ (ModuleCat.of R M) (b.finTwoPairing_circle q h)).Monoidal

instance : (b.temperleyLiebFunctor q h).Additive :=
  letI := b.finTwoPairing q
  inferInstanceAs (TLCat.lift R δ (ModuleCat.of R M) (b.finTwoPairing_circle q h)).Additive

instance : (b.temperleyLiebFunctor q h).Linear R :=
  letI := b.finTwoPairing q
  inferInstanceAs ((TLCat.lift R δ (ModuleCat.of R M) (b.finTwoPairing_circle q h)).Linear R)

/-- The value of `temperleyLiebFunctor` at one boundary point is `M`. -/
noncomputable def temperleyLiebFunctorObjIso :
    (b.temperleyLiebFunctor q h).obj (of 1) ≅ ModuleCat.of R M :=
  letI := b.finTwoPairing q
  TLCat.liftObjIso R δ (ModuleCat.of R M) (b.finTwoPairing_circle q h)

/-- The functor `temperleyLiebFunctor` sends the self-duality of one boundary point, by the cup and
the cap, to the self-duality `Module.Basis.finTwoPairing` of `M`. -/
theorem temperleyLiebFunctor_sendsSelfDuality :
    letI := b.finTwoPairing q
    SendsSelfDuality (b.temperleyLiebFunctor q h) (ModuleCat.of R M)
      (b.temperleyLiebFunctorObjIso q h) :=
  letI := b.finTwoPairing q
  TLCat.lift_sendsSelfDuality R δ (ModuleCat.of R M) (b.finTwoPairing_circle q h)

/-- **Uniqueness of `temperleyLiebFunctor`**: an additive `R`-linear strong monoidal functor that
sends the self-duality of one boundary point to `Module.Basis.finTwoPairing` is monoidally
isomorphic to it, compatibly with the identifications of the images of the boundary point with
`M`. -/
theorem temperleyLiebFunctor_unique (G : TLCat R δ ⥤ ModuleCat.{u} R) [G.Monoidal] [G.Additive]
    [G.Linear R] (e : G.obj (of 1) ≅ ModuleCat.of R M)
    (he : letI := b.finTwoPairing q; SendsSelfDuality G (ModuleCat.of R M) e) :
    ∃ i : G ≅ b.temperleyLiebFunctor q h, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom ≫ (b.temperleyLiebFunctorObjIso q h).inv :=
  letI := b.finTwoPairing q
  TLCat.lift_unique R δ (ModuleCat.of R M) (b.finTwoPairing_circle q h) G e he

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
noncomputable def temperleyLiebFunctorNeg : TLCat R δ ⥤ ModuleCat.{u} R :=
  letI := b.finTwoPairingNeg A
  TLCat.lift R δ (ModuleCat.of R M) (b.finTwoPairingNeg_circle A h)

-- `b.temperleyLiebFunctorNeg A h` is `TLCat.lift _ _ _ _` by definition. The instances, the value
-- at one boundary point, the self-duality and the uniqueness below are those of `TLCat.lift`.

@[no_expose]
noncomputable instance : (b.temperleyLiebFunctorNeg A h).Monoidal :=
  letI := b.finTwoPairingNeg A
  inferInstanceAs (TLCat.lift R δ (ModuleCat.of R M) (b.finTwoPairingNeg_circle A h)).Monoidal

instance : (b.temperleyLiebFunctorNeg A h).Additive :=
  letI := b.finTwoPairingNeg A
  inferInstanceAs (TLCat.lift R δ (ModuleCat.of R M) (b.finTwoPairingNeg_circle A h)).Additive

instance : (b.temperleyLiebFunctorNeg A h).Linear R :=
  letI := b.finTwoPairingNeg A
  inferInstanceAs ((TLCat.lift R δ (ModuleCat.of R M) (b.finTwoPairingNeg_circle A h)).Linear R)

/-- The value of `temperleyLiebFunctorNeg` at one boundary point is `M`. -/
noncomputable def temperleyLiebFunctorNegObjIso :
    (b.temperleyLiebFunctorNeg A h).obj (of 1) ≅ ModuleCat.of R M :=
  letI := b.finTwoPairingNeg A
  TLCat.liftObjIso R δ (ModuleCat.of R M) (b.finTwoPairingNeg_circle A h)

/-- The functor `temperleyLiebFunctorNeg` sends the self-duality of one boundary point, by the cup
and the cap, to the self-duality `Module.Basis.finTwoPairingNeg` of `M`. -/
theorem temperleyLiebFunctorNeg_sendsSelfDuality :
    letI := b.finTwoPairingNeg A
    SendsSelfDuality (b.temperleyLiebFunctorNeg A h) (ModuleCat.of R M)
      (b.temperleyLiebFunctorNegObjIso A h) :=
  letI := b.finTwoPairingNeg A
  TLCat.lift_sendsSelfDuality R δ (ModuleCat.of R M) (b.finTwoPairingNeg_circle A h)

/-- **Uniqueness of `temperleyLiebFunctorNeg`**: an additive `R`-linear strong monoidal functor that
sends the self-duality of one boundary point to `Module.Basis.finTwoPairingNeg` is monoidally
isomorphic to it, compatibly with the identifications of the images of the boundary point with
`M`. -/
theorem temperleyLiebFunctorNeg_unique (G : TLCat R δ ⥤ ModuleCat.{u} R) [G.Monoidal] [G.Additive]
    [G.Linear R] (e : G.obj (of 1) ≅ ModuleCat.of R M)
    (he : letI := b.finTwoPairingNeg A; SendsSelfDuality G (ModuleCat.of R M) e) :
    ∃ i : G ≅ b.temperleyLiebFunctorNeg A h, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom ≫ (b.temperleyLiebFunctorNegObjIso A h).inv :=
  letI := b.finTwoPairingNeg A
  TLCat.lift_unique R δ (ModuleCat.of R M) (b.finTwoPairingNeg_circle A h) G e he

end Neg

/-! ### Comparison at `q = -A²` -/

section Comparison

variable (A : Rˣ) (h : δ = ((-A ^ 2 : Rˣ) : R) + (((-A ^ 2)⁻¹ : Rˣ) : R))

/-- The second functor at `A`, with its loop value written as that of the first at `q = -A²`. -/
local notation "F₋" =>
  b.temperleyLiebFunctorNeg A (h.trans A.val_neg_sq_add_val_inv_neg_sq)

/-- The value of `F₋` at one boundary point. -/
local notation "e₋" =>
  b.temperleyLiebFunctorNegObjIso A (h.trans A.val_neg_sq_add_val_inv_neg_sq)

private theorem temperleyLiebFunctorNeg_sendsSelfDuality_rescale :
    @SendsSelfDuality _ _ _ _ _ _ (of 1) _ F₋ _ (ModuleCat.of R M)
      ((b.finTwoPairing (-A ^ 2)).rescale (-A)) e₋ :=
  b.finTwoPairingNeg_eq_rescale A ▸ b.temperleyLiebFunctorNeg_sendsSelfDuality A _

/-- **The two evaluation functors at `q = -A²`** differ by the rescaling functor which multiplies
the cup by `-A` and the cap by `(-A)⁻¹`: there is a monoidal isomorphism, compatible with the
identifications of the images of one boundary point with `M`. -/
theorem exists_temperleyLiebRescale_comp_temperleyLiebFunctor_iso :
    ∃ i : (-A).temperleyLiebRescale ⋙ b.temperleyLiebFunctor (-A ^ 2) h ≅ F₋,
      NatTrans.IsMonoidal i.hom ∧
        i.hom.app (of 1) = (b.temperleyLiebFunctorObjIso (-A ^ 2) h).hom ≫ e₋.inv :=
  letI := b.finTwoPairing (-A ^ 2)
  (b.temperleyLiebFunctor_sendsSelfDuality (-A ^ 2) h).exists_temperleyLiebRescale_comp_iso
    (b.temperleyLiebFunctorNeg_sendsSelfDuality_rescale A h)

/-- **The factor between the two evaluation functors at `q = -A²`.** After the identification of the
values on `of n` and `of m` with tensor powers of `M`, a morphism from `of n` to `of m` is sent by
`temperleyLiebFunctor` to `(-A) ^ ((n - m) / 2)` times its image under `temperleyLiebFunctorNeg`. -/
theorem temperleyLiebObjIso_conj_temperleyLiebFunctor_map {n m : ℕ}
    (f : (of n : TLCat R δ) ⟶ of m) :
    (Functor.temperleyLiebObjIso _ (b.temperleyLiebFunctorObjIso (-A ^ 2) h) n).inv ≫
        (b.temperleyLiebFunctor (-A ^ 2) h).map f ≫
          (Functor.temperleyLiebObjIso _ (b.temperleyLiebFunctorObjIso (-A ^ 2) h) m).hom =
      (((-A) ^ (((n : ℤ) - m) / 2) : Rˣ) : R) •
        ((Functor.temperleyLiebObjIso _ e₋ n).inv ≫ (F₋).map f ≫
          (Functor.temperleyLiebObjIso _ e₋ m).hom) := by
  let := b.finTwoPairing (-A ^ 2)
  by_cases hnm : Even (n + m)
  · have hexp : ((n : ℤ) - m) / 2 + ((m : ℤ) - n) / 2 = 0 := by
      rw [Nat.even_iff] at hnm
      omega
    rw [(b.temperleyLiebFunctor_sendsSelfDuality (-A ^ 2) h).temperleyLiebObjIso_conj_map_of_rescale
      (b.temperleyLiebFunctorNeg_sendsSelfDuality_rescale A h) f]
    simp only [smul_smul, ← Units.val_mul, ← zpow_add, hexp, zpow_zero, Units.val_one, one_smul]
  · simp [hom_eq_zero_of_not_even hnm f]

/-- **The two evaluation functors at `q = -A²` give the same action** of the Temperley–Lieb algebra
on the tensor powers of `M`. -/
theorem temperleyLiebAlgHom_temperleyLiebFunctor (n : ℕ) :
    Functor.temperleyLiebAlgHom _ (b.temperleyLiebFunctorObjIso (-A ^ 2) h) n =
      Functor.temperleyLiebAlgHom _ e₋ n :=
  letI := b.finTwoPairing (-A ^ 2)
  ((b.temperleyLiebFunctor_sendsSelfDuality (-A ^ 2) h).temperleyLiebAlgHom_eq_of_rescale
    (b.temperleyLiebFunctorNeg_sendsSelfDuality_rescale A h) n).symm

end Comparison

end Module.Basis
