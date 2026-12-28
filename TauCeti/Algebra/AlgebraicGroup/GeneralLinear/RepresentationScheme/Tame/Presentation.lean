/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.RepresentationScheme.Points
public import TauCeti.GroupTheory.SpecificGroups.TameGroup

/-!
# A presentation of the scheme of representations of the tame group in `GLₙ`

A homomorphism from the tame group `⟨τ, F | F * τ * F⁻¹ = τ ^ q⟩` to `GLₙ` is a pair `(Y, X)` of
invertible matrices with `Y * X = X ^ q * Y`. The scheme of these pairs is given in an affine space
by explicit equations. The coordinates are the `2 * n ^ 2` entries of `Y` and `X`, and one more
coordinate `t`. The equations are `det Y * det X * t = 1` and the `n ^ 2` entries of
`Y * X = X ^ q * Y`.

Thus there are `2 * n ^ 2 + 1` coordinates and `n ^ 2 + 1` equations, over each commutative ring.
The difference is `n ^ 2`, the dimension of `GLₙ`. The representation scheme is therefore a relative
complete intersection of relative dimension `n ^ 2` over the base exactly when its nonempty fibers
have dimension `n ^ 2`. For this it is sufficient that they have dimension at most `n ^ 2`.

## Main declarations

* `TauCeti.GeneralLinear.exists_presentation_representationAlgebra_tameGroup`: the presentation of
  the representing algebra.
-/

public section

open Matrix

namespace TauCeti

namespace GeneralLinear

open RepresentationScheme

section Relations

variable (R : Type*) [CommRing R] (n q : ℕ)

/-- The generic matrix `Y` (for `true`) or `X` (for `false`). -/
private noncomputable def tameMatrix (b : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Option (Bool × Fin n × Fin n)) R) :=
  Matrix.of fun i j ↦ .X (some (b, i, j))

/-- The equations `det Y * det X * t = 1` and `Y * X = X ^ q * Y`. -/
private noncomputable def tameRelation :
    Option (Fin n × Fin n) → MvPolynomial (Option (Bool × Fin n × Fin n)) R
  | none => (tameMatrix R n true).det * (tameMatrix R n false).det * .X none - 1
  | some (i, j) => (tameMatrix R n true * tameMatrix R n false -
      tameMatrix R n false ^ q * tameMatrix R n true) i j

/-- The algebra with the coordinates and equations of the presentation. -/
private abbrev TameQuotient := MvPolynomial (Option (Bool × Fin n × Fin n)) R ⧸
  Ideal.span (Set.range (tameRelation R n q))

variable {R n q}

private theorem mkₐ_tameRelation (i) :
    Ideal.Quotient.mkₐ R (Ideal.span (Set.range (tameRelation R n q))) (tameRelation R n q i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

variable {B : Type*} [CommRing B] [Algebra R B]

/-- An algebra homomorphism satisfies the equations exactly when the images of the generic matrices
do. -/
private theorem forall_map_tameRelation_eq_zero_iff
    (f : MvPolynomial (Option (Bool × Fin n × Fin n)) R →ₐ[R] B) :
    (∀ i, f (tameRelation R n q i) = 0) ↔
      (f.mapMatrix (tameMatrix R n true)).det * (f.mapMatrix (tameMatrix R n false)).det *
        f (.X none) = 1 ∧
      f.mapMatrix (tameMatrix R n true) * f.mapMatrix (tameMatrix R n false) =
        f.mapMatrix (tameMatrix R n false) ^ q * f.mapMatrix (tameMatrix R n true) := by
  rw [Option.forall, ← map_pow, ← map_mul, ← map_mul, ← Matrix.ext_iff, Prod.forall]
  simp only [tameRelation, map_sub, sub_eq_zero, map_mul f, map_one, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply]

/-- The coordinate `t` is determined by the other coordinates. -/
private theorem mvPolynomial_algHom_ext
    {f g : MvPolynomial (Option (Bool × Fin n × Fin n)) R →ₐ[R] B}
    (hf : ∀ i, f (tameRelation R n q i) = 0) (hg : ∀ i, g (tameRelation R n q i) = 0)
    (h : ∀ b, f.mapMatrix (tameMatrix R n b) = g.mapMatrix (tameMatrix R n b)) : f = g := by
  have hf := ((forall_map_tameRelation_eq_zero_iff f).mp hf).1
  have hg := ((forall_map_tameRelation_eq_zero_iff g).mp hg).1
  refine MvPolynomial.algHom_ext fun
    | none => ?_
    | some (b, i, j) => ?_
  · refine (IsUnit.of_mul_eq_one _ hf).mul_left_cancel (hf.trans ?_)
    rw [h, h, hg]
  · simpa [tameMatrix] using congr($(h b) i j)

variable (R n q) in
/-- The generic matrices define a representation of the tame group over the quotient. -/
private theorem exists_tameQuotient_hom : ∃ ρ : TameGroup q →* GL (Fin n) (TameQuotient R n q),
    ∀ b, (ρ (cond b (.arithFrob q) (.τ q))).val =
      (Ideal.Quotient.mkₐ R _).mapMatrix (tameMatrix R n b) := by
  obtain ⟨h₁, h₂⟩ := (forall_map_tameRelation_eq_zero_iff _).mp (mkₐ_tameRelation (R := R) (q := q))
  have h := IsUnit.of_mul_eq_one _ h₁
  refine ⟨TameGroup.lift (x := GeneralLinearGroup.mk'' _ (isUnit_of_mul_isUnit_right h))
    (y := GeneralLinearGroup.mk'' _ (isUnit_of_mul_isUnit_left h))
    (mul_inv_eq_of_eq_mul (Units.ext ?_)), fun b ↦ ?_⟩
  · simpa only [Units.val_mul, Units.val_pow_eq_pow_val, GeneralLinearGroup.val_mk''] using h₂
  · cases b
    · rw [Bool.cond_false, TameGroup.lift_τ, GeneralLinearGroup.val_mk'']
    · rw [Bool.cond_true, TameGroup.lift_arithFrob, GeneralLinearGroup.val_mk'']

/-- The values of the coordinates at a representation of the tame group. -/
private noncomputable def tameEval (ρ : TameGroup q →* GL (Fin n) B) :
    MvPolynomial (Option (Bool × Fin n × Fin n)) R →ₐ[R] B :=
  MvPolynomial.aeval fun
    | none => ((ρ (.arithFrob q) * ρ (.τ q))⁻¹).val.det
    | some (b, i, j) => ρ (cond b (.arithFrob q) (.τ q)) i j

private theorem tameEval_X_some (ρ : TameGroup q →* GL (Fin n) B) (b : Bool) (i j : Fin n) :
    tameEval (R := R) ρ (.X (some (b, i, j))) = ρ (cond b (.arithFrob q) (.τ q)) i j := by
  simp [tameEval]

private theorem tameEval_X_none (ρ : TameGroup q →* GL (Fin n) B) :
    tameEval (R := R) ρ (.X none) = ((ρ (.arithFrob q) * ρ (.τ q))⁻¹).val.det := by
  simp [tameEval]

private theorem tameEval_mapMatrix (ρ : TameGroup q →* GL (Fin n) B) (b : Bool) :
    (tameEval (R := R) ρ).mapMatrix (tameMatrix R n b) =
      (ρ (cond b (.arithFrob q) (.τ q))).val := by
  ext i j
  simp [tameEval_X_some, tameMatrix]

private theorem tameEval_tameRelation (ρ : TameGroup q →* GL (Fin n) B) (i) :
    tameEval ρ (tameRelation R n q i) = 0 := by
  refine (forall_map_tameRelation_eq_zero_iff (tameEval ρ)).mpr ⟨?_, ?_⟩ i
  · simp only [tameEval_mapMatrix, tameEval_X_none, Bool.cond_true, Bool.cond_false, ← det_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  · simpa only [tameEval_mapMatrix, Bool.cond_true, Bool.cond_false, Units.val_mul,
      Units.val_pow_eq_pow_val] using congrArg Units.val
        (mul_inv_eq_iff_eq_mul.mp (TameGroup.map_arithFrob_mul_map_τ_mul_inv ρ))

end Relations

variable {R : Type*} [CommRing R] (n : ℕ) {q : ℕ} {S : Type*} [DecidableEq S] [Fintype S]
  {s : S → TameGroup q} (hs : Subgroup.closure (Set.range s) = ⊤)

/-- The isomorphism from the quotient by the equations to the representing algebra. -/
private theorem exists_tameQuotient_algEquiv :
    ∃ e : TameQuotient R n q ≃ₐ[R] RepresentationAlgebra R (coordinateHopfAlgebra R n) s,
      ∀ x, e (Ideal.Quotient.mk _ x) =
        tameEval (representationEquiv n hs (AlgHom.id R _)) x := by
  obtain ⟨ρ, hρ⟩ := exists_tameQuotient_hom R n q
  let σ := representationEquiv (R := R) n hs (AlgHom.id R _)
  let g : TameQuotient R n q →ₐ[R] RepresentationAlgebra R (coordinateHopfAlgebra R n) s :=
    Ideal.Quotient.liftₐ _ (tameEval σ) fun x hx ↦ RingHom.mem_ker.mp <|
      Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
        RingHom.mem_ker.mpr (tameEval_tameRelation σ i)) hx
  have hg : g.comp (Ideal.Quotient.mkₐ R _) = tameEval σ := Ideal.Quotient.liftₐ_comp ..
  let f := (representationEquiv (R := R) n hs).symm ρ
  -- `g` and `f` exchange the matrices of `ρ` and those of `σ`.
  have hgρ (b) : g.mapMatrix (ρ (cond b (.arithFrob q) (.τ q))).val =
      (σ (cond b (.arithFrob q) (.τ q))).val := by
    rw [hρ, ← AlgHom.comp_apply, AlgHom.mapMatrix_comp, hg, tameEval_mapMatrix]
  have hfσ (b) : f.mapMatrix (σ (cond b (.arithFrob q) (.τ q))).val =
      (ρ (cond b (.arithFrob q) (.τ q))).val := by
    simpa only [GeneralLinearGroup.val_map_apply, AlgHom.mapMatrix_apply, AlgHom.coe_toRingHom]
      using congrArg Units.val (map_representationEquiv_symm (R := R) n hs ρ _)
  refine ⟨AlgEquiv.ofAlgHom g f ?_ ?_, fun x ↦ DFunLike.congr_fun hg x⟩
  · refine (representationEquiv n hs).injective (TameGroup.hom_ext ?_ ?_) <;>
      rw [representationEquiv_comp, Equiv.apply_symm_apply] <;> ext1
    exacts [by simpa using hgρ false, by simpa using hgρ true]
  · refine Ideal.Quotient.algHom_ext _ (mvPolynomial_algHom_ext (q := q) (fun i ↦ ?_)
      mkₐ_tameRelation fun b ↦ ?_)
    · rw [AlgHom.comp_apply, mkₐ_tameRelation, map_zero]
    · rw [AlgHom.comp_assoc, hg, AlgHom.id_comp, ← hρ, ← hfσ, ← tameEval_mapMatrix (R := R) σ,
        ← AlgHom.mapMatrix_comp, AlgHom.comp_apply]

variable (R) in
/-- **A presentation of the scheme of representations of the tame group in `GLₙ`.** Over each
commutative ring, the representing algebra has a presentation with `2 * n ^ 2 + 1` generators and
`n ^ 2 + 1` relations. The generators other than the one for `none` are the entries of the universal
matrices for Frobenius (`true`) and for tame inertia (`false`). For the generic matrices
`Y = M true` and `X = M false` the relations are `det Y * det X * t = 1`, where `t` is the generator
for `none`, and the entries of `Y * X = X ^ q * Y`. -/
theorem exists_presentation_representationAlgebra_tameGroup :
    let M (b : Bool) : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Bool × Fin n × Fin n)) R) :=
      Matrix.of fun i j ↦ .X (some (b, i, j))
    ∃ P : Algebra.Presentation R (RepresentationAlgebra R (coordinateHopfAlgebra R n) s)
        (Option (Bool × Fin n × Fin n)) (Option (Fin n × Fin n)),
      (∀ b i j, P.val (some (b, i, j)) =
        representationEquiv n hs (AlgHom.id R _) (cond b (.arithFrob q) (.τ q)) i j) ∧
      P.relation none = (M true).det * (M false).det * .X none - 1 ∧
      ∀ i j, P.relation (some (i, j)) = (M true * M false - M false ^ q * M true) i j := by
  obtain ⟨e, he⟩ := exists_tameQuotient_algEquiv (R := R) n hs
  refine ⟨(Algebra.Presentation.naive (v := tameRelation R n q)).ofAlgEquiv e, fun b i j ↦ ?_,
    -- `ofAlgEquiv` and `naive` keep the relations, and `tameRelation` is defined by these formulas.
    rfl, fun _ _ ↦ rfl⟩
  rw [Algebra.Presentation.ofAlgEquiv_toGenerators, Algebra.Generators.ofAlgEquiv_val,
    Algebra.Presentation.naive_toGenerators, Function.comp_apply, Algebra.Generators.naive_val, he,
    tameEval_X_some]

end GeneralLinear

end TauCeti
