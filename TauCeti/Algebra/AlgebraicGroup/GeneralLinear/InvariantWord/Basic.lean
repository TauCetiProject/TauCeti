/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ExcursionFamily.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Group.Hom.Conj
public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Points
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Charpoly
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Semisimplification

/-!
# Invariant functions determine a representation up to semisimplification

Let `O` be a commutative ring, let `K` be a field over `O` of any characteristic, and let `Γ` be a
group with a homomorphism `q : Γ → Q` to a group `Q`. Let `Q` act trivially on `GL_n`. The invariant
word algebra of `GL_n` over `O` is given by the functions on tuples in `GL_n ⋊ Q` that are invariant
under simultaneous conjugation by `GL_n`; these functions can depend on the components in `Q`. A
homomorphism `ρ : Γ → GL_n(K)` evaluates them at the tuples `(ρ (γ i), q (γ i))`, for all tuples `γ`
in `Γ`. These values form a homomorphism from the invariant word algebra to `K`.

The homomorphism `q` is fixed in all comparisons. This file proves that two homomorphisms to
`GL_n(K)` have the same values if and only if their semisimplifications are equivalent. In
particular, two semisimple homomorphisms have the same values if and only if they are conjugate by
a point of `GL_n(K)`.

The coefficients of the characteristic polynomial of a linear combination of the entries of a tuple
in `GL_n` are invariant functions. So the values determine the characteristic polynomial of each
element of the group algebra `O[Γ]`, and the Brauer–Nesbitt theorem gives one direction. For the
other direction, a homomorphism and its limit along a cocharacter have the same values.

## Main definitions

* `TauCeti.GeneralLinear.toPoints`: a homomorphism to `GL_n(A)`, read as a homomorphism to the
  points of the coordinate Hopf algebra.
* `TauCeti.GeneralLinear.evalInvariantWord`: the evaluation at a homomorphism to `GL_n`.
* `TauCeti.GeneralLinear.linearCombinationCharpolyCoeff`: a coefficient of the characteristic
  polynomial of a linear combination of the entries of a tuple, as an invariant function.

## Main results

* `TauCeti.GeneralLinear.charpoly_lift_eq_of_evalInvariantWord_eq`: the values determine the
  characteristic polynomials of the elements of the group algebra, over any commutative ring.
* `TauCeti.GeneralLinear.evalInvariantWord_eq_of_limit`: a homomorphism and its limit along a
  cocharacter have the same values.
* `TauCeti.GeneralLinear.evalInvariantWord_eq_iff_nonempty_equiv_semisimplification`: two
  homomorphisms have the same values if and only if their semisimplifications are equivalent.
* `TauCeti.GeneralLinear.evalInvariantWord_eq_iff_exists_conj_eq`: two semisimple homomorphisms
  have the same values if and only if they are conjugate.
* `MonoidHom.homEquiv_evalInvariantWord`: the excursion family of the evaluation at a homomorphism
  is the family of this homomorphism, as a crossed cocycle for the trivial action.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>, Theorem 3.7.
* K. Emerson, S. Morel, *Comparison of different definitions of pseudocharacters*,
  <https://arxiv.org/abs/2310.03869>, Theorem 4.1.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Propositions VIII.3.2 and VIII.3.8](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra TauCeti.Cocharacter
open scoped MonoidAlgebra

universe u v w a

namespace TauCeti.GeneralLinear

noncomputable section

variable {O : Type u} [CommRing O] {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] {n m : ℕ}

section Ring

variable {A B : Type a} [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]

variable (O) in
/-- A homomorphism to `GL_n(A)`, read as a homomorphism to the `A`-points of the coordinate Hopf
algebra over `O`. -/
def toPoints (ρ : Γ →* GL (Fin n) A) :
    Γ →* (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).obj (.of O A) :=
  (pointsMulEquiv n).symm.toMonoidHom.comp ρ

/-- The value of `toPoints O ρ` at `γ` is the point of the matrix `ρ γ`. -/
@[simp]
theorem toPoints_apply (ρ : Γ →* GL (Fin n) A) (γ : Γ) :
    toPoints O ρ γ = (pointsMulEquiv n).symm (ρ γ) :=
  (rfl)

/-- `toPoints` commutes with the conjugation by a point of `GL_n(A)`. -/
theorem toPoints_conj_comp (g : GL (Fin n) A) (ρ : Γ →* GL (Fin n) A) :
    toPoints O ((MulAut.conj g : GL (Fin n) A →* GL (Fin n) A).comp ρ) =
      (MulAut.conj (toPoints O (.id _) g)).toMonoidHom.comp (toPoints O ρ) := by
  let T : GL (Fin n) A →* (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).obj (.of O A) :=
    toPoints O (.id _)
  have h (x : GL (Fin n) A) : T (g * x * g⁻¹) = T g * T x * (T g)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
  exact MonoidHom.ext fun γ ↦ (congrArg T (MulAut.conj_apply g (ρ γ))).trans <|
    (h (ρ γ)).trans (MulAut.conj_apply (T g) (T (ρ γ))).symm

/-- `toPoints` is natural in the coefficient algebra. -/
theorem toPoints_map_comp (f : A →ₐ[O] B) (ρ : Γ →* GL (Fin n) A) :
    toPoints O ((Matrix.GeneralLinearGroup.map (f : A →+* B)).comp ρ) =
      ((pointsFunctor (H := coordinateHopfAlgebra O n)).map (CommAlgCat.ofHom f)).hom.comp
        (toPoints O ρ) :=
  MonoidHom.ext fun γ ↦
    (pointsFunctor_map_pointsMulEquiv_symm n (CommAlgCat.ofHom f) (ρ γ)).symm

variable (O) in
/-- The evaluation of the invariant word algebra of `GL_n` over `O` at a homomorphism
`ρ : Γ →* GL_n(A)`: an invariant function on tuples in `GL_n ⋊ Q`, for the trivial action of `Q`, is
evaluated at the elements `(ρ (γ i), q (γ i))`. -/
def evalInvariantWord (q : Γ →* Q) (ρ : Γ →* GL (Fin n) A) :
    InvariantWordAlgebra (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n) :
      CommAlgCat.{a} O ⥤ _) (fun _ ↦ 1) (map_one_apply _) q →ₐ[O] A :=
  evalOfMonoidHom (toPoints O ρ)

/-- The evaluation at `ρ` is the general evaluation at the homomorphism to the points of `GL_n`. -/
theorem evalInvariantWord_eq_evalOfMonoidHom (q : Γ →* Q) (ρ : Γ →* GL (Fin n) A) :
    evalInvariantWord O q ρ = evalOfMonoidHom (toPoints O ρ) :=
  (rfl)

/-- The evaluation of a generator class. -/
@[simp]
theorem evalInvariantWord_ι (q : Γ →* Q) (ρ : Γ →* GL (Fin n) A) (γ : Fin m → Γ)
    (f : invariants (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n) :
      CommAlgCat.{a} O ⥤ _) (fun _ ↦ (1 : Q →* _)) (map_one_apply _) m) :
    evalInvariantWord O q ρ (ι _ _ _ q γ f) =
      f.val (.of O A) fun i ↦ ⟨(pointsMulEquiv n).symm (ρ (γ i)), q (γ i)⟩ :=
  evalOfMonoidHom_ι (toPoints O ρ) γ f

/-- The excursion family of the evaluation at `ρ` is the excursion family of `ρ`, as a crossed
cocycle for the trivial action. -/
theorem _root_.MonoidHom.homEquiv_evalInvariantWord (ρ : Γ →* GL (Fin n) A) {q : Γ →* Q} :
    ExcursionFamily.homEquiv (evalInvariantWord O q ρ) =
      ExcursionFamily.ofCocycle (R := .of O A) (.ofMonoidHom (toPoints O ρ) fun _ _ ↦ rfl) :=
  ExcursionFamily.homEquiv.symm.injective <| (Equiv.symm_apply_apply _ _).trans <|
    (evalInvariantWord_eq_evalOfMonoidHom q ρ).trans <|
      (evalCocycle_ofMonoidHom (toPoints O ρ) _).symm.trans
        (ExcursionFamily.homEquiv_symm_ofCocycle _).symm

/-- Conjugate homomorphisms give the same evaluation. -/
@[simp]
theorem evalInvariantWord_conj (q : Γ →* Q) (g : GL (Fin n) A) (ρ : Γ →* GL (Fin n) A) :
    evalInvariantWord O q ((MulAut.conj g : GL (Fin n) A →* GL (Fin n) A).comp ρ) =
      evalInvariantWord O q ρ := by
  rw [evalInvariantWord_eq_evalOfMonoidHom, evalInvariantWord_eq_evalOfMonoidHom,
    toPoints_conj_comp]
  exact evalOfMonoidHom_conj _ _

/-- The evaluation is natural in the coefficient algebra. -/
@[simp]
theorem evalInvariantWord_map (q : Γ →* Q) (f : A →ₐ[O] B) (ρ : Γ →* GL (Fin n) A) :
    evalInvariantWord O q ((Matrix.GeneralLinearGroup.map (f : A →+* B)).comp ρ) =
      f.comp (evalInvariantWord O q ρ) := by
  rw [evalInvariantWord_eq_evalOfMonoidHom, evalInvariantWord_eq_evalOfMonoidHom,
    toPoints_map_comp]
  exact evalOfMonoidHom_map (CommAlgCat.ofHom f) _

/-- The evaluation is natural in the group. -/
@[simp]
theorem evalInvariantWord_comp_map {Γ' : Type*} [Group Γ'] {q : Γ →* Q} {q' : Γ' →* Q}
    (g : Γ →* Γ') (hg : q'.comp g = q) (ρ : Γ' →* GL (Fin n) A) :
    (evalInvariantWord O q' ρ).comp (map _ _ _ g hg) = evalInvariantWord O q (ρ.comp g) :=
  evalOfMonoidHom_comp_map g hg (toPoints O ρ)

/-- The naturality of the evaluation in the group, on elements. -/
@[simp]
theorem evalInvariantWord_comp_map_apply {Γ' : Type*} [Group Γ'] {q : Γ →* Q} {q' : Γ' →* Q}
    (g : Γ →* Γ') (hg : q'.comp g = q) (ρ : Γ' →* GL (Fin n) A)
    (x : InvariantWordAlgebra (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n) :
      CommAlgCat.{a} O ⥤ _) (fun _ ↦ 1) (map_one_apply _) q) :
    evalInvariantWord O q' ρ (map _ _ _ g hg x) = evalInvariantWord O q (ρ.comp g) x :=
  AlgHom.congr_fun (evalInvariantWord_comp_map g hg ρ) x

/-! ### Characteristic polynomials as invariant functions -/

/-- The coefficients of the characteristic polynomial of a linear combination are natural in the
coefficient algebra. -/
private theorem coeff_charpoly_sum_smul_map (f : A →ₐ[O] B) (c : Fin m → O)
    (M : Fin m → GL (Fin n) A) (i : ℕ) :
    (∑ j, c j • (Matrix.GeneralLinearGroup.map (f : A →+* B) (M j)).val).charpoly.coeff i =
      f ((∑ j, c j • (M j).val).charpoly.coeff i) := by
  have h : ∑ j, c j • (Matrix.GeneralLinearGroup.map (f : A →+* B) (M j)).val =
      (∑ j, c j • (M j).val).map (f : A →+* B) := by
    ext a b
    simp [Matrix.sum_apply]
  rw [h, Matrix.charpoly_map, Polynomial.coeff_map, AlgHom.coe_toRingHom]

/-- The characteristic polynomial of a linear combination does not change if one element conjugates
all entries. -/
private theorem charpoly_sum_smul_conj (g : GL (Fin n) A) (c : Fin m → O)
    (M : Fin m → GL (Fin n) A) :
    (∑ j, c j • (g * M j * g⁻¹).val).charpoly = (∑ j, c j • (M j).val).charpoly := by
  rw [← Matrix.charpoly_units_conj g (∑ j, c j • (M j).val), Finset.mul_sum, Finset.sum_mul]
  simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.mul_smul, Matrix.smul_mul]

variable (O) in
private theorem linearCombinationCharpolyCoeff_mem (c : Fin m → O) (i : ℕ) :
    (fun (R : CommAlgCat.{a} O)
        (x : Fin m → (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).obj R
          ⋊[(1 : Q →* MulAut _)] Q) ↦
      (∑ j, c j • (pointsMulEquiv (R := O) (A := R) n (x j).left).val).charpoly.coeff i) ∈
    invariants (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n) :
      CommAlgCat.{a} O ⥤ _) (fun _ ↦ (1 : Q →* _)) (map_one_apply _) m := by
  refine mem_invariants.mpr ⟨fun {R S} f x ↦ ?_, fun R g x ↦ ?_⟩
  · have hx (j : Fin m) :
        pointsMulEquiv n ((InvariantWordAlgebra.points _ (fun _ ↦ 1) _).map f (x j)).left =
          Matrix.GeneralLinearGroup.map (f.hom : R →+* S) (pointsMulEquiv n (x j).left) :=
      pointsMulEquiv_points_map_left f (x j)
    exact ((congrArg (fun M : Fin m → GL (Fin n) S ↦ (∑ j, c j • (M j).val).charpoly.coeff i)
      (funext hx)).trans (coeff_charpoly_sum_smul_map f.hom c _ i)).symm
  · have hx (j : Fin m) : pointsMulEquiv n (MulAut.conj (SemidirectProduct.inl g) (x j)).left =
        pointsMulEquiv n g * pointsMulEquiv n (x j).left * (pointsMulEquiv n g)⁻¹ :=
      pointsMulEquiv_conj_inl_left g (x j)
    exact (congrArg (fun M : Fin m → GL (Fin n) R ↦ (∑ j, c j • (M j).val).charpoly.coeff i)
      (funext hx)).trans
        (congrArg (fun p : Polynomial R ↦ p.coeff i) (charpoly_sum_smul_conj _ c _))

variable (O n Q) in
/-- The coefficient of degree `i` of the characteristic polynomial of the linear combination
`∑ j, c j • g j` of the entries of an `m`-tuple in `GL_n`, as an invariant function. -/
def linearCombinationCharpolyCoeff (c : Fin m → O) (i : ℕ) :
    invariants (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n) :
      CommAlgCat.{a} O ⥤ _) (fun _ ↦ (1 : Q →* _)) (map_one_apply _) m :=
  ⟨_, linearCombinationCharpolyCoeff_mem O c i⟩

/-- The value of the invariant function at a tuple. -/
@[simp]
theorem linearCombinationCharpolyCoeff_apply (c : Fin m → O) (i : ℕ) (R : CommAlgCat.{a} O) (x) :
    (linearCombinationCharpolyCoeff O Q n c i).val R x =
      (∑ j, c j • (pointsMulEquiv (R := O) (A := R) n (x j).left).val).charpoly.coeff i :=
  (rfl)

/-- The evaluation of the invariant function at `ρ` is the coefficient of the characteristic
polynomial of the linear combination of the matrices of `ρ`. -/
theorem evalInvariantWord_ι_linearCombinationCharpolyCoeff (q : Γ →* Q) (ρ : Γ →* GL (Fin n) A)
    (γ : Fin m → Γ) (c : Fin m → O) (i : ℕ) :
    evalInvariantWord O q ρ (ι _ _ _ q γ (linearCombinationCharpolyCoeff O Q n c i)) =
      (∑ j, c j • (ρ (γ j)).val).charpoly.coeff i := by
  refine (evalInvariantWord_ι q ρ γ _).trans
    ((linearCombinationCharpolyCoeff_apply c i _ _).trans ?_)
  simp only [MulEquiv.apply_symm_apply]

/-- **The values of the invariant functions determine the characteristic polynomials on the group
algebra.** If two homomorphisms from `Γ` to `GL_n(A)` have the same evaluation, then each element of
`O[Γ]` acts on `A ^ n` with the same characteristic polynomial. -/
theorem charpoly_lift_eq_of_evalInvariantWord_eq {q : Γ →* Q} {ρ σ : Γ →* GL (Fin n) A}
    (h : evalInvariantWord O q ρ = evalInvariantWord O q σ) (x : O[Γ]) :
    (MonoidAlgebra.lift O (Matrix (Fin n) (Fin n) A) Γ ((Units.coeHom _).comp ρ) x).charpoly =
      (MonoidAlgebra.lift O (Matrix (Fin n) (Fin n) A) Γ ((Units.coeHom _).comp σ) x).charpoly := by
  let e := x.coeff.support.equivFin
  have hx (τ : Γ →* GL (Fin n) A) :
      MonoidAlgebra.lift O (Matrix (Fin n) (Fin n) A) Γ ((Units.coeHom _).comp τ) x =
        ∑ j, x.coeff (e.symm j) • (τ (e.symm j)).val := by
    rw [MonoidAlgebra.lift_apply, Finsupp.sum, ← Finset.sum_coe_sort, ← e.symm.sum_comp]
    simp
  ext i
  rw [hx, hx, ← evalInvariantWord_ι_linearCombinationCharpolyCoeff q ρ (fun j ↦ (e.symm j : Γ)), h,
    evalInvariantWord_ι_linearCombinationCharpolyCoeff]

/-! ### Limits along cocharacters -/

/-- **A homomorphism and its limit along a cocharacter have the same evaluation.** The cocharacter
is defined over the coefficient ring `A`, and the invariant functions are defined over `O`. -/
theorem evalInvariantWord_eq_of_limit (q : Γ →* Q) {ρ σ : Γ →* GL (Fin n) A}
    {l : coordinateHopfAlgebra A n →ₐc[A] LaurentPolynomial A}
    (hl : ∀ γ, (pointsMulEquiv n).symm (ρ γ) ∈ parabolic A l)
    (h : ∀ γ, limit A l ⟨(pointsMulEquiv n).symm (ρ γ), hl γ⟩ = (pointsMulEquiv n).symm (σ γ)) :
    evalInvariantWord O q σ = evalInvariantWord O q ρ := by
  let C : A →ₐ[O] Polynomial A := Polynomial.CAlgHom
  let j : Polynomial A →ₐ[O] LaurentPolynomial A := Polynomial.toLaurentAlg.restrictScalars O
  let e : Polynomial A →ₐ[O] A := (Polynomial.aeval (0 : A)).restrictScalars O
  have hj : (j : Polynomial A →+* LaurentPolynomial A) = Polynomial.toLaurent :=
    RingHom.ext fun _ ↦ Polynomial.toLaurentAlg_apply _
  have hC : (j.comp C : A →+* LaurentPolynomial A) = LaurentPolynomial.C :=
    RingHom.ext fun _ ↦ Polynomial.toLaurent_C _
  have he : (e : Polynomial A →+* A) = Polynomial.evalRingHom 0 :=
    RingHom.ext fun p ↦ congrArg (· p) (Polynomial.coe_aeval_eq_eval (0 : A))
  -- The extension of the conjugates of `ρ` over the affine line.
  let P : Γ →* GL (Fin n) (Polynomial A) := (pointsMulEquiv n).toMonoidHom.comp
    ((extend A l).comp (((pointsMulEquiv n).symm.toMonoidHom.comp ρ).codRestrict _ hl))
  -- `P` is a composite of homomorphisms, so its value is the composite of the values.
  have hP (γ : Γ) : P γ = pointsMulEquiv n (extend A l ⟨(pointsMulEquiv n).symm (ρ γ), hl γ⟩) := rfl
  have hσ : (Matrix.GeneralLinearGroup.map (e : Polynomial A →+* A)).comp P = σ :=
    MonoidHom.ext fun γ ↦ by
      rw [MonoidHom.comp_apply, he, hP, ← pointsMulEquiv_limit, h, MulEquiv.apply_symm_apply]
  have hcurve : evalInvariantWord O q P = C.comp (evalInvariantWord O q ρ) := by
    let T : GL (Fin n) (LaurentPolynomial A) →*
        (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).obj (.of O _) :=
      toPoints O (MonoidHom.id _)
    refine evalOfMonoidHom_eq_comp_of_conj_eq (f := CommAlgCat.ofHom C) (j := CommAlgCat.ofHom j)
      (ρ := toPoints O ρ) (P := toPoints O P) (g := T (pointsMulEquiv n (genericPoint A l)))
      Polynomial.toLaurent_injective fun γ ↦ ?_
    have h1 := congrArg T
      (map_toLaurent_pointsMulEquiv_extend l ⟨(pointsMulEquiv n).symm (ρ γ), hl γ⟩)
    rw [← hP, MulEquiv.apply_symm_apply, ← hj, ← hC, map_mul, map_mul, map_inv] at h1
    exact (congrArg (fun y ↦ T _ * y * (T _)⁻¹)
      (DFunLike.congr_fun (toPoints_map_comp (j.comp C) ρ) γ).symm).trans <|
        h1.symm.trans (DFunLike.congr_fun (toPoints_map_comp j P) γ)
  rw [← hσ, evalInvariantWord_map, hcurve]
  ext x
  simp [e, C]

end Ring

/-! ### Representations over a field -/

section Field

variable {K : Type a} [Field K] [Algebra O K] {q : Γ →* Q} {ρ σ : Γ →* GL (Fin n) K}

/-- Two homomorphisms to `GL_n(K)` have the same evaluation if and only if each element of the group
has the same characteristic polynomial. -/
theorem evalInvariantWord_eq_iff_charpoly_eq :
    evalInvariantWord O q ρ = evalInvariantWord O q σ ↔
      ∀ γ, (ρ γ).val.charpoly = (σ γ).val.charpoly := by
  refine ⟨fun h γ ↦ by simpa using charpoly_lift_eq_of_evalInvariantWord_eq h (.of O Γ γ),
    fun h ↦ ?_⟩
  obtain ⟨l, hl, ρ', hρ, hsρ⟩ := ρ.exists_isSemisimpleRepresentation_limit
  obtain ⟨l', hl', σ', hσ, hsσ⟩ := σ.exists_isSemisimpleRepresentation_limit
  -- The two semisimple limits have the same characteristic polynomials, so they are conjugate.
  have h₁ (γ : Γ) : (ρ' γ).val.charpoly = (ρ γ).val.charpoly := by
    simpa only [hρ, MulEquiv.apply_symm_apply] using l.charpoly_limit _ (hl γ)
  have h₂ (γ : Γ) : (σ' γ).val.charpoly = (σ γ).val.charpoly := by
    simpa only [hσ, MulEquiv.apply_symm_apply] using l'.charpoly_limit _ (hl' γ)
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation
    (.ofGL ρ') (.ofGL σ') fun γ ↦ by
      simpa only [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin,
        h₁, h₂] using h γ
  obtain ⟨p, hp⟩ := e.exists_conj_ofGL
  have hρσ : ρ' = (MulAut.conj p : GL (Fin n) K →* GL (Fin n) K).comp σ' :=
    MonoidHom.ext fun γ ↦ by simpa using hp γ
  rw [← evalInvariantWord_eq_of_limit q hl hρ, hρσ, evalInvariantWord_conj,
    evalInvariantWord_eq_of_limit q hl' hσ]

/-- **The invariant functions determine exactly the semisimplification.** Two homomorphisms from a
group to `GL_n(K)`, for a field `K` of any characteristic, have the same evaluation if and only if
their semisimplifications are equivalent. -/
theorem evalInvariantWord_eq_iff_nonempty_equiv_semisimplification :
    evalInvariantWord O q ρ = evalInvariantWord O q σ ↔
      Nonempty (Representation.Equiv (Representation.semisimplification (.ofGL ρ))
        (Representation.semisimplification (.ofGL σ))) := by
  rw [evalInvariantWord_eq_iff_charpoly_eq,
    Representation.nonempty_equiv_semisimplification_iff_charpoly_eq]
  simp only [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]

/-- **The invariant functions separate semisimple representations.** Two semisimple homomorphisms
from a group to `GL_n(K)`, for a field `K` of any characteristic, have the same evaluation if and
only if a point of `GL_n(K)` conjugates one to the other. -/
theorem evalInvariantWord_eq_iff_exists_conj_eq
    (hρ : (Representation.ofGL ρ).IsSemisimpleRepresentation)
    (hσ : (Representation.ofGL σ).IsSemisimpleRepresentation) :
    evalInvariantWord O q ρ = evalInvariantWord O q σ ↔
      ∃ p : GL (Fin n) K, ∀ γ, σ γ = p * ρ γ * p⁻¹ := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨e⟩ := Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation
      (.ofGL σ) (.ofGL ρ) fun γ ↦ by
        simpa only [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]
          using (evalInvariantWord_eq_iff_charpoly_eq.mp h γ).symm
    exact e.exists_conj_ofGL
  · rw [← evalInvariantWord_conj q p ρ]
    exact congrArg _ (MonoidHom.ext fun γ ↦ by simpa using (hp γ).symm)

/-- Two semisimple homomorphisms to `GL_n(K)` have the same evaluation if and only if they are in
the same class of `TauCeti.monoidHomConjSetoid`. -/
theorem evalInvariantWord_eq_iff_monoidHomConjSetoid
    (hρ : (Representation.ofGL ρ).IsSemisimpleRepresentation)
    (hσ : (Representation.ofGL σ).IsSemisimpleRepresentation) :
    evalInvariantWord O q ρ = evalInvariantWord O q σ ↔
      monoidHomConjSetoid Γ (GL (Fin n) K) ρ σ :=
  (evalInvariantWord_eq_iff_exists_conj_eq hρ hσ).trans <|
    (exists_congr fun _ ↦ forall_congr' fun _ ↦ eq_comm).trans monoidHomConjSetoid_iff.symm

/-- Semisimplicity is needed: the homomorphism from `ℤ` to `GL_2(K)` with the value `!![1, 1; 0, 1]`
at the generator has the same evaluation as the trivial homomorphism, but it is not conjugate to the
trivial homomorphism. -/
example (q : Multiplicative ℤ →* Q) :
    let υ := zpowersHom (GL (Fin 2) K) (Matrix.GeneralLinearGroup.upperRightHom 1)
    evalInvariantWord O q υ = evalInvariantWord O q 1 ∧
      ¬ ∃ p : GL (Fin 2) K, ∀ γ, υ γ = p * (1 : Multiplicative ℤ →* GL (Fin 2) K) γ * p⁻¹ := by
  refine ⟨evalInvariantWord_eq_iff_charpoly_eq.mpr fun γ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · rw [zpowersHom_apply, ← AddChar.map_zsmul_eq_zpow]
    simp [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      ← one_add_one_eq_two]
  · have h := congrArg (fun g : GL (Fin 2) K ↦ g.val 0 1) (hp (.ofAdd 1))
    simp at h

end Field

end

end TauCeti.GeneralLinear
