/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Charpoly
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.PointMaps
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Semisimplification

/-!
# Invariant functions determine a representation up to semisimplification

Let `O` be a commutative ring, let `K` be a field over `O` of any characteristic, and let `Γ` be a
group. A homomorphism `ρ : Γ → GL_n(K)` evaluates the functions on tuples in `GL_n` over `O` that
are invariant under simultaneous conjugation, at all tuples in `Γ`. These values form a
homomorphism from the invariant word algebra of `GL_n` to `K`. This file proves that two
homomorphisms have the same values if and only if their semisimplifications are equivalent. In
particular, two semisimple homomorphisms have the same values if and only if they are conjugate by
a point of `GL_n(K)`.

The coefficients of the characteristic polynomial of a linear combination of the entries of a tuple
are invariant functions. So the values determine the characteristic polynomial of each element of
the group algebra `O[Γ]`, and the Brauer–Nesbitt theorem gives one direction. For the other
direction, a homomorphism and its limit along a cocharacter have the same values.

## Main definitions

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

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>, Theorem 3.7.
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

variable (O n) in
/-- The trivial action on the points of `GL_n` is natural in the coefficient algebra. -/
theorem pointsFunctor_map_one_apply ⦃R T : CommAlgCat.{a} O⦄ (f : R ⟶ T) (s : Q)
    (x : (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).obj R) :
    (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).map f ((1 : Q →* MulAut _) s x) =
      (1 : Q →* MulAut _) s ((pointsFunctor (H := coordinateHopfAlgebra O n)).map f x) := by
  simp

/-- A homomorphism to `GL_n(A)`, read as a homomorphism to the points of the coordinate algebra. -/
private def toPoints (ρ : Γ →* GL (Fin n) A) :
    Γ →* (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).obj (.of O A) :=
  (pointsMulEquiv n).symm.toMonoidHom.comp ρ

/-- The functor of points acts on the matrices of the points by the map on the entries. -/
private theorem pointsFunctor_map_pointsMulEquiv_symm (f : A →ₐ[O] B) (g : GL (Fin n) A) :
    (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).map (CommAlgCat.ofHom f)
        ((pointsMulEquiv n).symm g) =
      (pointsMulEquiv n).symm (Matrix.GeneralLinearGroup.map (f : A →+* B) g) := by
  refine (pointsFunctor_map_eq_mapValue (CommAlgCat.ofHom f) _).trans ?_
  refine (pointsMulEquiv (R := O) (A := B) n).injective ?_
  rw [MulEquiv.apply_symm_apply]
  exact (pointsMulEquiv_mapValue n f _).trans (by rw [MulEquiv.apply_symm_apply])

variable (O) in
/-- The evaluation of the invariant word algebra of `GL_n` over `O` at a homomorphism
`ρ : Γ →* GL_n(A)`. The group `Q` acts trivially on `GL_n`. -/
def evalInvariantWord (q : Γ →* Q) (ρ : Γ →* GL (Fin n) A) :
    InvariantWordAlgebra (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n) :
      CommAlgCat.{a} O ⥤ _) (fun _ ↦ 1) (pointsFunctor_map_one_apply O n) q →ₐ[O] A :=
  evalHom (toPoints ρ)

/-- The evaluation of a generator class. -/
@[simp]
theorem evalInvariantWord_ι (q : Γ →* Q) (ρ : Γ →* GL (Fin n) A) (γ : Fin m → Γ)
    (f : invariants (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n) :
      CommAlgCat.{a} O ⥤ _) (fun _ ↦ (1 : Q →* _)) (pointsFunctor_map_one_apply O n) m) :
    evalInvariantWord O q ρ (ι _ _ _ q γ f) =
      f.val (.of O A) fun i ↦ ⟨(pointsMulEquiv n).symm (ρ (γ i)), q (γ i)⟩ :=
  evalHom_ι (toPoints ρ) γ f

/-- Conjugate homomorphisms give the same evaluation. -/
@[simp]
theorem evalInvariantWord_conj (q : Γ →* Q) (g : GL (Fin n) A) (ρ : Γ →* GL (Fin n) A) :
    evalInvariantWord O q ((MulAut.conj g : GL (Fin n) A →* GL (Fin n) A).comp ρ) =
      evalInvariantWord O q ρ := by
  have h : toPoints (O := O) ((MulAut.conj g : GL (Fin n) A →* GL (Fin n) A).comp ρ) =
      (MulAut.conj ((pointsMulEquiv (R := O) n).symm g)).toMonoidHom.comp (toPoints ρ) :=
    MonoidHom.ext fun γ ↦
      (congrArg (pointsMulEquiv (R := O) n).symm (MulAut.conj_apply g (ρ γ))).trans <|
        (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_mul _ _ _) (map_inv _ _))
  exact (congrArg (evalHom (hφ := pointsFunctor_map_one_apply O n) (q := q)) h).trans
    (evalHom_conj _ _)

/-- The evaluation is natural in the coefficient algebra. -/
@[simp]
theorem evalInvariantWord_map (q : Γ →* Q) (f : A →ₐ[O] B) (ρ : Γ →* GL (Fin n) A) :
    evalInvariantWord O q ((Matrix.GeneralLinearGroup.map (f : A →+* B)).comp ρ) =
      f.comp (evalInvariantWord O q ρ) := by
  have h : toPoints (O := O) ((Matrix.GeneralLinearGroup.map (f : A →+* B)).comp ρ) =
      ((pointsFunctor (H := coordinateHopfAlgebra O n)).map (CommAlgCat.ofHom f)).hom.comp
        (toPoints ρ) :=
    MonoidHom.ext fun γ ↦ (pointsFunctor_map_pointsMulEquiv_symm f (ρ γ)).symm
  exact (congrArg (evalHom (hφ := pointsFunctor_map_one_apply O n) (q := q)) h).trans
    (evalHom_map _ _)

/-- The evaluation is natural in the group. -/
@[simp]
theorem evalInvariantWord_comp_map {Γ' : Type*} [Group Γ'] {q : Γ →* Q} {q' : Γ' →* Q}
    (g : Γ →* Γ') (hg : q'.comp g = q) (ρ : Γ' →* GL (Fin n) A) :
    (evalInvariantWord O q' ρ).comp (map _ _ _ g hg) = evalInvariantWord O q (ρ.comp g) :=
  evalHom_comp_map g hg (toPoints ρ)

/-! ### Characteristic polynomials as invariant functions -/

private theorem map_coeff_charpoly_sum_smul (f : A →ₐ[O] B) (c : Fin m → O) (i : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) A) :
    f ((∑ j, c j • M j).charpoly.coeff i) =
      (∑ j, c j • f.mapMatrix (M j)).charpoly.coeff i := by
  have h := congrArg (·.coeff i) (Matrix.charpoly_map (∑ j, c j • M j) (f : A →+* B))
  rw [Polynomial.coeff_map] at h
  simp only [← map_smul, ← map_sum]
  exact h.symm

private theorem charpoly_sum_smul_conj (g : GL (Fin n) A) (c : Fin m → O)
    (M : Fin m → Matrix (Fin n) (Fin n) A) :
    (∑ j, c j • (g.val * M j * g⁻¹.val)).charpoly = (∑ j, c j • M j).charpoly := by
  have h : ∑ j, c j • (g.val * M j * g⁻¹.val) = g.val * (∑ j, c j • M j) * g⁻¹.val := by
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

/-- For the trivial action, conjugation by a point of `N` acts on the first component. -/
private theorem left_conj_inl {N : Type*} [Group N] (g : N)
    (x : N ⋊[(1 : Q →* MulAut N)] Q) :
    (MulAut.conj (SemidirectProduct.inl g) x).left = g * x.left * g⁻¹ := by
  simp

variable (O n Q) in
/-- The coefficient of degree `i` of the characteristic polynomial of the linear combination
`∑ j, c j • g j` of the entries of an `m`-tuple in `GL_n`, as an invariant function. -/
def linearCombinationCharpolyCoeff (c : Fin m → O) (i : ℕ) :
    invariants (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n) :
      CommAlgCat.{a} O ⥤ _) (fun _ ↦ (1 : Q →* _)) (pointsFunctor_map_one_apply O n) m :=
  ⟨fun R x ↦ (∑ j, c j • (pointsMulEquiv (R := O) (A := R) n (x j).left).val).charpoly.coeff i, by
    refine mem_invariants.mpr ⟨fun {R S} f x ↦ ?_, fun R g x ↦ ?_⟩
    · refine (map_coeff_charpoly_sum_smul f.hom c i _).trans ?_
      refine congrArg (fun M : Fin m → Matrix (Fin n) (Fin n) S ↦
        (∑ j, c j • M j).charpoly.coeff i) (funext fun j ↦ ?_)
      refine Eq.trans ?_ (congrArg
        (fun y : (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).obj S
          ⋊[(1 : Q →* MulAut _)] Q ↦ (pointsMulEquiv (R := O) (A := S) n y.left).val)
        (GrpCat.semidirectProductFunctor_map_apply ..)).symm
      exact (congrArg Units.val <| (congrArg (pointsMulEquiv (R := O) (A := S) n)
        (pointsFunctor_map_eq_mapValue f (x j).left)).trans
          (pointsMulEquiv_mapValue n f.hom (x j).left)).symm
    · refine Eq.trans ?_ (congrArg (·.coeff i)
        (charpoly_sum_smul_conj (pointsMulEquiv (R := O) (A := R) n g) c _))
      refine congrArg (fun M : Fin m → Matrix (Fin n) (Fin n) R ↦
        (∑ j, c j • M j).charpoly.coeff i) (funext fun j ↦ ?_)
      refine (congrArg (fun y ↦ (pointsMulEquiv (R := O) (A := R) n y).val)
        (left_conj_inl g (x j))).trans ?_
      exact congrArg Units.val ((map_mul _ _ _).trans
        (congrArg₂ (· * ·) (map_mul _ _ _) (map_inv _ _)))⟩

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
  exact congrArg (fun M : Fin m → Matrix (Fin n) (Fin n) A ↦ (∑ j, c j • M j).charpoly.coeff i)
    (funext fun j ↦ congrArg Units.val (MulEquiv.apply_symm_apply _ (ρ (γ j))))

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
  -- The extension of the conjugates of `ρ` over the affine line.
  let P : Γ →* GL (Fin n) (Polynomial A) := (pointsMulEquiv n).toMonoidHom.comp
    ((extend A l).comp (((pointsMulEquiv n).symm.toMonoidHom.comp ρ).codRestrict _ hl))
  -- `P` is a composite of homomorphisms, so its value is the composite of the values.
  have hP (γ : Γ) : P γ = pointsMulEquiv n (extend A l ⟨(pointsMulEquiv n).symm (ρ γ), hl γ⟩) := rfl
  have hσ : (Matrix.GeneralLinearGroup.map (e : Polynomial A →+* A)).comp P = σ := by
    refine MonoidHom.ext fun γ ↦ ?_
    have h1 := congrArg (pointsMulEquiv n) (h γ)
    rw [limit_apply, Dynamic.pointsMulEquiv_evalZeroPoint, MulEquiv.apply_symm_apply, ← hP] at h1
    exact h1
  have hconj (γ : Γ) : pointsMulEquiv n (genericPoint A l) *
      Matrix.GeneralLinearGroup.map (j.comp C : A →+* LaurentPolynomial A) (ρ γ) *
        (pointsMulEquiv n (genericPoint A l))⁻¹ =
      Matrix.GeneralLinearGroup.map (j : Polynomial A →+* LaurentPolynomial A) (P γ) := by
    have h2 := congrArg (pointsMulEquiv n)
      (ofPolyPoint_extend (A := A) (l := l) ⟨(pointsMulEquiv n).symm (ρ γ), hl γ⟩)
    rw [Dynamic.pointsMulEquiv_ofPolyPoint, conjugate_apply, constPoint_apply,
      ← AlgHom.mapValue_apply, ← hP] at h2
    simp only [map_mul, map_inv, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply] at h2
    refine Eq.trans ?_ h2.symm
    congr 3
    ext x
    simp [j, C, LaurentPolynomial.algebraMap_apply]
  have hcurve : evalInvariantWord O q P = C.comp (evalInvariantWord O q ρ) := by
    let G : WithConv (coordinateHopfAlgebra O n →ₐ[O] LaurentPolynomial A) :=
      (pointsMulEquiv n).symm (pointsMulEquiv n (genericPoint A l))
    refine evalHom_eq_comp_of_conj_eq (f := CommAlgCat.ofHom C) (j := CommAlgCat.ofHom j)
      (ρ := toPoints ρ) (P := toPoints P) (g := G)
      Polynomial.toLaurent_injective fun γ ↦ ?_
    have h1 := congrArg (pointsMulEquiv (R := O) n).symm (hconj γ)
    rw [map_mul, map_mul, map_inv] at h1
    refine Eq.trans ?_ (h1.trans (pointsFunctor_map_pointsMulEquiv_symm j (P γ)).symm)
    exact congrArg (fun y : WithConv (coordinateHopfAlgebra O n →ₐ[O] LaurentPolynomial A) ↦
      G * y * G⁻¹)
      (pointsFunctor_map_pointsMulEquiv_symm (j.comp C) (ρ γ))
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
  obtain ⟨e₁⟩ := nonempty_equiv_semisimplification_of_limit hl hρ
  obtain ⟨e₂⟩ := nonempty_equiv_semisimplification_of_limit hl' hσ
  obtain ⟨e₃⟩ := (Representation.nonempty_equiv_semisimplification_iff _).mpr hsρ
  obtain ⟨e₄⟩ := (Representation.nonempty_equiv_semisimplification_iff _).mpr hsσ
  obtain ⟨e⟩ := (Representation.nonempty_equiv_semisimplification_iff_charpoly_eq
    (.ofGL ρ) (.ofGL σ)).mpr fun γ ↦ by
      simpa only [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]
        using h γ
  obtain ⟨p, hp⟩ :=
    ((((e₃.symm.trans e₁.symm).trans e).trans e₂).trans e₄).exists_conj_ofGL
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
