/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.GenericTuple
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Points
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.Algebra.Group.AddSubgroup.RationalSpan
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SemidirectProduct.Coordinates
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MonoidHomConj
import TauCeti.RepresentationTheory.Symmetric.TensorAction.TraceInvariants
import TauCeti.RingTheory.PiTensorProduct.FiniteType

/-!
# Traces of words generate the invariant word algebra of the general linear group

Let `k` be a commutative ring and let a group `Q` act trivially on `GL_d` over `k`. The trace of
the first matrix is an invariant function on `1`-tuples in `GL_d ⋊ Q`. Its pullback along a word `w`
in `n` letters is the function `x ↦ tr (w(x))` on `n`-tuples. On each component of the space of
tuples, each invariant function has a nonzero integer multiple that is a polynomial over `k` in
these functions. If `k` is a `ℚ`-algebra, for example a field of characteristic zero, they generate
all invariant functions on the component. Hence the classes of the trace at the elements of `Γ`
generate the invariant word algebra of `Γ` and `GL_d`, up to integer factors if `k` is not a
`ℚ`-algebra. For every `k`, for example `k = ℤ_ℓ`, they determine each homomorphism from this
algebra to a `ℚ`-algebra.

We call a `k`-algebra homomorphism `χ` from the invariant word algebra of `Γ` and `GL_d` to a
`k`-algebra `B` an *excursion character* with values in `B`. Its values at the classes of the trace
define a left `B`-linear map `B[Γ] → B`, the trace function of `χ`. Here `B` need not be
commutative, so `B` can be the algebra of endomorphisms of a module on which the invariant word
algebra acts.

The integer factors are essential: over a field of characteristic `p` the trace of each scalar
matrix in `GL_p` is zero, so each polynomial in the traces of words is constant on the scalar
matrices, but the determinant is not.

## Main declarations

The group `Q` acts trivially on `GL_d` in all declarations.

* `TauCeti.GeneralLinear.traceInvariant` and `TauCeti.GeneralLinear.wordTrace`: the trace of a
  matrix and the trace of a word in the matrices of a tuple, as invariant functions.
* `TauCeti.GeneralLinear.evalInvariantWord_ι_traceInvariant` and
  `TauCeti.GeneralLinear.evalInvariantWord_ι_wordTrace`: at a representation `ρ`, the class of the
  trace at `γ` takes the value `tr (ρ γ)`, and the class of the trace of a word `w` at a tuple `γ`
  takes the value `tr (ρ (w(γ)))`.
* `AlgHom.excursionTrace`: the trace function of an excursion character.
* `AlgHom.excursionTrace_one`, `AlgHom.excursionTrace_single_mul_comm`: it has the value `d` at `1`
  and is invariant under conjugation.
* `AlgHom.excursionTrace_comp_apply`, `AlgHom.excursionTrace_comp_map`: it is natural in the
  coefficient algebra and in the group.
* `TauCeti.GeneralLinear.excursionTrace_evalInvariantWord`: the trace function of the evaluation at
  `ρ` is the trace of the representation of the group algebra that `ρ` defines.

For every commutative ring `k`:

* `TauCeti.GeneralLinear.exists_mem_adjoin_range_wordTrace_nsmul_eq`: on each component, a nonzero
  integer multiple of an invariant function is a polynomial in the traces of words.
* `TauCeti.GeneralLinear.exists_nsmul_mem_adjoin_range_ι_traceInvariant`: a nonzero integer multiple
  of an element of the invariant word algebra is a polynomial in the classes of the trace.
* `TauCeti.GeneralLinear.invariantWordAlgebra_algHom_ext`: homomorphisms from the invariant word
  algebra to a torsion-free ring that agree on the classes of the trace are equal.
* `TauCeti.GeneralLinear.excursionTrace_injective`: they are determined by their trace functions.

If `k` is a `ℚ`-algebra:

* `TauCeti.GeneralLinear.exists_mem_adjoin_range_wordTrace_eq`: on each component, an invariant
  function is a polynomial in the traces of words.
* `TauCeti.GeneralLinear.adjoin_range_wordTrace`: for trivial `Q`, the traces of words generate the
  algebra of invariant functions on tuples.
* `TauCeti.GeneralLinear.adjoin_range_ι_traceInvariant`: the classes of the trace generate the
  invariant word algebra.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Remark 11.8.
* C. Procesi, *The invariant theory of `n × n` matrices*, Adv. Math. 19 (1976), 306-381.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.4.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra WithConv MonoidAlgebra
open scoped TensorProduct MatrixGroups

universe u v w a b

namespace TauCeti

noncomputable section

namespace GeneralLinear

open InvariantWordAlgebra

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {d n : ℕ}

section Trace

/-- The trace of the matrix of a point of `GL_d ⋊ Q`, as an invariant function on `1`-tuples. The
group `Q` acts trivially. -/
def traceInvariant :
    invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _))
        (map_one_apply (pointsFunctor (R := k) (H := coordinateHopfAlgebra k d))) 1 :=
  ⟨fun _ x ↦ (pointsMulEquiv d (x 0).left).val.trace, by
    refine mem_invariants.mpr ⟨fun {R S} f x ↦ ?_, fun R g x ↦ ?_⟩
    -- Terms, because `rw` cannot see that the objects of `points` are semidirect products.
    · refine (AddMonoidHom.map_trace f.hom _).trans (congrArg Matrix.trace ?_)
      exact (Matrix.GeneralLinearGroup.val_map_apply _ _).symm.trans
        (congrArg Units.val (pointsMulEquiv_points_map_left f (x 0)).symm)
    · refine (congrArg (fun y : GL (Fin d) R ↦ y.val.trace)
        (pointsMulEquiv_conj_inl_left g (x 0))).trans ?_
      exact Matrix.trace_units_conj _ _⟩

@[simp]
theorem traceInvariant_apply (R : CommAlgCat.{a} k) (x) :
    (traceInvariant (k := k) (Q := Q) (d := d)).val R x = (pointsMulEquiv d (x 0).left).val.trace :=
  (rfl)

/-- The trace of the word `w` in the matrices of a tuple in `GL_d ⋊ Q`, as an invariant function on
tuples. The group `Q` acts trivially. -/
def wordTrace (w : FreeGroup (Fin n)) :
    invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _))
        (map_one_apply (pointsFunctor (R := k) (H := coordinateHopfAlgebra k d))) n :=
  substitute _ _ (map_one_apply _) (fun _ ↦ w) (traceInvariant (k := k) (Q := Q) (d := d))

/-- `wordTrace w` is the substitution of the word `w` into the invariant function
`traceInvariant`. -/
theorem wordTrace_def (w : FreeGroup (Fin n)) :
    wordTrace (k := k) (Q := Q) (d := d) w = substitute _ _ (map_one_apply _)
      (fun _ ↦ w) (traceInvariant (k := k) (Q := Q) (d := d)) :=
  (rfl)

/-- The value of `wordTrace w` at a tuple is the trace of the word `w` in its matrices. -/
@[simp]
theorem wordTrace_apply (w : FreeGroup (Fin n)) (R : CommAlgCat.{a} k)
    (x : Fin n → (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _)).obj R) :
    (wordTrace (k := k) (Q := Q) (d := d) w).val R x =
      (FreeGroup.lift (fun i ↦ pointsMulEquiv d (x i).left) w).val.trace := by
  rw [wordTrace_def, substitute_apply]
  -- `exact`, because the tuple belongs to the semidirect product only after unfolding `obj R`.
  exact congrArg (fun g ↦ g.val.trace)
    ((congrArg (fun y ↦ pointsMulEquiv d y.left)
      (SemidirectProduct.freeGroupLift_mk (fun i ↦ (x i).left) (fun i ↦ (x i).right) w)).trans
      (FreeGroup.hom_map_lift (pointsMulEquiv d).toMonoidHom _ w))

/-- The trace of the empty word is the constant function `d`. -/
@[simp]
theorem wordTrace_one : wordTrace.{u, v, a} (k := k) (Q := Q) (d := d) (n := n) 1 = d :=
  Subtype.ext <| funext fun R ↦ funext fun x ↦ (wordTrace_apply 1 R x).trans <| by simp

/-- The trace of a word does not change under cyclic rotation: the words `w * w'` and `w' * w` have
the same trace. -/
theorem _root_.FreeGroup.wordTrace_mul_comm (w w' : FreeGroup (Fin n)) :
    wordTrace.{u, v, a} (k := k) (Q := Q) (d := d) (w * w') = wordTrace (w' * w) :=
  Subtype.ext <| funext fun R ↦ funext fun x ↦ (wordTrace_apply _ R x).trans <|
    .trans (by simpa using Matrix.trace_mul_comm _ _) (wordTrace_apply _ R x).symm

/-- The class of the trace of the word `w` at `γ` is the class of the trace at the value of `w`
at `γ`. -/
@[simp]
theorem ι_wordTrace {Γ : Type w} [Group Γ] (q : Γ →* Q) (γ : Fin n → Γ) (w : FreeGroup (Fin n)) :
    ι _ _ (map_one_apply _) q γ (wordTrace (k := k) (Q := Q) (d := d) w) =
      ι _ _ (map_one_apply _) q (fun _ ↦ FreeGroup.lift γ w)
        (traceInvariant (k := k) (Q := Q) (d := d)) :=
  ι_substitute _ _ (map_one_apply _) γ _ _

/-- At a representation `ρ`, the class of the trace at `γ` takes the value `tr (ρ γ)`. -/
theorem evalInvariantWord_ι_traceInvariant {Γ : Type w} [Group Γ] {A : Type a} [CommRing A]
    [Algebra k A] (q : Γ →* Q) (ρ : Γ →* GL (Fin d) A) (γ : Γ) :
    evalInvariantWord k q ρ (ι _ _ (map_one_apply _) q (fun _ ↦ γ)
      (traceInvariant (k := k) (Q := Q) (d := d))) = (ρ γ).val.trace :=
  -- `trans`, because the tuple belongs to the semidirect product only after unfolding `obj A`.
  (evalInvariantWord_ι q ρ _ _).trans <| (traceInvariant_apply _ _).trans <|
    congrArg (fun y : GL (Fin d) A ↦ y.val.trace) ((pointsMulEquiv d).apply_symm_apply _)

/-- At a representation `ρ`, the class of the trace of the word `w` at `γ` takes the value
`tr (ρ (w(γ)))`. -/
theorem evalInvariantWord_ι_wordTrace {Γ : Type w} [Group Γ] {A : Type a} [CommRing A]
    [Algebra k A] (q : Γ →* Q) (ρ : Γ →* GL (Fin d) A) (γ : Fin n → Γ) (w : FreeGroup (Fin n)) :
    evalInvariantWord k q ρ (ι _ _ (map_one_apply _) q γ
      (wordTrace (k := k) (Q := Q) (d := d) w)) = (ρ (FreeGroup.lift γ w)).val.trace := by
  rw [ι_wordTrace, evalInvariantWord_ι_traceInvariant]

/-- For the trivial action of `Q`: if a map of the value algebra acts on a point as the conjugation
by the point `p`, then it acts on its matrix as the conjugation by the matrix of `p`. -/
private theorem map_pointsMulEquiv_eq_conj {R : CommAlgCat.{a} k} {θ : R ⟶ R}
    {p : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj R}
    {y : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _)).obj R}
    (h : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _)).map θ y =
      MulAut.conj (SemidirectProduct.inl p) y) :
    Matrix.GeneralLinearGroup.map (θ.hom : R →+* R) (pointsMulEquiv d y.left) =
      pointsMulEquiv d p * pointsMulEquiv d y.left * (pointsMulEquiv d p)⁻¹ := by
  rw [← pointsMulEquiv_points_map_left θ y, h]
  -- `exact`, because `y` belongs to the semidirect product only after unfolding `obj R`.
  exact pointsMulEquiv_conj_inl_left p y

section ExcursionTrace

variable {Γ : Type w} [Group Γ] {q : Γ →* Q}

variable {B : Type*} [Semiring B] [Algebra k B]

/-- The trace function of an excursion character `χ`, that is, of a homomorphism `χ` from the
invariant word algebra of `Γ` and `GL_d` to `B`. It is a left `B`-linear map on the group algebra
and sends `γ` to the value of `χ` at the class of the trace at `γ`. -/
def _root_.AlgHom.excursionTrace
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) :
    B[Γ] →ₗ[B] B :=
  (basis Γ B).constr ℕ fun γ ↦ χ (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant)

@[simp]
theorem _root_.AlgHom.excursionTrace_single
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B)
    (γ : Γ) (b : B) :
    χ.excursionTrace (single γ b) =
      b * χ (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) := by
  rw [AlgHom.excursionTrace, basis_constr_single, smul_eq_mul]

/-- The trace function of an excursion character of `GL_d` has the value `d` at `1`. -/
@[simp]
theorem _root_.AlgHom.excursionTrace_one
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) :
    χ.excursionTrace 1 = d := by
  have h := ι_wordTrace.{u, v, w, a} (k := k) (d := d) q (Fin.elim0 : Fin 0 → Γ) 1
  rw [wordTrace_one, map_natCast, map_one] at h
  rw [one_def, χ.excursionTrace_single, ← h, map_natCast, one_mul]

/-- The trace function of an excursion character has the same value at `γ * δ` and at `δ * γ`. -/
theorem _root_.AlgHom.excursionTrace_single_mul_comm
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B)
    (γ δ : Γ) (b : B) :
    χ.excursionTrace (single (γ * δ) b) = χ.excursionTrace (single (δ * γ) b) := by
  have h := congrArg (ι _ _ (map_one_apply _) q ![γ, δ])
    (FreeGroup.wordTrace_mul_comm.{u, v, a} (k := k) (Q := Q) (d := d) (.of 0) (.of 1))
  simp only [ι_wordTrace, map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [χ.excursionTrace_single, χ.excursionTrace_single, h]

/-- The trace function of an excursion character is natural in the coefficient algebra. -/
@[simp]
theorem _root_.AlgHom.excursionTrace_comp_apply {C : Type*} [Semiring C] [Algebra k C]
    (φ : B →ₐ[k] C) (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B)
    (x : B[Γ]) :
    (φ.comp χ).excursionTrace (mapRingHom Γ (φ : B →+* C) x) = φ (χ.excursionTrace x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single γ b => simp

/-- The trace function of an excursion character is natural in the group. -/
@[simp]
theorem _root_.AlgHom.excursionTrace_comp_map {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q}
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q' →ₐ[k] B)
    (g : Γ →* Γ') (hg : q'.comp g = q) :
    (χ.comp (InvariantWordAlgebra.map _ _ _ g hg)).excursionTrace =
      χ.excursionTrace ∘ₗ mapDomainLinearMap B B g :=
  (basis Γ B).ext fun γ ↦ by simp [Function.comp_def]

variable (k q) in
/-- The trace function of the excursion character of a homomorphism `ρ` is the trace of the
representation of the group algebra that `ρ` defines. -/
@[simp]
theorem excursionTrace_evalInvariantWord {B : Type a} [CommRing B] [Algebra k B]
    (ρ : Γ →* GL (Fin d) B) :
    (evalInvariantWord k q ρ).excursionTrace = Matrix.traceLinearMap (Fin d) B B ∘ₗ
      (lift B (Matrix (Fin d) (Fin d) B) Γ ((Units.coeHom _).comp ρ)).toLinearMap := by
  refine (basis Γ B).ext fun γ ↦ ?_
  simp [evalInvariantWord_ι_traceInvariant, -evalInvariantWord_ι]

end ExcursionTrace

end Trace

/-- The coordinate algebra of `GL_d^n` is generated by the entries of the words in the matrices of
the generic tuple, for the trivial action of `Q`. -/
private theorem mem_adjoin_entries_genericTuple
    [Small.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d)] (s : Fin n → Q)
    (c : Shrink.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d)) :
    c ∈ Algebra.adjoin k {c | ∃ (w : FreeGroup (Fin n)) (i j : Fin d), c = (FreeGroup.lift
      (fun l ↦ pointsMulEquiv d (genericTuple (H := coordinateHopfAlgebra k d)
          (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) s l).left) w).val i j} := by
  set X := fun l ↦ pointsMulEquiv d (genericTuple (H := coordinateHopfAlgebra k d)
    (fun _ ↦ (1 : Q →* MulAut _))
      (map_one_apply _) s l).left
  set S := Algebra.adjoin k {c | ∃ (w : FreeGroup (Fin n)) (i j : Fin d),
    c = (FreeGroup.lift X w).val i j}
  have hS (w : FreeGroup (Fin n)) (i j : Fin d) : (FreeGroup.lift X w).val i j ∈ S :=
    Algebra.subset_adjoin ⟨w, i, j, rfl⟩
  have h : S.comap (Shrink.algEquiv k _).symm.toAlgHom = ⊤ := by
    refine PiTensorProduct.eq_top_of_forall_range_singleAlgHom_le fun l ↦ ?_
    rintro _ ⟨c, rfl⟩
    have hdet :
        (↑(Matrix.GeneralLinearGroup.det (X l))⁻¹ : Shrink.{a} (⨂[k] _ : Fin n, _)) ∈ S := by
      rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply]
      exact Subalgebra.det_mem (Subalgebra.mem_matrix.mpr fun i j ↦ by
        simpa using hS (FreeGroup.of l)⁻¹ i j)
    have hc := generalLinearToPoint_apply_mem d S
      (fun i j ↦ by simpa using hS (FreeGroup.of l) i j) hdet c
    have hl : generalLinearToPoint (R := k) d (X l) =
        toConv ((Shrink.algEquiv k (⨂[k] _ : Fin n, coordinateHopfAlgebra k d)).symm.toAlgHom.comp
          (univTuple k (coordinateHopfAlgebra k d) (Fin n) l).ofConv) :=
      (pointsMulEquiv_symm_apply d _).symm.trans <|
        ((pointsMulEquiv d).symm_apply_apply _).trans
          ((genericTuple_left s l).trans (AlgHom.mapValue_apply _ _))
    rw [hl, univTuple_ofConv] at hc
    exact hc
  have hc : Shrink.algEquiv k _ c ∈ S.comap (Shrink.algEquiv k _).symm.toAlgHom :=
    h ▸ Algebra.mem_top
  simpa using hc

/-- Let `t₀` be a tuple in `GL_d ⋊ Q` over `A₀`, for the trivial action of `Q`, such that each tuple
with the same component in `Q` is an image of `t₀`, and let `t` be the image of `t₀` over `A₀ ⊗ ℚ`.
Then the conjugation of `t` by a point of `GL_d` is given by an endomorphism of `A₀ ⊗ ℚ`. -/
private theorem exists_map_comp_eq_conj_comp {A₀ : CommAlgCat.{a} k}
    {t₀ : Fin n → (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _)).obj A₀}
    (h₀ : ∀ {R : CommAlgCat.{a} k} (x : Fin n → (points (pointsFunctor
      (H := coordinateHopfAlgebra k d)) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _)).obj R),
      (∀ l, (x l).right = (t₀ l).right) → ∃ φ : A₀ ⟶ R, (points (pointsFunctor
        (H := coordinateHopfAlgebra k d)) (fun _ ↦ (1 : Q →* MulAut _))
          (map_one_apply _)).map φ ∘ t₀ = x)
    {t : Fin n → (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _)).obj (.of k (A₀ ⊗[ℤ] ℚ))}
    (ht : (points (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ (1 : Q →* MulAut _))
      (map_one_apply _)).map (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft) ∘ t₀ = t)
    (p : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj (.of k (A₀ ⊗[ℤ] ℚ))) :
    ∃ θ : CommAlgCat.of k (A₀ ⊗[ℤ] ℚ) ⟶ .of k (A₀ ⊗[ℤ] ℚ),
      (points (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ (1 : Q →* MulAut _))
        (map_one_apply _)).map θ ∘ t = MulAut.conj (SemidirectProduct.inl p) ∘ t := by
  subst ht
  obtain ⟨φ, hφ⟩ := h₀ (MulAut.conj (SemidirectProduct.inl p) ∘ _) fun l ↦
    (SemidirectProduct.conj_inl_right p _).trans (points_map_right _ _ _ _ (t₀ l))
  -- The homomorphism `φ : A₀ → A₀ ⊗ ℚ` extends to `A₀ ⊗ ℚ`.
  let θ : CommAlgCat.of k (A₀ ⊗[ℤ] ℚ) ⟶ .of k (A₀ ⊗[ℤ] ℚ) := CommAlgCat.ofHom <|
    Algebra.TensorProduct.lift φ.hom Algebra.TensorProduct.includeRight fun _ _ ↦ .all _ _
  have h : CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ θ = φ := by ext; simp [θ]
  -- The map of a composite in `GrpCat` is the composite of the functions.
  exact ⟨θ, .trans (by rw [← h, Functor.map_comp]; rfl) hφ⟩

/-- If the image of `a` in `A₀ ⊗ ℚ` is a rational combination of images of elements of a subalgebra
`S` of `A₀`, then `S` contains a nonzero multiple of `a`. -/
private theorem exists_nsmul_mem_of_includeLeft_mem_span {A₀ : Type a} [CommRing A₀] [Algebra k A₀]
    (S : Subalgebra k A₀) {a : A₀}
    (h : letI : Algebra ℚ (A₀ ⊗[ℤ] ℚ) := Algebra.TensorProduct.rightAlgebra
      (Algebra.TensorProduct.includeLeft : A₀ →ₐ[k] A₀ ⊗[ℤ] ℚ) a ∈ Submodule.span ℚ
        (S.map (Algebra.TensorProduct.includeLeft : A₀ →ₐ[k] A₀ ⊗[ℤ] ℚ) : Set (A₀ ⊗[ℤ] ℚ))) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ S := by
  let : Algebra ℚ (A₀ ⊗[ℤ] ℚ) := Algebra.TensorProduct.rightAlgebra
  have hj : ⇑(Algebra.TensorProduct.includeLeft : A₀ →ₐ[k] A₀ ⊗[ℤ] ℚ) =
      (IsScalarTower.toAlgHom ℤ A₀ (A₀ ⊗[ℤ] ℚ)).toLinearMap := funext fun a ↦ by simp
  rw [Subalgebra.coe_map, hj] at h
  exact ((S.toSubmodule.toAddSubgroup.map_mem_rat_span_image_iff_exists_nsmul_mem _).1 h).imp
    fun _ h ↦ ⟨h.1.ne', h.2⟩

/-- Let `t₀` be a tuple in `GL_d ⋊ Q` over `A₀`, for the trivial action of `Q`, such that each tuple
with the same component in `Q` is an image of `t₀`. If the value at `t₀` of an invariant function
`f` is a polynomial over `k` in the entries of the words in `t₀`, then a nonzero multiple of it is
the value at `t₀` of a polynomial in the traces of words. -/
private theorem exists_mem_adjoin_range_wordTrace_nsmul_apply_eq {A₀ : CommAlgCat.{a} k}
    {t₀ : Fin n → (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _)).obj A₀}
    (h₀ : ∀ {R : CommAlgCat.{a} k} (x : Fin n → (points (pointsFunctor
      (H := coordinateHopfAlgebra k d)) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _)).obj R),
      (∀ l, (x l).right = (t₀ l).right) → ∃ φ : A₀ ⟶ R, (points (pointsFunctor
        (H := coordinateHopfAlgebra k d)) (fun _ ↦ (1 : Q →* MulAut _))
          (map_one_apply _)).map φ ∘ t₀ = x)
    (f : invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) n)
    (hf : f.val A₀ t₀ ∈ Algebra.adjoin k {c | ∃ (w : FreeGroup (Fin n)) (i j : Fin d),
      c = (FreeGroup.lift (fun l ↦ pointsMulEquiv d (t₀ l).left) w).val i j}) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ h ∈ Algebra.adjoin k (Set.range (wordTrace (Q := Q) (n := n))),
      N • f.val A₀ t₀ = h.val A₀ t₀ := by
  let A : CommAlgCat.{a} k := .of k (A₀ ⊗[ℤ] ℚ)
  let : Algebra ℚ A := Algebra.TensorProduct.rightAlgebra
  let j : A₀ ⟶ A := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let P := points (pointsFunctor (H := coordinateHopfAlgebra k d))
    (fun R : CommAlgCat.{a} k ↦ (1 : Q →* MulAut _)) (map_one_apply _)
  let t := P.map j ∘ t₀
  let X₀ (l : Fin n) := pointsMulEquiv d (t₀ l).left
  -- The words in the image `t` of `t₀` are the images of the words in `t₀`.
  let X := (Matrix.GeneralLinearGroup.map (j.hom : A₀ →+* A)).comp (FreeGroup.lift X₀)
  have hX : FreeGroup.lift (fun l ↦ pointsMulEquiv d (t l).left) = X :=
    FreeGroup.ext_hom _ _ fun l ↦ by
      rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact pointsMulEquiv_points_map_left j (t₀ l)
  have hj (h : invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
      (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) n) : j.hom (h.val A₀ t₀) = h.val A t :=
    (mem_invariants.mp h.property).1 j t₀
  -- Each rational matrix gives the endomorphism that conjugates the tuple `t`.
  let p (g : GL (Fin d) ℚ) : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj A :=
    (pointsMulEquiv d).symm (Matrix.GeneralLinearGroup.map (algebraMap ℚ A) g⁻¹)
  choose θ hθ using fun g ↦ exists_map_comp_eq_conj_comp h₀ (t := t) rfl (p g)
  -- It is sufficient to find a rational combination of images in `A₀ ⊗ ℚ`.
  let ev := ((Pi.evalAlgHom k _ t₀).comp (Pi.evalAlgHom k _ A₀)).comp
    (invariants _ (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) n).val
  have hev (h) : ev h = h.val A₀ t₀ := rfl -- By definition, `ev` is the evaluation at `t₀`.
  let S := (Algebra.adjoin k (Set.range (wordTrace (Q := Q) (n := n)))).map ev
  suffices h : j.hom (f.val A₀ t₀) ∈ Submodule.span ℚ (S.map j.hom : Set A) by
    obtain ⟨N, hN, h, hh, e⟩ := exists_nsmul_mem_of_includeLeft_mem_span S h
    exact ⟨N, hN, h, hh, e.symm.trans (hev h)⟩
  refine mem_span_of_forall_trace_mem_of_mem_adjoin_of_map_eq (fun w ↦ (X w).val)
      (fun v w ↦ by rw [map_mul, Units.val_mul]) (fun g ↦ (θ g).hom) (fun g w ↦ ?_) _
      (fun w ↦ ?_) (j.hom (f.val A₀ t₀)) ?_ fun g ↦ ?_
  · -- `θ g` conjugates the words by `g`.
    refine MonoidHom.map_eq_conj_of_forall_of ((Units.coeHom _).comp X)
      FreeGroup.of FreeGroup.ext_hom ((θ g).hom : A →+* A) (algebraMap ℚ A) g (fun l ↦ ?_) w
    rw [MonoidHom.comp_apply, ← hX, FreeGroup.lift_apply_of, Units.coeHom_apply,
      ← Matrix.GeneralLinearGroup.val_map_apply, map_pointsMulEquiv_eq_conj (congrFun (hθ g) l)]
    simp only [p, MulEquiv.apply_symm_apply, Units.val_mul, ← map_inv, inv_inv,
      Matrix.GeneralLinearGroup.val_map_apply]
  · -- The traces of the words are images of elements of `S`.
    refine ⟨_, ⟨_, Algebra.subset_adjoin ⟨w, rfl⟩, hev _⟩, (hj (wordTrace w)).trans ?_⟩
    exact (wordTrace_apply w A t).trans (by rw [hX])
  · -- The value of `f` is a polynomial in the entries of the words.
    refine Algebra.adjoin_mono ?_ ((AlgHom.map_adjoin j.hom _).le ⟨_, hf, rfl⟩)
    rintro _ ⟨_, ⟨w, i, l, rfl⟩, rfl⟩
    exact ⟨w, i, l, (Matrix.GeneralLinearGroup.map_apply ..).symm⟩
  · -- `θ g` fixes the value of `f`, because `f` is invariant.
    rw [hj]
    exact ((mem_invariants.mp f.property).1 (θ g) t).trans
      ((congrArg (f.val A) (hθ g)).trans ((mem_invariants.mp f.property).2 A (p g) t))

variable [Small.{a} k]

/-- **Traces of words generate the invariant functions on tuples in `GL_d` up to integer factors.**
Let `Q` act trivially on `GL_d` over a commutative ring `k`. For each invariant function `f` on
tuples in `GL_d ⋊ Q` and each component `s`, a nonzero multiple `N • f` is equal on the component
`s` to a polynomial over `k` in the traces of words. -/
theorem exists_mem_adjoin_range_wordTrace_nsmul_eq
    (f : invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) n)
    (s : Fin n → Q) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ h ∈ Algebra.adjoin k (Set.range (wordTrace (Q := Q) (n := n))),
      ∀ (R : CommAlgCat.{a} k) x, (∀ i, (x i).right = s i) → N • f.val R x = h.val R x := by
  have : Small.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d) :=
    Algebra.FiniteType.small (R := k)
  obtain ⟨N, hN, h, hh, e⟩ := exists_mem_adjoin_range_wordTrace_nsmul_apply_eq
    (t₀ := genericTuple (H := coordinateHopfAlgebra k d) (fun _ ↦ (1 : Q →* MulAut _))
      (map_one_apply _) s)
    (fun x hx ↦ exists_map_genericTuple_eq fun l ↦ (hx l).trans (genericTuple_right s l)) f
    (mem_adjoin_entries_genericTuple s _)
  -- The values of `N • f` are the multiples of the values of `f`.
  have hNf (R) (x) : (N • f).val R x = N • f.val R x := by simp
  exact ⟨N, hN, h, hh, fun R x hx ↦ (hNf R x).symm.trans <| eq_of_genericTuple_eq
    (mem_invariants.mp (N • f).property).1 (mem_invariants.mp h.property).1 ((hNf _ _).trans e) hx⟩

/-- **Traces of words generate the invariant functions on tuples in `GL_d`**: if `Q` acts trivially
and `k` is a commutative `ℚ`-algebra, each invariant function is equal to a polynomial in the traces
of words on the component `s` of the space of tuples in `GL_d ⋊ Q`. -/
theorem exists_mem_adjoin_range_wordTrace_eq [Algebra ℚ k]
    (f : invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) n)
    (s : Fin n → Q) :
    ∃ h ∈ Algebra.adjoin k (Set.range (wordTrace (Q := Q) (n := n))),
      ∀ (R : CommAlgCat.{a} k) x, (∀ i, (x i).right = s i) → f.val R x = h.val R x := by
  obtain ⟨N, hN, h, hh, e⟩ := exists_mem_adjoin_range_wordTrace_nsmul_eq f s
  refine ⟨algebraMap ℚ k (N : ℚ)⁻¹ • h, Subalgebra.smul_mem _ hh _, fun R x hx ↦ ?_⟩
  rw [Subalgebra.coe_smul, Pi.smul_apply, Pi.smul_apply, ← e R x hx,
    algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 hN)]

/-- **The first fundamental theorem for tuples in `GL_d`**: over a commutative `ℚ`-algebra and for
trivial `Q`, the traces of words generate the algebra of invariant functions on tuples. -/
@[simp]
theorem adjoin_range_wordTrace [Algebra ℚ k] [Subsingleton Q] :
    Algebra.adjoin k (Set.range (wordTrace.{u, v, a} (k := k) (Q := Q) (d := d) (n := n))) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun f ↦ ?_
  obtain ⟨h, hh, e⟩ := exists_mem_adjoin_range_wordTrace_eq f 1
  obtain rfl : f = h :=
    Subtype.ext <| funext fun R ↦ funext fun x ↦ e R x fun _ ↦ Subsingleton.elim _ _
  exact hh

variable {Γ : Type w} [Group Γ] {q : Γ →* Q}

/-- **The classes of the trace at the elements of `Γ` generate the invariant word algebra** of `Γ`
and `GL_d` over a commutative ring `k` up to integer factors, for the trivial action of `Q`: each
element has a nonzero multiple `N • x` that is a polynomial over `k` in these classes. -/
theorem exists_nsmul_mem_adjoin_range_ι_traceInvariant
    (x : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q) :
    ∃ N : ℕ, N ≠ 0 ∧ N • x ∈ Algebra.adjoin k
      (Set.range fun γ : Γ ↦ ι _ _ (map_one_apply _) q (fun _ ↦ γ)
          (traceInvariant.{u, v, a} (k := k) (Q := Q) (d := d))) := by
  induction x using InvariantWordAlgebra.induction_on with
  | ι γ f =>
    obtain ⟨N, hN, h, hh, e⟩ := exists_mem_adjoin_range_wordTrace_nsmul_eq f (q ∘ γ)
    have hι : ι _ _ (map_one_apply _) q γ (N • f) = ι _ _ (map_one_apply _) q γ h := by
      simpa only [Function.comp_id] using ι_comp_eq γ id (N • f) h e
    refine ⟨N, hN, ?_⟩
    rw [← map_nsmul, hι, ← Subalgebra.mem_comap]
    refine Algebra.adjoin_le ?_ hh
    rintro _ ⟨w, rfl⟩
    exact Algebra.subset_adjoin ⟨FreeGroup.lift γ w, (ι_wordTrace q γ w).symm⟩

variable (q) in
/-- **The classes of the trace at the elements of `Γ` generate the invariant word algebra** of `Γ`
and `GL_d` over a commutative `ℚ`-algebra, for the trivial action of `Q`. -/
@[simp]
theorem adjoin_range_ι_traceInvariant [Algebra ℚ k] :
    Algebra.adjoin k
      (Set.range fun γ : Γ ↦ ι _ _ (map_one_apply _) q (fun _ ↦ γ)
          (traceInvariant.{u, v, a} (k := k) (Q := Q) (d := d))) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  obtain ⟨N, hN, h⟩ := exists_nsmul_mem_adjoin_range_ι_traceInvariant x
  exact algebraMap_inv_natCast_smul_nsmul (K := ℚ) (R := k) (Nat.cast_ne_zero.2 hN) x ▸
    Subalgebra.smul_mem _ h _

/-- Let `Q` act trivially. Two homomorphisms from the invariant word algebra of `Γ` and `GL_d` to a
torsion-free ring, for example a `ℚ`-algebra, are equal if they agree on the classes of the trace at
the elements of `Γ`. -/
theorem invariantWordAlgebra_algHom_ext {B : Type*} [Semiring B] [HasUniqueDiv B] [Algebra k B]
    {f g : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q
      →ₐ[k] B}
    (h : ∀ γ : Γ,
      f (ι _ _ (map_one_apply _) q (fun _ ↦ γ)
          (traceInvariant.{u, v, a} (k := k) (Q := Q) (d := d))) =
        g (ι _ _ (map_one_apply _) q (fun _ ↦ γ)
          (traceInvariant.{u, v, a} (k := k) (Q := Q) (d := d)))) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨N, hN, hx⟩ := exists_nsmul_mem_adjoin_range_ι_traceInvariant x
  refine nsmul_right_injective hN ?_
  simp only [← map_nsmul]
  exact AlgHom.eqOn_adjoin_iff.2 (Set.forall_mem_range.2 h) hx

/-- An excursion character with values in a torsion-free ring, for example in a `ℚ`-algebra, is
determined by its trace function. -/
theorem excursionTrace_injective {B : Type*} [Semiring B] [HasUniqueDiv B] [Algebra k B] :
    Function.Injective (AlgHom.excursionTrace (k := k) (q := q) (d := d) (B := B) :
      (InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
        CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) → _) :=
  fun χ χ' h ↦ invariantWordAlgebra_algHom_ext fun γ ↦ by
    simpa using LinearMap.congr_fun h (single γ 1)

end GeneralLinear

end

end TauCeti
