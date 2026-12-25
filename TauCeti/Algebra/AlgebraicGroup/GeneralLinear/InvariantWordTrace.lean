/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.GenericTuple
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MonoidHomConj
import TauCeti.RepresentationTheory.Symmetric.TensorAction.TraceInvariants
import TauCeti.RingTheory.PiTensorProduct.FiniteType

/-!
# Traces of words generate the invariant word algebra of the general linear group

Let `k` be a commutative ring and let a group `Q` act trivially on `GL_d` over `k`. The trace of
the first matrix is an invariant function on `1`-tuples in `GL_d ⋊ Q`. Its pullback along a word `w`
in `n` letters is the function `x ↦ tr (w(x))` on `n`-tuples. If `k` is a `ℚ`-algebra, for example a
field of characteristic zero, these functions generate all invariant functions on each component of
the space of tuples. Hence the classes of the trace at the elements of `Γ` generate the
invariant word algebra of `Γ` and `GL_d`, and they determine each homomorphism out of it.

The assumption on `k` is essential: in characteristic `p` the trace of each scalar matrix in `GL_p`
is zero, so each polynomial in the traces of words is constant on the scalar matrices, but the
determinant is not.

## Main declarations

* `TauCeti.GeneralLinear.exists_mem_adjoin_range_wordTrace_eq`: on each component, an invariant
  function is a polynomial in the traces of words.
* `TauCeti.GeneralLinear.adjoin_range_wordTrace`: for trivial `Q`, the traces of words generate the
  algebra of invariant functions on tuples.
* `TauCeti.GeneralLinear.adjoin_range_ι_traceInvariant`: the classes of the trace generate the
  invariant word algebra.
* `TauCeti.GeneralLinear.invariantWordAlgebra_algHom_ext`: homomorphisms out of the invariant word
  algebra that agree on the classes of the trace are equal.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Remark 11.8.
* C. Procesi, *The invariant theory of `n × n` matrices*, Adv. Math. 19 (1976), 306-381.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.4.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra WithConv
open scoped TensorProduct MatrixGroups

universe u v w a b

namespace TauCeti

noncomputable section

namespace GeneralLinear

open InvariantWordAlgebra

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {d n : ℕ}

section Trace

/-- The matrix of the normal coordinate is natural in the value algebra. -/
private theorem pointsMulEquiv_points_map_left {R S : CommAlgCat.{a} k} (f : R ⟶ S)
    (y : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _)).obj R) :
    pointsMulEquiv d
        ((points (pointsFunctor (H := coordinateHopfAlgebra k d))
            (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _)).map f y).left =
      Matrix.GeneralLinearGroup.map (f.hom : R →+* S) (pointsMulEquiv d y.left) :=
  -- A term, because `rw` cannot see that the objects of `points` are semidirect products.
  (congrArg (pointsMulEquiv d) (points_map_left _ _ _ f y)).trans
    (pointsMulEquiv_mapValue d f.hom y.left)

/-- Conjugation by a point of the normal factor conjugates the matrix of the normal coordinate. -/
private theorem pointsMulEquiv_conj_inl_left {R : CommAlgCat.{a} k}
    (g : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj R)
    (y : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _)).obj R) :
    pointsMulEquiv d (MulAut.conj (SemidirectProduct.inl g) y).left =
      pointsMulEquiv d g * pointsMulEquiv d y.left * (pointsMulEquiv d g)⁻¹ := by
  -- `refine`, because `y` belongs to the semidirect product only after unfolding the `GrpCat`
  -- carrier of `points`.
  refine (congrArg (pointsMulEquiv d) (SemidirectProduct.conj_inl_left_of_one g y)).trans ?_
  exact (map_mul (pointsMulEquiv d) _ _).trans
    (congrArg₂ (· * ·) (map_mul _ _ _) (map_inv _ _))

/-- The trace of the matrix of a point of `GL_d ⋊ Q`, as an invariant function on `1`-tuples. The
group `Q` acts trivially. -/
def traceInvariant :
    invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _))
        (map_one_naturality (pointsFunctor (R := k) (H := coordinateHopfAlgebra k d))) 1 :=
  ⟨fun _ x ↦ (pointsMulEquiv d (x 0).left).val.trace, by
    refine mem_invariants.mpr ⟨fun {R S} f x ↦ ?_, fun R g x ↦ ?_⟩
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

/-- The trace of the word `w` in the matrices of a tuple, as an invariant function on tuples. -/
def wordTrace (w : FreeGroup (Fin n)) :
    invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _))
        (map_one_naturality (pointsFunctor (R := k) (H := coordinateHopfAlgebra k d))) n :=
  substitute _ _ (map_one_naturality _) (fun _ ↦ w) (traceInvariant (k := k) (Q := Q) (d := d))

/-- `wordTrace w` is the substitution of the word `w` into the invariant function
`traceInvariant`. -/
theorem wordTrace_def (w : FreeGroup (Fin n)) :
    wordTrace (k := k) (Q := Q) (d := d) w = substitute _ _ (map_one_naturality _)
      (fun _ ↦ w) (traceInvariant (k := k) (Q := Q) (d := d)) :=
  (rfl)

/-- The value of `wordTrace w` at a tuple is the trace of the word `w` in its matrices. -/
@[simp]
theorem wordTrace_apply (w : FreeGroup (Fin n)) (R : CommAlgCat.{a} k)
    (x : Fin n → (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _)).obj R) :
    (wordTrace (k := k) (Q := Q) (d := d) w).val R x =
      (FreeGroup.lift (fun i ↦ pointsMulEquiv d (x i).left) w).val.trace := by
  -- For the trivial action the first projection is a homomorphism of groups.
  let l : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
      (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _)).obj R →*
      GL (Fin d) R :=
    (pointsMulEquiv d).toMonoidHom.comp
      ((MonoidHom.fst _ Q).comp SemidirectProduct.mulEquivProd.toMonoidHom)
  rw [wordTrace_def, substitute_apply]
  -- `exact`, because the tuple belongs to the semidirect product only after unfolding `obj R`.
  exact congrArg (fun g ↦ g.val.trace) (FreeGroup.hom_map_lift l x w)

/-- The class of the trace of the word `w` at `γ` is the class of the trace at the value of `w`
at `γ`. -/
@[simp]
theorem ι_wordTrace {Γ : Type w} [Group Γ] (q : Γ →* Q) (γ : Fin n → Γ) (w : FreeGroup (Fin n)) :
    ι _ _ (map_one_naturality _) q γ (wordTrace (k := k) (Q := Q) (d := d) w) =
      ι _ _ (map_one_naturality _) q (fun _ ↦ FreeGroup.lift γ w)
        (traceInvariant (k := k) (Q := Q) (d := d)) :=
  ι_substitute _ _ (map_one_naturality _) γ _ _

/-- If a map of the value algebra acts on a point as the conjugation by the point `p`, then it acts
on its matrix as the conjugation by the matrix of `p`. -/
private theorem map_pointsMulEquiv_eq_conj {R : CommAlgCat.{a} k} {θ : R ⟶ R}
    {p : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj R}
    {y : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _)).obj R}
    (h : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _)).map θ y =
      MulAut.conj (SemidirectProduct.inl p) y) :
    Matrix.GeneralLinearGroup.map (θ.hom : R →+* R) (pointsMulEquiv d y.left) =
      pointsMulEquiv d p * pointsMulEquiv d y.left * (pointsMulEquiv d p)⁻¹ := by
  rw [← pointsMulEquiv_points_map_left θ y, h, pointsMulEquiv_conj_inl_left]

end Trace

/-- The coordinate algebra of `GL_d^n` is generated by the entries of the words in the matrices of
the generic tuple. -/
private theorem mem_adjoin_entries_genericTuple
    [Small.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d)] (s : Fin n → Q)
    (c : Shrink.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d)) :
    c ∈ Algebra.adjoin k {c | ∃ (w : FreeGroup (Fin n)) (i j : Fin d), c = (FreeGroup.lift
      (fun l ↦ pointsMulEquiv d (genericTuple (H := coordinateHopfAlgebra k d)
          (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _) s l).left) w).val i j} := by
  set X := fun l ↦ pointsMulEquiv d (genericTuple (H := coordinateHopfAlgebra k d)
    (fun _ ↦ (1 : Q →* MulAut _))
      (map_one_naturality _) s l).left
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

variable [Small.{a} k] [Algebra ℚ k]

/-- **Traces of words generate the invariant functions on tuples in `GL_d`**, on the component
`s` of the space of tuples in `GL_d ⋊ Q`, for a commutative `ℚ`-algebra `k`. -/
theorem exists_mem_adjoin_range_wordTrace_eq
    (f : invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _) n)
    (s : Fin n → Q) :
    ∃ h ∈ Algebra.adjoin k (Set.range (wordTrace (Q := Q) (n := n))),
      ∀ (R : CommAlgCat.{a} k) x, (∀ i, (x i).right = s i) → f.val R x = h.val R x := by
  have : Small.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d) :=
    Algebra.FiniteType.small (R := k)
  let A : CommAlgCat.{a} k :=
    .of k (Shrink.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d))
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ k)
  let t := genericTuple (k := k) (H := coordinateHopfAlgebra k d) (fun _ ↦ (1 : Q →* MulAut _))
    (map_one_naturality (pointsFunctor (R := k) (H := coordinateHopfAlgebra k d))) s
  let X (l : Fin n) := pointsMulEquiv d (t l).left
  -- The evaluation at the generic tuple.
  let ev : invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
      (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _) n →ₐ[k] A :=
    ((Pi.evalAlgHom k _ t).comp (Pi.evalAlgHom k _ A)).comp
        (invariants _ _ (map_one_naturality _) n).val
  -- Each rational matrix gives the endomorphism that conjugates the generic tuple.
  let c (g : GL (Fin d) ℚ) : GL (Fin d) A := Matrix.GeneralLinearGroup.map (algebraMap ℚ A) g⁻¹
  let p (g : GL (Fin d) ℚ) : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj A :=
    (pointsMulEquiv d).symm (c g)
  have hθ (g : GL (Fin d) ℚ) : ∃ θ : A ⟶ A,
      (points (pointsFunctor (H := coordinateHopfAlgebra k d))
          (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _)).map θ ∘ t =
        MulAut.conj (SemidirectProduct.inl (p g)) ∘ t :=
    exists_map_genericTuple_eq fun l ↦
      (SemidirectProduct.conj_inl_right (p g) (t l)).trans (genericTuple_right s l)
  choose θ hθ using hθ
  have hm : ev f ∈ (Algebra.adjoin k (Set.range (wordTrace (Q := Q) (n := n)))).map ev := by
    refine mem_of_forall_trace_mem_of_mem_adjoin_of_map_eq (fun w ↦ (FreeGroup.lift X w).val)
      (fun v w ↦ by rw [map_mul, Units.val_mul]) (fun g ↦ (θ g).hom) (fun g w ↦ ?_) _
      (fun w ↦ ?_) (ev f) (mem_adjoin_entries_genericTuple s (ev f)) fun g ↦ ?_
    · refine MonoidHom.map_eq_conj_of_forall_of ((Units.coeHom _).comp (FreeGroup.lift X))
        FreeGroup.of FreeGroup.ext_hom ((θ g).hom : A →+* A) (algebraMap ℚ A) g (fun l ↦ ?_) w
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Units.coeHom_apply]
      rw [← Matrix.GeneralLinearGroup.val_map_apply,
        map_pointsMulEquiv_eq_conj (congrFun (hθ g) l)]
      simp only [p, c, X, MulEquiv.apply_symm_apply, Units.val_mul, ← map_inv, inv_inv,
        Matrix.GeneralLinearGroup.val_map_apply]
    · exact ⟨_, Algebra.subset_adjoin ⟨w, rfl⟩, wordTrace_apply w A t⟩
    · -- `exact`, because `ev f` is the value of `f` at `t` only after unfolding `ev`.
      exact ((mem_invariants.mp f.property).1 (θ g) t).trans
        ((congrArg (f.val A) (hθ g)).trans ((mem_invariants.mp f.property).2 A (p g) t))
  obtain ⟨h, hh, e⟩ := hm
  exact ⟨h, hh, fun R x hx ↦ eq_of_genericTuple_eq (mem_invariants.mp f.property).1
    (mem_invariants.mp h.property).1 e.symm hx⟩

/-- **The first fundamental theorem for tuples in `GL_d`**: over a commutative `ℚ`-algebra, the
traces of words generate the algebra of invariant functions on tuples. -/
theorem adjoin_range_wordTrace [Subsingleton Q] :
    Algebra.adjoin k (Set.range (wordTrace.{u, v, a} (k := k) (Q := Q) (d := d) (n := n))) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun f ↦ ?_
  obtain ⟨h, hh, e⟩ := exists_mem_adjoin_range_wordTrace_eq f 1
  obtain rfl : f = h :=
    Subtype.ext <| funext fun R ↦ funext fun x ↦ e R x fun _ ↦ Subsingleton.elim _ _
  exact hh

variable {Γ : Type w} [Group Γ] {q : Γ →* Q}

variable (q) in
/-- **The classes of the trace at the elements of `Γ` generate the invariant word algebra** of `Γ`
and `GL_d` over a commutative `ℚ`-algebra. -/
theorem adjoin_range_ι_traceInvariant :
    Algebra.adjoin k
      (Set.range fun γ : Γ ↦ ι _ _ (map_one_naturality _) q (fun _ ↦ γ)
          (traceInvariant.{u, v, a} (k := k) (Q := Q) (d := d))) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  induction x using InvariantWordAlgebra.induction_on with
  | ι γ f =>
    obtain ⟨h, hh, e⟩ := exists_mem_adjoin_range_wordTrace_eq f (q ∘ γ)
    rw [show ι _ _ (map_one_naturality _) q γ f = ι _ _ (map_one_naturality _) q γ h
        from ι_comp_eq γ id f h e]
    rw [← Subalgebra.mem_comap]
    refine Algebra.adjoin_le ?_ hh
    rintro _ ⟨w, rfl⟩
    exact Algebra.subset_adjoin ⟨FreeGroup.lift γ w, (ι_wordTrace q γ w).symm⟩

/-- Two homomorphisms out of the invariant word algebra of `Γ` and `GL_d` over a commutative
`ℚ`-algebra are equal if they agree on the classes of the trace at the elements of `Γ`. -/
theorem invariantWordAlgebra_algHom_ext {B : Type*} [Semiring B] [Algebra k B]
    {f g : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_naturality _) q
      →ₐ[k] B}
    (h : ∀ γ : Γ,
      f (ι _ _ (map_one_naturality _) q (fun _ ↦ γ)
          (traceInvariant.{u, v, a} (k := k) (Q := Q) (d := d))) =
        g (ι _ _ (map_one_naturality _) q (fun _ ↦ γ)
          (traceInvariant.{u, v, a} (k := k) (Q := Q) (d := d)))) : f = g :=
  AlgHom.ext_of_adjoin_eq_top (adjoin_range_ι_traceInvariant q) (by rintro _ ⟨γ, rfl⟩; exact h γ)

end GeneralLinear

end

end TauCeti
