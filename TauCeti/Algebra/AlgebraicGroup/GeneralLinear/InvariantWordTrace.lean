/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Shrink
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
import TauCeti.GroupTheory.FreeGroup.Basic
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

* `TauCeti.InvariantWordAlgebra.genericTuple`: the generic tuple of points of a commutative Hopf
  algebra, with a prescribed component in `Q`.
* `TauCeti.InvariantWordAlgebra.eq_of_genericTuple_eq` and
  `TauCeti.InvariantWordAlgebra.invariants_ext_genericTuple`: a natural function on tuples is
  determined by its values at the generic tuples, over each base ring.
* `TauCeti.GeneralLinear.traceInvariant`: the trace as an invariant function on `1`-tuples.
* `TauCeti.GeneralLinear.wordTrace`: the trace of a word as an invariant function on tuples.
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

namespace InvariantWordAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable {Q : Type w} [Group Q] {n : ℕ}
variable {φ : ∀ R : CommAlgCat.{a} k, Q →* MulAut ((pointsFunctor (H := H)).obj R)}
variable {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q)
  (x : (pointsFunctor (H := H)).obj R),
  (pointsFunctor (H := H)).map f (φ R q x) = φ T q ((pointsFunctor (H := H)).map f x)}

variable [Small.{a} (⨂[k] _ : Fin n, H)]

variable (φ hφ) in
/-- The generic `n`-tuple of points of `H`, with values in the coordinate algebra of `H^n`, and with
the component `s` in `Q`. The coordinate algebra is replaced by its copy in the universe `a` of
the algebras on which the functor of points is defined. -/
def genericTuple (s : Fin n → Q) :
    Fin n → (points (pointsFunctor (H := H)) φ hφ).obj
      (.of k (Shrink.{a} (⨂[k] _ : Fin n, H))) :=
  fun i ↦ ⟨AlgHom.mapValue (Shrink.algEquiv k _).symm.toAlgHom (univTuple k H (Fin n) i), s i⟩

@[simp]
theorem genericTuple_left (s : Fin n → Q) (i : Fin n) :
    (genericTuple φ hφ s i).left =
      AlgHom.mapValue (Shrink.algEquiv k _).symm.toAlgHom (univTuple k H (Fin n) i) :=
  (rfl)

@[simp]
theorem genericTuple_right (s : Fin n → Q) (i : Fin n) : (genericTuple φ hφ s i).right = s i :=
  (rfl)

/-- Each tuple is the image of the generic tuple with the same component in `Q`. -/
theorem exists_map_genericTuple_eq {R : CommAlgCat.{a} k} {s : Fin n → Q}
    {x : Fin n → (points (pointsFunctor (H := H)) φ hφ).obj R} (hx : ∀ i, (x i).right = s i) :
    ∃ f : .of k (Shrink.{a} (⨂[k] _ : Fin n, H)) ⟶ R,
      (points (pointsFunctor (H := H)) φ hφ).map f ∘ genericTuple φ hφ s = x := by
  refine ⟨CommAlgCat.ofHom ((tupleEval fun i ↦ (x i).left).comp
    (Shrink.algEquiv k _).toAlgHom), funext fun i ↦ SemidirectProduct.ext ?_ (hx i).symm⟩
  refine (AlgHom.mapValue_mapValue _ _ _).trans (WithConv.ext ?_)
  rw [AlgHom.mapValue_apply, ofConv_toConv, ← tupleEval_comp_univTuple (fun i ↦ (x i).left) i]
  exact AlgHom.ext fun c ↦ congrArg (tupleEval _) ((Shrink.algEquiv k _).apply_symm_apply _)

/-- **A natural function on tuples is determined by the generic tuple.** Two functions on tuples
that are natural in the algebra and agree at the generic tuple with the component `s` in `Q` agree
at all tuples with this component. The functions do not have to be invariant. -/
theorem eq_of_genericTuple_eq
    {f h : ∀ R : CommAlgCat.{a} k,
      (Fin n → (points (pointsFunctor (H := H)) φ hφ).obj R) → R}
    (hf : ∀ {R S : CommAlgCat.{a} k} (g : R ⟶ S) x,
      g.hom (f R x) = f S ((points (pointsFunctor (H := H)) φ hφ).map g ∘ x))
    (hh : ∀ {R S : CommAlgCat.{a} k} (g : R ⟶ S) x,
      g.hom (h R x) = h S ((points (pointsFunctor (H := H)) φ hφ).map g ∘ x))
    {s : Fin n → Q} (e : f _ (genericTuple φ hφ s) = h _ (genericTuple φ hφ s))
    {R : CommAlgCat.{a} k} {x : Fin n → (points (pointsFunctor (H := H)) φ hφ).obj R}
    (hx : ∀ i, (x i).right = s i) : f R x = h R x := by
  obtain ⟨g, hg⟩ := exists_map_genericTuple_eq hx
  rw [← hg, ← hf, ← hh, e]

/-- Invariant functions on tuples that agree at all generic tuples are equal. For trivial `Q` there
is one generic tuple. -/
theorem invariants_ext_genericTuple {f h : invariants (pointsFunctor (H := H)) φ hφ n}
    (e : ∀ s, f.val _ (genericTuple φ hφ s) = h.val _ (genericTuple φ hφ s)) : f = h :=
  Subtype.ext <| funext fun _ ↦ funext fun x ↦
    eq_of_genericTuple_eq (mem_invariants.mp f.property).1 (mem_invariants.mp h.property).1
      (e fun i ↦ (x i).right) fun _ ↦ rfl

end InvariantWordAlgebra

namespace GeneralLinear

open InvariantWordAlgebra

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {d n : ℕ}

section Trace

variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q)
  (x : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj R),
  (pointsFunctor (H := coordinateHopfAlgebra k d)).map f ((1 : Q →* MulAut _) q x) =
    (1 : Q →* MulAut _) q ((pointsFunctor (H := coordinateHopfAlgebra k d)).map f x))

/-- Conjugation by `N` in the direct product `N ⋊[1] G`, on the first component. -/
private theorem conj_inl_left {N G : Type*} [Group N] [Group G] (g : N) (y : N ⋊[1] G) :
    (MulAut.conj (SemidirectProduct.inl g) y).left = g * y.left * g⁻¹ := by
  simp

/-- Conjugation by `N` in the direct product `N ⋊[1] G` fixes the second component. -/
private theorem conj_inl_right {N G : Type*} [Group N] [Group G] (g : N) (y : N ⋊[1] G) :
    (MulAut.conj (SemidirectProduct.inl g) y).right = y.right := by
  simp

/-- The matrix of the conjugate of a point is the conjugate of its matrix. -/
private theorem pointsMulEquiv_conj {R : Type*} [CommRing R] [Algebra k R]
    (g y : WithConv (coordinateHopfAlgebra k d →ₐ[k] R)) :
    pointsMulEquiv d (g * y * g⁻¹) =
      pointsMulEquiv d g * pointsMulEquiv d y * (pointsMulEquiv d g)⁻¹ := by
  rw [map_mul, map_mul, map_inv]

/-- The trace of the matrix of a point of `GL_d ⋊ Q`, as an invariant function on `1`-tuples. The
group `Q` acts trivially. -/
def traceInvariant :
    invariants (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ 1 :=
  ⟨fun _ x ↦ (pointsMulEquiv d (x 0).left).val.trace, by
    refine mem_invariants.mpr ⟨fun {R S} f x ↦ ?_, fun R g x ↦ ?_⟩
    · refine (AddMonoidHom.map_trace f.hom _).trans (congrArg Matrix.trace ?_)
      exact congrArg Units.val (pointsMulEquiv_mapValue d f.hom (x 0).left).symm
    · refine (congrArg (fun y ↦ (pointsMulEquiv d y).val.trace) (conj_inl_left g (x 0))).trans ?_
      refine (congrArg (fun y ↦ y.val.trace) (pointsMulEquiv_conj g (x 0).left)).trans ?_
      exact Matrix.trace_units_conj _ _⟩

@[simp]
theorem traceInvariant_apply (R : CommAlgCat.{a} k) (x) :
    (traceInvariant (d := d) hφ).val R x = (pointsMulEquiv d (x 0).left).val.trace :=
  (rfl)

/-- The trace of the word `w` in the matrices of a tuple, as an invariant function on tuples. -/
def wordTrace (w : FreeGroup (Fin n)) :
    invariants (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ n :=
  substitute _ _ hφ (fun _ ↦ w) (traceInvariant hφ)

/-- The value of `wordTrace w` at a tuple is the trace of the word `w` in its matrices. -/
@[simp]
theorem wordTrace_apply (w : FreeGroup (Fin n)) (R : CommAlgCat.{a} k)
    (x : Fin n → (points (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ).obj R) :
    (wordTrace hφ w).val R x =
      (FreeGroup.lift (fun i ↦ pointsMulEquiv d (x i).left) w).val.trace := by
  -- For the trivial action the first projection is a homomorphism of groups.
  let l : (points (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ).obj R →*
      GL (Fin d) R :=
    { toFun := fun y ↦ pointsMulEquiv d y.left
      map_one' := map_one (pointsMulEquiv d)
      map_mul' := fun y z ↦ map_mul (pointsMulEquiv d) y.left z.left }
  rw [wordTrace, substitute_apply]
  exact congrArg (fun g ↦ g.val.trace) (FreeGroup.hom_map_lift l x w)

/-- The class of the trace of the word `w` at `γ` is the class of the trace at the value of `w`
at `γ`. -/
@[simp]
theorem ι_wordTrace {Γ : Type w} [Group Γ] (q : Γ →* Q) (γ : Fin n → Γ) (w : FreeGroup (Fin n)) :
    ι _ _ hφ q γ (wordTrace hφ w) =
      ι _ _ hφ q (fun _ ↦ FreeGroup.lift γ w) (traceInvariant (d := d) hφ) :=
  ι_substitute _ _ hφ γ _ _

variable {hφ} in
/-- If a map of the value algebra acts on a point as the conjugation by the point `p`, then it acts
on its matrix as the conjugation by the matrix of `p`. -/
private theorem map_pointsMulEquiv_eq_conj {R : CommAlgCat.{a} k} {θ : R ⟶ R}
    {p : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj R}
    {y : (points (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ).obj R}
    (h : (points (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ).map θ y =
      MulAut.conj (SemidirectProduct.inl p) y) :
    Matrix.GeneralLinearGroup.map (θ.hom : R →+* R) (pointsMulEquiv d y.left) =
      pointsMulEquiv d p * pointsMulEquiv d y.left * (pointsMulEquiv d p)⁻¹ :=
  (pointsMulEquiv_mapValue d θ.hom y.left).symm.trans <|
    (congrArg (pointsMulEquiv d) (congrArg SemidirectProduct.left h)).trans <|
      (congrArg (pointsMulEquiv d) (conj_inl_left p y)).trans (pointsMulEquiv_conj p y.left)

end Trace

variable {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q)
  (x : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj R),
  (pointsFunctor (H := coordinateHopfAlgebra k d)).map f ((1 : Q →* MulAut _) q x) =
    (1 : Q →* MulAut _) q ((pointsFunctor (H := coordinateHopfAlgebra k d)).map f x)}

/-- The coordinate algebra of `GL_d^n` is generated by the entries of the words in the matrices of
the generic tuple. -/
private theorem mem_adjoin_entries_genericTuple
    [Small.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d)] (s : Fin n → Q)
    (c : Shrink.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d)) :
    c ∈ Algebra.adjoin k {c | ∃ (w : FreeGroup (Fin n)) (i j : Fin d), c = (FreeGroup.lift
      (fun l ↦ pointsMulEquiv d (genericTuple (fun _ ↦ 1) hφ s l).left) w).val i j} := by
  set X := fun l ↦ pointsMulEquiv d (genericTuple (fun _ ↦ 1) hφ s l).left
  set S := Algebra.adjoin k {c | ∃ (w : FreeGroup (Fin n)) (i j : Fin d),
    c = (FreeGroup.lift X w).val i j}
  have hS (w : FreeGroup (Fin n)) (i j : Fin d) : (FreeGroup.lift X w).val i j ∈ S :=
    Algebra.subset_adjoin ⟨w, i, j, rfl⟩
  have h : S.comap (Shrink.algEquiv k _).symm.toAlgHom = ⊤ := by
    refine PiTensorProduct.eq_top_of_forall_range_singleAlgHom_le fun l ↦ ?_
    rintro _ ⟨c, rfl⟩
    have hdet :
        (↑(Matrix.GeneralLinearGroup.det (X l))⁻¹ : Shrink.{a} (⨂[k] _ : Fin n, _)) ∈ S := by
      rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_apply]
      refine S.sum_mem fun σ _ ↦ S.toSubmodule.toAddSubgroup.zsmul_mem ?_ _
      refine S.prod_mem fun i _ ↦ ?_
      simpa using hS (FreeGroup.of l)⁻¹ (σ i) i
    have hc := generalLinearToPoint_apply_mem d S
      (fun i j ↦ by simpa using hS (FreeGroup.of l) i j) hdet c
    have hl : generalLinearToPoint (R := k) d (X l) =
        toConv ((Shrink.algEquiv k (⨂[k] _ : Fin n, coordinateHopfAlgebra k d)).symm.toAlgHom.comp
          (univTuple k (coordinateHopfAlgebra k d) (Fin n) l).ofConv) :=
      (pointsMulEquiv_symm_apply d _).symm.trans <|
        ((pointsMulEquiv d).symm_apply_apply _).trans (AlgHom.mapValue_apply _ _)
    rw [hl, univTuple_ofConv] at hc
    exact hc
  have hc : Shrink.algEquiv k _ c ∈ S.comap (Shrink.algEquiv k _).symm.toAlgHom :=
    h ▸ Algebra.mem_top
  simpa using hc

variable [Small.{a} k] [Algebra ℚ k]

/-- **Traces of words generate the invariant functions on tuples in `GL_d`**, on the component
`s` of the space of tuples in `GL_d ⋊ Q`, for a commutative `ℚ`-algebra `k`. -/
theorem exists_mem_adjoin_range_wordTrace_eq
    (f : invariants (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ n)
    (s : Fin n → Q) :
    ∃ h ∈ Algebra.adjoin k (Set.range (wordTrace (n := n) hφ)),
      ∀ (R : CommAlgCat.{a} k) x, (∀ i, (x i).right = s i) → f.val R x = h.val R x := by
  have : Small.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d) :=
    Algebra.FiniteType.small (R := k)
  let A : CommAlgCat.{a} k :=
    .of k (Shrink.{a} (⨂[k] _ : Fin n, coordinateHopfAlgebra k d))
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ k)
  let t := genericTuple (fun _ ↦ 1) hφ s
  let X (l : Fin n) := pointsMulEquiv d (t l).left
  -- The evaluation at the generic tuple.
  let ev : invariants (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ n →ₐ[k] A :=
    { toFun := fun f ↦ f.val A t
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  -- Each rational matrix gives the endomorphism that conjugates the generic tuple.
  let c (g : GL (Fin d) ℚ) : GL (Fin d) A := Matrix.GeneralLinearGroup.map (algebraMap ℚ A) g⁻¹
  let p (g : GL (Fin d) ℚ) : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj A :=
    (pointsMulEquiv d).symm (c g)
  have hθ (g : GL (Fin d) ℚ) : ∃ θ : A ⟶ A,
      (points (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ).map θ ∘ t =
        MulAut.conj (SemidirectProduct.inl (p g)) ∘ t :=
    exists_map_genericTuple_eq fun l ↦ conj_inl_right (p g) (t l)
  choose θ hθ using hθ
  have hm : ev f ∈ (Algebra.adjoin k (Set.range (wordTrace (n := n) hφ))).map ev := by
    refine mem_of_forall_trace_mem_of_mem_adjoin_of_map_eq (fun w ↦ (FreeGroup.lift X w).val)
      (fun v w ↦ by rw [map_mul, Units.val_mul]) (fun g ↦ (θ g).hom) (fun g w ↦ ?_) _
      (fun w ↦ ?_) (ev f) (mem_adjoin_entries_genericTuple s (ev f)) fun g ↦ ?_
    · refine MonoidHom.map_eq_conj_of_forall_of ((Units.coeHom _).comp (FreeGroup.lift X))
        FreeGroup.of FreeGroup.ext_hom ((θ g).hom : A →+* A) (algebraMap ℚ A) g (fun l ↦ ?_) w
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Units.coeHom_apply]
      refine (congrArg Units.val (map_pointsMulEquiv_eq_conj (congrFun (hθ g) l))).trans ?_
      rw [show pointsMulEquiv d (p g) = c g from (pointsMulEquiv d).apply_symm_apply _,
        Units.val_mul, Units.val_mul, ← map_inv, inv_inv]
      rfl
    · exact ⟨_, Algebra.subset_adjoin ⟨w, rfl⟩, wordTrace_apply hφ w A t⟩
    · exact ((mem_invariants.mp f.property).1 (θ g) t).trans
        ((congrArg (f.val A) (hθ g)).trans ((mem_invariants.mp f.property).2 A (p g) t))
  obtain ⟨h, hh, e⟩ := hm
  exact ⟨h, hh, fun R x hx ↦ eq_of_genericTuple_eq (mem_invariants.mp f.property).1
    (mem_invariants.mp h.property).1 e.symm hx⟩

/-- **The first fundamental theorem for tuples in `GL_d`**: over a commutative `ℚ`-algebra, the
traces of words generate the algebra of invariant functions on tuples. -/
theorem adjoin_range_wordTrace [Subsingleton Q] :
    Algebra.adjoin k (Set.range (wordTrace (d := d) (n := n) hφ)) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun f ↦ ?_
  obtain ⟨h, hh, e⟩ := exists_mem_adjoin_range_wordTrace_eq f 1
  obtain rfl : f = h :=
    Subtype.ext <| funext fun R ↦ funext fun x ↦ e R x fun _ ↦ Subsingleton.elim _ _
  exact hh

variable {Γ : Type w} [Group Γ] {q : Γ →* Q}

variable (hφ q) in
/-- **The classes of the trace at the elements of `Γ` generate the invariant word algebra** of `Γ`
and `GL_d` over a commutative `ℚ`-algebra. -/
theorem adjoin_range_ι_traceInvariant :
    Algebra.adjoin k
      (Set.range fun γ : Γ ↦ ι _ _ hφ q (fun _ ↦ γ) (traceInvariant (d := d) hφ)) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  induction x using InvariantWordAlgebra.induction_on with
  | ι γ f =>
    obtain ⟨h, hh, e⟩ := exists_mem_adjoin_range_wordTrace_eq f (q ∘ γ)
    rw [show ι _ _ hφ q γ f = ι _ _ hφ q γ h from ι_comp_eq γ id f h e]
    rw [← Subalgebra.mem_comap]
    refine Algebra.adjoin_le ?_ hh
    rintro _ ⟨w, rfl⟩
    exact Algebra.subset_adjoin ⟨FreeGroup.lift γ w, (ι_wordTrace hφ q γ w).symm⟩

/-- Two homomorphisms out of the invariant word algebra of `Γ` and `GL_d` over a commutative
`ℚ`-algebra are equal if they agree on the classes of the trace at the elements of `Γ`. -/
theorem invariantWordAlgebra_algHom_ext {B : Type*} [Semiring B] [Algebra k B]
    {f g : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d)) (fun _ ↦ 1) hφ q
      →ₐ[k] B}
    (h : ∀ γ : Γ, f (ι _ _ hφ q (fun _ ↦ γ) (traceInvariant hφ)) =
      g (ι _ _ hφ q (fun _ ↦ γ) (traceInvariant hφ))) : f = g :=
  AlgHom.ext_of_adjoin_eq_top (adjoin_range_ι_traceInvariant hφ q) (by rintro _ ⟨γ, rfl⟩; exact h γ)

end GeneralLinear

end

end TauCeti
