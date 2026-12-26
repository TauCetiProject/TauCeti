/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Substitution
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SemidirectProduct.Coordinates

/-!
# The two forms of invariant functions on tuples of points

Let `C` be a commutative Hopf algebra over a commutative ring `O`. It represents an affine group
`H`. There are two forms of the invariant functions on `Hⁿ`. The algebra
`tupleInvariants O C (Fin n)` is a subalgebra of the tensor power of `C`. The algebra
`pointInvariants O C Q n` consists of the functions on the `n`-tuples of points of `H × Q` that are
natural in the coefficient algebra and invariant under conjugation by `H`. A natural function is
determined by its value at the universal tuple of points. This compares the two forms on each
component of `(H × Q)ⁿ`, and gives an isomorphism if `Q` is trivial.

## Main definitions

* `TauCeti.HopfAlgebra.toPointInvariants`, `TauCeti.HopfAlgebra.ofPointInvariants`: the two
  comparison homomorphisms between the two forms of invariant functions.
* `TauCeti.HopfAlgebra.pointInvariantsEquiv`: the two forms agree if `Q` is trivial.

## Main results

* `TauCeti.HopfAlgebra.toPointInvariants_substituteInvariants`,
  `TauCeti.HopfAlgebra.ofPointInvariants_substitute`: the comparison commutes with the
  substitution of words.
-/

public section

noncomputable section

open CategoryTheory PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

variable (O : Type u) (C : Type v) [CommRing O] [CommRing C] [HopfAlgebra O C]
  (Q : Type w) [Group Q]

/-- The algebra of the functions on `n`-tuples of points of `H × Q` that are natural in the
coefficient algebra and invariant under simultaneous conjugation by points of `H`. This is
`InvariantWordAlgebra.invariants` for the functor of points of `H` with the trivial action. -/
abbrev pointInvariants (n : ℕ) :=
  InvariantWordAlgebra.invariants
    (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _) (fun _ ↦ (1 : Q →* _))
    (fun _ _ _ _ _ ↦ by simp only [one_apply, MulAut.one_apply]) n

variable {O C Q} {n : ℕ}

/-- For the trivial action, conjugation by an element of `N` changes only the coordinate in `N`. -/
private theorem conj_inl_mk_one {N Q : Type*} [Group N] [Group Q] (g n : N) (s : Q) :
    MulAut.conj (SemidirectProduct.inl g) (⟨n, s⟩ : N ⋊[(1 : Q →* MulAut N)] Q) =
      ⟨g * n * g⁻¹, s⟩ := by
  rw [SemidirectProduct.conj_inl_mk, one_apply, MulAut.one_apply]

/-- A homomorphism of coefficient algebras acts on the component in `H`. -/
private theorem map_mk {R S : CommAlgCat.{max u v} O} (a : R ⟶ S) (x : WithConv (C →ₐ[O] R))
    (s : Q) :
    (InvariantWordAlgebra.points (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _)
      (fun _ ↦ (1 : Q →* _))
      (fun _ _ _ _ _ ↦ by simp only [one_apply, MulAut.one_apply])).map a
        (SemidirectProduct.mk x s) = SemidirectProduct.mk (AlgHom.mapValue a.hom x) s :=
  (GrpCat.semidirectProductFunctor_map_apply ..).trans <|
    SemidirectProduct.ext (pointsFunctor_map_eq_mapValue a x) rfl

/-- An invariant function in the tensor power of `C` gives a natural function on tuples of points of
`H × Q`: its evaluation at the components in `H`. -/
def toPointInvariants : tupleInvariants O C (Fin n) →ₐ[O] pointInvariants O C Q n :=
  (AlgHom.pi fun R : CommAlgCat.{max u v} O ↦ AlgHom.pi fun x ↦
    (tupleEval (S := R) fun i ↦ (x i).left).comp (tupleInvariants O C (Fin n)).val).codRestrict _
    fun f ↦ InvariantWordAlgebra.mem_invariants.mpr ⟨
      fun a x ↦ (map_tupleEval a.hom _ f.val).trans <| congrArg (tupleEval · f.val) <|
        funext fun i ↦ (congrArg SemidirectProduct.left (map_mk a (x i).left (x i).right)).symm,
      fun _ g x ↦ (congrArg (tupleEval · f.val) <| funext fun i ↦
        congrArg SemidirectProduct.left
          (conj_inl_mk_one g (x i).left (x i).right)).trans <|
            tupleEval_conj f.property g _⟩

/-- The natural function of `f` has at a tuple the value of `f` at the components in `H`. -/
@[simp]
theorem toPointInvariants_apply (f : tupleInvariants O C (Fin n)) (R : CommAlgCat.{max u v} O)
    (x) : (toPointInvariants (Q := Q) f).val R x = tupleEval (S := R) (fun i ↦ (x i).left) f.val :=
  (rfl)

/-- The value of a natural function at the tuple `(x, s)` is the image of its value at the tuple
`(univTuple, s)` under the evaluation at `x`. -/
private theorem tupleEval_apply_univTuple (F : pointInvariants O C Q n) (s : Fin n → Q)
    (R : CommAlgCat.{max u v} O) (x : Fin n → WithConv (C →ₐ[O] R)) :
    tupleEval x (F.val (.of O (⨂[O] _ : Fin n, C)) fun i ↦
      SemidirectProduct.mk (univTuple O C (Fin n) i) (s i)) =
        F.val R fun i ↦ SemidirectProduct.mk (x i) (s i) :=
  ((InvariantWordAlgebra.mem_invariants.mp F.property).1
    (CommAlgCat.ofHom (tupleEval x) : .of O (⨂[O] _ : Fin n, C) ⟶ R) _).trans <|
      congrArg (F.val R) <| funext fun i ↦ (map_mk _ _ _).trans <|
        congrArg (SemidirectProduct.mk · (s i)) (mapValue_tupleEval_univTuple x i)

/-- The value of a natural function at the universal tuple is invariant under conjugation. -/
private theorem apply_univTuple_mem (F : pointInvariants O C Q n) (s : Fin n → Q) :
    (F.val (.of O (⨂[O] _ : Fin n, C)) fun i ↦
      SemidirectProduct.mk (univTuple O C (Fin n) i) (s i)) ∈ tupleInvariants O C (Fin n) :=
  mem_tupleInvariants_iff.mpr fun S _ _ g x ↦ by
    -- A commutative semiring that is an algebra over the ring `O` is a ring.
    let R : CommAlgCat.{max u v} O :=
      @CommAlgCat.of O _ S (algebraMap O S).commSemiringToCommRing ‹_›
    refine (tupleEval_apply_univTuple F s R fun i ↦ g * x i * g⁻¹).trans <| Eq.trans ?_ <|
      ((InvariantWordAlgebra.mem_invariants.mp F.property).2 R g _).trans
        (tupleEval_apply_univTuple F s R x).symm
    exact congrArg (F.val R) (funext fun i ↦ (conj_inl_mk_one g (x i) (s i)).symm)

/-- A natural function on tuples of points of `H × Q` gives an invariant function in the tensor
power of `C` for each tuple `s` in `Q`: its value at the universal tuple of points of `H` with the
components `s` in `Q`. -/
def ofPointInvariants (s : Fin n → Q) :
    pointInvariants O C Q n →ₐ[O] tupleInvariants O C (Fin n) :=
  ((Pi.evalAlgHom O _ fun i ↦ SemidirectProduct.mk (univTuple O C (Fin n) i) (s i)).comp
    ((Pi.evalAlgHom O _ (.of O (⨂[O] _ : Fin n, C))).comp
      (pointInvariants O C Q n).val)).codRestrict _ fun F ↦ apply_univTuple_mem F s

/-- The invariant function `ofPointInvariants s F` is the value of `F` at the universal tuple of
points of `H` with the components `s` in `Q`. -/
theorem coe_ofPointInvariants (s : Fin n → Q) (F : pointInvariants O C Q n) :
    (ofPointInvariants s F).val = F.val (.of O (⨂[O] _ : Fin n, C)) fun i ↦
      SemidirectProduct.mk (univTuple O C (Fin n) i) (s i) :=
  (rfl)

/-- The value of `ofPointInvariants s F` at a tuple `x` of points of `H` is the value of `F` at the
tuple `(x, s)` of points of `H × Q`. -/
@[simp]
theorem tupleEval_ofPointInvariants (s : Fin n → Q) (F : pointInvariants O C Q n)
    (R : CommAlgCat.{max u v} O) (x : Fin n → WithConv (C →ₐ[O] R)) :
    tupleEval x (ofPointInvariants s F).val =
      F.val R fun i ↦ SemidirectProduct.mk (x i) (s i) := by
  rw [coe_ofPointInvariants]
  exact tupleEval_apply_univTuple F s R x

/-- The two comparison homomorphisms give the identity on `O[Hⁿ]^H`. -/
@[simp]
theorem ofPointInvariants_toPointInvariants (s : Fin n → Q) (f : tupleInvariants O C (Fin n)) :
    ofPointInvariants s (toPointInvariants f) = f :=
  Subtype.ext <| tupleEval_univTuple_injective <|
    (tupleEval_ofPointInvariants s (toPointInvariants f) (.of O (⨂[O] _ : Fin n, C)) _).trans
      (toPointInvariants_apply f _ _)

/-- The other composite of the comparison homomorphisms does not change the values at the tuples
with the components `s` in `Q`. -/
theorem toPointInvariants_ofPointInvariants_apply (s : Fin n → Q) (F : pointInvariants O C Q n)
    (R : CommAlgCat.{max u v} O) (x) (hx : ∀ i, (x i).right = s i) :
    (toPointInvariants (ofPointInvariants s F)).val R x = F.val R x :=
  (toPointInvariants_apply _ R x).trans <|
    (tupleEval_ofPointInvariants s F R fun i ↦ (x i).left).trans <|
      congrArg (F.val R) <| funext fun i ↦ SemidirectProduct.ext rfl (hx i).symm

/-- If `Q` is trivial, a natural function is the natural function of its value at the universal
tuple. -/
@[simp]
theorem toPointInvariants_ofPointInvariants [Subsingleton Q] (s : Fin n → Q)
    (F : pointInvariants O C Q n) : toPointInvariants (ofPointInvariants s F) = F :=
  Subtype.ext <| funext fun R ↦ funext fun x ↦
    toPointInvariants_ofPointInvariants_apply s F R x fun _ ↦ Subsingleton.elim _ _

variable (O C Q n) in
/-- **The two forms of invariant functions agree.** If `Q` is trivial, the invariant functions in
the tensor power of `C` are the natural invariant functions on tuples of points. -/
def pointInvariantsEquiv [Subsingleton Q] :
    tupleInvariants O C (Fin n) ≃ₐ[O] pointInvariants O C Q n :=
  AlgEquiv.ofAlgHom toPointInvariants (ofPointInvariants 1)
    (AlgHom.ext (toPointInvariants_ofPointInvariants 1))
    (AlgHom.ext (ofPointInvariants_toPointInvariants 1))

/-- The isomorphism is the comparison homomorphism to the natural functions. -/
@[simp]
theorem pointInvariantsEquiv_apply [Subsingleton Q] (f : tupleInvariants O C (Fin n)) :
    pointInvariantsEquiv O C Q n f = toPointInvariants f :=
  (rfl)

/-- The inverse isomorphism is the value at the universal tuple. -/
@[simp]
theorem pointInvariantsEquiv_symm_apply [Subsingleton Q] (F : pointInvariants O C Q n) :
    (pointInvariantsEquiv O C Q n).symm F = ofPointInvariants 1 F :=
  (rfl)

/-- The comparison homomorphism commutes with the substitution of words. -/
@[simp]
theorem toPointInvariants_substituteInvariants {m : ℕ} (t : Fin m → FreeGroup (Fin n))
    (f : tupleInvariants O C (Fin m)) :
    toPointInvariants (Q := Q) (substituteInvariants t f) =
      InvariantWordAlgebra.substitute _ _ _ t (toPointInvariants f) :=
  Subtype.ext <| funext fun R ↦ funext fun x ↦ by
    rw [InvariantWordAlgebra.substitute_apply, toPointInvariants_apply, toPointInvariants_apply]
    exact (tupleEval_substituteInvariants (S := R) t f _).trans <|
      congrArg (tupleEval · f.val) <| funext fun i ↦ (congrArg SemidirectProduct.left
        (SemidirectProduct.freeGroupLift_mk (fun j ↦ (x j).left) (fun j ↦ (x j).right) (t i))).symm

/-- The comparison homomorphism commutes with the reindexing of the coordinates. -/
@[simp]
theorem toPointInvariants_reindexInvariants {m : ℕ} (ζ : Fin m → Fin n)
    (f : tupleInvariants O C (Fin m)) :
    toPointInvariants (Q := Q) (reindexInvariants ζ f) =
      InvariantWordAlgebra.reindex _ _ _ ζ (toPointInvariants f) := by
  rw [← substituteInvariants_of_comp, toPointInvariants_substituteInvariants,
    InvariantWordAlgebra.substitute_of_comp]

/-- The comparison homomorphism sends the pullback along the multiplication of the last two
coordinates to the substitution of the product of the last two letters. -/
@[simp]
theorem toPointInvariants_mergeInvariants {m : ℕ} (f : tupleInvariants O C (Fin (m + 1))) :
    toPointInvariants (Q := Q) (mergeInvariants f) =
      InvariantWordAlgebra.substitute _ _ _ (FreeGroup.mulLast m) (toPointInvariants f) := by
  rw [← substituteInvariants_mulLast, toPointInvariants_substituteInvariants]

/-- If `h` is the pullback of `f` along the words `t` on the tuples with the components `s` in `Q`,
then this holds for the functions in the tensor powers of `C`. -/
theorem substituteInvariants_ofPointInvariants {m : ℕ} (s : Fin n → Q)
    (t : Fin m → FreeGroup (Fin n)) (f : pointInvariants O C Q m) (h : pointInvariants O C Q n)
    (pull : ∀ R x, (∀ i, (x i).right = s i) → f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    substituteInvariants t (ofPointInvariants (FreeGroup.lift s ∘ t) f) = ofPointInvariants s h :=
  Subtype.ext <| tupleEval_univTuple_injective <| by
    let R : CommAlgCat.{max u v} O := .of O (⨂[O] _ : Fin n, C)
    rw [tupleEval_substituteInvariants]
    refine (tupleEval_ofPointInvariants _ f R _).trans <| Eq.trans ?_ <|
      (pull R (fun i ↦ SemidirectProduct.mk (univTuple O C (Fin n) i) (s i)) fun _ ↦ rfl).trans
        (tupleEval_ofPointInvariants s h R _).symm
    exact congrArg (f.val R) <| funext fun i ↦
      (SemidirectProduct.freeGroupLift_mk (univTuple O C (Fin n)) s (t i)).symm

/-- The value at the universal tuple commutes with the substitution of words. -/
@[simp]
theorem ofPointInvariants_substitute {m : ℕ} (s : Fin n → Q) (t : Fin m → FreeGroup (Fin n))
    (f : pointInvariants O C Q m) :
    ofPointInvariants s (InvariantWordAlgebra.substitute _ _ _ t f) =
      substituteInvariants t (ofPointInvariants (FreeGroup.lift s ∘ t) f) :=
  (substituteInvariants_ofPointInvariants s t f _ fun R x _ ↦
    (InvariantWordAlgebra.substitute_apply _ _ _ t f R x).symm).symm

/-- The value at the universal tuple commutes with the reindexing of the coordinates. -/
@[simp]
theorem ofPointInvariants_reindex {m : ℕ} (s : Fin n → Q) (ζ : Fin m → Fin n)
    (f : pointInvariants O C Q m) :
    ofPointInvariants s (InvariantWordAlgebra.reindex _ _ _ ζ f) =
      reindexInvariants ζ (ofPointInvariants (s ∘ ζ) f) := by
  have e : FreeGroup.lift s ∘ FreeGroup.of ∘ ζ = s ∘ ζ :=
    funext fun _ ↦ FreeGroup.lift_apply_of
  rw [← InvariantWordAlgebra.substitute_of_comp, ofPointInvariants_substitute, e,
    substituteInvariants_of_comp]

end TauCeti.HopfAlgebra
