/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Pseudocharacter
public import TauCeti.Algebra.AlgebraicGroup.Hopf.WordEvaluation
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.GroupTheory.FreeGroup.Substitution.Induction
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# The invariant word algebra represents pseudocharacters

Let `C` be a commutative Hopf algebra over a commutative ring `O`. It represents an affine group
`H`. Let `Γ` be a group. This file proves that the invariant word algebra of `Γ` for the group
functor of `H` is the representing ring of the `H`-pseudocharacters of `Γ`: for each commutative
`O`-algebra `A`, the `O`-algebra homomorphisms from the word algebra to `A` are in bijection with
the pseudocharacters with values in `A`, naturally in `A` and in `Γ`.

The word algebra depends on a homomorphism `q : Γ →* Q` and on an action of `Q` on `H`. Here the
action is trivial and `q` is arbitrary. So the represented functor does not depend on `q`, and `Q`
can be the trivial group.

There are two forms of the invariant functions on `Hⁿ`. The algebra `tupleInvariants O C (Fin n)` is
a subalgebra of the tensor power of `C`. The algebra `pointInvariants O C Q n` consists of the
functions on the `n`-tuples of points of `H × Q` that are natural in the coefficient algebra. A
natural function is determined by its value at the universal tuple of points. This compares the two
forms on each component of `(H × Q)ⁿ`, and gives an isomorphism if `Q` is trivial.

A pseudocharacter is compatible with reindexing and with the multiplication of the last two entries.
By `FreeGroup.apply_pull_eq_of_reindex_of_mulLast` it is then compatible with each substitution of
words, and these are the relations of the word algebra.

## Main definitions

* `TauCeti.HopfAlgebra.substituteInvariants`: the pullback of invariant functions along a
  substitution of words.
* `TauCeti.HopfAlgebra.toPointInvariants`, `TauCeti.HopfAlgebra.ofPointInvariants`: the two
  comparison homomorphisms between the two forms of invariant functions.
* `TauCeti.HopfAlgebra.pointInvariantsEquiv`: the two forms agree if `Q` is trivial.
* `TauCeti.HopfAlgebra.Pseudocharacter.WordAlgebra`: the invariant word algebra for the trivial
  action.
* `TauCeti.HopfAlgebra.Pseudocharacter.universal`: the universal pseudocharacter.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv`: the representing bijection.

## Main results

* `TauCeti.HopfAlgebra.Pseudocharacter.toAlgHom_substituteInvariants`: a pseudocharacter of a group
  is compatible with each substitution of words.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_comp`,
  `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_symm_map`: naturality in the coefficient
  algebra.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_comp_map`: naturality in the group.
* `TauCeti.HopfAlgebra.Pseudocharacter.exists_universal_eq`,
  `TauCeti.HopfAlgebra.Pseudocharacter.adjoin_universal`: each element of the word algebra is a
  value of the universal pseudocharacter, so these values generate the algebra.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Lemma 3.18, Proposition 3.19 and Theorem 3.20.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
-/

public section

noncomputable section

open CategoryTheory PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

section Substitution

/-! ### Substitution of words in invariant functions -/

variable {O : Type u} {C : Type v} [CommSemiring O] [CommSemiring C] [HopfAlgebra O C]
variable {ι : Type w} {κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ] {S : Type*} [CommSemiring S] [Algebra O S]

omit [DecidableEq κ] in
/-- The word map followed by the evaluation at a tuple `x` is the evaluation at the values of the
words in `x`. -/
@[simp]
theorem tupleEval_comp_wordEvalAlgHom (x : ι → WithConv (C →ₐ[O] S)) (t : κ → FreeGroup ι) :
    (tupleEval x).comp (wordEvalAlgHom O C t) = tupleEval (FreeGroup.lift x ∘ t) := by
  classical
  exact algHom_ext fun j ↦ by
    rw [comp_wordEvalAlgHom_comp_singleAlgHom]
    simp only [tupleEval_comp_singleAlgHom, WithConv.toConv_ofConv, Function.comp_apply]

omit [DecidableEq κ] in
/-- The value of `wordEvalAlgHom O C t f` at a tuple `x` is the value of `f` at the words `t` in
`x`. -/
@[simp]
theorem tupleEval_wordEvalAlgHom (x : ι → WithConv (C →ₐ[O] S)) (t : κ → FreeGroup ι)
    (f : ⨂[O] _ : κ, C) :
    tupleEval x (wordEvalAlgHom O C t f) = tupleEval (FreeGroup.lift x ∘ t) f :=
  AlgHom.congr_fun (tupleEval_comp_wordEvalAlgHom x t) f

/-- An invariant function on `H^ι` is determined by its value at the universal tuple. -/
theorem tupleInvariants_ext {f h : tupleInvariants O C ι}
    (e : tupleEval (univTuple O C ι) f.val = tupleEval (univTuple O C ι) h.val) : f = h :=
  Subtype.ext <| by simpa only [tupleEval_univTuple, AlgHom.id_apply] using e

/-- The pullback `O[H^κ]^H → O[H^ι]^H` along the map `H^ι → H^κ` that evaluates the words `t`. -/
def substituteInvariants (t : κ → FreeGroup ι) :
    tupleInvariants O C κ →ₐ[O] tupleInvariants O C ι :=
  ((wordEvalAlgHom O C t).comp (tupleInvariants O C κ).val).codRestrict _ fun f ↦
    mem_tupleInvariants_iff.mpr fun S _ _ g x ↦ by
      have e : FreeGroup.lift (fun i ↦ g * x i * g⁻¹) ∘ t =
          fun j ↦ g * (FreeGroup.lift x ∘ t) j * g⁻¹ := funext fun j ↦ by
        simpa [Function.comp_def] using
          (FreeGroup.hom_map_lift (MulAut.conj g).toMonoidHom x (t j)).symm
      simp only [AlgHom.comp_apply, Subalgebra.val_apply, tupleEval_wordEvalAlgHom]
      rw [e, tupleEval_conj f.property]

/-- The pullback along the words `t` is the word map on the tensor powers. -/
theorem coe_substituteInvariants (t : κ → FreeGroup ι) (f : tupleInvariants O C κ) :
    (substituteInvariants t f : ⨂[O] _ : ι, C) = wordEvalAlgHom O C t f.val := by
  rw [substituteInvariants, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The value of the pullback of `f` along the words `t` at `x` is the value of `f` at the words `t`
in `x`. -/
@[simp]
theorem tupleEval_substituteInvariants (t : κ → FreeGroup ι) (f : tupleInvariants O C κ)
    (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval x (substituteInvariants t f : ⨂[O] _ : ι, C) =
      tupleEval (FreeGroup.lift x ∘ t) f.val := by
  rw [coe_substituteInvariants, tupleEval_wordEvalAlgHom]

/-- The substitution of generators is the reindexing of the coordinates. -/
@[simp]
theorem substituteInvariants_of_comp (ζ : κ → ι) :
    substituteInvariants (O := O) (C := C) (FreeGroup.of ∘ ζ) = reindexInvariants ζ :=
  AlgHom.ext fun f ↦ tupleInvariants_ext <| by
    rw [tupleEval_substituteInvariants, tupleEval_reindexInvariants]
    exact congrArg (tupleEval · f.val) (funext fun _ ↦ FreeGroup.lift_apply_of)

/-- The substitution of each generator for itself is the identity. -/
@[simp]
theorem substituteInvariants_of :
    substituteInvariants FreeGroup.of = AlgHom.id O (tupleInvariants O C ι) :=
  (substituteInvariants_of_comp id).trans reindexInvariants_id

/-- Two successive substitutions of words are the substitution of the composite words. -/
@[simp]
theorem substituteInvariants_substituteInvariants (s : κ → FreeGroup ι) (t : τ → FreeGroup κ)
    (f : tupleInvariants O C τ) :
    substituteInvariants s (substituteInvariants t f) =
      substituteInvariants (FreeGroup.lift s ∘ t) f :=
  tupleInvariants_ext <| by
    simp only [tupleEval_substituteInvariants, FreeGroup.lift_comp_lift_comp]

/-- The substitution of the product of the last two letters is the pullback along the
multiplication of the last two coordinates. -/
@[simp]
theorem substituteInvariants_mulLast (n : ℕ) :
    substituteInvariants (O := O) (C := C) (FreeGroup.mulLast n) = mergeInvariants :=
  AlgHom.ext fun f ↦ tupleInvariants_ext <| by
    rw [tupleEval_substituteInvariants, tupleEval_mergeInvariants, FreeGroup.lift_comp_mulLast]

/-- **A pseudocharacter of a group is compatible with all words.** The two axioms of a
pseudocharacter are the compatibility with reindexing and with the multiplication of the last two
entries. They give the compatibility with each substitution of words, including inverse letters and
the empty word. -/
theorem Pseudocharacter.toAlgHom_substituteInvariants {Γ A : Type*} [Group Γ] [Semiring A]
    [Algebra O A] (Θ : Pseudocharacter O C Γ A) {m n : ℕ} (t : Fin m → FreeGroup (Fin n))
    (f : tupleInvariants O C (Fin m)) (γ : Fin n → Γ) :
    Θ.toAlgHom n (substituteInvariants t f) γ = Θ.toAlgHom m f (FreeGroup.lift γ ∘ t) := by
  have pos {m n : ℕ} [NeZero n] (t : Fin m → FreeGroup (Fin n))
      (f : tupleInvariants O C (Fin m)) (γ : Fin n → Γ) :
      Θ.toAlgHom n (substituteInvariants t f) γ = Θ.toAlgHom m f (FreeGroup.lift γ ∘ t) :=
    FreeGroup.apply_pull_eq_of_reindex_of_mulLast (C := fun n ↦ tupleInvariants O C (Fin n))
      (fun t f ↦ substituteInvariants t f) (fun f ↦ by simp) (fun s t f ↦ by simp)
      (fun n f ↦ Θ.toAlgHom n f) (fun ζ f γ ↦ by simp) (fun f γ ↦ by simp) t f γ
  obtain _ | n := n
  · -- Without letters, add one letter with the value `1`.
    have e (δ : Fin 0 → Γ) : δ = γ := Subsingleton.elim _ _
    have h := pos (FreeGroup.lift (FreeGroup.of ∘ Fin.castSucc) ∘ t) f fun _ ↦ 1
    rw [← substituteInvariants_substituteInvariants, substituteInvariants_of_comp,
      toAlgHom_reindexInvariants, FreeGroup.lift_comp_lift_comp] at h
    rwa [e ((fun _ ↦ 1) ∘ Fin.castSucc),
      e (FreeGroup.lift (fun _ ↦ 1) ∘ FreeGroup.of ∘ Fin.castSucc)] at h
  · exact pos t f γ

end Substitution

section TrivialAction

/-! ### Semidirect products for the trivial action -/

variable {N Q : Type*} [Group N] [Group Q]

/-- For the trivial action, conjugation by `N` does not change the component in `Q`. -/
private theorem conj_inl_mk (g n : N) (s : Q) :
    MulAut.conj (SemidirectProduct.inl g) (⟨n, s⟩ : N ⋊[(1 : Q →* MulAut N)] Q) =
      ⟨g * n * g⁻¹, s⟩ := by
  ext <;> simp

/-- For the trivial action, words are evaluated in each component. -/
private theorem lift_mk {ι : Type*} (x : ι → N) (s : ι → Q) (w : FreeGroup ι) :
    FreeGroup.lift (fun i ↦ (⟨x i, s i⟩ : N ⋊[(1 : Q →* MulAut N)] Q)) w =
      ⟨FreeGroup.lift x w, FreeGroup.lift s w⟩ := by
  let e : N ⋊[(1 : Q →* MulAut N)] Q ≃* N × Q := SemidirectProduct.mulEquivProd
  exact SemidirectProduct.ext
    (FreeGroup.hom_map_lift ((MonoidHom.fst N Q).comp e.toMonoidHom) _ w)
    (FreeGroup.hom_map_lift ((MonoidHom.snd N Q).comp e.toMonoidHom) _ w)

end TrivialAction

section Comparison

/-! ### The two forms of invariant functions -/

variable (O : Type u) (C : Type v) [CommRing O] [CommRing C] [HopfAlgebra O C]
  (Q : Type w) [Group Q]

/-- The algebra of the functions on `n`-tuples of points of `H × Q` that are natural in the
coefficient algebra and invariant under simultaneous conjugation by points of `H`. This is
`InvariantWordAlgebra.invariants` for the functor of points of `H` with the trivial action. -/
abbrev pointInvariants (n : ℕ) :=
  InvariantWordAlgebra.invariants
    (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _) (fun _ ↦ (1 : Q →* _))
    (fun _ _ _ _ _ ↦ by simp only [MonoidHom.one_apply, MulAut.one_apply]) n

variable {O C Q} {n : ℕ}

/-- A homomorphism of coefficient algebras acts on the component in `H`. -/
private theorem map_mk {R S : CommAlgCat.{max u v} O} (a : R ⟶ S) (x : WithConv (C →ₐ[O] R))
    (s : Q) :
    (InvariantWordAlgebra.points (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _)
      (fun _ ↦ (1 : Q →* _))
      (fun _ _ _ _ _ ↦ by simp only [MonoidHom.one_apply, MulAut.one_apply])).map a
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
        congrArg SemidirectProduct.left (conj_inl_mk g (x i).left (x i).right)).trans <|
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
    exact congrArg (F.val R) (funext fun i ↦ (conj_inl_mk g (x i) (s i)).symm)

/-- A natural function on tuples of points of `H × Q` gives an invariant function in the tensor
power of `C` for each tuple `s` in `Q`: its value at the universal tuple of points of `H` with the
components `s` in `Q`. -/
def ofPointInvariants (s : Fin n → Q) :
    pointInvariants O C Q n →ₐ[O] tupleInvariants O C (Fin n) where
  toFun F := ⟨_, apply_univTuple_mem F s⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The value of `ofPointInvariants s F` at a tuple `x` of points of `H` is the value of `F` at the
tuple `(x, s)` of points of `H × Q`. -/
@[simp]
theorem tupleEval_ofPointInvariants (s : Fin n → Q) (F : pointInvariants O C Q n)
    (R : CommAlgCat.{max u v} O) (x : Fin n → WithConv (C →ₐ[O] R)) :
    tupleEval x (ofPointInvariants s F).val =
      F.val R fun i ↦ SemidirectProduct.mk (x i) (s i) :=
  tupleEval_apply_univTuple F s R x

/-- The two comparison homomorphisms give the identity on `O[Hⁿ]^H`. -/
@[simp]
theorem ofPointInvariants_toPointInvariants (s : Fin n → Q) (f : tupleInvariants O C (Fin n)) :
    ofPointInvariants s (toPointInvariants f) = f :=
  tupleInvariants_ext <|
    tupleEval_ofPointInvariants s (toPointInvariants f) (.of O (⨂[O] _ : Fin n, C)) _

/-- The other composite of the comparison homomorphisms does not change the values at the tuples
with the components `s` in `Q`. -/
theorem toPointInvariants_ofPointInvariants_apply (s : Fin n → Q) (F : pointInvariants O C Q n)
    (R : CommAlgCat.{max u v} O) (x) (hx : ∀ i, (x i).right = s i) :
    (toPointInvariants (ofPointInvariants s F)).val R x = F.val R x :=
  (tupleEval_ofPointInvariants s F R fun i ↦ (x i).left).trans <|
    congrArg (F.val R) <| funext fun i ↦ SemidirectProduct.ext rfl (hx i).symm

variable (O C Q n) in
/-- **The two forms of invariant functions agree.** If `Q` is trivial, the invariant functions in
the tensor power of `C` are the natural invariant functions on tuples of points. -/
def pointInvariantsEquiv [Subsingleton Q] :
    tupleInvariants O C (Fin n) ≃ₐ[O] pointInvariants O C Q n :=
  AlgEquiv.ofAlgHom toPointInvariants (ofPointInvariants 1)
    (AlgHom.ext fun F ↦ Subtype.ext <| funext fun R ↦ funext fun x ↦
      toPointInvariants_ofPointInvariants_apply 1 F R x fun _ ↦ Subsingleton.elim _ _)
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
        (lift_mk (fun j ↦ (x j).left) (fun j ↦ (x j).right) (t i))).symm

/-- If `h` is the pullback of `f` along the words `t` on the tuples with the components `s` in `Q`,
then this holds for the functions in the tensor powers of `C`. -/
theorem substituteInvariants_ofPointInvariants {m : ℕ} (s : Fin n → Q)
    (t : Fin m → FreeGroup (Fin n)) (f : pointInvariants O C Q m) (h : pointInvariants O C Q n)
    (pull : ∀ R x, (∀ i, (x i).right = s i) → f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    substituteInvariants t (ofPointInvariants (FreeGroup.lift s ∘ t) f) = ofPointInvariants s h :=
  tupleInvariants_ext <| by
    let R : CommAlgCat.{max u v} O := .of O (⨂[O] _ : Fin n, C)
    rw [tupleEval_substituteInvariants]
    refine (tupleEval_ofPointInvariants _ f R _).trans <| Eq.trans ?_ <|
      (pull R (fun i ↦ SemidirectProduct.mk (univTuple O C (Fin n) i) (s i)) fun _ ↦ rfl).trans
        (tupleEval_ofPointInvariants s h R _).symm
    exact congrArg (f.val R) (funext fun i ↦ (lift_mk (univTuple O C (Fin n)) s (t i)).symm)

end Comparison

namespace Pseudocharacter

/-! ### The representing bijection -/

variable (O : Type u) (C : Type v) [CommRing O] [CommRing C] [HopfAlgebra O C]
  {Γ Γ' : Type*} {Q : Type w} [Group Γ] [Group Γ'] [Group Q]

/-- The invariant word algebra of `q : Γ →* Q` for the functor of points of `H` with the trivial
action of `Q`. It represents the `H`-pseudocharacters of `Γ` (`wordAlgebraHomEquiv`). -/
abbrev WordAlgebra (q : Γ →* Q) :=
  InvariantWordAlgebra (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _)
    (fun _ ↦ (1 : Q →* _))
    (fun _ _ _ _ _ ↦ by simp only [MonoidHom.one_apply, MulAut.one_apply]) q

/-- The universal pseudocharacter of `Γ`. Its value at an invariant function and a tuple in `Γ` is
the class of this function at this tuple. -/
def universal (q : Γ →* Q) : Pseudocharacter O C Γ (WordAlgebra O C q) where
  toAlgHom _ := AlgHom.pi fun γ ↦ (InvariantWordAlgebra.ι _ _ _ q γ).comp toPointInvariants
  toAlgHom_reindexInvariants ζ f γ := by
    simp only [AlgHom.pi_apply, AlgHom.comp_apply]
    rw [← substituteInvariants_of_comp, toPointInvariants_substituteInvariants,
      InvariantWordAlgebra.substitute_of_comp, InvariantWordAlgebra.ι_reindex]
  toAlgHom_mergeInvariants f γ := by
    simp only [AlgHom.pi_apply, AlgHom.comp_apply]
    rw [← substituteInvariants_mulLast, toPointInvariants_substituteInvariants,
      InvariantWordAlgebra.ι_substitute, FreeGroup.lift_comp_mulLast]

variable {O C} {n : ℕ}

/-- The value of the universal pseudocharacter is the class of the invariant function. -/
theorem universal_apply (q : Γ →* Q) (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (universal O C q).toAlgHom n f γ =
      InvariantWordAlgebra.ι _ _ _ q γ (toPointInvariants f) :=
  (rfl)

/-- The class of a natural function `F` at `γ` is the value of the universal pseudocharacter at the
function in the tensor power that `F` gives on the component of `q ∘ γ`. -/
@[simp]
theorem universal_ofPointInvariants (q : Γ →* Q) (F : pointInvariants O C Q n) (γ : Fin n → Γ) :
    (universal O C q).toAlgHom n (ofPointInvariants (q ∘ γ) F) γ =
      InvariantWordAlgebra.ι _ _ _ q γ F :=
  InvariantWordAlgebra.ι_comp_eq γ id _ _ fun R x hx ↦
    toPointInvariants_ofPointInvariants_apply (q ∘ γ) F R x hx

/-- Each element of the word algebra is a value of the universal pseudocharacter. -/
theorem exists_universal_eq {q : Γ →* Q} (b : WordAlgebra O C q) :
    ∃ (n : ℕ) (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ),
      (universal O C q).toAlgHom n f γ = b := by
  obtain ⟨n, γ, F, rfl⟩ := InvariantWordAlgebra.exists_ι_eq b
  exact ⟨n, _, γ, universal_ofPointInvariants q F γ⟩

/-- The values of the universal pseudocharacter generate the word algebra. -/
theorem adjoin_universal (q : Γ →* Q) :
    Algebra.adjoin O {b | ∃ (n : ℕ) (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ),
      (universal O C q).toAlgHom n f γ = b} = ⊤ :=
  Algebra.eq_top_iff.mpr fun b ↦ Algebra.subset_adjoin (exists_universal_eq b)

section CommSemiring

variable {A B : Type*} [CommSemiring A] [Algebra O A] [CommSemiring B] [Algebra O B]

/-- The family of homomorphisms on natural functions that a pseudocharacter gives. -/
private def family (q : Γ →* Q) (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ) :
    pointInvariants O C Q n →ₐ[O] A :=
  (Pi.evalAlgHom O (fun _ : Fin n → Γ ↦ A) γ).comp
    ((Θ.toAlgHom n).comp (ofPointInvariants (q ∘ γ)))

private theorem family_apply (q : Γ →* Q) (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ)
    (F : pointInvariants O C Q n) :
    family q Θ γ F = Θ.toAlgHom n (ofPointInvariants (q ∘ γ) F) γ := by
  simp only [family, AlgHom.comp_apply, Pi.evalAlgHom_apply]

/-- The family of a pseudocharacter satisfies the word relations. -/
private theorem family_freeGroupLift_comp (q : Γ →* Q) (Θ : Pseudocharacter O C Γ A) {m n : ℕ}
    (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n)) (f : pointInvariants O C Q m)
    (h : pointInvariants O C Q n)
    (pull : ∀ R x, (∀ i, (x i).right = q (γ i)) → f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    family q Θ (FreeGroup.lift γ ∘ t) f = family q Θ γ h := by
  have e : q ∘ (FreeGroup.lift γ ∘ t) = FreeGroup.lift (q ∘ γ) ∘ t :=
    funext fun i ↦ FreeGroup.hom_map_lift q γ (t i)
  rw [family_apply, family_apply, ← substituteInvariants_ofPointInvariants (q ∘ γ) t f h pull,
    toAlgHom_substituteInvariants, e]

/-- The homomorphism from the word algebra that a pseudocharacter induces. -/
private def desc (q : Γ →* Q) (Θ : Pseudocharacter O C Γ A) : WordAlgebra O C q →ₐ[O] A :=
  InvariantWordAlgebra.lift q (family q Θ) (family_freeGroupLift_comp q Θ)

private theorem desc_ι (q : Γ →* Q) (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ)
    (F : pointInvariants O C Q n) :
    desc q Θ (InvariantWordAlgebra.ι _ _ _ q γ F) =
      Θ.toAlgHom n (ofPointInvariants (q ∘ γ) F) γ :=
  (InvariantWordAlgebra.lift_ι (family q Θ) (family_freeGroupLift_comp q Θ) γ F).trans
    (family_apply q Θ γ F)

/-- **The word algebra represents pseudocharacters.** For each commutative `O`-algebra `A`, the
`O`-algebra homomorphisms from the invariant word algebra of `Γ` to `A` are in bijection with the
`H`-pseudocharacters of `Γ` with values in `A`. A homomorphism `ψ` gives the image of the universal
pseudocharacter under `ψ`. -/
def wordAlgebraHomEquiv (q : Γ →* Q) :
    (WordAlgebra O C q →ₐ[O] A) ≃ Pseudocharacter O C Γ A where
  toFun ψ := (universal O C q).map ψ
  invFun := desc q
  left_inv ψ := InvariantWordAlgebra.hom_ext fun γ F ↦ by
    rw [desc_ι, map_apply, universal_ofPointInvariants]
  right_inv Θ := ext_apply fun _ f γ ↦ by
    rw [map_apply, universal_apply, desc_ι, ofPointInvariants_toPointInvariants]

/-- The pseudocharacter of a homomorphism `ψ` is the image of the universal one under `ψ`. -/
theorem wordAlgebraHomEquiv_apply (q : Γ →* Q) (ψ : WordAlgebra O C q →ₐ[O] A) :
    wordAlgebraHomEquiv q ψ = (universal O C q).map ψ :=
  (rfl)

/-- The value of the pseudocharacter of `ψ` is the value of `ψ` at the universal evaluation. -/
@[simp]
theorem wordAlgebraHomEquiv_toAlgHom_apply (q : Γ →* Q) (ψ : WordAlgebra O C q →ₐ[O] A)
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (wordAlgebraHomEquiv q ψ).toAlgHom n f γ = ψ ((universal O C q).toAlgHom n f γ) := by
  rw [wordAlgebraHomEquiv_apply, map_apply]

/-- The homomorphism of `Θ` sends the universal evaluations to the values of `Θ`. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_universal (q : Γ →* Q) (Θ : Pseudocharacter O C Γ A)
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (wordAlgebraHomEquiv q).symm Θ ((universal O C q).toAlgHom n f γ) = Θ.toAlgHom n f γ := by
  rw [← wordAlgebraHomEquiv_toAlgHom_apply, Equiv.apply_symm_apply]

/-- The identity of the word algebra corresponds to the universal pseudocharacter. -/
@[simp]
theorem wordAlgebraHomEquiv_id (q : Γ →* Q) :
    wordAlgebraHomEquiv q (AlgHom.id O (WordAlgebra O C q)) = universal O C q := by
  rw [wordAlgebraHomEquiv_apply, map_id]

/-- The representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem wordAlgebraHomEquiv_comp (q : Γ →* Q) (φ : A →ₐ[O] B) (ψ : WordAlgebra O C q →ₐ[O] A) :
    wordAlgebraHomEquiv q (φ.comp ψ) = (wordAlgebraHomEquiv q ψ).map φ := by
  rw [wordAlgebraHomEquiv_apply, wordAlgebraHomEquiv_apply, map_map]

/-- The inverse of the representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_map (q : Γ →* Q) (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) :
    (wordAlgebraHomEquiv q).symm (Θ.map φ) = φ.comp ((wordAlgebraHomEquiv q).symm Θ) := by
  rw [Equiv.symm_apply_eq, wordAlgebraHomEquiv_comp, Equiv.apply_symm_apply]

/-- The homomorphism of word algebras that `g : Γ →* Γ'` induces corresponds to the restriction of
the universal pseudocharacter of `Γ'` along `g`. -/
@[simp]
theorem wordAlgebraHomEquiv_map {q : Γ →* Q} {q' : Γ' →* Q} (g : Γ →* Γ') (hg : q'.comp g = q) :
    wordAlgebraHomEquiv q (InvariantWordAlgebra.map _ _ _ g hg) = (universal O C q').comap g :=
  ext_apply fun _ f γ ↦ by
    rw [comap_apply, wordAlgebraHomEquiv_toAlgHom_apply, universal_apply, universal_apply,
      InvariantWordAlgebra.map_ι]

/-- The representing bijection is natural in the group: the composite with the homomorphism of word
algebras that `g : Γ →* Γ'` induces corresponds to the restriction of pseudocharacters along `g`. -/
theorem wordAlgebraHomEquiv_comp_map {q : Γ →* Q} {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) (ψ : WordAlgebra O C q' →ₐ[O] A) :
    wordAlgebraHomEquiv q (ψ.comp (InvariantWordAlgebra.map _ _ _ g hg)) =
      (wordAlgebraHomEquiv q' ψ).comap g := by
  rw [wordAlgebraHomEquiv_comp, wordAlgebraHomEquiv_map, map_comap, wordAlgebraHomEquiv_apply]

end CommSemiring

end Pseudocharacter

end TauCeti.HopfAlgebra
