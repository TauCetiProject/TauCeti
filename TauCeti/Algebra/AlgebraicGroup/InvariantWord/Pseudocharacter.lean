/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Pseudocharacter.Substitution
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
import TauCeti.GroupTheory.SemidirectProduct.Coordinates

/-!
# The invariant word algebra represents pseudocharacters

Let `C` be a commutative Hopf algebra over a commutative ring `O`. It represents an affine group
`H`. Let `Γ` be a group. This file proves that the invariant word algebra of `Γ` for the group
functor of `H` is the representing ring of the `H`-pseudocharacters of `Γ`: for each commutative
`O`-algebra `A`, the `O`-algebra homomorphisms from the word algebra to `A` are in bijection with
the pseudocharacters with values in `A`, naturally in `A` and in `Γ`.

The invariant word algebra is defined for a homomorphism `q : Γ →* Q` and an action of `Q` on `H`.
Here `Q` is the trivial group, so that the word algebra depends on `Γ` only.

There are two forms of the invariant functions on `Hⁿ`. The algebra `tupleInvariants O C (Fin n)` is
a subalgebra of the tensor power of `C`. The algebra `pointInvariants O C Q n` consists of the
functions on the `n`-tuples of points of `H × Q` that are natural in the coefficient algebra. A
natural function is determined by its value at the universal tuple of points. This compares the two
forms on each component of `(H × Q)ⁿ`, and gives an isomorphism if `Q` is trivial.

A pseudocharacter is compatible with each substitution of words
(`TauCeti.HopfAlgebra.Pseudocharacter.toAlgHom_substituteInvariants`), and these are the relations
of the word algebra.

## Main definitions

* `TauCeti.HopfAlgebra.toPointInvariants`, `TauCeti.HopfAlgebra.ofPointInvariants`: the two
  comparison homomorphisms between the two forms of invariant functions.
* `TauCeti.HopfAlgebra.pointInvariantsEquiv`: the two forms agree if `Q` is trivial.
* `TauCeti.HopfAlgebra.Pseudocharacter.WordAlgebra`: the invariant word algebra of `Γ` for the
  trivial group `Q`.
* `TauCeti.HopfAlgebra.Pseudocharacter.universal`: the universal pseudocharacter.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv`: the representing bijection.

## Main results

* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_comp`,
  `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_symm_map`: naturality in the coefficient
  algebra.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_comp_map`,
  `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_symm_comap`: naturality in the group.
* `TauCeti.HopfAlgebra.Pseudocharacter.exists_universal_eq`,
  `TauCeti.HopfAlgebra.Pseudocharacter.adjoin_universal`: each element of the word algebra is a
  value of the universal pseudocharacter, so these values generate the algebra.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Theorem 3.20.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
-/

public section

noncomputable section

open CategoryTheory PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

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
    (fun _ _ _ _ _ ↦ by simp only [one_apply, MulAut.one_apply]) n

variable {O C Q} {n : ℕ}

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
          (SemidirectProduct.conj_inl_mk g (x i).left (x i).right)).trans <|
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
    exact congrArg (F.val R) (funext fun i ↦ (SemidirectProduct.conj_inl_mk g (x i) (s i)).symm)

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

end Comparison

namespace Pseudocharacter

/-! ### The representing bijection -/

variable (O : Type u) (C : Type v) [CommRing O] [CommRing C] [HopfAlgebra O C]
  (Γ : Type*) {Γ' : Type*} [Group Γ] [Group Γ']

/-- The invariant word algebra of `Γ` for the functor of points of `H`, where `Q` is the trivial
group. It represents the `H`-pseudocharacters of `Γ` (`wordAlgebraHomEquiv`). -/
abbrev WordAlgebra :=
  InvariantWordAlgebra (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _)
    (fun _ ↦ (1 : Unit →* _))
    (fun _ _ _ _ _ ↦ by simp only [one_apply, MulAut.one_apply]) (1 : Γ →* Unit)

/-- The universal pseudocharacter of `Γ`. Its value at an invariant function and a tuple in `Γ` is
the class of this function at this tuple. -/
def universal : Pseudocharacter O C Γ (WordAlgebra O C Γ) where
  toAlgHom _ := AlgHom.pi fun γ ↦ (InvariantWordAlgebra.ι _ _ _ 1 γ).comp toPointInvariants
  toAlgHom_reindexInvariants ζ f γ := by
    simp only [AlgHom.pi_apply, AlgHom.comp_apply]
    rw [toPointInvariants_reindexInvariants, InvariantWordAlgebra.ι_reindex]
  toAlgHom_mergeInvariants f γ := by
    simp only [AlgHom.pi_apply, AlgHom.comp_apply]
    rw [toPointInvariants_mergeInvariants, InvariantWordAlgebra.ι_substitute,
      FreeGroup.lift_comp_mulLast]

variable {O C Γ} {n : ℕ}

/-- The value of the universal pseudocharacter is the class of the invariant function. -/
theorem universal_apply (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (universal O C Γ).toAlgHom n f γ =
      InvariantWordAlgebra.ι _ _ _ 1 γ (toPointInvariants f) :=
  (rfl)

/-- The homomorphism of word algebras that `g : Γ →* Γ'` induces sends the value of the universal
pseudocharacter at `γ` to the value at `g ∘ γ`. -/
@[simp]
theorem map_universal (g : Γ →* Γ') (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    InvariantWordAlgebra.map _ _ _ g (MonoidHom.one_comp g) ((universal O C Γ).toAlgHom n f γ) =
      (universal O C Γ').toAlgHom n f (g ∘ γ) := by
  rw [universal_apply, universal_apply, InvariantWordAlgebra.map_ι]

/-- The class of a natural function `F` at `γ` is the value of the universal pseudocharacter at the
function in the tensor power that `F` gives. -/
@[simp]
theorem universal_ofPointInvariants (s : Fin n → Unit) (F : pointInvariants O C Unit n)
    (γ : Fin n → Γ) :
    (universal O C Γ).toAlgHom n (ofPointInvariants s F) γ =
      InvariantWordAlgebra.ι _ _ _ 1 γ F := by
  rw [universal_apply, toPointInvariants_ofPointInvariants]

/-- Each element of the word algebra is a value of the universal pseudocharacter. -/
theorem exists_universal_eq (b : WordAlgebra O C Γ) :
    ∃ (n : ℕ) (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ),
      (universal O C Γ).toAlgHom n f γ = b := by
  obtain ⟨n, γ, F, rfl⟩ := InvariantWordAlgebra.exists_ι_eq b
  exact ⟨n, _, γ, universal_ofPointInvariants 1 F γ⟩

/-- The values of the universal pseudocharacter generate the word algebra. -/
theorem adjoin_universal :
    Algebra.adjoin O {b | ∃ (n : ℕ) (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ),
      (universal O C Γ).toAlgHom n f γ = b} = ⊤ :=
  Algebra.eq_top_iff.mpr fun b ↦ Algebra.subset_adjoin (exists_universal_eq b)

section CommSemiring

variable {A B : Type*} [CommSemiring A] [Algebra O A] [CommSemiring B] [Algebra O B]

/-- The family of homomorphisms on natural functions that a pseudocharacter gives. -/
private def family (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ) :
    pointInvariants O C Unit n →ₐ[O] A :=
  (Pi.evalAlgHom O (fun _ : Fin n → Γ ↦ A) γ).comp ((Θ.toAlgHom n).comp (ofPointInvariants 1))

private theorem family_apply (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ)
    (F : pointInvariants O C Unit n) :
    family Θ γ F = Θ.toAlgHom n (ofPointInvariants 1 F) γ := by
  simp only [family, AlgHom.comp_apply, Pi.evalAlgHom_apply]

/-- The family of a pseudocharacter satisfies the word relations. -/
private theorem family_freeGroupLift_comp (Θ : Pseudocharacter O C Γ A) {m n : ℕ}
    (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n)) (f : pointInvariants O C Unit m)
    (h : pointInvariants O C Unit n)
    (pull : ∀ R x, (∀ i, (x i).right = (1 : Γ →* Unit) (γ i)) →
      f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    family Θ (FreeGroup.lift γ ∘ t) f = family Θ γ h := by
  have e : FreeGroup.lift (1 : Fin n → Unit) ∘ t = 1 := Subsingleton.elim _ _
  rw [family_apply, family_apply, ← substituteInvariants_ofPointInvariants 1 t f h pull,
    toAlgHom_substituteInvariants, e]

/-- The homomorphism from the word algebra that a pseudocharacter induces. -/
private def desc (Θ : Pseudocharacter O C Γ A) : WordAlgebra O C Γ →ₐ[O] A :=
  InvariantWordAlgebra.lift 1 (family Θ) (family_freeGroupLift_comp Θ)

private theorem desc_ι (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ)
    (F : pointInvariants O C Unit n) :
    desc Θ (InvariantWordAlgebra.ι _ _ _ 1 γ F) = Θ.toAlgHom n (ofPointInvariants 1 F) γ :=
  (InvariantWordAlgebra.lift_ι (family Θ) (family_freeGroupLift_comp Θ) γ F).trans
    (family_apply Θ γ F)

/-- **The word algebra represents pseudocharacters.** For each commutative `O`-algebra `A`, the
`O`-algebra homomorphisms from the invariant word algebra of `Γ` to `A` are in bijection with the
`H`-pseudocharacters of `Γ` with values in `A`. A homomorphism `ψ` gives the image of the universal
pseudocharacter under `ψ`. -/
def wordAlgebraHomEquiv : (WordAlgebra O C Γ →ₐ[O] A) ≃ Pseudocharacter O C Γ A where
  toFun ψ := (universal O C Γ).map ψ
  invFun := desc
  left_inv ψ := InvariantWordAlgebra.hom_ext fun γ F ↦ by
    rw [desc_ι, map_apply, universal_ofPointInvariants]
  right_inv Θ := ext_apply fun _ f γ ↦ by
    rw [map_apply, universal_apply, desc_ι, ofPointInvariants_toPointInvariants]

/-- The pseudocharacter of a homomorphism `ψ` is the image of the universal one under `ψ`. -/
theorem wordAlgebraHomEquiv_apply (ψ : WordAlgebra O C Γ →ₐ[O] A) :
    wordAlgebraHomEquiv ψ = (universal O C Γ).map ψ :=
  (rfl)

/-- The value of the pseudocharacter of `ψ` is the value of `ψ` at the universal evaluation. -/
@[simp]
theorem wordAlgebraHomEquiv_toAlgHom_apply (ψ : WordAlgebra O C Γ →ₐ[O] A)
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (wordAlgebraHomEquiv ψ).toAlgHom n f γ = ψ ((universal O C Γ).toAlgHom n f γ) := by
  rw [wordAlgebraHomEquiv_apply, map_apply]

/-- The homomorphism of `Θ` sends the universal evaluations to the values of `Θ`. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_universal (Θ : Pseudocharacter O C Γ A)
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    wordAlgebraHomEquiv.symm Θ ((universal O C Γ).toAlgHom n f γ) = Θ.toAlgHom n f γ := by
  rw [← wordAlgebraHomEquiv_toAlgHom_apply, Equiv.apply_symm_apply]

/-- The homomorphism of `Θ` sends the class of a natural function `F` at `γ` to the value of `Θ` at
the function in the tensor power that `F` gives. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_ι (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ)
    (F : pointInvariants O C Unit n) :
    wordAlgebraHomEquiv.symm Θ (InvariantWordAlgebra.ι _ _ _ 1 γ F) =
      Θ.toAlgHom n (ofPointInvariants 1 F) γ :=
  desc_ι Θ γ F

/-- The identity of the word algebra corresponds to the universal pseudocharacter. -/
@[simp]
theorem wordAlgebraHomEquiv_id :
    wordAlgebraHomEquiv (AlgHom.id O (WordAlgebra O C Γ)) = universal O C Γ := by
  rw [wordAlgebraHomEquiv_apply, map_id]

/-- The representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem wordAlgebraHomEquiv_comp (φ : A →ₐ[O] B) (ψ : WordAlgebra O C Γ →ₐ[O] A) :
    wordAlgebraHomEquiv (φ.comp ψ) = (wordAlgebraHomEquiv ψ).map φ := by
  rw [wordAlgebraHomEquiv_apply, wordAlgebraHomEquiv_apply, map_map]

/-- The inverse of the representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_map (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) :
    wordAlgebraHomEquiv.symm (Θ.map φ) = φ.comp (wordAlgebraHomEquiv.symm Θ) := by
  rw [Equiv.symm_apply_eq, wordAlgebraHomEquiv_comp, Equiv.apply_symm_apply]

/-- The homomorphism of word algebras that `g : Γ →* Γ'` induces corresponds to the restriction of
the universal pseudocharacter of `Γ'` along `g`. -/
@[simp]
theorem wordAlgebraHomEquiv_map (g : Γ →* Γ') :
    wordAlgebraHomEquiv (InvariantWordAlgebra.map _ _ _ g (MonoidHom.one_comp g)) =
      (universal O C Γ').comap g :=
  ext_apply fun _ f γ ↦ by
    rw [comap_apply, wordAlgebraHomEquiv_toAlgHom_apply, map_universal]

/-- The representing bijection is natural in the group: the composite with the homomorphism of word
algebras that `g : Γ →* Γ'` induces corresponds to the restriction of pseudocharacters along `g`. -/
theorem wordAlgebraHomEquiv_comp_map (g : Γ →* Γ') (ψ : WordAlgebra O C Γ' →ₐ[O] A) :
    wordAlgebraHomEquiv (ψ.comp (InvariantWordAlgebra.map _ _ _ g (MonoidHom.one_comp g))) =
      (wordAlgebraHomEquiv ψ).comap g := by
  rw [wordAlgebraHomEquiv_comp, wordAlgebraHomEquiv_map, map_comap, wordAlgebraHomEquiv_apply]

/-- The inverse of the representing bijection is natural in the group. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_comap (g : Γ →* Γ') (Θ : Pseudocharacter O C Γ' A) :
    wordAlgebraHomEquiv.symm (Θ.comap g) =
      (wordAlgebraHomEquiv.symm Θ).comp
        (InvariantWordAlgebra.map _ _ _ g (MonoidHom.one_comp g)) := by
  rw [Equiv.symm_apply_eq, wordAlgebraHomEquiv_comp_map, Equiv.apply_symm_apply]

end CommSemiring

end Pseudocharacter

end TauCeti.HopfAlgebra
