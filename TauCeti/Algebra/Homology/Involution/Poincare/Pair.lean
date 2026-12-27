/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.Basic
public import TauCeti.Algebra.Homology.Involution.RelativeDuality
public import TauCeti.CategoryTheory.Preadditive.Comma
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Homology.ShortComplex.Splitting

/-!
# Symmetric Poincaré pairs

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. An `(n + 1)`-dimensional **symmetric Poincaré pair**
(`TauCeti.ModuleWithInvolution.SymmetricPoincarePair`) is a chain map `f : C ⟶ C'` of complexes of
finitely generated projective modules, with `C` in degrees `0, …, n` and `C'` in degrees
`0, …, n + 1`, together with a relative symmetric structure `η` on `f` satisfying two conditions:

* its boundary is a Poincaré structure on `C`, so that `C` is a symmetric Poincaré complex of
  dimension `n`, the *boundary* of the pair;
* its duality class (`TauCeti.ModuleWithInvolution.relativeDualityClass`) is nonsingular, so that it
  gives a homotopy equivalence `cone(DC' ⟶ DC) ⟶ DDC'[-n]`. This is the **relative Poincaré
  condition** (`TauCeti.ModuleWithInvolution.IsRelativePoincare`).

As for symmetric Poincaré complexes, the symmetric structures are pairings on `DC` with values in
`DDC`, so no hypothesis on the coefficient module is needed. If the bidual maps `C ⟶ DDC` and
`C' ⟶ DDC'` are isomorphisms, these are the structures on `C` itself and the pairs are those of
Ranicki.

Pairs have negatives and orthogonal sums, compatible with those of their boundaries. If a homotopy
equivalence `e : C ⟶ C'` carries the symmetric structure of a Poincaré complex `(C, q)` to that of
`(C', q')`, then `(C, q) ⊕ (C', -q')` is the boundary of a pair on `(e, 𝟙) : C ⊞ C' ⟶ C'`
(`TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg`): the
two complexes are cobordant.

For the last statement the relative Poincaré condition is reduced to a condition on the boundary.
If `Df : DC' ⟶ DC` is the inclusion of a direct summand with complement `Q`, the mapping cone of
`Df` is homotopy equivalent to `Q`, and the condition says that the boundary pairing restricts to a
nonsingular pairing of `Q` with `DC'`
(`TauCeti.ModuleWithInvolution.isRelativePoincare_iff_of_splitting`).

## Main definitions

* `TauCeti.ModuleWithInvolution.IsRelativePoincare`: the relative Poincaré condition.
* `TauCeti.ModuleWithInvolution.relativeOrthogonalSum`: the orthogonal sum of relative symmetric
  structures.
* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair`: symmetric Poincaré pairs, with their zero
  object, negatives and orthogonal sums.

## Main results

* `TauCeti.ModuleWithInvolution.isRelativePoincare_iff_of_splitting`: the relative Poincaré
  condition for the inclusion of a direct summand.
* `TauCeti.ModuleWithInvolution.isRelativePoincare_relativeOrthogonalSum_iff`: an orthogonal sum
  satisfies the relative Poincaré condition if and only if both summands do.
* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg`:
  symmetric Poincaré complexes related by a homotopy equivalence that carries one symmetric
  structure to the other are cobordant.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §3, pp. 133–139.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19 and Remark 1.2.21.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {K K' : ChainComplex (ModuleCat.{v} R) ℤ} {m n : ℤ}

/-! ### The relative Poincaré condition -/

/-- The **relative Poincaré condition** for a relative symmetric structure `η` on `g : K' ⟶ K`: its
duality class is nonsingular, that is, it gives a homotopy equivalence from the mapping cone of `g`
to `DK'⟦-n⟧`. For `g = Df` this is the second condition for a relative symmetric structure on `f` to
be a Poincaré pair; the first is that its boundary is Poincaré. -/
def IsRelativePoincare (g : K' ⟶ K) (hmn : (down ℤ).Rel m n)
    (η : (J.relativeSymmetricPairingComplex g).homology m) : Prop :=
  IsNonsingularPairing (J.relativeDualityClass g hmn η)

/-- The relative Poincaré condition in terms of the duality class. -/
theorem isRelativePoincare_iff (g : K' ⟶ K) (hmn : (down ℤ).Rel m n)
    (η : (J.relativeSymmetricPairingComplex g).homology m) :
    IsRelativePoincare g hmn η ↔ IsNonsingularPairing (J.relativeDualityClass g hmn η) :=
  Iff.rfl

/-- A relative symmetric structure satisfies the relative Poincaré condition if and only if its
negative does. -/
@[simp]
theorem isRelativePoincare_neg_iff (g : K' ⟶ K) (hmn : (down ℤ).Rel m n)
    (η : (J.relativeSymmetricPairingComplex g).homology m) :
    IsRelativePoincare g hmn (-η) ↔ IsRelativePoincare g hmn η := by
  rw [isRelativePoincare_iff, map_neg, isNonsingularPairing_neg_iff, isRelativePoincare_iff]

/-- Every relative symmetric structure on a map of zero complexes satisfies the relative Poincaré
condition. -/
theorem isRelativePoincare_of_isZero (hK : IsZero K) (hK' : IsZero K') (g : K' ⟶ K)
    (hmn : (down ℤ).Rel m n) (η : (J.relativeSymmetricPairingComplex g).homology m) :
    IsRelativePoincare g hmn η := by
  refine isNonsingularPairing_of_isZero ?_ hK' _
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  exact (homotopyCofiber.isZero_X g i ((eval _ _ i).map_isZero hK)
    fun j _ ↦ (eval _ _ j).map_isZero hK').eq_of_src _ _

/-- **The relative Poincaré condition for a split inclusion.** Let `g : K' ⟶ K` be the inclusion of
a direct summand, with complement `Q`. A relative symmetric structure on `g` is Poincaré if and only
if the pairing underlying its boundary restricts to a nonsingular pairing of `Q` with `K'`. -/
theorem isRelativePoincare_iff_of_splitting {Q : ChainComplex (ModuleCat.{v} R) ℤ} {g : K' ⟶ K}
    {p : K ⟶ Q} {w : g ≫ p = 0} (σ : (ShortComplex.mk g p w).Splitting) (hmn : (down ℤ).Rel m n)
    (η : (J.relativeSymmetricPairingComplex g).homology m) :
    IsRelativePoincare g hmn η ↔ IsNonsingularPairing
      ((homologyMap (J.pairingComplexMap σ.s g) n).hom (J.symmetricPairingHomologyForget K n
        ((homotopyCofiber.homologyδ (J.symmetricPairingComplexMap g) (fun j ↦ ⟨j + 1, rfl⟩)
          m n hmn).hom η))) := by
  let e : HomotopyEquiv Q (homotopyCofiber g) :=
    (σ.homotopyCofiberHomotopyEquiv (fun j ↦ ⟨j + 1, rfl⟩)).symm
  have he : e.hom = σ.s ≫ homotopyCofiber.inr g :=
    σ.homotopyCofiberHomotopyEquiv_inv (fun j ↦ ⟨j + 1, rfl⟩)
  have h₁ : J.pairingComplexMap e.hom (𝟙 K') =
      J.pairingComplexMap (homotopyCofiber.inr g) (𝟙 _) ≫ J.pairingComplexMap σ.s (𝟙 _) := by
    rw [← pairingComplexMap_comp, he, Category.comp_id]
  have h₂ : J.pairingComplexMap σ.s g =
      J.pairingComplexMap (𝟙 K) g ≫ J.pairingComplexMap σ.s (𝟙 K') := by
    rw [← pairingComplexMap_comp, Category.comp_id, Category.id_comp]
  rw [isRelativePoincare_iff, ← isNonsingularPairing_homologyMap_iff e (.refl K'),
    HomotopyEquiv.refl_hom, h₁, h₂, homologyMap_comp, homologyMap_comp, AddCommGrpCat.comp_apply,
    AddCommGrpCat.comp_apply, homologyMap_inr_relativeDualityClass]

section Sum

variable {C₁ C₁' C₂ C₂' : ChainComplex (ModuleCat.{v} R) ℤ}

variable {f₁ : C₁ ⟶ C₁'} {f₂ : C₂ ⟶ C₂'}

/-- The **orthogonal sum** of relative symmetric structures on `f₁` and `f₂`, a relative symmetric
structure on `f₁ ⊞ f₂`. -/
def relativeOrthogonalSum
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    (J.relativeSymmetricPairingComplex (J.formDualComplexMap (biprod.map f₁ f₂))).homology m :=
  (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInl f₁ f₂)) m).hom η₁ +
    (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInr f₁ f₂)) m).hom η₂

/-- The orthogonal sum of `η₁` and `η₂` is the sum of their images under the maps of relative
complexes induced by the inclusions of `f₁` and `f₂` into `f₁ ⊞ f₂`. -/
theorem relativeOrthogonalSum_def
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    relativeOrthogonalSum η₁ η₂ =
      (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInl f₁ f₂)) m).hom η₁ +
        (homologyMap (J.relativeSymmetricPairingComplexMap (Arrow.biprodInr f₁ f₂)) m).hom η₂ :=
  (rfl)

/-- The boundary of an orthogonal sum is the orthogonal sum of the boundaries. -/
theorem homologyδ_relativeOrthogonalSum (hmn : (down ℤ).Rel m n)
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap
        (biprod.map f₁ f₂))) (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom (relativeOrthogonalSum η₁ η₂) =
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom
          ((homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap f₁))
            (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom η₁) +
        (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom
          ((homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap f₂))
            (fun j ↦ ⟨j + 1, rfl⟩) m n hmn).hom η₂) := by
  rw [relativeOrthogonalSum_def, map_add]
  -- The components on the sources of `Arrow.biprodInl` and `Arrow.biprodInr` are `biprod.inl` and
  -- `biprod.inr` by definition.
  exact congrArg₂ (· + ·)
    congr($(J.homologyMap_relativeSymmetricPairingComplexMap_comp_homologyδ
      (Arrow.biprodInl f₁ f₂) hmn).hom η₁)
    congr($(J.homologyMap_relativeSymmetricPairingComplexMap_comp_homologyδ
      (Arrow.biprodInr f₁ f₂) hmn).hom η₂)

/-- **Orthogonal sums.** The orthogonal sum of two relative symmetric structures satisfies the
relative Poincaré condition if and only if both do. -/
theorem isRelativePoincare_relativeOrthogonalSum_iff (hmn : (down ℤ).Rel m n)
    (η₁ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f₂)).homology m) :
    IsRelativePoincare (J.formDualComplexMap (biprod.map f₁ f₂)) hmn
        (relativeOrthogonalSum η₁ η₂) ↔
      IsRelativePoincare (J.formDualComplexMap f₁) hmn η₁ ∧
        IsRelativePoincare (J.formDualComplexMap f₂) hmn η₂ := by
  -- The mapping cone of `Df` and the dual of the target of `f` are contravariant additive functors.
  let F := J.formDualArrowFunctor ⋙ homotopyCofiber.arrowFunctor (down ℤ) (fun j ↦ ⟨j + 1, rfl⟩)
  let G := (Arrow.rightFunc (C := ChainComplex (ModuleCat.{v} R) ℤ)).op ⋙ J.formDualComplexFunctor
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have := preservesBinaryBiproducts_of_preservesBiproducts G
  have h := Arrow.isBilimitBiprodBicone f₁ f₂
  rw [isRelativePoincare_iff, isRelativePoincare_iff, isRelativePoincare_iff,
    relativeOrthogonalSum_def, map_add, relativeDualityClass_homologyMap,
    relativeDualityClass_homologyMap]
  have key := isNonsingularPairing_orthogonalSum_iff (isBinaryBilimitOfPreserves F h.op)
    (isBinaryBilimitOfPreserves G h.op) (J.relativeDualityClass (J.formDualComplexMap f₁) hmn η₁)
      (J.relativeDualityClass (J.formDualComplexMap f₂) hmn η₂)
  simp only [Functor.mapBinaryBicone_fst, Functor.mapBinaryBicone_snd, BinaryBicone.op_fst,
    BinaryBicone.op_snd, Arrow.biprodBicone_inl, Arrow.biprodBicone_inr] at key
  -- By definition, `F` and `G` send a morphism `α.op` to the map of mapping cones induced by
  -- `J.formDualArrowFunctor.map α.op` and to `J.formDualComplexMap α.right`.
  exact key

end Sum

/-! ### Symmetric Poincaré pairs -/

variable (J) in
/-- An **`(n + 1)`-dimensional symmetric Poincaré pair** with coefficients in `J`: a chain map
`f : C ⟶ C'` from the underlying complex of an `n`-dimensional symmetric Poincaré complex `(C, q)`,
the *boundary*, to a complex `C'` of finitely generated projective modules concentrated in degrees
`0, …, n + 1`, with a relative symmetric structure on `f` whose boundary is `q` and which satisfies
the relative Poincaré condition. -/
@[ext]
structure SymmetricPoincarePair (n : ℕ) where
  /-- The **boundary** `(C, q)` of the pair. -/
  boundary : J.SymmetricPoincareComplex n
  /-- The chain complex `C'`. -/
  complex : ChainComplex (ModuleCat.{v} R) ℤ
  /-- `C'` is concentrated in degrees `0, …, n + 1`. -/
  isZero_X (i : ℤ) (hi : i < 0 ∨ (n : ℤ) + 1 < i) : IsZero (complex.X i)
  /-- The terms of `C'` are finitely generated. -/
  finite (i : ℤ) : Module.Finite R (complex.X i)
  /-- The terms of `C'` are projective. -/
  projective (i : ℤ) : Module.Projective R (complex.X i)
  /-- The chain map `f : C ⟶ C'`. -/
  hom : boundary.complex ⟶ complex
  /-- The relative symmetric structure on `f`. -/
  form : (J.relativeSymmetricPairingComplex (J.formDualComplexMap hom)).homology ((n : ℤ) + 1)
  /-- The boundary of the relative symmetric structure is the symmetric structure of `C`. -/
  homologyδ_form : (homotopyCofiber.homologyδ
    (J.symmetricPairingComplexMap (J.formDualComplexMap hom)) (fun j ↦ ⟨j + 1, rfl⟩)
      ((n : ℤ) + 1) n rfl).hom form = boundary.form
  /-- The duality map `cone(DC' ⟶ DC) ⟶ DDC'⟦-n⟧` is a homotopy equivalence. -/
  isRelativePoincare : IsRelativePoincare (J.formDualComplexMap hom) rfl form

namespace SymmetricPoincarePair

attribute [instance] finite projective

variable {n : ℕ} (P Q : J.SymmetricPoincarePair n)

/-- The **zero** Poincaré pair, with zero boundary. -/
instance instZero : Zero (J.SymmetricPoincarePair n) where
  zero :=
    { boundary := 0
      complex := (0 : J.SymmetricPoincareComplex n).complex
      isZero_X i hi := SymmetricPoincareComplex.isZero_X 0 i (by omega)
      finite := SymmetricPoincareComplex.finite 0
      projective := SymmetricPoincareComplex.projective 0
      hom := 𝟙 _
      form := 0
      homologyδ_form := by simp
      isRelativePoincare := by
        exact isRelativePoincare_of_isZero (isZero_formDualComplex HomologicalComplex.isZero_zero)
          (isZero_formDualComplex HomologicalComplex.isZero_zero) _ _ _ }

/-- The boundary of the zero Poincaré pair is zero. -/
@[simp]
theorem zero_boundary : (0 : J.SymmetricPoincarePair n).boundary = 0 :=
  rfl

/-- The target of the zero Poincaré pair is the zero complex. -/
@[simp]
theorem zero_complex : (0 : J.SymmetricPoincarePair n).complex = HomologicalComplex.zero :=
  rfl

/-- The chain map of the zero Poincaré pair is the identity of the zero complex. -/
@[simp]
theorem zero_hom : (0 : J.SymmetricPoincarePair n).hom = 𝟙 HomologicalComplex.zero :=
  rfl

/-- The relative symmetric structure of the zero Poincaré pair is zero. -/
@[simp]
theorem zero_form : (0 : J.SymmetricPoincarePair n).form = 0 :=
  rfl

/-- The **negative** of a Poincaré pair, with the negative relative symmetric structure. -/
instance instNeg : Neg (J.SymmetricPoincarePair n) where
  neg P :=
    { P with
      boundary := -P.boundary
      form := -P.form
      homologyδ_form := by
        rw [map_neg, P.homologyδ_form, SymmetricPoincareComplex.neg_form]
      isRelativePoincare := by
        exact (isRelativePoincare_neg_iff _ _ _).2 P.isRelativePoincare }

/-- The boundary of the negative of a pair is the negative of its boundary. -/
@[simp]
theorem neg_boundary : (-P).boundary = -P.boundary :=
  rfl

/-- Negation does not change the target of a pair. -/
@[simp]
theorem neg_complex : (-P).complex = P.complex :=
  rfl

/-- Negation does not change the chain map of a pair. -/
@[simp]
theorem neg_hom : (-P).hom = P.hom :=
  rfl

/-- Negation negates the relative symmetric structure of a pair. -/
@[simp]
theorem neg_form : (-P).form = -P.form :=
  rfl

/-- Negating a Poincaré pair twice gives it back. -/
instance : InvolutiveNeg (J.SymmetricPoincarePair n) where
  neg_neg P := SymmetricPoincarePair.ext (neg_neg P.boundary) rfl HEq.rfl
    (heq_of_eq (neg_neg P.form))

/-- The **orthogonal sum** `f ⊞ f' : C₁ ⊞ C₂ ⟶ C₁' ⊞ C₂'` of two Poincaré pairs. -/
-- The body is exposed because the types of `hom` and `form` depend on `boundary` and `complex`.
@[expose] def orthogonalSum : J.SymmetricPoincarePair n where
  boundary := P.boundary.orthogonalSum Q.boundary
  complex := P.complex ⊞ Q.complex
  isZero_X i hi := by
    exact ((biprod_isZero_iff _ _).2 ⟨P.isZero_X i hi, Q.isZero_X i hi⟩).of_iso
      (biprodXIso P.complex Q.complex i)
  finite i := by
    exact .equiv (M := P.complex.X i × Q.complex.X i)
      (biprodXIso P.complex Q.complex i ≪≫ ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv
  projective i := by
    exact .of_equiv (M := P.complex.X i × Q.complex.X i)
      (biprodXIso P.complex Q.complex i ≪≫ ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv
  hom := biprod.map P.hom Q.hom
  form := relativeOrthogonalSum P.form Q.form
  homologyδ_form := by
    refine (homologyδ_relativeOrthogonalSum _ P.form Q.form).trans ?_
    rw [P.homologyδ_form, Q.homologyδ_form]
    exact (SymmetricPoincareComplex.orthogonalSum_form _ _).symm
  isRelativePoincare := by
    exact (isRelativePoincare_relativeOrthogonalSum_iff _ _ _).2
      ⟨P.isRelativePoincare, Q.isRelativePoincare⟩

/-- The boundary of an orthogonal sum is the orthogonal sum of the boundaries. -/
@[simp]
theorem orthogonalSum_boundary :
    (P.orthogonalSum Q).boundary = P.boundary.orthogonalSum Q.boundary :=
  rfl

/-- The target of an orthogonal sum is the biproduct of the targets. -/
@[simp]
theorem orthogonalSum_complex : (P.orthogonalSum Q).complex = (P.complex ⊞ Q.complex) :=
  rfl

/-- The chain map of an orthogonal sum is the biproduct of the two chain maps. -/
@[simp]
theorem orthogonalSum_hom : (P.orthogonalSum Q).hom = biprod.map P.hom Q.hom :=
  rfl

/-- The relative symmetric structure of an orthogonal sum is the orthogonal sum of the two relative
symmetric structures. -/
@[simp]
theorem orthogonalSum_form :
    (P.orthogonalSum Q).form = relativeOrthogonalSum P.form Q.form :=
  rfl

/-- If a homotopy equivalence `e : C ⟶ C'` carries the symmetric structure of `(C, q)` to the
negative of that of `(C', q')`, then `(C, q) ⊕ (C', q')` is the boundary of a Poincaré pair on
`(e, 𝟙) : C ⊞ C' ⟶ C'`. -/
private lemma exists_boundary_eq_orthogonalSum {X Y : J.SymmetricPoincareComplex n}
    (e : HomotopyEquiv X.complex Y.complex)
    (he : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) n).hom X.form =
      -Y.form) :
    ∃ P : J.SymmetricPoincarePair n, P.boundary = X.orthogonalSum Y := by
  let f : X.complex ⊞ Y.complex ⟶ Y.complex := biprod.desc e.hom (𝟙 _)
  let b := J.formDualComplexBicone (BinaryBiproduct.bicone X.complex Y.complex)
  have hf₁ : J.formDualComplexMap f ≫ J.formDualComplexMap biprod.inl =
      J.formDualComplexMap e.hom := by simp [f, ← formDualComplexMap_comp]
  have hf₂ : J.formDualComplexMap f ≫ J.formDualComplexMap biprod.inr = 𝟙 _ := by
    simp [f, ← formDualComplexMap_comp]
  obtain ⟨η, hη⟩ := (J.exists_homologyδ_eq_iff (J.formDualComplexMap f) (m := n + 1) rfl
    (X.orthogonalSum Y).form).2 <| by
      refine (X.homologyMap_orthogonalSum_form Y _).trans ?_
      rw [hf₁, hf₂, he, symmetricPairingComplexMap_id, homologyMap_id]
      exact neg_add_cancel Y.form
  refine ⟨⟨X.orthogonalSum Y, Y.complex, fun i hi ↦ Y.isZero_X i (by omega), Y.finite,
    Y.projective, f, η, hη, ?_⟩, rfl⟩
  -- The dual of `f` is the inclusion of a direct summand, with complement `DC`.
  have hs₁ : J.formDualComplexMap (biprod.fst : X.complex ⊞ Y.complex ⟶ _) ≫
      J.formDualComplexMap biprod.inl = 𝟙 _ := by simp [← formDualComplexMap_comp]
  have hs₂ : J.formDualComplexMap (biprod.fst : X.complex ⊞ Y.complex ⟶ _) ≫
      J.formDualComplexMap biprod.inr = 0 := by simp [← formDualComplexMap_comp]
  have : IsIso (J.formDualComplexMap f ≫ b.snd) := by
    rw [show J.formDualComplexMap f ≫ b.snd = 𝟙 _ by simpa [b] using hf₂]
    infer_instance
  refine (isRelativePoincare_iff_of_splitting (ShortComplex.Splitting.ofIsIsoCompSnd b
    (IsBilimit.binary_total (J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit _ _)))
      (J.formDualComplexMap f)) rfl η).2 ?_
  have h := X.homologyMap_symmetricPairingHomologyForget_orthogonalSum_form Y
    (J.formDualComplexMap biprod.fst) (J.formDualComplexMap f)
  rw [hs₁, hs₂, hf₁, pairingComplexMap_zero_left, homologyMap_zero, AddCommGrpCat.hom_zero,
    _root_.zero_apply, add_zero] at h
  simp only [ShortComplex.Splitting.ofIsIsoCompSnd_s, hη, b, formDualComplexBicone_inl,
    formDualComplexBicone_pt, BinaryBiproduct.bicone_fst]
  rw [h]
  simpa using (isNonsingularPairing_homologyMap_iff (.refl _) (e.formDualComplex J) _).2
    ((isPoincare_iff _).1 X.isPoincare)

/-- **Homotopy equivalences preserving the symmetric structures give cobordisms.** If a homotopy
equivalence `C ≃ C'` carries the symmetric structure of `(C, q)` to that of `(C', q')`, then
`(C, q) ⊕ (C', -q')` is the boundary of a Poincaré pair. -/
theorem exists_boundary_eq_orthogonalSum_neg {X Y : J.SymmetricPoincareComplex n}
    (e : HomotopyEquiv X.complex Y.complex)
    (he : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) n).hom X.form =
      Y.form) :
    ∃ P : J.SymmetricPoincarePair n, P.boundary = X.orthogonalSum (-Y) :=
  exists_boundary_eq_orthogonalSum (Y := -Y) e (he.trans (neg_neg Y.form).symm)

end SymmetricPoincarePair

end TauCeti.ModuleWithInvolution
