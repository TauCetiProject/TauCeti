/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.Pair
public import TauCeti.Algebra.Homology.Involution.Poincare.Quadratic.Basic
public import TauCeti.Algebra.Homology.Involution.Quadratic.Pair
import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Homology.AddCommGrpCat.HomotopyCofiber
import TauCeti.Algebra.Homology.DerivedCategory.KProjective

/-!
# Quadratic Poincaré pairs

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. An `(n + 1)`-dimensional **quadratic Poincaré pair**
(`TauCeti.ModuleWithInvolution.QuadraticPoincarePair`) is a chain map `f : C ⟶ C'` of complexes of
finitely generated projective modules, with `C` in degrees `0, …, n` and `C'` in degrees
`0, …, n + 1`, together with a relative quadratic structure on `f` such that

* its boundary makes `C` a quadratic Poincaré complex of dimension `n`, the *boundary* of the pair;
* its symmetrization satisfies the relative Poincaré condition
  (`TauCeti.ModuleWithInvolution.IsRelativeQuadraticPoincare`).

So the symmetrization of a quadratic Poincaré pair is a symmetric Poincaré pair
(`TauCeti.ModuleWithInvolution.QuadraticPoincarePair.symmetrize`), and its boundary is the
symmetrization of the boundary. As for quadratic Poincaré complexes, the quadratic structures are
pairings on `DC` with values in `DDC`; they are Ranicki's if the bidual maps of `C` and `C'` are
isomorphisms.

Pairs have negatives and orthogonal sums, compatible with those of their boundaries. If a
quasi-isomorphism `φ : C ⟶ C'` carries the quadratic structure of a Poincaré complex `(C, ψ)` to
that of `(C', ψ')`, then `(C, ψ) ⊕ (C', -ψ')` is the boundary of a Poincaré pair
(`TauCeti.ModuleWithInvolution.QuadraticPoincarePair.exists_boundary_eq_orthogonalSum_neg`): the
two complexes are cobordant.

## Main definitions

* `TauCeti.ModuleWithInvolution.IsRelativeQuadraticPoincare`: the relative Poincaré condition for a
  relative quadratic structure.
* `TauCeti.ModuleWithInvolution.QuadraticPoincarePair`: quadratic Poincaré pairs, with their zero
  object, negatives and orthogonal sums.
* `TauCeti.ModuleWithInvolution.QuadraticPoincarePair.symmetrize`: the symmetric Poincaré pair of a
  quadratic one.

## Main results

* `TauCeti.ModuleWithInvolution.isRelativeQuadraticPoincare_homologyMap_iff`: homotopy invariance of
  the relative Poincaré condition.
* `TauCeti.ModuleWithInvolution.isRelativeQuadraticPoincare_relativeQuadraticOrthogonalSum_iff`: an
  orthogonal sum satisfies the relative Poincaré condition if and only if both summands do.
* `TauCeti.ModuleWithInvolution.QuadraticPoincarePair.symmetrize_orthogonalSum`: symmetrization
  preserves orthogonal sums of pairs.
* `TauCeti.ModuleWithInvolution.QuadraticPoincarePair.exists_boundary_eq_orthogonalSum_neg`:
  quadratic Poincaré complexes related by a quasi-isomorphism that carries one quadratic structure
  to the other are cobordant.
* `TauCeti.ModuleWithInvolution.QuadraticPoincarePair.exists_boundary_eq_orthogonalSum_neg_self`:
  `X ⊕ (-X)` is a boundary.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §3, pp. 133–139.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.25.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M}

/-! ### The relative Poincaré condition -/

section Condition

variable {K K' : ChainComplex (ModuleCat.{v} R) ℤ} {m n : ℤ}

/-- The **relative Poincaré condition** for a relative quadratic structure `η` on `g : K' ⟶ K`: the
relative Poincaré condition for its symmetrization. For `g = Df` this is the second condition for a
relative quadratic structure on `f` to be a Poincaré pair; the first is that its boundary is
Poincaré. -/
def IsRelativeQuadraticPoincare (g : K' ⟶ K) (hmn : (down ℤ).Rel m n)
    (η : (J.relativeQuadraticPairingComplex g).homology m) : Prop :=
  IsRelativePoincare g hmn ((homologyMap (J.relativeSymmetrization g) m).hom η)

/-- The relative Poincaré condition in terms of the symmetrization. -/
theorem isRelativeQuadraticPoincare_iff (g : K' ⟶ K) (hmn : (down ℤ).Rel m n)
    (η : (J.relativeQuadraticPairingComplex g).homology m) :
    IsRelativeQuadraticPoincare g hmn η ↔
      IsRelativePoincare g hmn ((homologyMap (J.relativeSymmetrization g) m).hom η) :=
  Iff.rfl

/-- A relative quadratic structure satisfies the relative Poincaré condition if and only if its
negative does. -/
@[simp]
theorem isRelativeQuadraticPoincare_neg_iff (g : K' ⟶ K) (hmn : (down ℤ).Rel m n)
    (η : (J.relativeQuadraticPairingComplex g).homology m) :
    IsRelativeQuadraticPoincare g hmn (-η) ↔ IsRelativeQuadraticPoincare g hmn η := by
  rw [isRelativeQuadraticPoincare_iff, map_neg, isRelativePoincare_neg_iff,
    isRelativeQuadraticPoincare_iff]

/-- Every relative quadratic structure on a map of zero complexes satisfies the relative Poincaré
condition. -/
theorem isRelativeQuadraticPoincare_of_isZero (hK : IsZero K) (hK' : IsZero K') (g : K' ⟶ K)
    (hmn : (down ℤ).Rel m n) (η : (J.relativeQuadraticPairingComplex g).homology m) :
    IsRelativeQuadraticPoincare g hmn η :=
  (isRelativeQuadraticPoincare_iff _ _ _).2 (isRelativePoincare_of_isZero hK hK' _ _ _)

/-- **Homotopy invariance** of the relative Poincaré condition under maps of pairs whose components
are homotopy equivalences. -/
theorem isRelativeQuadraticPoincare_homologyMap_iff
    {C C' B B' : ChainComplex (ModuleCat.{v} R) ℤ} {f : C ⟶ C'} {f₁ : B ⟶ B'}
    (α : Arrow.mk f ⟶ Arrow.mk f₁) (hl : homotopyEquivalences _ _ α.left)
    (hr : homotopyEquivalences _ _ α.right) (hmn : (down ℤ).Rel m n)
    (η : (J.relativeQuadraticPairingComplex (J.formDualComplexMap f)).homology m) :
    IsRelativeQuadraticPoincare (J.formDualComplexMap f₁) hmn
        ((homologyMap (J.relativeQuadraticPairingComplexMap α) m).hom η) ↔
      IsRelativeQuadraticPoincare (J.formDualComplexMap f) hmn η := by
  rw [isRelativeQuadraticPoincare_iff,
    homologyMap_relativeSymmetrization_homologyMap_relativeQuadraticPairingComplexMap,
    isRelativePoincare_homologyMap_iff α hl hr, isRelativeQuadraticPoincare_iff]

/-- **Orthogonal sums.** The orthogonal sum of two relative quadratic structures satisfies the
relative Poincaré condition if and only if both do. -/
theorem isRelativeQuadraticPoincare_relativeQuadraticOrthogonalSum_iff
    {C₁ C₁' C₂ C₂' : ChainComplex (ModuleCat.{v} R) ℤ} {f₁ : C₁ ⟶ C₁'} {f₂ : C₂ ⟶ C₂'}
    (hmn : (down ℤ).Rel m n)
    (η₁ : (J.relativeQuadraticPairingComplex (J.formDualComplexMap f₁)).homology m)
    (η₂ : (J.relativeQuadraticPairingComplex (J.formDualComplexMap f₂)).homology m) :
    IsRelativeQuadraticPoincare (J.formDualComplexMap (biprod.map f₁ f₂)) hmn
        (relativeQuadraticOrthogonalSum η₁ η₂) ↔
      IsRelativeQuadraticPoincare (J.formDualComplexMap f₁) hmn η₁ ∧
        IsRelativeQuadraticPoincare (J.formDualComplexMap f₂) hmn η₂ := by
  rw [isRelativeQuadraticPoincare_iff,
    homologyMap_relativeSymmetrization_relativeQuadraticOrthogonalSum,
    isRelativePoincare_relativeOrthogonalSum_iff, isRelativeQuadraticPoincare_iff,
    isRelativeQuadraticPoincare_iff]

end Condition

/-! ### Quadratic Poincaré pairs -/

variable (J) in
/-- An **`(n + 1)`-dimensional quadratic Poincaré pair** with coefficients in `J`: a chain map
`f : C ⟶ C'` from the underlying complex of an `n`-dimensional quadratic Poincaré complex `(C, ψ)`,
the *boundary*, to a complex `C'` of finitely generated projective modules concentrated in degrees
`0, …, n + 1`, with a relative quadratic structure on `f` whose boundary is `ψ` and which satisfies
the relative Poincaré condition. -/
@[ext]
structure QuadraticPoincarePair (n : ℕ) where
  /-- The **boundary** `(C, ψ)` of the pair. -/
  boundary : J.QuadraticPoincareComplex n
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
  /-- The relative quadratic structure on `f`. -/
  form : (J.relativeQuadraticPairingComplex (J.formDualComplexMap hom)).homology ((n : ℤ) + 1)
  /-- The boundary of the relative quadratic structure is the quadratic structure of `C`. -/
  homologyδ_form : (homotopyCofiber.homologyδ
    (J.quadraticPairingComplexMap (J.formDualComplexMap hom)) (fun j ↦ ⟨j + 1, rfl⟩)
      ((n : ℤ) + 1) n rfl).hom form = boundary.form
  /-- The duality map `cone(DC' ⟶ DC) ⟶ DDC'⟦-n⟧` of the symmetrization is a homotopy
  equivalence. -/
  isRelativePoincare : IsRelativeQuadraticPoincare (J.formDualComplexMap hom) rfl form

namespace QuadraticPoincarePair

attribute [instance] finite projective

variable {n : ℕ} (P Q : J.QuadraticPoincarePair n)

/-! ### Symmetrization -/

/-- The **symmetrization** of a quadratic Poincaré pair, a symmetric Poincaré pair on the same chain
map. -/
-- The body is exposed because the types of `hom` and `form` depend on `boundary` and `complex`.
@[expose] def symmetrize : J.SymmetricPoincarePair n where
  boundary := P.boundary.symmetrize
  complex := P.complex
  isZero_X := P.isZero_X
  finite := P.finite
  projective := P.projective
  hom := P.hom
  form := (homologyMap (J.relativeSymmetrization _) ((n : ℤ) + 1)).hom P.form
  homologyδ_form := by
    exact (J.homologyδ_homologyMap_relativeSymmetrization _ _ P.form).trans
      ((congrArg _ P.homologyδ_form).trans P.boundary.symmetrize_form.symm)
  isRelativePoincare := (isRelativeQuadraticPoincare_iff _ _ _).1 P.isRelativePoincare

/-- The boundary of the symmetrization is the symmetrization of the boundary. -/
@[simp]
theorem symmetrize_boundary : P.symmetrize.boundary = P.boundary.symmetrize :=
  rfl

/-- Symmetrization does not change the target of a pair. -/
@[simp]
theorem symmetrize_complex : P.symmetrize.complex = P.complex :=
  rfl

/-- Symmetrization does not change the chain map of a pair. -/
@[simp]
theorem symmetrize_hom : P.symmetrize.hom = P.hom :=
  rfl

/-- The relative symmetric structure of the symmetrization is the symmetrization of the relative
quadratic structure. -/
@[simp]
theorem symmetrize_form : P.symmetrize.form =
    (homologyMap (J.relativeSymmetrization (J.formDualComplexMap P.hom)) ((n : ℤ) + 1)).hom
      P.form :=
  rfl

/-! ### Zero, negatives and orthogonal sums -/

/-- The **zero** Poincaré pair, with zero boundary. -/
instance instZero : Zero (J.QuadraticPoincarePair n) where
  zero :=
    { __ := (0 : J.SymmetricPoincarePair n)
      boundary := 0
      form := 0
      homologyδ_form := by simp
      isRelativePoincare := by
        exact isRelativeQuadraticPoincare_of_isZero
          (isZero_formDualComplex HomologicalComplex.isZero_zero)
          (isZero_formDualComplex HomologicalComplex.isZero_zero) _ _ _ }

/-- The boundary of the zero Poincaré pair is zero. -/
@[simp]
theorem zero_boundary : (0 : J.QuadraticPoincarePair n).boundary = 0 :=
  rfl

/-- The target of the zero Poincaré pair is the zero complex. -/
@[simp]
theorem zero_complex : (0 : J.QuadraticPoincarePair n).complex = HomologicalComplex.zero :=
  rfl

/-- The chain map of the zero Poincaré pair is the identity of the zero complex. -/
@[simp]
theorem zero_hom : (0 : J.QuadraticPoincarePair n).hom = 𝟙 HomologicalComplex.zero :=
  rfl

/-- The relative quadratic structure of the zero Poincaré pair is zero. -/
@[simp]
theorem zero_form : (0 : J.QuadraticPoincarePair n).form = 0 :=
  rfl

/-- The **negative** of a Poincaré pair, with the negative relative quadratic structure. -/
instance instNeg : Neg (J.QuadraticPoincarePair n) where
  neg P :=
    { P with
      boundary := -P.boundary
      form := -P.form
      homologyδ_form := by
        rw [map_neg, P.homologyδ_form, QuadraticPoincareComplex.neg_form]
      isRelativePoincare := by
        exact (isRelativeQuadraticPoincare_neg_iff _ _ _).2 P.isRelativePoincare }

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

/-- Negation negates the relative quadratic structure of a pair. -/
@[simp]
theorem neg_form : (-P).form = -P.form :=
  rfl

/-- Negating a Poincaré pair twice gives it back. -/
instance : InvolutiveNeg (J.QuadraticPoincarePair n) where
  neg_neg P := QuadraticPoincarePair.ext (neg_neg P.boundary) rfl HEq.rfl
    (heq_of_eq (neg_neg P.form))

/-- The **orthogonal sum** `f ⊞ f' : C₁ ⊞ C₂ ⟶ C₁' ⊞ C₂'` of two Poincaré pairs. -/
-- The body is exposed because the types of `hom` and `form` depend on `boundary` and `complex`.
@[expose] def orthogonalSum : J.QuadraticPoincarePair n where
  __ := P.symmetrize.orthogonalSum Q.symmetrize
  boundary := P.boundary.orthogonalSum Q.boundary
  form := relativeQuadraticOrthogonalSum P.form Q.form
  homologyδ_form := by
    refine (homologyδ_relativeQuadraticOrthogonalSum P.form Q.form _).trans ?_
    rw [P.homologyδ_form, Q.homologyδ_form]
    exact (QuadraticPoincareComplex.orthogonalSum_form _ _).symm
  isRelativePoincare := by
    exact (isRelativeQuadraticPoincare_relativeQuadraticOrthogonalSum_iff _ _ _).2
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

/-- The relative quadratic structure of an orthogonal sum is the orthogonal sum of the two relative
quadratic structures. -/
@[simp]
theorem orthogonalSum_form :
    (P.orthogonalSum Q).form = relativeQuadraticOrthogonalSum P.form Q.form :=
  rfl

/-- The symmetrization of the zero Poincaré pair is zero. -/
@[simp]
theorem symmetrize_zero : (0 : J.QuadraticPoincarePair n).symmetrize = 0 :=
  SymmetricPoincarePair.ext QuadraticPoincareComplex.symmetrize_zero rfl HEq.rfl
    (heq_of_eq (by simp))

/-- Symmetrization commutes with negation of Poincaré pairs. -/
@[simp]
theorem symmetrize_neg : (-P).symmetrize = -P.symmetrize :=
  -- By definition, the relative structures of the two sides are the images of `-P.form` and the
  -- negative of the image of `P.form` under relative symmetrization.
  SymmetricPoincarePair.ext P.boundary.symmetrize_neg rfl HEq.rfl (heq_of_eq (map_neg _ _))

/-- Symmetrization preserves orthogonal sums of Poincaré pairs. -/
@[simp]
theorem symmetrize_orthogonalSum :
    (P.orthogonalSum Q).symmetrize = P.symmetrize.orthogonalSum Q.symmetrize :=
  SymmetricPoincarePair.ext (P.boundary.symmetrize_orthogonalSum Q.boundary) rfl HEq.rfl
    (heq_of_eq (homologyMap_relativeSymmetrization_relativeQuadraticOrthogonalSum P.form Q.form))

/-! ### Cobordisms -/

/-- **Quasi-isomorphisms preserving the quadratic structures give cobordisms.** If a
quasi-isomorphism `φ : C ⟶ C'` carries the quadratic structure of `(C, ψ)` to that of `(C', ψ')`,
then `(C, ψ) ⊕ (C', -ψ')` is the boundary of a Poincaré pair with target `C'`. -/
theorem exists_boundary_eq_orthogonalSum_neg {X Y : J.QuadraticPoincareComplex n}
    (φ : X.complex ⟶ Y.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap φ)) n).hom X.form =
      Y.form) :
    ∃ P : J.QuadraticPoincarePair n,
      P.boundary = X.orthogonalSum (-Y) ∧ P.complex = Y.complex := by
  -- Both complexes are bounded below and projective, so `φ` is a homotopy equivalence.
  obtain ⟨e, rfl⟩ := (ChainComplex.quasiIso_iff_homotopyEquivalences_of_projective
    (fun i hi ↦ X.isZero_X i (.inl hi)) (fun i hi ↦ Y.isZero_X i (.inl hi)) φ).1 ‹_›
  obtain ⟨η, hη⟩ := (homotopyCofiber.addCommGrpCat_exists_homologyδ_eq_iff
    (J.quadraticPairingComplexMap (J.formDualComplexMap (biprod.desc e.hom (𝟙 Y.complex))))
      (fun j ↦ ⟨j + 1, rfl⟩) (i := n + 1) rfl (X.orthogonalSum (-Y)).form).2 <| by
    refine (X.homologyMap_formDualComplexMap_orthogonalSum_form (-Y) _).trans ?_
    rw [biprod.inl_desc, biprod.inr_desc]
    simp [hφ]
  refine ⟨⟨X.orthogonalSum (-Y), Y.complex, fun i hi ↦ Y.isZero_X i (by omega), Y.finite,
    Y.projective, biprod.desc e.hom (𝟙 _), η, hη, ?_⟩, rfl, rfl⟩
  -- Negation and symmetrization do not change the underlying complexes, so the symmetric structure
  -- of `(-Y).symmetrize` is one on `Y.complex`.
  refine (isRelativeQuadraticPoincare_iff _ _ _).2 <|
    (isRelativePoincare_biprod_desc_iff e rfl _ (q := X.symmetrize.form)
      (q' := (-Y).symmetrize.form) ?_).2 X.symmetrize.isPoincare
  exact (J.homologyδ_homologyMap_relativeSymmetrization _ _ η).trans <| (congrArg _ hη).trans <|
    (X.homologyMap_symmetrization_orthogonalSum_form (-Y)).trans
      (SymmetricPoincareComplex.orthogonalSum_form _ _)

/-- For every quadratic Poincaré complex `X`, the orthogonal sum `X ⊕ (-X)` is the boundary of a
Poincaré pair whose target is the underlying complex of `X`. -/
theorem exists_boundary_eq_orthogonalSum_neg_self (X : J.QuadraticPoincareComplex n) :
    ∃ P : J.QuadraticPoincarePair n,
      P.boundary = X.orthogonalSum (-X) ∧ P.complex = X.complex :=
  exists_boundary_eq_orthogonalSum_neg (𝟙 X.complex) (by simp)

end QuadraticPoincarePair

end TauCeti.ModuleWithInvolution
