/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.Basic
public import TauCeti.Algebra.Homology.Involution.RelativeDuality
import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import TauCeti.Algebra.Homology.ModuleCat.Biprod
import TauCeti.CategoryTheory.Preadditive.Comma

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

Pairs have negatives and orthogonal sums, compatible with those of their boundaries. If a
quasi-isomorphism `φ : C ⟶ C'` carries the symmetric structure of a Poincaré complex `(C, q)` to
that of `(C', q')`, then `(C, q) ⊕ (C', -q')` is the boundary of a Poincaré pair
(`TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg`): the
two complexes are cobordant.

For the last statement the relative Poincaré condition is reduced to a condition on the boundary.
If `Df : DC' ⟶ DC` is the inclusion of a direct summand with complement `Q`, the mapping cone of
`Df` is homotopy equivalent to `Q`, and the condition says that the boundary pairing restricts to a
nonsingular pairing of `Q` with `DC'`
(`TauCeti.ModuleWithInvolution.isRelativePoincare_iff_of_splitting`).

## Main definitions

* `TauCeti.ModuleWithInvolution.IsRelativePoincare`: the relative Poincaré condition.
* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair`: symmetric Poincaré pairs, with their zero
  object, negatives and orthogonal sums.

## Main results

* `TauCeti.ModuleWithInvolution.isRelativePoincare_iff_of_splitting`: the relative Poincaré
  condition for the inclusion of a direct summand.
* `TauCeti.ModuleWithInvolution.isRelativePoincare_homologyMap_iff`: homotopy invariance of the
  relative Poincaré condition.
* `TauCeti.ModuleWithInvolution.isRelativePoincare_relativeOrthogonalSum_iff`: an orthogonal sum
  satisfies the relative Poincaré condition if and only if both summands do.
* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_boundary_eq_of_homotopyEquiv_biprod`:
  a Poincaré complex is a boundary if its underlying complex splits off a complex on which the
  induced symmetric structure vanishes and which pairs nonsingularly with its complement.
* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg`:
  symmetric Poincaré complexes related by a quasi-isomorphism that carries one symmetric structure
  to the other are cobordant.
* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg_self`:
  `X ⊕ (-X)` is a boundary.
* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_boundary_eq_of_quasiIso`: a Poincaré
  complex related to a boundary by such a quasi-isomorphism is a boundary.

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

section HomotopyInvariance

variable {C C' B B' : ChainComplex (ModuleCat.{v} R) ℤ} {f : C ⟶ C'} {f₁ : B ⟶ B'}

/-- **Homotopy invariance** of the relative Poincaré condition under maps of pairs whose components
are homotopy equivalences. -/
theorem isRelativePoincare_homologyMap_iff (α : Arrow.mk f ⟶ Arrow.mk f₁)
    (hl : homotopyEquivalences _ _ α.left) (hr : homotopyEquivalences _ _ α.right)
    (hmn : (down ℤ).Rel m n)
    (η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m) :
    IsRelativePoincare (J.formDualComplexMap f₁) hmn
        ((homologyMap (J.relativeSymmetricPairingComplexMap α) m).hom η) ↔
      IsRelativePoincare (J.formDualComplexMap f) hmn η := by
  have hD {K L : ChainComplex (ModuleCat.{v} R) ℤ} {φ : K ⟶ L} (h : homotopyEquivalences _ _ φ) :
      homotopyEquivalences _ _ (J.formDualComplexMap φ) := by
    obtain ⟨e, rfl⟩ := h
    exact ⟨e.formDualComplex J, by simp⟩
  obtain ⟨e₂, he₂⟩ := hD hr
  obtain ⟨e₁, he₁⟩ := homotopyCofiber.homotopyEquivalences_mapArrowHom
    (J.formDualComplexMap f₁) (J.formDualComplexMap f)
    (J.formDualArrowFunctor.map α.op) (hD hr) (hD hl)
  rw [isRelativePoincare_iff, relativeDualityClass_homologyMap, isRelativePoincare_iff,
    ← isNonsingularPairing_homologyMap_iff e₁ e₂, he₁, he₂]
  -- The functor `formDualArrowFunctor` sends `f` to `Df` by definition.
  exact Iff.rfl

end HomotopyInvariance

section Sum

variable {C₁ C₁' C₂ C₂' : ChainComplex (ModuleCat.{v} R) ℤ} {f₁ : C₁ ⟶ C₁'} {f₂ : C₂ ⟶ C₂'}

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
  simp only [F, G, Functor.mapBinaryBicone_fst, Functor.mapBinaryBicone_snd, Functor.comp_map,
    Functor.op_map, homotopyCofiber.arrowFunctor_map, formDualComplexFunctor_map] at key
  simp only [BinaryBicone.op_fst, BinaryBicone.op_snd, Arrow.biprodBicone_inl,
    Arrow.biprodBicone_inr, Quiver.Hom.unop_op, Arrow.rightFunc_map] at key
  -- By definition, the objects `F.obj` and `G.obj` and the points of the mapped bicones in `key`
  -- are the mapping cones of the duals, and the duals of the targets, in the goal.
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
    exact (isZero_X_biprod_iff _ _ i).2 ⟨P.isZero_X i hi, Q.isZero_X i hi⟩
  finite i := by exact finite_X_biprod _ _ i
  projective i := by exact projective_X_biprod _ _ i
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

/-- **Changing a Poincaré pair by quasi-isomorphisms.** Let `f : C ⟶ C'` be the chain map of a
Poincaré pair, `Y` a Poincaré complex and `D` a bounded below complex of projective
modules. Let `φ : Y ⟶ C` and `e : D ⟶ C'` be quasi-isomorphisms and `g : Y ⟶ D` a chain map with
`g ≫ e = φ ≫ f`, such that `φ` carries the symmetric structure of `Y` to that of `C`. Then there is
a relative symmetric structure on `g` which satisfies the relative Poincaré condition and whose
boundary is the symmetric structure of `Y`. -/
theorem exists_isRelativePoincare_of_quasiIso (P : J.SymmetricPoincarePair n)
    {Y : J.SymmetricPoincareComplex n} {D : ChainComplex (ModuleCat.{v} R) ℤ}
    {b : ℤ} (hD : ∀ i < b, IsZero (D.X i)) [∀ i, Module.Projective R (D.X i)]
    (φ : Y.complex ⟶ P.boundary.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom Y.form =
      P.boundary.form)
    (g : Y.complex ⟶ D) (e : D ⟶ P.complex) [QuasiIso e] (w : g ≫ e = φ ≫ P.hom) :
    ∃ η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap g)).homology ((n : ℤ) + 1),
      (homotopyCofiber.homologyδ (J.symmetricPairingComplexMap (J.formDualComplexMap g))
        (fun j ↦ ⟨j + 1, rfl⟩) ((n : ℤ) + 1) n rfl).hom η = Y.form ∧
      IsRelativePoincare (J.formDualComplexMap g) rfl η := by
  -- All complexes are bounded below and projective, so `φ` and `e` are homotopy equivalences.
  have h₁ := (ChainComplex.quasiIso_iff_homotopyEquivalences_of_projective
    (fun i hi ↦ Y.isZero_X i (.inl hi)) (fun i hi ↦ P.boundary.isZero_X i (.inl hi)) φ).1 ‹_›
  have h₂ := (ChainComplex.quasiIso_iff_homotopyEquivalences_of_projective
    hD (fun i hi ↦ P.isZero_X i (.inl hi)) e).1 ‹_›
  let α : Arrow.mk g ⟶ Arrow.mk P.hom := Arrow.homMk φ e w.symm
  have := J.quasiIso_relativeSymmetricPairingComplexMap α h₁ h₂
  obtain ⟨η, hη⟩ := (ConcreteCategory.bijective_of_isIso
    (homologyMap (J.relativeSymmetricPairingComplexMap α) ((n : ℤ) + 1))).2 P.form
  refine ⟨η, ?_, ?_⟩
  · have : QuasiIso (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) := by
      obtain ⟨E, rfl⟩ := h₁
      exact J.quasiIso_symmetricPairingComplexMap_formDualComplexMap E
    apply (ConcreteCategory.bijective_of_isIso
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) (n : ℤ))).1
    have h := congr(($(J.homologyMap_relativeSymmetricPairingComplexMap_comp_homologyδ α
      (m := (n : ℤ) + 1) (l := n) rfl)).hom η)
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at h
    exact h.symm.trans ((congrArg _ hη).trans (P.homologyδ_form.trans hφ.symm))
  · rw [← isRelativePoincare_homologyMap_iff α h₁ h₂]
    exact hη ▸ P.isRelativePoincare

/-- If a quasi-isomorphism carries the symmetric structure of `Y` to that of the boundary of a
Poincaré pair `C ⟶ C'`, then `Y` is the boundary of a Poincaré pair `Y ⟶ C'`. -/
theorem exists_boundary_eq_of_quasiIso (P : J.SymmetricPoincarePair n)
    {Y : J.SymmetricPoincareComplex n} (φ : Y.complex ⟶ P.boundary.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom Y.form =
      P.boundary.form) :
    ∃ P' : J.SymmetricPoincarePair n, P'.boundary = Y ∧ P'.complex = P.complex := by
  obtain ⟨η, hη, hη'⟩ := P.exists_isRelativePoincare_of_quasiIso
    (fun i hi ↦ P.isZero_X i (.inl hi)) φ hφ (φ ≫ P.hom) (𝟙 _) (Category.comp_id _)
  exact ⟨⟨Y, P.complex, P.isZero_X, P.finite, P.projective, φ ≫ P.hom, η, hη, hη'⟩, rfl, rfl⟩

/-- **Null-cobordisms from split Lagrangians.** Let `X` be a Poincaré complex `(C, q)` and let
`e : C ⟶ L ⊞ L'` be a homotopy equivalence such that the symmetric structure which `q` induces on
`L` is zero. If the pairing underlying `q` induces a nonsingular pairing of `DL'` with `DL`, then
`X` is the boundary of a Poincaré pair `C ⟶ L`. -/
theorem exists_boundary_eq_of_homotopyEquiv_biprod (X : J.SymmetricPoincareComplex n)
    {L L' : ChainComplex (ModuleCat.{v} R) ℤ}
    (hL : ∀ i : ℤ, i < 0 ∨ (n : ℤ) + 1 < i → IsZero (L.X i))
    [∀ i, Module.Finite R (L.X i)] [∀ i, Module.Projective R (L.X i)]
    (e : HomotopyEquiv X.complex (L ⊞ L'))
    (h₀ : (homologyMap (J.symmetricPairingComplexMap
      (J.formDualComplexMap (e.hom ≫ biprod.fst))) n).hom X.form = 0)
    (h : IsNonsingularPairing ((homologyMap (J.pairingComplexMap
      (J.formDualComplexMap (e.hom ≫ biprod.snd)) (J.formDualComplexMap (e.hom ≫ biprod.fst)))
        n).hom (J.symmetricPairingHomologyForget _ n X.form))) :
    ∃ P : J.SymmetricPoincarePair n, P.boundary = X ∧ P.complex = L := by
  obtain ⟨η, hη⟩ := (J.exists_homologyδ_eq_iff (J.formDualComplexMap (e.hom ≫ biprod.fst))
    (m := n + 1) rfl X.form).2 h₀
  refine ⟨⟨X, L, hL, inferInstance, inferInstance, e.hom ≫ biprod.fst, η, hη, ?_⟩, rfl, rfl⟩
  -- By homotopy invariance, `e.hom ≫ fst` may be replaced by the projection of `L ⊞ L'` to `L`.
  let α : Arrow.mk (e.hom ≫ (biprod.fst : L ⊞ L' ⟶ L)) ⟶ Arrow.mk (biprod.fst : L ⊞ L' ⟶ L) :=
    Arrow.homMk e.hom (𝟙 L) (by simp)
  rw [← isRelativePoincare_homologyMap_iff α ⟨e, rfl⟩ (MorphismProperty.id_mem _ _)]
  -- The dual of that projection is the inclusion of a direct summand, with complement `DL'`.
  let b := J.formDualComplexBicone (BinaryBiproduct.bicone L L')
  let σ : (ShortComplex.mk b.inl b.snd b.inl_snd).Splitting :=
    { r := b.fst
      s := b.inr
      f_r := b.inl_fst
      s_g := b.inr_snd
      id := IsBilimit.binary_total
        (J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit _ _)) }
  refine (isRelativePoincare_iff_of_splitting σ rfl _).2 ?_
  have hδ := congr(($(J.homologyMap_relativeSymmetricPairingComplexMap_comp_homologyδ α
    (m := (n : ℤ) + 1) (l := n) rfl)).hom η)
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at hδ
  rw [formDualComplexMap_comp, formDualComplexMap_comp, pairingComplexMap_comp, homologyMap_comp,
    AddCommGrpCat.comp_apply, ← symmetricPairingHomologyForget_homologyMap, ← hη] at h
  exact hδ ▸ h

/-- If a homotopy equivalence `e : C ⟶ C'` carries the symmetric structure of `(C, q)` to the
negative of that of `(C', q')`, then `(C, q) ⊕ (C', q')` is the boundary of a Poincaré pair with
target `C'`. The proof uses the chain map `(e, 𝟙) : C ⊞ C' ⟶ C'`, whose dual is the inclusion of a
direct summand with complement `DC`. -/
private lemma exists_boundary_eq_orthogonalSum {X Y : J.SymmetricPoincareComplex n}
    (e : HomotopyEquiv X.complex Y.complex)
    (he : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) n).hom X.form =
      -Y.form) :
    ∃ P : J.SymmetricPoincarePair n, P.boundary = X.orthogonalSum Y ∧ P.complex = Y.complex := by
  let ε : X.complex ⊞ Y.complex ≅ Y.complex ⊞ X.complex :=
    { hom := biprod.lift (biprod.desc e.hom (𝟙 _)) biprod.fst
      inv := biprod.lift biprod.snd (biprod.fst - biprod.snd ≫ e.hom)
      hom_inv_id := by apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp
      inv_hom_id := by apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp }
  have h₁ : (HomotopyEquiv.ofIso ε).hom ≫ biprod.fst = biprod.desc e.hom (𝟙 _) :=
    biprod.lift_fst _ _
  have h₂ : (HomotopyEquiv.ofIso ε).hom ≫ biprod.snd = biprod.fst := biprod.lift_snd _ _
  refine exists_boundary_eq_of_homotopyEquiv_biprod (X.orthogonalSum Y)
    (fun i hi ↦ Y.isZero_X i (by omega)) (.ofIso ε) ?_ ?_
  · refine (X.homologyMap_formDualComplexMap_orthogonalSum_form Y _).trans ?_
    rw [h₁, biprod.inl_desc, biprod.inr_desc, he]
    simp
  · have h := X.homologyMap_symmetricPairingHomologyForget_orthogonalSum_form Y
      (J.formDualComplexMap ((HomotopyEquiv.ofIso ε).hom ≫ biprod.snd))
      (J.formDualComplexMap ((HomotopyEquiv.ofIso ε).hom ≫ biprod.fst))
    simp only [← formDualComplexMap_comp, h₁, h₂, biprod.inl_fst, biprod.inr_fst, biprod.inl_desc,
      formDualComplexMap_zero, formDualComplexMap_id, pairingComplexMap_zero_left, homologyMap_zero,
      AddCommGrpCat.hom_zero, _root_.zero_apply, add_zero] at h
    rw [h₁, h₂]
    refine Eq.mpr (congrArg IsNonsingularPairing h) ?_
    simpa using (isNonsingularPairing_homologyMap_iff (.refl _) (e.formDualComplex J) _).2
      ((isPoincare_iff _).1 X.isPoincare)

/-- **Quasi-isomorphisms preserving the symmetric structures give cobordisms.** If a
quasi-isomorphism `φ : C ⟶ C'` carries the symmetric structure of `(C, q)` to that of `(C', q')`,
then `(C, q) ⊕ (C', -q')` is the boundary of a Poincaré pair with target `C'`. -/
theorem exists_boundary_eq_orthogonalSum_neg {X Y : J.SymmetricPoincareComplex n}
    (φ : X.complex ⟶ Y.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom X.form =
      Y.form) :
    ∃ P : J.SymmetricPoincarePair n,
      P.boundary = X.orthogonalSum (-Y) ∧ P.complex = Y.complex := by
  -- Both complexes are bounded below and projective, so `φ` is a homotopy equivalence.
  obtain ⟨e, rfl⟩ := (ChainComplex.quasiIso_iff_homotopyEquivalences_of_projective
    (fun i hi ↦ X.isZero_X i (.inl hi)) (fun i hi ↦ Y.isZero_X i (.inl hi)) φ).1 ‹_›
  -- Negation does not change the underlying complex, so `e` is also an equivalence to that of `-Y`.
  exact exists_boundary_eq_orthogonalSum (Y := -Y) e (by
    rw [SymmetricPoincareComplex.neg_form, neg_neg]; exact hφ)

/-- For every symmetric Poincaré complex `X`, the orthogonal sum `X ⊕ (-X)` is the boundary of a
Poincaré pair whose target is the underlying complex of `X`. -/
theorem exists_boundary_eq_orthogonalSum_neg_self (X : J.SymmetricPoincareComplex n) :
    ∃ P : J.SymmetricPoincarePair n,
      P.boundary = X.orthogonalSum (-X) ∧ P.complex = X.complex :=
  exists_boundary_eq_orthogonalSum_neg (𝟙 X.complex) (by simp)

end SymmetricPoincarePair

end TauCeti.ModuleWithInvolution
