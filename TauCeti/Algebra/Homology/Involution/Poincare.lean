/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import TauCeti.Algebra.Homology.Involution.DualityMap
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.Algebra.Homology.Embedding.Restriction.Homotopy
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.CategoryTheory.Preadditive.IsIso

/-!
# Symmetric Poincaré complexes

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. An `n`-dimensional symmetric structure on a chain complex `C` of
finitely generated projective modules is a class `q ∈ H_n(Hom_R(DC, DDC)^{hC₂})`, the homology of
`TauCeti.ModuleWithInvolution.symmetricPairingComplex` at `DC`. It is a **Poincaré structure** when
the underlying class in `H_n(Hom_R(DC, DDC))` is represented by a homotopy equivalence
`DC ⟶ DDC[-n]`. When the second action of `J` identifies `R` with `End_R(M)`, the bidual map
identifies `DDC` with `C`, and this is Ranicki's condition that `C^(n-*) → C` be a homotopy
equivalence (`TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.dualityIso`).

**Nonsingular pairings.** The condition only involves the underlying pairing, and is defined for the
homology classes of pairings of any two complexes `K` and `L`: such a class is **nonsingular**
(`TauCeti.ModuleWithInvolution.IsNonsingularPairing`) when the homotopy class of maps
`K ⟶ DL[-n]` corresponding to it under `TauCeti.ModuleWithInvolution.pairingHomologyEquiv` is an
isomorphism in the homotopy category. The complexes are regraded to cochain complexes, as in
`TauCeti/Algebra/Homology/Involution/DualityMap.lean`.

A symmetric class is given here on an arbitrary complex `K`, in `H_n(Hom_R(K, DK)^{hC₂})`; symmetric
structures on `C` are the case `K = DC`.

## Main definitions

* `TauCeti.ModuleWithInvolution.IsNonsingularPairing`: nonsingularity of a class of pairings.
* `TauCeti.ModuleWithInvolution.symmetricPairingHomologyπ`: the class of pairings underlying a
  symmetric class.
* `TauCeti.ModuleWithInvolution.IsPoincare`: the Poincaré condition for a symmetric class.
* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex`: the `n`-dimensional symmetric Poincaré
  complexes, with their zero object, negatives and orthogonal sums.

## Main results

* `TauCeti.ModuleWithInvolution.isNonsingularPairing_homologyπ_iff_quasiIso`: for bounded complexes
  of finitely generated projective modules the duality map need only be a quasi-isomorphism.
* `TauCeti.ModuleWithInvolution.isPoincare_homologyMap_iff`: homotopy invariance.
* `TauCeti.ModuleWithInvolution.isPoincare_add_iff`: an orthogonal sum is Poincaré if and only if
  both summands are.
* `TauCeti.ModuleWithInvolution.isPoincare_homologyπ_iff_bijective_zero`: on a complex concentrated
  in degree zero the Poincaré condition is the nonsingularity of a form.

## Implementation notes

`CochainComplex.SymmetricStructure` consists of the strictly symmetric pairings on a cochain complex
over a commutative ring, and its Poincaré condition asks for a quasi-isomorphism. Here the symmetry
is up to coherent homotopy and the coefficients are an arbitrary module with involution.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape
open scoped ZeroObject

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {K L K' L' K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}

/-! ### Nonsingular pairings -/

/-- A homology class of pairings of degree `n` of `K` with `L` is **nonsingular** if the
corresponding homotopy class of maps `K ⟶ DL⟦-n⟧` is an isomorphism in the homotopy category, that
is, if its duality maps are homotopy equivalences (`isNonsingularPairing_homologyπ_iff`). -/
def IsNonsingularPairing (c : (J.pairingComplex K L).homology n) : Prop :=
  IsIso (J.pairingHomologyEquiv K L n c)

/-- Nonsingularity in terms of the homotopy class of the duality map. -/
theorem isNonsingularPairing_iff (c : (J.pairingComplex K L).homology n) :
    IsNonsingularPairing c ↔ IsIso (J.pairingHomologyEquiv K L n c) :=
  Iff.rfl

/-- The class of a cycle is nonsingular if and only if its duality map is a homotopy equivalence. -/
theorem isNonsingularPairing_homologyπ_iff (z : (J.pairingComplex K L).cycles n) :
    IsNonsingularPairing (((J.pairingComplex K L).homologyπ n).hom z) ↔
      homotopyEquivalences _ _ (J.dualityMap K L n z) := by
  rw [isNonsingularPairing_iff, pairingHomologyEquiv_homologyπ,
    isIso_quotient_map_iff_homotopyEquivalences]

/-- A class of pairings is nonsingular if and only if its negative is. -/
@[simp]
theorem isNonsingularPairing_neg_iff (c : (J.pairingComplex K L).homology n) :
    IsNonsingularPairing (-c) ↔ IsNonsingularPairing c := by
  rw [isNonsingularPairing_iff, isNonsingularPairing_iff, map_neg]
  exact ⟨fun _ ↦ neg_neg (J.pairingHomologyEquiv K L n c) ▸ inferInstance, fun _ ↦ inferInstance⟩

/-- **Homotopy invariance.** The pullback of a class of pairings along homotopy equivalences is
nonsingular if and only if the class is. -/
theorem isNonsingularPairing_homologyMap_iff (e₁ : HomotopyEquiv K' K) (e₂ : HomotopyEquiv L' L)
    (c : (J.pairingComplex K L).homology n) :
    IsNonsingularPairing ((homologyMap (J.pairingComplexMap e₁.hom e₂.hom) n).hom c) ↔
      IsNonsingularPairing c := by
  have h₁ : IsIso ((HomotopyCategory.quotient _ _).map
      (restrictionMap e₁.hom embeddingUpIntDownInt)) :=
    (isIso_quotient_map_iff_homotopyEquivalences _).2
      (by simpa using (e₁.restriction embeddingUpIntDownInt).homotopyEquivalences_hom)
  have h₂ : IsIso ((HomotopyCategory.quotient _ _).map
      ((restrictionMap (J.formDualComplexMap e₂.hom) embeddingUpIntDownInt)⟦-n⟧')) := by
    have : IsIso ((HomotopyCategory.quotient _ _).map
        (restrictionMap (J.formDualComplexMap e₂.hom) embeddingUpIntDownInt)) :=
      (isIso_quotient_map_iff_homotopyEquivalences _).2
        (by simpa using
          ((e₂.formDualComplex J).restriction embeddingUpIntDownInt).homotopyEquivalences_hom)
    exact (NatIso.isIso_map_iff ((HomotopyCategory.quotient _ _).commShiftIso (-n)) _).2
      (inferInstanceAs (IsIso (((HomotopyCategory.quotient _ _).map _)⟦-n⟧')))
  rw [isNonsingularPairing_iff, isNonsingularPairing_iff,
    pairingHomologyEquiv_homologyMap_pairingComplexMap, isIso_comp_left_iff, isIso_comp_right_iff]

/-- The homotopy class of the shifted dual `DL⟦-n⟧ ⟶ DL'⟦-n⟧` of a chain map `L' ⟶ L`. -/
private def shiftedDualMap (n : ℤ) (ψ : L' ⟶ L) :
    (HomotopyCategory.quotient _ _).obj
        (((J.formDualComplex L).restriction embeddingUpIntDownInt)⟦-n⟧) ⟶
      (HomotopyCategory.quotient _ _).obj
        (((J.formDualComplex L').restriction embeddingUpIntDownInt)⟦-n⟧) :=
  (HomotopyCategory.quotient _ _).map
    ((restrictionMap (J.formDualComplexMap ψ) embeddingUpIntDownInt)⟦-n⟧')

private lemma shiftedDualMap_id : J.shiftedDualMap n (𝟙 L) = 𝟙 _ := by
  simp [shiftedDualMap]

private lemma shiftedDualMap_comp (φ : K ⟶ K') (ψ : K' ⟶ L) :
    J.shiftedDualMap n (φ ≫ ψ) = J.shiftedDualMap n ψ ≫ J.shiftedDualMap n φ := by
  simp [shiftedDualMap]

private lemma shiftedDualMap_add (φ ψ : L' ⟶ L) :
    J.shiftedDualMap n (φ + ψ) = J.shiftedDualMap n φ + J.shiftedDualMap n ψ := by
  have h := (embeddingUpIntDownInt.restrictionFunctor (ModuleCat.{v} R)).map_add
    (f := J.formDualComplexMap φ) (g := J.formDualComplexMap ψ)
  simp only [ComplexShape.Embedding.restrictionFunctor_map] at h
  simp [shiftedDualMap, h, Functor.map_add]

/-- **Orthogonal sums.** Let `K` be the biproduct of `K₁` and `K₂`, and `L` that of `L₁` and `L₂`.
The orthogonal sum of a class of pairings of `K₁` with `L₁` and one of `K₂` with `L₂` is nonsingular
if and only if both are. -/
theorem isNonsingularPairing_add_iff {b : BinaryBicone K₁ K₂} (hb : b.IsBilimit)
    {b' : BinaryBicone L₁ L₂} (hb' : b'.IsBilimit) (c₁ : (J.pairingComplex K₁ L₁).homology n)
    (c₂ : (J.pairingComplex K₂ L₂).homology n) :
    IsNonsingularPairing ((homologyMap (J.pairingComplexMap b.fst b'.fst) n).hom c₁ +
        (homologyMap (J.pairingComplexMap b.snd b'.snd) n).hom c₂) ↔
      IsNonsingularPairing c₁ ∧ IsNonsingularPairing c₂ := by
  let F := embeddingUpIntDownInt.restrictionFunctor (ModuleCat.{v} R) ⋙
    HomotopyCategory.quotient _ _
  have hD0 {K L : ChainComplex (ModuleCat.{v} R) ℤ} : J.shiftedDualMap n (0 : K ⟶ L) = 0 := by
    simpa using J.shiftedDualMap_add (n := n) (0 : K ⟶ L) 0
  let B : BinaryBicone ((HomotopyCategory.quotient _ _).obj (K₁.restriction embeddingUpIntDownInt))
      ((HomotopyCategory.quotient _ _).obj (K₂.restriction embeddingUpIntDownInt)) :=
    F.mapBinaryBicone b
  have hB : B.fst ≫ B.inl + B.snd ≫ B.inr = 𝟙 _ := by
    simp only [B, Functor.mapBinaryBicone_fst, Functor.mapBinaryBicone_inl,
      Functor.mapBinaryBicone_snd, Functor.mapBinaryBicone_inr, ← F.map_comp, ← F.map_add,
      IsBilimit.binary_total hb, F.map_id]
    rfl -- the point of `B` is `F.obj b.pt` by definition
  -- Dualizing exchanges the injections and the projections of the biproduct.
  let B' : BinaryBicone _ _ :=
    { pt := _, fst := J.shiftedDualMap n b'.inl, snd := J.shiftedDualMap n b'.inr
      inl := J.shiftedDualMap n b'.fst, inr := J.shiftedDualMap n b'.snd
      inl_fst := by rw [← shiftedDualMap_comp, b'.inl_fst, shiftedDualMap_id]
      inl_snd := by rw [← shiftedDualMap_comp, b'.inr_fst, hD0]
      inr_fst := by rw [← shiftedDualMap_comp, b'.inl_snd, hD0]
      inr_snd := by rw [← shiftedDualMap_comp, b'.inr_snd, shiftedDualMap_id] }
  have hB' : B'.fst ≫ B'.inl + B'.snd ≫ B'.inr = 𝟙 _ := by
    simp only [B', ← shiftedDualMap_comp, ← shiftedDualMap_add, IsBilimit.binary_total hb',
      shiftedDualMap_id]
  have : HasBinaryBiproduct _ _ := .mk ⟨B, isBinaryBilimitOfTotal B hB⟩
  have : HasBinaryBiproduct _ _ := .mk ⟨B', isBinaryBilimitOfTotal B' hB'⟩
  set f₁ := J.pairingHomologyEquiv K₁ L₁ n c₁
  set f₂ := J.pairingHomologyEquiv K₂ L₂ n c₂
  have h : J.pairingHomologyEquiv _ _ n ((homologyMap (J.pairingComplexMap b.fst b'.fst) n).hom c₁ +
      (homologyMap (J.pairingComplexMap b.snd b'.snd) n).hom c₂) =
        (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal B hB)).hom ≫ biprod.map f₁ f₂ ≫
          (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal B' hB')).inv := by
    rw [map_add, pairingHomologyEquiv_homologyMap_pairingComplexMap,
      pairingHomologyEquiv_homologyMap_pairingComplexMap]
    simp only [biprod.uniqueUpToIso, biprod.map_eq, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, biprod.inl_desc, biprod.inr_desc, biprod.lift_fst_assoc,
      biprod.lift_snd_assoc]
    rfl -- the structure maps of `B` and `B'` are the classes of the maps induced by `b` and `b'`
  rw [isNonsingularPairing_iff, h, isIso_comp_left_iff, isIso_comp_right_iff]
  exact ⟨fun _ ↦ ⟨isIso_left_of_isIso_biprod_map f₁ f₂, isIso_right_of_isIso_biprod_map f₁ f₂⟩,
    fun ⟨h₁, h₂⟩ ↦ (biprod.mapIso (@asIso _ _ _ _ _ h₁) (@asIso _ _ _ _ _ h₂)).isIso_hom⟩

/-- Every class of pairings of zero complexes is nonsingular. -/
theorem isNonsingularPairing_of_isZero (hK : IsZero K) (hL : IsZero L)
    (c : (J.pairingComplex K L).homology n) : IsNonsingularPairing c := by
  have h {N : ChainComplex (ModuleCat.{v} R) ℤ} (hN : IsZero N) :
      IsZero (N.restriction embeddingUpIntDownInt) :=
    (embeddingUpIntDownInt.restrictionFunctor (ModuleCat.{v} R)).map_isZero hN
  exact ((HomotopyCategory.quotient _ _).map_isZero (h hK)).isIso
    ((HomotopyCategory.quotient _ _).map_isZero
      ((shiftFunctor _ (-n)).map_isZero (h (isZero_formDualComplex hL)))) _

/-- For complexes with zero differential, a cycle has nonsingular class if and only if each of its
components `K_p → D(L_q)` is bijective. -/
theorem isNonsingularPairing_homologyπ_iff_bijective (hK : ∀ i j, K.d i j = 0)
    (hL : ∀ i j, L.d i j = 0) (z : (J.pairingComplex K L).cycles n) :
    IsNonsingularPairing (((J.pairingComplex K L).homologyπ n).hom z) ↔
      ∀ p q (h : p + q + n = 0),
        Function.Bijective (((J.pairingComplex K L).iCycles n).hom z p q ⟨h⟩) := by
  have key : homotopyEquivalences _ _ (J.dualityMap K L n z) ↔ ∀ p,
      IsIso ((J.dualityMap K L n z).f p) := by
    constructor
    · intro h p
      have : QuasiIso (J.dualityMap K L n z) :=
        (mem_quasiIso_iff _).1 (homotopyEquivalences_le_quasiIso _ _ _ h)
      have := isIso_of_quasiIso_of_d_eq_zero (J.dualityMap K L n z)
        (fun i j ↦ by simp [hK]) (fun i j ↦ by simp [CochainComplex.shiftFunctor_obj_d', hL])
      infer_instance
    · intro h
      have := HomologicalComplex.Hom.isIso_of_components (J.dualityMap K L n z)
      exact homotopyEquivalences.of_isIso _
  rw [isNonsingularPairing_homologyπ_iff, key]
  have hf (p : ℤ) : IsIso ((J.dualityMap K L n z).f p) ↔ Function.Bijective
      (((J.pairingComplex K L).iCycles n).hom z (-p) (-(-(p + -n))) ⟨by omega⟩) := by
    rw [dualityMap_f]
    exact ConcreteCategory.isIso_iff_bijective _
  simp only [hf]
  refine ⟨fun h p q hpq ↦ ?_, fun h p ↦ h _ _ _⟩
  have key' {a b : ℤ} (ha : a = p) (hb : b = q) (hab : a + b + n = 0)
      (h' : Function.Bijective (((J.pairingComplex K L).iCycles n).hom z a b ⟨hab⟩)) :
      Function.Bijective (((J.pairingComplex K L).iCycles n).hom z p q ⟨hpq⟩) := by
    subst ha hb
    exact h'
  exact key' (neg_neg p) (by omega) _ (h (-p))

/-- **The Poincaré condition may be tested on homology.** If `K` and `L` consist of projective
modules, `K` is bounded below, `L` is bounded above with finitely generated terms and the
coefficient module is projective, then the class of a cycle is nonsingular if and only if its
duality map is a quasi-isomorphism. -/
theorem isNonsingularPairing_homologyπ_iff_quasiIso {a b : ℤ} (hK : ∀ i < a, IsZero (K.X i))
    (hL : ∀ i, b < i → IsZero (L.X i)) [∀ i, Module.Projective R (K.X i)]
    [∀ i, Module.Finite R (L.X i)] [∀ i, Module.Projective R (L.X i)] [Module.Projective R M]
    (z : (J.pairingComplex K L).cycles n) :
    IsNonsingularPairing (((J.pairingComplex K L).homologyπ n).hom z) ↔
      QuasiIso (J.dualityMap K L n z) := by
  -- Both `K` and `DL` are bounded below complexes of projective modules, hence K-projective.
  have key (N : ChainComplex (ModuleCat.{v} R) ℤ) (c : ℤ) (hN : ∀ i < c, IsZero (N.X i))
      [∀ i, Module.Projective R (N.X i)] :
      CochainComplex.IsKProjective (N.restriction embeddingUpIntDownInt) := by
    have : CochainComplex.IsStrictlyLE (N.restriction embeddingUpIntDownInt) (-c) := by
      rw [CochainComplex.isStrictlyLE_iff]
      exact fun i hi ↦ hN (-i) (by omega)
    have (i : ℤ) : Projective ((N.restriction embeddingUpIntDownInt).X i) :=
      ModuleCat.projective_of_categoryTheory_projective (N.X (-i))
    exact CochainComplex.isKProjective_of_projective _ (-c)
  have (i : ℤ) : Module.Projective R ((J.formDualComplex L).X i) :=
    inferInstanceAs (Module.Projective R (J.FormDual (L.X (-i))))
  have := key K a hK
  have := key (J.formDualComplex L) (-b)
    fun i hi ↦ isZero_formDualComplex_X L (hL (-i) (by omega))
  rw [isNonsingularPairing_homologyπ_iff, CochainComplex.IsKProjective.quasiIso_iff]

/-! ### The Poincaré condition -/

variable (J K) in
/-- The homology class of pairings **underlying a symmetric class** `q ∈ H_n(Hom_R(K, DK)^{hC₂})`:
the map induced on homology by the projection of the homotopy fixed points. -/
def symmetricPairingHomologyπ (n : ℤ) :
    (J.symmetricPairingComplex K).homology n →+ (J.pairingComplex K K).homology n :=
  (homologyMap ((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
    (J.pairingTranspose_comp_pairingTranspose K K)) n).hom

/-- The underlying class of the pullback of a symmetric class is the pullback of its underlying
class. -/
theorem symmetricPairingHomologyπ_homologyMap (φ : K' ⟶ K)
    (q : (J.symmetricPairingComplex K).homology n) :
    J.symmetricPairingHomologyπ K' n ((homologyMap (J.symmetricPairingComplexMap φ) n).hom q) =
      (homologyMap (J.pairingComplexMap φ φ) n).hom (J.symmetricPairingHomologyπ K n q) := by
  have h := congr((homologyMap $(J.symmetricPairingComplexMap_comp_homotopyFixedPointsπ φ) n).hom q)
  rw [homologyMap_comp, homologyMap_comp] at h
  exact h

/-- The **Poincaré condition**: a symmetric class of degree `n` on `K` is Poincaré if its underlying
class of pairings is nonsingular, so that its duality map `K ⟶ DK⟦-n⟧` is a homotopy equivalence.
For `K = DC` this is the condition for a symmetric structure on `C`. -/
def IsPoincare (q : (J.symmetricPairingComplex K).homology n) : Prop :=
  IsNonsingularPairing (J.symmetricPairingHomologyπ K n q)

/-- The Poincaré condition in terms of the underlying class of pairings. -/
theorem isPoincare_iff (q : (J.symmetricPairingComplex K).homology n) :
    IsPoincare q ↔ IsNonsingularPairing (J.symmetricPairingHomologyπ K n q) :=
  Iff.rfl

/-- A symmetric class is Poincaré if and only if its negative is. -/
@[simp]
theorem isPoincare_neg_iff (q : (J.symmetricPairingComplex K).homology n) :
    IsPoincare (-q) ↔ IsPoincare q := by
  rw [isPoincare_iff, map_neg, isNonsingularPairing_neg_iff, isPoincare_iff]

/-- **Homotopy invariance of the Poincaré condition**, for the pullback along a homotopy equivalence
`K' ≃ K`. -/
theorem isPoincare_homologyMap_iff (e : HomotopyEquiv K' K)
    (q : (J.symmetricPairingComplex K).homology n) :
    IsPoincare ((homologyMap (J.symmetricPairingComplexMap e.hom) n).hom q) ↔ IsPoincare q := by
  rw [isPoincare_iff, symmetricPairingHomologyπ_homologyMap, isNonsingularPairing_homologyMap_iff,
    isPoincare_iff]

/-- **Homotopy invariance of the Poincaré condition**, for the symmetric structure induced on `L` by
one on `K` along a homotopy equivalence `K ≃ L`. -/
theorem isPoincare_homologyMap_formDualComplexMap_iff (e : HomotopyEquiv K L)
    (q : (J.symmetricPairingComplex (J.formDualComplex K)).homology n) :
    IsPoincare ((homologyMap
      (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) n).hom q) ↔ IsPoincare q := by
  simpa using isPoincare_homologyMap_iff (e.formDualComplex J) q

/-- **Orthogonal sums.** The orthogonal sum of two symmetric classes, on a biproduct of `K₁` and
`K₂`, is Poincaré if and only if both are. -/
theorem isPoincare_add_iff {b : BinaryBicone K₁ K₂} (hb : b.IsBilimit)
    (q₁ : (J.symmetricPairingComplex K₁).homology n)
    (q₂ : (J.symmetricPairingComplex K₂).homology n) :
    IsPoincare ((homologyMap (J.symmetricPairingComplexMap b.fst) n).hom q₁ +
        (homologyMap (J.symmetricPairingComplexMap b.snd) n).hom q₂) ↔
      IsPoincare q₁ ∧ IsPoincare q₂ := by
  rw [isPoincare_iff, map_add, symmetricPairingHomologyπ_homologyMap,
    symmetricPairingHomologyπ_homologyMap, isNonsingularPairing_add_iff hb hb, isPoincare_iff,
    isPoincare_iff]

/-- Every symmetric class on a zero complex is Poincaré. -/
theorem isPoincare_of_isZero (hK : IsZero K) (q : (J.symmetricPairingComplex K).homology n) :
    IsPoincare q :=
  isNonsingularPairing_of_isZero hK hK _

/-- The class underlying the class of a cycle `φ = (φ₀, φ₁, …)` is the class of `φ₀`. -/
theorem symmetricPairingHomologyπ_homologyπ (z : (J.symmetricPairingComplex K).cycles n) :
    J.symmetricPairingHomologyπ K n (((J.symmetricPairingComplex K).homologyπ n).hom z) =
      ((J.pairingComplex K K).homologyπ n).hom
        ((cyclesMap ((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)) n).hom z) :=
  addCommGrpCat_homologyMap_homologyπ_apply _ _ _ _

/-- **The Poincaré condition may be tested on homology.** On a bounded complex of finitely generated
projective modules, with projective coefficient module, the class of a cycle `φ = (φ₀, φ₁, …)` is
Poincaré if and only if the duality map of `φ₀` is a quasi-isomorphism. -/
theorem isPoincare_homologyπ_iff_quasiIso {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] [Module.Projective R M]
    (z : (J.symmetricPairingComplex K).cycles n) :
    IsPoincare (((J.symmetricPairingComplex K).homologyπ n).hom z) ↔
      QuasiIso (J.dualityMap K K n
        ((cyclesMap ((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)) n).hom z)) := by
  rw [isPoincare_iff, symmetricPairingHomologyπ_homologyπ,
    isNonsingularPairing_homologyπ_iff_quasiIso ha hb]

/-- On a complex with zero differential, the class of a cycle `φ = (φ₀, φ₁, …)` is Poincaré if and
only if each component `K_p → D(K_q)` of `φ₀` is bijective. -/
theorem isPoincare_homologyπ_iff_bijective (hK : ∀ i j, K.d i j = 0)
    (z : (J.symmetricPairingComplex K).cycles n) :
    IsPoincare (((J.symmetricPairingComplex K).homologyπ n).hom z) ↔
      ∀ p q (h : p + q + n = 0), Function.Bijective
        ((((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)).f n).hom
            (((J.symmetricPairingComplex K).iCycles n).hom z) p q ⟨h⟩) := by
  rw [isPoincare_iff, symmetricPairingHomologyπ_homologyπ,
    isNonsingularPairing_homologyπ_iff_bijective hK hK, addCommGrpCat_iCycles_cyclesMap_apply]

/-- **Degree zero.** On a complex concentrated in degree zero, the class of a cycle `φ` of degree
zero, with components `(φ₀, φ₁, …)`, is Poincaré if and only if the form
`φ₀ : K₀ → D(K₀)` is nonsingular, that is, bijective. -/
theorem isPoincare_homologyπ_iff_bijective_zero (hK : ∀ i, i ≠ 0 → IsZero (K.X i))
    (z : (J.symmetricPairingComplex K).cycles 0) :
    IsPoincare (((J.symmetricPairingComplex K).homologyπ 0).hom z) ↔
      Function.Bijective
        ((((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)).f 0).hom
            (((J.symmetricPairingComplex K).iCycles 0).hom z) 0 0 ⟨by simp⟩) := by
  have hd (i j : ℤ) : K.d i j = 0 := by
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · exact K.shape _ _ (by simp)
      · exact (hK j hj).eq_of_tgt _ _
    · exact (hK i hi).eq_of_src _ _
  rw [isPoincare_homologyπ_iff_bijective hd]
  refine ⟨fun h ↦ h 0 0 _, fun h p q hpq ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · obtain rfl : q = 0 := by omega
    exact h
  · have := ModuleCat.subsingleton_of_isZero (hK p hp)
    have := ModuleCat.subsingleton_of_isZero (hK q (by omega))
    have : Subsingleton (J.FormDual (K.X q)) := .of_zeroHomClass
    exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-! ### Symmetric Poincaré complexes -/

variable (J) in
/-- An **`n`-dimensional symmetric Poincaré complex** with coefficients in `J`: a chain complex `C`
of finitely generated projective modules concentrated in degrees `0, …, n`, with a symmetric
structure `q ∈ H_n(Hom_R(DC, DDC)^{hC₂})` satisfying the Poincaré condition. -/
structure SymmetricPoincareComplex (n : ℕ) where
  /-- The underlying chain complex `C`. -/
  complex : ChainComplex (ModuleCat.{v} R) ℤ
  /-- `C` is concentrated in degrees `0, …, n`. -/
  isZero_X (i : ℤ) (hi : i < 0 ∨ (n : ℤ) < i) : IsZero (complex.X i)
  /-- The terms of `C` are finitely generated. -/
  finite (i : ℤ) : Module.Finite R (complex.X i)
  /-- The terms of `C` are projective. -/
  projective (i : ℤ) : Module.Projective R (complex.X i)
  /-- The symmetric structure on `C`. -/
  form : (J.symmetricPairingComplex (J.formDualComplex complex)).homology n
  /-- The duality map `DC ⟶ DDC⟦-n⟧` is a homotopy equivalence. -/
  isPoincare : IsPoincare form

namespace SymmetricPoincareComplex

attribute [instance] finite projective

variable {n : ℕ} (X Y : J.SymmetricPoincareComplex n)

variable (J n) in
/-- The **zero** symmetric Poincaré complex. -/
@[expose] def zero : J.SymmetricPoincareComplex n where
  complex := HomologicalComplex.zero
  isZero_X _ _ := isZero_zero _
  finite _ := by
    have := ModuleCat.subsingleton_of_isZero (isZero_zero (ModuleCat.{v} R))
    exact inferInstanceAs (Module.Finite R (0 : ModuleCat.{v} R))
  projective _ := by
    have := ModuleCat.subsingleton_of_isZero (isZero_zero (ModuleCat.{v} R))
    exact inferInstanceAs (Module.Projective R (0 : ModuleCat.{v} R))
  form := 0
  isPoincare := by
    exact isPoincare_of_isZero (isZero_formDualComplex HomologicalComplex.isZero_zero) _

/-- The underlying complex of the zero Poincaré complex is zero. -/
theorem isZero_zero_complex : IsZero (zero J n).complex :=
  HomologicalComplex.isZero_zero

/-- The symmetric structure of the zero Poincaré complex is zero. -/
@[simp]
theorem zero_form : (zero J n).form = 0 :=
  rfl

/-- The **negative** `(C, -q)` of a symmetric Poincaré complex `(C, q)`. -/
@[expose] def neg : J.SymmetricPoincareComplex n where
  __ := X
  form := -X.form
  isPoincare := by exact (isPoincare_neg_iff _).2 X.isPoincare

/-- Negation does not change the underlying complex. -/
@[simp]
theorem neg_complex : X.neg.complex = X.complex :=
  rfl

/-- Negation negates the symmetric structure. -/
@[simp]
theorem neg_form : X.neg.form = -X.form :=
  rfl

/-- Negating a symmetric Poincaré complex twice gives it back. -/
@[simp]
protected theorem neg_neg : X.neg.neg = X := by
  obtain ⟨C, _, _, _, q, _⟩ := X
  exact congr(mk C _ _ _ $(_root_.neg_neg q) _)

/-- The **orthogonal sum** `(C ⊞ C', q ⊞ q')` of two symmetric Poincaré complexes `(C, q)` and
`(C', q')`. Its symmetric structure is the sum of the images of `q` and `q'` under the injections of
the biproduct. -/
@[expose] def orthogonalSum : J.SymmetricPoincareComplex n where
  complex := X.complex ⊞ Y.complex
  isZero_X i hi := by
    exact ((biprod_isZero_iff _ _).2 ⟨X.isZero_X i hi, Y.isZero_X i hi⟩).of_iso
      (biprodXIso X.complex Y.complex i)
  finite i := by
    exact .equiv (M := X.complex.X i × Y.complex.X i)
      (biprodXIso X.complex Y.complex i ≪≫ ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv
  projective i := by
    exact .of_equiv (M := X.complex.X i × Y.complex.X i)
      (biprodXIso X.complex Y.complex i ≪≫ ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv
  form :=
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom X.form +
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom Y.form
  isPoincare := by
    exact (isPoincare_add_iff (J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit _ _))
      _ _).2 ⟨X.isPoincare, Y.isPoincare⟩

/-- The underlying complex of an orthogonal sum is the biproduct. -/
@[simp]
theorem orthogonalSum_complex : (X.orthogonalSum Y).complex = (X.complex ⊞ Y.complex) :=
  rfl

/-- The symmetric structure of an orthogonal sum is the sum of the images of the two structures. -/
theorem orthogonalSum_form : (X.orthogonalSum Y).form =
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom X.form +
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom Y.form :=
  rfl

/-- **Poincaré duality.** If the second action of `J` identifies `R` with `End_R(M)`, for instance
if `J` is invertible, a symmetric Poincaré complex `C` of dimension `n` has a duality isomorphism
`DC ≅ C⟦-n⟧` in the homotopy category. It is the inverse of the bidual map after the duality map
`DC ⟶ DDC⟦-n⟧` of the symmetric structure (`dualityIso_hom_comp`). -/
def dualityIso (h : Function.Bijective J.secondAction) :
    (HomotopyCategory.quotient _ _).obj
        ((J.formDualComplex X.complex).restriction embeddingUpIntDownInt) ≅
      (HomotopyCategory.quotient _ _).obj
        ((X.complex.restriction embeddingUpIntDownInt)⟦-(n : ℤ)⟧) :=
  have := J.isIso_formDualComplexEval (K := X.complex) h
  have : IsIso (J.pairingHomologyEquiv _ _ n (J.symmetricPairingHomologyπ _ n X.form)) :=
    X.isPoincare
  asIso (J.pairingHomologyEquiv _ _ n (J.symmetricPairingHomologyπ _ n X.form)) ≪≫
    ((HomotopyCategory.quotient _ _).mapIso ((shiftFunctor _ (-(n : ℤ))).mapIso
      ((embeddingUpIntDownInt.restrictionFunctor _).mapIso
        (asIso (J.formDualComplexEval X.complex))))).symm

/-- The duality isomorphism followed by the bidual map `C⟦-n⟧ ⟶ DDC⟦-n⟧` is the homotopy class of
the duality map of the symmetric structure. -/
theorem dualityIso_hom_comp (h : Function.Bijective J.secondAction) :
    (X.dualityIso h).hom ≫ (HomotopyCategory.quotient _ _).map
        ((restrictionMap (J.formDualComplexEval X.complex) embeddingUpIntDownInt)⟦-(n : ℤ)⟧') =
      J.pairingHomologyEquiv _ _ n (J.symmetricPairingHomologyπ _ n X.form) := by
  dsimp only [dualityIso, Iso.trans_hom]
  rw [Category.assoc]
  exact (congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _)

end SymmetricPoincareComplex

end TauCeti.ModuleWithInvolution
