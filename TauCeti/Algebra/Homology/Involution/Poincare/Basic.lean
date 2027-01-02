/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import TauCeti.Algebra.Homology.Involution.DualityMap
import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.Embedding.Restriction.Homotopy
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
import TauCeti.Algebra.Homology.ModuleCat.Biprod
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.CategoryTheory.Preadditive.IsIso

/-!
# Symmetric Poincaré complexes

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. An `n`-dimensional symmetric structure on a chain complex `C` of
finitely generated projective modules is a class `q ∈ H_n(Hom_R(DC, DDC)^{hC₂})`, the homology of
`TauCeti.ModuleWithInvolution.symmetricPairingComplex` at `DC`. It is a **Poincaré structure** when
the underlying class in `H_n(Hom_R(DC, DDC))` is represented by a homotopy equivalence
`DC ⟶ DDC[-n]`. When the bidual map `C ⟶ DDC` is an isomorphism, for instance when the second
action of `J` identifies `R` with `End_R(M)`, this is Ranicki's condition that `C^(n-*) → C` be a
homotopy equivalence (`TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.dualityIso`).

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
* `TauCeti.ModuleWithInvolution.IsPoincare`: the Poincaré condition for a symmetric class.
* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex`: the `n`-dimensional symmetric Poincaré
  complexes, with their zero object, negatives and orthogonal sums.

## Main results

* `TauCeti.ModuleWithInvolution.IsNonsingularPairing.exists_d_eq`: nonsingularity on elements. The
  relative cycles of the duality map of a nonsingular class are relative boundaries.
* `TauCeti.ModuleWithInvolution.isNonsingularPairing_homologyπ_iff_quasiIso_of_projective`: for
  bounded complexes of finitely generated projective modules, with projective coefficient module
  `M`, the duality map need only be a quasi-isomorphism.
* `TauCeti.ModuleWithInvolution.isNonsingularPairing_homologyπ_iff_bijective_of_isZero_X`: for
  complexes concentrated in degree zero, a class of pairings of degree zero is nonsingular if and
  only if its component `K₀ → D(L₀)` is bijective.
* `TauCeti.ModuleWithInvolution.isNonsingularPairing_iff_of_isBilimit`: a class of pairings of
  biproducts whose off-diagonal components vanish is nonsingular if and only if its diagonal
  components are.
* `TauCeti.ModuleWithInvolution.isNonsingularPairing_of_splitting`: for compatible pairings
  of degreewise split sequences, if those of the first terms and of the middle terms are
  nonsingular, then so is that of the third terms.
* `TauCeti.ModuleWithInvolution.isPoincare_homologyMap_iff`: homotopy invariance.
* `TauCeti.ModuleWithInvolution.isPoincare_orthogonalSum_iff`: an orthogonal sum is Poincaré if and
  only if both summands are.
* `TauCeti.ModuleWithInvolution.isPoincare_homologyπ_iff_bijective_of_isZero_X`: on a complex
  concentrated in degree zero, a symmetric class of degree zero is Poincaré if and only if its form
  `K₀ → D(K₀)` is bijective.

## Implementation notes

`CochainComplex.SymmetricStructure` consists of the strictly symmetric pairings on a cochain complex
over a commutative ring, and its Poincaré condition asks for a quasi-isomorphism. Here the symmetry
is up to coherent homotopy and the coefficients are an arbitrary module with involution.

`TauCeti.ModuleWithInvolution.symmetricStructureGroup` is the homology of `Hom_R(DC, C)^{hC₂}`, for
complexes `C` whose bidual map is an isomorphism. The complexes of pairings used here, on which the
Wu class (`TauCeti.ModuleWithInvolution.wuClass`) is defined, need no such hypothesis.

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

/-- **Nonsingular pairings on elements.** Let `z` be a cycle of degree `n` of pairings of `K` with
`L` whose class is nonsingular. If `x` is a cycle of `K` of degree `p` and `y` is a functional on
`L_(q - 1)`, with `p + q + n = 0`, such that `z(x, v) = y(d v)` for all `v`, then there are an
element `u` of `K` of degree `p + 1` and a functional `w` on `L_(q - 2)` with `d u = x` and
`y(v) = (-1)ᵖ z(u, v) + w(d v)` for all `v`. -/
theorem IsNonsingularPairing.exists_d_eq {z : (J.pairingComplex K L).cycles n}
    (hz : IsNonsingularPairing (((J.pairingComplex K L).homologyπ n).hom z)) {p p' q q' q'' : ℤ}
    (hp : p + 1 = p') (hq : q' + 1 = q) (hq' : q'' + 1 = q') (h : p + q + n = 0) {x : K.X p}
    (hx : (K.d p (p - 1)).hom x = 0) {y : J.FormDual (L.X q')}
    (hy : ∀ v, ((J.pairingComplex K L).iCycles n).hom z p q ⟨h⟩ x v = y ((L.d q q').hom v)) :
    ∃ u : K.X p', (K.d p' p).hom u = x ∧ ∃ w : J.FormDual (L.X q''), ∀ v,
      y v = p.negOnePow • ((J.pairingComplex K L).iCycles n).hom z p' q' ⟨by omega⟩ u v +
        w ((L.d q' q'').hom v) := by
  obtain ⟨e, he⟩ := (isNonsingularPairing_homologyπ_iff z).1 hz
  let F := J.dualityMap K L n z
  have : QuasiIso F := by rw [← show e.hom = F from he]; infer_instance
  -- The duality map is a map of cochain complexes.
  obtain ⟨a, rfl⟩ : ∃ a, p = -a := ⟨-p, by omega⟩
  obtain rfl : p' = -(a - 1) := by omega
  obtain rfl : q = -(-(a + -n)) := by omega
  obtain rfl : q' = -(-(a - 1 + -n)) := by omega
  obtain rfl : q'' = -(-(a - 1 - 1 + -n)) := by omega
  -- By definition `embeddingUpIntDownInt.f b = -b`, so the term of `K.restriction _` in degree `b`
  -- is `K_(-b)`, with the differential of `K`, and `D.X b` is `J.FormDual (L.X (-(-(b + -n))))`.
  -- The ascriptions `show J.FormDual _ from _` below use this.
  let D := ((J.formDualComplex L).restriction embeddingUpIntDownInt)⟦-n⟧
  have hd (b c : ℤ) (f : J.FormDual (L.X (-(-(b + -n))))) (v : L.X (-(-(c + -n)))) :
      (show J.FormDual (L.X (-(-(c + -n)))) from (D.d b c).hom f) v =
        (b + 1).negOnePow • f ((L.d _ _).hom v) := by
    have hs : (b + 1).negOnePow = (-n).negOnePow * (-(b + -n) + 1).negOnePow := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨b, by ring⟩
    simp [D, CochainComplex.shiftFunctor_obj_d', Units.smul_def, hs, smul_smul]
  have hx' : ((K.restriction embeddingUpIntDownInt).d a (a + 1)).hom x = 0 := by
    rw [show -a - 1 = -(a + 1) by ring] at hx
    exact hx -- the differential of the restriction is that of `K`, by definition
  have hF' (b : ℤ) (u : K.X (-b)) (v : L.X (-(-(b + -n)))) :
      (show J.FormDual (L.X (-(-(b + -n)))) from (F.f b).hom u) v =
        ((J.pairingComplex K L).iCycles n).hom z (-b) (-(-(b + -n))) ⟨by omega⟩ u v := by
    simp [F]
  -- The relative cycle `(x, (-1)ᵃ y)` is a relative boundary.
  let Y : D.X (a - 1) := (show J.FormDual (L.X (-(-(a - 1 + -n)))) from (a.negOnePow : ℤ) • y)
  obtain ⟨u, hu, (w : J.FormDual (L.X (-(-(a - 1 - 1 + -n))))), hw⟩ :=
    moduleCat_exists_d_eq_of_quasiIsoAt F (h := a - 1 - 1) (i := a - 1) (j := a) (k := a + 1)
      (by simp) (by simp) (by simp) hx' (y := Y) <|
      FormDual.ext (J := J) fun v ↦ by
        rw [hd, hF', hy, sub_add_cancel]
        simp [Y, Units.smul_def, smul_smul, ← Units.val_mul]
  refine ⟨u, hu, (a.negOnePow : ℤ) • ((a - 1 - 1 + 1).negOnePow : ℤ) • w, fun v ↦ ?_⟩
  have hv : ((J.pairingComplex K L).iCycles n).hom z (-(a - 1)) (-(-(a - 1 + -n))) ⟨by omega⟩ u v +
      (a - 1 - 1 + 1).negOnePow • w ((L.d _ _).hom v) = (a.negOnePow : ℤ) • y v := by
    rw [← hF', ← hd]
    exact congr((show J.FormDual (L.X (-(-(a - 1 + -n)))) from $hw) v)
  have hs : ((a.negOnePow : ℤ) * a.negOnePow : ℤ) = 1 := by simp [← Units.val_mul]
  simp only [Int.negOnePow_neg, Units.smul_def, _root_.smul_apply] at hv ⊢
  linear_combination (norm := module) -(a.negOnePow : ℤ) • hv - hs • y v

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
      (restrictionMap e₁.hom embeddingUpIntDownInt)) := by
    simpa using
      (HomotopyCategory.isoOfHomotopyEquiv (e₁.restriction embeddingUpIntDownInt)).isIso_hom
  have h₂ : IsIso ((HomotopyCategory.quotient _ _).map
      ((restrictionMap (J.formDualComplexMap e₂.hom) embeddingUpIntDownInt)⟦-n⟧')) := by
    simpa using (HomotopyCategory.isoOfHomotopyEquiv
      (((e₂.formDualComplex J).restriction embeddingUpIntDownInt).shift (-n))).isIso_hom
  rw [isNonsingularPairing_iff, isNonsingularPairing_iff,
    pairingHomologyEquiv_homologyMap_pairingComplexMap, isIso_comp_left_iff, isIso_comp_right_iff]

/-- **Orthogonal sums.** Let `K` be the biproduct of `K₁` and `K₂`, and `L` that of `L₁` and `L₂`.
The orthogonal sum of a class of pairings of `K₁` with `L₁` and one of `K₂` with `L₂` is nonsingular
if and only if both are. -/
theorem isNonsingularPairing_orthogonalSum_iff {b : BinaryBicone K₁ K₂} (hb : b.IsBilimit)
    {b' : BinaryBicone L₁ L₂} (hb' : b'.IsBilimit) (c₁ : (J.pairingComplex K₁ L₁).homology n)
    (c₂ : (J.pairingComplex K₂ L₂).homology n) :
    IsNonsingularPairing ((homologyMap (J.pairingComplexMap b.fst b'.fst) n).hom c₁ +
        (homologyMap (J.pairingComplexMap b.snd b'.snd) n).hom c₂) ↔
      IsNonsingularPairing c₁ ∧ IsNonsingularPairing c₂ := by
  let F := embeddingUpIntDownInt.restrictionFunctor (ModuleCat.{v} R) ⋙
    HomotopyCategory.quotient _ _
  let F' := embeddingUpIntDownInt.restrictionFunctor (ModuleCat.{v} R) ⋙
    shiftFunctor _ (-n) ⋙ HomotopyCategory.quotient _ _
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have := preservesBinaryBiproducts_of_preservesBiproducts F'
  rw [isNonsingularPairing_iff, isNonsingularPairing_iff, isNonsingularPairing_iff, map_add,
    pairingHomologyEquiv_homologyMap_pairingComplexMap,
    pairingHomologyEquiv_homologyMap_pairingComplexMap]
  -- Dualizing exchanges the injections and the projections of the biproduct.
  simpa only [F, F', Functor.comp_obj, Functor.comp_map, Embedding.restrictionFunctor_obj,
    Embedding.restrictionFunctor_map, Functor.mapBinaryBicone_pt, Functor.mapBinaryBicone_fst,
    Functor.mapBinaryBicone_snd, Functor.mapBinaryBicone_inl, Functor.mapBinaryBicone_inr,
    formDualComplexBicone_pt, formDualComplexBicone_inl, formDualComplexBicone_inr] using
      Preadditive.isIso_add_iff_of_isBilimit (isBinaryBilimitOfPreserves F hb)
        (isBinaryBilimitOfPreserves F' (J.isBilimitFormDualComplexBicone hb'))
        (J.pairingHomologyEquiv K₁ L₁ n c₁) (J.pairingHomologyEquiv K₂ L₂ n c₂)

/-- **Block diagonal pairings.** Let `K` be the biproduct of `K₁` and `K₂`, and `L` that of `L₁` and
`L₂`. If a class of pairings of `K` with `L` restricts to zero on `K₁` and `L₂` and on `K₂` and
`L₁`, then it is nonsingular if and only if its restrictions to `K₁` and `L₁` and to `K₂` and `L₂`
are. -/
theorem isNonsingularPairing_iff_of_isBilimit {b : BinaryBicone K₁ K₂} (hb : b.IsBilimit)
    {b' : BinaryBicone L₁ L₂} (hb' : b'.IsBilimit) (c : (J.pairingComplex b.pt b'.pt).homology n)
    (h₁₂ : (homologyMap (J.pairingComplexMap b.inl b'.inr) n).hom c = 0)
    (h₂₁ : (homologyMap (J.pairingComplexMap b.inr b'.inl) n).hom c = 0) :
    IsNonsingularPairing c ↔
      IsNonsingularPairing ((homologyMap (J.pairingComplexMap b.inl b'.inl) n).hom c) ∧
        IsNonsingularPairing ((homologyMap (J.pairingComplexMap b.inr b'.inr) n).hom c) := by
  rw [← isNonsingularPairing_orthogonalSum_iff hb hb']
  -- Expand the pullback of `c` along the identities, which are `fst ≫ inl + snd ≫ inr`.
  have h : (homologyMap (J.pairingComplexMap (b.fst ≫ b.inl + b.snd ≫ b.inr)
      (b'.fst ≫ b'.inl + b'.snd ≫ b'.inr)) n).hom c = c := by
    rw [IsBilimit.binary_total hb, IsBilimit.binary_total hb', pairingComplexMap_id]
    simp
  simp only [pairingComplexMap_add_left, pairingComplexMap_add_right, pairingComplexMap_comp,
    homologyMap_add, homologyMap_comp, AddCommGrpCat.hom_add, _root_.add_apply,
    AddCommGrpCat.comp_apply, h₁₂, h₂₁, map_zero, add_zero, zero_add] at h
  rw [h]

/-- **Nonsingular pairings of degreewise split sequences.** Let `X₁ ⟶ X₂ ⟶ X₃` and `Y₁ ⟶ Y₂ ⟶ Y₃` be
degreewise split sequences of chain complexes. Let `z₁`, `z₂` and `z₃` be cycles of pairings of `X₁`
with `Y₃`, of `X₂` with `Y₂` and of `X₃` with `Y₁` which agree on `X₁` and `Y₂`, and on `X₂` and
`Y₁`. If the classes of `z₁` and `z₂` are nonsingular, then so is that of `z₃`. -/
theorem isNonsingularPairing_of_splitting {S S' : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ)}
    (σ : ∀ i, (S.map (eval _ _ i)).Splitting) (σ' : ∀ i, (S'.map (eval _ _ i)).Splitting)
    (z₁ : (J.pairingComplex S.X₁ S'.X₃).cycles n) (z₂ : (J.pairingComplex S.X₂ S'.X₂).cycles n)
    (z₃ : (J.pairingComplex S.X₃ S'.X₁).cycles n)
    (h₁₂ : (cyclesMap (J.pairingComplexMap (𝟙 S.X₁) S'.g) n).hom z₁ =
      (cyclesMap (J.pairingComplexMap S.f (𝟙 S'.X₂)) n).hom z₂)
    (h₂₃ : (cyclesMap (J.pairingComplexMap (𝟙 S.X₂) S'.f) n).hom z₂ =
      (cyclesMap (J.pairingComplexMap S.g (𝟙 S'.X₁)) n).hom z₃)
    (h₁ : IsNonsingularPairing (((J.pairingComplex S.X₁ S'.X₃).homologyπ n).hom z₁))
    (h₂ : IsNonsingularPairing (((J.pairingComplex S.X₂ S'.X₂).homologyπ n).hom z₂)) :
    IsNonsingularPairing (((J.pairingComplex S.X₃ S'.X₁).homologyπ n).hom z₃) := by
  rw [isNonsingularPairing_homologyπ_iff] at *
  let F := embeddingUpIntDownInt.restrictionFunctor (ModuleCat.{v} R)
  have h₁₂' := congrArg (J.dualityMap S.X₁ S'.X₂ n) h₁₂
  have h₂₃' := congrArg (J.dualityMap S.X₂ S'.X₁ n) h₂₃
  simp only [dualityMap_cyclesMap, restrictionMap_id, formDualComplexMap_id, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id] at h₁₂' h₂₃'
  exact CochainComplex.homotopyEquivalences_τ₃_of_splitting
    (S₁ := S.map F) (S₂ := ((S'.op.map J.formDualComplexFunctor).map F).map (shiftFunctor _ (-n)))
    { τ₁ := J.dualityMap S.X₁ S'.X₃ n z₁
      τ₂ := J.dualityMap S.X₂ S'.X₂ n z₂
      τ₃ := J.dualityMap S.X₃ S'.X₁ n z₃
      comm₁₂ := by simpa [F] using h₁₂'
      comm₂₃ := by simpa [F] using h₂₃' }
    (embeddingUpIntDownInt.splittingRestriction σ)
    (fun i ↦ (embeddingUpIntDownInt.splittingRestriction (J.formDualComplexSplitting σ')
      (-n + i)).ofIso (ShortComplex.mapNatIso _ (CochainComplex.shiftEval _ (-n) i _ rfl).symm))
    h₁ h₂

/-- Every class of pairings of zero complexes is nonsingular. -/
theorem isNonsingularPairing_of_isZero (hK : IsZero K) (hL : IsZero L)
    (c : (J.pairingComplex K L).homology n) : IsNonsingularPairing c := by
  have h {N : ChainComplex (ModuleCat.{v} R) ℤ} (hN : IsZero N) :
      IsZero (N.restriction embeddingUpIntDownInt) := by
    simpa using (embeddingUpIntDownInt.restrictionFunctor (ModuleCat.{v} R)).map_isZero hN
  exact ((HomotopyCategory.quotient _ _).map_isZero (h hK)).isIso
    ((HomotopyCategory.quotient _ _).map_isZero
      ((shiftFunctor _ (-n)).map_isZero (h (isZero_formDualComplex hL)))) _

/-- For complexes with zero differential, a cycle has nonsingular class if and only if each of its
components `K_p → D(L_q)` is bijective. -/
theorem isNonsingularPairing_homologyπ_iff_bijective_of_d_eq_zero (hK : ∀ i j, K.d i j = 0)
    (hL : ∀ i j, L.d i j = 0) (z : (J.pairingComplex K L).cycles n) :
    IsNonsingularPairing (((J.pairingComplex K L).homologyπ n).hom z) ↔
      ∀ p q (h : p + q + n = 0),
        Function.Bijective (((J.pairingComplex K L).iCycles n).hom z p q ⟨h⟩) := by
  rw [isNonsingularPairing_homologyπ_iff, homotopyEquivalences_iff_isIso_f_of_d_eq_zero _
    (fun i j ↦ by simp [hK]) (fun i j ↦ by simp [CochainComplex.shiftFunctor_obj_d', hL])]
  have hf (p : ℤ) : IsIso ((J.dualityMap K L n z).f p) ↔ Function.Bijective
      (((J.pairingComplex K L).iCycles n).hom z (-p) (-(-(p + -n))) ⟨by omega⟩) := by
    rw [dualityMap_f, ConcreteCategory.isIso_iff_bijective]
    simp
  simp only [hf]
  refine ⟨fun h p q hpq ↦ ?_, fun h p ↦ h _ _ _⟩
  have key' {a b : ℤ} (ha : a = p) (hb : b = q) (hab : a + b + n = 0)
      (h' : Function.Bijective (((J.pairingComplex K L).iCycles n).hom z a b ⟨hab⟩)) :
      Function.Bijective (((J.pairingComplex K L).iCycles n).hom z p q ⟨hpq⟩) := by
    subst ha hb
    exact h'
  exact key' (neg_neg p) (by omega) _ (h (-p))

/-- For complexes concentrated in degree zero, a cycle of degree zero has nonsingular class if and
only if its component `K₀ → D(L₀)` is bijective. -/
theorem isNonsingularPairing_homologyπ_iff_bijective_of_isZero_X (hK : ∀ i, i ≠ 0 → IsZero (K.X i))
    (hL : ∀ i, i ≠ 0 → IsZero (L.X i)) (z : (J.pairingComplex K L).cycles 0) :
    IsNonsingularPairing (((J.pairingComplex K L).homologyπ 0).hom z) ↔
      Function.Bijective (((J.pairingComplex K L).iCycles 0).hom z 0 0 ⟨by simp⟩) := by
  have hd {N : ChainComplex (ModuleCat.{v} R) ℤ} (hN : ∀ i, i ≠ 0 → IsZero (N.X i)) (i j : ℤ) :
      N.d i j = 0 := by
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · exact N.shape _ _ (by simp)
      · exact (hN j hj).eq_of_tgt _ _
    · exact (hN i hi).eq_of_src _ _
  rw [isNonsingularPairing_homologyπ_iff_bijective_of_d_eq_zero (hd hK) (hd hL)]
  refine ⟨fun h ↦ h 0 0 _, fun h p q hpq ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · obtain rfl : q = 0 := by omega
    exact h
  · have := ModuleCat.subsingleton_of_isZero (hK p hp)
    have := ModuleCat.subsingleton_of_isZero (hL q (by omega))
    have : Subsingleton (J.FormDual (L.X q)) := .of_zeroHomClass
    exact Function.bijective_of_subsingleton' _

/-- **The Poincaré condition may be tested on homology.** If `K` and `L` consist of projective
modules, `K` is bounded below, `L` is bounded above with finitely generated terms and the
coefficient module is projective, then the class of a cycle is nonsingular if and only if its
duality map is a quasi-isomorphism. -/
theorem isNonsingularPairing_homologyπ_iff_quasiIso_of_projective {a b : ℤ}
    (hK : ∀ i < a, IsZero (K.X i)) (hL : ∀ i, b < i → IsZero (L.X i))
    [∀ i, Module.Projective R (K.X i)] [∀ i, Module.Finite R (L.X i)]
    [∀ i, Module.Projective R (L.X i)] [Module.Projective R M]
    (z : (J.pairingComplex K L).cycles n) :
    IsNonsingularPairing (((J.pairingComplex K L).homologyπ n).hom z) ↔
      QuasiIso (J.dualityMap K L n z) := by
  -- Both `K` and `DL` are bounded below complexes of projective modules, hence K-projective.
  have := K.isKProjective_restriction_of_projective a hK
  have := (J.formDualComplex L).isKProjective_restriction_of_projective (-b)
    fun i hi ↦ isZero_formDualComplex_X L (hL (-i) (by omega))
  rw [isNonsingularPairing_homologyπ_iff, CochainComplex.IsKProjective.quasiIso_iff]

/-! ### The Poincaré condition -/

/-- The **Poincaré condition**: a symmetric class of degree `n` on `K` is Poincaré if its underlying
class of pairings is nonsingular, so that its duality map `K ⟶ DK⟦-n⟧` is a homotopy equivalence.
For `K = DC` this is the condition for a symmetric structure on `C`. -/
def IsPoincare (q : (J.symmetricPairingComplex K).homology n) : Prop :=
  IsNonsingularPairing (J.symmetricPairingHomologyForget K n q)

/-- The Poincaré condition in terms of the underlying class of pairings. -/
theorem isPoincare_iff (q : (J.symmetricPairingComplex K).homology n) :
    IsPoincare q ↔ IsNonsingularPairing (J.symmetricPairingHomologyForget K n q) :=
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
  rw [isPoincare_iff, symmetricPairingHomologyForget_homologyMap,
    isNonsingularPairing_homologyMap_iff, isPoincare_iff]

/-- **Homotopy invariance of the Poincaré condition**, for the symmetric structure induced on `L` by
one on `K` along a homotopy equivalence `K ≃ L`. -/
theorem isPoincare_homologyMap_formDualComplexMap_iff (e : HomotopyEquiv K L)
    (q : (J.symmetricPairingComplex (J.formDualComplex K)).homology n) :
    IsPoincare ((homologyMap
      (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) n).hom q) ↔ IsPoincare q := by
  simpa using isPoincare_homologyMap_iff (e.formDualComplex J) q

/-- **Orthogonal sums.** The orthogonal sum of two symmetric classes, on a biproduct of `K₁` and
`K₂`, is Poincaré if and only if both are. -/
theorem isPoincare_orthogonalSum_iff {b : BinaryBicone K₁ K₂} (hb : b.IsBilimit)
    (q₁ : (J.symmetricPairingComplex K₁).homology n)
    (q₂ : (J.symmetricPairingComplex K₂).homology n) :
    IsPoincare ((homologyMap (J.symmetricPairingComplexMap b.fst) n).hom q₁ +
        (homologyMap (J.symmetricPairingComplexMap b.snd) n).hom q₂) ↔
      IsPoincare q₁ ∧ IsPoincare q₂ := by
  rw [isPoincare_iff, map_add, symmetricPairingHomologyForget_homologyMap,
    symmetricPairingHomologyForget_homologyMap, isNonsingularPairing_orthogonalSum_iff hb hb,
    isPoincare_iff, isPoincare_iff]

/-- Every symmetric class on a zero complex is Poincaré. -/
theorem isPoincare_of_isZero (hK : IsZero K) (q : (J.symmetricPairingComplex K).homology n) :
    IsPoincare q :=
  isNonsingularPairing_of_isZero hK hK _

/-- **The Poincaré condition may be tested on homology.** On a bounded complex of finitely generated
projective modules, with projective coefficient module, the class of a cycle `φ = (φ₀, φ₁, …)` is
Poincaré if and only if the duality map of `φ₀` is a quasi-isomorphism. -/
theorem isPoincare_homologyπ_iff_quasiIso_of_projective {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] [Module.Projective R M]
    (z : (J.symmetricPairingComplex K).cycles n) :
    IsPoincare (((J.symmetricPairingComplex K).homologyπ n).hom z) ↔
      QuasiIso (J.dualityMap K K n
        ((cyclesMap ((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)) n).hom z)) := by
  rw [isPoincare_iff, symmetricPairingHomologyForget_homologyπ,
    isNonsingularPairing_homologyπ_iff_quasiIso_of_projective ha hb]

/-- On a complex with zero differential, the class of a cycle `φ = (φ₀, φ₁, …)` is Poincaré if and
only if each component `K_p → D(K_q)` of `φ₀` is bijective. -/
theorem isPoincare_homologyπ_iff_bijective_of_d_eq_zero (hK : ∀ i j, K.d i j = 0)
    (z : (J.symmetricPairingComplex K).cycles n) :
    IsPoincare (((J.symmetricPairingComplex K).homologyπ n).hom z) ↔
      ∀ p q (h : p + q + n = 0), Function.Bijective
        ((((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)).f n).hom
            (((J.symmetricPairingComplex K).iCycles n).hom z) p q ⟨h⟩) := by
  rw [isPoincare_iff, symmetricPairingHomologyForget_homologyπ,
    isNonsingularPairing_homologyπ_iff_bijective_of_d_eq_zero hK hK,
    addCommGrpCat_iCycles_cyclesMap_apply]

/-- **Degree zero.** On a complex concentrated in degree zero, the class of a cycle `φ` of degree
zero, with components `(φ₀, φ₁, …)`, is Poincaré if and only if the form
`φ₀ : K₀ → D(K₀)` is nonsingular, that is, bijective. -/
theorem isPoincare_homologyπ_iff_bijective_of_isZero_X (hK : ∀ i, i ≠ 0 → IsZero (K.X i))
    (z : (J.symmetricPairingComplex K).cycles 0) :
    IsPoincare (((J.symmetricPairingComplex K).homologyπ 0).hom z) ↔
      Function.Bijective
        ((((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)).f 0).hom
            (((J.symmetricPairingComplex K).iCycles 0).hom z) 0 0 ⟨by simp⟩) := by
  rw [isPoincare_iff, symmetricPairingHomologyForget_homologyπ,
    isNonsingularPairing_homologyπ_iff_bijective_of_isZero_X hK hK,
    addCommGrpCat_iCycles_cyclesMap_apply]

/-! ### Symmetric Poincaré complexes -/

variable (J) in
/-- An **`n`-dimensional symmetric Poincaré complex** with coefficients in `J`: a chain complex `C`
of finitely generated projective modules concentrated in degrees `0, …, n`, with a symmetric
structure `q ∈ H_n(Hom_R(DC, DDC)^{hC₂})` satisfying the Poincaré condition. -/
@[ext]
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

/-- The **zero** symmetric Poincaré complex. -/
instance instZero : Zero (J.SymmetricPoincareComplex n) where
  zero :=
    have hz (i : ℤ) : IsZero ((HomologicalComplex.zero : ChainComplex (ModuleCat.{v} R) ℤ).X i) :=
      (eval _ (down ℤ) i).map_isZero HomologicalComplex.isZero_zero
    { complex := HomologicalComplex.zero
      isZero_X i _ := hz i
      finite i := by exact ModuleCat.finite_of_isZero (hz i)
      projective i := by
        have := ModuleCat.subsingleton_of_isZero (hz i)
        infer_instance
      form := 0
      isPoincare := by
        exact isPoincare_of_isZero (isZero_formDualComplex HomologicalComplex.isZero_zero) _ }

/-- The underlying complex of the zero Poincaré complex is the zero complex. -/
@[simp]
theorem zero_complex : (0 : J.SymmetricPoincareComplex n).complex = HomologicalComplex.zero :=
  rfl

/-- The symmetric structure of the zero Poincaré complex is zero. -/
@[simp]
theorem zero_form : (0 : J.SymmetricPoincareComplex n).form = 0 :=
  rfl

/-- The **negative** `(C, -q)` of a symmetric Poincaré complex `(C, q)`. -/
instance instNeg : Neg (J.SymmetricPoincareComplex n) where
  neg X :=
    { __ := X
      form := -X.form
      isPoincare := by exact (isPoincare_neg_iff _).2 X.isPoincare }

/-- Negation does not change the underlying complex. -/
@[simp]
theorem neg_complex : (-X).complex = X.complex :=
  rfl

/-- Negation negates the symmetric structure. -/
@[simp]
theorem neg_form : (-X).form = -X.form :=
  rfl

/-- Negating a symmetric Poincaré complex twice gives it back. -/
instance : InvolutiveNeg (J.SymmetricPoincareComplex n) where
  neg_neg X := SymmetricPoincareComplex.ext rfl (heq_of_eq (neg_neg X.form))

/-- The **orthogonal sum** `(C ⊞ C', q ⊞ q')` of two symmetric Poincaré complexes `(C, q)` and
`(C', q')`. Its symmetric structure is the sum of the images of `q` and `q'` under the injections of
the biproduct. -/
-- The body is exposed because the type of `form` depends on `complex`: the lemma computing the
-- symmetric structure could not be stated otherwise. It is implicitly reducible so that morphisms
-- of biproducts are recognised as morphisms of the underlying complexes of orthogonal sums.
@[expose, implicit_reducible] def orthogonalSum : J.SymmetricPoincareComplex n where
  complex := X.complex ⊞ Y.complex
  isZero_X i hi := by
    exact (isZero_X_biprod_iff _ _ i).2 ⟨X.isZero_X i hi, Y.isZero_X i hi⟩
  finite i := by exact finite_X_biprod _ _ i
  projective i := by exact projective_X_biprod _ _ i
  form :=
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom X.form +
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom Y.form
  isPoincare := by
    exact (isPoincare_orthogonalSum_iff
      (J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit _ _)) _ _).2
        ⟨X.isPoincare, Y.isPoincare⟩

/-- The underlying complex of an orthogonal sum is the biproduct. -/
@[simp]
theorem orthogonalSum_complex : (X.orthogonalSum Y).complex = (X.complex ⊞ Y.complex) :=
  rfl

/-- The symmetric structure of an orthogonal sum is the sum of the images of the two structures. -/
@[simp]
theorem orthogonalSum_form : (X.orthogonalSum Y).form =
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom X.form +
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom Y.form :=
  rfl

/-- The pullback of the symmetric structure of an orthogonal sum along `ψ` is the sum of the
pullbacks of the two structures along the components of `ψ`. -/
theorem homologyMap_orthogonalSum_form (ψ : K ⟶ J.formDualComplex (X.complex ⊞ Y.complex)) :
    (homologyMap (J.symmetricPairingComplexMap ψ) n).hom (X.orthogonalSum Y).form =
      (homologyMap (J.symmetricPairingComplexMap
          (ψ ≫ J.formDualComplexMap biprod.inl)) n).hom X.form +
        (homologyMap (J.symmetricPairingComplexMap
          (ψ ≫ J.formDualComplexMap biprod.inr)) n).hom Y.form := by
  rw [orthogonalSum_form]
  simp only [symmetricPairingComplexMap_comp, homologyMap_comp, AddCommGrpCat.comp_apply, map_add]

/-- The transport of the symmetric structure of an orthogonal sum along `ψ` is the sum of the
transports of the two structures along the components of `ψ`. -/
theorem homologyMap_formDualComplexMap_orthogonalSum_form
    {C : ChainComplex (ModuleCat.{v} R) ℤ} (ψ : X.complex ⊞ Y.complex ⟶ C) :
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap ψ)) n).hom
        (X.orthogonalSum Y).form =
      (homologyMap (J.symmetricPairingComplexMap
          (J.formDualComplexMap (biprod.inl ≫ ψ))) n).hom X.form +
        (homologyMap (J.symmetricPairingComplexMap
          (J.formDualComplexMap (biprod.inr ≫ ψ))) n).hom Y.form := by
  rw [homologyMap_orthogonalSum_form, formDualComplexMap_comp, formDualComplexMap_comp]

/-- The pullback of the pairing underlying the symmetric structure of an orthogonal sum along `φ`
and `ψ` is the sum of the pullbacks of the two pairings along the components of `φ` and `ψ`. -/
theorem homologyMap_symmetricPairingHomologyForget_orthogonalSum_form
    (φ : K ⟶ J.formDualComplex (X.complex ⊞ Y.complex))
    (ψ : K' ⟶ J.formDualComplex (X.complex ⊞ Y.complex)) :
    (homologyMap (J.pairingComplexMap φ ψ) n).hom
        (J.symmetricPairingHomologyForget _ n (X.orthogonalSum Y).form) =
      (homologyMap (J.pairingComplexMap (φ ≫ J.formDualComplexMap biprod.inl)
          (ψ ≫ J.formDualComplexMap biprod.inl)) n).hom
            (J.symmetricPairingHomologyForget _ n X.form) +
        (homologyMap (J.pairingComplexMap (φ ≫ J.formDualComplexMap biprod.inr)
          (ψ ≫ J.formDualComplexMap biprod.inr)) n).hom
            (J.symmetricPairingHomologyForget _ n Y.form) := by
  rw [orthogonalSum_form]
  simp only [pairingComplexMap_comp, homologyMap_comp, AddCommGrpCat.comp_apply, map_add,
    symmetricPairingHomologyForget_homologyMap]

/-- The homotopy class of the duality map `DC ⟶ DDC⟦-n⟧` of a symmetric Poincaré complex `C` is an
isomorphism in the homotopy category. -/
instance isIso_pairingHomologyEquiv_form :
    IsIso (J.pairingHomologyEquiv _ _ n (J.symmetricPairingHomologyForget _ n X.form)) :=
  (isNonsingularPairing_iff _).1 ((isPoincare_iff _).1 X.isPoincare)

/-- **Poincaré duality.** A symmetric Poincaré complex `C` of dimension `n` whose bidual map is an
isomorphism has a duality isomorphism `DC ≅ C⟦-n⟧` in the homotopy category. It is the inverse of
the bidual map after the duality map `DC ⟶ DDC⟦-n⟧` of the symmetric structure
(`dualityIso_hom_comp`). The hypothesis holds for every `C` if the second action of `J` identifies
`R` with `End_R(M)` (`TauCeti.ModuleWithInvolution.isIso_formDualComplexEval`), for instance if `J`
is invertible. -/
def dualityIso [IsIso (J.formDualComplexEval X.complex)] :
    (HomotopyCategory.quotient _ _).obj
        ((J.formDualComplex X.complex).restriction embeddingUpIntDownInt) ≅
      (HomotopyCategory.quotient _ _).obj
        ((X.complex.restriction embeddingUpIntDownInt)⟦-(n : ℤ)⟧) :=
  have : IsIso ((HomotopyCategory.quotient _ _).map
      ((restrictionMap (J.formDualComplexEval X.complex) embeddingUpIntDownInt)⟦-(n : ℤ)⟧')) := by
    rw [← Embedding.restrictionFunctor_map]
    infer_instance
  asIso (J.pairingHomologyEquiv _ _ n (J.symmetricPairingHomologyForget _ n X.form)) ≪≫
    (asIso ((HomotopyCategory.quotient _ _).map
      ((restrictionMap (J.formDualComplexEval X.complex) embeddingUpIntDownInt)⟦-(n : ℤ)⟧'))).symm

/-- The duality isomorphism followed by the bidual map `C⟦-n⟧ ⟶ DDC⟦-n⟧` is the homotopy class of
the duality map of the symmetric structure. -/
@[reassoc (attr := simp)]
theorem dualityIso_hom_comp [IsIso (J.formDualComplexEval X.complex)] :
    X.dualityIso.hom ≫ (HomotopyCategory.quotient _ _).map
        ((restrictionMap (J.formDualComplexEval X.complex) embeddingUpIntDownInt)⟦-(n : ℤ)⟧') =
      J.pairingHomologyEquiv _ _ n (J.symmetricPairingHomologyForget _ n X.form) := by
  rw [dualityIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]
  exact asIso_hom _

end SymmetricPoincareComplex

end TauCeti.ModuleWithInvolution
