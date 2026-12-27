/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Geometry.Hodge.BaseChange
public import TauCeti.Geometry.Hodge.Substructure

/-!
# Rational substructures of pure Hodge structures

A rational Hodge substructure is a rational subspace whose complexification is spanned by its
intersections with the Hodge components. This file packages that condition and equips the
complexified subspace with the pure Hodge structure it inherits from the ambient one, so that the
whole `HodgeStructureOn` API applies to it — in particular the Hodge decomposition of the
complexified subspace into its own components is `HodgeStructureOn.isInternal_piece`, not a second
copy of that argument.

Conjugation stability of the complexification is not a field of the structure: it holds for every
rational subspace, by `rationalToComplexSubmodule_conj`. Together with the spanning condition this
exhibits the complexification as a sub-Hodge structure in the sense of
`TauCeti.Hodge.HodgeStructureOn.IsSubstructure`, and the induced conjugation, filtration and
components are read off from that general construction.

The definition follows Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §7.1.2. The
induced structure is what makes a rational Hodge substructure a subobject of a Hodge structure, as
used by the semisimplicity of polarizable rational Hodge structures in
`TauCeti/Geometry/Hodge/Semisimple.lean`.

## Main declarations

* `TauCeti.Hodge.RationalHodgeSubstructure`: a rational subspace split by the Hodge components.
* `TauCeti.Hodge.RationalHodgeSubstructure.isSubstructure`: its complexification is a sub-Hodge
  structure of the ambient pure Hodge structure, so
  `TauCeti.Hodge.HodgeStructureOn.IsSubstructure.hodgeStructure` equips it with the induced pure
  Hodge structure, whose Hodge components are the intersections with the ambient ones.
* `TauCeti.Hodge.RationalHodgeSubstructure.ofIsSubstructure`: conversely, a rational subspace whose
  complexification is a sub-Hodge structure is a rational Hodge substructure.
* `TauCeti.Hodge.RationalHodgeSubstructure.ofRationalMorphismRange` and
  `…ofRationalMorphismKer`: the image and kernel of a rational linear map whose complexification is
  a morphism of pure Hodge structures, as rational Hodge substructures.
* The `Lattice`, `BoundedOrder` and `IsModularLattice` instances: rational Hodge substructures
  form a modular lattice under inclusion.
* `TauCeti.Hodge.RationalHodgeSubstructure.exists_isAtom_le`: over a finite-dimensional rational
  space that lattice is atomic, its atoms being the simple substructures.
* `TauCeti.Hodge.RationalHodgeSubstructure.level`: the greatest rational Hodge substructure
  whose complexification lies in a given filtration step. Its universal property is
  `…le_level_iff`, and it is functorial for rational Hodge morphisms.
* `…mem_level_WQ_iff_mem_piece`: in weight `2 * p`, the rational level vectors are precisely
  the vectors of Hodge type `(p,p)`.

The level filtration and its middle-weight characterization are the Hodge-theoretic part of
[MotivesAndAlgebraicCycles §7.1a](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8c8c970794fa69f2562aa6a6ab0795a238759ece/TauCetiRoadmap/MotivesAndAlgebraicCycles/README.md#71a-coniveau-level-and-the-generalized-hodge-conjecture).
The rational level substructure can be smaller than the rational vectors in the filtration step.
-/

public section

namespace TauCeti.Hodge

universe u v w u' v' w'

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ]
variable [AddCommGroup Vℚ] [Module ℚ Vℚ]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n}

/-- A rational Hodge substructure of a pure Hodge structure.

Its rational subspace `WQ` complexifies to the sum of its intersections with the Hodge
components. Stability under conjugation is not a field: it follows from rationality via
`rationalToComplexSubmodule_conj`. -/
@[ext]
structure RationalHodgeSubstructure (hℚ : IsBaseChange ℚ ιℚ) (hs : HodgeStructure hℂ n) where
  /-- The underlying rational subspace. -/
  WQ : Submodule ℚ Vℚ
  /-- The complexification is spanned by its intersections with the Hodge components. -/
  hodge_spanning : rationalToComplexSubmodule hℚ hℂ WQ =
    ⨆ p, rationalToComplexSubmodule hℚ hℂ WQ ⊓ hs.piece p

namespace RationalHodgeSubstructure

/-- The complexification of a rational Hodge substructure inside the ambient complexification. -/
noncomputable def WC (W : RationalHodgeSubstructure hℚ hs) : Submodule ℂ Vℂ :=
  rationalToComplexSubmodule hℚ hℂ W.WQ

/-- The complexification of a rational Hodge substructure is the complexification of its rational
subspace. -/
theorem WC_def (W : RationalHodgeSubstructure hℚ hs) :
    W.WC = rationalToComplexSubmodule hℚ hℂ W.WQ :=
  (rfl)

/-- The complexification is the supremum of its intersections with the ambient Hodge
components. -/
theorem WC_eq_iSup_inf_piece (W : RationalHodgeSubstructure hℚ hs) :
    W.WC = ⨆ p, W.WC ⊓ hs.piece p :=
  W.hodge_spanning

/-- The complexification of a rational Hodge substructure is stable under conjugation. -/
@[simp]
theorem map_WC_conj (W : RationalHodgeSubstructure hℚ hs) :
    W.WC.map (latticeConjugation hℂ).toEquiv.toLinearMap = W.WC := by
  rw [latticeConjugation_toLinearMap, WC_def]
  exact rationalToComplexSubmodule_conj hℚ hℂ W.WQ

/-- Conjugation carries every vector of a rational Hodge substructure back into its
complexification. -/
theorem conj_mem_WC (W : RationalHodgeSubstructure hℚ hs) {x : Vℂ} (hx : x ∈ W.WC) :
    (latticeConjugation hℂ).toEquiv x ∈ W.WC := by
  rw [← W.map_WC_conj]
  exact Submodule.mem_map_of_mem hx

/-- The complexification of a rational Hodge substructure is a sub-Hodge structure of the ambient
pure Hodge structure: it is conjugation stable because it is rational, and spanned by its
intersections with the Hodge components by definition. The induced pure Hodge structure is
`TauCeti.Hodge.HodgeStructureOn.IsSubstructure.hodgeStructure`. -/
theorem isSubstructure (W : RationalHodgeSubstructure hℚ hs) : hs.IsSubstructure W.WC :=
  ⟨fun _ hx ↦ by
    simpa only [latticeConjugation_toEquiv_apply] using W.conj_mem_WC hx,
    le_of_eq W.WC_eq_iSup_inf_piece⟩

/-- A rational subspace whose complexification is a sub-Hodge structure is a rational Hodge
substructure. This is the converse of `TauCeti.Hodge.RationalHodgeSubstructure.isSubstructure`. -/
def ofIsSubstructure (A : Submodule ℚ Vℚ)
    (h : hs.IsSubstructure (rationalToComplexSubmodule hℚ hℂ A)) :
    RationalHodgeSubstructure hℚ hs where
  WQ := A
  hodge_spanning := h.eq_iSup_inf_piece

@[simp]
theorem ofIsSubstructure_WQ (A : Submodule ℚ Vℚ)
    (h : hs.IsSubstructure (rationalToComplexSubmodule hℚ hℂ A)) :
    (ofIsSubstructure A h).WQ = A :=
  (rfl)

/-! ### Subobjects cut out by rational morphisms -/

section Morphism

variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable [AddCommGroup V'ℤ]
variable [AddCommGroup V'ℚ] [Module ℚ V'ℚ]
variable [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable {hs' : HodgeStructure h'ℂ n} {f : Vℚ →ₗ[ℚ] V'ℚ}
variable (hf : HodgeStructureOn.IsMorphism hs hs' (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f))

/-- **The image of a rational Hodge morphism**, as a rational Hodge substructure of the target: its
complexification is the image of the complexified map, which is a sub-Hodge structure. -/
def ofRationalMorphismRange : RationalHodgeSubstructure h'ℚ hs' :=
  ofIsSubstructure (LinearMap.range f) <| by
    rw [← range_rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f]
    exact hf.isSubstructure_range

@[simp]
theorem ofRationalMorphismRange_WQ : (ofRationalMorphismRange hf).WQ = LinearMap.range f :=
  ofIsSubstructure_WQ _ _

/-- The complexification of the image of a rational Hodge morphism is the image of the
complexified map. -/
@[simp]
theorem ofRationalMorphismRange_WC :
    (ofRationalMorphismRange hf).WC = LinearMap.range (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) := by
  rw [WC_def, ofRationalMorphismRange_WQ, range_rationalMapToComplex]

/-- **The kernel of a rational Hodge morphism**, as a rational Hodge substructure of the source:
its complexification is the kernel of the complexified map, which is a sub-Hodge structure. -/
def ofRationalMorphismKer : RationalHodgeSubstructure hℚ hs :=
  ofIsSubstructure (LinearMap.ker f) <| by
    rw [← ker_rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f]
    exact hf.isSubstructure_ker

@[simp]
theorem ofRationalMorphismKer_WQ : (ofRationalMorphismKer hf).WQ = LinearMap.ker f :=
  ofIsSubstructure_WQ _ _

/-- The complexification of the kernel of a rational Hodge morphism is the kernel of the
complexified map. -/
@[simp]
theorem ofRationalMorphismKer_WC :
    (ofRationalMorphismKer hf).WC = LinearMap.ker (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) := by
  rw [WC_def, ofRationalMorphismKer_WQ, ker_rationalMapToComplex]

end Morphism

/-! ### The lattice of rational Hodge substructures

Rational Hodge substructures are ordered by inclusion of their rational subspaces, and the
intersection and the sum of two of them are again rational Hodge substructures. The resulting
lattice is modular, being a sublattice of the lattice of rational subspaces, and it satisfies the
descending chain condition as soon as the ambient rational space is finite-dimensional; so every
nonzero rational Hodge substructure contains a simple one, an atom of this lattice. -/

instance : LE (RationalHodgeSubstructure hℚ hs) where
  le W₁ W₂ := W₁.WQ ≤ W₂.WQ

instance : LT (RationalHodgeSubstructure hℚ hs) where
  lt W₁ W₂ := W₁.WQ < W₂.WQ

@[simp]
theorem le_def {W₁ W₂ : RationalHodgeSubstructure hℚ hs} : W₁ ≤ W₂ ↔ W₁.WQ ≤ W₂.WQ :=
  Iff.rfl

@[simp]
theorem lt_def {W₁ W₂ : RationalHodgeSubstructure hℚ hs} : W₁ < W₂ ↔ W₁.WQ < W₂.WQ :=
  Iff.rfl

instance : Max (RationalHodgeSubstructure hℚ hs) where
  max W₁ W₂ := ofIsSubstructure (W₁.WQ ⊔ W₂.WQ) <| by
    rw [rationalToComplexSubmodule_sup]
    exact W₁.isSubstructure.sup W₂.isSubstructure

instance : Min (RationalHodgeSubstructure hℚ hs) where
  min W₁ W₂ := ofIsSubstructure (W₁.WQ ⊓ W₂.WQ) <| by
    rw [rationalToComplexSubmodule_inf]
    exact W₁.isSubstructure.inf W₂.isSubstructure

instance : Bot (RationalHodgeSubstructure hℚ hs) where
  bot := ofIsSubstructure ⊥ (by simp)

instance : Top (RationalHodgeSubstructure hℚ hs) where
  top := ofIsSubstructure ⊤ (by simp)

@[simp]
theorem sup_WQ (W₁ W₂ : RationalHodgeSubstructure hℚ hs) :
    (W₁ ⊔ W₂).WQ = W₁.WQ ⊔ W₂.WQ :=
  (rfl)

@[simp]
theorem inf_WQ (W₁ W₂ : RationalHodgeSubstructure hℚ hs) :
    (W₁ ⊓ W₂).WQ = W₁.WQ ⊓ W₂.WQ :=
  (rfl)

@[simp]
theorem bot_WQ : (⊥ : RationalHodgeSubstructure hℚ hs).WQ = ⊥ :=
  (rfl)

@[simp]
theorem top_WQ : (⊤ : RationalHodgeSubstructure hℚ hs).WQ = ⊤ :=
  (rfl)

instance : Lattice (RationalHodgeSubstructure hℚ hs) :=
  Function.Injective.lattice WQ (fun _ _ h ↦ RationalHodgeSubstructure.ext h) Iff.rfl Iff.rfl
    sup_WQ inf_WQ

instance : BoundedOrder (RationalHodgeSubstructure hℚ hs) where
  bot_le _ := le_def.2 (by rw [bot_WQ]; exact bot_le)
  le_top _ := le_def.2 (by rw [top_WQ]; exact le_top)

@[simp]
theorem sup_WC (W₁ W₂ : RationalHodgeSubstructure hℚ hs) :
    (W₁ ⊔ W₂).WC = W₁.WC ⊔ W₂.WC := by
  rw [WC_def, sup_WQ, rationalToComplexSubmodule_sup, WC_def, WC_def]

@[simp]
theorem inf_WC (W₁ W₂ : RationalHodgeSubstructure hℚ hs) :
    (W₁ ⊓ W₂).WC = W₁.WC ⊓ W₂.WC := by
  rw [WC_def, inf_WQ, rationalToComplexSubmodule_inf, WC_def, WC_def]

@[simp]
theorem bot_WC : (⊥ : RationalHodgeSubstructure hℚ hs).WC = ⊥ := by
  rw [WC_def, bot_WQ, rationalToComplexSubmodule_bot]

@[simp]
theorem top_WC : (⊤ : RationalHodgeSubstructure hℚ hs).WC = ⊤ := by
  rw [WC_def, top_WQ, rationalToComplexSubmodule_top]

/-- Two rational Hodge substructures are complementary exactly when their rational subspaces
are. -/
@[simp]
theorem isCompl_iff_WQ {W₁ W₂ : RationalHodgeSubstructure hℚ hs} :
    IsCompl W₁ W₂ ↔ IsCompl W₁.WQ W₂.WQ := by
  constructor
  · refine fun h ↦ ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [← inf_WQ, disjoint_iff.1 h.disjoint, bot_WQ]
    · rw [← sup_WQ, codisjoint_iff.1 h.codisjoint, top_WQ]
  · refine fun h ↦ ⟨disjoint_iff.2 (RationalHodgeSubstructure.ext ?_),
      codisjoint_iff.2 (RationalHodgeSubstructure.ext ?_)⟩
    · rw [inf_WQ, bot_WQ, ← disjoint_iff]
      exact h.disjoint
    · rw [sup_WQ, top_WQ, ← codisjoint_iff]
      exact h.codisjoint

instance : IsModularLattice (RationalHodgeSubstructure hℚ hs) where
  sup_inf_le_assoc_of_le {_} y {_} hxz := by
    simp only [le_def, sup_WQ, inf_WQ]
    exact IsModularLattice.sup_inf_le_assoc_of_le y.WQ (le_def.1 hxz)

/-- The rational subspace of a finite supremum of rational Hodge substructures. -/
@[simp]
theorem finsetSup_WQ (s : Finset (RationalHodgeSubstructure hℚ hs)) :
    (s.sup id).WQ = s.sup fun W ↦ W.WQ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih => simp [ih]

/-- Passing to the underlying rational subspace is strictly monotone. -/
theorem WQ_strictMono :
    StrictMono (WQ : RationalHodgeSubstructure hℚ hs → Submodule ℚ Vℚ) :=
  fun _ _ h ↦ lt_def.1 h

instance [Module.Finite ℚ Vℚ] : WellFoundedLT (RationalHodgeSubstructure hℚ hs) :=
  (Submodule.finrank_strictMono.comp WQ_strictMono).wellFoundedLT

/-- **Every nonzero rational Hodge substructure contains a simple one.** The simple substructures
are the atoms of the lattice of rational Hodge substructures, and over a finite-dimensional
rational space that lattice is atomic. -/
theorem exists_isAtom_le [Module.Finite ℚ Vℚ] {W : RationalHodgeSubstructure hℚ hs} (hW : W ≠ ⊥) :
    ∃ U : RationalHodgeSubstructure hℚ hs, IsAtom U ∧ U ≤ W :=
  (eq_bot_or_exists_atom_le W).resolve_left hW

/-! ### The rational level filtration -/

section Level

/-- Among rational Hodge substructures inside a filtration step there is a greatest one.
Their sum is again a rational Hodge substructure. -/
theorem exists_isGreatest_level (p : ℤ) :
    ∃ W : RationalHodgeSubstructure hℚ hs, IsGreatest {U | U.WC ≤ hs.F p} W := by
  classical
  let A := {U : RationalHodgeSubstructure hℚ hs // U.WC ≤ hs.F p}
  let WQ := ⨆ i : A, i.val.WQ
  have hWC : rationalToComplexSubmodule hℚ hℂ WQ = ⨆ i : A, i.val.WC := by
    simp only [WQ, rationalToComplexSubmodule_iSup, WC_def]
  have hsub : hs.IsSubstructure (rationalToComplexSubmodule hℚ hℂ WQ) := by
    rw [hWC]
    refine ⟨?_, ?_⟩
    · intro x hx
      have heq : (⨆ i : A, i.val.WC).map (latticeConjugation hℂ).toEquiv.toLinearMap =
          ⨆ i : A, i.val.WC := by simp only [Submodule.map_iSup, map_WC_conj]
      rw [← heq]
      exact Submodule.mem_map_of_mem hx
    · refine iSup_le fun i ↦ i.val.isSubstructure.le_iSup_inf_piece.trans ?_
      exact iSup_mono fun q ↦ inf_le_inf (le_iSup (fun i : A ↦ i.val.WC) i) le_rfl
  let W := ofIsSubstructure WQ hsub
  refine ⟨W, ?_, fun U hU ↦ ?_⟩
  · change rationalToComplexSubmodule hℚ hℂ WQ ≤ hs.F p
    rw [hWC]
    exact iSup_le fun i ↦ i.property
  · exact le_def.mpr (le_iSup (fun i : A ↦ i.val.WQ) ⟨U, hU⟩)

/-- The rational level piece is the greatest rational Hodge substructure whose
complexification lies in the given Hodge filtration step. -/
noncomputable def level (hℚ : IsBaseChange ℚ ιℚ) (hs : HodgeStructure hℂ n) (p : ℤ) :
    RationalHodgeSubstructure hℚ hs :=
  (exists_isGreatest_level (hℚ := hℚ) (hs := hs) p).choose

/-- The complexification of a rational level piece lies in the Hodge filtration. -/
theorem level_WC_le (p : ℤ) : (level hℚ hs p).WC ≤ hs.F p :=
  (exists_isGreatest_level (hℚ := hℚ) (hs := hs) p).choose_spec.1

/-- The universal property of the rational level piece. -/
theorem le_level_iff (W : RationalHodgeSubstructure hℚ hs) (p : ℤ) :
    W ≤ level hℚ hs p ↔ W.WC ≤ hs.F p := by
  constructor
  · intro h
    exact (rationalToComplexSubmodule_mono hℚ hℂ h).trans (level_WC_le p)
  · intro h
    exact (exists_isGreatest_level (hℚ := hℚ) (hs := hs) p).choose_spec.2 h

/-- The rational level pieces form a decreasing filtration. -/
theorem level_antitone : Antitone (level hℚ hs) := by
  intro p q hpq
  exact (le_level_iff _ p).mpr ((level_WC_le q).trans (hs.F_antitone hpq))

/-- A level piece is the entire rational structure precisely when the corresponding
Hodge filtration step is the entire complexification. -/
@[simp]
theorem level_eq_top_iff (p : ℤ) : level hℚ hs p = ⊤ ↔ hs.F p = ⊤ := by
  constructor
  · intro h
    have hle := level_WC_le (hℚ := hℚ) (hs := hs) p
    simpa only [h, top_WC, top_le_iff] using hle
  · intro h
    exact top_unique ((le_level_iff ⊤ p).mpr (by simp [h]))

/-- Rationality puts the level piece in the conjugate filtration as well. -/
theorem level_WC_le_conjF (p : ℤ) : (level hℚ hs p).WC ≤ hs.conjF p := by
  intro x hx
  exact (hs.mem_conjF_iff p x).mpr
    (level_WC_le p ((level hℚ hs p).conj_mem_WC hx))

/-- The complex level piece lies in the intersection of the filtration and its conjugate. -/
theorem level_WC_le_inf (p : ℤ) :
    (level hℚ hs p).WC ≤ hs.F p ⊓ hs.conjF p :=
  le_inf (level_WC_le p) (level_WC_le_conjF p)

/-- Hodge symmetry forces the rational level to vanish above half the weight. -/
theorem level_eq_bot_of_weight_lt (p : ℤ) (h : n < 2 * p) : level hℚ hs p = ⊥ := by
  apply RationalHodgeSubstructure.ext
  rw [bot_WQ]
  apply (rationalToComplexSubmodule_eq_bot_iff hℚ hℂ _).mp
  change (level hℚ hs p).WC = ⊥
  apply bot_unique
  have hle : (level hℚ hs p).WC ≤ hs.F p ⊓ hs.conjF (n + 1 - p) :=
    le_inf (level_WC_le p)
      ((level_WC_le_conjF p).trans (hs.conjF_antitone (by omega)))
  exact hle.trans (le_of_eq (disjoint_iff.mp (hs.isCompl_F_conjF p).disjoint))

end Level

/-! ### Images of rational Hodge substructures -/

section Map

variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ]
variable [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable {hs' : HodgeStructure h'ℂ n} {f : Vℚ →ₗ[ℚ] V'ℚ}

/-- The image of a rational Hodge substructure under a rational Hodge morphism. -/
def map (W : RationalHodgeSubstructure hℚ hs)
    (hf : HodgeStructureOn.IsMorphism hs hs' (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f)) :
    RationalHodgeSubstructure h'ℚ hs' :=
  ofIsSubstructure (W.WQ.map f) <| by
    rw [← map_rationalToComplexSubmodule hℚ hℂ h'ℚ h'ℂ f W.WQ]
    refine HodgeStructureOn.isSubstructure_of_proj_mem ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, W.isSubstructure.conj_mem x hx, hf.commutes_conj x⟩
    · rintro p _ ⟨x, hx, rfl⟩
      rw [hf.proj_apply]
      exact ⟨hs.proj p x, W.isSubstructure.proj_mem hx p, rfl⟩

/-- The rational space of the image is the usual image of the rational space. -/
@[simp]
theorem map_WQ (W : RationalHodgeSubstructure hℚ hs)
    (hf : HodgeStructureOn.IsMorphism hs hs' (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f)) :
    (W.map hf).WQ = W.WQ.map f := by
  simp only [map, ofIsSubstructure_WQ]

/-- Complexification commutes with the image of a rational Hodge substructure. -/
@[simp]
theorem map_WC (W : RationalHodgeSubstructure hℚ hs)
    (hf : HodgeStructureOn.IsMorphism hs hs' (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f)) :
    (W.map hf).WC = W.WC.map (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) :=
  (map_rationalToComplexSubmodule hℚ hℂ h'ℚ h'ℂ f W.WQ).symm

/-- Rational Hodge morphisms preserve the rational level filtration. -/
theorem map_level_le
    (hf : HodgeStructureOn.IsMorphism hs hs' (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f))
    (p : ℤ) : (level hℚ hs p).map hf ≤ level h'ℚ hs' p := by
  apply (le_level_iff _ p).mpr
  rw [map_WC]
  exact (Submodule.map_mono (level_WC_le p)).trans (hf.map_F_le p)

end Map

section MiddleWeight

/-- In weight twice the level, its complexification consists of vectors of middle Hodge type. -/
theorem level_WC_le_piece (p : ℤ) (hn : n = 2 * p) :
    (level hℚ hs p).WC ≤ hs.piece p := by
  rw [hs.piece_def, show n - p = p by omega]
  exact level_WC_le_inf p

/-- In weight twice the level, rational level vectors are exactly rational vectors
whose complexifications belong to the Hodge filtration. -/
theorem mem_level_WQ_iff (p : ℤ) (hn : n = 2 * p) (x : Vℚ) :
    x ∈ (level hℚ hs p).WQ ↔ rationalToComplexMap hℚ ιℂ x ∈ hs.F p := by
  constructor
  · intro hx
    apply level_WC_le (hℚ := hℚ) (hs := hs) p
    rw [WC_def]
    simpa only [rationalToComplexLinearEquiv_one_tmul] using
      rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ hx
  · intro hx
    have hfixed : (latticeConjugation hℂ).toEquiv (rationalToComplexMap hℚ ιℂ x) =
        rationalToComplexMap hℚ ιℂ x := by
      simpa only [latticeConjugation_toEquiv_apply] using
        latticeConj_rationalToComplexMap hℚ hℂ x
    have hpiece : rationalToComplexMap hℚ ιℂ x ∈ hs.piece p := by
      rw [hs.mem_piece_iff_of_conj_eq p hfixed, show n - p = p by omega]
      exact ⟨hx, hx⟩
    have hline : rationalToComplexSubmodule hℚ hℂ (Submodule.span ℚ {x}) ≤ hs.piece p := by
      rw [rationalToComplexSubmodule_eq_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hy
      dsimp only
      rw [rationalToComplexLinearEquiv_one_tmul, rationalToComplexMap_smul]
      exact Submodule.smul_mem _ _ hpiece
    let W : RationalHodgeSubstructure hℚ hs :=
      { WQ := Submodule.span ℚ {x}
        hodge_spanning := le_antisymm
          ((le_inf le_rfl hline).trans
            (le_iSup (fun q : ℤ ↦
              rationalToComplexSubmodule hℚ hℂ (Submodule.span ℚ {x}) ⊓ hs.piece q) p))
          (iSup_le fun _ ↦ inf_le_left) }
    have hW : W ≤ level hℚ hs p :=
      (le_level_iff W p).mpr (hline.trans (hs.piece_le_F p))
    exact hW (Submodule.mem_span_singleton_self x)

/-- The ordinary rational Hodge condition is the middle-weight rational level condition. -/
theorem mem_level_WQ_iff_mem_piece (p : ℤ) (hn : n = 2 * p) (x : Vℚ) :
    x ∈ (level hℚ hs p).WQ ↔ rationalToComplexMap hℚ ιℂ x ∈ hs.piece p := by
  constructor
  · intro hx
    apply level_WC_le_piece (hℚ := hℚ) (hs := hs) p hn
    rw [WC_def]
    simpa only [rationalToComplexLinearEquiv_one_tmul] using
      rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ hx
  · intro hx
    exact (mem_level_WQ_iff p hn x).mpr (hs.piece_le_F p hx)

end MiddleWeight

end RationalHodgeSubstructure

end TauCeti.Hodge
