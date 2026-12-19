/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.CategoryTheory.Triangulated.Compact.Basic
import TauCeti.Algebra.Homology.ModuleCat.Perfect.Compact
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import TauCeti.AlgebraicGeometry.Modules.Derived.ExtensionByZero.Compact
import TauCeti.AlgebraicGeometry.Modules.Derived.ExtensionByZero.MayerVietoris
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Perfect objects are compact in `D_QCoh`

Let `X` be a quasi-compact quasi-separated scheme, with a derived category `D(𝒪_X)` whose
morphisms lie in the universe of `X`. Every perfect object `E` of `D(𝒪_X)` is compact for the
coproducts of `D_QCoh(𝒪_X)`
(`AlgebraicGeometry.Scheme.Modules.isCompactForCoproducts_of_isPerfect`).

The proof follows Stacks, Proposition 36.17.1, and uses no dual, no tensor product and no total
direct image of a coproduct. Let `𝒦` be the objects `L` of `D(𝒪_X)` for which morphisms from
every shift of `L` into `D_QCoh(𝒪_X)` commute with coproducts, `TauCeti.compactAlong` of the
inclusion of `D_QCoh(𝒪_X)`; they form a triangulated subcategory. For an open `U` let `E_U` be
the extension by zero of the restriction of `E` to `U`.

* On an affine scheme, a strictly perfect complex is compact relative to `D_QCoh`
  (`AlgebraicGeometry.Scheme.Modules.compactAlong_Q_obj_of_isStrictlyPerfect`): it corresponds to
  a perfect complex of modules under the equivalence `DQCoh.affineEquivOfIsAffine`, and perfect
  complexes of modules are compact.
* For an affine open `W` on which a strictly perfect complex represents `E`, `E_W` is in `𝒦`,
  because extension by zero carries objects compact relative to `D_QCoh(𝒪_W)` into `𝒦`.
* For such a `W`, `E_U` is in `𝒦` for every union `U` of finitely many basic opens of `W`, by
  induction on their number with the extension-by-zero Mayer–Vietoris triangle: the intersection
  of a basic open with a union of basic opens is again such a union, with no more members.
  Every quasi-compact open contained in `W` is such a union.
* For a finite cover of `X` by such opens `W₁, …, W_m`, `E_U` is in `𝒦` for every quasi-compact
  open `U` contained in `W₁ ∪ … ∪ W_k`, by induction on `k` with the triangle for
  `U ∩ (W₁ ∪ … ∪ W_{k-1})` and `U ∩ W_k`. These opens and their intersection are quasi-compact
  because `X` is quasi-separated. For `U = X`, `E_X` is `E`.

## References

* [Stacks Project, Proposition 36.17.1](https://stacks.math.columbia.edu/tag/09M1), the
  implication from perfect to compact.
-/

public section

open CategoryTheory Limits DerivedCategory Pretriangulated TauCeti
  TauCeti.AlgebraicGeometry.Coherent

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On an affine scheme, a strictly perfect complex is compact relative to `D_QCoh`: for every
integer `n`, morphisms from its `n`-th shift into `D_QCoh` commute with coproducts. -/
theorem compactAlong_Q_obj_of_isStrictlyPerfect {Y : Scheme.{u}} [IsAffine Y]
    [HasDerivedCategory.{u} Y.Modules] {P : CochainComplex Y.Modules ℤ}
    (hP : isStrictlyPerfect Y P) : compactAlong (DQCoh Y).ι (Q.obj P) := by
  let e := Y.isoSpec
  -- The restriction of `P` to `Spec Γ(Y, ⊤)` is the derived tilde of a perfect complex `M`.
  obtain ⟨M, hM, ⟨i⟩⟩ := exists_isPerfect_mapDerivedCategory_tilde_obj_iso
    (isStrictlyPerfect_restrict e.inv hP) (Iso.refl _)
  have hc : IsCompactForCoproducts ((DQCoh.affineEquivOfIsAffine Y).functor.obj M) :=
    hM.isCompactForCoproducts.map_equivalence _
  exact ((compactAlong_ι_iff _ _).2 hc).of_iso
    ((DQCoh.affineEquivOfIsAffineFunctorIso Y).app M ≪≫
      ((Functor.mapDerivedCategoryCompIso _ _).app M).symm ≪≫
      e.hom.derivedRestrict.mapIso
        (i ≪≫ ((restrictFunctor e.inv).mapDerivedCategoryFactors.app P).symm) ≪≫
      (e.hom.derivedRestrictComp e.inv (𝟙 Y) e.hom_inv_id).app (Q.obj P) ≪≫
      (Scheme.derivedRestrictId Y).app (Q.obj P))

section Induction

variable {X : Scheme.{u}} [HasDerivedCategory.{u} X.Modules] (E : DerivedCategory X.Modules)

/-- The extension by zero of the restriction of `E` to `U` is compact relative to `D_QCoh`. -/
private abbrev ExtCompact (U : X.Opens) : Prop :=
  compactAlong (DQCoh X).ι ((derivedRestrictExtendByZero U).obj E)

/-- A strictly perfect complex on `W` represents the restriction of `E` to `W`. -/
private abbrev StrictlyPerfectOn (W : X.Opens) : Prop :=
  ∃ P : CochainComplex W.toScheme.Modules ℤ, isStrictlyPerfect W P ∧
    Nonempty (Q.obj P ≅ W.ι.derivedRestrict.obj E)

variable {E}

private lemma extCompact_bot : ExtCompact E ⊥ :=
  compactAlong.of_isZero (isZero_derivedRestrictExtendByZero_bot_obj E)

/-- The step of the Mayer–Vietoris induction. -/
private lemma extCompact_sup {U V : X.Opens} (h : ExtCompact E (U ⊓ V)) (hU : ExtCompact E U)
    (hV : ExtCompact E V) : ExtCompact E (U ⊔ V) :=
  compactAlong.of_distTriang₃ (derivedRestrictExtendByZeroTriangle_distinguished U V E) h
    (compactAlong.of_distTriang₂ (t := binaryBiproductTriangle _ _)
      (binaryBiproductTriangle_distinguished _ _) hU hV)

private lemma extCompact_of_isAffineOpen {W : X.Opens} (hW : IsAffineOpen W)
    (hE : StrictlyPerfectOn E W) : ExtCompact E W := by
  have : IsAffine W := hW
  obtain ⟨P, hP, ⟨e⟩⟩ := hE
  exact (compactAlong_derivedExtendByZero_obj W
    ((compactAlong_Q_obj_of_isStrictlyPerfect hP).of_iso e)).of_iso
      ((derivedRestrictCompDerivedExtendByZeroIso W).app E)

private lemma StrictlyPerfectOn.mono {V W : X.Opens} (hE : StrictlyPerfectOn E W) (h : V ≤ W) :
    StrictlyPerfectOn E V := by
  obtain ⟨P, hP, ⟨e⟩⟩ := hE
  exact ⟨_, isStrictlyPerfect_restrict _ hP,
    ⟨Scheme.Hom.restrictIsoDerivedRestrict W.ι (X.homOfLE h) V.ι (X.homOfLE_ι h) e⟩⟩

/-- Unions of finitely many basic opens of `W`, generalized over a common factor `c` so that the
intersection with one more basic open is again of this form. -/
private lemma extCompact_iSup_basicOpen {W : X.Opens} (hW : IsAffineOpen W)
    (hE : StrictlyPerfectOn E W) (s : Finset Γ(X, W)) (c : Γ(X, W)) :
    ExtCompact E (⨆ f ∈ s, X.basicOpen (c * f)) := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simpa using extCompact_bot
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    refine extCompact_sup ?_ (extCompact_of_isAffineOpen (hW.basicOpen _)
      (hE.mono (X.basicOpen_le _))) (ih c)
    have : X.basicOpen (c * a) ⊓ ⨆ f ∈ s, X.basicOpen (c * f) =
        ⨆ f ∈ s, X.basicOpen (c * a * c * f) := by
      simp only [inf_iSup_eq, ← Scheme.basicOpen_mul, mul_assoc]
    rw [this]
    exact ih _

private lemma extCompact_of_le {U W : X.Opens} (hW : IsAffineOpen W) (hE : StrictlyPerfectOn E W)
    (hU : IsCompact (U : Set X)) (hUW : U ≤ W) : ExtCompact E U := by
  obtain ⟨s, rfl⟩ := hW.exists_finset_eq_iSup_basicOpen hU hUW
  simpa using extCompact_iSup_basicOpen hW hE s 1

/-- The induction on the number of members of a finite cover by affine opens on which `E` is
represented by a strictly perfect complex. -/
private lemma extCompact_of_le_iSup [QuasiSeparatedSpace X] (s : Finset X.Opens)
    (hs : ∀ W ∈ s, IsAffineOpen W ∧ StrictlyPerfectOn E W) {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hUs : U ≤ ⨆ W ∈ s, W) : ExtCompact E U := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => simpa [le_bot_iff.1 (by simpa using hUs)] using extCompact_bot
  | insert W s _ ih =>
    obtain ⟨hW, hEW⟩ := hs W (Finset.mem_insert_self W s)
    have hs' : ∀ W ∈ s, IsAffineOpen W ∧ StrictlyPerfectOn E W :=
      fun W' h ↦ hs W' (Finset.mem_insert_of_mem h)
    have hsc : IsCompact ((⨆ W ∈ s, W : X.Opens) : Set X) := by
      simpa using s.isCompact_biUnion fun W' h ↦ (hs' W' h).1.isCompact
    have hA : IsCompact ((U ⊓ ⨆ W ∈ s, W : X.Opens) : Set X) :=
      hU.inter_of_isOpen hsc U.isOpen (⨆ W ∈ s, W).isOpen
    have hB : IsCompact ((U ⊓ W : X.Opens) : Set X) :=
      hU.inter_of_isOpen hW.isCompact U.isOpen W.isOpen
    rw [Finset.iSup_insert] at hUs
    have hUAB : U = (U ⊓ W) ⊔ (U ⊓ ⨆ W ∈ s, W) := by
      rw [← inf_sup_left, inf_eq_left.2 hUs]
    rw [hUAB]
    refine extCompact_sup (extCompact_of_le hW hEW ?_ (inf_le_left.trans inf_le_right))
      (extCompact_of_le hW hEW hB inf_le_right) (ih hs' hA inf_le_right)
    exact hB.inter_of_isOpen hA (U ⊓ W).isOpen (U ⊓ ⨆ W ∈ s, W).isOpen

/-- Every point of `X` lies in an affine open on which a strictly perfect complex represents the
perfect object `E`. -/
private lemma exists_strictlyPerfectOn (hE : isPerfect X E) (x : X) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ StrictlyPerfectOn E W := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := (isPerfect_iff_exists_isPerfectComplex E).1 hE
  obtain ⟨U, hxU, P, hP, f, _⟩ := (isPerfectComplex_iff K).1 hK x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  have hU : StrictlyPerfectOn E U := ⟨P, hP, ⟨asIso (Q.map f) ≪≫
    ((restrictFunctor U.ι).mapDerivedCategoryFactors.app K).symm ≪≫
      U.ι.derivedRestrict.mapIso eK⟩⟩
  exact ⟨W, hW, hxW, hU.mono hWU⟩

end Induction

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [HasDerivedCategory.{u} X.Modules] {E : DerivedCategory X.Modules}

/-- On a quasi-compact quasi-separated scheme, for a perfect object `E` and every integer `n`,
morphisms from `E⟦n⟧` into `D_QCoh(𝒪_X)` commute with the coproducts of `D_QCoh(𝒪_X)`. -/
theorem compactAlong_of_isPerfect (hE : isPerfect X E) : compactAlong (DQCoh X).ι E := by
  classical
  choose W hW hxW hEW using exists_strictlyPerfectOn hE
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (W x : Set X))
    (fun x ↦ (W x).isOpen) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxW x⟩
  have hcover : (⊤ : X.Opens) ≤ ⨆ V ∈ t.image W, V := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    simp only [TopologicalSpace.Opens.mem_iSup]
    exact ⟨W y, Finset.mem_image_of_mem W hy, hxy⟩
  have h := extCompact_of_le_iSup (t.image W) (by
    simp only [Finset.mem_image]
    rintro _ ⟨y, -, rfl⟩
    exact ⟨hW y, hEW y⟩) (by simpa using isCompact_univ) hcover
  exact h.of_iso (derivedRestrictExtendByZeroTopIso.app E)

/-- **Perfect objects are compact** (Stacks, Proposition 36.17.1, the implication from perfect to
compact). On a quasi-compact quasi-separated scheme `X`, every perfect object of `D(𝒪_X)` is
compact for the coproducts of `D_QCoh(𝒪_X)`. -/
theorem isCompactForCoproducts_of_isPerfect (hE : isPerfect X E) :
    IsCompactForCoproducts (⟨E, DQCoh.of_isPerfect hE⟩ : (DQCoh X).FullSubcategory) :=
  (compactAlong_ι_iff (DQCoh X) ⟨E, _⟩).1 (compactAlong_of_isPerfect hE)

end AlgebraicGeometry.Scheme.Modules
