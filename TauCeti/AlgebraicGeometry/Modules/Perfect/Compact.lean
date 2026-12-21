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
import TauCeti.AlgebraicGeometry.Scheme.Induction
import TauCeti.Order.SupClosed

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
* The shared Mayer–Vietoris induction on quasi-compact quasi-separated opens shows that
  `E_U` is in `𝒦` whenever `U` is quasi-compact and a strictly perfect complex represents the
  restriction of `E` to `U`.
* Quasi-compact opens admitting such a representative are closed under intersections because
  `X` is quasi-separated and strict perfectness is preserved by restriction. Compactness thus
  extends to their finite unions by `TauCeti.finset_sup_of_inf_closed`, using the
  extension-by-zero Mayer–Vietoris triangle. A finite cover of `X` by such opens gives
  compactness of `E_X ≅ E`.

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

/-- Compactness on a quasi-compact open admitting a strictly perfect representative, by
Mayer–Vietoris induction from the affine opens. -/
private lemma extCompact_of_isCompact [QuasiSeparatedSpace X] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hE : StrictlyPerfectOn E U) : ExtCompact E U :=
  Scheme.Opens.induction_on_isCompact_isQuasiSeparated
    (P := fun V ↦ StrictlyPerfectOn E V → ExtCompact E V)
    U hU (IsQuasiSeparated.of_quasiSeparatedSpace _) (fun _ hV ↦ extCompact_of_isAffineOpen hV)
    (fun _ _ _ _ _ hV hW hVW h ↦ extCompact_sup
      (hVW (h.mono (inf_le_left.trans le_sup_left))) (hV (h.mono le_sup_left))
      (hW (h.mono le_sup_right))) hE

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
  have htop : (t.image W).sup id = ⊤ := top_unique (by
    simpa only [Finset.sup_eq_iSup, id_eq] using hcover)
  let B : Set X.Opens := {V | IsCompact (V : Set X) ∧ StrictlyPerfectOn E V}
  have hB : InfClosed B := fun U hU V hV ↦
    ⟨hU.1.inter_of_isOpen hV.1 U.isOpen V.isOpen, hU.2.mono inf_le_left⟩
  have h := finset_sup_of_inf_closed (ExtCompact E) hB extCompact_bot
    (fun V hV ↦ extCompact_of_isCompact hV.1 hV.2)
    (fun _ _ hU hV hUV ↦ extCompact_sup hUV hU hV) (t.image W) (by
      simp only [Finset.mem_image]
      rintro _ ⟨y, -, rfl⟩
      exact ⟨(hW y).isCompact, hEW y⟩)
  rw [htop] at h
  exact h.of_iso (derivedRestrictExtendByZeroTopIso.app E)

/-- **Perfect objects are compact** (Stacks, Proposition 36.17.1, the implication from perfect to
compact). On a quasi-compact quasi-separated scheme `X`, every perfect object of `D(𝒪_X)` is
compact for the coproducts of `D_QCoh(𝒪_X)`. -/
theorem isCompactForCoproducts_of_isPerfect (hE : isPerfect X E) :
    IsCompactForCoproducts (⟨E, DQCoh.of_isPerfect hE⟩ : (DQCoh X).FullSubcategory) :=
  (compactAlong_ι_iff (DQCoh X) ⟨E, _⟩).1 (compactAlong_of_isPerfect hE)

end AlgebraicGeometry.Scheme.Modules
