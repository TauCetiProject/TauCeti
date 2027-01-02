/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification.Sign
public import TauCeti.AlgebraicGeometry.VectorBundle.FiberDegree
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# The degree of an elementary modification

Let `X` be a proper scheme over a field `k` and `γ : T ⟶ X` a morphism over `k` from a finite
`k`-scheme. An elementary modification `E₁ ⟶ E₂` of vector bundles along `γ` raises the degree by
the dimension of `Γ(T, 𝒪_T)` over `k`, since its cokernel is the direct image of a line bundle on
`T`. In a proper family `g : Z ⟶ S`, an elementary modification along a morphism `γ : T ⟶ Z` from a
finite flat `S`-scheme raises the degree on the fibre over `s` by the rank of `T` at `s`. For a
section `γ` this is one, and an elementary modification of sign `μ` changes the degree by `μ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.vectorBundleDegree_eq_add_finrank`:
  the degree over a field;
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.fiberDegree_eq_add_finrank`: the
  degree on the fibres of a family, and `fiberDegree_eq_add_one` for a section;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsElementaryOfSign.fiberDegree_eq_add`: the case
  of either sign.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (FixedRank)
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank (vectorBundleDegree fiberDegree
  vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_subsingleton_cohomology_one)

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification

variable {r : ℕ}

/-- **The degree of an elementary modification.** Let `X` be proper over a field `k` and `T` finite
over `k`. If `E₁ ⟶ E₂` is an elementary modification of vector bundles along a morphism `γ : T ⟶ X`
over `k`, then `deg E₂ = deg E₁ + dim_k Γ(T, 𝒪_T)`, where the dimension is written as the rank of
`T` over the point `s` of `Spec k`. -/
theorem vectorBundleDegree_eq_add_finrank (k : Type u) [Field k] {X T : Scheme.{u}}
    [X.Over (Spec (.of k))] [T.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [IsFinite (T ↘ Spec (.of k))] {γ : T ⟶ X} [γ.IsOver (Spec (.of k))] {E₁ E₂ : FixedRank X r}
    {j : E₁.obj ⟶ E₂.obj} (hj : j.hom.IsElementaryModification γ) (s : Spec (.of k)) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + (T ↘ Spec (.of k)).finrank s := by
  obtain ⟨L, hL, q, hq, hS⟩ := Hom.isElementaryModification_iff_exists_shortExact.mp hj
  have := finite_cohomology_of_isProper k E₁.obj.obj 1
  have := finite_cohomology_of_isProper k E₂.obj.obj 0
  have : IsAffineHom γ := by
    have : IsAffineHom (γ ≫ X ↘ Spec (.of k)) := by
      rw [comp_over]
      infer_instance
    exact .of_comp γ (X ↘ Spec (.of k))
  have : IsAffine T := isAffine_of_isAffineHom (T ↘ Spec (.of k))
  have : L.IsQuasicoherent := inferInstance
  have hT : Subsingleton (Scheme.Modules.Cohomology ((pushforward γ).obj L) 1) :=
    have := subsingleton_cohomology_succ_of_isAffine L 0
    (γ.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k L 1).toEquiv.subsingleton
  -- Line bundles on the finite `k`-scheme `T` are trivial, since `T` is discrete.
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  have : IsLocallyArtinian T := .of_locallyQuasiFinite (T ↘ Spec (.of k))
  obtain ⟨t⟩ := LineBundleClass.mk_eq_one_iff.mp
    (Subsingleton.elim (LineBundleClass.mk (⟨L, hL⟩ : InvertibleSheaf T)) 1)
  let M : T.Modules := SheafOfModules.unit T.ringCatSheaf
  -- The monoidal unit is the structure sheaf.
  let e : L ≅ M := t ≪≫ eqToIso (TauCeti.SheafOfModules.tensorUnit_eq T.sheaf)
  rw [vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_subsingleton_cohomology_one k hS hT,
    γ.eulerCharBelow_pushforward_of_isAffineHom, eulerCharBelow_congr k e,
    -- The Euler characteristic of the structure sheaf of a finite `k`-scheme is known for its
    -- direct image along any closed immersion; here this is the identity of `T`.
    ← Scheme.Hom.eulerCharBelow_pushforward (𝟙 T) k M 2]
  exact congrArg _ (Scheme.Hom.eulerCharBelow_pushforward_structureSheaf (𝟙 T) k s 1)

/-- An elementary modification along a rational point of a proper scheme over a field raises the
degree by one. -/
theorem vectorBundleDegree_eq_add_one (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] {γ : Spec (.of k) ⟶ X}
    (hγ : γ ≫ X ↘ Spec (.of k) = 𝟙 _) {E₁ E₂ : FixedRank X r} {j : E₁.obj ⟶ E₂.obj}
    (hj : j.hom.IsElementaryModification γ) :
    vectorBundleDegree k E₂ = vectorBundleDegree k E₁ + 1 := by
  let _ : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩
  have : IsIso (Spec (.of k) ↘ Spec (.of k)) := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have : γ.IsOver (Spec (.of k)) := ⟨hγ⟩
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  rw [hj.vectorBundleDegree_eq_add_finrank k s,
    Scheme.Hom.finrank_eq_one_of_isIso, Pi.one_apply, Nat.cast_one]

/-- **The degree of an elementary modification on fibres.** Let `g : Z ⟶ S` be proper and let
`γ : T ⟶ Z` be a morphism such that `T` is finite and flat over `S`. If `E₁ ⟶ E₂` is an elementary
modification of vector bundles along `γ`, the degree of `E₂` on the fibre of `g` over `s` is that of
`E₁` plus the rank of `T` over `S` at `s`. -/
theorem fiberDegree_eq_add_finrank {Z S T : Scheme.{u}} {g : Z ⟶ S} [IsProper g] {γ : T ⟶ Z}
    [IsFinite (γ ≫ g)] [Flat (γ ≫ g)] {E₁ E₂ : FixedRank Z r} {j : E₁.obj ⟶ E₂.obj}
    (hj : j.hom.IsElementaryModification γ) (s : S) :
    fiberDegree g E₂ s = fiberDegree g E₁ s + (γ ≫ g).finrank s := by
  -- With these instances the structure morphism of a fibre over `Spec κ(s)` is, by definition,
  -- `fiberToSpecResidueField s`, the second projection of the fibre product defining the fibre.
  let _ := g.fiberOverSpecResidueField s
  let _ := (γ ≫ g).fiberOverSpecResidueField s
  have : IsAffineHom γ := .of_comp γ g
  have hj' : ((FiniteLocallyFreeSheaf.pullback (g.fiberι s)).map j).hom.IsElementaryModification
      (γ.fiberCompMap g s) :=
    (Hom.isElementaryModification_pullback_map_hom_iff _ j).mpr
      (hj.pullback (.of_hasPullback g (S.fromSpecResidueField s))
        (γ.isPullback_fiberCompMap g s).flip)
  have : (γ.fiberCompMap g s).IsOver (Spec (.of (S.residueField s))) :=
    ⟨γ.fiberCompMap_fiberToSpecResidueField g s⟩
  have : IsProper (g.fiber s ↘ Spec (.of (S.residueField s))) :=
    g.isProper_fiberToSpecResidueField s
  have H := IsPullback.of_hasPullback (γ ≫ g) (S.fromSpecResidueField s)
  have : IsFinite ((γ ≫ g).fiber s ↘ Spec (.of (S.residueField s))) :=
    MorphismProperty.of_isPullback H ‹_›
  let t : Spec (.of (S.residueField s)) := IsLocalRing.closedPoint (S.residueField s)
  have hs : ((γ ≫ g).fiber s ↘ Spec (.of (S.residueField s))).finrank t = (γ ≫ g).finrank s :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ H t).trans
      (congrArg _ (S.fromSpecResidueField_apply s t))
  rw [FixedRank.fiberDegree_def, FixedRank.fiberDegree_def, ← hs]
  -- The vector bundle underlying `(FixedRank.pullback _).obj E` is the pullback of `E.obj` by
  -- definition (`FixedRank.pullback_obj_obj`), so `hj'` is a statement about these bundles.
  exact hj'.vectorBundleDegree_eq_add_finrank (S.residueField s)
    (E₁ := (FixedRank.pullback (g.fiberι s)).obj E₁)
    (E₂ := (FixedRank.pullback (g.fiberι s)).obj E₂) t

/-- **An elementary modification raises the degree on fibres by one.** Let `g : Z ⟶ S` be proper
with a section `γ`. If `E₁ ⟶ E₂` is an elementary modification of vector bundles along `γ`, the
degree of `E₂` on every fibre of `g` is one more than that of `E₁`. -/
theorem fiberDegree_eq_add_one {Z S : Scheme.{u}} {g : Z ⟶ S} [IsProper g] {γ : S ⟶ Z}
    (hγ : γ ≫ g = 𝟙 S) {E₁ E₂ : FixedRank Z r} {j : E₁.obj ⟶ E₂.obj}
    (hj : j.hom.IsElementaryModification γ) (s : S) :
    fiberDegree g E₂ s = fiberDegree g E₁ s + 1 := by
  have : IsIso (γ ≫ g) := hγ ▸ inferInstance
  rw [hj.fiberDegree_eq_add_finrank s, Scheme.Hom.finrank_eq_one_of_isIso, Pi.one_apply,
    Nat.cast_one]

end AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsElementaryOfSign

open _root_.AlgebraicGeometry

/-- **An elementary modification of sign `μ` changes the degree on fibres by `μ`.** Here
`g : Z ⟶ S` is proper and the modification is along a section `γ` of `g`. -/
theorem fiberDegree_eq_add {Z S : Scheme.{u}} {g : Z ⟶ S} [IsProper g] {γ : S ⟶ Z}
    (hγ : γ ≫ g = 𝟙 S) {r : ℕ} {E F : FixedRank Z r} {U : Z.Opens} {μ : ℤˣ}
    {e : (pullback U.ι).obj E.obj ≅ (pullback U.ι).obj F.obj} (he : IsElementaryOfSign γ μ e)
    (s : S) : fiberDegree g F s = fiberDegree g E s + (μ : ℤ) := by
  obtain rfl | rfl := Int.units_eq_one_or μ
  · obtain ⟨j, hj, -⟩ :=
      extendsToElementaryModification_iff.mp (isElementaryOfSign_one_iff.mp he)
    simpa using hj.fiberDegree_eq_add_one hγ s
  · obtain ⟨j, hj, -⟩ :=
      extendsToElementaryModification_iff.mp (isElementaryOfSign_neg_one_iff.mp he)
    simp [hj.fiberDegree_eq_add_one hγ s]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsElementaryOfSign
