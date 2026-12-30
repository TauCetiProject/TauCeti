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
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-!
# The degree of an elementary modification

Let `X` be a proper scheme over a field `k` and `γ : T ⟶ X` a morphism over `k` from a finite
`k`-scheme. An elementary modification `E₁ ⟶ E₂` of vector bundles along `γ` raises the degree by
the dimension of `Γ(T, 𝒪_T)` over `k`, since its cokernel is the direct image of a line bundle on
`T`. In a proper family `g : Z ⟶ S` with a section `γ`, an elementary modification along `γ` raises
the degree on every fibre by one, and one of sign `μ` changes it by `μ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.vectorBundleDegree_eq_add_finrank`:
  the degree over a field;
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.fiberDegree_eq_add_one`: the degree
  on the fibres of a family;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsElementaryOfSign.fiberDegree_eq_add`: the case
  of either sign.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (FixedRank)
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank (vectorBundleDegree fiberDegree)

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
  have := finite_cohomology_of_isProper k E₂.obj.obj 1
  have : IsAffineHom γ := by
    have : IsAffineHom (γ ≫ X ↘ Spec (.of k)) := by
      rw [comp_over]
      infer_instance
    exact .of_comp γ (X ↘ Spec (.of k))
  have : IsAffine T := isAffine_of_isAffineHom (T ↘ Spec (.of k))
  have : L.IsQuasicoherent := inferInstance
  have : Subsingleton (Scheme.Modules.Cohomology ((pushforward γ).obj L) 1) :=
    have := subsingleton_cohomology_succ_of_isAffine L 0
    (γ.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k L 1).toEquiv.subsingleton
  -- The connecting map `H¹(X, γ_* L) ⟶ H²(X, E₁)`, which the truncation cuts off, vanishes.
  have h := eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k hS 1
    (fun i hi hi₀ ↦ by obtain rfl : i = 1 := (by omega); infer_instance)
    (fun i hi ↦ by interval_cases i <;> infer_instance)
    (LinearMap.ext fun y ↦ by rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply])
  -- Line bundles on the finite scheme `T` are trivial.
  have hfree (M : InvertibleSheaf T) :
      Nonempty ((InvertibleSheaf.toFixedRankOne T).obj M ≅ FixedRank.free T 1) :=
    FixedRank.nonempty_iso_free_of_isFinite k _
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := hfree ⟨L, hL⟩, hfree (InvertibleSheaf.trivial T)
  let M : T.Modules := SheafOfModules.unit T.ringCatSheaf
  let e : L ≅ M :=
    ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso (a ≪≫ b.symm)) ≪≫
      InvertibleSheaf.trivialObjIsoUnit T
  have hL' : eulerCharBelow k X ((pushforward γ).obj L) 2 = (T ↘ Spec (.of k)).finrank s := by
    rw [γ.eulerCharBelow_pushforward_of_isAffineHom, eulerCharBelow_congr k e,
      ← Scheme.Hom.eulerCharBelow_pushforward (𝟙 T) k M 2]
    exact Scheme.Hom.eulerCharBelow_pushforward_structureSheaf (𝟙 T) k s 1
  rw [FixedRank.vectorBundleDegree_def, FixedRank.vectorBundleDegree_def, ← hL']
  linear_combination h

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

/-- **An elementary modification raises the degree on fibres by one.** Let `g : Z ⟶ S` be proper
with a section `γ`. If `E₁ ⟶ E₂` is an elementary modification of vector bundles along `γ`, the
degree of `E₂` on every fibre of `g` is one more than that of `E₁`. -/
theorem fiberDegree_eq_add_one {Z S : Scheme.{u}} {g : Z ⟶ S} [IsProper g] {γ : S ⟶ Z}
    (hγ : γ ≫ g = 𝟙 S) {E₁ E₂ : FixedRank Z r} {j : E₁.obj ⟶ E₂.obj}
    (hj : j.hom.IsElementaryModification γ) (s : S) :
    fiberDegree g E₂ s = fiberDegree g E₁ s + 1 := by
  let _ := g.fiberOverSpecResidueField s
  let i := S.fromSpecResidueField s
  have H : IsPullback (g.fiberι s) (g.fiberToSpecResidueField s) g i := .of_hasPullback g i
  -- The section of the fibre given by `γ`.
  let γ' : Spec (S.residueField s) ⟶ g.fiber s := H.lift (i ≫ γ) (𝟙 _) (by simp [hγ])
  have hγ' : γ' ≫ g.fiberToSpecResidueField s = 𝟙 _ := H.lift_snd _ _ _
  have := γ.isClosedImmersion_of_comp_eq_id hγ
  have : Flat (γ ≫ g) := by
    rw [hγ]
    infer_instance
  have hj' : ((FiniteLocallyFreeSheaf.pullback (g.fiberι s)).map j).hom.IsElementaryModification
      γ' :=
    (Hom.isElementaryModification_pullback_map_hom_iff _ j).mpr
      (hj.pullback H (H.of_sections hγ hγ' (H.lift_fst _ _ _)).flip)
  have : IsProper (g.fiber s ↘ Spec (.of (S.residueField s))) :=
    inferInstanceAs (IsProper (pullback.snd g i))
  rw [FixedRank.fiberDegree_def, FixedRank.fiberDegree_def]
  exact hj'.vectorBundleDegree_eq_add_one (S.residueField s) hγ'
    (E₁ := (FixedRank.pullback (g.fiberι s)).obj E₁)
    (E₂ := (FixedRank.pullback (g.fiberι s)).obj E₂)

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
