/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
public import TauCeti.Topology.LocallyConstant.Fiber
import TauCeti.AlgebraicGeometry.IdealSheaf.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation

/-!
# Piecewise ideal sheaves

Let `φ` be a locally constant function on a scheme `X` and `I i` a family of ideal sheaves on `X`
indexed by the values of `φ`. Since the fibres of `φ` are open and disjoint and cover `X`, there is
a unique ideal sheaf `piecewise φ I` that agrees with `I i` on the fibre `φ⁻¹(i)` for every `i`.
Its formation commutes with pullback.

## Main declarations

All names are in the namespace `AlgebraicGeometry.Scheme.IdealSheafData`.

* `piecewise`: the ideal sheaf that agrees with `I i` on `φ⁻¹(i)`.
* `piecewise_eq_iff`: the characterization by its restrictions to the fibres of `φ`.
* `comap_piecewise`: the pullback of a piecewise ideal sheaf is piecewise.
* `mem_support_piecewise`: a point `x` lies in its support if and only if it lies in the support of
  `I (φ x)`.
* `ideal_piecewise`, `fg_ideal_piecewise`: its ideal over an affine open inside `φ⁻¹(i)` is that of
  `I i`, and it is of finite type if all the `I i` are.
* `comap_fiberClopens_ι_eq_bot_iff_of_isSchemeTheoreticallyDominant`: whether an ideal sheaf
  vanishes on the fibre `φ⁻¹(i)` can be tested after pullback along a scheme-theoretically dominant
  morphism.
-/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} {ι : Type*} (φ : LocallyConstant X ι) (I : ι → X.IdealSheafData)

/-- An empty scheme has only one ideal sheaf. -/
instance [IsEmpty X] : Subsingleton X.IdealSheafData where
  allEq I J := (I.support_eq_bot_iff.1 (Closeds.ext (Set.eq_empty_of_isEmpty _))).trans
    (J.support_eq_bot_iff.1 (Closeds.ext (Set.eq_empty_of_isEmpty _))).symm

/-- The fibres of `φ` are disjoint, so the restrictions of the `I i` to them are compatible. -/
private theorem compatible_comap_fiberClopens_ι (i j : ι) {W : Scheme.{u}}
    (a : W ⟶ Scheme.Opens.toScheme (φ.fiberClopens i).toOpens)
    (b : W ⟶ Scheme.Opens.toScheme (φ.fiberClopens j).toOpens)
    (hab : a ≫ Scheme.Opens.ι _ = b ≫ Scheme.Opens.ι _) :
    ((I i).comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens)).comap a =
      ((I j).comap (Scheme.Opens.ι (φ.fiberClopens j).toOpens)).comap b := by
  have h (k : ι) (c : W ⟶ Scheme.Opens.toScheme (φ.fiberClopens k).toOpens) (t : W) :
      φ ((c ≫ Scheme.Opens.ι (φ.fiberClopens k).toOpens) t) = k := by
    rw [Scheme.Hom.comp_apply]
    exact LocallyConstant.mem_fiberClopens.1 (c t).property
  rw [← comap_comp, ← comap_comp, ← hab]
  cases isEmpty_or_nonempty W
  · exact Subsingleton.elim _ _
  · obtain ⟨t⟩ := ‹Nonempty W›
    have hij : i = j := (h i a t).symm.trans (hab ▸ h j b t)
    exact congrArg (fun k ↦ (I k).comap _) hij

/-- The **piecewise ideal sheaf**: for a locally constant function `φ` on `X` and ideal sheaves
`I i` indexed by its values, the ideal sheaf that agrees with `I i` on the fibre `φ⁻¹(i)`. -/
def piecewise : X.IdealSheafData :=
  glue (fun i ↦ (φ.fiberClopens i).toOpens)
    (fun i ↦ (I i).comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens))
    (compatible_comap_fiberClopens_ι φ I) φ.iSup_toOpens_fiberClopens

/-- The piecewise ideal sheaf restricts to `I i` on the fibre `φ⁻¹(i)`. -/
@[simp]
theorem comap_fiberClopens_ι_piecewise (i : ι) :
    (piecewise φ I).comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens) =
      (I i).comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens) :=
  comap_glue ..

/-- Along a morphism whose image lies in the fibre `φ⁻¹(i)`, the piecewise ideal sheaf and `I i`
have the same pullback. -/
theorem comap_piecewise_of_forall_eq (g : Y ⟶ X) {i : ι} (hg : ∀ y, φ (g y) = i) :
    (piecewise φ I).comap g = (I i).comap g := by
  refine comap_eq_comap_of_range_subset (comap_fiberClopens_ι_piecewise φ I i) g ?_
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨y, rfl⟩
  exact LocallyConstant.mem_fiberClopens.2 (hg y)

variable {φ I} in
/-- An ideal sheaf is the piecewise one exactly when it agrees with `I i` on `φ⁻¹(i)` for
every `i`. -/
theorem piecewise_eq_iff {J : X.IdealSheafData} :
    piecewise φ I = J ↔ ∀ i, (I i).comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens) =
      J.comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens) := by
  refine ⟨fun h i ↦ by rw [← h, comap_fiberClopens_ι_piecewise], fun h ↦ ?_⟩
  exact (existsUnique_comap_ι_eq _ _ (compatible_comap_fiberClopens_ι φ I)
    φ.iSup_toOpens_fiberClopens).unique (comap_fiberClopens_ι_piecewise φ I) fun i ↦ (h i).symm

/-- A point `x` lies in the support of the piecewise ideal sheaf if and only if it lies in the
support of `I (φ x)`. -/
@[simp]
theorem mem_support_piecewise {x : X} :
    x ∈ (piecewise φ I).support ↔ x ∈ (I (φ x)).support := by
  obtain ⟨y, hy⟩ : x ∈ Set.range (Scheme.Opens.ι (φ.fiberClopens (φ x)).toOpens) := by
    rw [Scheme.Opens.range_ι]
    exact LocallyConstant.mem_fiberClopens.2 rfl
  have h := SetLike.ext_iff.1 (congrArg support (comap_fiberClopens_ι_piecewise φ I (φ x))) y
  simpa only [support_comap, ← SetLike.mem_coe, Closeds.coe_preimage, Set.mem_preimage, hy] using h

/-- If all the `I i` are equal, the piecewise ideal sheaf is their common value. -/
@[simp]
theorem piecewise_const (J : X.IdealSheafData) : piecewise φ (fun _ ↦ J) = J :=
  piecewise_eq_iff.2 fun _ ↦ rfl

/-- For the constant function with value `i`, the piecewise ideal sheaf is `I i`. -/
@[simp]
theorem piecewise_locallyConstant_const (i : ι) :
    piecewise (LocallyConstant.const X i) I = I i := by
  simpa using comap_piecewise_of_forall_eq (LocallyConstant.const X i) I (𝟙 X) fun _ ↦ rfl

/-- Ideal sheaves that agree on the fibre `φ⁻¹(i)` pull back along `g` to ideal sheaves that agree
on the fibre of `φ ∘ g` over `i`. -/
theorem comap_comap_fiberClopens_ι_eq {J K : X.IdealSheafData} {i : ι}
    (h : J.comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens) =
      K.comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens)) (g : Y ⟶ X) :
    (J.comap g).comap (Scheme.Opens.ι ((φ.comap g.base.hom).fiberClopens i).toOpens) =
      (K.comap g).comap (Scheme.Opens.ι ((φ.comap g.base.hom).fiberClopens i).toOpens) := by
  rw [← comap_comp, ← comap_comp]
  refine comap_eq_comap_of_range_subset h _ ?_
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact LocallyConstant.mem_fiberClopens.2
    (LocallyConstant.mem_fiberClopens (f := φ.comap g.base.hom).1 y.property)

/-- The formation of piecewise ideal sheaves commutes with pullback. -/
theorem comap_piecewise (g : Y ⟶ X) :
    (piecewise φ I).comap g = piecewise (φ.comap g.base.hom) fun i ↦ (I i).comap g :=
  (piecewise_eq_iff.2 fun i ↦
    (comap_comap_fiberClopens_ι_eq φ (comap_fiberClopens_ι_piecewise φ I i) g).symm).symm

/-- Let `g : Y ⟶ X` be scheme-theoretically dominant. An ideal sheaf on `X` vanishes on the fibre
`φ⁻¹(i)` if and only if its pullback to `Y` vanishes on the fibre of `φ ∘ g` over `i`. -/
theorem comap_fiberClopens_ι_eq_bot_iff_of_isSchemeTheoreticallyDominant (g : Y ⟶ X)
    [IsSchemeTheoreticallyDominant g] {J : X.IdealSheafData} {i : ι} :
    J.comap (Scheme.Opens.ι (φ.fiberClopens i).toOpens) = ⊥ ↔
      (J.comap g).comap (Scheme.Opens.ι ((φ.comap g.base.hom).fiberClopens i).toOpens) = ⊥ := by
  classical
  -- An ideal sheaf vanishes on a fibre exactly when its extension by zero from the fibre vanishes.
  have h {Z : Scheme.{u}} (ψ : LocallyConstant Z ι) (K : Z.IdealSheafData) :
      piecewise ψ (fun k ↦ if k = i then K else ⊥) = ⊥ ↔
        K.comap (Scheme.Opens.ι (ψ.fiberClopens i).toOpens) = ⊥ := by
    simp only [piecewise_eq_iff, comap_bot]
    refine ⟨fun h ↦ by simpa using h i, fun h k ↦ ?_⟩
    split_ifs with hk
    · exact hk ▸ h
    · exact comap_bot _
  rw [← h, ← h, ← comap_eq_bot_iff_of_isSchemeTheoreticallyDominant g, comap_piecewise]
  simp only [apply_ite (comap · g), comap_bot]

/-- Over an affine open inside the fibre `φ⁻¹(i)`, the piecewise ideal sheaf has the same ideal
as `I i`. -/
theorem ideal_piecewise {W : X.affineOpens} {i : ι} (hW : ∀ x ∈ W.val, φ x = i) :
    (piecewise φ I).ideal W = (I i).ideal W :=
  ideal_eq_of_comap_eq (comap_fiberClopens_ι_piecewise φ I i) fun x hx ↦ by
    rw [Scheme.Opens.opensRange_ι]
    exact LocallyConstant.mem_fiberClopens.2 (hW x hx)

/-- If the ideal sheaves `I i` are of finite type, so is the piecewise ideal sheaf. -/
theorem fg_ideal_piecewise (hI : ∀ i (W : X.affineOpens), ((I i).ideal W).FG)
    (W : X.affineOpens) : ((piecewise φ I).ideal W).FG := by
  refine fg_ideal_of_forall_exists_fg _ (fun x ↦ ?_) W
  obtain ⟨W, hW, hxW, hle⟩ := exists_isAffineOpen_mem_and_subset
    (U := (φ.fiberClopens (φ x)).toOpens) (LocallyConstant.mem_fiberClopens.2 rfl)
  refine ⟨⟨W, hW⟩, hxW, ?_⟩
  rw [ideal_piecewise φ I (i := φ x) fun y hy ↦ LocallyConstant.mem_fiberClopens.1 (hle hy)]
  exact hI _ _

end AlgebraicGeometry.Scheme.IdealSheafData
