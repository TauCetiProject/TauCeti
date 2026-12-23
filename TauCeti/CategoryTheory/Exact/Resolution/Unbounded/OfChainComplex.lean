/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.CategoryTheory.Exact.Resolution.Unbounded.Basic
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Projective resolutions in exact categories from chain complexes

An unbounded projective resolution relative to an exact structure `E`
(`TauCeti.ExactStructure.ProjectiveResolution`) carries its syzygies as data. This file recovers
them from a chain complex `K` indexed by `ℕ` with `E`-projective terms. The `n`-th syzygy is the
object of opcycles `Kₙ / im d`, and the condition is that the sequences

```text
Kₙ₊₁ / im d ⟶ Kₙ ⟶ Kₙ / im d
```

are conflations of `E`. Splicing them gives back `K`, and an augmentation `K ⟶ X[0]` which is a
quasi-isomorphism identifies the resolved object `K₀ / im d` with `X`.

## Main definitions

* `TauCeti.ExactStructure.ProjectiveResolution.ofChainComplex`: the relative projective resolution
  given by a chain complex.
* `TauCeti.ExactStructure.ProjectiveResolution.ofChainComplexIso`: its spliced complex is the
  original complex.
* `TauCeti.ExactStructure.ProjectiveResolution.ofChainComplexZIso`: the object it resolves, from
  an augmentation of the complex.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Section 12.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure.ProjectiveResolution

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [CategoryWithHomology C] {E : ExactStructure C} (K : ChainComplex C ℕ)

/-- A chain complex with relatively projective terms, such that each
`Kₙ₊₁ / im d ⟶ Kₙ ⟶ Kₙ / im d` is a conflation, is a relative projective resolution of
`K₀ / im d`. -/
noncomputable def ofChainComplex (hK : ∀ n, E.isProjective (K.X n))
    (h : ∀ n, E.Conflation
      (ShortComplex.mk (K.fromOpcycles (n + 1) n) (K.pOpcycles n)
        (K.fromOpcycles_pOpcycles (n + 1) n))) :
    E.ProjectiveResolution where
  Z n := K.opcycles n
  X n := K.X n
  ι n := K.fromOpcycles (n + 1) n
  π n := K.pOpcycles n
  ι_π n := K.fromOpcycles_pOpcycles (n + 1) n
  conflation := h
  projective := hK

variable {K} (hK : ∀ n, E.isProjective (K.X n))
  (h : ∀ n, E.Conflation
    (ShortComplex.mk (K.fromOpcycles (n + 1) n) (K.pOpcycles n)
      (K.fromOpcycles_pOpcycles (n + 1) n)))

/-- The spliced complex of the resolution given by a chain complex is that chain complex. -/
noncomputable def ofChainComplexIso : (ofChainComplex K hK h).complex ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro _ n rfl
    simp [d_def, ofChainComplex])

/-- The resolution given by a chain complex `K` resolves `X`, for an augmentation `K ⟶ X[0]` which
is a quasi-isomorphism. -/
noncomputable def ofChainComplexZIso {X : C} (π : K ⟶ (ChainComplex.single₀ C).obj X)
    [QuasiIso π] : (ofChainComplex K hK h).Z 0 ≅ X :=
  (K.isoHomologyι₀).symm ≪≫ isoOfQuasiIsoAt π 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 X

/-- Under the identifications of the terms and of the resolved object, the first deflation of the
resolution given by a chain complex is the augmentation in degree zero. -/
theorem π_zero_comp_ofChainComplexZIso_hom {X : C} (π : K ⟶ (ChainComplex.single₀ C).obj X)
    [QuasiIso π] : (ofChainComplex K hK h).π 0 ≫ (ofChainComplexZIso hK h π).hom =
      (ofChainComplexIso hK h).hom.f 0 ≫ π.f 0 := by
  let L := (HomologicalComplex.single C (ComplexShape.down ℕ) 0).obj X
  have hs : (ChainComplex.isoHomologyι₀ L).inv ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 X).hom =
        (HomologicalComplex.singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0 X).inv := by
    rw [Iso.inv_comp_eq, HomologicalComplex.isoHomologyι_hom,
      HomologicalComplex.homologyι_singleObjOpcyclesSelfIso_inv]
  have hπ : K.pOpcycles 0 ≫ (ofChainComplexZIso hK h π).hom = π.f 0 := by
    refine (congrArg (K.pOpcycles 0 ≫ ·)
      ((ChainComplex.isoHomologyι₀_inv_naturality_assoc π _).trans
        (congrArg (HomologicalComplex.opcyclesMap π 0 ≫ ·) hs))).trans ?_
    refine (HomologicalComplex.p_opcyclesMap_assoc π 0 _).trans ?_
    refine (congrArg (π.f 0 ≫ ·)
      (HomologicalComplex.pOpcycles_singleObjOpcyclesSelfIso_inv _ 0 X)).trans ?_
    -- In degree zero, the identification of the term of a single complex is the identity.
    exact Category.comp_id _
  exact hπ.trans (Category.id_comp _).symm

end TauCeti.ExactStructure.ProjectiveResolution
