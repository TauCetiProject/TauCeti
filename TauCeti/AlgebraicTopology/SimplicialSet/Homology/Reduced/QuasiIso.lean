/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced

/-!
# Homology isomorphisms are isomorphisms on reduced homology

The reduced homology of a simplicial set `X` is the homology of its augmented chain complex
`SSet.augmentedChainComplex`, which is also defined in degree `-1`. A map `f : X ⟶ Y` which induces
isomorphisms on homology in all degrees induces isomorphisms on reduced homology in all degrees,
including degree `-1`.

## Main results

* `SSet.quasiIso_augmentedChainComplexMap`: if `f` induces a quasi-isomorphism of chain complexes,
  then it induces a quasi-isomorphism of augmented chain complexes.
* `SSet.isIso_homologyMap_augmentedChainComplexMap_one_of_isIso_homologyMap_zero`,
  `SSet.isIso_homologyMap_augmentedChainComplexMap_zero_of_isIso_homologyMap_zero`: if `f` induces
  an isomorphism on `H₀`, then it induces isomorphisms on reduced homology in degrees `0` and `-1`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.1.
-/

public section

open CategoryTheory Limits

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] {X Y : SSet.{w}} (f : X ⟶ Y) (R : C)

/-- A map which induces an isomorphism on `H₀` induces an isomorphism on reduced homology in degree
`0`, which is the kernel of the augmentation of `H₀`. The degrees of the augmented chain complex are
larger by one. -/
lemma isIso_homologyMap_augmentedChainComplexMap_one_of_isIso_homologyMap_zero
    [IsIso (SSet.homologyMap f R 0)] :
    IsIso (HomologicalComplex.homologyMap (augmentedChainComplexMap f R) 1) := by
  let φ : Arrow.mk (X.homology₀ε R) ≅ Arrow.mk (Y.homology₀ε R) :=
    Arrow.isoMk (asIso (SSet.homologyMap f R 0)) (Iso.refl R) (by simp)
  let e := KernelFork.mapIsoOfIsLimit (X.augmentedHomologyιZeroIsKernel R)
    (Y.augmentedHomologyιZeroIsKernel R) φ
  have he : HomologicalComplex.homologyMap (augmentedChainComplexMap f R) 1 = e.hom := by
    rw [← cancel_mono (Y.augmentedHomologyι R 0), augmentedHomologyι_naturality]
    -- The inclusions of the two kernel forks are by definition `augmentedHomologyι` in degree `0`,
    -- and the left component of `φ.hom` is by definition the map on `H₀`.
    have hι : e.hom ≫ Y.augmentedHomologyι R 0 =
        X.augmentedHomologyι R 0 ≫ SSet.homologyMap f R 0 := by
      rw [KernelFork.mapIsoOfIsLimit_hom]
      exact KernelFork.mapOfIsLimit_ι _ (Y.augmentedHomologyιZeroIsKernel R) φ.hom
    exact hι.symm
  exact he ▸ e.isIso_hom

/-- A map which induces an isomorphism on `H₀` induces an isomorphism on reduced homology in degree
`-1`, which is degree `0` of the augmented chain complex. This homology is `R` for the empty
simplicial set and zero otherwise. If `X` is empty and `Y` is not, then `R` is a retract of
`H₀(Y; R)`, which is zero. -/
lemma isIso_homologyMap_augmentedChainComplexMap_zero_of_isIso_homologyMap_zero
    [IsIso (SSet.homologyMap f R 0)] :
    IsIso (HomologicalComplex.homologyMap (augmentedChainComplexMap f R) 0) := by
  have hf := augmentedHomologyZeroπ_naturality f R
  by_cases hX : X.Nonempty
  · have : Y.Nonempty := hX.map (f.app _)
    exact ((X.augmentedChainComplex_exactAt_zero R).isZero_homology).isIso
      ((Y.augmentedChainComplex_exactAt_zero R).isZero_homology) _
  have := X.isIso_augmentedHomologyZeroπ hX R
  by_cases hY : Y.Nonempty
  · have hε : X.homology₀ε R = 0 := homology₀_hom_ext R fun x ↦ (hX ⟨x⟩).elim
    have hR : IsZero R := by
      obtain ⟨y⟩ := hY
      rw [IsZero.iff_id_eq_zero, ← ιHomology₀_homology₀ε R y,
        ← IsIso.inv_hom_id_assoc (SSet.homologyMap f R 0) (Y.homology₀ε R),
        homologyMap_homology₀ε, hε, comp_zero, comp_zero]
    exact (hR.of_iso (asIso (X.augmentedHomologyZeroπ R)).symm).isIso
      ((Y.augmentedChainComplex_exactAt_zero R).isZero_homology) _
  · have := Y.isIso_augmentedHomologyZeroπ hY R
    exact IsIso.of_isIso_fac_left hf

/-- **Homology isomorphisms are isomorphisms on reduced homology.** If a map of simplicial sets
induces a quasi-isomorphism of chain complexes, then it induces a quasi-isomorphism of augmented
chain complexes. -/
theorem quasiIso_augmentedChainComplexMap [QuasiIso (chainComplexMap f R)] :
    QuasiIso (augmentedChainComplexMap f R) where
  quasiIsoAt k := by
    have (n : ℕ) : IsIso (SSet.homologyMap f R n) :=
      inferInstanceAs (IsIso (HomologicalComplex.homologyMap (chainComplexMap f R) n))
    rw [quasiIsoAt_iff_isIso_homologyMap]
    match k with
    | 0 => exact isIso_homologyMap_augmentedChainComplexMap_zero_of_isIso_homologyMap_zero f R
    | 1 => exact isIso_homologyMap_augmentedChainComplexMap_one_of_isIso_homologyMap_zero f R
    | n + 2 =>
      have h := augmentedHomologyι_naturality f R (n + 1)
      have : IsIso (HomologicalComplex.homologyMap (augmentedChainComplexMap f R) (n + 1 + 1) ≫
          Y.augmentedHomologyι R (n + 1)) := h ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ (Y.augmentedHomologyι R (n + 1))

end SSet
