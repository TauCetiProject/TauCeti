/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.EtaleNeighborhood

/-!
# Complexes of étale sheaves on étale neighbourhoods of a geometric point

Let `Λ` be a ring and `K` an object of the derived category of étale sheaves of `Λ`-modules on a
scheme `X`, with cohomology in degrees `≤ c`. If the top cohomology sheaf `Hᶜ(K)` is the constant
sheaf on a finitely generated module, then on an étale neighbourhood of a given geometric point it
is the image of a morphism to `K` from the constant sheaf on a finite free module, placed in degree
`c`. The cone of this morphism has cohomology in degrees `≤ c - 1`, so this is the inductive step in
the local approximation of `K` by complexes of constant sheaves on finite free modules.

## Main results

* `DerivedCategory.exists_distTriang_smallEtalePullback`: the distinguished triangle on an étale
  neighbourhood given by such a morphism.

## References

* The Stacks Project, Tag 03TT.
-/

public section

universe w₁ w₂ u

open CategoryTheory Limits Pretriangulated HomologicalComplex AlgebraicGeometry Scheme
  TauCeti.AlgebraicGeometry.Scheme

namespace DerivedCategory

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

/-- Let `K` be a complex with cohomology in degrees `≤ c` whose cohomology sheaf in degree `c` is
the constant sheaf on a finitely generated module. On an étale neighbourhood of a given geometric
point, there is a morphism to `K` from the constant sheaf on a finite free module, placed in degree
`c`, whose cone has cohomology in degrees `≤ c - 1`. -/
theorem exists_distTriang_smallEtalePullback
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) (c : ℤ) [K.IsLE c]
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M]
    (e : (homologyFunctor _ c).obj K ≅ (constantSheaf (smallEtaleTopology X) _).obj M)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    ∃ (U : Scheme.{u}) (f : U ⟶ X) (_ : Etale f) (t : Spec (.of Ω) ⟶ U) (n : ℕ), t ≫ f = s ∧
      ∀ [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))],
        ∃ T ∈ distTriang (DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))),
          Nonempty (T.obj₁ ≅ (singleFunctor _ c).obj
            ((constantSheaf (smallEtaleTopology U) _).obj (.of Λ (Fin n → Λ)))) ∧
          Nonempty (T.obj₂ ≅ (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) ∧
          T.obj₃.IsLE (c - 1) := by
  obtain ⟨L, _, ⟨eL⟩⟩ := K.exists_iso_Q_obj_of_isLE c
  have : IsIso (L.homologyι c) := L.isIso_homologyι c (c + 1) (by simp)
    ((L.isZero_of_isStrictlyLE c (c + 1) (by lia)).eq_of_tgt _ _)
  let e' : L.opcycles c ≅ (constantSheaf (smallEtaleTopology X) _).obj M :=
    (asIso (L.homologyι c)).symm ≪≫ ((homologyFunctorFactors _ c).app L).symm ≪≫
      (homologyFunctor _ c).mapIso eL.symm ≪≫ e
  -- Lift a surjection from a finite free constant sheaf onto the cohomology sheaf to the complex.
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  let P := ModuleCat.of Λ (Fin n → Λ)
  have : Epi (ModuleCat.ofHom (X := P) π) := (ModuleCat.epi_iff_surjective _).2 hπ
  have : (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).IsLeftAdjoint :=
    (constantSheafAdj _ _ (Etale.mkIdTerminal X)).isLeftAdjoint
  let q := (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).map
    (ModuleCat.ofHom (X := P) π) ≫ e'.inv
  have : Epi q := epi_comp _ _
  obtain ⟨U, f, hf, t, g, ht, hg⟩ :=
    Sheaf.exists_epi_comp_smallEtalePullback_map (L.pOpcycles c) q s
  refine ⟨U, f, hf, t, n, ht, ?_⟩
  intro
  let F := f.smallEtalePullback (ModuleCat.{u} Λ)
  let L' : CochainComplex _ ℤ := (F.mapHomologicalComplex (.up ℤ)).obj L
  have : Epi (g ≫ L'.pOpcycles c) := by
    have h : L'.pOpcycles c ≫ ((L.sc c).mapOpcyclesIso F).hom = F.map (L.pOpcycles c) :=
      ((L.sc c).rightHomologyData.map F).pOpcycles_comp_opcyclesIso_hom
    rw [← h, ← Category.assoc] at hg
    exact (epi_comp_iff_of_isIso _ _).1 hg
  have : L'.IsStrictlyLE c := inferInstance
  obtain ⟨T, hT, h₁, ⟨e₂⟩, h₃⟩ := exists_distTriang_of_epi_comp_pOpcycles L' c g
  exact ⟨T, hT, h₁, ⟨e₂ ≪≫ (F.mapDerivedCategoryFactors.app L).symm ≪≫
    F.mapDerivedCategory.mapIso eL.symm⟩, h₃⟩

end DerivedCategory
