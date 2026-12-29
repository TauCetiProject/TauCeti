/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import TauCeti.Algebra.Homology.LinearHomComplex.Adjunction
import TauCeti.Algebra.Homology.LinearHomComplex.KInjective

/-!
# Adjunction on Hom complexes with K-injective replacement

The termwise Hom-complex adjunction compares the Hom complex out of a
complex receiving a map from `F(K)` with the Hom complex from `K` to `G(I)`.
The comparison is a quasi-isomorphism when this map is a quasi-isomorphism and
`I` is K-injective. When the
left adjoint is exact, the termwise right adjoint preserves
K-injectivity, so both complexes compute the derived Hom complexes.
-/

public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex TauCeti

namespace CategoryTheory.Adjunction

universe u₁ u₂ v

variable (R : Type*) [Ring R] {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Abelian D] [Linear R C] [Linear R D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Linear R] (adj : F ⊣ G)

local notation "Fℤ" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "Gℤ" => @Functor.mapHomologicalComplex ℤ D C _ _ _ _ G
  (@Functor.preservesZeroMorphisms_of_additive D C _ _ _ _ G adj.right_adjoint_additive)
  (ComplexShape.up ℤ)

variable {K K' : CochainComplex C ℤ} {J J' : CochainComplex D ℤ}

/-- The Hom-complex comparison given by precomposition with `s` followed by transposition
along the adjunction. -/
def linearHomComplexReplacementMap (s : (Fℤ).obj K ⟶ J) (I : CochainComplex D ℤ) :
    linearHomComplex R J I ⟶ linearHomComplex R K ((Gℤ).obj I) :=
  linearHomComplexPrecomp R s I ≫ (adj.linearHomComplexIso R K I).hom

/-- The comparison factors as precomposition with the resolution map followed by
the Hom-complex adjunction. -/
theorem linearHomComplexReplacementMap_def (s : (Fℤ).obj K ⟶ J) (I : CochainComplex D ℤ) :
    adj.linearHomComplexReplacementMap R (K := K) s I =
      linearHomComplexPrecomp R s I ≫ (adj.linearHomComplexIso R K I).hom := by rfl

/-- The replacement comparison transposes each component after precomposition. -/
@[simp]
theorem linearHomComplexReplacementMap_f_v (s : (Fℤ).obj K ⟶ J) (I : CochainComplex D ℤ)
    {n : ℤ} (z : Cochain J I n) (p q : ℤ) (hpq : p + n = q) :
    (dsimp% only [linearHomComplex_X]
      (((adj.linearHomComplexReplacementMap R (K := K) s I).f n).hom z).v p q hpq) =
      adj.homEquiv (K.X p) (I.X q) (s.f p ≫ z.v p q hpq) := by
  simp only [linearHomComplexReplacementMap_def, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [linearHomComplexIso_hom_f_v, linearHomComplexPrecomp_f_apply]
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]

/-- In degree zero, the replacement comparison sends the cochain of a chain map to the cochain
of its transpose after precomposition. -/
theorem linearHomComplexReplacementMap_ofHom (s : (Fℤ).obj K ⟶ J)
    {I : CochainComplex D ℤ} (b : J ⟶ I) :
    letI := adj.right_adjoint_additive
    (dsimp% only [linearHomComplex_X]
      (((adj.linearHomComplexReplacementMap R (K := K) s I).f 0).hom (Cochain.ofHom b))) =
      Cochain.ofHom ((adj.mapHomologicalComplex (.up ℤ)).homEquiv K I (s ≫ b)) := by
  let := adj.right_adjoint_additive
  apply Cochain.ext₀
  intro p
  rw [linearHomComplexReplacementMap_f_v, Cochain.ofHom_v, Cochain.ofHom_v,
    adj.mapHomologicalComplex_homEquiv_f, HomologicalComplex.comp_f]

/-- The replacement comparison is natural in the source complex for maps commuting
with the resolution maps. -/
@[reassoc]
theorem linearHomComplexReplacementMap_naturality_left (s : (Fℤ).obj K ⟶ J) (s' : (Fℤ).obj K' ⟶ J')
    (a : K ⟶ K') (b : J ⟶ J') (h : s ≫ b = (Fℤ).map a ≫ s')
    (I : CochainComplex D ℤ) :
    linearHomComplexPrecomp R b I ≫ adj.linearHomComplexReplacementMap R (K := K) s I =
      adj.linearHomComplexReplacementMap R (K := K') s' I ≫
        linearHomComplexPrecomp R a ((Gℤ).obj I) := by
  simp only [linearHomComplexReplacementMap_def, Category.assoc,
    ← Adjunction.linearHomComplexIso_naturality_left]
  rw [← Category.assoc, ← linearHomComplexPrecomp_comp,
    ← Category.assoc, ← linearHomComplexPrecomp_comp, h]

/-- The replacement comparison is natural in the target complex. -/
@[reassoc]
theorem linearHomComplexReplacementMap_naturality_right (s : (Fℤ).obj K ⟶ J)
    {I I' : CochainComplex D ℤ} (b : I ⟶ I') :
    linearHomComplexPostcomp R J b ≫ adj.linearHomComplexReplacementMap R (K := K) s I' =
      adj.linearHomComplexReplacementMap R (K := K) s I ≫
        linearHomComplexPostcomp R K ((Gℤ).map b) := by
  simp only [linearHomComplexReplacementMap_def, Category.assoc,
    ← Adjunction.linearHomComplexIso_naturality_right]
  rw [← Category.assoc, ← linearHomComplexPrecomp_postcomp_comm, Category.assoc]

/-- The comparison is a quasi-isomorphism if the resolution map is a quasi-isomorphism and
the target complex is K-injective. -/
instance quasiIso_linearHomComplexReplacementMap (s : (Fℤ).obj K ⟶ J) [QuasiIso s]
    (I : CochainComplex D ℤ) [I.IsKInjective] :
    QuasiIso (adj.linearHomComplexReplacementMap R (K := K) s I) := by
  have := quasiIso_linearHomComplexPrecomp R s I
  rw [linearHomComplexReplacementMap_def]
  infer_instance

end CategoryTheory.Adjunction
