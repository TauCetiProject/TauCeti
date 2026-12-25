/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.FieldTower
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Cohomology of line bundles on the projective line

On a scheme isomorphic to the projective line, a line bundle of degree at least `-1` has
vanishing first cohomology, and a line bundle of negative degree has no nonzero global sections.
On the projective line, a line bundle of degree `d` has `dim H⁰ = max (d + 1) 0`. A scheme `E`
over a field `k`, identified over `k` with `ℙ¹_κ` for a field extension `κ` of `k`, has
`dim_k H⁰(E, 𝒪_E) = [κ : k]` (`finrank_cohomology_zero_trivial_of_iso`).

## References

* Adapted from
  [QPainleve's projective-line cohomology](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/ProjectiveSpectrum/ProjectiveLine/Cohomology.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable {Y : Scheme.{u}} {κ : Type u} [Field κ]

/-- On the projective line, a line bundle of degree at least `-1` has vanishing first
cohomology. -/
theorem subsingleton_cohomology_one (N : InvertibleSheaf (projectiveLine κ))
    (hN : -1 ≤ N.eulerDegree κ) : Subsingleton (Cohomology N.obj 1) := by
  obtain ⟨e⟩ := (nonempty_iso_twistingSheaf_iff κ N _).mpr rfl
  exact (subsingleton_cohomology_congr e 1).mpr
    ((Pi.basisFun κ (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by simp; omega) Nat.one_pos)

/-- On a scheme identified with the projective line over `κ`, a line bundle of degree at
least `-1` has vanishing first cohomology. -/
theorem subsingleton_cohomology_one_of_iso (e : projectiveLine κ ≅ Y) (N : InvertibleSheaf Y)
    (hN : -1 ≤ ((InvertibleSheaf.pullback e.hom).obj N).eulerDegree κ) :
    Subsingleton (Cohomology N.obj 1) := by
  have h := subsingleton_cohomology_one ((InvertibleSheaf.pullback e.hom).obj N) hN
  rw [InvertibleSheaf.pullback_obj_obj] at h
  let := overOfIso e
  have := isOver_hom_of_iso e
  exact (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso κ N.obj 1).toEquiv.subsingleton_congr.mp h

/-- On a scheme identified with the projective line over `κ`, a line bundle of negative degree
has no nonzero global sections. -/
theorem subsingleton_sections_of_iso (e : projectiveLine κ ≅ Y) (N : InvertibleSheaf Y)
    (hN : ((InvertibleSheaf.pullback e.hom).obj N).eulerDegree κ < 0) :
    Subsingleton Γ(N.obj, ⊤) := by
  let P := (InvertibleSheaf.pullback e.hom).obj N
  obtain ⟨t⟩ := (nonempty_iso_twistingSheaf_iff κ P (P.eulerDegree κ)).mpr rfl
  have h := (Scheme.Modules.subsingleton_cohomology_congr t 0).mpr
    (TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hN
      (Pi.basisFun κ (Fin 2)))
  rw [InvertibleSheaf.pullback_obj_obj] at h
  let := overOfIso e
  have := isOver_hom_of_iso e
  let c := (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso κ N.obj 0).toEquiv.trans
    (cohomologyZeroEquiv N.obj).toEquiv
  exact c.subsingleton_congr.mp h

/-- A scheme `E` over a field `k`, identified with the projective line over a field extension `κ`
of `k` by an isomorphism `e : ℙ¹_κ ≅ E` over `k`, has `dim_k H⁰(E, 𝒪_E) = [κ : k]`. -/
theorem finrank_cohomology_zero_trivial_of_iso {k : Type u} [Field k] [Algebra k κ]
    {E : Scheme.{u}} [E.Over (Spec (.of k))] (e : projectiveLine κ ≅ E)
    (he : e.hom ≫ (E ↘ Spec (.of k)) =
      (projectiveLine κ ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial E).obj 0) = Module.finrank k κ := by
  -- The projective line over `κ` lies over `k` through the field extension.
  let : (projectiveLine κ).Over (Spec (.of k)) :=
    ⟨(projectiveLine κ ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))⟩
  have : e.hom.IsOver (Spec (.of k)) := ⟨he⟩
  rw [← Scheme.Hom.finrank_cohomology_trivial_of_isIso e.hom k 0,
    Scheme.Modules.finrank_cohomology_eq_finrank_mul (κ := κ) rfl,
    finrank_cohomology_zero_trivial, mul_one]

variable (κ)

/-- A line bundle `L` of degree `d` on the projective line has
`dim_κ H⁰(ℙ¹_κ, L) = max (d + 1) 0`. -/
theorem finrank_cohomology_zero (L : InvertibleSheaf (projectiveLine κ)) :
    Module.finrank κ (Cohomology L.obj 0) = (L.eulerDegree κ + 1).toNat := by
  obtain ⟨e⟩ := (nonempty_iso_twistingSheaf_iff κ L _).mpr rfl
  rw [finrank_cohomology_congr κ e, finrank_cohomology_zero_twistingSheaf]

/-- The twist `A ⊗ B^∨` of line bundles on the projective line has vanishing first cohomology
when `deg B ≤ deg A + 1`, since it has degree at least `-1`. -/
theorem subsingleton_cohomology_one_tensor_dual {A B : InvertibleSheaf (projectiveLine κ)}
    (h : B.eulerDegree κ ≤ A.eulerDegree κ + 1) :
    Subsingleton (Cohomology (A.obj ⊗ B.dual.obj) 1) := by
  refine (subsingleton_cohomology_congr (InvertibleSheaf.tensorProductObjIso A B.dual) 1).mp
    (subsingleton_cohomology_one (InvertibleSheaf.tensorProduct A B.dual) ?_)
  simp only [InvertibleSheaf.eulerDegree_tensorProduct, InvertibleSheaf.eulerDegree_dual]
  omega

end TauCeti.AlgebraicGeometry.projectiveLine
