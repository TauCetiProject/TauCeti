/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.StructureSheaf
import TauCeti.AlgebraicGeometry.Cohomology.LocalRank
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Fiber.Vanishing
import TauCeti.AlgebraicGeometry.Curves.AffineCover
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic

/-!
# High-degree line bundles on families of curves over Noetherian rings

For a smooth proper family of geometrically connected curves, the inequality
`deg > 2g - 2` on each closed fibre implies finite projectivity and affine base change for
global sections, lifting from quotient rings and vanishing of first cohomology. The rank at
each closed point is `deg + 1 - g`, using the degree and genus of that fibre.

Let `C` be a smooth proper geometrically connected curve over a field `k`, and let
`L` be a line bundle on `C ×ₖ Spec R`. If `R` is Noetherian and the degree of `L`
on every closed fibre is greater than `2g - 2`, then first cohomology vanishes.
Zeroth cohomology is finite projective and its formation commutes with arbitrary
affine base change. The rank of zeroth cohomology is `d + 1 - g` at a prime where
the fibre degree is `d > 2g - 2`; this pointwise formula needs the bound only at
the chosen prime. If the closed-fibre degrees all equal `d > 2g - 2`, then zeroth
cohomology has constant rank `d + 1 - g`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open Module (finrank rankAtStalk)
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

namespace InvertibleSheaf

section Noetherian

variable [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]

/-- Let `L` be a line bundle on a smooth proper family of geometrically connected curves over
a Noetherian affine base. If `deg > 2g - 2` on each closed fibre, global sections are finite
projective of rank `deg + 1 - g` at each closed point, first cohomology vanishes and global
sections commute with every affine base change. Both `deg` and `g` may vary. -/
theorem finite_and_projective_and_subsingleton_cohomology_of_two_mul_genus_sub_two_lt_eulerDegree
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (fiberCohomologyFinrank (trivial X).obj (X ↘ Spec (.of R)) 1 p : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Module.Finite R (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 0) ∧
      (∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
        (rankAtStalk (Cohomology L.obj 0) p : ℤ) =
          (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + 1 -
            fiberCohomologyFinrank (trivial X).obj (X ↘ Spec (.of R)) 1 p) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.algebraMap R A)), Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0) := by
  have hfiber (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :=
    L.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber_of_smooth p (hL p hp)
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  obtain ⟨hv, hf, hp, hbc⟩ :=
    finite_and_projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
      L.obj (fun x ↦ L.obj.flat_stalk_over_base R x) (fun I hI ↦ by
        simpa only [residueFiber_obj] using (hfiber ⟨I, hI.isPrime⟩ hI).1)
  refine ⟨hf, hp, ?_, hv, hbc⟩
  intro p hmax
  let K := p.asIdeal.ResidueField
  let e := LinearEquiv.ofBijective _ (hbc K (Limits.pullback (X ↘ Spec (.of R))
    (Spec.algebraMap R K)) (IsPullback.of_hasPullback _ _))
  rw [Module.rankAtStalk_eq, e.finrank_eq, ← residueFiber_obj L p]
  exact (hfiber p hmax).2

/-- On a smooth proper family of geometrically connected curves over a Noetherian affine
base, sections of a line bundle of degree greater than `2g - 2` on each closed fibre lift
from any quotient of the base ring. Here `g` is the genus of the corresponding fibre. -/
theorem surjective_pullbackSections_of_two_mul_genus_sub_two_lt_eulerDegree
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (fiberCohomologyFinrank (trivial X).obj (X ↘ Spec (.of R)) 1 p : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField)
    {A : Type u} [CommRing A] [Algebra R A] (hA : Function.Surjective (algebraMap R A))
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)) :
    Function.Surjective (g.pullbackSections L.obj ⊤) := by
  apply surjective_pullbackSections_of_surjective_cohomologyBaseChange_zero H.toCommSq _ hA
  obtain ⟨_, _, _, _, hbc⟩ :=
    L.finite_and_projective_and_subsingleton_cohomology_of_two_mul_genus_sub_two_lt_eulerDegree hL
  exact (hbc A Y H).2

end Noetherian

end InvertibleSheaf

section FixedCurve

variable {k : Type u} [Field k] [Algebra k R] {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyConnected (C ↘ Spec (.of k))]
    {g : X ⟶ C}

/-- Above degree `2g - 2`, the first cohomology on the residue fibre vanishes and
the zeroth cohomology has dimension `deg(L) + 1 - g`. Here `g` is the genus of
the fixed curve over the ground field. -/
theorem InvertibleSheaf.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (p : PrimeSpectrum R)
    (hL : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology (L.residueFiber p).obj 1) ∧
      (finrank p.asIdeal.ResidueField (Cohomology (L.residueFiber p).obj 0) : ℤ) =
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + 1 -
          finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  let f := X ↘ Spec (.of R)
  have : IsProper f := MorphismProperty.of_isPullback hX inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback hX inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback hX inferInstance
  rw [← hX.fiberCohomologyFinrank_trivial_eq_finrank_cohomology 1 p] at hL ⊢
  exact L.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber_of_smooth p hL

variable [IsNoetherianRing R]

private theorem cohomology_of_highDegree_closedFibers
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology L.obj 1) ∧ Module.Finite R (Cohomology L.obj 0) ∧
      Module.Projective R (Cohomology L.obj 0) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        {j : Y ⟶ X}
        (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)),
        Function.Bijective (cohomologyBaseChange hY.toCommSq L.obj 0) := by
  let f := X ↘ Spec (.of R)
  have : IsProper f := MorphismProperty.of_isPullback hX inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback hX inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback hX inferInstance
  obtain ⟨hf, hp, -, hv, hbc⟩ :=
    L.finite_and_projective_and_subsingleton_cohomology_of_two_mul_genus_sub_two_lt_eulerDegree
      (R := R) fun p h ↦ by
        rw [hX.fiberCohomologyFinrank_trivial_eq_finrank_cohomology 1 p]
        exact hL p h
  exact ⟨hv, hf, hp, hbc⟩

namespace InvertibleSheaf

/-- If a line bundle on the base change of a fixed curve to a Noetherian affine base has
degree greater than `2g - 2` on each closed fibre, first cohomology vanishes and zeroth
cohomology is finite projective. -/
theorem subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_of_curve_baseChange
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology L.obj 1) ∧ Module.Finite R (Cohomology L.obj 0) ∧
      Module.Projective R (Cohomology L.obj 0) := by
  obtain ⟨hv, hf, hp, -⟩ := cohomology_of_highDegree_closedFibers hX L hL
  exact ⟨hv, hf, hp⟩

end InvertibleSheaf

/-- Zeroth cohomology of a high-degree line bundle on a fixed curve commutes with every
affine base change from a Noetherian affine base. The degree bound is imposed on the closed
fibres, and the comparison is the canonical cohomology base-change map. -/
theorem InvertibleSheaf.bijective_cohomologyBaseChange_zero_of_curve_baseChange
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Function.Bijective (cohomologyBaseChange hY.toCommSq L.obj 0) :=
  (cohomology_of_highDegree_closedFibers hX L hL).2.2.2 A Y hY

/-- If the chosen fibre has nonzero zeroth cohomology, a line bundle of degree greater than
`2g - 2` on every closed fibre admits a global section nonzero on that fibre. -/
theorem InvertibleSheaf.exists_section_fiberι_ne_zero (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (p : PrimeSpectrum R)
    (hp : 0 < fiberCohomologyFinrank L.obj (X ↘ Spec (.of R)) 0 p)
    (hL : ∀ q : PrimeSpectrum R, q.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber q).eulerDegree q.asIdeal.ResidueField) :
    ∃ s : Γ(L.obj, ⊤), ((X ↘ Spec (.of R)).fiberι p).pullbackSections L.obj ⊤ s ≠ 0 :=
  exists_pullbackSections_fiberι_ne_zero_of_surjective_cohomologyBaseChange_zero L.obj p hp
    fun H ↦ (L.bijective_cohomologyBaseChange_zero_of_curve_baseChange hX H hL).surjective

/-- At a high-degree residue fibre the rank of zeroth cohomology is its degree plus one
minus the genus. The degree condition is imposed at the chosen prime. -/
theorem
    InvertibleSheaf.rankAtStalk_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_curve_baseChange
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (p : PrimeSpectrum R)
    (hp : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    (rankAtStalk (Cohomology L.obj 0) p : ℤ) =
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + 1 -
        finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : Flat (C ↘ Spec (.of k)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : ConnectedSpace C :=
    GeometricallyConnected.connectedSpace_of_subsingleton (C ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth_of_connected k C
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have := isDiscreteValuationRing_stalk_of_smooth k (X := C)
  obtain ⟨U, V, hU, hV, hInter, hUV⟩ := hX.exists_two_affine_opens_inf_of_isCurveOver
  have := finite_cohomology_of_isProper R L.obj 0
  have := finite_cohomology_of_isProper R L.obj 1
  have hFlat (T : X.Opens) (hT : IsAffineOpen T) :
      Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op T)) :=
    flat_sections_of_flat_stalk R L.obj hT fun x ↦ L.obj.flat_stalk_over_base R x
  have := hFlat U hU
  have := hFlat V hV
  obtain ⟨h₁, hr⟩ := L.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber hX p hp
  rw [L.obj.rankAtStalk_cohomology_zero_eq_finrank_residueFiber p hU hV hInter hUV
    (by simpa only [InvertibleSheaf.residueFiber_obj] using h₁)]
  rw [← InvertibleSheaf.residueFiber_obj]
  exact hr

/-- Constant degree `d > 2g - 2` on the closed fibres gives constant rank `d + 1 - g`. -/
theorem InvertibleSheaf.rankAtStalk_cohomology_zero_eq_of_forall_eulerDegree_residueFiber_eq
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    {d : ℤ} (hd : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 < d)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = d)
    (p : PrimeSpectrum R) :
    (rankAtStalk (Cohomology L.obj 0) p : ℤ) =
      d + 1 - finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  have hHigh (q : PrimeSpectrum R) (hq : q.asIdeal.IsMaximal) :
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber q).eulerDegree q.asIdeal.ResidueField := by
    rw [hL q hq]
    exact hd
  obtain ⟨-, hfin, hproj⟩ :=
    L.subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_of_curve_baseChange
      hX hHigh
  obtain ⟨I, hI, hpI⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  let q : PrimeSpectrum R := ⟨I, hI.isPrime⟩
  have hpq : p ≤ q := hpI
  rw [Module.rankAtStalk_eq_of_le_of_finite_of_flat (Cohomology L.obj 0) hpq,
    L.rankAtStalk_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_curve_baseChange hX q
      (hHigh q hI), hL q hI]

end FixedCurve

end

end TauCeti.AlgebraicGeometry
