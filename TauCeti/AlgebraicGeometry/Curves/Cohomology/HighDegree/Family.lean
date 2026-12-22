/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.AlgebraicGeometry.Cohomology.LocalRank
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.AffineCover
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat

/-!
# High-degree line bundles in families on a fixed curve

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
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let y := Y ↘ Spec (.of K)
  have hf := hX.isPullback_residueFiber p
  have : IsProper y := MorphismProperty.of_isPullback hf inferInstance
  have : SmoothOfRelativeDimension 1 y := MorphismProperty.of_isPullback hf inferInstance
  have : GeometricallyConnected y := MorphismProperty.of_isPullback hf inferInstance
  have : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  have hgenus := finrank_cohomology_trivial_eq_of_isPullback
    (k := k) (K := K) (X := C) (Y := Y) hf 1
  have hbound : 2 * (finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) : ℤ) - 2 <
      (L.residueFiber p).eulerDegree K := by rwa [hgenus]
  refine ⟨subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
    (L.residueFiber p) hbound, ?_⟩
  rw [finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth
    (L.residueFiber p) hbound, hgenus]

private theorem subsingleton_cohomology_one_closedFiber
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField)
    (I : Ideal R) [I.IsMaximal] :
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R I.ResidueField))).obj L.obj) 1) := by
  let p : PrimeSpectrum R := ⟨I, Ideal.IsMaximal.isPrime inferInstance⟩
  simpa only [InvertibleSheaf.residueFiber_obj] using
    (L.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber
      hX p (hL p inferInstance)).1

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
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : Flat (C ↘ Spec (.of k)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hFlat (x : X) := L.obj.flat_stalk_over_base R x
  have hFin (n : ℕ) := finite_cohomology_of_isProper R L.obj n
  have hFiber (I : Ideal R) [I.IsMaximal] := subsingleton_cohomology_one_closedFiber hX L hL I
  exact ⟨subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber L.obj hFlat hFin hFiber,
    hFin 0, projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
      L.obj hFlat hFin hFiber, fun A _ _ Y _ j hY ↦
      bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
        L.obj hFlat hFin hFiber hY⟩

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
    ∃ s : Γ(L.obj, ⊤), ((X ↘ Spec (.of R)).fiberι p).pullbackSections L.obj ⊤ s ≠ 0 := by
  let y : Spec (.of R) := p
  let π := X ↘ Spec (.of R)
  let K := (Spec (.of R)).residueField y
  let _ := π.fiberOverSpecResidueField y
  let _ : Algebra R K := (Spec.preimage ((Spec (.of R)).fromSpecResidueField y)).hom.toAlgebra
  have hmap : Spec.algebraMap R K = (Spec (.of R)).fromSpecResidueField y :=
    Spec.map_preimage _
  have HF : IsPullback (π.fiberι y) (π.fiber y ↘ Spec (.of K)) π (Spec.algebraMap R K) := by
    rw [hmap]
    exact IsPullback.of_hasPullback _ _
  have : Nontrivial (Cohomology ((Scheme.Modules.pullback (π.fiberι y)).obj L.obj) 0) :=
    Module.nontrivial_of_finrank_pos ((fiberCohomologyFinrank_def L.obj π 0 y) ▸ hp)
  exact exists_pullbackSections_ne_zero_of_surjective_cohomologyBaseChange_zero HF.toCommSq L.obj
    (L.bijective_cohomologyBaseChange_zero_of_curve_baseChange hX HF hL).surjective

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
  obtain ⟨U, V, hU, hV, hUV⟩ := hX.exists_two_affine_opens_of_curve_baseChange
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have := finite_cohomology_of_isProper R L.obj 0
  have := finite_cohomology_of_isProper R L.obj 1
  have hInter := hU.inf hV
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
