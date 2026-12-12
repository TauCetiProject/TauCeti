/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.LocalContraction
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Contraction
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.ProjectiveMap
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Twist
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Normalization.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Castelnuovo's contraction of an exceptional curve

Let `X` be an integral scheme, proper over a Noetherian ring `R`, and let `E ⊆ X` be an
exceptional curve of the first kind. If `X` carries an ample line bundle, then `E` can be
contracted to a regular point: there is a contraction `c : X ⟶ Y`
(`TauCeti.AlgebraicGeometry.IsContraction`) onto a scheme `Y` proper over `R`, whose centre is a
single closed point `q`, whose scheme-theoretic fibre over `q` is `E`, and such that the local ring
of `Y` at `q` is a regular local ring of dimension two.

The proof assembles the steps of [Stacks, Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M).
By Serre vanishing, some power `L` of the ample bundle has `H¹(X, L) = 0`, and sections of `L`
cover `X` by affine nonvanishing loci; it has positive degree `n` on `E`. The twist `L(nE)` is
trivial on `E` and has a section vanishing nowhere on `E`, while `L((n - 1)E)` is generated along
`E` (`TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Twist`). These sections define
a proper map to projective space with `E` as the fibre over a closed point, quasi-finite elsewhere
(`IsExceptionalCurveOfFirstKind.exists_projective_morphism_with_exceptional_fiber_of_twist`). Its
relative normalization contracts `E` to a single point
(`exists_centre_toNormalization_eq_singleton_and_comap_ker_fromSpecResidueField_eq`),
which is regular of dimension two
(`IsExceptionalCurveOfFirstKind.isRegularLocalRing_stalk_and_ringKrullDim_eq_two`).

## Main results

* `IsExceptionalCurveOfFirstKind.exists_contraction_of_subsingleton_cohomology_one`: the
  contraction, from a line bundle `L` with `H¹(X, L) = 0`, positive degree on `E`, and sections
  whose nonvanishing loci are affine and cover `X`.
* `IsExceptionalCurveOfFirstKind.exists_contraction_of_isAmple`: the contraction, when `X` carries
  an ample line bundle.

## References

* [The Stacks Project, Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.3.2, Castelnuovo's criterion.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {E : X.IdealSheafData} {R : Type u} [CommRing R]

/-- The linear system of Castelnuovo's contraction: if `L` has `H¹(X, L) = 0`, degree `n + 1` on
`E`, and sections whose nonvanishing loci cover `X`, then some line bundle `M` in the class of
`L((n + 1)E)` has a section vanishing nowhere on `E`, and the twist `𝒪_X(-E) ⊗ M`, in the class of
`L(nE)`, is generated along `E`. -/
private theorem exists_mk_eq_and_sections_of_subsingleton_cohomology_one
    (hE : E.IsExceptionalCurveOfFirstKind) {κ : Type u} [Field κ]
    (e : projectiveLine κ ≅ E.subscheme) (L : InvertibleSheaf X)
    (hL : Subsingleton (Cohomology L.obj 1)) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℤ) =
      LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι) (LineBundleClass.mk L))
    (hcover : ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s) :
    ∃ M : InvertibleSheaf X, LineBundleClass.mk M = LineBundleClass.mk L *
      (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ (n + 1) ∧
      (∃ a : Γ(M.obj, ⊤), (E.support : Set X) ⊆ M.obj.nonvanishingLocus a) ∧
      letI := M.property
      letI := hE.isEffectiveCartier.isInvertible_sheaf
      ∀ x ∈ E.support, ∃ t : Γ(E.sheaf ⊗ M.obj, ⊤),
        x ∈ (E.sheaf ⊗ M.obj).nonvanishingLocus t := by
  have := hE.isEffectiveCartier.isInvertible_sheaf
  let D := hE.isEffectiveCartier.toInvertibleSheaf
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective
    (LineBundleClass.mk L * (LineBundleClass.mk D)⁻¹ ^ (n + 1))
  have := M.property
  refine ⟨M, hM, hE.exists_support_subset_nonvanishingLocus_of_mk_eq e hL
    (by push_cast at hn ⊢; exact hn) hM, fun x hx ↦ ?_⟩
  -- The twist `E.sheaf ⊗ M` lies in the class of `L(nE)`, which is generated along `E`.
  let N := D.tensorProduct M
  have hN : LineBundleClass.mk N = LineBundleClass.mk L * (LineBundleClass.mk D)⁻¹ ^ n := by
    rw [LineBundleClass.mk_tensorProduct, hM]
    simp [pow_succ', mul_left_comm (LineBundleClass.mk L), -LineBundleClass.inv_mk]
  obtain ⟨t, ht⟩ : ∃ t : Γ(N.obj, ⊤), x ∈ N.obj.nonvanishingLocus t := by
    cases n with
    | zero =>
      rw [pow_zero, mul_one, LineBundleClass.mk_eq_mk_iff] at hN
      obtain ⟨φ⟩ := hN
      obtain ⟨s, hs⟩ := hcover x
      exact ⟨φ.symm.hom.app ⊤ s, by rwa [nonvanishingLocus_hom_app]⟩
    | succ m =>
      exact hE.exists_mem_nonvanishingLocus_of_mk_eq e hL (i := m) (by push_cast at hn ⊢; omega)
        hN hx
  let φ := D.tensorProductObjIso M ≪≫
    whiskerRightIso (eqToIso hE.isEffectiveCartier.toInvertibleSheaf_obj) M.obj
  exact ⟨φ.hom.app ⊤ t, by rwa [nonvanishingLocus_hom_app]⟩

/-- **Castelnuovo's contraction from a line bundle.** Let `X` be an integral scheme proper over a
Noetherian ring `R`, and `E` an exceptional curve of the first kind on `X`, with `e : ℙ¹_κ ≅ E`.
Let `L` be a line bundle with `H¹(X, L) = 0` and positive degree on `E` over `κ`, whose global
sections cover `X` by affine nonvanishing loci. Then there is a contraction `c : X ⟶ Y` over `R`,
with `Y` projective over `R`, whose centre is a closed point `q` with scheme-theoretic fibre
`E`, and the local ring of `Y` at `q` is regular of dimension two. -/
theorem exists_contraction_of_subsingleton_cohomology_one [IsNoetherianRing R] [IsIntegral X]
    (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Spec (.of R)) [IsProper f]
    {κ : Type u} [Field κ] (e : projectiveLine κ ≅ E.subscheme) (L : InvertibleSheaf X)
    (hL : Subsingleton (Cohomology L.obj 1))
    (hpos : 0 < LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
      (LineBundleClass.mk L))
    (hcover : ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
      IsAffineOpen (L.obj.nonvanishingLocus s)) :
    ∃ (Y : Scheme.{u}) (c : X ⟶ Y) (g : Y ⟶ Spec (.of R)) (q : Y),
      IsContraction c ∧ IsProper g ∧ (letI : Y.Over (Spec (.of R)) := ⟨g⟩; Y.IsProjectiveOver R) ∧
      c ≫ g = f ∧ IsClosed ({q} : Set Y) ∧ c.centre = {q} ∧
      (Y.fromSpecResidueField q).ker.comap c = E ∧
      IsRegularLocalRing (Y.presheaf.stalk q) ∧ ringKrullDim (Y.presheaf.stalk q) = 2 := by
  -- `n + 1` is the degree of `L` on `E`, and `M` is a line bundle in the class of `L((n + 1)E)`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((n + 1 : ℕ) : ℤ) =
      LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι) (LineBundleClass.mk L) :=
    ⟨(LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
      (LineBundleClass.mk L) - 1).toNat, by omega⟩
  obtain ⟨M, hM, ⟨a, ha⟩, hgen⟩ := hE.exists_mk_eq_and_sections_of_subsingleton_cohomology_one e L
    hL hn fun x ↦ (hcover x).imp fun _ ↦ And.left
  obtain ⟨I, _, g, p, hgf, hg, hp, hfib, hquasi⟩ :=
    hE.exists_projective_morphism_with_exceptional_fiber_of_twist f L M n.succ_pos hM hcover a ha
      hgen
  have : IsLocallyNoetherian (Proj (MvPolynomial.homogeneousSubmodule I R)) :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecCoeff _)
  obtain ⟨q, -, hc, hq⟩ :=
    hE.exists_centre_toNormalization_eq_singleton_and_comap_ker_fromSpecResidueField_eq g hp hfib
      hquasi
  have hqc : IsClosed ({q} : Set g.normalization) := hc ▸ g.toNormalization.isClosed_centre
  have : IsLocallyNoetherian g.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian (g.fromNormalization ≫ Proj.toSpecCoeff _)
  have hreg := hE.isRegularLocalRing_stalk_and_ringKrullDim_eq_two g.toNormalization hqc hq (by
    intro y hy
    have hy' : y ∉ ((g.normalization.fromSpecResidueField q).ker.support : Set _) := hy
    rw [Scheme.support_ker_fromSpecResidueField_of_isClosed hqc] at hy'
    rw [← SetLike.mem_coe, ← g.toNormalization.compl_centre, hc]
    exact hy')
  have hproj : letI : g.normalization.Over (Spec (.of R)) :=
      ⟨g.fromNormalization ≫ Proj.toSpecCoeff _⟩
      g.normalization.IsProjectiveOver R := by
    let : g.normalization.Over (Spec (.of R)) := ⟨g.fromNormalization ≫ Proj.toSpecCoeff _⟩
    have : g.fromNormalization.IsOver (Spec (.of R)) := ⟨rfl⟩
    exact Scheme.IsProjectiveOver.of_isFinite R g.fromNormalization
  exact ⟨g.normalization, g.toNormalization, g.fromNormalization ≫ Proj.toSpecCoeff _, q,
    inferInstance, inferInstance, hproj, by rw [g.toNormalization_fromNormalization_assoc, hgf],
    hqc, hc, hq, hreg⟩

/-- **Castelnuovo's contraction.** Let `X` be an integral scheme proper over a Noetherian ring `R`
and carrying an ample line bundle, and let `E` be an exceptional curve of the first kind on `X`.
Then there is a contraction `c : X ⟶ Y` over `R`, with `Y` projective over `R`, whose centre is a
closed point `q` with scheme-theoretic fibre `E`, and the local ring of `Y` at `q` is regular of
dimension two. -/
theorem exists_contraction_of_isAmple [IsNoetherianRing R] [IsIntegral X]
    (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Spec (.of R)) [IsProper f]
    {a : LineBundleClass X} (ha : a.IsAmple) :
    ∃ (Y : Scheme.{u}) (c : X ⟶ Y) (g : Y ⟶ Spec (.of R)) (q : Y),
      IsContraction c ∧ IsProper g ∧ (letI : Y.Over (Spec (.of R)) := ⟨g⟩; Y.IsProjectiveOver R) ∧
      c ≫ g = f ∧ IsClosed ({q} : Set Y) ∧ c.centre = {q} ∧
      (Y.fromSpecResidueField q).ker.comap c = E ∧
      IsRegularLocalRing (Y.presheaf.stalk q) ∧ ringKrullDim (Y.presheaf.stalk q) = 2 := by
  obtain ⟨L₀, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨d, hd, S, haff, hS, hsec⟩ := L₀.exists_finset_nonvanishingLocus_eq_of_dvd ha
  -- Serre vanishing kills `H¹(X, L₀^{⊗n})` for all large `n`.
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (L₀.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple ha f (𝟙_ X.Modules))
  let P := d * (m + 1)
  have hP : 0 < P := Nat.mul_pos hd m.succ_pos
  let L := L₀.objTensorPow P
  have hL : Subsingleton (Cohomology L.obj 1) :=
    (subsingleton_cohomology_congr (λ_ (TauCeti.tensorPow L₀.obj P)) 1).mp
      (hm P (Nat.le_mul_of_pos_left _ hd |>.trans' m.le_succ) 1 one_pos)
  have hcover : ∀ x : X, ∃ s : Γ(TauCeti.tensorPow L₀.obj P, ⊤),
      x ∈ (TauCeti.tensorPow L₀.obj P).nonvanishingLocus s ∧
        IsAffineOpen ((TauCeti.tensorPow L₀.obj P).nonvanishingLocus s) := by
    intro x
    obtain ⟨U, hUS, hxU⟩ := Opens.mem_sSup.mp (hS.symm ▸ Opens.mem_top x)
    obtain ⟨t, ht⟩ := hsec P (dvd_mul_right d _) hP U hUS
    exact ⟨t, ht ▸ hxU, ht ▸ haff U hUS⟩
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  have hpos : 0 < LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
      (LineBundleClass.mk L) := by
    rw [LineBundleClass.mk_objTensorPow]
    exact (ha.pow hP).intersectionNumber_pos (e.hom ≫ E.subschemeι)
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one κ)
  exact hE.exists_contraction_of_subsingleton_cohomology_one f e L hL hpos hcover

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
