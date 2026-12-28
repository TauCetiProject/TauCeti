/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DirectSum
public import TauCeti.Algebra.MonoidAlgebra.Pointed.CoordinateAxes
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.CoordinateAxes.Homology
public import TauCeti.NumberTheory.CoordinateAxesIndex
public import TauCeti.RingTheory.CyclicCohomology.Normalized.CyclicBar
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.CyclicObject.Bar.CoordinateAxes.Contractible
import TauCeti.CategoryTheory.Category.Pointed.Limits
import TauCeti.Data.List.Cycle
import TauCeti.RingTheory.CyclicCohomology.Normalized.Polynomial

/-!
# The cyclic homology of the coordinate axes in characteristic zero

Let `k` be a commutative ring, let `A = k[xᵢ : i ∈ ι] / (xᵢ xⱼ : i ≠ j)` be the coordinate ring of
the coordinate axes, and let `I` be the ideal of the origin. This file computes the cyclic homology
of `A` over `k` relative to `I`, for `k` a `ℚ`-algebra. In every degree `n ≥ 1` it is a free
`k`-module:

```text
HC_n((A, I) / k) ≅ k ^ (c(n + 1)),    c(m) = ∑_{s ∣ m, s ≡ m mod 2} cyc_d(s),
```

where `d` is the number of axes and `cyc_d(s)` is the number of cyclic words of length and period
`s` in `d` letters in which any two cyclically consecutive letters are different.

The cyclic homology of `A` is the direct sum of the reduced cyclic homology groups of the parts
`B(ω)` of the reduced cyclic bar construction of the pointed monoid `Π_ι`, over the cyclic words `ω`
in the alphabet `ι`. The summands are as follows.

* Let `ω` have length `m = s i` and period `s`, without cyclic repetitions. The reduced homology of
  `B(ω)` is concentrated in the degrees `m - 1` and `m`. If `s` is even or `i` is odd, then it is
  `k` in both, and Connes' operator is the multiplication by `i`. If `i` is a unit in `k`, then
  Connes' `SBI` sequence leaves one copy of `k`, in degree `m - 1`. If `s` is odd and `i` is even,
  then the reduced homology is given by `k / 2` and the `2`-torsion of `k`, and it vanishes if `2`
  is a unit.
* If `ω` has two different letters and a cyclic repetition, then `B(ω)` has no reduced homology.
* The empty word gives the cyclic homology of `k`.
* The powers of a letter `i` contribute the cyclic homology of the axis `k[xᵢ]` relative to the
  origin, which vanishes in positive degrees if `k` is a `ℚ`-algebra.

The words which contribute to `HC_n((A, I) / k)` are therefore those in
`TauCeti.axesCyclicWords ι (n + 1)`, and `c(n + 1)` is their number.

The ideal `I` is the kernel of `A → k`. This homomorphism has a section, so the relative cyclic
homology is the kernel of `HC_n(A) → HC_n(k)`, and this is how it is defined here.

## Main definitions

* `TauCeti.CoordinateAxesMonoid.wordPartCyclicHomologyEquivOfEvenOrOdd`: the reduced cyclic
  homology of `B(ω)` in degree `m - 1` is `k`, for a word `ω` of length `m = s i` and period `s`
  without cyclic repetitions, if `s` is even or `i` is odd.
* `TauCeti.CoordinateAxesMonoid.wordPartToCyclicHomology`,
  `TauCeti.CoordinateAxesMonoid.isColimitWordPartToCyclicHomology`: the decomposition of the cyclic
  homology of `A` over cyclic words.
* `TauCeti.AxesAlgebra.relativeCyclicHomology ι k q`: the cyclic homology relative to the origin.
* `TauCeti.AxesAlgebra.relativeCyclicHomologyEquiv`: in degrees `n ≥ 1`, it is the direct sum of the
  contributions of the words in `TauCeti.axesCyclicWords ι (n + 1)`.

## Main results

* `TauCeti.CoordinateAxesMonoid.isZero_reducedCyclicHomology_wordPartCyclic_of_ne`,
  `TauCeti.CoordinateAxesMonoid.isZero_reducedCyclicHomology_wordPartCyclic_of_odd_of_even`,
  `TauCeti.CoordinateAxesMonoid.isZero_reducedCyclicHomology_wordPartCyclic_of_not_chain`: the
  vanishing of the reduced cyclic homology of `B(ω)`.
* `TauCeti.AxesAlgebra.nonempty_relativeCyclicHomology_equiv_finsupp`: in degree `n ≥ 1`, the
  relative cyclic homology is free on `TauCeti.axesCyclicWords ι (n + 1)`, also for infinite `ι`.
* `TauCeti.AxesAlgebra.nonempty_relativeCyclicHomology_equiv_fin`,
  `TauCeti.AxesAlgebra.finrank_relativeCyclicHomology`: for finite `ι` its rank is
  `TauCeti.axesMultiplicity (Nat.card ι) (n + 1)`.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §§3 and 5, Theorem 30. There the
  cyclic homology is taken over `ℚ`, so that the Hochschild homology of `k` over `ℚ` appears. The
  statements here are over `k` itself.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §§2.2 and 3.1.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti

open CyclicObject (reducedCyclicHomology reducedCyclicHomologyObjIso mixedComplexHomologyIso)

namespace CoordinateAxesMonoid

variable {ι : Type u} (k : Type u) [CommRing k]

/-! ### The reduced cyclic homology of the parts `B(ω)` -/

section Parts

variable [DecidableEq ι]

/-- The mixed complex of reduced chains of `B(ω)`. -/
private abbrev wordPartMixedComplex (ω : Cycle ι) : MixedComplex (ModuleCat.{u} k) :=
  ((wordPartCyclic ω).map (ModuleCat.reducedFree k)).mixedComplex

private lemma isZero_wordPartMixedComplex_X (ω : Cycle ι) (i : ℤ) (hi : i < 0) :
    IsZero ((wordPartMixedComplex k ω).complex.X i) :=
  HomologicalComplex.isZero_extend_embeddingDownNatDownInt_X _ hi

/-- The homology of the mixed complex of `B(ω)` vanishes in a degree `i` if the reduced homology
does. -/
private lemma isZero_wordPartMixedComplex_homology {ω : Cycle ι} {i : ℤ}
    (h : ∀ j : ℕ, j = i → IsZero ((SimplicialObject.reducedHomology k j).obj
      (wordPartCyclic ω).toSimplicial)) :
    IsZero ((wordPartMixedComplex k ω).complex.homology i) := by
  obtain ⟨j, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · exact (h j rfl).of_iso (mixedComplexHomologyIso _ j)
  · exact ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_wordPartMixedComplex_X k ω i hi)

/-- The reduced cyclic homology of `B(ω)` vanishes if `ω` has at least two different letters and
somewhere two equal cyclically consecutive letters. -/
theorem isZero_reducedCyclicHomology_wordPartCyclic_of_not_chain {ω : Cycle ι} (hω : ω.Nontrivial)
    (hrep : ¬ ω.Chain (· ≠ ·)) (q : ℤ) :
    IsZero ((reducedCyclicHomology k q).obj (wordPartCyclic ω)) :=
  (MixedComplex.isZero_cyclic_homology_of_le (isZero_wordPartMixedComplex_X k ω) (n := q)
    (fun _ _ ↦ isZero_wordPartMixedComplex_homology k fun j _ ↦
      isZero_reducedHomology_wordPartCyclic_of_not_chain hω hrep k j) le_rfl).of_iso
        (reducedCyclicHomologyObjIso k q _)

variable (w : List ι) {n s i : ℕ} (hn : w.length = n + 1) (hω : (w : Cycle ι).Chain (· ≠ ·))
  (hs : w.primitiveRoot.length = s) (hi : n + 1 = s * i)

include hn hω in
private lemma isZero_wordPartMixedComplex_homology_of_ne {j : ℤ} (h₀ : j ≠ n) (h₁ : j ≠ n + 1) :
    IsZero ((wordPartMixedComplex k (w : Cycle ι)).complex.homology j) :=
  isZero_wordPartMixedComplex_homology k fun j hj ↦
    isZero_reducedHomology_wordPartCyclic w hn k hω (by omega) (by omega)

include hn hω in
/-- The map `I` of Connes' `SBI` sequence is an isomorphism in the bottom degree. -/
private lemma isIso_homologyMap_toCyclic_wordPartMixedComplex :
    IsIso (HomologicalComplex.homologyMap (wordPartMixedComplex k (w : Cycle ι)).toCyclic n) :=
  MixedComplex.isIso_homologyMap_toCyclic_of_isZero (isZero_wordPartMixedComplex_X k _) fun _ _ ↦
    isZero_wordPartMixedComplex_homology_of_ne k w hn hω (by omega) (by omega)

/-- The reduced cyclic homology of `B(ω)` in the bottom degree is the homology of the mixed complex,
through the inverse of the map `I` of Connes' `SBI` sequence. -/
private def wordPartCyclicHomologyIso :
    (reducedCyclicHomology k n).obj (wordPartCyclic (w : Cycle ι)) ≅
      (wordPartMixedComplex k (w : Cycle ι)).complex.homology n :=
  have := isIso_homologyMap_toCyclic_wordPartMixedComplex k w hn hω
  reducedCyclicHomologyObjIso k n _ ≪≫
    (asIso (HomologicalComplex.homologyMap (wordPartMixedComplex k (w : Cycle ι)).toCyclic n)).symm

private lemma homologyMap_toCyclic_comp_wordPartCyclicHomologyIso_hom :
    HomologicalComplex.homologyMap (wordPartMixedComplex k (w : Cycle ι)).toCyclic n ≫
        (reducedCyclicHomologyObjIso k n _).inv ≫ (wordPartCyclicHomologyIso k w hn hω).hom =
      𝟙 _ := by
  simp [wordPartCyclicHomologyIso]

/-- **The cyclic homology of `B(ω)` in the bottom degree.** Let `ω` have length `n + 1 = s i` and
period `s`, without cyclic repetitions. If `s` is even or `i` is odd, then the reduced cyclic
homology of `B(ω)` in degree `n` is `k`, over every commutative ring `k`. It is identified with the
reduced homology in degree `n`, and so with `k` by `wordPartHomologyEquivOfEvenOrOdd`. -/
def wordPartCyclicHomologyEquivOfEvenOrOdd (h : Even s ∨ Odd i) :
    (reducedCyclicHomology k n).obj (wordPartCyclic (w : Cycle ι)) ≃ₗ[k] k :=
  (wordPartCyclicHomologyIso k w hn hω).toLinearEquiv ≪≫ₗ
    (mixedComplexHomologyIso _ n).toLinearEquiv ≪≫ₗ
      wordPartHomologyEquivOfEvenOrOdd w hn k hω hs hi h

/-- On the image of a class of the reduced homology of `B(ω)` under the map `I` of Connes' `SBI`
sequence, `wordPartCyclicHomologyEquivOfEvenOrOdd` is `wordPartHomologyEquivOfEvenOrOdd`. -/
@[simp]
lemma wordPartCyclicHomologyEquivOfEvenOrOdd_homologyMap_toCyclic (h : Even s ∨ Odd i)
    (x : ((wordPartCyclic (w : Cycle ι)).map
      (ModuleCat.reducedFree k)).mixedComplex.complex.homology n) :
    wordPartCyclicHomologyEquivOfEvenOrOdd k w hn hω hs hi h
        ((reducedCyclicHomologyObjIso k n _).inv.hom ((HomologicalComplex.homologyMap
          ((wordPartCyclic (w : Cycle ι)).map
            (ModuleCat.reducedFree k)).mixedComplex.toCyclic n).hom x)) =
      wordPartHomologyEquivOfEvenOrOdd w hn k hω hs hi h
        ((mixedComplexHomologyIso
          ((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)) n).hom.hom x) := by
  have h' : (wordPartCyclicHomologyIso k w hn hω).toLinearEquiv
      ((reducedCyclicHomologyObjIso k n _).inv.hom ((HomologicalComplex.homologyMap
        (wordPartMixedComplex k (w : Cycle ι)).toCyclic n).hom x)) = x :=
    ConcreteCategory.congr_hom
      (homologyMap_toCyclic_comp_wordPartCyclicHomologyIso_hom k w hn hω) x
  rw [wordPartCyclicHomologyEquivOfEvenOrOdd]
  exact (LinearEquiv.trans_apply ..).trans ((congrArg _ h').trans (LinearEquiv.trans_apply ..))

include hn hω hs hi in
/-- **The cyclic homology of `B(ω)`, for `s` odd and `i` even.** Let `ω` have length `n + 1 = s i`
and period `s`, without cyclic repetitions. If `s` is odd and `i` is even, and if `2` is a unit in
`k`, then the reduced cyclic homology of `B(ω)` vanishes. -/
theorem isZero_reducedCyclicHomology_wordPartCyclic_of_odd_of_even (hs' : Odd s) (hi' : Even i)
    (hu : IsUnit (2 : k)) (q : ℤ) :
    IsZero ((reducedCyclicHomology k q).obj (wordPartCyclic (w : Cycle ι))) := by
  refine (MixedComplex.isZero_cyclic_homology_of_le (isZero_wordPartMixedComplex_X k _) (n := q)
    (fun _ _ ↦ isZero_wordPartMixedComplex_homology k fun j _ ↦ ?_) le_rfl).of_iso
      (reducedCyclicHomologyObjIso k q _)
  by_cases h₀ : j = n
  · subst h₀
    have : Subsingleton (k ⧸ Ideal.span {(2 : k)}) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hu)
    exact @ModuleCat.isZero_of_subsingleton _ _ _
      (wordPartHomologyEquivOfOddOfEven w hn k hω hs hi hs' hi').toEquiv.subsingleton
  by_cases h₁ : j = n + 1
  · subst h₁
    have : Subsingleton (Submodule.torsionBy k k (2 : k)) := by
      rw [Submodule.subsingleton_iff_eq_bot, Submodule.eq_bot_iff]
      exact fun x hx ↦ hu.mul_right_eq_zero.1 ((Submodule.mem_torsionBy_iff _ _).1 hx)
    exact @ModuleCat.isZero_of_subsingleton _ _ _
      (wordPartHomologySuccEquivOfOddOfEven w hn k hω hs hi hs' hi').toEquiv.subsingleton
  exact isZero_reducedHomology_wordPartCyclic w hn k hω h₀ h₁

include hn hω hs hi in
/-- **The cyclic homology of `B(ω)` outside the bottom degree.** Let `ω` have length `n + 1 = s i`
and period `s`, without cyclic repetitions. If `i` is a unit in `k`, then the reduced cyclic
homology of `B(ω)` vanishes in the degrees other than `n`. For degree `n` see
`wordPartCyclicHomologyEquivOfEvenOrOdd` and
`isZero_reducedCyclicHomology_wordPartCyclic_of_odd_of_even`. -/
theorem isZero_reducedCyclicHomology_wordPartCyclic_of_ne (hu : IsUnit (i : k)) {q : ℤ}
    (hq : q ≠ n) : IsZero ((reducedCyclicHomology k q).obj (wordPartCyclic (w : Cycle ι))) := by
  by_cases h : Even s ∨ Odd i
  swap
  · rw [not_or, Nat.not_even_iff_odd, Nat.not_odd_iff_even] at h
    obtain ⟨j, hj⟩ := h.2.two_dvd
    exact isZero_reducedCyclicHomology_wordPartCyclic_of_odd_of_even k w hn hω hs hi h.1 h.2
      (isUnit_of_mul_isUnit_left (y := (j : k)) (by rwa [← Nat.cast_ofNat, ← Nat.cast_mul, ← hj])) q
  have hB : IsIso (((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)).homologyB n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let e := wordPartHomologyEquivOfEvenOrOdd w hn k hω hs hi h
    let e' := wordPartHomologySuccEquivOfEvenOrOdd w hn k hω hs hi h
    have he : e' ∘ (wordPartCyclic (w : Cycle ι)).reducedHomologyB k n ∘ e.symm = ((i : k) * ·) :=
      funext (wordPartHomologySuccEquivOfEvenOrOdd_reducedHomologyB w hn k hω hs hi h)
    have h : Function.Bijective ((i : k) * ·) := IsUnit.isUnit_iff_mulLeft_bijective.1 hu
    rw [← he] at h
    exact (Function.Bijective.of_comp_iff _ e.symm.bijective).1
      ((Function.Bijective.of_comp_iff' e'.bijective _).1 h)
  have hB' : IsIso ((wordPartMixedComplex k (w : Cycle ι)).homologyB n (n + 1)) := by
    have h := ((wordPartCyclic (w : Cycle ι)).map
      (ModuleCat.reducedFree k)).mixedComplexHomologyIso_hom_homologyB n
    have : IsIso ((wordPartMixedComplex k (w : Cycle ι)).homologyB n (n + 1) ≫
        (mixedComplexHomologyIso _ (n + 1)).hom) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (mixedComplexHomologyIso _ (n + 1)).hom
  exact (MixedComplex.isZero_cyclic_homology_of_isIso_homologyB (isZero_wordPartMixedComplex_X k _)
    (fun j h₀ h₁ ↦ isZero_wordPartMixedComplex_homology_of_ne k w hn hω h₀ h₁) hB' hq).of_iso
      (reducedCyclicHomologyObjIso k q _)

end Parts

/-! ### The decomposition over cyclic words -/

section Decomposition

open normalizedHochschildChains MixedComplex

variable [DecidableEq ι]

variable (ι) in
/-- **Cyclic homology of the coordinate axes.** The cyclic homology of `k[xᵢ] / (xᵢ xⱼ : i ≠ j)`
over `k` is the reduced cyclic homology of the reduced cyclic bar construction of `Π_ι`. -/
def cyclicHomologyIso (q : ℤ) :
    (reducedCyclicHomology k q).obj
        ((ConnesCyclicObject.toCyclicObject _).obj (reducedCyclicBar (CoordinateAxesMonoid ι))) ≅
      (mixedComplex k (AxesAlgebra ι k)).cyclic.homology q :=
  reducedCyclicBarCyclicHomologyIso k _ q ≪≫
    (cyclicFunctor _ ⋙ HomologicalComplex.homologyFunctor _ _ q).mapIso
      (mixedComplexCongr (AxesAlgebra.pointedMonoidAlgebraEquiv ι k).symm)

/-- The identification of the cyclic homology is induced by the isomorphism of the coordinate ring
of the axes with the pointed monoid algebra of `Π_ι`. -/
lemma cyclicHomologyIso_hom (q : ℤ) : (cyclicHomologyIso ι k q).hom =
    (reducedCyclicBarCyclicHomologyIso k _ q).hom ≫ HomologicalComplex.homologyMap (cyclicMap
      (mixedComplexMap ((AxesAlgebra.pointedMonoidAlgebraEquiv ι k).symm : _ →ₐ[k] _))) q :=
  (rfl)

/-- The contribution of a cyclic word `ω` to the cyclic homology of the coordinate axes: the map
induced by the inclusion of `B(ω)` into the reduced cyclic bar construction of `Π_ι`. -/
def wordPartToCyclicHomology (q : ℤ) (ω : Cycle ι) :
    (reducedCyclicHomology k q).obj (wordPartCyclic ω) ⟶
      (mixedComplex k (AxesAlgebra ι k)).cyclic.homology q :=
  (reducedCyclicHomology k q).map ((ConnesCyclicObject.toCyclicObject _).map (wordPartι ω)) ≫
    (cyclicHomologyIso ι k q).hom

/-- The contribution of `ω` is the map induced by the inclusion of `B(ω)`. -/
lemma wordPartToCyclicHomology_def (q : ℤ) (ω : Cycle ι) : wordPartToCyclicHomology k q ω =
    (reducedCyclicHomology k q).map ((ConnesCyclicObject.toCyclicObject _).map (wordPartι ω)) ≫
      (cyclicHomologyIso ι k q).hom :=
  (rfl)

variable (ι) in
/-- **The word decomposition of cyclic homology.** The cyclic homology of the coordinate axes over
`k` is the direct sum of the reduced cyclic homology groups of the parts `B(ω)`. -/
def isColimitWordPartToCyclicHomology (q : ℤ) :
    IsColimit (Cofan.mk ((mixedComplex k (AxesAlgebra ι k)).cyclic.homology q)
      (wordPartToCyclicHomology k q)) :=
  have : HasColimitsOfShape (Discrete (Cycle ι)) Pointed.{u} := hasCoproductsOfShape_of_small _ _
  (isColimitCofanMkObjOfIsColimit (ConnesCyclicObject.toCyclicObject _ ⋙ reducedCyclicHomology k q)
    _ _ (isColimitWordPart ι)).ofIsoColimit
      (Cofan.ext (cyclicHomologyIso ι k q) fun ω ↦ by simp [wordPartToCyclicHomology_def])

variable {k}

/-- An endomorphism of the coordinate ring which is induced by an endomorphism `φ` of `Π_ι` acts on
the contribution of `ω` through the restriction to `B(ω)` of the map induced by `φ`. -/
lemma wordPartToCyclicHomology_comp_homologyMap (q : ℤ) (ω : Cycle ι)
    (f : AxesAlgebra ι k →ₐ[k] AxesAlgebra ι k)
    (φ : CoordinateAxesMonoid ι →*₀ CoordinateAxesMonoid ι)
    (h : ∀ i, f (AxesAlgebra.coord i) =
      (AxesAlgebra.pointedMonoidAlgebraEquiv ι k).symm (PointedMonoidAlgebra.of k _ (φ (X i)))) :
    wordPartToCyclicHomology k q ω ≫
        HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap f)) q =
      (reducedCyclicHomology k q).map ((ConnesCyclicObject.toCyclicObject _).map
        (wordPartι ω ≫ reducedCyclicBarMap φ)) ≫ (cyclicHomologyIso ι k q).hom := by
  have hf : f.comp ((AxesAlgebra.pointedMonoidAlgebraEquiv ι k).symm : _ →ₐ[k] _) =
      ((AxesAlgebra.pointedMonoidAlgebraEquiv ι k).symm : _ →ₐ[k] _).comp
        (PointedMonoidAlgebra.map k φ) :=
    PointedMonoidAlgebra.algHom_ext' <| CoordinateAxesMonoid.hom_ext fun i ↦ by simp [h]
  rw [wordPartToCyclicHomology, cyclicHomologyIso_hom, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reducedCyclicBarCyclicHomologyIso_hom_naturality_assoc,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, ← cyclicMap_comp,
    ← cyclicMap_comp, ← mixedComplexMap_comp, ← mixedComplexMap_comp, hf]

/-- If `φ` fixes the coordinates which occur in `ω`, then the induced endomorphism of cyclic
homology is the identity on the contribution of `ω`. -/
lemma wordPartToCyclicHomology_comp_homologyMap_eq_self (q : ℤ) {ω : Cycle ι}
    {f : AxesAlgebra ι k →ₐ[k] AxesAlgebra ι k}
    {φ : CoordinateAxesMonoid ι →*₀ CoordinateAxesMonoid ι}
    (h : ∀ i, f (AxesAlgebra.coord i) =
      (AxesAlgebra.pointedMonoidAlgebraEquiv ι k).symm (PointedMonoidAlgebra.of k _ (φ (X i))))
    (hφ : ∀ i ∈ ω, φ (X i) = X i) :
    wordPartToCyclicHomology k q ω ≫
        HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap f)) q =
      wordPartToCyclicHomology k q ω := by
  rw [wordPartToCyclicHomology_comp_homologyMap q ω f φ h,
    wordPartι_comp_reducedCyclicBarMap_congr (ψ := MonoidWithZeroHom.id _) hφ,
    reducedCyclicBarMap_id, Category.comp_id, wordPartToCyclicHomology]

/-- If `φ` sends to zero a coordinate which occurs in `ω`, then the induced endomorphism of cyclic
homology is zero on the contribution of `ω`. -/
lemma wordPartToCyclicHomology_comp_homologyMap_eq_zero (q : ℤ) {ω : Cycle ι}
    {f : AxesAlgebra ι k →ₐ[k] AxesAlgebra ι k}
    {φ : CoordinateAxesMonoid ι →*₀ CoordinateAxesMonoid ι}
    (h : ∀ i, f (AxesAlgebra.coord i) =
      (AxesAlgebra.pointedMonoidAlgebraEquiv ι k).symm (PointedMonoidAlgebra.of k _ (φ (X i))))
    {i : ι} (hi : i ∈ ω) (hφ : φ (X i) = 0) :
    wordPartToCyclicHomology k q ω ≫
        HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap f)) q = 0 := by
  rw [wordPartToCyclicHomology_comp_homologyMap q ω f φ h,
    CyclicObject.reducedCyclicHomology_map_eq_zero k fun n z ↦
      reducedCyclicBarMap_app_wordPartι_app hi hφ (a := .mk n) z, Limits.zero_comp]

/-- **The powers of a letter.** If `k` is a `ℚ`-algebra, then a nonempty cyclic word whose letters
are all equal does not contribute to cyclic homology in nonzero degrees. Indeed, the restriction to
the axis of this letter and the restriction to the origin induce the same endomorphism of cyclic
homology, by homotopy invariance. -/
lemma wordPartToCyclicHomology_eq_zero_of_not_nontrivial [Algebra ℚ k] {q : ℤ} (hq : q ≠ 0)
    {ω : Cycle ι} (hω : ω ≠ .nil) (hω' : ¬ ω.Nontrivial) : wordPartToCyclicHomology k q ω = 0 := by
  obtain ⟨i, hi⟩ := Cycle.exists_mem_of_ne_nil hω
  have hall : ∀ j ∈ ω, j = i := fun j hj ↦ by_contra fun h ↦ hω' ⟨j, i, h, hj, hi⟩
  let br : AxesAlgebra ι k →ₐ[k] Polynomial k :=
    (Pi.evalAlgHom k _ i).comp (AxesAlgebra.branchMap ι k)
  have hbr (a : AxesAlgebra ι k) (j : ι) :
      ((Polynomial.aeval a).comp br) (AxesAlgebra.coord j) = if j = i then a else 0 := by
    split_ifs with h
    · subst h; simp [br]
    · simp [br, Pi.single_eq_of_ne (Ne.symm h)]
  rw [← wordPartToCyclicHomology_comp_homologyMap_eq_self q (ω := ω)
      (f := (Polynomial.aeval (AxesAlgebra.coord i)).comp br)
      (φ := lift (fun j ↦ if j = i then X j else 0) fun j l h ↦ by
        split_ifs <;> simp_all) (fun j ↦ by rw [hbr, lift_X]; split_ifs with h <;> simp [h])
      (fun j hj ↦ by simp [hall j hj]),
    mixedComplexMap_comp, cyclicMap_comp, HomologicalComplex.homologyMap_comp,
    homologyMap_cyclicMap_polynomial_eq_of_ne_zero _ _ (Polynomial.aeval 0) hq,
    ← HomologicalComplex.homologyMap_comp, ← cyclicMap_comp, ← mixedComplexMap_comp]
  exact wordPartToCyclicHomology_comp_homologyMap_eq_zero q (φ := lift 0 (by simp))
    (fun j ↦ by rw [hbr, lift_X]; simp) hi (by simp)

/-- The condition on the period of the words in `axesCyclicWords ι m`, for words of length
`m = s i` and period `s`. -/
private lemma even_iff_even_iff {s i m : ℕ} (hi : m = s * i) :
    (Even s ↔ Even m) ↔ (Even s ∨ Odd i) := by
  grind

/-- A word in `axesCyclicWords ι (n + 1)` contributes a copy of `k` in degree `n`. -/
theorem nonempty_reducedCyclicHomology_wordPartCyclic_equiv {n : ℕ} {ω : Cycle ι}
    (h : ω ∈ axesCyclicWords ι (n + 1)) :
    Nonempty ((reducedCyclicHomology k n).obj (wordPartCyclic ω) ≃ₗ[k] k) := by
  induction ω using Quotient.inductionOn with
  | h w =>
    obtain ⟨hn, hω, hp⟩ := mem_axesCyclicWords_iff.1 h
    obtain ⟨i, hi⟩ := w.length_primitiveRoot_dvd
    exact ⟨wordPartCyclicHomologyEquivOfEvenOrOdd k w hn hω rfl (hn.symm.trans hi)
      ((even_iff_even_iff (hn.symm.trans hi)).1 (by rwa [← Cycle.period_coe]))⟩

/-- If `k` is a `ℚ`-algebra, then a word with two different letters which is not in
`axesCyclicWords ι (n + 1)` does not contribute in degree `n`. -/
theorem isZero_reducedCyclicHomology_wordPartCyclic_of_notMem [Algebra ℚ k] {n : ℕ} {ω : Cycle ι}
    (hω : ω.Nontrivial) (h : ω ∉ axesCyclicWords ι (n + 1)) :
    IsZero ((reducedCyclicHomology k n).obj (wordPartCyclic ω)) := by
  by_cases hc : ω.Chain (· ≠ ·)
  swap
  · exact isZero_reducedCyclicHomology_wordPartCyclic_of_not_chain k hω hc n
  induction ω using Quotient.inductionOn with
  | h w =>
    obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by have := Cycle.length_nontrivial hω; rintro h; simp_all)
    obtain ⟨i, hi⟩ := w.length_primitiveRoot_dvd
    have hi₀ : i ≠ 0 := by rintro rfl; omega
    have hu (j : ℕ) (hj : j ≠ 0) : IsUnit (j : k) := by
      simpa using (IsUnit.mk0 (j : ℚ) (Nat.cast_ne_zero.2 hj)).map (algebraMap ℚ k)
    by_cases hnm : (n : ℤ) = m
    swap
    · exact isZero_reducedCyclicHomology_wordPartCyclic_of_ne k w hm hc rfl (hm.symm.trans hi)
        (hu i hi₀) hnm
    · obtain rfl : n = m := by exact_mod_cast hnm
      have hp : ¬ (Even w.primitiveRoot.length ∨ Odd i) := fun hp ↦ h <|
        mem_axesCyclicWords_iff.2 ⟨hm, hc, (Cycle.period_coe w) ▸
          (even_iff_even_iff (hm.symm.trans hi)).2 hp⟩
      rw [not_or, Nat.not_even_iff_odd, Nat.not_odd_iff_even] at hp
      exact isZero_reducedCyclicHomology_wordPartCyclic_of_odd_of_even k w hm hc rfl
        (hm.symm.trans hi) hp.1 hp.2 (by simpa using hu 2 two_ne_zero) n

end Decomposition

end CoordinateAxesMonoid

/-! ### The cyclic homology relative to the origin -/

namespace AxesAlgebra

open CoordinateAxesMonoid normalizedHochschildChains MixedComplex DirectSum

variable (ι k : Type u) [CommRing k]

/-- The cyclic homology over `k` of the coordinate axes relative to the origin: the kernel of the
map `HC_q(A) → HC_q(k)` induced by the value at the origin. As this map has a section, the kernel is
the homology of the fibre of `CC(A) → CC(k)`. -/
def relativeCyclicHomology (q : ℤ) :
    Submodule k ((mixedComplex k (AxesAlgebra ι k)).cyclic.homology q) :=
  LinearMap.ker (HomologicalComplex.homologyMap
    (cyclicMap (mixedComplexMap (originValue ι k))) q).hom

variable {ι k} in
/-- A class is relative to the origin if its value at the origin is zero. -/
@[simp]
lemma mem_relativeCyclicHomology_iff {q : ℤ}
    {x : (mixedComplex k (AxesAlgebra ι k)).cyclic.homology q} :
    x ∈ relativeCyclicHomology ι k q ↔ HomologicalComplex.homologyMap
      (cyclicMap (mixedComplexMap (originValue ι k))) q x = 0 :=
  Iff.rfl

/-- The relative cyclic homology is also the kernel of the endomorphism induced by the retraction of
the axes to the origin, since the cyclic homology of `k` is a direct summand. -/
lemma relativeCyclicHomology_eq_ker (q : ℤ) : relativeCyclicHomology ι k q =
    LinearMap.ker (HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap
      ((Algebra.ofId k (AxesAlgebra ι k)).comp (originValue ι k)))) q).hom := by
  have h : HomologicalComplex.homologyMap
      (cyclicMap (mixedComplexMap (Algebra.ofId k (AxesAlgebra ι k)))) q ≫
        HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap (originValue ι k))) q = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← cyclicMap_comp, ← mixedComplexMap_comp,
      Subsingleton.elim ((originValue ι k).comp (Algebra.ofId k _)) (AlgHom.id k k),
      mixedComplexMap_id, cyclicMap_id, HomologicalComplex.homologyMap_id]
  have h' := (ModuleCat.mono_iff_injective _).1 (mono_of_mono_fac h)
  rw [mixedComplexMap_comp, cyclicMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
  exact (LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 h')).symm

variable [DecidableEq ι]

/-- The retraction of the axes to the origin is induced by the endomorphism of `Π_ι` which sends all
coordinates to zero. -/
private lemma ofId_comp_originValue_coord (i : ι) :
    ((Algebra.ofId k (AxesAlgebra ι k)).comp (originValue ι k)) (coord i) =
      (pointedMonoidAlgebraEquiv ι k).symm (PointedMonoidAlgebra.of k _
        (CoordinateAxesMonoid.lift (0 : ι → CoordinateAxesMonoid ι) (by simp) (X i))) := by
  simp

variable [Algebra ℚ k]

/-- **The cyclic homology of the coordinate axes relative to the origin.** If `k` is a `ℚ`-algebra,
then in every degree `n ≥ 1` it is the direct sum of the contributions of the cyclic words of length
`n + 1` without cyclic repetitions and with period of the same parity as `n + 1`. -/
def relativeCyclicHomologyEquiv {n : ℕ} (hn : n ≠ 0) :
    (⨁ ω : axesCyclicWords ι (n + 1),
      (reducedCyclicHomology k n).obj (wordPartCyclic (ω : Cycle ι))) ≃ₗ[k]
        relativeCyclicHomology ι k n :=
  TauCeti.ModuleCat.directSumEquivKerOfIsColimit (p := (· ∈ axesCyclicWords ι (n + 1)))
    (isColimitWordPartToCyclicHomology ι k n)
    (f := HomologicalComplex.homologyMap (cyclicMap (mixedComplexMap
      ((Algebra.ofId k (AxesAlgebra ι k)).comp (originValue ι k)))) n)
    (fun ω hω ↦ by
      obtain ⟨i, hi⟩ := Cycle.exists_mem_of_ne_nil (s := ω) (by
        rintro rfl
        simpa using (mem_axesCyclicWords_iff.1 hω).1)
      exact wordPartToCyclicHomology_comp_homologyMap_eq_zero n (ofId_comp_originValue_coord ι k)
        hi (by simp))
    (fun ω hω ↦ by
      rcases eq_or_ne ω .nil with rfl | h₀
      · exact wordPartToCyclicHomology_comp_homologyMap_eq_self n
          (ofId_comp_originValue_coord ι k) (by simp)
      have h : wordPartToCyclicHomology k n ω = 0 := by
        by_cases hω' : ω.Nontrivial
        · exact (isZero_reducedCyclicHomology_wordPartCyclic_of_notMem hω' hω).eq_of_src _ _
        · exact wordPartToCyclicHomology_eq_zero_of_not_nontrivial (by omega) h₀ hω'
      exact (congrArg (· ≫ _) h).trans (Limits.zero_comp.trans h.symm)) ≪≫ₗ
  LinearEquiv.ofEq _ _ (relativeCyclicHomology_eq_ker ι k n).symm

/-- On each summand, `relativeCyclicHomologyEquiv` is the contribution of the word. -/
@[simp]
theorem coe_relativeCyclicHomologyEquiv_lof {n : ℕ} (hn : n ≠ 0) (ω : axesCyclicWords ι (n + 1))
    (x : (reducedCyclicHomology k n).obj (wordPartCyclic (ω : Cycle ι))) :
    (relativeCyclicHomologyEquiv ι k hn (lof k _ _ ω x)).val =
      (wordPartToCyclicHomology k n (ω : Cycle ι)).hom x :=
  -- The equality of kernels in the definition of `relativeCyclicHomologyEquiv` does not change the
  -- underlying element.
  (LinearEquiv.coe_ofEq_apply (relativeCyclicHomology_eq_ker ι k n).symm _).trans
    (TauCeti.ModuleCat.coe_directSumEquivKerOfIsColimit_lof
      (isColimitWordPartToCyclicHomology ι k n) _ _ ω x)

omit [DecidableEq ι] in
/-- In every degree `n ≥ 1`, the cyclic homology of the coordinate axes relative to the origin, over
a `ℚ`-algebra `k`, is a free `k`-module on the set `axesCyclicWords ι (n + 1)` of cyclic words. The
set `ι` of axes may be infinite. -/
theorem nonempty_relativeCyclicHomology_equiv_finsupp {n : ℕ} (hn : n ≠ 0) :
    Nonempty (relativeCyclicHomology ι k n ≃ₗ[k] (axesCyclicWords ι (n + 1) →₀ k)) := by
  classical
  exact ⟨(relativeCyclicHomologyEquiv ι k hn).symm ≪≫ₗ
    DirectSum.congrLinearEquiv (fun ω ↦
      (nonempty_reducedCyclicHomology_wordPartCyclic_equiv (k := k) ω.property).some) ≪≫ₗ
    (finsuppLEquivDirectSum k k _).symm⟩

omit [DecidableEq ι] in
/-- **The cyclic homology of the axes in affine `d`-space.** For `d` axes and a `ℚ`-algebra `k`, the
cyclic homology relative to the origin in degree `n ≥ 1` is `k ^ c`, where `c` is the sum of the
numbers `cyc_d(s)` over the divisors `s` of `n + 1` of the same parity as `n + 1`. -/
theorem nonempty_relativeCyclicHomology_equiv_fin [Finite ι] {n : ℕ} (hn : n ≠ 0) :
    Nonempty (relativeCyclicHomology ι k n ≃ₗ[k]
      (Fin (axesMultiplicity (Nat.card ι) (n + 1)) → k)) := by
  obtain ⟨e⟩ := nonempty_relativeCyclicHomology_equiv_finsupp ι k hn
  exact ⟨e ≪≫ₗ Finsupp.linearEquivFunOnFinite k k _ ≪≫ₗ
    LinearEquiv.funCongrLeft k k (Finite.equivFinOfCardEq
      (card_axesCyclicWords ι n.succ_ne_zero)).symm⟩

omit [DecidableEq ι] in
/-- The rank of the cyclic homology of the axes in affine `d`-space relative to the origin. -/
theorem finrank_relativeCyclicHomology [Nontrivial k] [Finite ι] {n : ℕ} (hn : n ≠ 0) :
    Module.finrank k (relativeCyclicHomology ι k n) = axesMultiplicity (Nat.card ι) (n + 1) := by
  obtain ⟨e⟩ := nonempty_relativeCyclicHomology_equiv_fin ι k hn
  rw [e.finrank_eq, Module.finrank_fin_fun]

end AxesAlgebra

end TauCeti
