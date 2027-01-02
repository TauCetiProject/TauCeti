/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation.Slice
public import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex.Symmetry
import TauCeti.Geometry.Manifold.TubularNeighborhood.Diagonal
import TauCeti.Topology.VectorBundle.Thom.Tube.Local.Evaluation

/-!
# The diagonal class of an oriented manifold which need not be compact

Let `X` be a connected orientable smooth manifold without boundary, of positive dimension `n`, not
necessarily compact, oriented by `oX`. There is exactly one class `D ∈ Hⁿ(X × X, X × X ∖ Δ; ℤ)`
whose local evaluation along every slice `x ↦ (x, x₀)` at `x₀` is `1`
(`TauCeti.HomologicalOrientation.diagonalClass`). It is a Thom class of a tube around the diagonal,
up to sign.

For compact `X` the class computes intersection numbers
(`TauCeti.Geometry.Manifold.IntersectionNumber`). The compactness is not needed to construct it:
this is what defines intersection numbers on the universal cover of a closed manifold with infinite
fundamental group.

## Main definitions

* `TauCeti.HomologicalOrientation.diagonalClass`: the diagonal class of `oX`.

## Main results

* `TauCeti.HomologicalOrientation.eq_of_localEval_slice_eq`: a class of the diagonal is determined
  by its values on the slices, on any homologically oriented smooth manifold without boundary,
  connected or not, in any dimension and with any coefficients.
* `TauCeti.HomologicalOrientation.eq_diagonalClass`: a class with the value `1` on every slice is
  the diagonal class.
* `TauCeti.HomologicalOrientation.singularCohomologyMap_prodMap_diagonalClass` and
  `singularCohomologyMap_prodSwap_diagonalClass`: its behaviour under a map applied to both
  factors, and under the exchange of the factors.
* `TauCeti.HomologicalOrientation.diagonalClass_neg`: reversing the orientation negates the
  diagonal class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11 (the diagonal cohomology class).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 and §12.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Module Set Topology TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

open scoped _root_.Manifold ContDiff

variable {X EX H : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace H]
  (I : ModelWithCorners ℝ EX H) [I.Boundaryless] [ChartedSpace H X] [IsManifold I ∞ X]

include I in
/-- A tube around the diagonal, read on its fibres: there are maps of the model space into `X × X`,
one through each point of the diagonal, along which the local evaluations determine the classes of
the diagonal, and, for an orientable `X` of positive dimension, a class with unit values. -/
private theorem exists_localEval_tube_diagonal {n : ℕ} (hn : finrank ℝ EX = n)
    (oE : HomologicalOrientation EX EX n) :
    ∃ φ : X → C(EX, X × X), (∀ x, φ x 0 = (x, x)) ∧
      (∀ (V : ModuleCat.{0} ℤ)
        (d : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n),
        (∀ x, oE.localEval V d (φ x) 0 = 0) → d = 0) ∧
      (Orientable I X → n ≠ 0 →
        ∃ c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n,
          ∀ x, IsUnit (oE.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) c (φ x) 0).down) := by
  obtain ⟨E, _, _, _, _, _, _, Φ, hΦ, hΦδ, hν⟩ :=
    SmoothEmbedding.exists_tube_diagonal I (X := X) hn
  let δ : C(X, X × X) := (ContinuousMap.id X).prodMk (ContinuousMap.id X)
  have hr : range δ = diagonal X := range_diag
  have hδ : IsClosed (range δ) := hr ▸ isClosed_diagonal
  refine ⟨fun x ↦ tubeFiberMap Φ x, fun x ↦ tubeFiberMap_zero (δ := δ) hΦδ x,
    fun V d hd ↦ eq_zero_of_forall_localEval_tubeFiberMap_eq_zero hΦ hΦδ hδ hr hn oE V d hd,
    fun horient hn0 ↦ ?_⟩
  obtain ⟨ν⟩ := hν horient
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  exact exists_isUnit_localEval_tubeFiberMap hΦ hΦδ hδ hr ν hn oE

variable [ChartedSpace EX X]

omit [SecondCountableTopology X] in
/-- The local evaluation of a class of the diagonal along a map of the model space through `(x, x)`
is the intersection index of its two components times the local evaluation along the slice. -/
private theorem localEval_eq_intersectionIndex_smul_slice {n : ℕ}
    (oX : HomologicalOrientation X EX n) (hn : finrank ℝ EX = n)
    (oE : HomologicalOrientation EX EX n) {φ : C(EX, X × X)} {x : X} (hφ : φ 0 = (x, x))
    (V : ModuleCat.{0} ℤ)
    (c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) :
    oE.localEval V c φ 0 =
      oE.intersectionIndex oX (ContinuousMap.fst.comp φ) (ContinuousMap.snd.comp φ) 0 •
        oX.localEval V c ((ContinuousMap.id X).prodMk (.const X x)) x := by
  have h := oE.localEval_prodMk oX (ContinuousMap.fst.comp φ) (ContinuousMap.snd.comp φ) hn V c 0
  have h₀ : (ContinuousMap.fst.comp φ) 0 = x := congrArg Prod.fst hφ
  have hφ' : (ContinuousMap.fst.comp φ).prodMk (ContinuousMap.snd.comp φ) = φ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [h₀, hφ'] at h
  exact h

include I in
/-- **Classes of the diagonal are determined by their values on the slices**, read with the
orientation `oX`. -/
theorem eq_of_localEval_slice_eq {n : ℕ} (oX : HomologicalOrientation X EX n)
    (hn : finrank ℝ EX = n) (V : ModuleCat.{0} ℤ)
    {c d : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n}
    (h : ∀ x₀ : X, oX.localEval V c ((ContinuousMap.id X).prodMk (.const X x₀)) x₀ =
      oX.localEval V d ((ContinuousMap.id X).prodMk (.const X x₀)) x₀) : c = d := by
  obtain ⟨oE⟩ := nonempty_of_simplyConnectedSpace (M := EX) hn
  obtain ⟨φ, hφ, hzero, -⟩ := exists_localEval_tube_diagonal (X := X) I hn oE
  refine sub_eq_zero.1 (hzero V _ fun x ↦ ?_)
  rw [localEval_eq_intersectionIndex_smul_slice oX hn oE (hφ x), sub_eq_add_neg,
    localEval_add_class, localEval_neg_class, h, add_neg_cancel]
  exact zsmul_zero _

variable [ConnectedSpace X] [Orientable I X]

include I in
/-- A class of the diagonal with value `1` on every slice exists. -/
private theorem exists_localEval_slice_eq_one {n : ℕ} (oX : HomologicalOrientation X EX n)
    (hn : finrank ℝ EX = n) (hn0 : n ≠ 0) :
    ∃ c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n,
      ∀ x₀ : X, oX.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) c
        ((ContinuousMap.id X).prodMk (.const X x₀)) x₀ = ULift.up 1 := by
  obtain ⟨oE⟩ := nonempty_of_simplyConnectedSpace (M := EX) hn
  obtain ⟨φ, hφ, -, hunit⟩ := exists_localEval_tube_diagonal (X := X) I hn oE
  obtain ⟨c₀, hc₀⟩ := hunit ‹_› hn0
  have hslice (x : X) : IsUnit (oX.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) c₀
      ((ContinuousMap.id X).prodMk (.const X x)) x).down := by
    have h := hc₀ x
    rw [localEval_eq_intersectionIndex_smul_slice oX hn oE (hφ x), ULift.smul_down,
      smul_eq_mul] at h
    exact isUnit_of_mul_isUnit_right h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hconst := isLocallyConstant_localEval_slice oX hn _ c₀
  rcases Int.isUnit_iff.1 (hslice x) with h | h
  · exact ⟨c₀, fun y ↦ (hconst.apply_eq_of_preconnectedSpace y x).trans (ULift.ext h)⟩
  · refine ⟨-c₀, fun y ↦ ?_⟩
    rw [localEval_neg_class, hconst.apply_eq_of_preconnectedSpace y x]
    refine neg_eq_iff_eq_neg.2 (ULift.ext ?_)
    rw [ULift.neg_down]
    exact h

/-! ### The diagonal class -/

variable {n : ℕ} (oX : HomologicalOrientation X EX n) (hn : finrank ℝ EX = n) (hn0 : n ≠ 0)

/-- **The diagonal class** of an oriented connected manifold: the class of
`Hⁿ(X × X, X × X ∖ Δ; ℤ)` with value `1` on every slice `x ↦ (x, x₀)`. -/
def diagonalClass :
    (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n :=
  Classical.choose (exists_localEval_slice_eq_one I oX hn hn0)

/-- The diagonal class has the value `1` on every slice. -/
@[simp]
theorem localEval_diagonalClass_slice (x₀ : X) :
    oX.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) (oX.diagonalClass I hn hn0)
      ((ContinuousMap.id X).prodMk (.const X x₀)) x₀ = ULift.up 1 :=
  Classical.choose_spec (exists_localEval_slice_eq_one I oX hn hn0) x₀

/-- A class of the diagonal with value `1` on every slice is the diagonal class. -/
theorem eq_diagonalClass
    {c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (h : ∀ x₀ : X, oX.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) c
      ((ContinuousMap.id X).prodMk (.const X x₀)) x₀ = ULift.up 1) :
    c = oX.diagonalClass I hn hn0 :=
  eq_of_localEval_slice_eq I oX hn _ fun x₀ ↦ by rw [h, localEval_diagonalClass_slice]

/-- **Reversing the orientation** negates the diagonal class. -/
@[simp]
theorem diagonalClass_neg : (-oX).diagonalClass I hn hn0 = -oX.diagonalClass I hn hn0 :=
  (eq_diagonalClass I (-oX) hn hn0 fun x₀ ↦ by
    rw [localEval_neg, localEval_neg_class, localEval_diagonalClass_slice, neg_neg]).symm

/-- **A map applied to both factors** multiplies the diagonal class by its local index: for a map
`t : X → X'` of oriented manifolds of constant local index `u` such that `t × t` carries the
complement of the diagonal into the complement of the diagonal, `(t × t)^* D' = u • D`. -/
theorem singularCohomologyMap_prodMap_diagonalClass {X' EX' H' : Type} [TopologicalSpace X']
    [T2Space X'] [SecondCountableTopology X'] [ConnectedSpace X'] [NormedAddCommGroup EX']
    [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX'] [TopologicalSpace H']
    (I' : ModelWithCorners ℝ EX' H') [I'.Boundaryless] [ChartedSpace H' X']
    [IsManifold I' ∞ X'] [Orientable I' X'] [ChartedSpace EX' X']
    (oX' : HomologicalOrientation X' EX' n) (hn' : finrank ℝ EX' = n) {t : C(X, X')} {u : ℤˣ}
    (hu : ∀ x, oX.localIndex oX' t x = u)
    (h : MapsTo (TopCat.ofHom (t.prodMap t)) ((diagonal X)ᶜ : Set (TopCat.of (X × X)))
      ((diagonal X')ᶜ : Set (TopCat.of (X' × X')))) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom (t.prodMap t)) h) n
        (oX'.diagonalClass I' hn' hn0) = (u : ℤ) • oX.diagonalClass I hn hn0 := by
  refine eq_of_localEval_slice_eq I oX hn _ fun x₀ ↦ ?_
  have hs : ∀ᶠ y in 𝓝[≠] (t x₀),
      (ContinuousMap.id X').prodMk (.const X' (t x₀)) y ∈ (diagonal X')ᶜ :=
    eventually_nhdsWithin_of_forall fun _ hy ↦ by simpa using hy
  have hcomp : (t.prodMap t).comp ((ContinuousMap.id X).prodMk (.const X x₀)) =
      ((ContinuousMap.id X').prodMk (.const X' (t x₀))).comp t :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [oX.localEval_singularCohomologyMap _ _ (t.prodMap t) h
      (fun q hq hd ↦ hq (congrArg t hd)), hcomp, oX.localEval_comp _ _ oX' t _ hs, hu,
    localEval_diagonalClass_slice, localEval_zsmul_class, localEval_diagonalClass_slice]

/-- **Exchanging the factors** multiplies the diagonal class by `(-1) ^ n`. -/
theorem singularCohomologyMap_prodSwap_diagonalClass
    (h : MapsTo (TopCat.ofHom (ContinuousMap.prodSwap : C(X × X, X × X)))
      ((diagonal X)ᶜ : Set (TopCat.of (X × X))) ((diagonal X)ᶜ : Set (TopCat.of (X × X)))) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.prodSwap : C(X × X, X × X))) h) n
        (oX.diagonalClass I hn hn0) = (-1 : ℤ) ^ n • oX.diagonalClass I hn hn0 := by
  refine eq_of_localEval_slice_eq I oX hn _ fun x₀ ↦ ?_
  have hi : oX.intersectionIndex oX (.const X x₀) (ContinuousMap.id X) x₀ = (-1) ^ n := by
    have hconst : oX.intersectionIndex oX (ContinuousMap.id X) (.const X x₀) x₀ = 1 := by
      simpa [oX.localIndex_id hn] using oX.intersectionIndex_const oX (ContinuousMap.id X) hn x₀
    rw [oX.intersectionIndex_comm oX hn (ContinuousMap.id X) (.const X x₀), hconst, mul_one]
  have hcomp : (ContinuousMap.prodSwap : C(X × X, X × X)).comp
        ((ContinuousMap.id X).prodMk (.const X x₀)) =
      (ContinuousMap.const X x₀).prodMk (ContinuousMap.id X) :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [oX.localEval_singularCohomologyMap _ _ (ContinuousMap.prodSwap : C(X × X, X × X)) h
      (fun q hq hd ↦ hq hd.symm), hcomp, oX.localEval_prodMk oX _ _ hn, hi,
    ContinuousMap.const_apply, localEval_zsmul_class]

end HomologicalOrientation

end TauCeti
