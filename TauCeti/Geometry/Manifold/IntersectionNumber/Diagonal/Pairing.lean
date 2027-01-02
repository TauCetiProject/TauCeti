/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.Geometry.Manifold.IntersectionNumber.Diagonal.Class
import TauCeti.Algebra.Ring.Parity
import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation.Naturality
import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross.ULift
import TauCeti.Geometry.Manifold.TubularNeighborhood.Diagonal
import TauCeti.Topology.VectorBundle.Thom.Tube.Diagonal

/-!
# The intersection pairing of the homology of a manifold which need not be compact

Let `X` be a connected orientable smooth `n`-manifold without boundary, `n ≠ 0`, not necessarily
compact, oriented by `oX`, and let `p + q = n`. The **intersection pairing** of `a ∈ Hₚ(X; ℤ)` and
`b ∈ H_q(X; ℤ)` is

  `a · b = (-1) ^ q ⟨D, a × b⟩`,

where `D` is the diagonal class of `oX` (`TauCeti.HomologicalOrientation.diagonalClass`). For
compact `X` and `p = q` it is the intersection pairing defined through Poincaré duality.

## Main definitions

* `TauCeti.HomologicalOrientation.diagonalPairing`: the intersection pairing `a · b`.

## Main results

* `TauCeti.HomologicalOrientation.diagonalPairing_apply`: the pairing through the diagonal class.
* `TauCeti.HomologicalOrientation.diagonalPairing_comm`: `b · a = (-1) ^ (p * q) a · b`.
* `TauCeti.HomologicalOrientation.diagonalPairing_neg`: reversing the orientation negates the
  pairing.
* `TauCeti.HomologicalOrientation.diagonalPairing_map_map`: an injective map `t : X → X'` of
  constant local index `u` satisfies `t_* a · t_* b = u (a · b)`.
* `TauCeti.HomologicalOrientation.diagonalPairing_eq_zero_of_disjoint`: classes carried by maps with
  disjoint images pair to zero.
* `TauCeti.HomologicalOrientation.diagonalPairing_map_intFundamentalClass_eq_evalFundamentalClass`:
  `f_*[M] · g_*[N]` is `(-1) ^ q ⟨D, (f × g)_*[M × N]⟩`.
* `TauCeti.HomologicalOrientation.diagonalPairing_map_intFundamentalClass`: `f_*[M] · g_*[N]` is
  `(-1) ^ q` times the sum of the local intersection indices of `f` and `g`, when these have
  finitely many coincidences.
* `TauCeti.HomologicalOrientation.diagonalPairing_map_intFundamentalClass_of_homotopic`: the same
  count for a perturbation of `f × g`.
* `TauCeti.HomologicalOrientation.diagonalPairing_eq_intersectionPairing`: for compact `X` the
  pairing is the intersection pairing.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VIII, §13.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module MonoidalCategory Set Topology

namespace TauCeti

namespace HomologicalOrientation

open scoped _root_.Manifold ContDiff

section Functional

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {A : Set Y} {A' : Set Y'} {n : ℕ}

/-- The value on a relative class, as a functional on the homology of the ambient space, linear in
the class. -/
private def kroneckerDown :
    (TopPair.ofSubset (X := TopCat.of Y) A).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n →ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y) →ₗ[ℤ] ℤ :=
  LinearMap.compRight ℤ (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap ∘ₗ
    ModuleCat.homLinearEquiv.toLinearMap ∘ₗ (TopCat.of Y).singularKronecker ℤ n ∘ₗ
      ((TopPair.ofSubset (X := TopCat.of Y) A).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom

private theorem kroneckerDown_apply
    (c : (TopPair.ofSubset (X := TopCat.of Y) A).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) :
    kroneckerDown c z = (((TopCat.of Y).singularKronecker ℤ n
        ((TopPair.ofSubset (X := TopCat.of Y) A).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n c)).hom z).down :=
  (rfl)

/-- Evaluation of a relative class after pushing a homology class forward is evaluation of the
pulled back class. -/
private theorem kroneckerDown_map (s : C(Y, Y'))
    (hs : MapsTo (TopCat.ofHom s) (A : Set (TopCat.of Y)) (A' : Set (TopCat.of Y')))
    (c : (TopPair.ofSubset (X := TopCat.of Y') A').singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) :
    kroneckerDown c
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom s)).hom z) =
      kroneckerDown (TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom s) hs) n c) z := by
  have h := ConcreteCategory.congr_hom
    (TopPair.singularKronecker_singularCohomologyπ_singularCohomologyMap_ofSubsetMap
      (TopCat.ofHom s) hs ℤ n c) z
  exact (congrArg ULift.down (h.trans (ConcreteCategory.comp_apply _ _ _))).symm

end Functional

section CrossProduct

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {p q n : ℕ}

/-- The cross product `a × b` of integral classes, read with coefficients `ULift ℤ`. -/
private def uliftCross (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of A))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of B)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (A × B)) :=
  (uliftIntHomologyIso (TopCat.of (A × B)) n).inv.hom
    (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of A) (TopCat.of B) p q n h a b)

end CrossProduct

section Compact

variable {X EX H : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace H]
  (I : ModelWithCorners ℝ EX H) [I.Boundaryless] [ChartedSpace H X] [IsManifold I ∞ X]
  [ChartedSpace EX X] {p : ℕ} (oX : HomologicalOrientation X EX (p + p))
  (hn : finrank ℝ EX = p + p)

include hn in
/-- **The relative diagonal class.** Let `X` be a closed connected smooth orientable manifold of
dimension `2p > 0`, with a homological orientation `oX`. There are a class
`c ∈ H²ᵖ(X × X, X × X ∖ Δ; ℤ)` supported on the diagonal and a sign `ε = ±1` such that `c` has the
local evaluation `ε` along every slice `x ↦ (x, x₀)` at `x₀`, and the intersection pairing is
`a · b = ε (-1)ᵖᵖ ⟨c, a × b⟩`. -/
private theorem exists_diagonalClass [Orientable I X] (hp : p ≠ 0) :
    ∃ (c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p)) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧
      (∀ x₀ : X, oX.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) c
        ((ContinuousMap.id X).prodMk (.const X x₀)) x₀ = ULift.up ε) ∧
      (∀ a b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
          (TopCat.of X),
        oX.intersectionPairing hn rfl a b =
          ε * ((-1) ^ (p * p) * (((TopCat.of (X × X)).singularKronecker ℤ (p + p)
              ((TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomologyπ
                (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p) c)).hom
            (uliftCross rfl a b)).down)) := by
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact EX X
  obtain ⟨E, _, _, _, _, _, _, Φ, hΦ, hΦδ, hν⟩ :=
    SmoothEmbedding.exists_tube_diagonal I (X := X) hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨ν⟩ := hν ‹Orientable I X›
  let δ : C(X, X × X) := (ContinuousMap.id X).prodMk (ContinuousMap.id X)
  have hr : range δ = diagonal X := range_diag
  have hδ : IsClosed (range δ) := hr ▸ isClosed_diagonal
  obtain ⟨ε, hε, h₁, h₂⟩ := exists_evalFundamentalClass_tubeExtension_diagonal oX hn hn hΦ
    (δ := δ) hΦδ hδ (fun _ ↦ rfl) (ν.isThomClass_thomClass hn)
  obtain ⟨c, hc⟩ : ∃ c : (TopPair.ofSubset (X := TopCat.of (X × X))
        (diagonal X)ᶜ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (q.succ + q.succ),
      (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (q.succ + q.succ) c =
        tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) EX E
          hΦ hΦδ hδ (q.succ + q.succ) (ν.thomClass hn) := by
    rw [← hr]
    exact ⟨(tubeCohomologyIso _ ℤ _ EX E hΦ hΦδ hδ _).inv (ν.thomClass hn),
      (tubeExtension_apply ..).symm⟩
  refine ⟨c, ε, hε, fun x₀ ↦ ?_, fun a b ↦ ?_⟩
  · refine ULift.ext ((congrArg ULift.down
      (oX.evalFundamentalClass_singularCohomologyπ_prodMk_const hn _ c x₀).symm).trans ?_)
    rw [hc]
    exact h₁ x₀
  · rw [h₂ a b, hc, uliftCross]

end Compact

variable {X EX H : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ConnectedSpace X] [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [TopologicalSpace H] (I : ModelWithCorners ℝ EX H) [I.Boundaryless] [ChartedSpace H X]
  [IsManifold I ∞ X] [Orientable I X] [ChartedSpace EX X]

section Pairing

variable {n p q : ℕ} (oX : HomologicalOrientation X EX n) (hn : finrank ℝ EX = n) (hn0 : n ≠ 0)

/-- The value on the diagonal class, as a functional on the homology of `X × X`. -/
private def diagonalKronecker :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (X × X)) →ₗ[ℤ] ℤ :=
  kroneckerDown (oX.diagonalClass I hn hn0)

/-- **The intersection pairing** `a · b = (-1) ^ q ⟨D, a × b⟩` of `Hₚ(X; ℤ)` and `H_q(X; ℤ)` for an
oriented `n`-manifold with `p + q = n`, where `D` is the diagonal class. -/
def diagonalPairing (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of X)
      →ₗ[ℤ] ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of X) →ₗ[ℤ] ℤ :=
  (-1 : ℤ) ^ q •
    (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of X) (TopCat.of X) p q n h).compr₂ₛₗ
      (oX.diagonalKronecker I hn hn0 ∘ₗ
        (uliftIntHomologyIso (TopCat.of (X × X)) n).inv.hom)

/-- The intersection pairing is `(-1) ^ q` times the Kronecker pairing of the diagonal class with
the cross product. -/
theorem diagonalPairing_apply (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.diagonalPairing I hn hn0 h a b =
      (-1) ^ q * (((TopCat.of (X × X)).singularKronecker ℤ n
        ((TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n
          (oX.diagonalClass I hn hn0))).hom
        ((uliftIntHomologyIso (TopCat.of (X × X)) n).inv.hom
          (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of X) (TopCat.of X) p q n h a b))).down :=
  (rfl)

/-- A map `X × X → X' × X'` which pulls the diagonal class of `X'` back to `u` times that of `X`
multiplies the pairing with it by `u`. -/
private theorem diagonalKronecker_map {X' EX' H' : Type} [TopologicalSpace X']
    [T2Space X'] [SecondCountableTopology X']
    [ConnectedSpace X'] [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ EX' H') [I'.Boundaryless] [ChartedSpace H' X']
    [IsManifold I' ∞ X'] [Orientable I' X'] [ChartedSpace EX' X']
    (oX' : HomologicalOrientation X' EX' n) (hn' : finrank ℝ EX' = n)
    (s : C(X × X, X' × X'))
    (hs : MapsTo (TopCat.ofHom s) ((diagonal X)ᶜ : Set (TopCat.of (X × X)))
      ((diagonal X')ᶜ : Set (TopCat.of (X' × X')))) {u : ℤ}
    (hD : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom s) hs) n
      (oX'.diagonalClass I' hn' hn0) = u • oX.diagonalClass I hn hn0)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (X × X))) :
    oX'.diagonalKronecker I' hn' hn0
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom s)).hom z) =
      u * oX.diagonalKronecker I hn hn0 z := by
  rw [diagonalKronecker, diagonalKronecker, kroneckerDown_map s hs, hD, map_zsmul,
    LinearMap.smul_apply, smul_eq_mul]

private theorem diagonalPairing_eq_diagonalKronecker (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.diagonalPairing I hn hn0 h a b =
      (-1) ^ q * oX.diagonalKronecker I hn hn0 (uliftCross h a b) :=
  (rfl)

/-- `f_* a · g_* b` is `(-1) ^ q` times the value of the diagonal class on `(f × g)_*(a × b)`. -/
private theorem diagonalPairing_map_map_eq (h : p + q = n) {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, X)) (g : C(B, X))
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of A))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of B)) :
    oX.diagonalPairing I hn hn0 h
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom a)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom b) =
      (-1) ^ q * oX.diagonalKronecker I hn hn0
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f.prodMap g))).hom
            (uliftCross h a b)) := by
  rw [diagonalPairing_eq_diagonalKronecker, uliftCross, uliftCross,
    map_prodMap_uliftIntHomologyIso_inv_singularHomologyCrossBilinear]

/-- **Graded symmetry** of the intersection pairing: `b · a = (-1) ^ (p * q) a · b`. -/
theorem diagonalPairing_comm (h : p + q = n) (h' : q + p = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.diagonalPairing I hn hn0 h' b a = (-1) ^ (p * q) * oX.diagonalPairing I hn hn0 h a b := by
  have hswap : MapsTo (TopCat.ofHom (ContinuousMap.prodSwap : C(X × X, X × X)))
      ((diagonal X)ᶜ : Set (TopCat.of (X × X))) ((diagonal X)ᶜ : Set (TopCat.of (X × X))) :=
    fun x hx hd ↦ hx hd.symm
  have hpq : (-1 : ℤ) ^ n = (-1) ^ p * (-1) ^ q := by rw [← h, pow_add]
  have hsw : uliftCross h' b a = (-1 : ℤ) ^ (p * q) •
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.prodSwap : C(X × X, X × X)))).hom (uliftCross h a b) :=
    uliftIntHomologyIso_inv_singularHomologyCrossBilinear_swap h h' a b
  rw [diagonalPairing_eq_diagonalKronecker, diagonalPairing_eq_diagonalKronecker,
    hsw, map_zsmul,
    oX.diagonalKronecker_map I hn hn0 I oX hn _ hswap
      (oX.singularCohomologyMap_prodSwap_diagonalClass I hn hn0 hswap), smul_eq_mul, hpq,
    mul_left_comm ((-1 : ℤ) ^ p), mul_assoc ((-1 : ℤ) ^ p), neg_one_pow_mul_neg_one_pow_mul]

/-- **Invariance** of the intersection pairing: an injective map `t : X → X'` of oriented manifolds
of constant local index `u` satisfies `t_* a · t_* b = u (a · b)`. -/
theorem diagonalPairing_map_map {X' EX' H' : Type} [TopologicalSpace X'] [T2Space X']
    [SecondCountableTopology X']
    [ConnectedSpace X'] [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ EX' H') [I'.Boundaryless] [ChartedSpace H' X']
    [IsManifold I' ∞ X'] [Orientable I' X'] [ChartedSpace EX' X']
    (oX' : HomologicalOrientation X' EX' n) (hn' : finrank ℝ EX' = n)
    (h : p + q = n) {t : C(X, X')} (ht : Function.Injective t) {u : ℤˣ}
    (hu : ∀ x, oX.localIndex oX' t x = u)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX'.diagonalPairing I' hn' hn0 h
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom t)).hom a)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom t)).hom b) = u * oX.diagonalPairing I hn hn0 h a b := by
  have htt : MapsTo (TopCat.ofHom (t.prodMap t)) ((diagonal X)ᶜ : Set (TopCat.of (X × X)))
      ((diagonal X')ᶜ : Set (TopCat.of (X' × X'))) := fun x hx hd ↦ hx (ht hd)
  rw [diagonalPairing_map_map_eq, diagonalPairing_eq_diagonalKronecker,
    oX.diagonalKronecker_map I hn hn0 I' oX' hn' _ htt
      (oX.singularCohomologyMap_prodMap_diagonalClass I hn hn0 I' oX' hn' hu htt),
    mul_left_comm]

/-- Classes carried by maps with disjoint images have intersection pairing `0`. -/
theorem diagonalPairing_eq_zero_of_disjoint (h : p + q = n) {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] {f : C(A, X)} {g : C(B, X)} (hfg : Disjoint (range f) (range g))
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of A))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of B)) :
    oX.diagonalPairing I hn hn0 h
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom a)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom b) = 0 := by
  have hmaps : MapsTo (TopCat.ofHom (f.prodMap g)) (univ : Set (TopCat.of (A × B)))
      ((diagonal X)ᶜ : Set (TopCat.of (X × X))) := fun x _ e ↦
    hfg.ne_of_mem (mem_range_self x.1) (mem_range_self x.2) e
  have hc : (TopPair.ofSubset (X := TopCat.of (A × B)) univ).singularCohomologyπ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom (f.prodMap g)) hmaps) n
        (oX.diagonalClass I hn hn0)) = 0 := by
    rw [TopPair.singularCohomologyπ_ofSubset_univ]
    simp
  have h0 : kroneckerDown (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (TopCat.ofHom (f.prodMap g)) hmaps) n
        (oX.diagonalClass I hn hn0)) = 0 := by
    simp [kroneckerDown, hc]
  rw [diagonalPairing_map_map_eq, diagonalKronecker, kroneckerDown_map _ hmaps, h0,
    LinearMap.zero_apply, mul_zero]

/-- **For compact `X` the pairing is the intersection pairing** defined through Poincaré duality. -/
theorem diagonalPairing_eq_intersectionPairing [CompactSpace X] (h : p + p = n) :
    oX.diagonalPairing I hn hn0 h = oX.intersectionPairing hn h := by
  subst h
  obtain ⟨c, ε, hε, hs, hc⟩ := exists_diagonalClass I oX hn (by omega : p ≠ 0)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hD : ε • c = oX.diagonalClass I hn hn0 := by
    refine oX.eq_diagonalClass I hn hn0 fun x₀ ↦ ?_
    rw [localEval_zsmul_class, hs x₀]
    exact ULift.ext ((ULift.smul_down _ _).trans hε2)
  have hK (z) : oX.diagonalKronecker I hn hn0 z = ε * kroneckerDown c z := by
    rw [diagonalKronecker, ← hD, map_zsmul]
    exact (LinearMap.smul_apply _ _ _).trans (smul_eq_mul _ _)
  refine LinearMap.ext₂ fun a b ↦ ?_
  rw [diagonalPairing_eq_diagonalKronecker, hK, kroneckerDown_apply, hc a b, mul_left_comm,
    neg_one_pow_mul_eq_neg_one_pow_of_even_add (⟨p, rfl⟩ : Even (p + p))]

/-- **Reversing the orientation** negates the intersection pairing. -/
@[simp]
theorem diagonalPairing_neg (h : p + q = n) :
    (-oX).diagonalPairing I hn hn0 h = -oX.diagonalPairing I hn hn0 h := by
  have hK : (-oX).diagonalKronecker I hn hn0 = -oX.diagonalKronecker I hn hn0 := by
    rw [diagonalKronecker, diagonalKronecker, diagonalClass_neg, map_neg]
  refine LinearMap.ext₂ fun a b ↦ ?_
  rw [LinearMap.neg_apply, LinearMap.neg_apply, diagonalPairing_eq_diagonalKronecker,
    diagonalPairing_eq_diagonalKronecker, hK, LinearMap.neg_apply, mul_neg]

end Pairing

section FundamentalClass

variable {p q : ℕ} (oX : HomologicalOrientation X EX (p + q)) (hn : finrank ℝ EX = p + q)
  (hn0 : p + q ≠ 0) {M N EM EN : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [FiniteDimensional ℝ EN] [ChartedSpace EN N] [ChartedSpace (EM × EN) (M × N)]
  (oM : HomologicalOrientation M EM p) (oN : HomologicalOrientation N EN q)
  (hM : finrank ℝ EM = p) (hN : finrank ℝ EN = q)

/-- `f_*[M] · g_*[N]` is `(-1) ^ q` times the value of the diagonal class on `(f × g)_*[M × N]`. -/
theorem diagonalPairing_map_intFundamentalClass_eq_evalFundamentalClass (f : C(M, X))
    (g : C(N, X)) :
    oX.diagonalPairing I hn hn0 rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)) =
      (-1) ^ q * ((oM.prod hM oN).evalFundamentalClass (by rw [finrank_prod, hM, hN])
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap g)
        ((TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + q)
          (oX.diagonalClass I hn hn0))).down := by
  rw [diagonalPairing_apply,
    uliftIntHomologyIso_inv_singularHomologyCrossBilinear_map_intFundamentalClass hM hN oM oN f g,
    (oM.prod hM oN).evalFundamentalClass_apply]

/-- **The intersection pairing counts the coincidences of any perturbation**: `f_*[M] · g_*[N]` is
`(-1) ^ q` times the sum of the local intersection indices of `a` and `b`, when `(a, b)` is
homotopic to `f × g` and `a` and `b` have finitely many coincidences. -/
theorem diagonalPairing_map_intFundamentalClass_of_homotopic (f : C(M, X)) (g : C(N, X))
    {a b : C(M × N, X)} (hab : (f.prodMap g).Homotopic (a.prodMk b))
    (hfin : {x | a x = b x}.Finite) :
    oX.diagonalPairing I hn hn0 rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)) =
      (-1) ^ q * ∑ᶠ x, (oM.prod hM oN).intersectionIndex oX a b x := by
  have h := (oM.prod hM oN).evalFundamentalClass_singularCohomologyπ_prodMk_eq_sum_smul oX a b
    (by rw [finrank_prod, hM, hN]) hn _ (oX.diagonalClass I hn hn0)
    (ε := ULift.up 1) (oX.localEval_diagonalClass_slice I hn hn0) hfin
  rw [diagonalPairing_map_intFundamentalClass_eq_evalFundamentalClass,
    (oM.prod hM oN).evalFundamentalClass_eq_of_homotopic _ _ hab,
    finsum_intersectionIndex_eq_sum _ _ _ _ hfin]
  refine congrArg _ ((congrArg ULift.down h).trans ?_)
  rw [ULift.smul_down, smul_eq_mul, mul_one]

/-- **The intersection pairing counts coincidences**: `f_*[M] · g_*[N]` is `(-1) ^ q` times the sum
of the local intersection indices of `f` and `g`, when these have finitely many coincidences. -/
theorem diagonalPairing_map_intFundamentalClass (f : C(M, X)) (g : C(N, X))
    (hfin : {x : M × N | f x.1 = g x.2}.Finite) :
    oX.diagonalPairing I hn hn0 rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)) =
      (-1) ^ q *
        ∑ᶠ x, (oM.prod hM oN).intersectionIndex oX (f.comp .fst) (g.comp .snd) x :=
  oX.diagonalPairing_map_intFundamentalClass_of_homotopic I hn hn0 oM oN hM hN f g
    (a := f.comp .fst) (b := g.comp .snd) (.refl _) hfin

end FundamentalClass

end HomologicalOrientation

end TauCeti
