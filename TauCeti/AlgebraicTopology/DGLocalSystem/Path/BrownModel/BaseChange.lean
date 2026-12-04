/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.BaseChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomotopyEquiv
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Independence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Map
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Brown's theorem over a path-connected base

Let `p : E → B` be a continuous map, `b` a point of `B` and `M` a Brown model at `b`
(`TauCeti.BrownModel`). Brown's theorem says that the fibration comparison
(`TauCeti.BrownModel.fibrationComparison`)

`Ψ_M : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,

from the twisted complex of `M` with coefficients in the DG local system of `p` to the chains on
the total space of the Moore-path replacement of `p`, is a quasi-isomorphism. It is known when `B`
has a CW subcomplex containing the path component of `b`
(`TauCeti.BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq`). This file
proves it for every Hurewicz fibration over a path-connected base, such as a closed connected
manifold, with no CW structure on the base (in the namespace `TauCeti.BrownModel`,
`exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_isHurewiczFibration`).

The proof transfers Brown's theorem along a map of bases. Let `φ : W → B` be a map whose Moore loop
map is a weak homotopy equivalence, and `p ∘ h = φ ∘ p'` a commutative square from `p' : E' → W` to
`p`. A Brown model `M` at `w` pushes forward to a Brown model `φ_* M` at `φ w`, on the same
generators (`TauCeti.BrownModel.map`).

* Pushing coefficients forward along the map of fibres `F'_{p'} → F'_p` of the square commutes with
  the twisted differentials of `M` and `φ_* M`
  (`TauCeti.BrownModel.coefficientDifferential_map_mapRange_squareMap`). When the morphism
  `C_*(F'_{p'}) → φ^* C_*(F'_p)` of DG local systems induced by the square
  (`TauCeti.fibrationLocalSystemSquareMap`) is a quasi-isomorphism, so is this push-forward,
  because the free module of a Brown model is K-flat
  (`TauCeti.BrownModel.exists_coefficientDifferential_eq_and_mapRange_squareMap_add_eq`).
* Followed by the projections to `E` and `E'`, the fibration comparisons of `φ_* M` and of `M`
  form a commutative square with these push-forwards and with `h`
  (`TauCeti.BrownModel.cubicalChainModuleLinearMap_proj_fibrationComparison_map_mapRange`).

So if `h` is a weak homotopy equivalence and Brown's theorem holds for `M` and `p'`, it holds for
`φ_* M` and `p`, by two out of three
(`TauCeti.BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_map_add_eq`).

For a Hurewicz fibration `p` over a path-connected space `B`, take for `φ` the CW approximation
`W → B` (`TauCeti.cwApproximationMap`), a weak homotopy equivalence from a CW complex, and for `p'`
the base change of `p` along `φ`. Its DG local system is quasi-isomorphic to the pullback of that
of `p` (`TauCeti.isQuasiIso_fibrationLocalSystemSquareMap_pullbackSnd`), and the projection
`W ×_B E → E` is a weak homotopy equivalence
(`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`).
Brown's theorem for Brown's model of `W` therefore gives it for the push-forward of that model to
`B`, and so for every Brown model at `b`, since any two are homologous
(`exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel`, in the namespace
`TauCeti.BrownModel`).

No fibration hypothesis is needed for the statement in homology. For every map `p : E → B` to a
path-connected space, the inclusion `E → E'` into the Moore-path replacement, whose endpoint map is
a Hurewicz fibration, is a homotopy equivalence over `B` that induces a quasi-isomorphism of DG
local systems (`TauCeti.isQuasiIso_fibrationLocalSystemMap_incl`), and the fibration comparison is
natural in it. So the fibration comparison followed by the projection `E' → E` is a
quasi-isomorphism
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`), and the
homology of `B` with coefficients in the DG local system of `p` is the homology of `E`
(`TauCeti.BrownModel.fibrationHomologyIsoOfPathConnectedSpace`).

## Main results

In the namespace `TauCeti.BrownModel`:

* `cubicalChainModuleLinearMap_proj_fibrationComparison_map_mapRange`: the fibration comparison is
  natural in commutative squares over a map of bases.
* `exists_coefficientDifferential_eq_and_fibrationComparison_map_add_eq`: Brown's theorem transfers
  along a map of bases.
* `exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_isHurewiczFibration`:
  Brown's theorem for every Brown model of a Hurewicz fibration over a path-connected base.
* `quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`: for every map to a
  path-connected base, the fibration comparison to the chains on the total space is a
  quasi-isomorphism.
* `fibrationHomologyIsoOfPathConnectedSpace`: Brown's theorem in homology over a path-connected
  base, `H^{-n}(C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m) ≅ H_n(E)`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 4.13 (CW approximation).
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory HomologicalComplex MooreReplacement

namespace BrownModel

section BaseChange

universe u

variable {W B E' E : Type u} [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace E] {w : W} {b : B} {H : Type*} {R : Type u} [CommRing R] {P : Type*}
  {ind : P → ℤ}

/-- **Naturality of the fibration comparison in maps of bases.** Let `p ∘ h = φ ∘ p'` be a
commutative square from `p' : E' → W` to `p : E → B`, with `φ w = b`. Followed by the projection of
the Moore-path replacement to `E`, the comparison of the push-forward `φ_* M` for `p`, on the
coefficients pushed forward along the map of fibres of the square, is the push-forward along `h`
of the comparison of `M` for `p'` followed by the projection to `E'`. -/
theorem cubicalChainModuleLinearMap_proj_fibrationComparison_map_mapRange
    (M : BrownModel W w H R P ind) (φ : C(W, B)) (hb : φ w = b)
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    {p' : C(E', W)} {p : C(E, B)} (h : C(E', E)) (hsq : p.comp h = φ.comp p')
    (u : P →₀ cubicalChainModule (Fiber p' w) (MooreLoopSpace W w) R) :
    cubicalChainModuleLinearMap (G' := H) R (proj p)
        ((M.map φ hb hφ).fibrationComparison p (Finsupp.mapRange.linearMap
          (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u)) =
      cubicalChainModuleLinearMap R h
        (cubicalChainModuleLinearMap (G' := H) R (proj p') (M.fibrationComparison p' u)) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | single x σ =>
    -- Compare on the direct sums of chains, where the grading types of the modules play no role.
    apply (cubicalChainModuleEquiv E H R).injective
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, fibrationComparison_single,
      fibrationComparison_single, map_comparison]
    simp only [cubicalChainModuleEquiv_linearMap, cubicalChainModuleEquiv_cubicalChainPairing]
    rw [cubicalChainSumMap_cubicalChainSumPairing, ← LinearMap.comp_apply (cubicalChainSumMap R h),
      ← cubicalChainSumMap_comp, cubicalChainSumMap_cubicalChainSumPairing_of_comp
        (f' := (proj p).comp (Fiber.appendFromMap p b)) (h := Fiber.squareMap h φ hsq hb)
        (h' := MoorePathFrom.map φ hb) (fun _ _ ↦ by simp)]

/-- The morphism of DG local systems induced by a square, read as a morphism into the unbundled
restriction of scalars of the DG local system of `p`. -/
private def squareMapRestrict (φ : C(W, B)) (hb : φ w = b) {p' : C(E', W)} {p : C(E, B)}
    (h : C(E', E)) (hsq : p.comp h = φ.comp p') :
    DGRightModuleHom (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R)
      ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).restrictScalars
        (loopChainMap R φ hb)) :=
  fibrationLocalSystemSquareMap R h φ hsq hb ≫
    (DGRightModuleCat.restrictScalarsObjIso (loopChainMap R φ hb) (fibrationLocalSystem R p b)).hom

/-- On underlying elements, `squareMapRestrict` is the push-forward along the map of fibres. -/
private theorem val_squareMapRestrict_apply (φ : C(W, B)) (hb : φ w = b) {p' : C(E', W)}
    {p : C(E, B)} (h : C(E', E)) (hsq : p.comp h = φ.comp p')
    (x : cubicalChainModule (Fiber p' w) (MooreLoopSpace W w) R) :
    (squareMapRestrict (R := R) φ hb h hsq x).val =
      cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb) x := by
  unfold squareMapRestrict
  rw [DGRightModuleCat.comp_apply, DGRightModuleCat.restrictScalarsObjIso_hom_apply]
  exact restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply R h φ hsq hb x

/-- Under the identification of `P →₀ φ^* C_*(F'_p)` with `P →₀ C_*(F'_p)`, the coefficientwise
image under `squareMapRestrict` is the push-forward along the map of fibres. -/
private theorem mapRange_linearEquiv_mapRange_squareMapRestrict (φ : C(W, B)) (hb : φ w = b)
    {p' : C(E', W)} {p : C(E, B)} (h : C(E', E)) (hsq : p.comp h = φ.comp p')
    (u : P →₀ cubicalChainModule (Fiber p' w) (MooreLoopSpace W w) R) :
    Finsupp.mapRange.linearEquiv (DGRightModule.RestrictScalars.linearEquiv (loopChainMap R φ hb)
        (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R))
      (Finsupp.mapRange.linearMap
        ((squareMapRestrict (R := R) φ hb h hsq).toLinearMap.restrictScalars R) u) =
      Finsupp.mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u :=
  Finsupp.ext fun x ↦ by
    simp only [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
      Finsupp.mapRange.linearMap_apply, DGRightModule.RestrictScalars.linearEquiv_apply,
      LinearMap.restrictScalars_apply]
    exact val_squareMapRestrict_apply φ hb h hsq (u x)

/-- The coefficientwise push-forward along the map of fibres of a square commutes with the twisted
differentials of a Brown model and of its push-forward. -/
theorem coefficientDifferential_map_mapRange_squareMap (M : BrownModel W w H R P ind)
    (φ : C(W, B)) (hb : φ w = b)
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    {p' : C(E', W)} {p : C(E, B)} (h : C(E', E)) (hsq : p.comp h = φ.comp p')
    (u : P →₀ cubicalChainModule (Fiber p' w) (MooreLoopSpace W w) R) :
    (M.map φ hb hφ).cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (Finsupp.mapRange.linearMap
          (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u) =
      Finsupp.mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb))
        (M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) u) := by
  rw [← mapRange_linearEquiv_mapRange_squareMapRestrict,
    ← mapRange_linearEquiv_mapRange_squareMapRestrict,
    ← M.cocycle.coefficientDifferential_mapRange, map_cocycle,
    RowFiniteTwistingCocycle.mapRange_linearEquiv_coefficientDifferential_restrictScalars]

/-- **The coefficientwise push-forward along the map of fibres is a quasi-isomorphism**, on
elements, when the morphism of DG local systems induced by the square is one: the free module of
a Brown model is K-flat. -/
theorem exists_coefficientDifferential_eq_and_mapRange_squareMap_add_eq
    (M : BrownModel W w H R P ind) (φ : C(W, B)) (hb : φ w = b)
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    {p' : C(E', W)} {p : C(E, B)} (h : C(E', E)) (hsq : p.comp h = φ.comp p')
    (hF : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h φ hsq hb))
    (u : P →₀ cubicalChainModule (Fiber p' w) (MooreLoopSpace W w) R)
    (v : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) u = 0)
    (huv : Finsupp.mapRange.linearMap
        (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u =
      (M.map φ hb hφ).cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) v) :
    ∃ u' v', M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) u' = u ∧
      Finsupp.mapRange.linearMap
          (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u' +
        (M.map φ hb hφ).cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) v' = v := by
  set e := Finsupp.mapRange.linearEquiv (α := P)
    (DGRightModule.RestrictScalars.linearEquiv (loopChainMap R φ hb)
      (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R))
  -- Read the twisted complex of `φ_* M` with coefficients in `C_*(F'_p)` as that of `M` with
  -- coefficients in `φ^* C_*(F'_p)`, where the K-flatness of `M` applies.
  have hD (k : P →₀ DGRightModule.RestrictScalars (loopChainMap R φ hb)
      (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)) :
      e (M.cocycle.coefficientDifferential
          ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).restrictScalars
            (loopChainMap R φ hb)) k) =
        (M.map φ hb hφ).cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) (e k) := by
    rw [map_cocycle]
    exact M.cocycle.mapRange_linearEquiv_coefficientDifferential_restrictScalars _ _ k
  have hq : (squareMapRestrict (R := R) φ hb h hsq).IsQuasiIso := by
    unfold squareMapRestrict
    exact hF.comp (DGRightModuleCat.isQuasiIso_of_isIso _)
  obtain ⟨u', v', hu', huv'⟩ := M.cocycle.exists_coefficientDifferential_eq_of_forall_exists
    (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R)
    ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).restrictScalars
      (loopChainMap R φ hb))
    M.wellFounded (squareMapRestrict φ hb h hsq)
    ((DGRightModuleHom.isQuasiIso_iff_forall_exists _).1 hq) (g := u) (k := e.symm v) hu
    (e.injective (by
      rw [mapRange_linearEquiv_mapRange_squareMapRestrict, hD, LinearEquiv.apply_symm_apply, huv]))
  refine ⟨u', e v', hu', ?_⟩
  rw [← hD, ← mapRange_linearEquiv_mapRange_squareMapRestrict, ← map_add, huv',
    LinearEquiv.apply_symm_apply]

/-- **Brown's theorem along a map of bases.** Let `φ : W → B` be a map whose Moore loop map
`Ω_w W → Ω_b B` is a weak homotopy equivalence, `M` a Brown model at `w` and
`p ∘ h = φ ∘ p'` a commutative square from `p' : E' → W` to `p : E → B`. Suppose that the square
induces a quasi-isomorphism `C_*(F'_{p'}) → φ^* C_*(F'_p)` of DG local systems and that
`h : E' → E` is a weak homotopy equivalence. If the fibration comparison of `M` for `p'` is a
quasi-isomorphism, then so is the fibration comparison of the push-forward `φ_* M` of `M` for `p`:
every relative cycle `(u, v)`, with `D u = 0` and `Ψ u = ∂ v`, is a relative boundary
`(D u', Ψ u' + ∂ v')`. -/
theorem exists_coefficientDifferential_eq_and_fibrationComparison_map_add_eq
    (M : BrownModel W w H R P ind) (φ : C(W, B)) (hb : φ w = b)
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    {p' : C(E', W)} {p : C(E, B)} (h : C(E', E)) (hsq : p.comp h = φ.comp p')
    (hF : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h φ hsq hb))
    (hh : h.IsWeakHomotopyEquivalence)
    (hM : ∀ u v, M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) u = 0 →
      M.fibrationComparison p' u = cubicalChainModuleDifferential (MooreReplacement p') H R v →
      ∃ u' v', M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) u' = u ∧
        M.fibrationComparison p' u' +
          cubicalChainModuleDifferential (MooreReplacement p') H R v' = v)
    (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (v : cubicalChainModule (MooreReplacement p) H R)
    (hu : (M.map φ hb hφ).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    (hv : (M.map φ hb hφ).fibrationComparison p u =
      cubicalChainModuleDifferential (MooreReplacement p) H R v) :
    ∃ u' v', (M.map φ hb hφ).cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
      (M.map φ hb hφ).fibrationComparison p u' +
        cubicalChainModuleDifferential (MooreReplacement p) H R v' = v := by
  have hp' := isWeakHomotopyEquivalence_proj p'
  have hp := isWeakHomotopyEquivalence_proj p
  -- Over `W`: the comparison of `M`, followed by the projection to `E'` and by `h`.
  have h₁ := exists_differential_eq_and_comp_add_eq
    (M.fibrationComparison_coefficientDifferential p')
    (fun x ↦ (cubicalChainModuleDifferential_linearMap (G' := H) (proj p') x).symm) hM
    (fun _ _ hx hy ↦ hp'.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq hx hy)
  have h₂ := exists_differential_eq_and_comp_add_eq
    (g := cubicalChainModuleLinearMap (G' := H) R (proj p') ∘ₗ M.fibrationComparison p')
    (f := cubicalChainModuleLinearMap (G' := H) R h)
    (M.proj_comp_fibrationComparison_coefficientDifferential p')
    (fun x ↦ (cubicalChainModuleDifferential_linearMap h x).symm) h₁
    (fun _ _ hx hy ↦ hh.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq hx hy)
  -- By naturality, this is the comparison of `φ_* M` after the push-forward of coefficients.
  have h₃ : ∀ u v, M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) u = 0 →
      cubicalChainModuleLinearMap (G' := H) R (proj p) ((M.map φ hb hφ).fibrationComparison p
          (Finsupp.mapRange.linearMap
            (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u)) =
        cubicalChainModuleDifferential E H R v →
      ∃ u' v', M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p' w) (MooreLoopSpace W w) R) u' = u ∧
        cubicalChainModuleLinearMap (G' := H) R (proj p) ((M.map φ hb hφ).fibrationComparison p
            (Finsupp.mapRange.linearMap
              (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u')) +
          cubicalChainModuleDifferential E H R v' = v := by
    intro u v hu hv
    simp only [cubicalChainModuleLinearMap_proj_fibrationComparison_map_mapRange] at hv ⊢
    exact h₂ u v hu hv
  -- The push-forward of coefficients is a quasi-isomorphism, so the comparison of `φ_* M`
  -- followed by the projection to `E` is one, and so is the comparison itself.
  have h₄ := exists_differential_eq_and_add_eq_of_comp
    (g := Finsupp.mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)))
    (f := cubicalChainModuleLinearMap (G' := H) R (proj p) ∘ₗ
      (M.map φ hb hφ).fibrationComparison p)
    (fun x ↦ (M.coefficientDifferential_map_mapRange_squareMap φ hb hφ h hsq x).symm)
    ((M.map φ hb hφ).proj_comp_fibrationComparison_coefficientDifferential p)
    (M.exists_coefficientDifferential_eq_and_mapRange_squareMap_add_eq φ hb hφ h hsq hF) h₃
  exact exists_differential_eq_and_add_eq_of_comp_right
    ((M.map φ hb hφ).fibrationComparison_coefficientDifferential p)
    (fun x ↦ (cubicalChainModuleDifferential_linearMap (G' := H) (proj p) x).symm)
    (fun _ _ hx hy ↦ hp.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq hx hy) h₄ u v
    hu hv

end BaseChange

/-! ### Brown's theorem over a path-connected base -/

section PathConnected

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [PathConnectedSpace B] {b : B}
  {H : Type*} {R : Type} [CommRing R] {P : Type} {ind : P → ℤ}

/-- **Brown's theorem over a path-connected base.** Let `p : E → B` be a Hurewicz fibration over a
path-connected space `B`, for instance a closed connected manifold, and `M` a Brown model at `b`.
The fibration comparison of `M` is a quasi-isomorphism: every relative cycle `(u, v)`, with
`D u = 0` and `Ψ_M u = ∂ v`, is a relative boundary `(D u', Ψ_M u' + ∂ v')`. So the twisted complex
of `M` with coefficients in the DG local system `C_*(F'_b)` of `p` computes the homology of the
total space `E'` of the Moore-path replacement of `p`, which is homotopy equivalent to `E`. -/
theorem exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_isHurewiczFibration
    (M : BrownModel B b H R P ind) {p : C(E, B)} (hp : IsHurewiczFibration.{0} p)
    (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (v : cubicalChainModule (MooreReplacement p) H R)
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    (hv : M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R v) :
    ∃ u' v', M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
      M.fibrationComparison p u' + cubicalChainModuleDifferential (MooreReplacement p) H R v' =
        v := by
  -- Pull `p` back to the CW approximation `φ : W → B`, a weak homotopy equivalence from a CW
  -- complex, where Brown's theorem holds for Brown's model of `W`.
  set X := TopCat.of B
  let φ : C(cwApproximation X b, B) := (cwApproximationMap X b).hom
  let := (cwApproximationCWComplex X b).toCWComplex
  have hφ := isWeakHomotopyEquivalence_cwApproximationMap X b
  have hb : φ (cwApproximationBasepoint X b) = b :=
    cwApproximationMap_cwApproximationBasepoint X b
  let MW := brownModel H R
    (fun n j ↦ (nonempty_moorePathBetween_iff.2 (PathConnectedSpace.joined _ _)).some)
    (Set.subset_univ (pathComponent (cwApproximationBasepoint X b)))
  -- The base change of `p` along `φ` and its projection to `E`.
  let p' := (TopCat.pullbackFst (TopCat.ofHom φ) (TopCat.ofHom p)).hom
  let h := (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom p)).hom
  have hsq : p.comp h = φ.comp p' :=
    TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom φ) (TopCat.ofHom p)
  have hh : h.IsWeakHomotopyEquivalence := TopCat.isWeakHomotopyEquivalence_pullbackSnd
    (IsHurewiczFibration.mem_serreFibrations (p := TopCat.ofHom p) hp) hφ
  -- Push Brown's model of `W` forward to `B`, and compare it with `M`.
  refine M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel
    (MW.map φ hb (hφ.mooreLoopSpaceMap hb)) (fun u v hu hv ↦ ?_) u v hu hv
  exact MW.exists_coefficientDifferential_eq_and_fibrationComparison_map_add_eq φ hb _ h hsq
    (isQuasiIso_fibrationLocalSystemSquareMap_pullbackSnd hp φ hb) hh
    (fun u v hu hv ↦ exists_coefficientDifferential_eq_and_brownModel_fibrationComparison_add_eq
      _ _ p' (Set.subset_univ _) hu hv) u v hu hv

/-- Brown's theorem over a path-connected base for a Hurewicz fibration, as a quasi-isomorphism. -/
private theorem quasiIso_fibrationComparisonCochainMap_of_isHurewiczFibration
    (M : BrownModel B b H R P ind) {p : C(E, B)} (hp : IsHurewiczFibration.{0} p) :
    QuasiIso (M.fibrationComparisonCochainMap p) :=
  (M.quasiIso_fibrationComparisonCochainMap_iff p).2 fun u w hu hw ↦
    M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_isHurewiczFibration hp
      u w hu hw

omit [PathConnectedSpace B] in
variable (R) in
/-- The projection `E' → E` from the Moore-path replacement, a homotopy equivalence, induces a
quasi-isomorphism of normalized cubical chains. -/
private theorem quasiIso_normalizedCubicalChainComplex_map_proj (p : C(E, B)) :
    QuasiIso ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj p))) := by
  have hproj : (homotopyEquiv p).symm.toFun = proj p :=
    ContinuousMap.ext fun x ↦ congrFun (coe_homotopyEquiv_symm p) x
  rw [← hproj]
  exact (homotopyEquiv p).symm.quasiIso_normalizedCubicalChainComplex_map

omit [PathConnectedSpace B] in
/-- **The fibration comparison of a map through that of its Moore-path replacement.** For every map
`p : E → B` and Brown model `M`, the fibration comparison of `p` to the chains on `E` is the map of
twisted complexes induced by the inclusion `E → E'` into the Moore-path replacement, followed by the
fibration comparison of the endpoint map `p' : E' → B` and the projection `E' → E`. -/
theorem projFibrationComparisonCochainMap_eq_comp_endpoint (M : BrownModel B b H R P ind)
    (p : C(E, B)) :
    M.projFibrationComparisonCochainMap p =
      M.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemMap R (b := b) (incl p) (endpoint_comp_incl p)) ≫
        M.projFibrationComparisonCochainMap (endpoint p) ≫
          extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj p)))
            ComplexShape.embeddingDownNat := by
  rw [← Category.assoc, M.coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap
    (incl p) (endpoint_comp_incl p), Category.assoc, ← extendMap_comp,
    ← CategoryTheory.Functor.map_comp, ← TopCat.ofHom_comp, proj_comp_incl, TopCat.ofHom_id,
    CategoryTheory.Functor.map_id, extendMap_id, Category.comp_id]

/-- **Brown's theorem over a path-connected base, to the chains on `E`.** For every map
`p : E → B` to a path-connected space and every Brown model `M` at `b`, the fibration comparison
followed by the projection `E' → E` is a quasi-isomorphism from the twisted complex of `M` with
coefficients in the DG local system `C_*(F'_b)` of `p` to the chains on `E`. No fibration
hypothesis on `p` is needed: the inclusion of `p` into its Moore-path replacement `p'`, a Hurewicz
fibration, induces a quasi-isomorphism of DG local systems, and the projection `E' → E` is a
homotopy equivalence. -/
theorem quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace
    (M : BrownModel B b H R P ind) (p : C(E, B)) :
    QuasiIso (M.projFibrationComparisonCochainMap p) := by
  have := M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_fibrationLocalSystemMap_incl R p b)
  have := quasiIso_normalizedCubicalChainComplex_map_proj R p
  -- Brown's theorem holds for the Hurewicz fibration `p'`, whose projection is again a homotopy
  -- equivalence.
  have := M.quasiIso_fibrationComparisonCochainMap_of_isHurewiczFibration
    (isHurewiczFibration_endpoint.{0} p)
  have := quasiIso_normalizedCubicalChainComplex_map_proj R (endpoint p)
  rw [projFibrationComparisonCochainMap_eq_comp_endpoint,
    ← fibrationComparisonCochainMap_comp_extendMap]
  infer_instance

/-- **Brown's theorem in homology over a path-connected base.** For every map `p : E → B` to a
path-connected space, such as a closed connected manifold, and every Brown model `M` at `b`, the
homology in degree `-n` of the twisted complex of `M` with coefficients in the DG local system
`C_*(F'_b)` of `p` is isomorphic to the cubical singular homology `H_n(E)` of `E`, through the
fibration comparison followed by the projection `E' → E`. This is
`TauCeti.BrownModel.fibrationHomologyIso` with no CW structure on the base. -/
def fibrationHomologyIsoOfPathConnectedSpace (M : BrownModel B b H R P ind) (p : C(E, B))
    (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology n :=
  haveI := M.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace p
  isoOfQuasiIsoAt (M.projFibrationComparisonCochainMap p) (-n) ≪≫
    ((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
      ComplexShape.embeddingDownNat rfl

/-- The isomorphism `TauCeti.BrownModel.fibrationHomologyIsoOfPathConnectedSpace` is induced by the
fibration comparison to the chains on `E`, followed by the identification of the homology of the
reindexed chain complex. -/
@[simp]
theorem fibrationHomologyIsoOfPathConnectedSpace_hom (M : BrownModel B b H R P ind) (p : C(E, B))
    (n : ℕ) :
    (M.fibrationHomologyIsoOfPathConnectedSpace p n).hom =
      homologyMap (M.projFibrationComparisonCochainMap p) (-n) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom :=
  (rfl)

end PathConnected

end BrownModel

end TauCeti
