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
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.MooreReplacement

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
of `p` (`TauCeti.isQuasiIso_fibrationLocalSystemPullbackSndMap`), and the projection
`W ×_B E → E` is a weak homotopy equivalence
(`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`).
Brown's theorem for Brown's model of `W` therefore gives it for the push-forward of that model to
`B`, and so for every Brown model at `b`, since any two are homologous
(`exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel`, in the namespace
`TauCeti.BrownModel`).

The base need not be path connected: Brown's theorem holds for every Hurewicz fibration whose
values lie in the path component of `b`
(`exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_mem_pathComponent`, in the
namespace `TauCeti.BrownModel`). The path component `W` of `b` is path connected and has the same
Moore loops at `b` as `B` (`TauCeti.MooreLoopSpace.isWeakHomotopyEquivalence_map_subtypeVal`), so
the theorem for the corestriction of the fibration to `W` transfers along the inclusion `W → B`.

No fibration hypothesis is needed for the statement in homology. For every map `p : E → B` with
values in the path component of `b`, the inclusion `E → E'` into the Moore-path replacement, whose
endpoint map is a Hurewicz fibration with values in the same path component, is a map over `B` and
a homotopy equivalence, which induces a quasi-isomorphism of DG local systems
(`TauCeti.isQuasiIso_fibrationLocalSystemMap_incl`), and the fibration comparison is natural in it.
So the fibration comparison followed by the projection `E' → E` is a quasi-isomorphism
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent`), in
particular over a path-connected base
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`), and the
homology of `B` with coefficients in the DG local system of `p` is the homology of `E`
(`TauCeti.BrownModel.fibrationHomologyIso`). For the inclusion of the point `b`, whose Moore-path
replacement is the contractible space `P_b B` of Moore paths from `b`, this reads
`H^{-n}(C_*(Ω_b B) ⊗ K_m) ≅ H_n(P_b B; R)` in singular homology
(`TauCeti.BrownModel.moorePathFromSingularHomologyIso`).

## Main definitions

* `TauCeti.BrownModel.moorePathFromSingularHomologyIso`: `H^{-n}(C_*(Ω_b B) ⊗ K_m) ≅ H_n(P_b B; R)`
  for a Brown model of a path-connected space `B` at `b`.

## Main results

In the namespace `TauCeti.BrownModel`:

* `cubicalChainModuleLinearMap_proj_fibrationComparison_map_mapRange`: the fibration comparison is
  natural in commutative squares over a map of bases.
* `exists_coefficientDifferential_eq_and_fibrationComparison_map_add_eq`: Brown's theorem transfers
  along a map of bases.
* `exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_isHurewiczFibration`:
  Brown's theorem for every Brown model of a Hurewicz fibration over a path-connected base.
* `quasiIso_fibrationComparisonCochainMap_of_isHurewiczFibration`: the same, as a
  quasi-isomorphism.
* `exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_mem_pathComponent`: Brown's
  theorem for a Hurewicz fibration with values in the path component of the basepoint, over any
  base.
* `quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent`: for every map with values in
  the path component of the basepoint, the fibration comparison to the chains on the total space is
  a quasi-isomorphism.
* `quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`: for every map to a
  path-connected base, the fibration comparison to the chains on the total space is a
  quasi-isomorphism, so Brown's theorem in homology `TauCeti.BrownModel.fibrationHomologyIso`,
  `H^{-n}(C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m) ≅ H_n(E)`, holds over every path-connected base.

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
    (isQuasiIso_fibrationLocalSystemPullbackSndMap hp φ hb) hh
    (fun u v hu hv ↦ exists_coefficientDifferential_eq_and_brownModel_fibrationComparison_add_eq
      _ _ p' (Set.subset_univ _) hu hv) u v hu hv

/-- **Brown's theorem for a Hurewicz fibration over a path-connected base, as a
quasi-isomorphism.** For a Hurewicz fibration `p : E → B` to a path-connected space and every Brown
model `M` at `b`, the fibration comparison is a quasi-isomorphism from the twisted complex of `M`
with coefficients in the DG local system `C_*(F'_b)` of `p` to the chains on the total space `E'`
of the Moore-path replacement. -/
theorem quasiIso_fibrationComparisonCochainMap_of_isHurewiczFibration
    (M : BrownModel B b H R P ind) {p : C(E, B)} (hp : IsHurewiczFibration.{0} p) :
    QuasiIso (M.fibrationComparisonCochainMap p) :=
  (M.quasiIso_fibrationComparisonCochainMap_iff p).2 fun u w hu hw ↦
    M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_isHurewiczFibration hp
      u w hu hw

end PathConnected

/-! ### Brown's theorem over the path component of the basepoint -/

section PathComponent

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {b : B}
  {H : Type*} {R : Type} [CommRing R] {P : Type} {ind : P → ℤ}

/-- **Brown's theorem over the path component of the basepoint.** Let `p : E → B` be a Hurewicz
fibration whose values lie in the path component of `b`, over a base `B` that need not be path
connected, and `M` a Brown model at `b`. The fibration comparison of `M` is a quasi-isomorphism:
every relative cycle `(u, v)`, with `D u = 0` and `Ψ_M u = ∂ v`, is a relative boundary
`(D u', Ψ_M u' + ∂ v')`. The path component `W` of `b` has the same Moore loops at `b` as `B`
(`TauCeti.MooreLoopSpace.isWeakHomotopyEquivalence_map_subtypeVal`), and `p`, corestricted to
`W`, is a Hurewicz fibration over a path-connected base with the same fibres. -/
theorem exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_mem_pathComponent
    (M : BrownModel B b H R P ind) {p : C(E, B)} (hp : IsHurewiczFibration.{0} p)
    (hpb : ∀ e, p e ∈ pathComponent b)
    (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (v : cubicalChainModule (MooreReplacement p) H R)
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    (hv : M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R v) :
    ∃ u' v', M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
      M.fibrationComparison p u' + cubicalChainModuleDifferential (MooreReplacement p) H R v' =
        v := by
  -- Corestrict `p` to the path component `W` of `b`, a path-connected space.
  let w : pathComponent b := ⟨b, mem_pathComponent_self b⟩
  let φ := ContinuousMap.subtypeVal (pathComponent b)
  have hφ := MooreLoopSpace.isWeakHomotopyEquivalence_map_subtypeVal (x := w) subset_rfl rfl
  let p' := p.codRestrict (pathComponent b) hpb
  -- A lift along `p` of a homotopy in `W` is a lift along `p'`.
  have hp' : IsHurewiczFibration.{0} p' := isHurewiczFibration_iff.2 ⟨p'.continuous,
    fun A _ f G hG ↦ by
      obtain ⟨G', hG', hG'₀⟩ := hp.hasHomotopyLiftingProperty A f (φ.comp G)
        fun a ↦ (congrArg Subtype.val (hG a)).trans (ContinuousMap.coe_codRestrict_apply _ _ _ _)
      exact ⟨G', funext fun x ↦ Subtype.ext ((ContinuousMap.coe_codRestrict_apply _ _ _ _).trans
        (congrFun hG' x)), hG'₀⟩⟩
  have hsq : p.comp (.id E) = φ.comp p' := (ContinuousMap.subtypeVal_comp_codRestrict _ _ _).symm
  -- The fibres of `p'` and `p` over `b` are the same subspace of `E`.
  have hfib (e : E) : p' e = w ↔ p e = b := by
    rw [Subtype.ext_iff, ContinuousMap.coe_codRestrict_apply]
  have hF : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R (.id E) φ hsq rfl) :=
    isQuasiIso_fibrationLocalSystemSquareMap hp' hp _ φ hsq rfl
      ((Homeomorph.refl E).subtype hfib).toHomotopyEquiv fun _ ↦ rfl
  -- Brown's theorem for `p'` over `W` transfers to the push-forward of a Brown model of `W`, and
  -- from there to `M`.
  obtain ⟨Q, indQ, ⟨MW⟩⟩ := nonempty_brownModel H R w
  refine M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel
    (MW.map φ rfl hφ) (fun u v hu hv ↦ ?_) u v hu hv
  exact MW.exists_coefficientDifferential_eq_and_fibrationComparison_map_add_eq φ rfl hφ (.id E)
    hsq hF ContinuousMap.IsWeakHomotopyEquivalence.id
    (fun u v hu hv ↦
      MW.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_isHurewiczFibration
        hp' u v hu hv) u v hu hv

/-- **Brown's theorem over the path component of the basepoint, to the chains on `E`.** For every
map `p : E → B` whose values lie in the path component of `b`, and every Brown model `M` at `b`,
the fibration comparison followed by the projection `E' → E` is a quasi-isomorphism from the
twisted complex of `M` with coefficients in the DG local system `C_*(F'_b)` of `p` to the chains on
`E`. The base need not be path connected, and `p` need not be a fibration: the inclusion of `p`
into its Moore-path replacement, a Hurewicz fibration with values in the same path component,
induces a quasi-isomorphism of DG local systems, and the projection `E' → E` is a homotopy
equivalence. -/
theorem quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent
    (M : BrownModel B b H R P ind) (p : C(E, B)) (hpb : ∀ e, p e ∈ pathComponent b) :
    QuasiIso (M.projFibrationComparisonCochainMap p) := by
  have := M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_fibrationLocalSystemMap_incl R p b)
  have := quasiIso_normalizedCubicalChainComplex_map_proj R p
  -- The end point of a point `(e, γ)` of the replacement is joined to `p e` by `γ`.
  have hend (x : MooreReplacement p) : endpoint p x ∈ pathComponent b := by
    rw [endpoint_apply]
    exact Joined.mem_pathComponent (by rw [← source_path]; exact ⟨x.path.toPath⟩) (hpb x.point)
  have := (M.quasiIso_fibrationComparisonCochainMap_iff (endpoint p)).2 fun u w hu hw ↦
    M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_mem_pathComponent
      (isHurewiczFibration_endpoint.{0} p) hend u w hu hw
  have := quasiIso_normalizedCubicalChainComplex_map_proj R (endpoint p)
  rw [projFibrationComparisonCochainMap_eq_comp_endpoint,
    ← fibrationComparisonCochainMap_comp_extendMap]
  infer_instance

end PathComponent

section PathConnected

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [PathConnectedSpace B] {b : B}
  {H : Type*} {R : Type} [CommRing R] {P : Type} {ind : P → ℤ}

/-- **Brown's theorem over a path-connected base, to the chains on `E`.** For every map
`p : E → B` to a path-connected space and every Brown model `M` at `b`, the fibration comparison
followed by the projection `E' → E` is a quasi-isomorphism from the twisted complex of `M` with
coefficients in the DG local system `C_*(F'_b)` of `p` to the chains on `E`. No fibration
hypothesis on `p` is needed
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent`). -/
instance quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace
    (M : BrownModel B b H R P ind) (p : C(E, B)) :
    QuasiIso (M.projFibrationComparisonCochainMap p) :=
  M.quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent p fun e ↦
    PathConnectedSpace.joined b (p e)

/-- **The homology of a space with coefficients in its loop chains is that of its based paths.**
For a Brown model `M` of a path-connected space `B` at `b`, the homology in degree `-n` of the
twisted complex of `M` with coefficients in the DG local system `C_*(Ω_b B)` of the inclusion of
`b` (`TauCeti.fibrationLocalSystem`) is isomorphic to the singular homology `H_n(P_b B; R)` of the
contractible space of Moore paths from `b`. It is Brown's theorem
(`TauCeti.BrownModel.fibrationHomologyIso`), which gives the homology of a point, followed by the
cubical–simplicial comparison and the contraction of `P_b B`. -/
def moorePathFromSingularHomologyIso (M : BrownModel B b H R P ind) (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        (fibrationLocalSystem R (ContinuousMap.const Unit b) b).isDGRightModule).homology (-n) ≅
      ((singularChains R).obj (TopCat.of (MoorePathFrom B b))).homology n :=
  M.fibrationHomologyIso (ContinuousMap.const Unit b) n ≪≫
    (ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv R
      (ContractibleSpace.hequiv_unit (MoorePathFrom B b)).some.symm).toHomologyIso n ≪≫
    (singularCubicalHomologyIso R (TopCat.of (MoorePathFrom B b)) n).symm

/-- Followed by the map to a point, `TauCeti.BrownModel.moorePathFromSingularHomologyIso` is
Brown's theorem `TauCeti.BrownModel.fibrationHomologyIso` followed by the cubical–simplicial
comparison of the point. -/
theorem moorePathFromSingularHomologyIso_hom_comp_map (M : BrownModel B b H R P ind) (n : ℕ)
    (f : C(MoorePathFrom B b, Unit)) :
    (M.moorePathFromSingularHomologyIso n).hom ≫
        homologyMap ((singularChains R).map (TopCat.ofHom f)) n =
      (M.fibrationHomologyIso (ContinuousMap.const Unit b) n).hom ≫
        (singularCubicalHomologyIso R (TopCat.of Unit) n).inv := by
  -- The contraction followed by `f` is a map from the point to itself.
  have hf : TopCat.ofHom (ContractibleSpace.hequiv_unit (MoorePathFrom B b)).some.symm.toFun ≫
      TopCat.ofHom f = 𝟙 (TopCat.of Unit) :=
    TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  rw [moorePathFromSingularHomologyIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    singularCubicalHomologyIso_inv, singularCubicalHomologyIso_inv, HomotopyEquiv.toHomologyIso_hom,
    ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv_hom]
  simp only [Category.assoc, ← homologyMap_comp, ← NatTrans.naturality,
    ← CategoryTheory.Functor.map_comp_assoc, hf, CategoryTheory.Functor.map_id, Category.id_comp]

end PathConnected

end BrownModel

end TauCeti
