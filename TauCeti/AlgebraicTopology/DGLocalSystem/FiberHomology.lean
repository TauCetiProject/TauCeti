/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Fibration
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Cohomology
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.ReplacementFiber
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Sphere2
public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# The cohomology of the DG local system of a Hurewicz fibration

For a map `p : E → B` and a point `b ∈ B`, the DG local system of `p` at `b`
(`TauCeti.fibrationLocalSystem`) is the DG module `C_*(F')` of normalized cubical chains of the
fibre `F'` over `b` of the Moore-path replacement of `p`. Its cohomology in degree `-n` is the
cubical homology `H_n^□(F')` (`TauCeti.cubicalChainModuleCohomologyEquiv`). When `p` is a Hurewicz
fibration, the inclusion `f ↦ (f, const)` of the fibre `p⁻¹(b)` into `F'` is a homotopy
equivalence (`TauCeti.MooreReplacement.fiberHomotopyEquivFiber`), so this is the cubical homology
of the fibre of `p` itself (`TauCeti.fibrationLocalSystemCohomologyEquiv`):

`H_n^□(p⁻¹(b); R) ≃ H^{-n}(C_*(F'))`,

induced by the inclusion of the fibre (`TauCeti.fibrationLocalSystemCohomologyEquiv_apply`). In the
fibration theorem of Barraud, Damian, Humilière and Oancea these are the coefficients `H_q(𝓕)` of
the second page of the index spectral sequence of the DG Morse complex with coefficients in
`𝓕 = C_*(F')`, which is compared with the second page `H_p(B; H_q(F))` of the Serre spectral
sequence.

In particular the DG local system has no cohomology in the degrees in which the fibre has no
homology (`TauCeti.fibrationLocalSystem_cohomologyGrading_eq_bot_of_isZero`). For the Hopf
fibration `S²ⁿ⁺¹ → CPⁿ`, whose `F'` is homotopy equivalent to a circle
(`TauCeti.ComplexProjectiveSpace.hopfReplacementFiberHomotopyEquiv`), it has no cohomology in the
degrees `-k`, `k ≥ 2`
(`TauCeti.ComplexProjectiveSpace.fibrationLocalSystem_hopfHom_cohomologyGrading_eq_bot`). The same
holds for the Hopf map `S³ → S²`, a Hurewicz fibration whose fibres are circles
(`TauCeti.fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot`); this is the vanishing of
`H_q(𝓕)` for `q ≥ 2` used in the Wang sequence of the twisted complex of `S²` with coefficients in
the DG local system of the Hopf fibration `S³ → S²`.

## Main definitions

* `TauCeti.fibrationLocalSystemCohomologyEquiv R hp b n`: for a Hurewicz fibration `p`, the
  identification `H_n^□(p⁻¹(b); R) ≃ H^{-n}(C_*(F'))`.

## Main results

* `TauCeti.quasiIso_normalizedCubicalChainComplex_map_fiberIncl`: for a Hurewicz fibration, the
  inclusion of the fibre of `p` into `F'` induces a quasi-isomorphism of normalized cubical chains.
* `TauCeti.fibrationLocalSystemCohomologyEquiv_apply`: it is the map induced by the inclusion of the
  fibre of `p` into `F'`.
* `TauCeti.fibrationLocalSystem_cohomologyGrading_eq_bot_of_isZero`: the DG local system of a
  Hurewicz fibration has no cohomology in degree `-n` when the fibre has no homology in degree `n`.
* `TauCeti.ComplexProjectiveSpace.fibrationLocalSystem_hopfHom_cohomologyGrading_eq_bot`: the DG
  local system of the Hopf fibration has no cohomology in the degrees `-k`, `k ≥ 2`.
* `TauCeti.isZero_normalizedCubicalChainComplex_homology_hopfSphere2Fiber`,
  `TauCeti.fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot`: the fibres of the Hopf map
  `S³ → S²` have no homology in degrees `k ≥ 2`, so its DG local system has no cohomology in the
  degrees `-k`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and Theorem 7.2.1.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.2, Example 4.45 (the Hopf
  fibration).
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

section Fibration

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (R : Type u) [CommRing R]
  {p : C(E, B)}

/-- For a Hurewicz fibration `p`, the inclusion `f ↦ (f, const)` of the fibre `p⁻¹(b)` into the
fibre `F'` of the Moore-path replacement induces a quasi-isomorphism of normalized cubical chains:
it is the homotopy equivalence `TauCeti.MooreReplacement.fiberHomotopyEquivFiber`. -/
theorem quasiIso_normalizedCubicalChainComplex_map_fiberIncl (hp : IsHurewiczFibration.{u} p)
    (b : B) :
    QuasiIso ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom (MooreLiftingFunction.fiberIncl p b))) := by
  rw [← ContinuousMap.ext (MooreReplacement.fiberHomotopyEquivFiber_apply hp b)]
  exact ContinuousMap.HomotopyEquiv.quasiIso_normalizedCubicalChainComplex_map
    (MooreReplacement.fiberHomotopyEquivFiber hp b)

/-- **The cohomology of the DG local system of a Hurewicz fibration is the homology of its
fibre**: for a Hurewicz fibration `p : E → B` and `b ∈ B`, the piece of degree `-n` of the
cohomology of the DG local system `C_*(F')` of `p` at `b` is the normalized cubical homology
`H_n^□(p⁻¹(b); R)` of the fibre. It is induced by the homotopy equivalence `f ↦ (f, const)` from
the fibre of `p` to the fibre `F'` of the Moore-path replacement
(`TauCeti.fibrationLocalSystemCohomologyEquiv_apply`). -/
def fibrationLocalSystemCohomologyEquiv (hp : IsHurewiczFibration.{u} p) (b : B) (n : ℕ) :
    ((normalizedCubicalChainComplex R).obj (TopCat.of {e // p e = b})).homology n ≃ₗ[R]
      (fibrationLocalSystem R p b).isDGRightModule.cohomologyGrading (-(n : ℤ)) :=
  haveI := quasiIso_normalizedCubicalChainComplex_map_fiberIncl R hp b
  (asIso (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom (MooreLiftingFunction.fiberIncl p b))) n)).toLinearEquiv ≪≫ₗ
    cubicalChainModuleCohomologyEquiv (MooreReplacement.Fiber p b) (MooreLoopSpace B b) R n

/-- The identification `TauCeti.fibrationLocalSystemCohomologyEquiv` is the map induced on cubical
homology by the inclusion `f ↦ (f, const)` of the fibre `p⁻¹(b)` into the fibre `F'` of the
Moore-path replacement, followed by the identification of `H_n^□(F')` with the cohomology of the DG
module `C_*(F')`. So the class of a cycle `c` of the fibre goes to the class of the image of `c` in
`C_*(F')` (`TauCeti.cubicalChainModuleCohomologyEquiv_homologyπ`). -/
@[simp]
theorem fibrationLocalSystemCohomologyEquiv_apply (hp : IsHurewiczFibration.{u} p) (b : B) {n : ℕ}
    (x : ((normalizedCubicalChainComplex R).obj (TopCat.of {e // p e = b})).homology n) :
    fibrationLocalSystemCohomologyEquiv R hp b n x =
      cubicalChainModuleCohomologyEquiv (MooreReplacement.Fiber p b) (MooreLoopSpace B b) R n
        (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (MooreLiftingFunction.fiberIncl p b))) n x) := by
  rw [fibrationLocalSystemCohomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    asIso_hom]

/-- **The DG local system of a Hurewicz fibration has no cohomology where the fibre has no
homology**: if the normalized cubical homology `H_n^□(p⁻¹(b); R)` of the fibre vanishes, so does
the piece of degree `-n` of the cohomology of the DG local system `C_*(F')` of `p` at `b`. -/
theorem fibrationLocalSystem_cohomologyGrading_eq_bot_of_isZero (hp : IsHurewiczFibration.{u} p)
    (b : B) {n : ℕ}
    (h : Limits.IsZero
      (((normalizedCubicalChainComplex R).obj (TopCat.of {e // p e = b})).homology n)) :
    (fibrationLocalSystem R p b).isDGRightModule.cohomologyGrading (-(n : ℤ)) = ⊥ :=
  have := ModuleCat.isZero_iff_subsingleton.1 h
  have := (fibrationLocalSystemCohomologyEquiv R hp b n).toEquiv.symm.subsingleton
  Submodule.eq_bot_of_subsingleton
    (p := (fibrationLocalSystem R p b).isDGRightModule.cohomologyGrading (-(n : ℤ)))

end Fibration

/-- A space homotopy equivalent to the circle has no normalized cubical homology in degrees
`k ≥ 2`. -/
private theorem isZero_normalizedCubicalChainComplex_homology_of_homotopyEquiv_circle
    (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv Circle Y) {k : ℕ} (hk : 2 ≤ k) :
    Limits.IsZero (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homology k) :=
  ((isZero_singularHomology_circle_of_two_le (ModuleCat.of R R) hk).of_iso
    (singularCubicalHomologyIso R (TopCat.of Circle) k).symm).of_iso
    ((ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv R e).toHomologyIso
      k).symm

namespace ComplexProjectiveSpace

variable (R : Type) [CommRing R] (n : ℕ)

/-- The fibre `F'` of the Moore-path replacement of the Hopf fibration `S²ⁿ⁺¹ → CPⁿ` has no
normalized cubical homology in degrees `k ≥ 2`: it is homotopy equivalent to a circle
(`TauCeti.ComplexProjectiveSpace.hopfReplacementFiberHomotopyEquiv`). -/
theorem isZero_normalizedCubicalChainComplex_homology_hopfReplacementFiber
    (b : ComplexProjectiveSpace n) {k : ℕ} (hk : 2 ≤ k) :
    Limits.IsZero (((normalizedCubicalChainComplex R).obj
      (TopCat.of (MooreReplacement.Fiber (hopfHom n).hom b))).homology k) := by
  obtain ⟨v, rfl⟩ := mk_surjective n b
  exact isZero_normalizedCubicalChainComplex_homology_of_homotopyEquiv_circle R
    (Circle.homeomorphSphere.toHomotopyEquiv.trans (hopfReplacementFiberHomotopyEquiv v)) hk

/-- **The DG local system of the Hopf fibration has no cohomology in degrees `-k`, `k ≥ 2`**: at
every point `b` of `CPⁿ`, the cohomology of the DG local system `C_*(F')` of the Hopf fibration
`S²ⁿ⁺¹ → CPⁿ` vanishes in the degrees `-k`, `k ≥ 2`, since `F'` is homotopy equivalent to a
circle. -/
theorem fibrationLocalSystem_hopfHom_cohomologyGrading_eq_bot (b : ComplexProjectiveSpace n)
    {k : ℕ} (hk : 2 ≤ k) :
    (fibrationLocalSystem R (hopfHom n).hom b).isDGRightModule.cohomologyGrading (-(k : ℤ)) = ⊥ :=
  cubicalChainModule_cohomologyGrading_eq_bot_of_isZero _ _ R
    (isZero_normalizedCubicalChainComplex_homology_hopfReplacementFiber R n b hk)

end ComplexProjectiveSpace

/-- The fibres of the Hopf map `S³ → S²` have no normalized cubical homology in degrees `k ≥ 2`:
they are circles (`TauCeti.hopfSphere2FiberHomeomorph`). -/
theorem isZero_normalizedCubicalChainComplex_homology_hopfSphere2Fiber (R : Type) [CommRing R]
    (b : Sphere2) {k : ℕ} (hk : 2 ≤ k) :
    Limits.IsZero (((normalizedCubicalChainComplex R).obj
      (TopCat.of {e // hopfSphere2 e = b})).homology k) := by
  obtain ⟨v, rfl⟩ := hopfSphere2_surjective b
  exact isZero_normalizedCubicalChainComplex_homology_of_homotopyEquiv_circle R
    (Circle.homeomorphSphere.trans ((hopfSphere2FiberHomeomorph v rfl).trans
      ((Homeomorph.refl _).subtype fun _ ↦ by simp))).toHomotopyEquiv hk

/-- **The DG local system of the Hopf map `S³ → S²` has no cohomology in degrees `-k`, `k ≥ 2`**:
at every point `b` of `S²`, the cohomology of the DG local system `C_*(F')` of the Hopf map
vanishes in the degrees `-k`, `k ≥ 2`, since the Hopf map is a Hurewicz fibration
(`TauCeti.isHurewiczFibration_hopfSphere2`) whose fibres are circles
(`TauCeti.hopfSphere2FiberHomeomorph`). -/
theorem fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot (R : Type) [CommRing R]
    (b : Sphere2) {k : ℕ} (hk : 2 ≤ k) :
    (fibrationLocalSystem R hopfSphere2 b).isDGRightModule.cohomologyGrading (-(k : ℤ)) = ⊥ :=
  fibrationLocalSystem_cohomologyGrading_eq_bot_of_isZero R isHurewiczFibration_hopfSphere2 b
    (isZero_normalizedCubicalChainComplex_homology_hopfSphere2Fiber R b hk)

end TauCeti
