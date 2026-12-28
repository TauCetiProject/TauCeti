/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Fibration
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Cohomology
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.ReplacementFiber
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Sphere2
public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv
public import TauCeti.Topology.PathSpace.Moore.Replacement.Transport
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Circle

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
holds for the Hopf map `S³ → S²` to the round sphere, a Hurewicz fibration whose fibres are circles
(`TauCeti.fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot`); this is the vanishing of
`H_q(𝓕)` for `q ≥ 2` used in the Wang sequence of the twisted complex of `S²` with coefficients in
the DG local system of the Hopf fibration.

The identification is one of representations of the fundamental group. The homology of a DG local
system is a representation of `π₁(B, b)` (`TauCeti.IsDGRightModule.cohomologyRepresentation`), and
the homology of the fibres of a Hurewicz fibration with a lifting function `Λ` is a local system on
`B`, with monodromy the transport along loops (`TauCeti.fiberLocalSystem`). Acting on the image of
the fibre in `F'` by the Moore loop of a loop `γ` at `b` is homotopic to transporting along `γ`
(`TauCeti.LiftingFunction.actLoop_comp_preimageFiberIncl_homotopic`), and the point chain of a
Moore loop acts on the homology of `C_*(F')` as the map induced by its action
(`TauCeti.op_cubicalChainPoint_smul_cubicalChainModuleCohomologyEquiv`). So the identification
intertwines the action of `π₁(B, b)` on `C_*(F')` with the monodromy of the local system of fibre
homology (`TauCeti.fiberLocalSystemCohomologyEquiv_map`,
`TauCeti.fiberLocalSystemCohomologyRepresentationEquiv`). It is natural in maps `h : E → E''` over
`B`: the map induced by `h` on fibre homology corresponds to the map induced on cohomology by the
morphism of DG local systems `TauCeti.fibrationLocalSystemMap`
(`TauCeti.fiberLocalSystemCohomologyEquiv_fiberLocalSystemMap_app`). These are the coefficients
`H_q(𝓕)` of the index spectral sequence and `H_q(F)` of the Serre spectral sequence; the latter is
identified with `TauCeti.fiberLocalSystem` by
`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`.

## Main definitions

* `TauCeti.fibrationLocalSystemCohomologyEquiv R hp b n`: for a Hurewicz fibration `p`, the
  identification `H_n^□(p⁻¹(b); R) ≃ H^{-n}(C_*(F'))`.
* `TauCeti.fiberLocalSystemCohomologyEquiv R Λ b n`: the same identification, from the value at `b`
  of the local system of fibre homology.
* `TauCeti.fiberLocalSystemCohomologyRepresentationEquiv R Λ b n`: it is an isomorphism of
  representations of `π₁(B, b)`.
* `TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ b n hk`: the same, with the
  homology of `C_*(F')` read in a degree `k` equal to `-n`.

## Main results

* `TauCeti.quasiIso_normalizedCubicalChainComplex_map_fiberIncl`: for a Hurewicz fibration, the
  inclusion of the fibre of `p` into `F'` induces a quasi-isomorphism of normalized cubical chains.
* `TauCeti.fibrationLocalSystemCohomologyEquiv_apply`: it is the map induced by the inclusion of the
  fibre of `p` into `F'`.
* `TauCeti.fiberLocalSystemCohomologyEquiv_fiberLocalSystemMap_app`: the identification is natural
  in maps over the base, which act on the DG local systems by `TauCeti.fibrationLocalSystemMap`.
* `TauCeti.fibrationLocalSystem_cohomologyGrading_eq_bot_of_isZero`: the DG local system of a
  Hurewicz fibration has no cohomology in degree `-n` when the fibre has no homology in degree `n`.
* `TauCeti.fiberLocalSystemCohomologyEquiv_map`: the action of `π₁(B, b)` on the homology of the DG
  local system of a Hurewicz fibration is the monodromy of its local system of fibre homology.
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

section Monodromy

open MooreReplacement MooreLiftingFunction

variable {E B : TopCat.{u}} {p : E ⟶ B} (R : Type u) [CommRing R] (Λ : LiftingFunction p.hom)

/-- The fibre homology of a Hurewicz fibration, as the value at `b` of its local system of fibre
homology `TauCeti.fiberLocalSystem`, identified with the cohomology of degree `-n` of the DG local
system `C_*(F')`: the fibre `p⁻¹(b)` is the subtype of the points over `b`, whose homology is
`TauCeti.fibrationLocalSystemCohomologyEquiv`. -/
def fiberLocalSystemCohomologyEquiv (b : B) (n : ℕ) :
    (fiberLocalSystem Λ R n).obj (FundamentalGroupoid.mk b) ≃ₗ[R]
      (fibrationLocalSystem R p.hom b).isDGRightModule.cohomologyGrading (-(n : ℤ)) :=
  (fiberLocalSystemObjIso Λ R n (FundamentalGroupoid.mk b)).toLinearEquiv ≪≫ₗ
    (HomologicalComplex.homologyMapIso ((normalizedCubicalChainComplex R).mapIso
      (TopCat.isoOfHomeo (X := p.fiber b) (Y := TopCat.of {e // p.hom e = b})
        ((Homeomorph.refl E).subtype fun _ ↦ Iff.rfl))) n).toLinearEquiv ≪≫ₗ
    fibrationLocalSystemCohomologyEquiv R Λ.isHurewiczFibration b n

/-- The identification `TauCeti.fiberLocalSystemCohomologyEquiv` is induced by the inclusion
`f ↦ (f, const)` of the fibre `p⁻¹(b)` into the fibre `F'` of the Moore-path replacement, followed
by the identification of `H_n^□(F')` with the cohomology of the DG module `C_*(F')`. -/
theorem fiberLocalSystemCohomologyEquiv_apply (b : B) {n : ℕ}
    (x : (fiberLocalSystem Λ R n).obj (FundamentalGroupoid.mk b)) :
    fiberLocalSystemCohomologyEquiv R Λ b n x =
      cubicalChainModuleCohomologyEquiv (Fiber p.hom b) (MooreLoopSpace B b) R n
        (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (preimageFiberIncl p.hom b))) n
          ((fiberLocalSystemObjIso Λ R n (FundamentalGroupoid.mk b)).hom x)) := by
  -- `preimageFiberIncl` is `fiberIncl` after the identity on points `p ⁻¹' {b} ≃ₜ {e // p e = b}`.
  have h : TopCat.ofHom (preimageFiberIncl p.hom b) =
      (TopCat.isoOfHomeo (X := p.fiber b) (Y := TopCat.of {e // p.hom e = b})
        ((Homeomorph.refl E).subtype fun _ ↦ Iff.rfl)).hom ≫ TopCat.ofHom (fiberIncl p.hom b) :=
    TopCat.ext fun f ↦ Fiber.ext <| by
      simp only [ConcreteCategory.hom_ofHom, val_preimageFiberIncl, TopCat.isoOfHomeo_hom,
        TopCat.hom_comp, ContinuousMap.comp_apply, val_fiberIncl]
      -- The identity homeomorphism `Homeomorph.refl E` leaves the underlying point of `f` as is.
      rfl
  -- Unfold the three steps of the composite `TauCeti.fiberLocalSystemCohomologyEquiv`.
  rw [fiberLocalSystemCohomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom,
    Functor.mapIso_hom, fibrationLocalSystemCohomologyEquiv_apply]
  -- Split the map induced by `preimageFiberIncl` along `h`.
  rw [h, Functor.map_comp, HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply]

/-- **The monodromy of the DG local system of a Hurewicz fibration is fibre transport.** Under the
identification of the fibre homology `H_n(p⁻¹(b))` with the cohomology of degree `-n` of the DG
local system `C_*(F')` (`TauCeti.fiberLocalSystemCohomologyEquiv`), the action of a class
`g ∈ π₁(B, b)` on the homology of `C_*(F')`
(`TauCeti.IsDGRightModule.cohomologyRepresentation`) is the action of `g` on the local system of
fibre homology, the map induced by transport along a loop representing `g`. -/
theorem fiberLocalSystemCohomologyEquiv_map (b : B) {n : ℕ} (g : FundamentalGroup B b)
    (x : (fiberLocalSystem Λ R n).obj (FundamentalGroupoid.mk b)) :
    (fiberLocalSystemCohomologyEquiv R Λ b n ((fiberLocalSystem Λ R n).map g.asHom x) :
        (fibrationLocalSystem R p.hom b).isDGRightModule.Cohomology) =
      (fibrationLocalSystem R p.hom b).isDGRightModule.cohomologyRepresentation g
        (fiberLocalSystemCohomologyEquiv R Λ b n x) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : Path b b, Path.Homotopic.Quotient.mk γ = g.asHom :=
    Path.Homotopic.Quotient.mk_surjective g.asHom
  have hg : g = (MooreLoopSpace.fundamentalGroupHom b γ.toMooreLoop)⁻¹ := by
    rw [MooreLoopSpace.fundamentalGroupHom_toMooreLoop, inv_inv]
    exact congrArg FundamentalGroup.fromPath hγ.symm
  -- Including the fibre after transport along `γ` is homotopic to acting by `γ` after including
  -- it (`TauCeti.LiftingFunction.fiberActHomotopy`), so the two induce the same map on homology.
  have key : HomologicalComplex.homologyMap
        ((normalizedCubicalChainComplex R).map (fiberTransport Λ γ)) n ≫
      HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
        (TopCat.ofHom (preimageFiberIncl p.hom b))) n =
      HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
        (TopCat.ofHom (preimageFiberIncl p.hom b))) n ≫
        HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (Fiber.actLoop γ.toMooreLoop))) n := by
    have h : (fiberTransport Λ γ ≫ TopCat.ofHom (preimageFiberIncl p.hom b)).hom.Homotopic
        (TopCat.ofHom (preimageFiberIncl p.hom b) ≫
          TopCat.ofHom (Fiber.actLoop γ.toMooreLoop)).hom := by
      rw [TopCat.hom_comp, TopCat.hom_comp, fiberTransport_hom, TopCat.hom_ofHom,
        TopCat.hom_ofHom]
      exact (Λ.actLoop_comp_preimageFiberIncl_homotopic γ).symm
    obtain ⟨H⟩ := h
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex (k := R) H n
  -- The class `g` is the inverse of the class of the Moore loop of `γ`, whose point chain acts on
  -- the homology of `C_*(F')` as the map induced by its action.
  have hact (y : ((normalizedCubicalChainComplex R).obj (TopCat.of (Fiber p.hom b))).homology n) :
      (fibrationLocalSystem R p.hom b).isDGRightModule.cohomologyRepresentation g
          (cubicalChainModuleCohomologyEquiv (Fiber p.hom b) (MooreLoopSpace B b) R n y :
            (fibrationLocalSystem R p.hom b).isDGRightModule.Cohomology) =
        cubicalChainModuleCohomologyEquiv (Fiber p.hom b) (MooreLoopSpace B b) R n
          (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
            (TopCat.ofHom (Fiber.actLoop γ.toMooreLoop))) n y) := by
    rw [hg, IsDGRightModule.cohomologyRepresentation_fundamentalGroupHom_inv_apply,
      op_cubicalChainPoint_smul_cubicalChainModuleCohomologyEquiv γ.toMooreLoop
        (Fiber.actLoop γ.toMooreLoop) fun y ↦
          (Fiber.actLoop_apply _ y).trans (Fiber.op_smul_eq_act y _).symm]
  rw [← hγ, fiberLocalSystem_map_mk, fiberLocalSystemCohomologyEquiv_apply,
    fiberLocalSystemCohomologyEquiv_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, hact]
  have hx := ConcreteCategory.congr_hom key ((fiberLocalSystemObjIso Λ R n _).hom x)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hx
  rw [hx]

/-- **The homology of the DG local system in degree `-n` is the monodromy representation of fibre
homology at `b`**: the identification `TauCeti.fiberLocalSystemCohomologyEquiv` of the fibre
homology `H_n(p⁻¹(b))` with the cohomology of degree `-n` of the DG local system `C_*(F')` is an
isomorphism from the monodromy representation of `π₁(B, b)` on the local system of fibre homology
to its representation on the cohomology of `C_*(F')`. These are the coefficients of the second
pages of the Serre spectral sequence of `p` and of the index spectral sequence of a twisted
complex with coefficients in `C_*(F')`. -/
def fiberLocalSystemCohomologyRepresentationEquiv (b : B) (n : ℕ) :
    (LocalCoefficientSystem.monodromyRepresentation (fiberLocalSystem Λ R n) b).Equiv
      ((fibrationLocalSystem R p.hom b).isDGRightModule.cohomologyGradingRepresentation
        (-(n : ℤ))) :=
  .mk (fiberLocalSystemCohomologyEquiv R Λ b n) fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      LocalCoefficientSystem.monodromyRepresentation_apply,
      IsDGRightModule.coe_cohomologyGradingRepresentation_apply]
    exact fiberLocalSystemCohomologyEquiv_map R Λ b g x

@[simp]
theorem coe_fiberLocalSystemCohomologyRepresentationEquiv (b : B) (n : ℕ) :
    ⇑(fiberLocalSystemCohomologyRepresentationEquiv R Λ b n) =
      fiberLocalSystemCohomologyEquiv R Λ b n :=
  (rfl)

/-- The isomorphism of representations `TauCeti.fiberLocalSystemCohomologyRepresentationEquiv`,
with the homology of `C_*(F')` read in a cohomological degree `k` equal to `-n`. The second page of
an index spectral sequence has its coefficients in the degrees `a + 2 * b + 1`, which are equal to
`-n` without being syntactically so. -/
def fiberLocalSystemCohomologyRepresentationEquivOfEq (b : B) (n : ℕ) {k : ℤ}
    (hk : k = -(n : ℤ)) :
    (LocalCoefficientSystem.monodromyRepresentation (fiberLocalSystem Λ R n) b).Equiv
      ((fibrationLocalSystem R p.hom b).isDGRightModule.cohomologyGradingRepresentation k) :=
  hk ▸ fiberLocalSystemCohomologyRepresentationEquiv R Λ b n

/-- The isomorphism `TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq` sends a class of
fibre homology to its image under `TauCeti.fiberLocalSystemCohomologyEquiv`, whatever the degree
in which that image is read. -/
@[simp]
theorem coe_fiberLocalSystemCohomologyRepresentationEquivOfEq_apply (b : B) (n : ℕ) {k : ℤ}
    (hk : k = -(n : ℤ)) (x : (fiberLocalSystem Λ R n).obj (FundamentalGroupoid.mk b)) :
    (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ b n hk x :
        (fibrationLocalSystem R p.hom b).isDGRightModule.Cohomology) =
      fiberLocalSystemCohomologyEquiv R Λ b n x := by
  subst hk
  rfl

/-- **The identification of fibre homology with the cohomology of the DG local system is natural
in maps over the base.** Let `h : E → E''` be a map over `B` from `p` to `p''`, given as a
commutative square over the identity of `B`, and `Λ''` a lifting function of `p''`. Under the
identifications `TauCeti.fiberLocalSystemCohomologyEquiv` of `H_n(p⁻¹(b))` and `H_n(p''⁻¹(b))` with
the cohomology of degree `-n` of the DG local systems `C_*(F'_b)` and `C_*(F''_b)`, the map induced
by `h` on fibre homology (`CategoryTheory.CommSq.fiberLocalSystemMap`) is the map induced on
cohomology by the morphism of DG local systems `TauCeti.fibrationLocalSystemMap` of `h`. -/
theorem fiberLocalSystemCohomologyEquiv_fiberLocalSystemMap_app {E'' : TopCat.{u}}
    {p'' : E'' ⟶ B} {h : E ⟶ E''} (sq : CommSq h p p'' (𝟙 B)) (Λ'' : LiftingFunction p''.hom)
    (b : B) {n : ℕ} (x : (fiberLocalSystem Λ R n).obj (FundamentalGroupoid.mk b)) :
    (fiberLocalSystemCohomologyEquiv R Λ'' b n ((sq.fiberLocalSystemMap Λ Λ'' R n).app (.mk b) x) :
        (fibrationLocalSystem R p''.hom b).isDGRightModule.Cohomology) =
      (fibrationLocalSystemMap R h.hom (by rw [sq.hom_comp_eq, TopCat.hom_id,
          ContinuousMap.id_comp])).cohomologyMap
        (fiberLocalSystemCohomologyEquiv R Λ b n x :
          (fibrationLocalSystem R p.hom b).isDGRightModule.Cohomology) := by
  have hh : p''.hom.comp h.hom = p.hom := by
    rw [sq.hom_comp_eq, TopCat.hom_id, ContinuousMap.id_comp]
  -- The morphism of DG local systems is the push-forward of chains along the map of fibres.
  have hmap : fibrationLocalSystemMap R (b := b) h.hom hh =
      cubicalChainModuleMap R (Fiber.map h.hom hh) fun ω y ↦ Fiber.map_act h.hom hh y ω := by
    ext y
    rw [fibrationLocalSystemMap_apply, cubicalChainModuleMap_apply]
  -- Including the fibre of `p` into `F'` and then mapping by `h` is mapping by `h` and then
  -- including the fibre of `p''`. The fibre of `p''` over `(𝟙 B) b` is the fibre over `b` by
  -- definition, which the ascription records.
  have hincl : HomologicalComplex.homologyMap
        ((normalizedCubicalChainComplex R).map (sq.fiberMap b)) n ≫
      HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
        (TopCat.ofHom (preimageFiberIncl p''.hom b) :
          p''.fiber ((𝟙 B : B ⟶ B) b) ⟶ TopCat.of (Fiber p''.hom b))) n =
      HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (preimageFiberIncl p.hom b))) n ≫
        HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (Fiber.map h.hom hh))) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 2
    refine TopCat.ext fun e ↦ Fiber.ext ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    simp only [TopCat.hom_ofHom, val_preimageFiberIncl, Fiber.val_map]
    -- On the left, the fibre of `p''` is the one over `(𝟙 B) b`, which is the fibre over `b`
    -- only by definition, so `val_preimageFiberIncl` is applied there by unification rather than
    -- by rewriting.
    exact (val_preimageFiberIncl (p := p''.hom) b _).trans
      ((congrArg (incl p''.hom) (sq.fiberMap_apply_coe b e)).trans
        (DFunLike.congr_fun (mapOver_comp_incl h.hom hh) e.val).symm)
  -- The identification at `b` for `p''`, on a class of the fibre of `p''` over `b`.
  have key (y : ((normalizedCubicalChainComplex R).obj (p''.fiber b)).homology n) :
      (fiberLocalSystemCohomologyEquiv R Λ'' b n ((fiberLocalSystemObjIso Λ'' R n (.mk b)).inv y) :
        (fibrationLocalSystem R p''.hom b).isDGRightModule.Cohomology) =
        cubicalChainModuleCohomologyEquiv (Fiber p''.hom b) (MooreLoopSpace B b) R n
          (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
            (TopCat.ofHom (preimageFiberIncl p''.hom b))) n y) := by
    rw [fiberLocalSystemCohomologyEquiv_apply, Iso.inv_hom_id_apply]
  rw [hmap, CommSq.fiberLocalSystemMap_app, fiberLocalSystemCohomologyEquiv_apply,
    cohomologyMap_cubicalChainModuleMap_cubicalChainModuleCohomologyEquiv]
  -- The fibre of `p''` over `(𝟙 B) b` is the fibre over `b` by definition.
  refine (key _).trans ?_
  have := ConcreteCategory.congr_hom hincl ((fiberLocalSystemObjIso Λ R n (.mk b)).hom x)
  simp only [ConcreteCategory.comp_apply] at this
  exact congrArg (fun z ↦ (cubicalChainModuleCohomologyEquiv (Fiber p''.hom b) (MooreLoopSpace B b)
    R n z : (fibrationLocalSystem R p''.hom b).isDGRightModule.Cohomology)) this

end Monodromy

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
