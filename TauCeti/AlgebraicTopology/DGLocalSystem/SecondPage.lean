/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Classical

/-!
# The classical complex with local coefficients

Let `m` be a twisting cocycle with values in the chain algebra `C_*(Ω_b B; R)` of the Moore loops
and `𝓕` a DG local system on `(B, b)`, a right DG module over that algebra. The second page of the
index spectral sequence of the twisted complex `𝓕 ⊗⟨P⟩` is the homology of the classical complex
(`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIso`). Its terms in coefficient degree
`k` are products, over the generators of a given index, of the cohomology of shifted complexes of
`𝓕`, each identified with `H^k(𝓕)` by `TauCeti.shiftedModuleComplexHomologyEquiv`. This file
computes, under these identifications, the entries and the components of the differential of the
classical complex: componentwise, the entry between generators `x` and `y` is `(-1)^k` times the
degree-zero truncation of `m x y` in the group ring `R[π₁(B, b)]`, acting on `H^k(𝓕)` through the
representation of the fundamental group on the homology of `𝓕`
(`TauCeti.IsDGRightModule.cohomologyRepresentation`).

The classical complex is isomorphic to the complex `TauCeti.TwistingCocycle.indexCohomologyComplex`
of families indexed by the generators with values in `H^k(𝓕)`
(`TauCeti.TwistingCocycle.indexClassicalComplexIso`), whose homology is therefore the second page
(`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology`). The last results of this
file compute its differential: it is `(-1)^k` times the classical differential with coefficients
in the local system `H^k(𝓕)` of the truncated cocycle
`m.map (loopChainToGroupAlgebraDGAlgHom B b R)`, the twisting cocycle over `R[π₁(B, b)]` whose
entries are the truncations of those of `m`. So the second page is the homology of the classical
complex of the generators with local coefficients `H^k(𝓕)`. This does not identify that homology
with the homology of `B` with local coefficients, which needs the comparison of the generators with
a cell structure of `B`.

The same complex can be read on a classical local system `L` on `B` whose fibre at `b` is
identified with `H^k(𝓕)`, as a representation of the fundamental group, by an equivalence `e`.
Such an `e` carries the action of a chain of loops on the fibre of `L` (`TauCeti.classicalAction`)
to the action of its truncation on `H^k(𝓕)`
(`TauCeti.IsDGRightModule.coe_apply_classicalAction_op`), so through `e⁻¹` the entries and the
differential of `indexCohomologyComplex` are `(-1)^k` times the actions of the entries of `m` on
the fibre of `L` (`TauCeti.TwistingCocycle.symm_indexCohomologyEntry_apply`,
`TauCeti.TwistingCocycle.symm_indexCohomologyD_apply`). This is the form in which the classical
complex of a cocycle evaluated from trajectory spaces is compared with a Morse complex with local
coefficients.

An entry `m x y` of index difference one is a chain of degree zero of `C_*(Ω_b B; R)`, and its
class in the cohomology of the chain algebra is the class of its truncation
`loopChainToGroupAlgebra (m x y)` in the group ring
(`TauCeti.quotientMk_eq_groupAlgebraToLoopChainCohomology`). The group ring acts on `H(𝓕)` through
the inclusion `groupAlgebraToLoopChainCohomology` of `R[π₁(B, b)]` as `H₀(Ω_b B; R)`, and a basis
element `g` acts as `ρ(g⁻¹)`, where `ρ` is the representation of the fundamental group, which lets
`g` act as the basis element `g⁻¹` (`TauCeti.IsDGRightModule.cohomologyRepresentation_apply`).
Under the identifications `TauCeti.shiftedModuleComplexHomologyEquiv` of the terms of the
classical complex with `H^k(𝓕)`, the entry between a generator `x` of index `q + 1` and a
generator `y` of index `q` therefore acts as `(-1)^k` times the truncation `∑ u_g g` of `m x y`,
that is as `(-1)^k ∑ u_g ρ(g⁻¹)`
(`TauCeti.IsDGRightModule.cohomologyAction_groupAlgebraToLoopChainCohomology`,
`TwistingCocycle.shiftedModuleComplexHomologyEquiv_indexClassicalEntry_eq_smul_linearCombination`).

## Main results

* `TauCeti.TwistingCocycle.indexClassicalClass_eq_groupAlgebraToLoopChainCohomology`: the class of
  an entry of index difference one is the class of its truncation in the group ring.
* `TwistingCocycle.shiftedModuleComplexHomologyEquiv_indexClassicalEntry_eq_smul_linearCombination`:
  the entries of the classical complex are `(-1)^k ∑ u_g ρ(g⁻¹)` on `H^k(𝓕)`, for the truncations
  `∑ u_g g` of the entries of the cocycle.
* `TauCeti.TwistingCocycle.shiftedModuleComplexHomologyEquiv_indexClassicalD_π_eq_smul_sum`: the
  components of the classical differential are `(-1)^k ∑ₓ ∑_g u^{xy}_g ρ(g⁻¹) c x`.
* `TauCeti.TwistingCocycle.coe_indexCohomologyEntry_apply_eq_smul_linearCombination`,
  `TauCeti.TwistingCocycle.coe_indexCohomologyD_apply_eq_smul_sum`: the same formulas for the
  entries and the differential of `indexCohomologyComplex`, with the entries `ū` of the truncated
  cocycle `m.map (loopChainToGroupAlgebraDGAlgHom B b R)`.
* `TauCeti.IsDGRightModule.coe_apply_classicalAction_op`: an equivalence of the fibre of a local
  system with `H^k(𝓕)` carries the action of a chain of loops to that of its truncation.
* `TauCeti.TwistingCocycle.symm_indexCohomologyEntry_apply`,
  `TauCeti.TwistingCocycle.symm_indexCohomologyD_apply`: the entries and the differential of
  `indexCohomologyComplex`, read on the fibre of such a local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.39.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and Section 4.2.
-/

public section

noncomputable section

open CategoryTheory Limits MulOpposite

namespace TauCeti

universe u uM uP

variable {B : Type u} [TopologicalSpace B] {b : B} {R : Type u} [CommRing R]

namespace TwistingCocycle

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module (loopChainAlgebra B b R)ᵐᵒᵖ M]
  [IsScalarTower R (loopChainAlgebra B b R)ᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece ℳ]
  {dM : M →ₗ[R] M} {P : Type uP} [Fintype P] {ind : P → ℤ}
  (m : LoopTwistingCocycle B b R P ind) (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM)
  (k : ℤ)

/-- The class of an entry `m x y` of index difference one is the class of its truncation in the
group ring. -/
theorem indexClassicalClass_eq_groupAlgebraToLoopChainCohomology {x y : P}
    (hxy : ind x = ind y + 1) :
    m.indexClassicalClass (loopChain_isDGAlgebra B b R) hxy =
      groupAlgebraToLoopChainCohomology B b R (loopChainToGroupAlgebra B b R (m.m x y)) := by
  rw [indexClassicalClass_def]
  exact quotientMk_eq_groupAlgebraToLoopChainCohomology (m.m_mem_zero_of_eq_add_one hxy)

/-- **The entries of the classical complex of a loop cocycle act through the fundamental group**:
under the identifications `shiftedModuleComplexHomologyEquiv` of the terms of the classical complex
in coefficient degree `k` with `H^k(𝓕)`, the entry between a generator `x` of index `q + 1` and a
generator `y` of index `q` is `(-1)^k` times the action on `H^k(𝓕)` of the truncation `u` of
`m x y` in the group ring `R[π₁(B, b)]`. A basis element `g` acts as `ρ(g⁻¹)`, with `ρ` the
representation of the fundamental group on the homology of `𝓕`
(`IsDGRightModule.cohomologyAction_groupAlgebraToLoopChainCohomology`), so the entry is
`(-1)^k ∑ u_g ρ(g⁻¹)`. -/
theorem shiftedModuleComplexHomologyEquiv_indexClassicalEntry_eq_smul_linearCombination (q : ℤ)
    (x : {x : P // ind x = q + 1}) (y : {y : P // ind y = q})
    (c : (shiftedModuleComplex.{u, u, uM, uP} hM (q + 1)).homology (k - (q + 1))) :
    (shiftedModuleComplexHomologyEquiv.{u, u, uM, uP} hM q (k - q)
        ((m.indexClassicalEntry hM k q x y).hom c) : hM.Cohomology) =
      k.negOnePow • Finsupp.linearCombination R (fun g ↦ hM.cohomologyRepresentation g⁻¹
        (shiftedModuleComplexHomologyEquiv.{u, u, uM, uP} hM (q + 1) (k - (q + 1)) c))
          (loopChainToGroupAlgebra B b R (m.m x y)).coeff := by
  rw [shiftedModuleComplexHomologyEquiv_indexClassicalEntry,
    indexClassicalClass_eq_groupAlgebraToLoopChainCohomology,
    hM.cohomologyAction_groupAlgebraToLoopChainCohomology]

/-- **The classical differential with local coefficients**: under the identifications
`shiftedModuleComplexHomologyEquiv` of the terms of the classical complex in coefficient degree `k`
with products of copies of `H^k(𝓕)`, the component at a generator `y` of index `q` of the
differential of a family `c` indexed by the generators of index `q + 1` is `(-1)^k` times the sum
over the generators `x` of the actions of the truncations `∑_g u^{xy}_g g` of `m x y` in the group
ring on the components `c x`, that is `(-1)^k ∑ₓ ∑_g u^{xy}_g ρ(g⁻¹) c x`. -/
theorem shiftedModuleComplexHomologyEquiv_indexClassicalD_π_eq_smul_sum (q : ℤ)
    (y : {y : P // ind y = q})
    (c : ↑(∏ᶜ fun _ : {x : P // ind x = q + 1} ↦
      (shiftedModuleComplex.{u, u, uM, uP} hM (q + 1)).homology (k - (q + 1)))) :
    (shiftedModuleComplexHomologyEquiv.{u, u, uM, uP} hM q (k - q)
        ((m.indexClassicalD hM k q ≫ Pi.π _ y).hom c) : hM.Cohomology) =
      k.negOnePow • ∑ x : {x : P // ind x = q + 1},
        Finsupp.linearCombination R (fun g ↦ hM.cohomologyRepresentation g⁻¹
          (shiftedModuleComplexHomologyEquiv.{u, u, uM, uP} hM (q + 1) (k - (q + 1))
            ((Pi.π (fun _ : {x : P // ind x = q + 1} ↦
              (shiftedModuleComplex.{u, u, uM, uP} hM (q + 1)).homology (k - (q + 1))) x).hom
                c))) (loopChainToGroupAlgebra B b R (m.m x y)).coeff := by
  rw [shiftedModuleComplexHomologyEquiv_indexClassicalD_π]
  simp only [indexClassicalClass_eq_groupAlgebraToLoopChainCohomology,
    hM.cohomologyAction_groupAlgebraToLoopChainCohomology]

/-- **The classical complex with local coefficients `H^k(𝓕)`, entrywise**: the entry of
`indexCohomologyComplex` between generators `x` and `y` whose indices differ by one sends a class
`c ∈ H^k(𝓕)` to `(-1)^k ∑ ū_g ρ(g⁻¹) c`, where `ū = ∑ ū_g g` is the entry of the truncated cocycle
`m.map (loopChainToGroupAlgebraDGAlgHom B b R)` in the group ring `R[π₁(B, b)]` and `ρ` is the
representation of the fundamental group on the homology of `𝓕`. -/
theorem coe_indexCohomologyEntry_apply_eq_smul_linearCombination {x y : P}
    (hxy : ind x = ind y + 1) (c : hM.cohomologyGrading k) :
    (m.indexCohomologyEntry hM k hxy c : hM.Cohomology) =
      k.negOnePow • Finsupp.linearCombination R (fun g ↦ hM.cohomologyRepresentation g⁻¹ c)
        ((m.map (loopChainToGroupAlgebraDGAlgHom B b R)).m x y).coeff := by
  have h₁ := m.indexClassicalClass_eq_groupAlgebraToLoopChainCohomology hxy
  rw [coe_indexCohomologyEntry_apply]
  -- `rw [h₁]` times out unifying the instance arguments of the class; `simp only` does not.
  simp only [h₁]
  rw [hM.cohomologyAction_groupAlgebraToLoopChainCohomology, map_m,
    loopChainToGroupAlgebraDGAlgHom_apply]

/-- **The classical differential with local coefficients `H^k(𝓕)`**: the component at a
generator `y` of index `q` of the differential of `indexCohomologyComplex` on a family `c` is
`(-1)^k ∑ₓ ∑_g ū^{xy}_g ρ(g⁻¹) (c x)`, for the entries `ū^{xy}` of the truncated cocycle
`m.map (loopChainToGroupAlgebraDGAlgHom B b R)` in the group ring. -/
theorem coe_indexCohomologyD_apply_eq_smul_sum (q : ℤ)
    (c : {x : P // ind x = q + 1} → hM.cohomologyGrading k) (y : {y : P // ind y = q}) :
    (m.indexCohomologyD hM k q c y : hM.Cohomology) =
      k.negOnePow • ∑ x : {x : P // ind x = q + 1}, Finsupp.linearCombination R
        (fun g ↦ hM.cohomologyRepresentation g⁻¹ (c x))
          ((m.map (loopChainToGroupAlgebraDGAlgHom B b R)).m x y).coeff := by
  rw [indexCohomologyD_apply, Submodule.coe_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ ↦
    m.coe_indexCohomologyEntry_apply_eq_smul_linearCombination hM k _ (c x)

end TwistingCocycle

/-! ### Classical local systems with fibre `H^k(𝓕)` -/

section LocalSystem

variable {B : TopCat.{u}} {b : B} {R : Type u} [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M] [Module (loopChainAlgebra B b R)ᵐᵒᵖ M]
  [IsScalarTower R (loopChainAlgebra B b R)ᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM) {k : ℤ}
  {L : LocalCoefficientSystem.{u, u, uM} R B}

/-- **The action of a chain of loops on a classical local system with fibre `H^k(𝓕)`**: let
`e` identify the fibre at `b` of a local system `L`, with its monodromy representation, with the
homology `H^k(𝓕)` of a DG local system, with its representation of the fundamental group. Then
`e` carries the action of a chain `a` of Moore loops on the fibre of `L`
(`TauCeti.classicalAction`) to `∑ u_g ρ(g⁻¹)` on `H^k(𝓕)`, where `∑ u_g g` is the truncation of
`a` in the group ring and `ρ` the representation on `H(𝓕)`. -/
theorem IsDGRightModule.coe_apply_classicalAction_op
    (e : (L.monodromyRepresentation b).Equiv (hM.cohomologyGradingRepresentation k))
    (a : loopChainAlgebra B b R) (v : L.obj (FundamentalGroupoid.mk b)) :
    (e (classicalAction L (op a) v) : hM.Cohomology) =
      Finsupp.linearCombination R (fun g ↦ hM.cohomologyRepresentation g⁻¹ (e v))
        (loopChainToGroupAlgebra B b R a).coeff := by
  rw [classicalAction_op_apply, MonoidAlgebra.lift_apply, unop_finsuppSum,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, map_sum,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [unop_smul, LinearMap.smul_apply, map_smul, Submodule.coe_smul,
    LocalCoefficientSystem.fiberRightAction_apply, unop_op,
    ← Representation.Equiv.coe_toIntertwiningMap,
    Representation.IntertwiningMap.isIntertwining, coe_cohomologyGradingRepresentation_apply,
    Representation.Equiv.coe_toIntertwiningMap]

variable {P : Type uP} [Fintype P] {ind : P → ℤ} (m : LoopTwistingCocycle B b R P ind)

/-- **The entries of the classical complex on a classical local system with fibre `H^k(𝓕)`**:
under an identification `e` of the fibre at `b` of a local system `L` with `H^k(𝓕)` as
representations of the fundamental group, the entry of `indexCohomologyComplex` between
generators `x` and `y` whose indices differ by one, read through `e⁻¹`, is `(-1)^k` times the
action of `m x y` on the fibre of `L` (`TauCeti.classicalAction`). -/
theorem TwistingCocycle.symm_indexCohomologyEntry_apply
    (e : (L.monodromyRepresentation b).Equiv (hM.cohomologyGradingRepresentation k)) {x y : P}
    (hxy : ind x = ind y + 1) (v : hM.cohomologyGrading k) :
    e.symm (m.indexCohomologyEntry hM k hxy v) =
      k.negOnePow • classicalAction L (op (m.m x y)) (e.symm v) := by
  rw [← Representation.Equiv.coe_symm, LinearEquiv.symm_apply_eq,
    Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap]
  refine Subtype.ext ?_
  rw [m.coe_indexCohomologyEntry_apply_eq_smul_linearCombination hM k hxy, map_zsmul_unit,
    Submodule.coe_smul_of_tower, hM.coe_apply_classicalAction_op e,
    Representation.Equiv.coe_symm, Representation.Equiv.apply_symm_apply, map_m,
    loopChainToGroupAlgebraDGAlgHom_apply]

/-- **The classical differential on a classical local system with fibre `H^k(𝓕)`**: under an
identification `e` of the fibre at `b` of a local system `L` with `H^k(𝓕)` as representations of
the fundamental group, the component at a generator `y` of index `q` of the differential of
`indexCohomologyComplex` on a family `c`, read through `e⁻¹`, is `(-1)^k ∑ₓ m x y · e⁻¹ (c x)`,
where `m x y` acts on the fibre of `L` through `TauCeti.classicalAction`. -/
theorem TwistingCocycle.symm_indexCohomologyD_apply
    (e : (L.monodromyRepresentation b).Equiv (hM.cohomologyGradingRepresentation k)) (q : ℤ)
    (c : {x : P // ind x = q + 1} → hM.cohomologyGrading k) (y : {y : P // ind y = q}) :
    e.symm (m.indexCohomologyD hM k q c y) =
      k.negOnePow • ∑ x : {x : P // ind x = q + 1},
        classicalAction L (op (m.m x y)) (e.symm (c x)) := by
  rw [indexCohomologyD_apply, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ m.symm_indexCohomologyEntry_apply hM e _ (c x)

end LocalSystem

end TauCeti
