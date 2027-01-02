/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Map
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Classical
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

On a path-connected space, `H^k(𝓕)` with this representation is itself a classical local system
(`TauCeti.DGRightModuleCat.cohomologyLocalSystem`), whose fibre at the basepoint is `H^k(𝓕)` as a
representation (`TauCeti.DGRightModuleCat.cohomologyLocalSystemMonodromyEquiv`), so it is such an
`L`. A chain acts on its DG local system as the class of its image in the group ring acts on
`H(𝓕)` (`TauCeti.DGRightModuleCat.coe_op_smul_cohomologyLocalSystem`).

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

The same holds for row-finite cocycles on an arbitrary set of generators, such as the cocycle of
a Brown model (`TauCeti.BrownModel`): the classical complex is then the complex
`TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplex` of finitely supported families with
values in `H^k(𝓕)`, and its entries are again `(-1)^k` times the truncations of the entries of the
cocycle acting through the representation of the fundamental group
(`TauCeti.RowFiniteTwistingCocycle.coe_indexCohomologyEntry_apply_eq_smul_linearCombination`,
`TauCeti.RowFiniteTwistingCocycle.coe_indexCohomologyD_single_apply_eq_smul_linearCombination`,
`TauCeti.RowFiniteTwistingCocycle.coe_indexCohomologyD_apply_eq_smul_sum`).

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
* `TauCeti.TwistingCocycle.indexCohomologyEntry_apply_eq_smul_linearCombination`,
  `TauCeti.TwistingCocycle.indexCohomologyD_apply_eq_smul_sum`: the same formulas as identities in
  `H^k(𝓕)`.
* `RowFiniteTwistingCocycle.indexClassicalClass_eq_groupAlgebraToLoopChainCohomology`,
  `RowFiniteTwistingCocycle.coe_indexCohomologyEntry_apply_eq_smul_linearCombination`,
  `RowFiniteTwistingCocycle.coe_indexCohomologyD_single_apply_eq_smul_linearCombination`,
  `RowFiniteTwistingCocycle.coe_indexCohomologyD_apply_eq_smul_sum`: the same statements for
  row-finite cocycles, the third one on the family supported at one generator.
* `TauCeti.IsDGRightModule.coe_apply_classicalAction_op`: an equivalence of the fibre of a local
  system with `H^k(𝓕)` carries the action of a chain of loops to that of its truncation.
* `TauCeti.TwistingCocycle.symm_indexCohomologyEntry_apply`,
  `TauCeti.TwistingCocycle.symm_indexCohomologyD_apply`: the entries and the differential of
  `indexCohomologyComplex`, read on the fibre of such a local system.
* `TauCeti.DGRightModuleCat.cohomologyLocalSystem`,
  `TauCeti.DGRightModuleCat.cohomologyLocalSystemMonodromyEquiv`: the classical local system
  `H^k(𝓕)` and the identification of its fibre with `H^k(𝓕)` as a representation.
* `TauCeti.DGRightModuleCat.cohomologyLocalSystemMap`,
  `TauCeti.DGRightModuleCat.cohomologyLocalSystemFunctor`: `𝓕 ↦ H^k(𝓕)` as a functor to classical
  local systems; a quasi-isomorphism induces isomorphisms of it
  (`TauCeti.DGRightModuleCat.isIso_cohomologyLocalSystemMap`).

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

/-- **The classical complex with local coefficients `H^k(𝓕)`, entrywise in `H^k(𝓕)`**: the formula
of `coe_indexCohomologyEntry_apply_eq_smul_linearCombination` as an identity in `H^k(𝓕)`, on which
the fundamental group acts by `TauCeti.IsDGRightModule.cohomologyGradingRepresentation`. -/
theorem indexCohomologyEntry_apply_eq_smul_linearCombination {x y : P}
    (hxy : ind x = ind y + 1) (c : hM.cohomologyGrading k) :
    m.indexCohomologyEntry hM k hxy c =
      k.negOnePow • Finsupp.linearCombination R
        (fun g ↦ hM.cohomologyGradingRepresentation k g⁻¹ c)
          ((m.map (loopChainToGroupAlgebraDGAlgHom B b R)).m x y).coeff := by
  have hρ : (fun g ↦ hM.cohomologyRepresentation g⁻¹ (c : hM.Cohomology)) =
      (hM.cohomologyGrading k).subtype ∘ fun g ↦ hM.cohomologyGradingRepresentation k g⁻¹ c :=
    funext fun g ↦ (hM.coe_cohomologyGradingRepresentation_apply k g⁻¹ c).symm
  refine Subtype.ext
    ((m.coe_indexCohomologyEntry_apply_eq_smul_linearCombination hM k hxy c).trans ?_)
  rw [Submodule.coe_smul_of_tower, hρ, ← Finsupp.apply_linearCombination, Submodule.coe_subtype]

/-- **The classical differential with local coefficients `H^k(𝓕)`, in `H^k(𝓕)`**: the formula of
`coe_indexCohomologyD_apply_eq_smul_sum` as an identity in `H^k(𝓕)`, on which the fundamental group
acts by `TauCeti.IsDGRightModule.cohomologyGradingRepresentation`. -/
theorem indexCohomologyD_apply_eq_smul_sum (q : ℤ)
    (c : {x : P // ind x = q + 1} → hM.cohomologyGrading k) (y : {y : P // ind y = q}) :
    m.indexCohomologyD hM k q c y =
      k.negOnePow • ∑ x : {x : P // ind x = q + 1}, Finsupp.linearCombination R
        (fun g ↦ hM.cohomologyGradingRepresentation k g⁻¹ (c x))
          ((m.map (loopChainToGroupAlgebraDGAlgHom B b R)).m x y).coeff := by
  rw [indexCohomologyD_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ ↦
    m.indexCohomologyEntry_apply_eq_smul_linearCombination hM k _ (c x)

end TwistingCocycle

/-! ### Row-finite cocycles -/

namespace RowFiniteTwistingCocycle

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module (loopChainAlgebra B b R)ᵐᵒᵖ M]
  [IsScalarTower R (loopChainAlgebra B b R)ᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece ℳ]
  {dM : M →ₗ[R] M} {P : Type uP} {ind : P → ℤ}
  {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R)
    (cubicalChainDifferential (MooreLoopSpace B b) R) P ind}
  (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM)
  (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0) (k : ℤ)

/-- The class of an entry `m x y` of index difference one of a row-finite loop cocycle is the class
of its truncation in the group ring. -/
theorem indexClassicalClass_eq_groupAlgebraToLoopChainCohomology {x y : P}
    (hxy : ind x = ind y + 1) :
    indexClassicalClass (loopChain_isDGAlgebra B b R) hm hxy =
      groupAlgebraToLoopChainCohomology B b R (loopChainToGroupAlgebra B b R (m.m x y)) := by
  rw [indexClassicalClass_def]
  exact quotientMk_eq_groupAlgebraToLoopChainCohomology (m.m_mem_zero_of_eq_add_one hxy)

/-- **The entries of the row-finite classical complex of a loop cocycle act through the
fundamental group**: under the identifications `shiftedModuleComplexHomologyEquiv` of the summands
of the classical complex in coefficient degree `k` with `H^k(𝓕)`, the entry between a generator `x`
of index `q + 1` and a generator `y` of index `q` is `(-1)^k ∑ u_g ρ(g⁻¹)`, for the truncation
`u = ∑ u_g g` of `m x y` in the group ring `R[π₁(B, b)]` and the representation `ρ` of the
fundamental group on the homology of `𝓕`. -/
theorem shiftedModuleComplexHomologyEquiv_indexClassicalEntry_eq_smul_linearCombination (q : ℤ)
    (x : {x : P // ind x = q + 1}) (y : {y : P // ind y = q})
    (c : (shiftedModuleComplex.{u, u, uM, uP} hM (q + 1)).homology (k - (q + 1))) :
    (shiftedModuleComplexHomologyEquiv.{u, u, uM, uP} hM q (k - q)
        ((indexClassicalEntry hM hm k q x y).hom c) : hM.Cohomology) =
      k.negOnePow • Finsupp.linearCombination R (fun g ↦ hM.cohomologyRepresentation g⁻¹
        (shiftedModuleComplexHomologyEquiv.{u, u, uM, uP} hM (q + 1) (k - (q + 1)) c))
          (loopChainToGroupAlgebra B b R (m.m x y)).coeff := by
  rw [shiftedModuleComplexHomologyEquiv_indexClassicalEntry,
    indexClassicalClass_eq_groupAlgebraToLoopChainCohomology,
    hM.cohomologyAction_groupAlgebraToLoopChainCohomology]

/-- **The row-finite classical complex with local coefficients `H^k(𝓕)`, entrywise**: the entry
of `indexCohomologyComplex` between generators `x` and `y` whose indices differ by one sends a class
`c ∈ H^k(𝓕)` to `(-1)^k ∑ ū_g ρ(g⁻¹) c`, where `ū = ∑ ū_g g` is the entry of the truncated cocycle
`m.map (loopChainToGroupAlgebraDGAlgHom B b R)` in the group ring `R[π₁(B, b)]` and `ρ` is the
representation of the fundamental group on the homology of `𝓕`. -/
theorem coe_indexCohomologyEntry_apply_eq_smul_linearCombination {x y : P}
    (hxy : ind x = ind y + 1) (c : hM.cohomologyGrading k) :
    (indexCohomologyEntry hM hm k hxy c : hM.Cohomology) =
      k.negOnePow • Finsupp.linearCombination R (fun g ↦ hM.cohomologyRepresentation g⁻¹ c)
        ((m.map (loopChainToGroupAlgebraDGAlgHom B b R)).m x y).coeff := by
  have h₁ := indexClassicalClass_eq_groupAlgebraToLoopChainCohomology hm hxy
  rw [coe_indexCohomologyEntry_apply]
  -- As in the finite case, `rw [h₁]` struggles with the instance arguments of the class.
  simp only [h₁]
  rw [hM.cohomologyAction_groupAlgebraToLoopChainCohomology, map_m_apply,
    loopChainToGroupAlgebraDGAlgHom_apply]

/-- **The row-finite classical differential with local coefficients `H^k(𝓕)`**: on the family
supported at a generator `x` of index `q + 1` with value `c`, the component at a generator `y` of
index `q` of the differential of `indexCohomologyComplex` is `(-1)^k ∑_g ū^{xy}_g ρ(g⁻¹) c`, for
the entry `ū^{xy}` of the truncated cocycle `m.map (loopChainToGroupAlgebraDGAlgHom B b R)` in the
group ring. -/
theorem coe_indexCohomologyD_single_apply_eq_smul_linearCombination (q : ℤ)
    (x : {x : P // ind x = q + 1}) (y : {y : P // ind y = q}) (c : hM.cohomologyGrading k) :
    (indexCohomologyD hM hm k q (Finsupp.single x c) y : hM.Cohomology) =
      k.negOnePow • Finsupp.linearCombination R (fun g ↦ hM.cohomologyRepresentation g⁻¹ c)
        ((m.map (loopChainToGroupAlgebraDGAlgHom B b R)).m x y).coeff := by
  rw [indexCohomologyD_single_apply, coe_indexCohomologyEntry_apply_eq_smul_linearCombination]

/-- **The row-finite classical differential with local coefficients `H^k(𝓕)`**: the component at a
generator `y` of index `q` of the differential of `indexCohomologyComplex` on a finitely supported
family `c` is `(-1)^k ∑ₓ ∑_g ū^{xy}_g ρ(g⁻¹) (c x)`, the sum running over the support of `c`, for
the entries `ū^{xy}` of the truncated cocycle `m.map (loopChainToGroupAlgebraDGAlgHom B b R)` in the
group ring. -/
theorem coe_indexCohomologyD_apply_eq_smul_sum (q : ℤ)
    (c : {x : P // ind x = q + 1} →₀ hM.cohomologyGrading k) (y : {y : P // ind y = q}) :
    (indexCohomologyD hM hm k q c y : hM.Cohomology) =
      k.negOnePow • c.sum fun x a ↦ Finsupp.linearCombination R
        (fun g ↦ hM.cohomologyRepresentation g⁻¹ a)
          ((m.map (loopChainToGroupAlgebraDGAlgHom B b R)).m x y).coeff := by
  rw [indexCohomologyD_apply, Finsupp.sum, Submodule.coe_sum, Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ ↦
    coe_indexCohomologyEntry_apply_eq_smul_linearCombination hM hm k _ (c x)

end RowFiniteTwistingCocycle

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
  -- The one substantive step: `e` intertwines the two representations.
  have he (g : FundamentalGroup B b) (w : L.obj (FundamentalGroupoid.mk b)) :
      e (L.monodromyRepresentation b g w) = hM.cohomologyGradingRepresentation k g (e w) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g w
  simp [classicalAction_op_apply, MonoidAlgebra.lift_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, LocalCoefficientSystem.fiberRightAction_apply, he,
    -LocalCoefficientSystem.monodromyRepresentation_apply]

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
  refine (LinearEquiv.symm_apply_eq e.toLinearEquiv).2 (Subtype.ext ?_)
  simp [m.coe_indexCohomologyEntry_apply_eq_smul_linearCombination hM k hxy,
    hM.coe_apply_classicalAction_op e, map_m, Representation.Equiv.toLinearEquiv_apply,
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

/-- **The entries of the row-finite classical complex on a classical local system with fibre
`H^k(𝓕)`**: under an identification `e` of the fibre at `b` of a local system `L` with `H^k(𝓕)`
as representations of the fundamental group, the entry of the row-finite `indexCohomologyComplex`
between generators `x` and `y` whose indices differ by one, read through `e⁻¹`, is `(-1)^k` times
the action of `m x y` on the fibre of `L` (`TauCeti.classicalAction`). -/
theorem RowFiniteTwistingCocycle.symm_indexCohomologyEntry_apply {P : Type uP} {ind : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
      (cubicalChainGrading (MooreLoopSpace B b) R)
      (cubicalChainDifferential (MooreLoopSpace B b) R) P ind}
    (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0)
    (e : (L.monodromyRepresentation b).Equiv (hM.cohomologyGradingRepresentation k)) {x y : P}
    (hxy : ind x = ind y + 1) (v : hM.cohomologyGrading k) :
    e.symm (indexCohomologyEntry hM hm k hxy v) =
      k.negOnePow • classicalAction L (op (m.m x y)) (e.symm v) := by
  refine (LinearEquiv.symm_apply_eq e.toLinearEquiv).2 (Subtype.ext ?_)
  simp [coe_indexCohomologyEntry_apply_eq_smul_linearCombination hM hm k hxy,
    hM.coe_apply_classicalAction_op e, Representation.Equiv.toLinearEquiv_apply,
    loopChainToGroupAlgebraDGAlgHom_apply]

end LocalSystem

/-! ### The local systems of homology -/

section HomologyLocalSystem

variable {X : TopCat.{u}} {x : X} [PathConnectedSpace X] (M : DGLocalSystem.{uM} X x R)

namespace DGRightModuleCat

/-- **The local system of the homology of a DG local system in one degree**: on a path-connected
space, the classical local system whose fibres are the homology `H^p(𝓕)` in cohomological degree
`p`, on which the fundamental group acts through `H₀(Ω_x X; R) = R[π₁(X, x)]`
(`TauCeti.IsDGRightModule.cohomologyGradingRepresentation`). Through the grading bridge
`C^{-q} = C_q`, it is the local system `H_q(𝓕)` for `q = -p`. -/
-- Exposed, as `TauCeti.LocalCoefficientSystem.ofRepresentation` is, so that the fibres are
-- `H^p(𝓕)` by definition downstream: maps into the DG local system of this local system are
-- given by their values in `H^p(𝓕)`.
@[expose] def cohomologyLocalSystem (p : ℤ) : LocalCoefficientSystem.{u, u, uM} R X :=
  LocalCoefficientSystem.ofRepresentation x (M.isDGRightModule.cohomologyGradingRepresentation p)

/-- Every fibre of the local system `H^p(𝓕)` is `H^p(𝓕)`. -/
@[simp]
theorem cohomologyLocalSystem_obj (p : ℤ) (y : FundamentalGroupoid X) :
    (M.cohomologyLocalSystem p).obj y = ModuleCat.of R (M.isDGRightModule.cohomologyGrading p) :=
  (rfl)

/-- The monodromy of the local system `H^p(𝓕)` at the basepoint is the action of the fundamental
group on `H^p(𝓕)`. -/
@[simp]
theorem monodromyRepresentation_cohomologyLocalSystem (p : ℤ) :
    LocalCoefficientSystem.monodromyRepresentation (M.cohomologyLocalSystem p) x =
      M.isDGRightModule.cohomologyGradingRepresentation p :=
  LocalCoefficientSystem.monodromyRepresentation_ofRepresentation x _

/-- **The fibre of the local system `H^p(𝓕)` is `H^p(𝓕)` as a representation**: the identity of
`H^p(𝓕)`, as an equivalence from the monodromy representation of `cohomologyLocalSystem M p` at
the basepoint to the action of the fundamental group on `H^p(𝓕)`. This is the identification
through which statements about classical local systems with fibre `H^p(𝓕)`, such as
`TauCeti.TwistingCocycle.symm_indexCohomologyD_apply`, apply to `cohomologyLocalSystem M p`. -/
def cohomologyLocalSystemMonodromyEquiv (p : ℤ) :
    (LocalCoefficientSystem.monodromyRepresentation (M.cohomologyLocalSystem p) x).Equiv
      (M.isDGRightModule.cohomologyGradingRepresentation p) :=
  .mk (LinearEquiv.refl R (M.isDGRightModule.cohomologyGrading p)) fun g ↦
    LinearMap.ext fun v ↦ LinearMap.congr_fun
      (DFunLike.congr_fun (M.monodromyRepresentation_cohomologyLocalSystem p) g) v

/-- `cohomologyLocalSystemMonodromyEquiv` is the identity of `H^p(𝓕)`. -/
@[simp]
theorem coe_cohomologyLocalSystemMonodromyEquiv_apply (p : ℤ)
    (v : (M.cohomologyLocalSystem p).obj (FundamentalGroupoid.mk x)) :
    Subtype.val (M.cohomologyLocalSystemMonodromyEquiv p v) = Subtype.val v :=
  (rfl)

/-- The zero of the DG local system of `cohomologyLocalSystem M p` is the zero of `H^p(𝓕)`. -/
@[simp]
theorem coe_zero_cohomologyLocalSystem (p : ℤ) :
    Subtype.val (0 : classicalDGLocalSystem x (M.cohomologyLocalSystem p)) = 0 :=
  -- The fibre of the classical DG local system is `H^p(𝓕)`, with its zero, by definition.
  (rfl)

/-- The sum in the DG local system of `cohomologyLocalSystem M p` is the sum in `H^p(𝓕)`. -/
@[simp]
theorem coe_add_cohomologyLocalSystem (p : ℤ)
    (v v' : classicalDGLocalSystem x (M.cohomologyLocalSystem p)) :
    Subtype.val (v + v') = Subtype.val v + Subtype.val v' :=
  -- The fibre of the classical DG local system is `H^p(𝓕)`, with its addition, by definition.
  (rfl)

/-- **The chains act on `H^p(𝓕)` through the homology of `𝓕`**: a chain `a` acts on the DG local
system of `cohomologyLocalSystem M p`, whose elements are those of `H^p(𝓕)`, as the class of its
image in the group ring acts on `H(𝓕)`. -/
theorem coe_op_smul_cohomologyLocalSystem (p : ℤ) (a : loopChainAlgebra X x R)
    (v : classicalDGLocalSystem x (M.cohomologyLocalSystem p)) :
    Subtype.val (op a • v) =
      (M.isDGRightModule.cohomologyAction
        (groupAlgebraToLoopChainCohomology X x R (loopChainToGroupAlgebra X x R a))).unop
        (Subtype.val v) := by
  rw [IsDGRightModule.cohomologyAction_groupAlgebraToLoopChainCohomology]
  -- A chain acts on the classical DG local system by `classicalAction` on its fibre, and
  -- `cohomologyLocalSystemMonodromyEquiv` is the identity, both by definition.
  exact M.isDGRightModule.coe_apply_classicalAction_op (M.cohomologyLocalSystemMonodromyEquiv p) a v

/-- The local system `H^p(𝓕)` is zero exactly when `H^p(𝓕) = 0`. -/
theorem isZero_cohomologyLocalSystem_iff (p : ℤ) :
    IsZero (M.cohomologyLocalSystem p) ↔ M.isDGRightModule.cohomologyGrading p = ⊥ := by
  rw [Functor.isZero_iff]
  simp_rw [cohomologyLocalSystem_obj, ModuleCat.isZero_of_iff_subsingleton,
    Submodule.subsingleton_iff_eq_bot]
  exact ⟨fun h ↦ h (FundamentalGroupoid.mk x), fun h _ ↦ h⟩

/-! #### Functoriality -/

variable {M} {N P : DGLocalSystem.{uM} X x R}

/-- **The morphism of local systems of homology** `H^p(f) : H^p(𝓕) ⟶ H^p(𝓖)` induced by a
morphism `f` of DG local systems: on every fibre it is the map induced by `f` on `H^p`. -/
def cohomologyLocalSystemMap (f : M ⟶ N) (p : ℤ) :
    M.cohomologyLocalSystem p ⟶ N.cohomologyLocalSystem p :=
  LocalCoefficientSystem.ofRepresentationMap x (cohomologyGradingIntertwiningMap f p)

/-- On every fibre, `H^p(f)` is the map induced by `f` on `H^p`. -/
@[simp]
theorem cohomologyLocalSystemMap_app_apply (f : M ⟶ N) (p : ℤ) (y : FundamentalGroupoid X)
    (v : M.isDGRightModule.cohomologyGrading p) :
    ((cohomologyLocalSystemMap f p).app y).hom v = DGRightModuleHom.cohomologyGradingMap f p v :=
  (LocalCoefficientSystem.ofRepresentationMap_app_apply x _ y v).trans
    (cohomologyGradingIntertwiningMap_apply f p v)

@[simp]
theorem cohomologyLocalSystemMap_id (p : ℤ) :
    cohomologyLocalSystemMap (𝟙 M) p = 𝟙 (M.cohomologyLocalSystem p) := by
  rw [cohomologyLocalSystemMap, cohomologyGradingIntertwiningMap_id]
  exact LocalCoefficientSystem.ofRepresentationMap_id x

@[simp]
theorem cohomologyLocalSystemMap_comp (f : M ⟶ N) (g : N ⟶ P) (p : ℤ) :
    cohomologyLocalSystemMap (f ≫ g) p =
      cohomologyLocalSystemMap f p ≫ cohomologyLocalSystemMap g p := by
  rw [cohomologyLocalSystemMap, cohomologyGradingIntertwiningMap_comp]
  exact LocalCoefficientSystem.ofRepresentationMap_comp x _ _

variable (R x) in
/-- **The local system of homology in degree `p`, as a functor** from DG local systems on a
path-connected space to classical local systems: `𝓕 ↦ H^p(𝓕)`. -/
-- Exposed so that its values are `cohomologyLocalSystem` by definition downstream.
@[expose] def cohomologyLocalSystemFunctor (p : ℤ) :
    DGLocalSystem.{uM} X x R ⥤ LocalCoefficientSystem.{u, u, uM} R X where
  obj M := M.cohomologyLocalSystem p
  map f := cohomologyLocalSystemMap f p
  map_id _ := cohomologyLocalSystemMap_id p
  map_comp f g := cohomologyLocalSystemMap_comp f g p

@[simp]
theorem cohomologyLocalSystemFunctor_obj (p : ℤ) :
    (cohomologyLocalSystemFunctor R x p).obj M = M.cohomologyLocalSystem p :=
  (rfl)

@[simp]
theorem cohomologyLocalSystemFunctor_map (f : M ⟶ N) (p : ℤ) :
    (cohomologyLocalSystemFunctor R x p).map f = cohomologyLocalSystemMap f p :=
  (rfl)

/-- **A quasi-isomorphism induces an isomorphism of the local systems of homology** in every
degree. -/
theorem isIso_cohomologyLocalSystemMap {f : M ⟶ N} (hf : IsQuasiIso f) (p : ℤ) :
    IsIso (cohomologyLocalSystemMap f p) := by
  have (y : FundamentalGroupoid X) : IsIso ((cohomologyLocalSystemMap f p).app y) := by
    have e : ⇑(ConcreteCategory.hom ((cohomologyLocalSystemMap f p).app y)) =
        ⇑(DGRightModuleHom.cohomologyGradingMap f p) :=
      funext fun v ↦ cohomologyLocalSystemMap_app_apply f p y v
    rw [ConcreteCategory.isIso_iff_bijective, e]
    exact DGRightModuleHom.IsQuasiIso.bijective_cohomologyGradingMap hf p
  exact NatIso.isIso_of_isIso_app _

end DGRightModuleCat

end HomologyLocalSystem

end TauCeti
