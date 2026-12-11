/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Derived.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Truncation
public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Full
public import TauCeti.AlgebraicTopology.DGLocalSystem.SecondPage
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation

/-!
# DG local systems with homology in degree zero

Let `𝓕` be a DG local system on a path-connected pointed space `(X, x)`, a right DG module over
the chains `C_*(Ω_x X; R)` on the Moore loops. Suppose its homology is concentrated in degree
zero. Then `𝓕` is quasi-isomorphic to a classical local system, namely its homology `H₀(𝓕)`
with the action of `π₁(X, x)` through `H₀(Ω_x X; R) = R[π₁(X, x)]`. The DG local system itself
need not be concentrated in degree zero: the DG local system `C_*(F')` of a covering map is in
general nonzero in positive degrees, while its homology is the permutation module of the fibre in
degree zero.

Through the grading bridge `C^{-q} = C_q`, homological degree `q` is cohomological degree `-q`.

* **The local system of homology.** The homology `H^0(𝓕)` with the action of the fundamental
  group is a classical local system (`TauCeti.DGRightModuleCat.cohomologyLocalSystem`, in
  `DGLocalSystem/SecondPage.lean`), on whose DG local system a chain acts as the class of its image
  in the group ring acts on `H(𝓕)` (`TauCeti.DGRightModuleCat.coe_op_smul_cohomologyLocalSystem`).
* **The comparison map.** The chains are concentrated in nonpositive cohomological degrees, so the
  canonical truncation `τ^{≤ 0} 𝓕` is a sub-DG module (`TauCeti.DGRightModuleCat.truncLE`). Its
  elements of degree `0` are the cycles of degree `0`. Sending an element of `τ^{≤ 0} 𝓕` to the
  class of its component of degree `0` is a morphism of DG local systems from `τ^{≤ 0} 𝓕` to the
  DG local system of `H^0(𝓕)` (`TauCeti.DGRightModuleCat.truncLEZeroToClassical`). Chains of
  positive dimension lower degrees, and a `0`-chain acts on the class of a cycle of degree `0`
  through its image in the group ring.
* **Quasi-isomorphisms.** When `H^p(𝓕) = 0` for `p < 0`, this morphism is a quasi-isomorphism
  (`TauCeti.DGRightModuleCat.isQuasiIso_truncLEZeroToClassical`). When moreover `H^p(𝓕) = 0` for
  `p > 0`, the inclusion `τ^{≤ 0} 𝓕 → 𝓕` is one too
  (`TauCeti.DGRightModuleCat.isQuasiIso_ιTruncLE`).
  So a DG local system with homology in degree zero is isomorphic in the derived category to the
  DG local system of the classical local system `H^0(𝓕)`
  (`TauCeti.DGRightModuleCat.derivedIsoClassicalDGLocalSystem`).
* **Naturality.** The comparison is natural in `𝓕`: it is a natural transformation from the
  canonical truncation to the DG local system of `H^0`
  (`TauCeti.DGRightModuleCat.truncLEZeroToClassicalNatTrans`).
* **Classical local systems.** The DG local system of a classical local system `L` is its own
  truncation `τ^{≤ 0}` and has homology only in degree zero, so the comparison makes `L` its own
  local system of homology in degree zero: `L ≅ H^0(L)`, naturally in `L`
  (`TauCeti.classicalDGLocalSystemCohomologyIso`).
* **Twisted homology.** Twisted complexes turn quasi-isomorphisms of coefficients into
  quasi-isomorphisms (`TauCeti.TwistingCocycle.quasiIso_twistedCochainComplexMap`). So for every
  twisting cocycle `m` with values in `C_*(Ω_x X; R)`, such as the Barraud–Cornea cocycle of a
  Morse function, the homology of the twisted complex `𝓕 ⊗ ⟨P⟩` is the homology of the twisted
  complex with coefficients in the classical local system `H^0(𝓕)`
  (`TauCeti.DGRightModuleCat.twistedHomologyIsoClassical`). Composed with
  `TauCeti.classicalTwistedHomologyIso`, it is the homology of the complex of the group ring module
  `H^0(𝓕)` twisted by the image of `m` in `R[π₁(X, x)]`. This is the form in which twisted
  homology with such coefficients is compared with homology with local coefficients in `H₀(𝓕)`.

## Main definitions

* `TauCeti.DGRightModuleCat.truncLEZeroToClassical`: the morphism from `τ^{≤ 0} 𝓕` to the DG local
  system of `H^0(𝓕)`.
* `TauCeti.DGRightModuleCat.derivedIsoClassicalDGLocalSystem`: a DG local system with homology in
  degree zero is isomorphic in the derived category to the DG local system of its homology.
* `TauCeti.DGRightModuleCat.twistedHomologyIsoClassical`: its twisted homology is twisted homology
  with classical coefficients.
* `TauCeti.DGRightModuleCat.truncLEZeroToClassicalNatTrans`: the comparison `τ^{≤ 0} 𝓕 ⟶ H^0(𝓕)`,
  natural in `𝓕`.
* `TauCeti.classicalDGLocalSystemCohomologyIso`: a classical local system is naturally isomorphic
  to its local system of homology in degree zero.

## Main results

* `TauCeti.DGRightModuleCat.isQuasiIso_truncLEZeroToClassical`: the morphism from `τ^{≤ 0} 𝓕` is a
  quasi-isomorphism when the homology of `𝓕` vanishes in positive homological degrees.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2 and 7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.3.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §1.2 (truncations).
-/

public section

noncomputable section

open CategoryTheory MulOpposite DirectSum

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {x : X}

namespace DGRightModuleCat

/-! ### The degree-zero component of the action -/

section Component

variable {M : DGLocalSystem.{w} X x R}

/-- A chain acts on a homogeneous element of nonpositive degree, as far as the component of degree
`0` is concerned, through its `0`-dimensional part. -/
private theorem decompose_op_smul_zero_of_mem (a : loopChainAlgebra X x R) {q : ℤ} (hq : q ≤ 0)
    {y : M} (hy : y ∈ M.grading q) :
    (decompose M.grading (op a • y) 0 : M) =
      op (cubicalChainLof (MooreLoopSpace X x) R 0 (a 0)) • (decompose M.grading y 0 : M) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    have hmem : op (DirectSum.of _ n c : loopChainAlgebra X x R) • y ∈ M.grading (q + -(n : ℤ)) :=
      op_smul_mem_of_mem_graded (by
        rw [← DirectSum.lof_eq_of R]
        exact cubicalChainLof_mem _ _ c) hy
    by_cases hn : n = 0
    · subst hn
      by_cases hq0 : q = 0
      · subst hq0
        rw [decompose_of_mem_same _ (by simpa using hmem), decompose_of_mem_same _ hy,
          DirectSum.of_eq_same, cubicalChainLof, DirectSum.lof_eq_of]
      · rw [decompose_of_mem_ne _ hmem (by omega), decompose_of_mem_ne _ hy hq0, smul_zero]
    · rw [decompose_of_mem_ne _ hmem (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn),
        map_zero, op_zero, zero_smul]
  | add a b ha hb =>
    simp only [MulOpposite.op_add, add_smul, decompose_add, DirectSum.add_apply, Submodule.coe_add,
      ha, hb, map_add]

/-- A chain acts on an element whose components of positive degree vanish, as far as the component
of degree `0` is concerned, through its `0`-dimensional part. -/
private theorem decompose_op_smul_zero (a : loopChainAlgebra X x R) {y : M}
    (hy : ∀ p, 0 < p → (decompose M.grading y p : M) = 0) :
    (decompose M.grading (op a • y) 0 : M) =
      op (cubicalChainLof (MooreLoopSpace X x) R 0 (a 0)) • (decompose M.grading y 0 : M) := by
  classical
  conv_lhs => rw [← sum_support_decompose M.grading y]
  rw [Finset.smul_sum, coe_decompose_sum]
  refine (Finset.sum_eq_single 0 (fun q _ hq ↦ ?_) fun h0 ↦ ?_).trans ?_
  · rcases lt_or_gt_of_ne hq with hlt | hgt
    · rw [decompose_op_smul_zero_of_mem a hlt.le (SetLike.coe_mem _),
        decompose_of_mem_ne _ (SetLike.coe_mem _) hq, smul_zero]
    · rw [hy q hgt, smul_zero, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  · rw [DFinsupp.notMem_support_iff.1 h0, ZeroMemClass.coe_zero, smul_zero, decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero]
  · rw [decompose_op_smul_zero_of_mem a le_rfl (SetLike.coe_mem _),
      decompose_of_mem_same _ (SetLike.coe_mem _)]

end Component

/-! ### The comparison with the homology in degree zero -/

section Comparison

variable (M : DGLocalSystem.{w} X x R)

/-- The component of degree `0` of an element of `τ^{≤ 0} 𝓕`, a cycle. -/
private def truncLEZeroCycle
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) : M.isDGRightModule.cycles :=
  ⟨(decompose M.grading (M.truncLEEquiv _ 0 y : M) 0 : M),
    M.isDGRightModule.mem_cycles.2 (mem_truncLESubmodule.1 (M.truncLEEquiv _ 0 y).property).2⟩

private theorem coe_truncLEZeroCycle
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    (truncLEZeroCycle M y : M) = (decompose M.grading (M.truncLEEquiv _ 0 y : M) 0 : M) :=
  (rfl)

private theorem truncLEZeroCycle_add
    (y y' : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    truncLEZeroCycle M (y + y') = truncLEZeroCycle M y + truncLEZeroCycle M y' :=
  Subtype.ext <| by
    simp only [Submodule.coe_add, coe_truncLEZeroCycle, map_add, decompose_add,
      DirectSum.add_apply]

private theorem truncLEZeroCycle_op_smul (a : loopChainAlgebra X x R)
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    truncLEZeroCycle M (op a • y) =
      op (⟨cubicalChainLof (MooreLoopSpace X x) R 0 (a 0),
        (loopChain_isDGAlgebra X x R).mem_cycles.mpr (cubicalChainDifferential_lof_zero _ _ _)⟩ :
          (loopChain_isDGAlgebra X x R).cycles) • truncLEZeroCycle M y :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, IsDGAlgebra.cycles_op_smul_def, coe_truncLEZeroCycle,
      coe_truncLEZeroCycle, map_smul, Submodule.coe_smul,
      decompose_op_smul_zero a (mem_truncLESubmodule.1 (M.truncLEEquiv _ 0 y).property).1]

/-- The component of degree `0` of the differential of an element of `τ^{≤ 0} 𝓕` is a boundary. -/
private theorem truncLEZeroCycle_differential_mem_boundaries
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    truncLEZeroCycle M ((M.truncLE _ 0).differential y) ∈ M.isDGRightModule.boundaries :=
  M.isDGRightModule.mem_boundaries.2 ⟨(decompose M.grading (M.truncLEEquiv _ 0 y : M) (-1) : M), by
    rw [coe_truncLEZeroCycle, coe_truncLEEquiv_differential, M.isDGRightModule.map_decompose,
      neg_add_cancel]⟩

variable [PathConnectedSpace X]

/-- The class in `H^0(𝓕)` of the component of degree `0` of an element of `τ^{≤ 0} 𝓕`, as an
element of the DG local system of `H^0(𝓕)`. -/
private def truncLEZeroClass
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    classicalDGLocalSystem x (M.cohomologyLocalSystem 0) :=
  (⟨Submodule.Quotient.mk (truncLEZeroCycle M y),
    M.isDGRightModule.quotientMk_mem_cohomologyGrading (SetLike.coe_mem _)⟩ :
    M.isDGRightModule.cohomologyGrading 0)

private theorem coe_truncLEZeroClass
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    Subtype.val (truncLEZeroClass M y) = Submodule.Quotient.mk (truncLEZeroCycle M y) :=
  (rfl)

private theorem truncLEZeroClass_add
    (y y' : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    truncLEZeroClass M (y + y') = truncLEZeroClass M y + truncLEZeroClass M y' :=
  Subtype.ext <| by
    simp only [coe_add_cohomologyLocalSystem, coe_truncLEZeroClass, truncLEZeroCycle_add,
      Submodule.Quotient.mk_add]

private theorem truncLEZeroClass_op_smul (a : loopChainAlgebra X x R)
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    truncLEZeroClass M (op a • y) = op a • truncLEZeroClass M y := by
  refine Subtype.ext ?_
  rw [coe_op_smul_cohomologyLocalSystem, coe_truncLEZeroClass, coe_truncLEZeroClass,
    loopChainToGroupAlgebra_apply, groupAlgebraToLoopChainCohomology_loopZeroChainToGroupAlgebra,
    IsDGRightModule.cohomologyAction_mk_quotientMk, truncLEZeroCycle_op_smul]

private theorem truncLEZeroClass_eq_zero_of_mem {q : ℤ} (hq : q ≠ 0)
    {y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0}
    (hy : y ∈ (M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0).grading q) :
    truncLEZeroClass M y = 0 := by
  rw [mem_truncLE_grading] at hy
  refine Subtype.ext ?_
  rw [coe_truncLEZeroClass, coe_zero_cohomologyLocalSystem,
    show truncLEZeroCycle M y = 0 from
      Subtype.ext ((coe_truncLEZeroCycle M y).trans (decompose_of_mem_ne _ hy hq)),
    Submodule.Quotient.mk_zero]

private theorem truncLEZeroClass_differential
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    truncLEZeroClass M ((M.truncLE _ 0).differential y) = 0 :=
  Subtype.ext <| by
    rw [coe_truncLEZeroClass, coe_zero_cohomologyLocalSystem,
      IsDGRightModule.quotientMk_eq_zero_iff]
    exact truncLEZeroCycle_differential_mem_boundaries M y

/-- **The comparison of `τ^{≤ 0} 𝓕` with its homology in degree zero**: the morphism of DG local
systems from the canonical truncation `τ^{≤ 0} 𝓕` to the DG local system of the classical local
system `H^0(𝓕)`, sending an element to the class of its component of degree `0`. -/
def truncLEZeroToClassical :
    M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0 ⟶
      classicalDGLocalSystem x (M.cohomologyLocalSystem 0) where
  toFun := truncLEZeroClass M
  map_add' := truncLEZeroClass_add M
  map_smul' c y := by
    obtain ⟨a, rfl⟩ := op_surjective c
    exact truncLEZeroClass_op_smul M a y
  map_mem' {q y} hy := by
    -- The grading of the classical DG local system is the trivial grading of its fibre.
    exact (mem_trivialGrading_iff R ((M.cohomologyLocalSystem 0).obj (FundamentalGroupoid.mk x))).2
      (or_iff_not_imp_left.2 fun hq ↦ truncLEZeroClass_eq_zero_of_mem M hq hy)
  map_d' y := by
    rw [classicalDGLocalSystem_differential, LinearMap.zero_apply]
    exact (truncLEZeroClass_differential M y).symm

/-- The comparison sends an element of `τ^{≤ 0} 𝓕` to the class of its component of degree `0`. -/
@[simp]
theorem coe_truncLEZeroToClassical_apply
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    Subtype.val (M.truncLEZeroToClassical y) =
      Submodule.Quotient.mk ⟨(decompose M.grading (M.truncLEEquiv _ 0 y : M) 0 : M),
        M.isDGRightModule.mem_cycles.2
          (mem_truncLESubmodule.1 (M.truncLEEquiv _ 0 y).property).2⟩ :=
  (rfl)

/-- The comparison sends a cycle of degree `0`, an element of `τ^{≤ 0} 𝓕`, to its class. -/
theorem coe_truncLEZeroToClassical_truncLEEquiv_symm_apply {z : M} (hz : z ∈ M.grading 0)
    (hdz : M.differential z = 0) :
    Subtype.val (M.truncLEZeroToClassical ((M.truncLEEquiv _ 0).symm
        ⟨z, mem_truncLESubmodule_of_differential_eq_zero hz hdz⟩)) =
      Submodule.Quotient.mk ⟨z, M.isDGRightModule.mem_cycles.2 hdz⟩ := by
  rw [coe_truncLEZeroToClassical_apply]
  congr 1
  exact Subtype.ext (by rw [LinearEquiv.apply_symm_apply]; exact decompose_of_mem_same _ hz)

/-- **The comparison of `τ^{≤ 0} 𝓕` with `H^0(𝓕)` is a quasi-isomorphism when the homology of `𝓕`
vanishes in negative cohomological degrees**, that is, in positive homological degrees. -/
theorem isQuasiIso_truncLEZeroToClassical
    (hM : ∀ p < 0, M.isDGRightModule.cohomologyGrading p = ⊥) :
    IsQuasiIso M.truncLEZeroToClassical := by
  classical
  rw [IsQuasiIso, DGRightModuleHom.isQuasiIso_iff_forall_exists]
  intro ξ v hξ hfξ
  have hfξ' : M.truncLEZeroToClassical ξ = 0 :=
    hfξ.trans (by rw [classicalDGLocalSystem_differential, LinearMap.zero_apply])
  have hτ := mem_truncLESubmodule.1 (M.truncLEEquiv _ 0 ξ).property
  have hdξ : M.differential (M.truncLEEquiv _ 0 ξ : M) = 0 := by
    rw [← coe_truncLEEquiv_differential, hξ, map_zero, ZeroMemClass.coe_zero]
  -- Every component of `ξ` bounds in `𝓕`: above degree `0` it vanishes, below it is a cycle in a
  -- degree without homology, and in degree `0` its class is the image of `ξ`, which vanishes.
  have hcomp (p : ℤ) : (decompose M.grading (M.truncLEEquiv _ 0 ξ : M) p : M) ∈
      LinearMap.range M.differential := by
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · exact M.isDGRightModule.mem_range_of_cohomologyGrading_eq_bot (hM p hp) (SetLike.coe_mem _)
        (M.isDGRightModule.map_decompose_eq_zero hdξ p)
    · have h0 : Subtype.val (M.truncLEZeroToClassical ξ) = 0 := by
        rw [hfξ', coe_zero_cohomologyLocalSystem]
      rw [coe_truncLEZeroToClassical_apply, IsDGRightModule.quotientMk_eq_zero_iff,
        IsDGRightModule.mem_boundaries] at h0
      exact h0
    · rw [hτ.1 p hp]
      exact zero_mem _
  choose w hw using hcomp
  -- So `ξ` bounds in `𝓕`, hence in `τ^{≤ 0} 𝓕`.
  have hb : (Submodule.Quotient.mk ⟨ξ, (M.truncLE _ 0).isDGRightModule.mem_cycles.2 hξ⟩ :
      (M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0).isDGRightModule.Cohomology) = 0 := by
    refine injective_cohomologyMap_ιTruncLE 0 ?_
    rw [map_zero, DGRightModuleHom.cohomologyMap_mk, IsDGRightModule.quotientMk_eq_zero_iff,
      IsDGRightModule.mem_boundaries, DGRightModuleHom.cyclesMap_apply_coe, ιTruncLE_apply]
    refine ⟨∑ p ∈ (decompose M.grading (M.truncLEEquiv _ 0 ξ : M)).support, w p, ?_⟩
    rw [map_sum]
    simp_rw [hw]
    exact sum_support_decompose M.grading _
  rw [IsDGRightModule.quotientMk_eq_zero_iff, IsDGRightModule.mem_boundaries] at hb
  obtain ⟨u₀, hu₀⟩ := hb
  -- Correct a primitive `u₀` of `ξ` by a cycle of degree `0` whose class is `v - f u₀`.
  obtain ⟨z, hz, hzv⟩ := M.isDGRightModule.mem_cohomologyGrading.1
    (Subtype.property (v - M.truncLEZeroToClassical u₀))
  have hdz : M.differential (z : M) = 0 := M.isDGRightModule.mem_cycles.1 z.property
  let z' := (M.truncLEEquiv (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0).symm
    ⟨z, mem_truncLESubmodule_of_differential_eq_zero hz hdz⟩
  have hdz' : (M.truncLE _ 0).differential z' = 0 :=
    (M.truncLEEquiv _ 0).injective <| Subtype.ext <| by
      rw [coe_truncLEEquiv_differential, LinearEquiv.apply_symm_apply, map_zero,
        ZeroMemClass.coe_zero]
      exact hdz
  have hfz' : M.truncLEZeroToClassical z' = v - M.truncLEZeroToClassical u₀ :=
    Subtype.ext ((coe_truncLEZeroToClassical_truncLEEquiv_symm_apply M hz hdz).trans hzv)
  refine ⟨u₀ + z', 0, ?_, ?_⟩
  · rw [map_add, hdz', add_zero]
    exact hu₀
  · rw [map_zero, add_zero, map_add, hfz', add_sub_cancel]

/-! ### DG local systems with homology in degree zero -/

/-- **A DG local system with homology in degree zero is classical in the derived category**: if
the homology of `𝓕` vanishes outside degree `0`, the inclusion of `τ^{≤ 0} 𝓕` and the comparison
with `H^0(𝓕)` are quasi-isomorphisms, so `𝓕` is isomorphic in the derived category to the DG local
system of the classical local system `H^0(𝓕)`. -/
def derivedIsoClassicalDGLocalSystem
    (hM : ∀ p ≠ 0, M.isDGRightModule.cohomologyGrading p = ⊥) :
    (DerivedCategory.Q (loopChain_isDGAlgebra X x R)).obj M ≅
      (DerivedCategory.Q (loopChain_isDGAlgebra X x R)).obj
        (classicalDGLocalSystem x (M.cohomologyLocalSystem 0)) :=
  haveI := (DerivedCategory.isIso_Q_map_iff_isQuasiIso _ _).2
    (M.isQuasiIso_ιTruncLE (h𝒜 := fun _ ↦ cubicalChainGrading_eq_bot _ _) (m := 0)
      fun p hp ↦ hM p hp.ne')
  haveI := (DerivedCategory.isIso_Q_map_iff_isQuasiIso _ _).2
    (M.isQuasiIso_truncLEZeroToClassical fun p hp ↦ hM p hp.ne)
  (asIso ((DerivedCategory.Q _).map
      (M.ιTruncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0))).symm ≪≫
    asIso ((DerivedCategory.Q _).map M.truncLEZeroToClassical)

/-- The isomorphism `derivedIsoClassicalDGLocalSystem` is induced by the zigzag
`𝓕 ← τ^{≤ 0} 𝓕 → H^0(𝓕)`. -/
@[reassoc]
theorem Q_map_ιTruncLE_comp_derivedIsoClassicalDGLocalSystem_hom
    (hM : ∀ p ≠ 0, M.isDGRightModule.cohomologyGrading p = ⊥) :
    (DerivedCategory.Q _).map (M.ιTruncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) ≫
        (M.derivedIsoClassicalDGLocalSystem hM).hom =
      (DerivedCategory.Q _).map M.truncLEZeroToClassical := by
  simp [derivedIsoClassicalDGLocalSystem]

variable {P : Type*} [Fintype P] {ind : P → ℤ} (m : LoopTwistingCocycle X x R P ind)

/-- **Twisted homology with coefficients with homology in degree zero is twisted homology with
classical coefficients**: if the homology of `𝓕` vanishes outside degree `0`, then for every
twisting cocycle `m` the homology of the twisted complex `𝓕 ⊗ ⟨P⟩` is that of the twisted complex
with coefficients in the DG local system of the classical local system `H^0(𝓕)`, through the
zigzag `𝓕 ← τ^{≤ 0} 𝓕 → H^0(𝓕)`. -/
def twistedHomologyIsoClassical (hM : ∀ p ≠ 0, M.isDGRightModule.cohomologyGrading p = ⊥)
    (q : ℤ) :
    (m.twistedCochainComplex M.differential M.isDGRightModule).homology q ≅
      (m.twistedCochainComplex 0 (isDGRightModule_fiber (M.cohomologyLocalSystem 0))).homology q :=
  haveI := m.quasiIso_twistedCochainComplexMap _ _
    (M.isQuasiIso_ιTruncLE (h𝒜 := fun _ ↦ cubicalChainGrading_eq_bot _ _) (m := 0)
      fun p hp ↦ hM p hp.ne')
  haveI := m.quasiIso_twistedCochainComplexMap _ _
    (M.isQuasiIso_truncLEZeroToClassical fun p hp ↦ hM p hp.ne)
  (isoOfQuasiIsoAt (m.twistedCochainComplexMap _ _
      (M.ιTruncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0)) q).symm ≪≫
    isoOfQuasiIsoAt (m.twistedCochainComplexMap _ _ M.truncLEZeroToClassical) q

/-- The isomorphism `twistedHomologyIsoClassical` is induced by the zigzag
`𝓕 ← τ^{≤ 0} 𝓕 → H^0(𝓕)`. -/
@[reassoc]
theorem homologyMap_twistedCochainComplexMap_ιTruncLE_comp_twistedHomologyIsoClassical_hom
    (hM : ∀ p ≠ 0, M.isDGRightModule.cohomologyGrading p = ⊥) (q : ℤ) :
    HomologicalComplex.homologyMap (m.twistedCochainComplexMap _ _
        (M.ιTruncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0)) q ≫
        (M.twistedHomologyIsoClassical m hM q).hom =
      HomologicalComplex.homologyMap
        (m.twistedCochainComplexMap _ _ M.truncLEZeroToClassical) q := by
  have := m.quasiIso_twistedCochainComplexMap _ _
    (M.isQuasiIso_ιTruncLE (h𝒜 := fun _ ↦ cubicalChainGrading_eq_bot _ _) (m := 0)
      fun p hp ↦ hM p hp.ne')
  -- The twisted complex of the classical DG local system is that of its fibre with the zero
  -- differential only by definition, so the composite is not rewritten but closed by `exact`.
  exact isoOfQuasiIsoAt_hom_inv_id_assoc _ q _

end Comparison

/-! ### The truncation comparison is natural -/

section Naturality

variable [PathConnectedSpace X] {M N : DGLocalSystem.{w} X x R}

/-- **The comparison `τ^{≤ 0} 𝓕 ⟶ H^0(𝓕)` is natural in `𝓕`**, stated on elements: the class
of the degree-zero component of `f y` is the image under `f` of the class of that of `y`. -/
theorem truncLEZeroToClassical_truncLEMap_apply (f : M ⟶ N)
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    N.truncLEZeroToClassical (truncLEMap _ f 0 y) =
      classicalDGLocalSystemMap (x := x) (cohomologyLocalSystemMap f 0)
        (M.truncLEZeroToClassical y) := by
  refine Eq.trans ?_ ((classicalDGLocalSystemMap_apply _ _).trans
    (cohomologyLocalSystemMap_app_apply f 0 _ _)).symm
  -- The values live in `H^0` of the classical DG local systems, whose carriers are `H^0(𝓕)` only
  -- by unfolding, so the comparison is assembled from the value lemmas by `Eq.trans`.
  refine Subtype.ext <| (coe_truncLEZeroToClassical_apply N _).trans <| Eq.trans ?_
    ((DGRightModuleHom.coe_cohomologyGradingMap_apply f 0 _).trans
      (congrArg (DGRightModuleHom.cohomologyMap f) (coe_truncLEZeroToClassical_apply M y))).symm
  rw [DGRightModuleHom.cohomologyMap_mk]
  congr 1
  refine Subtype.ext ?_
  rw [DGRightModuleHom.cyclesMap_apply_coe]
  exact (congrArg (fun z ↦ (decompose N.grading z 0 : N)) (coe_truncLEEquiv_truncLEMap f 0 y)).trans
    (map_decompose f _ 0).symm

variable (R x) in
/-- **The comparison `τ^{≤ 0} 𝓕 ⟶ H^0(𝓕)`, as a natural transformation** from the canonical
truncation to the DG local system of the local system of homology in degree zero. -/
def truncLEZeroToClassicalNatTrans :
    truncLEFunctor (loopChain_isDGAlgebra X x R) (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0 ⟶
      cohomologyLocalSystemFunctor.{u, w} R x 0 ⋙ classicalDGLocalSystemFunctor R x where
  app M := M.truncLEZeroToClassical
  -- The objects of the last `comp_apply` are named explicitly: the functor values are
  -- `classicalDGLocalSystem` only after unfolding `classicalDGLocalSystemFunctor`, and naming them
  -- unblocks the `GradedAlgebra` instance problem, as in `classicalDGLocalSystemFunctor`.
  naturality _ _ f := hom_ext fun y ↦
    ((comp_apply _ _ y).trans (truncLEZeroToClassical_truncLEMap_apply f y)).trans
      (comp_apply (N := classicalDGLocalSystem x _) (P := classicalDGLocalSystem x _) _
        (classicalDGLocalSystemMap (cohomologyLocalSystemMap f 0)) y).symm

@[simp]
theorem truncLEZeroToClassicalNatTrans_app (M : DGLocalSystem.{w} X x R) :
    (truncLEZeroToClassicalNatTrans R x).app M = M.truncLEZeroToClassical :=
  (rfl)

end Naturality

end DGRightModuleCat

/-! ### Classical local systems are their homology in degree zero -/

section Classical

open DGRightModuleCat

/-- The DG local system of a classical local system has homology only in degree zero. -/
theorem cohomologyGrading_classicalDGLocalSystem_eq_bot (L : LocalCoefficientSystem.{u, u, w} R X)
    {p : ℤ} (hp : p ≠ 0) :
    (classicalDGLocalSystem x L).isDGRightModule.cohomologyGrading p = ⊥ :=
  (classicalDGLocalSystem x L).isDGRightModule.cohomologyGrading_eq_bot_of_grading_eq_bot
    (trivialGrading_eq_bot R _ hp)

/-- The truncation `τ^{≤ 0}` of the DG local system of a classical local system is all of it. -/
instance isIso_ιTruncLE_classicalDGLocalSystem (L : LocalCoefficientSystem.{u, u, w} R X) :
    IsIso ((classicalDGLocalSystem x L).ιTruncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :=
  isIso_ιTruncLE_of_grading_eq_bot fun _ hp ↦ trivialGrading_eq_bot R _ hp.ne'

/-- The component of the inclusion `τ^{≤ 0} ⟶ 𝟭` at the DG local system of a classical local
system is an isomorphism. This is `isIso_ιTruncLE_classicalDGLocalSystem` in the form met through
the functors: instance search does not unfold `ιTruncLENatTrans` or
`classicalDGLocalSystemFunctor`, so it does not find that instance here. -/
instance isIso_ιTruncLENatTrans_app_classicalDGLocalSystemFunctor_obj
    (L : LocalCoefficientSystem.{u, u, w} R X) :
    IsIso ((ιTruncLENatTrans (loopChain_isDGAlgebra X x R) (fun _ ↦ cubicalChainGrading_eq_bot _ _)
      0).app ((classicalDGLocalSystemFunctor R x).obj L)) :=
  isIso_ιTruncLE_classicalDGLocalSystem L

variable [PathConnectedSpace X]

/-- The comparison `L ⟶ H^0(L)` of a classical local system with the local system of homology of
its DG local system, the preimage of the zigzag `L ≅ τ^{≤ 0} L ⟶ H^0(L)`. -/
private def unitMap (L : LocalCoefficientSystem.{u, u, w} R X) :
    L ⟶ (cohomologyLocalSystemFunctor R x 0).obj ((classicalDGLocalSystemFunctor R x).obj L) :=
  (classicalDGLocalSystemFunctor R x).preimage
    (inv ((ιTruncLENatTrans (loopChain_isDGAlgebra X x R) (fun _ ↦ cubicalChainGrading_eq_bot _ _)
      0).app ((classicalDGLocalSystemFunctor R x).obj L)) ≫
      (truncLEZeroToClassicalNatTrans R x).app ((classicalDGLocalSystemFunctor R x).obj L))

private theorem map_unitMap (L : LocalCoefficientSystem.{u, u, w} R X) :
    (classicalDGLocalSystemFunctor R x).map (unitMap L) =
      inv ((ιTruncLENatTrans (loopChain_isDGAlgebra X x R)
        (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0).app
          ((classicalDGLocalSystemFunctor R x).obj L)) ≫
        (truncLEZeroToClassicalNatTrans R x).app ((classicalDGLocalSystemFunctor R x).obj L) :=
  Functor.map_preimage _ _

private theorem isIso_unitMap (L : LocalCoefficientSystem.{u, u, w} R X) :
    IsIso (unitMap (x := x) L) := by
  have hq : IsQuasiIso ((classicalDGLocalSystemFunctor R x).map (unitMap (x := x) L)) := by
    rw [map_unitMap]
    exact IsQuasiIso.comp (isQuasiIso_of_isIso _) (isQuasiIso_truncLEZeroToClassical _
      fun p hp ↦ cohomologyGrading_classicalDGLocalSystem_eq_bot L hp.ne)
  have : IsIso ((classicalDGLocalSystemFunctor R x).map (unitMap (x := x) L)) :=
    isIso_of_bijective _ (IsQuasiIso.bijective_of_differential_eq_zero hq
      (classicalDGLocalSystem_differential (x := x) L)
      (classicalDGLocalSystem_differential (x := x) ((cohomologyLocalSystemFunctor R x 0).obj
        ((classicalDGLocalSystemFunctor R x).obj L))))
  exact isIso_of_reflects_iso _ (classicalDGLocalSystemFunctor R x)

private theorem unitMap_naturality {L L' : LocalCoefficientSystem.{u, u, w} R X} (f : L ⟶ L') :
    f ≫ unitMap L' = unitMap L ≫
      (classicalDGLocalSystemFunctor R x ⋙ cohomologyLocalSystemFunctor R x 0).map f := by
  have hι := (ιTruncLENatTrans (loopChain_isDGAlgebra X x R)
    (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0).naturality
      ((classicalDGLocalSystemFunctor R x).map f)
  rw [Functor.id_map] at hι
  refine (classicalDGLocalSystemFunctor R x).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, map_unitMap, map_unitMap, Category.assoc,
    IsIso.eq_inv_comp, ← Category.assoc, ← hι, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (truncLEZeroToClassicalNatTrans R x).naturality ((classicalDGLocalSystemFunctor R x).map f)

variable (R x) in
/-- **A classical local system is its own local system of homology in degree zero**: on a
path-connected space, `L ≅ H^0(L)` naturally in `L`, where `H^0(L)` is the local system of
homology in degree zero of the DG local system of `L`. Its image in DG local systems is the
zigzag `L ≅ τ^{≤ 0} L ⟶ H^0(L)`
(`TauCeti.ιTruncLE_comp_map_classicalDGLocalSystemCohomologyIso_hom_app`). -/
def classicalDGLocalSystemCohomologyIso :
    𝟭 (LocalCoefficientSystem.{u, u, w} R X) ≅
      classicalDGLocalSystemFunctor R x ⋙ cohomologyLocalSystemFunctor R x 0 :=
  NatIso.ofComponents (fun L ↦ haveI := isIso_unitMap (x := x) L; asIso (unitMap L))
    fun f ↦ unitMap_naturality f

/-- The image of the comparison `L ≅ H^0(L)` in DG local systems is the zigzag
`L ≅ τ^{≤ 0} L ⟶ H^0(L)`: preceded by the inclusion of `τ^{≤ 0} L`, it is the comparison
`τ^{≤ 0} L ⟶ H^0(L)`. -/
theorem ιTruncLE_comp_map_classicalDGLocalSystemCohomologyIso_hom_app
    (L : LocalCoefficientSystem.{u, u, w} R X) :
    (classicalDGLocalSystem x L).ιTruncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0 ≫
        (classicalDGLocalSystemFunctor R x).map
          ((classicalDGLocalSystemCohomologyIso R x).hom.app L) =
      (classicalDGLocalSystem x L).truncLEZeroToClassical :=
  (IsIso.eq_inv_comp _).1 (map_unitMap L)

end Classical

end TauCeti
