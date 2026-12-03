/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.E2

/-!
# The row-finite classical complex on the cohomology of a DG module

Let `m` be a one-sided row-finite twisting cocycle on an arbitrary graded set of generators `P`,
with values in a DG algebra `A`, and let `ℳ` be a DG right `A`-module. The second page of the
index spectral sequence of the row-finite twisted complex is the homology of the classical complex
`TauCeti.RowFiniteTwistingCocycle.indexClassicalComplex`, whose terms are direct sums of the
cohomology of `shiftedModuleComplex hM q`, a reindexing of the complex of `ℳ`, and whose entries
are the actions of the cycles `m x y` of degree zero. The cohomology of `shiftedModuleComplex hM p`
in degree `n` is the piece `H^{n + p}(ℳ)` of the intrinsic cohomology `H(ℳ)` of the module
(`TauCeti.shiftedModuleComplexHomologyEquiv`).

This file computes the classical complex under these identifications, as
`TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Classical` does for finitely many
generators. The entry between generators `x` and `y` in coefficient degree `k` is `(-1)^k` times
the action on `H^k(ℳ)` of the class of `m x y` in `H⁰(A)`
(`TauCeti.RowFiniteTwistingCocycle.shiftedModuleComplexHomologyEquiv_indexClassicalEntry`).

These identifications assemble into an isomorphism of complexes. The complex
`TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplex` has in degree `q` the finitely supported
families indexed by the generators of index `q` with values in `H^k(ℳ)`, and as differential the
matrix of the endomorphisms `(-1)^k [m x y]` of `H^k(ℳ)`. Each row of the cocycle is finite, so a
family supported at one generator goes to a finitely supported family
(`TauCeti.RowFiniteTwistingCocycle.indexCohomologyD_single`). The classical complex is isomorphic
to it (`TauCeti.RowFiniteTwistingCocycle.indexClassicalComplexIso`), so the second page of the
row-finite index spectral sequence is its homology
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology`). Where the
finite version has products of copies of `H^k(ℳ)`, this one has direct sums, the modules
`{x : P // ind x = q} →₀ H^k(ℳ)`.

For the chains on Moore loops the entries are those of the truncated cocycle in the group ring of
the fundamental group, acting on the local system `H^k(𝓕)`; see
`TauCeti.AlgebraicTopology.DGLocalSystem.SecondPage`.

## Main definitions

* `TauCeti.RowFiniteTwistingCocycle.indexClassicalClass`: the class in `H(A)` of an entry of
  index difference one.
* `TauCeti.RowFiniteTwistingCocycle.indexCohomologyEntry`: the endomorphism `(-1)^k [m x y]` of
  `H^k(ℳ)`.
* `TauCeti.RowFiniteTwistingCocycle.indexCohomologyD`: the matrix of these endomorphisms, on
  finitely supported families.
* `TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplex`: the complex of finitely supported
  families in `H^k(ℳ)` with this differential.
* `TauCeti.RowFiniteTwistingCocycle.indexClassicalComplexIso`: the classical complex is isomorphic
  to it.

## Main results

* `TauCeti.RowFiniteTwistingCocycle.shiftedModuleComplexHomologyEquiv_indexClassicalEntry`: the
  entries of the classical complex are `(-1)^k` times the actions of the classes of the entries of
  the twisting cocycle.
* `TauCeti.RowFiniteTwistingCocycle.indexCohomologyD_single`: the differential on a family
  supported at one generator `x` is the sum over the row of `x`.
* `TauCeti.RowFiniteTwistingCocycle.indexCohomologyD_apply`: the component at `y` of the
  differential on a family `c` is the sum over the support of `c` of the actions of the entries
  `m x y`.
* `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology`: the second
  page of the row-finite index spectral sequence is the homology of `indexCohomologyComplex`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.39.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and Section 4.2.
-/

public section

open CategoryTheory Limits MulOpposite

namespace TauCeti

universe uR uA uM uP

namespace RowFiniteTwistingCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {ind : P → ℤ} {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M}
  {m : RowFiniteTwistingCocycle 𝒜 dA P ind} (hM : IsDGRightModule hA ℳ dM)
  (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0) (k : ℤ)

variable (hA) in
/-- The class in the cohomology `H(A)` of the entry `m x y` between generators whose indices
differ by one, a cycle of degree zero. -/
noncomputable def indexClassicalClass {x y : P} (hxy : ind x = ind y + 1) : hA.Cohomology :=
  Ideal.Quotient.mk hA.boundaries.asIdeal
    ⟨m.m x y, hA.mem_cycles.mpr (m.d_m_eq_zero_of_eq_add_one hm hxy)⟩

variable (hA) in
theorem indexClassicalClass_def {x y : P} (hxy : ind x = ind y + 1) :
    indexClassicalClass hA hm hxy = Ideal.Quotient.mk hA.boundaries.asIdeal
      ⟨m.m x y, hA.mem_cycles.mpr (m.d_m_eq_zero_of_eq_add_one hm hxy)⟩ :=
  (rfl)

variable (hA) in
/-- The class of an entry of index difference one has degree zero: it lies in `H⁰(A)`. -/
theorem indexClassicalClass_mem_cohomologyGrading_zero {x y : P} (hxy : ind x = ind y + 1) :
    indexClassicalClass hA hm hxy ∈ hA.cohomologyGrading 0 :=
  hA.mem_cohomologyGrading.mpr ⟨_, m.m_mem_zero_of_eq_add_one hxy, rfl⟩

/-- **The entries of the row-finite classical complex are the actions of the classes of the
entries of the twisting cocycle**: under the identifications `shiftedModuleComplexHomologyEquiv` of
its summands with `H^k(ℳ)`, the entry of the classical complex in coefficient degree `k` between a
generator `x` of index `q + 1` and a generator `y` of index `q` is `(-1)^k` times the action on
`H^k(ℳ)` of the class of `m x y` in `H⁰(A)`. -/
theorem shiftedModuleComplexHomologyEquiv_indexClassicalEntry (q : ℤ)
    (x : {x : P // ind x = q + 1}) (y : {y : P // ind y = q})
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM (q + 1)).homology (k - (q + 1))) :
    (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM q (k - q)
        ((indexClassicalEntry hM hm k q x y).hom c) : hM.Cohomology) =
      k.negOnePow • (hM.cohomologyAction
        (indexClassicalClass hA hm (x := x.val) (y := y.val)
          (by rw [x.property, y.property]))).unop
          (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM (q + 1) (k - (q + 1)) c) := by
  rw [indexClassicalEntry_def, shiftedModuleComplexHomologyEquiv_shiftedModuleComplexActHomology,
    congrArg Int.negOnePow (sub_add_cancel k (q + 1)), indexClassicalClass_def]

/-! ### The classical complex as a complex of finitely supported families in `H^k(ℳ)` -/

/-- The entry of index difference one as an endomorphism of `H^k(ℳ)`: `(-1)^k` times the action of
the class of `m x y` in `H⁰(A)`, which preserves the degree `k`. -/
noncomputable def indexCohomologyEntry {x y : P} (hxy : ind x = ind y + 1) :
    hM.cohomologyGrading k →ₗ[R] hM.cohomologyGrading k :=
  k.negOnePow •
    hM.cohomologyGradingAction (indexClassicalClass_mem_cohomologyGrading_zero hA hm hxy) k

@[simp]
theorem coe_indexCohomologyEntry_apply {x y : P} (hxy : ind x = ind y + 1)
    (c : hM.cohomologyGrading k) :
    (indexCohomologyEntry hM hm k hxy c : hM.Cohomology) =
      k.negOnePow • (hM.cohomologyAction (indexClassicalClass hA hm hxy)).unop c := by
  rw [indexCohomologyEntry, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
    IsDGRightModule.coe_cohomologyGradingAction_apply]

/-- An entry of the classical complex on `H^k(ℳ)` vanishes when the entry of the cocycle does. -/
theorem indexCohomologyEntry_eq_zero {x y : P} (hxy : ind x = ind y + 1) (h : m.m x y = 0) :
    indexCohomologyEntry hM hm k hxy = 0 := by
  ext c
  have hclass : indexClassicalClass hA hm hxy = 0 := by
    rw [indexClassicalClass_def]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 (by simp [h])
  simp [hclass]

/-- The differential of the classical complex on finitely supported families in `H^k(ℳ)`: a
family `c` indexed by the generators of index `q + 1` goes to the family whose component at a
generator `y` of index `q` is `∑ₓ indexCohomologyEntry (c x)`. On the family supported at `x`,
only the finitely many generators in the row of `x` contribute
(`TauCeti.RowFiniteTwistingCocycle.indexCohomologyD_single`). -/
noncomputable def indexCohomologyD (q : ℤ) :
    ({x : P // ind x = q + 1} →₀ hM.cohomologyGrading k) →ₗ[R]
      ({y : P // ind y = q} →₀ hM.cohomologyGrading k) :=
  Finsupp.lsum R fun x ↦ ∑ y ∈ m.indexRowSupport q x,
    Finsupp.lsingle y ∘ₗ indexCohomologyEntry hM hm k (x := x.val) (y := y.val)
      (by rw [x.property, y.property])

/-- **The classical differential on a family supported at one generator**: it is the sum, over the
finitely many generators `y` in the row of `x`, of the families supported at `y` with value the
action of the entry `m x y`. -/
theorem indexCohomologyD_single (q : ℤ) (x : {x : P // ind x = q + 1})
    (c : hM.cohomologyGrading k) :
    indexCohomologyD hM hm k q (Finsupp.single x c) =
      ∑ y ∈ m.indexRowSupport q x, Finsupp.single y
        (indexCohomologyEntry hM hm k (x := x.val) (y := y.val)
          (by rw [x.property, y.property]) c) := by
  simp [indexCohomologyD]

/-- **The classical differential on a family supported at one generator**, as a sum over any finite
set of generators containing those in the row of `x`. -/
theorem indexCohomologyD_single_eq_sum (q : ℤ) (x : {x : P // ind x = q + 1})
    (T : Finset {y : P // ind y = q}) (hT : ∀ y ∉ T, m.m x y = 0)
    (c : hM.cohomologyGrading k) :
    indexCohomologyD hM hm k q (Finsupp.single x c) =
      ∑ y ∈ T, Finsupp.single y
        (indexCohomologyEntry hM hm k (x := x.val) (y := y.val)
          (by rw [x.property, y.property]) c) := by
  rw [indexCohomologyD_single]
  refine Finset.sum_subset (fun y hy ↦ ?_) fun y _ hy ↦ ?_
  · by_contra hyT
    exact m.mem_indexRowSupport_iff.1 hy (hT y hyT)
  · rw [indexCohomologyEntry_eq_zero hM hm k _ (m.m_eq_zero_of_notMem_indexRowSupport hy),
      LinearMap.zero_apply, Finsupp.single_zero]

/-- The component at `y` of the classical differential on a family supported at one generator `x`
is the action of the entry `m x y`. -/
theorem indexCohomologyD_single_apply (q : ℤ) (x : {x : P // ind x = q + 1})
    (y : {y : P // ind y = q}) (c : hM.cohomologyGrading k) :
    indexCohomologyD hM hm k q (Finsupp.single x c) y =
      indexCohomologyEntry hM hm k (x := x.val) (y := y.val)
        (by rw [x.property, y.property]) c := by
  rw [indexCohomologyD_single, Finset.sum_apply']
  by_cases hy : y ∈ m.indexRowSupport q x
  · rw [Finset.sum_eq_single_of_mem y hy fun z _ hz ↦ Finsupp.single_eq_of_ne hz.symm,
      Finsupp.single_eq_same]
  · rw [indexCohomologyEntry_eq_zero hM hm k _ (m.m_eq_zero_of_notMem_indexRowSupport hy),
      LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun z hz ↦ Finsupp.single_eq_of_ne fun h ↦ hy (h ▸ hz)

/-- **The classical differential on finitely supported families in `H^k(ℳ)`**: its component at a
generator `y` of index `q` is the sum, over the generators `x` in the support of the family `c`,
of the actions of the entries `m x y` on `c x`. -/
@[simp]
theorem indexCohomologyD_apply (q : ℤ) (c : {x : P // ind x = q + 1} →₀ hM.cohomologyGrading k)
    (y : {y : P // ind y = q}) :
    indexCohomologyD hM hm k q c y =
      c.sum fun x a ↦ indexCohomologyEntry hM hm k (x := x.val) (y := y.val)
        (by rw [x.property, y.property]) a := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, Finsupp.add_apply, hc, hc', Finsupp.sum_add_index' (fun _ ↦ map_zero _)
      fun _ ↦ map_add _]
  | single x a => rw [indexCohomologyD_single_apply, Finsupp.sum_single_index]; exact map_zero _

/-- The direct sum over the generators of index `q` of the cohomology of `shiftedModuleComplex hM q`
in degree `k - q` is the module of finitely supported families indexed by these generators with
values in `H^k(ℳ)`. -/
private noncomputable def coprodEquiv (q : ℤ) :
    (∐ fun _ : {x : P // ind x = q} ↦
      (shiftedModuleComplex.{uR, uA, uM, uP} hM q).homology (k - q) :
        ModuleCat.{max uM uP} R) ≃ₗ[R] ({x : P // ind x = q} →₀ hM.cohomologyGrading k) :=
  (ModuleCat.coprodLinearEquivFinsupp _ _).trans
    (Finsupp.mapRange.linearEquiv (shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hM q k))

private theorem coprodEquiv_ι_apply (q : ℤ) (x : {x : P // ind x = q})
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM q).homology (k - q)) :
    coprodEquiv.{uR, uA, uM, uP} hM k q
        (Sigma.ι (fun _ : {x : P // ind x = q} ↦
          (shiftedModuleComplex.{uR, uA, uM, uP} hM q).homology (k - q)) x c) =
      Finsupp.single x (shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hM q k c) := by
  rw [coprodEquiv, LinearEquiv.trans_apply, ModuleCat.coprodLinearEquivFinsupp_ι_apply,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]

/-- Under the identifications `coprodEquiv`, the classical differential `indexClassicalD` is
`indexCohomologyD`. -/
private theorem coprodEquiv_indexClassicalD (q : ℤ) (z) :
    coprodEquiv.{uR, uA, uM, uP} hM k q ((indexClassicalD hM hm k q).hom z) =
      indexCohomologyD hM hm k q (coprodEquiv.{uR, uA, uM, uP} hM k (q + 1) z) := by
  obtain ⟨c, rfl⟩ := (coprodEquiv.{uR, uA, uM, uP} hM k (q + 1)).symm.surjective z
  rw [LinearEquiv.apply_symm_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single x c =>
    obtain ⟨c, rfl⟩ :=
      (shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hM (q + 1) k).surjective c
    rw [← coprodEquiv_ι_apply, LinearEquiv.symm_apply_apply, coprodEquiv_ι_apply,
      indexCohomologyD_single]
    have hι := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ι_indexClassicalD hM hm k q x)) c
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, LinearMap.sum_apply,
      LinearMap.comp_apply] at hι
    rw [hι, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [coprodEquiv_ι_apply]
    congr 1
    refine Subtype.ext ?_
    rw [coe_shiftedModuleComplexHomologySubEquiv_apply,
      shiftedModuleComplexHomologyEquiv_indexClassicalEntry, coe_indexCohomologyEntry_apply,
      coe_shiftedModuleComplexHomologySubEquiv_apply]

/-- **The classical differential on finitely supported families in `H^k(ℳ)` squares to zero.** -/
theorem indexCohomologyD_comp_indexCohomologyD (q : ℤ) :
    indexCohomologyD hM hm k q ∘ₗ indexCohomologyD hM hm k (q + 1) = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨z, rfl⟩ := (coprodEquiv.{uR, uA, uM, uP} hM k (q + 1 + 1)).surjective c
  rw [LinearMap.comp_apply, ← coprodEquiv_indexClassicalD, ← coprodEquiv_indexClassicalD,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, indexClassicalD_comp, ModuleCat.hom_zero,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- **The row-finite classical complex on the cohomology of the module** in coefficient degree
`k`: in degree `q`, the finitely supported families indexed by the generators of index `q` with
values in `H^k(ℳ)`, with the differential `indexCohomologyD`, the matrix of the actions of `(-1)^k`
times the classes of the entries `m x y` in `H⁰(A)`. It is isomorphic to the classical complex
`indexClassicalComplex` (`indexClassicalComplexIso`). -/
-- The body is exposed so that the terms of the complex are, by definition, the modules of
-- finitely supported families, on which consumers compute.
@[expose]
noncomputable def indexCohomologyComplex : ChainComplex (ModuleCat.{max uM uP} R) ℤ :=
  ChainComplex.of (fun q ↦ ModuleCat.of R ({x : P // ind x = q} →₀ hM.cohomologyGrading k))
    (fun q ↦ ModuleCat.ofHom (indexCohomologyD (m := m) hM hm k q)) fun q ↦ by
      rw [← ModuleCat.ofHom_comp, indexCohomologyD_comp_indexCohomologyD hM hm k q,
        ModuleCat.ofHom_zero]

@[simp]
theorem indexCohomologyComplex_X (q : ℤ) :
    (indexCohomologyComplex hM hm k).X q =
      ModuleCat.of R ({x : P // ind x = q} →₀ hM.cohomologyGrading k) :=
  (rfl)

@[simp]
theorem indexCohomologyComplex_d (q : ℤ) :
    (indexCohomologyComplex hM hm k).d (q + 1) q =
      ModuleCat.ofHom (indexCohomologyD (m := m) hM hm k q) := by
  simp only [indexCohomologyComplex, ChainComplex.of_d]

/-- The differential of `indexCohomologyComplex`, applied to a family, is `indexCohomologyD`. -/
theorem indexCohomologyComplex_d_hom_apply (q : ℤ)
    (c : {x : P // ind x = q + 1} →₀ hM.cohomologyGrading k) :
    ((indexCohomologyComplex hM hm k).d (q + 1) q).hom c = indexCohomologyD hM hm k q c := by
  rw [indexCohomologyComplex_d]
  -- The source of the differential is `ModuleCat.of` of the families only after unfolding
  -- `indexCohomologyComplex_X`, so `ModuleCat.hom_ofHom` does not rewrite here.
  rfl

/-- The degree-`q` term of the classical complex is the module of finitely supported families
indexed by the generators of index `q` with values in `H^k(ℳ)`, through the identifications
`shiftedModuleComplexHomologyEquiv` of its summands with `H^k(ℳ)`. -/
noncomputable def indexClassicalComplexXIsoFinsupp (q : ℤ) :
    (indexClassicalComplex hM hm k).X q ≅
      ModuleCat.of R ({x : P // ind x = q} →₀ hM.cohomologyGrading k) :=
  indexClassicalComplexXIso hM hm k q ≪≫ (coprodEquiv.{uR, uA, uM, uP} hM k q).toModuleIso

/-- The identification `indexClassicalComplexXIsoFinsupp` sends a class in the summand of a
generator `x` to the family supported at `x` whose value is its image under
`shiftedModuleComplexHomologyEquiv`. -/
theorem coe_indexClassicalComplexXIsoFinsupp_hom_ι_apply (q : ℤ) (x : {x : P // ind x = q})
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM q).homology (k - q)) :
    ((indexClassicalComplexXIsoFinsupp hM hm k q).hom
        ((indexClassicalComplexXIso hM hm k q).inv
          (Sigma.ι (fun _ : {x : P // ind x = q} ↦
            (shiftedModuleComplex.{uR, uA, uM, uP} hM q).homology (k - q)) x c)) x :
        hM.Cohomology) =
      shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM q (k - q) c := by
  simp only [indexClassicalComplexXIsoFinsupp, Iso.trans_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, Iso.inv_hom_id_apply]
  rw [coprodEquiv_ι_apply, Finsupp.single_eq_same, coe_shiftedModuleComplexHomologySubEquiv_apply]

/-- **The differential of the classical complex on finitely supported families in `H^k(ℳ)`**:
under the identifications `indexClassicalComplexXIsoFinsupp`, the differential of the classical
complex is `indexCohomologyD`. -/
theorem indexClassicalComplexXIsoFinsupp_hom_comp_indexCohomologyD (q : ℤ) :
    (indexClassicalComplexXIsoFinsupp hM hm k (q + 1)).hom ≫
        ModuleCat.ofHom (indexCohomologyD (m := m) hM hm k q) =
      (indexClassicalComplex hM hm k).d (q + 1) q ≫
        (indexClassicalComplexXIsoFinsupp hM hm k q).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  have hd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (indexClassicalComplexXIso_inv_comp_d_comp_hom hM hm k q))
      ((indexClassicalComplexXIso hM hm k (q + 1)).hom z)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.hom_inv_id_apply] at hd
  simp only [indexClassicalComplexXIsoFinsupp, Iso.trans_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  rw [hd, coprodEquiv_indexClassicalD]

/-- **The row-finite classical complex is the complex of finitely supported families in
`H^k(ℳ)`**: the classical complex in coefficient degree `k`, whose terms are direct sums of
cohomology objects of shifted complexes, is isomorphic to `indexCohomologyComplex`, whose terms are
finitely supported families indexed by the generators with values in `H^k(ℳ)` and whose
differential is the matrix of the actions of the classes of the entries of index difference one of
the twisting cocycle. -/
noncomputable def indexClassicalComplexIso :
    indexClassicalComplex hM hm k ≅ indexCohomologyComplex hM hm k :=
  HomologicalComplex.Hom.isoOfComponents (indexClassicalComplexXIsoFinsupp hM hm k) <| by
    rintro _ q rfl
    rw [indexCohomologyComplex_d]
    exact indexClassicalComplexXIsoFinsupp_hom_comp_indexCohomologyD hM hm k q

@[simp]
theorem indexClassicalComplexIso_hom_f (q : ℤ) :
    (indexClassicalComplexIso hM hm k).hom.f q =
      (indexClassicalComplexXIsoFinsupp hM hm k q).hom :=
  (rfl)

@[simp]
theorem indexClassicalComplexIso_inv_f (q : ℤ) :
    (indexClassicalComplexIso hM hm k).inv.f q =
      (indexClassicalComplexXIsoFinsupp hM hm k q).inv :=
  (rfl)

/-- **The second page of the row-finite index spectral sequence with coefficients in `H(ℳ)`**: the
object at `(a, b)` of the page `3` of the index spectral sequence (the classical `E₂` page, in
Mathlib's numbering of pages) is the homology in degree `b + 1` of the complex of finitely
supported families with values in `H^{a + 2b + 1}(ℳ)` whose differential is the matrix of the
actions of the classes of the entries of the twisting cocycle. -/
noncomputable def indexSpectralSequenceSecondPageXIsoCohomology (a b : ℤ) :
    ((m.indexSpectralSequence hM hm).page 3).X (a, b) ≅
      (indexCohomologyComplex hM hm (a + 2 * b + 1)).homology (b + 1) :=
  indexSpectralSequenceSecondPageXIso hM hm a b ≪≫
    HomologicalComplex.homologyMapIso (indexClassicalComplexIso hM hm (a + 2 * b + 1)) (b + 1)

/-- The second-page isomorphism with coefficients in `H(ℳ)` is the second-page isomorphism
`indexSpectralSequenceSecondPageXIso` followed by the homology isomorphism of
`indexClassicalComplexIso`. -/
theorem indexSpectralSequenceSecondPageXIsoCohomology_eq (a b : ℤ) :
    indexSpectralSequenceSecondPageXIsoCohomology hM hm a b =
      indexSpectralSequenceSecondPageXIso hM hm a b ≪≫
        HomologicalComplex.homologyMapIso (indexClassicalComplexIso hM hm (a + 2 * b + 1))
          (b + 1) :=
  (rfl)

end RowFiniteTwistingCocycle

end TauCeti
