/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.DirectLimit

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Direct limits of continuation systems with coefficients or indices bounded below

Let `(𝒜, d)` be a differential graded algebra concentrated in cohomological degrees `≤ 0`, as the
cubical chains on a loop space are, `(ℳ, dM)` a differential graded right module over it, and `S`
a continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`). The second page of the
colimit of the index spectral sequences of `S` is the colimit of the classical homology of `S`
(`TauCeti.ContinuationSystem.isColimitColimitSecondPageXCocone`, Theorem 3.49(i) of
Barraud–Damian–Humilière–Oancea). Their Theorem 3.49(ii) says that this spectral sequence converges
to the direct limit of the cohomology of `S` when `H(ℳ)` and the classical homology are bounded on
the same side. This file proves its vanishing case on the side where the cohomology of `ℳ` is
bounded below in the cohomological grading of Tau Ceti, that is, bounded above in the homological
grading of the source, its condition (B). If `H^k(ℳ) = 0` for `k < k₀` and, in each degree `q` with
`k₀ ≤ n + q`, every class of the classical homology in coefficient degree `n + q` is killed by a
transition map, then every class of degree `n` of the cohomology of `S` is killed by a transition
map (`TauCeti.ContinuationSystem.exists_homologyFunctor_map_eq_zero_of_cohomologyGrading_eq_bot`),
and every colimit of it vanishes
(`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_of_cohomologyGrading_eq_bot`). When
`ι` is directed, the hypothesis on the classical homology says that its colimit vanishes in these
bidegrees.

The proof works with cocycles rather than with the colimit spectral sequence. A cocycle `f` of
degree `n` of the twisted complex `ℳ ⊗ ⟨P⟩` is a family with `f x ∈ ℳ^{n + ind x}`, and the twisted
differential never raises the index. If the components of `f` vanish above an index `p`, its
components at the generators of index `p` are cycles of `ℳ`, and their classes in `H^{n + p}(ℳ)`
form a cycle of the classical complex, the leading family of `f`.

* If `n + p < k₀`, the leading family is zero. Primitives of the leading components lower the top
  index of `f` by one within the same twisted complex. Since there are finitely many generators,
  `f` is a coboundary.
* If `k₀ ≤ n + p`, some classical continuation map kills the class of the leading family. Since
  continuation cocycles do not raise the index, the leading family of the image of `f` is the
  image of the leading family of `f`. A classical primitive of it, lifted to cycles of `ℳ`,
  together with primitives of the remaining components, lowers the top index of the image by one.

After at most `p - (k₀ - n) + 1` continuation maps, the top index is below `k₀ - n`, where the first
case applies.

On the other side of Theorem 3.49(ii), its condition (A), the cohomology of `ℳ` is bounded above in
the cohomological grading and the classical homology is bounded below in the index. The argument
above then needs more, since the second case may have to be repeated indefinitely: the generators
at later indices of `ι` can have arbitrarily small index. This file treats the vanishing
case when the indices of the generators are bounded below uniformly, `p₀ ≤ ind x` at every `i : ι`,
a chain-level form of the bound on the classical homology. Then no hypothesis on `H(ℳ)` is needed:
if in each degree `q ≥ p₀` every class of the classical homology in coefficient degree `n + q` is
killed by a transition map, then every class of degree `n` of the cohomology of `S` is killed by a
transition map (`TauCeti.ContinuationSystem.exists_homologyFunctor_map_eq_zero_of_le_ind`), and
every colimit of it vanishes
(`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_of_le_ind`).
Each step of the second case lowers the top index by one, and a cocycle whose top index is below
`p₀` has no nonzero component, so after at most `p - p₀ + 1` continuation maps the class is zero.

The identification of the abutment with the limit page of the colimit spectral sequence when the
second page does not vanish is not treated.

## Main results

* `TauCeti.ContinuationSystem.exists_homologyFunctor_map_eq_zero_of_cohomologyGrading_eq_bot`:
  every class of the cohomology of the system is killed by a transition map, when the cohomology of
  the coefficients is bounded below.
* `TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_of_cohomologyGrading_eq_bot`:
  the direct limit vanishes.
* `TauCeti.ContinuationSystem.exists_homologyFunctor_map_eq_zero_of_le_ind`,
  `TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_of_le_ind`: the same, when the
  indices of the generators are bounded below instead.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem 3.49 and its proof.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.5
  (convergence of the spectral sequence of a bounded filtration).
-/

public section

open CategoryTheory Limits MulOpposite

namespace TauCeti

universe w uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)

/-! ### Cocycles vanishing above an index -/

namespace TwistingCocycle

variable {P : Type uP} [Fintype P] {ind : P → ℤ} {m : TwistingCocycle 𝒜 d P ind}

omit [IsScalarTower R Aᵐᵒᵖ M] [GradedAlgebra 𝒜]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] in
/-- The component of a cocycle at a generator of index at least its top index is a cycle of
`ℳ`. -/
private theorem dM_apply_eq_zero_of_le {p : ℤ} {f : P → M}
    (hDf : twistedDifferential m.m ℳ dM f = 0) (hf : ∀ x, p < ind x → f x = 0) {y : P}
    (hy : p ≤ ind y) : dM (f y) = 0 := by
  rw [← twistedDifferential_apply_of_mem_twistedIndexFiltration (ℳ := ℳ) m.m
    (fun _ _ ↦ m.m_eq_zero_of_le) dM ((mem_twistedIndexFiltration_iff ind).2 hf) hy, hDf,
    Pi.zero_apply]

/-- The **leading family** of a cocycle `f` of total degree `n` vanishing above the index `q`: the
classes in `H^{n + q}(ℳ)` of its components at the generators of index `q`. -/
private noncomputable def leadingFamily {n q : ℤ} {f : P → M}
    (hfn : f ∈ twistedTotalGrading ℳ ind n) (hDf : twistedDifferential m.m ℳ dM f = 0)
    (hf : ∀ x, q < ind x → f x = 0) : {x // ind x = q} → hM.cohomologyGrading (n + q) :=
  fun x ↦ ⟨Submodule.Quotient.mk
      ⟨f x, hM.mem_cycles.2 (dM_apply_eq_zero_of_le hDf hf x.property.ge)⟩,
    hM.quotientMk_mem_cohomologyGrading <| by
      have hx := mem_twistedTotalGrading_iff.1 hfn x
      rwa [x.property] at hx⟩

private theorem coe_leadingFamily_apply {n q : ℤ} {f : P → M}
    (hfn : f ∈ twistedTotalGrading ℳ ind n) (hDf : twistedDifferential m.m ℳ dM f = 0)
    (hf : ∀ x, q < ind x → f x = 0) (x : {x // ind x = q}) :
    (leadingFamily hM hfn hDf hf x : hM.Cohomology) =
      Submodule.Quotient.mk ⟨f x, hM.mem_cycles.2 (dM_apply_eq_zero_of_le hDf hf x.property.ge)⟩ :=
  (rfl)

/-- The leading family of a cocycle of top index `q + 1` is a cycle of the classical complex: the
component at a generator `y` of index `q` of the cocycle condition says that the classical
differential of the leading family is the class of a boundary. -/
private theorem indexCohomologyD_leadingFamily {n q : ℤ} {f : P → M}
    (hfn : f ∈ twistedTotalGrading ℳ ind n) (hDf : twistedDifferential m.m ℳ dM f = 0)
    (hf : ∀ x, q + 1 < ind x → f x = 0) :
    m.indexCohomologyD hM (n + (q + 1)) q (leadingFamily hM hfn hDf hf) = 0 := by
  funext y
  refine Subtype.ext ?_
  have hy := congrFun hDf y
  rw [twistedDifferential_apply_eq_add_sum_of_forall_lt_eq_zero m.m
      (fun _ _ ↦ m.m_eq_zero_of_le) dM hfn hf y.property,
    Pi.zero_apply, ← Finset.smul_sum,
    add_eq_zero_iff_neg_eq] at hy
  simp only [indexCohomologyD_apply, Submodule.coe_sum, coe_indexCohomologyEntry_apply,
    coe_leadingFamily_apply, indexClassicalClass_def, ← Finset.smul_sum,
    hM.sum_cohomologyAction_mk_quotientMk, Pi.zero_apply, ZeroMemClass.coe_zero]
  rw [← Submodule.Quotient.mk_smul, hM.quotientMk_eq_zero_iff, hM.mem_boundaries]
  exact ⟨-f y, by rw [map_neg, hy, Submodule.coe_smul_of_tower]⟩

/-- The leading family of the image of a cocycle under a continuation cocycle `ν` is the image of
its leading family under the classical continuation map of `ν`. The image `f'` is given as any
vector equal to the continuation map applied to `f`, so that the proofs carried by the leading
families are arbitrary. -/
private theorem leadingFamily_eq_indexCohomologyHom (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)
    {Q : Type uP} [Fintype Q] {indQ : Q → ℤ} {mQ : TwistingCocycle 𝒜 d Q indQ}
    (ν : ContinuationCocycle m mQ) {n q : ℤ} {f : P → M} {f' : Q → M}
    (hfn : f ∈ twistedTotalGrading ℳ ind n) (hDf : twistedDifferential m.m ℳ dM f = 0)
    (hf : ∀ x, q < ind x → f x = 0) (hfn' : f' ∈ twistedTotalGrading ℳ indQ n)
    (hDf' : twistedDifferential mQ.m ℳ dM f' = 0) (hf' : ∀ y, q < indQ y → f' y = 0)
    (hff' : f' = continuationMap R M ν.ν f) :
    leadingFamily hM hfn' hDf' hf' =
      ContinuationCocycle.indexCohomologyHom hM (fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜) (n + q)
        q (leadingFamily hM hfn hDf hf) := by
  classical
  funext y
  refine Subtype.ext ?_
  simp only [coe_leadingFamily_apply, ContinuationCocycle.indexCohomologyHom_apply,
    Submodule.coe_sum, ContinuationCocycle.coe_indexCohomologyEntry_apply,
    ContinuationCocycle.indexClassicalClass_def, hM.sum_cohomologyAction_mk_quotientMk]
  refine congrArg _ (Subtype.ext ?_)
  -- Only the generators of index `q` contribute to the component at `y`, of index `q`.
  simp only [hff', continuationMap_apply]
  exact Finset.sum_congr_set {x | ind x = q} _ _ (fun _ _ ↦ rfl) fun x hx ↦
    (lt_or_gt_of_ne hx).elim
      (fun hx ↦ by
        rw [ν.ν_eq_zero_of_lt_of_nonpos h𝒜 (hx.trans_eq y.property.symm), MulOpposite.op_zero,
          zero_smul])
      fun hx ↦ by rw [hf x hx, smul_zero]

include hM in
/-- **Primitives of the top components.** If the components of a vector `f` of total degree `n`
vanish above the index `q + 1` and are boundaries of `ℳ` at the generators of index `q + 1`, then
`f` agrees above the index `q` with the twisted differential of some `b` of total degree `n - 1`:
extend homogeneous primitives of these components by zero. -/
private theorem exists_twistedDifferential_apply_eq {n q : ℤ} {f : P → M}
    (hfn : f ∈ twistedTotalGrading ℳ ind n) (hf : ∀ x, q + 1 < ind x → f x = 0)
    (hlead : ∀ y : {y // ind y = q + 1}, f y ∈ LinearMap.range dM) :
    ∃ b ∈ twistedTotalGrading ℳ ind (n - 1),
      ∀ y, q < ind y → twistedDifferential m.m ℳ dM b y = f y := by
  choose β hβk hβ using fun y : {y // ind y = q + 1} ↦ hM.exists_mem_and_map_eq_of_mem_range
    (by simpa [y.property] using mem_twistedTotalGrading_iff.1 hfn y) (hlead y)
  have hb0 : ∀ y, ind y ≠ q + 1 → indexExtend R M ind (q + 1) β y = 0 := fun y hy ↦
    indexExtend_apply_of_ne (R := R) _ hy
  refine ⟨indexExtend R M ind (q + 1) β, indexExtend_mem_twistedTotalGrading <|
    mem_twistedTotalGrading_iff.2 fun y ↦ ?_, fun y hy ↦ ?_⟩
  · convert hβk y using 2
    have := y.property
    lia
  rw [twistedDifferential_apply_of_mem_twistedIndexFiltration m.m (fun _ _ ↦ m.m_eq_zero_of_le) dM
    ((mem_twistedIndexFiltration_iff ind).2 fun z hz ↦ hb0 z (by lia)) (show q + 1 ≤ ind y by lia)]
  rcases eq_or_lt_of_le (show q + 1 ≤ ind y by lia) with hy' | hy'
  · rw [indexExtend_apply_of_eq (R := R) _ hy'.symm, hβ]
  · rw [hb0 y hy'.ne', hf y hy', map_zero]

/-- **Lifting a classical primitive.** Let `f` be a cocycle of total degree `n` whose components
vanish above the index `q + 1`, and whose leading family is the classical differential of a family
`e` indexed by the generators of index `q + 2`. Extending homogeneous cycles of `ℳ` representing
`e` by zero gives `g` of total degree `n - 1` whose twisted differential vanishes above the index
`q + 1` and has, at each generator of index `q + 1`, the same class as the component of `f`. -/
private theorem exists_sub_twistedDifferential_apply_mem_range {n q : ℤ} {f : P → M}
    (hfn : f ∈ twistedTotalGrading ℳ ind n) (hDf : twistedDifferential m.m ℳ dM f = 0)
    (hf : ∀ x, q + 1 < ind x → f x = 0)
    (e : {z // ind z = q + 1 + 1} → hM.cohomologyGrading (n + (q + 1)))
    (he : m.indexCohomologyD hM (n + (q + 1)) (q + 1) e = leadingFamily hM hfn hDf hf) :
    ∃ g ∈ twistedTotalGrading ℳ ind (n - 1),
      (∀ y, q + 1 < ind y → twistedDifferential m.m ℳ dM g y = 0) ∧
      ∀ y : {y // ind y = q + 1}, f y - twistedDifferential m.m ℳ dM g y ∈ LinearMap.range dM := by
  choose w hwk hwe using fun z ↦ hM.mem_cohomologyGrading.1 (e z).property
  set g : P → M := indexExtend R M ind (q + 1 + 1) fun z ↦ (w z : M)
  have hgz : ∀ z : {z // ind z = q + 1 + 1}, g z = w z := fun z ↦
    indexExtend_apply_of_eq (R := R) _ z.property
  have hg0 : ∀ z, ind z ≠ q + 1 + 1 → g z = 0 := fun z hz ↦
    indexExtend_apply_of_ne (R := R) _ hz
  have hgn : g ∈ twistedTotalGrading ℳ ind (n - 1) :=
    indexExtend_mem_twistedTotalGrading <| mem_twistedTotalGrading_iff.2 fun z ↦ by
      convert hwk z using 2
      have := z.property
      lia
  have hg : ∀ z, q + 1 + 1 < ind z → g z = 0 := fun z hz ↦ hg0 z (by lia)
  refine ⟨g, hgn, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · -- Above the index `q + 1` the twisted differential of `g` is that of its cycles.
    rw [twistedDifferential_apply_of_mem_twistedIndexFiltration m.m (fun _ _ ↦ m.m_eq_zero_of_le)
      dM ((mem_twistedIndexFiltration_iff ind).2 hg) (by lia)]
    by_cases hz : ind y = q + 1 + 1
    · rw [hgz ⟨y, hz⟩]
      exact hM.mem_cycles.1 (w _).property
    · rw [hg0 y hz, map_zero]
  -- At `y`, the class of the component of `f` is the classical differential of `e`, which is
  -- the class of the component of the twisted differential of `g`.
  have hy := congrArg (fun c ↦ (c y : hM.Cohomology)) he
  simp only [indexCohomologyD_apply, Submodule.coe_sum, coe_indexCohomologyEntry_apply,
    coe_leadingFamily_apply, indexClassicalClass_def, ← hwe, ← Finset.smul_sum,
    hM.sum_cohomologyAction_mk_quotientMk] at hy
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hy
  rw [twistedDifferential_apply_eq_add_sum_of_forall_lt_eq_zero m.m
      (fun _ _ ↦ m.m_eq_zero_of_le) dM hgn hg y.property,
    hg0 y (by have := y.property; lia), map_zero, zero_add,
    show n - 1 + (q + 1 + 1) = n + (q + 1) by lia]
  convert hM.mem_boundaries.1 hy using 1
  simp [hgz, Finset.smul_sum]

/-- A cocycle `x` and the cocycle with vector `x - D v`, for `v` of total degree `n - 1`, have the
same class; this records the second cocycle with the vanishing of its components above an index
`q`. -/
private theorem exists_homologyπ_eq_of_twistedDifferential {n q : ℤ}
    (x : (m.twistedCochainComplex dM hM).X n)
    (hx : (m.twistedCochainComplex dM hM).d n (n + 1) x = 0) {v : P → M}
    (hvn : v ∈ twistedTotalGrading ℳ ind (n - 1))
    (hv : ∀ y, q < ind y → twistedDifferential m.m ℳ dM v y =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n x : P → M) y) :
    ∃ (x' : (m.twistedCochainComplex dM hM).X n)
      (hx' : (m.twistedCochainComplex dM hM).d n (n + 1) x' = 0),
      (∀ y, q < ind y →
        (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n x' : P → M) y = 0) ∧
      (m.twistedCochainComplex dM hM).homologyπ n
          ((m.twistedCochainComplex dM hM).moduleCatCyclesMk x (n + 1) (by simp) hx) =
        (m.twistedCochainComplex dM hM).homologyπ n
          ((m.twistedCochainComplex dM hM).moduleCatCyclesMk x' (n + 1) (by simp) hx') := by
  set E := fun k ↦ twistedCochainComplexXEquiv m.mem_graded m.twisting hM k
  have hDvn : twistedDifferential m.m ℳ dM v ∈ twistedTotalGrading ℳ ind n := by
    simpa using m.twistedDifferential_mem_twistedTotalGrading dM hM.isHomogeneous hvn
  set x' := (E n).symm
    ⟨(E n x : P → M) - twistedDifferential m.m ℳ dM v, sub_mem (E n x).property hDvn⟩ with hx'def
  have hEx' : (E n x' : P → M) = (E n x : P → M) - twistedDifferential m.m ℳ dM v := by
    simp [hx'def]
  have hx' : (m.twistedCochainComplex dM hM).d n (n + 1) x' = 0 := by
    rw [twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting hM rfl, hEx', map_sub,
      (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl x).1 hx, m.twistedDifferential_sq_zero dM hM,
      sub_zero]
  refine ⟨x', hx', fun y hy ↦ by rw [hEx', Pi.sub_apply, hv y hy, sub_self], ?_⟩
  refine HomologicalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d _
    ((E (n - 1)).symm ⟨v, hvn⟩) ?_
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  apply (E n).injective
  refine Subtype.ext ?_
  rw [map_sub, Submodule.coe_sub, hEx',
    twistedCochainComplexXEquiv_d_of_add_one_eq _ _ _ (show n - 1 + 1 = n by lia)]
  simp [E]

/-- **Lowering the top index of a cocycle.** Let `x` be a cocycle of the twisted complex in degree
`n` whose components vanish above the index `q + 1`. If its leading family is a boundary of the
classical complex, then `x` is cohomologous to a cocycle whose components vanish above `q`: lift
the classical primitive to cycles of `ℳ` at the generators of index `q + 2`, subtract the twisted
differential of the lift, and then the differential of primitives of the remaining components at
the generators of index `q + 1`, which are boundaries of `ℳ`. -/
private theorem exists_homologyπ_eq_of_indexCohomologyD_eq {n q : ℤ}
    (x : (m.twistedCochainComplex dM hM).X n)
    (hx : (m.twistedCochainComplex dM hM).d n (n + 1) x = 0)
    (hf : ∀ y, q + 1 < ind y →
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n x : P → M) y = 0)
    (e : {z // ind z = q + 1 + 1} → hM.cohomologyGrading (n + (q + 1)))
    (he : m.indexCohomologyD hM (n + (q + 1)) (q + 1) e =
      leadingFamily hM (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n x).property
        ((twistedCochainComplex_d_eq_zero_iff _ _ _ rfl x).1 hx) hf) :
    ∃ (x' : (m.twistedCochainComplex dM hM).X n)
      (hx' : (m.twistedCochainComplex dM hM).d n (n + 1) x' = 0),
      (∀ y, q < ind y →
        (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n x' : P → M) y = 0) ∧
      (m.twistedCochainComplex dM hM).homologyπ n
          ((m.twistedCochainComplex dM hM).moduleCatCyclesMk x (n + 1) (by simp) hx) =
        (m.twistedCochainComplex dM hM).homologyπ n
          ((m.twistedCochainComplex dM hM).moduleCatCyclesMk x' (n + 1) (by simp) hx') := by
  set f : P → M := (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n x : P → M)
  have hfn : f ∈ twistedTotalGrading ℳ ind n := (twistedCochainComplexXEquiv _ _ _ n x).property
  obtain ⟨g, hgn, hg, hfg⟩ := m.exists_sub_twistedDifferential_apply_mem_range hM hfn _ hf e he
  have hDgn : twistedDifferential m.m ℳ dM g ∈ twistedTotalGrading ℳ ind n := by
    simpa using m.twistedDifferential_mem_twistedTotalGrading dM hM.isHomogeneous hgn
  -- The remaining components of `f - D g` at the generators of index `q + 1` are boundaries.
  obtain ⟨b, hbn, hb⟩ := m.exists_twistedDifferential_apply_eq hM (sub_mem hfn hDgn)
    (fun y hy ↦ by rw [Pi.sub_apply, hf y hy, hg y hy, sub_zero]) hfg
  refine m.exists_homologyπ_eq_of_twistedDifferential hM x hx (add_mem hgn hbn) fun y hy ↦ ?_
  rw [map_add, Pi.add_apply, hb y hy, Pi.sub_apply, add_sub_cancel]

/-- **A cocycle with no components is a coboundary.** If the components of a cocycle `x` vanish
above an index `p` below the index of every generator, then `x` is zero, so its class vanishes. -/
private theorem homologyπ_eq_zero_of_forall_lt_ind {n p : ℤ} (hp : ∀ y, p < ind y)
    (x : (m.twistedCochainComplex dM hM).X n)
    (hx : (m.twistedCochainComplex dM hM).d n (n + 1) x = 0)
    (hf : ∀ y, p < ind y →
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n x : P → M) y = 0) :
    (m.twistedCochainComplex dM hM).homologyπ n
      ((m.twistedCochainComplex dM hM).moduleCatCyclesMk x (n + 1) (by simp) hx) = 0 := by
  obtain rfl : x = 0 := (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).injective <|
    Subtype.ext <| funext fun y ↦ by simpa using hf y (hp y)
  have h0 : (m.twistedCochainComplex dM hM).moduleCatCyclesMk (0 : (m.twistedCochainComplex dM
      hM).X n) (n + 1) (by simp) hx = 0 :=
    (m.twistedCochainComplex dM hM).moduleCat_iCycles_injective n (by simp)
  rw [h0, map_zero]

/-- **A cocycle whose components lie in degrees without cohomology is a coboundary.** If the
cohomology of `ℳ` vanishes in every degree below `k₀`, and the components of a cocycle `x` of
degree `n` vanish above an index `p` with `n + p < k₀`, then `x` is a coboundary: lower its top
index one step at a time, the leading family being zero, until it vanishes. -/
private theorem homologyπ_eq_zero_of_lt {k₀ : ℤ} (hk₀ : ∀ k < k₀, hM.cohomologyGrading k = ⊥)
    {n p : ℤ} (hp : n + p < k₀) (x : (m.twistedCochainComplex dM hM).X n)
    (hx : (m.twistedCochainComplex dM hM).d n (n + 1) x = 0)
    (hf : ∀ y, p < ind y →
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n x : P → M) y = 0) :
    (m.twistedCochainComplex dM hM).homologyπ n
      ((m.twistedCochainComplex dM hM).moduleCatCyclesMk x (n + 1) (by simp) hx) = 0 := by
  obtain ⟨b, hb⟩ := (Set.finite_range ind).bddBelow
  -- Below the smallest index `b`, a cocycle with no components above `p` is zero.
  have hlt : ∀ p ≤ b - 1, ∀ y, p < ind y := fun p hp y ↦ by
    have := hb (Set.mem_range_self y)
    lia
  induction p using Int.inductionOn' (b := b - 1) generalizing x with
  | zero => exact m.homologyπ_eq_zero_of_forall_lt_ind hM (hlt _ le_rfl) x hx hf
  | succ p _ ih =>
    obtain ⟨x', hx', hf', hxx'⟩ := m.exists_homologyπ_eq_of_indexCohomologyD_eq hM x hx hf 0 <| by
      have : Subsingleton (hM.cohomologyGrading (n + (p + 1))) := by
        rw [hk₀ _ hp]
        infer_instance
      exact Subsingleton.elim _ _
    rw [hxx']
    exact ih (by lia) x' hx' hf'
  | pred p _ _ => exact m.homologyπ_eq_zero_of_forall_lt_ind hM (hlt _ (by lia)) x hx hf

end TwistingCocycle

/-! ### Direct limits -/

namespace ContinuationSystem

variable {ι : Type w} [Preorder ι] (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι)
  (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

include h𝒜 in
/-- If some classical continuation map out of `i` kills the class of a classical cycle `c`, then
the image of `c` under one of them is a classical boundary. -/
private theorem exists_indexCohomologyD_eq_indexCohomologyHom {k p : ℤ} (i : ι)
    (c : {x // S.ind i x = p + 1} → hM.cohomologyGrading k)
    (hc : (S.m i).indexCohomologyD hM k p c = 0)
    (hcl : ∀ c : (S.indexClassicalHomologyFunctor hM h𝒜 k (p + 1)).obj i,
      ∃ j, ∃ g : i ⟶ j, (S.indexClassicalHomologyFunctor hM h𝒜 k (p + 1)).map g c = 0) :
    ∃ j, ∃ g : i ⟶ j, ∃ e : {z // S.ind j z = p + 1 + 1} → hM.cohomologyGrading k,
      (S.m j).indexCohomologyD hM k (p + 1) e =
        ContinuationCocycle.indexCohomologyHom hM
          (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) k (p + 1) c := by
  -- `c` as an element of the term of degree `p + 1` of the complex of families.
  let c' : ((S.m i).indexCohomologyComplex hM k).X (p + 1) := c
  have hc' : ((S.m i).indexCohomologyComplex hM k).d (p + 1) p c' = 0 := by
    rw [TwistingCocycle.indexCohomologyComplex_d]
    exact hc
  let γ : (S.indexCohomologyHomologyFunctor hM h𝒜 k (p + 1)).obj i :=
    ((S.m i).indexCohomologyComplex hM k).homologyπ (p + 1)
      (((S.m i).indexCohomologyComplex hM k).moduleCatCyclesMk c' p (by simp) hc')
  obtain ⟨j, g, hg⟩ := hcl ((S.indexCohomologyHomologyNatIso hM h𝒜 k (p + 1)).inv.app i γ)
  refine ⟨j, g, ?_⟩
  -- Transport the vanishing to the classical homology on families, through the natural iso.
  have hγ : (S.indexCohomologyHomologyFunctor hM h𝒜 k (p + 1)).map g γ = 0 := by
    have hnat := congrArg (fun φ ↦ φ γ)
      ((S.indexCohomologyHomologyNatIso hM h𝒜 k (p + 1)).inv.naturality g)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [← hnat] at hg
    exact (ModuleCat.mono_iff_injective _).1 inferInstance (hg.trans (map_zero _).symm)
  -- The map of the functor is the map induced by the classical continuation map. Rewriting `hγ`
  -- in place would leave the functor's objects as the implicit source and target of the map, so
  -- the statement is restated on the homology objects themselves.
  have hγ' : (HomologicalComplex.homologyMap (ContinuationCocycle.indexCohomologyMap hM
      (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) k) (p + 1)).hom
        ((((S.m i).indexCohomologyComplex hM k).homologyπ (p + 1)).hom
          (((S.m i).indexCohomologyComplex hM k).moduleCatCyclesMk c' p (by simp) hc')) = 0 := by
    rw [← indexCohomologyHomologyFunctor_map]
    exact hγ
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    HomologicalComplex.moduleCat_homologyπ_eq_zero_iff _ (by simp : _ = p + 1 + 1)] at hγ'
  obtain ⟨e, he⟩ := hγ'
  refine ⟨e, ?_⟩
  have he' := congrArg (((S.m j).indexCohomologyComplex hM k).iCycles (p + 1)) he
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, TwistingCocycle.indexCohomologyComplex_d,
    ContinuationCocycle.indexCohomologyMap_f] at he'
  exact he'

include h𝒜 in
/-- **Lowering the top index after a continuation.** Let `x` be a cocycle of degree `n` at `i`
whose components vanish above the index `p + 1`. If every class of the classical homology at the
index `p + 1`, in coefficient degree `n + (p + 1)`, is killed by some transition map, then some
transition map sends the class of `x` to the class of a cocycle whose components vanish above `p`:
the classical continuation map kills the leading family of `x`, which is the leading family of the
image of `x` since continuation cocycles do not raise the index. -/
private theorem exists_homologyFunctor_map_homologyπ_eq_of_forall_lt {n p : ℤ}
    (hcl : ∀ i (c : (S.indexClassicalHomologyFunctor hM h𝒜 (n + (p + 1)) (p + 1)).obj i),
      ∃ j, ∃ g : i ⟶ j,
        (S.indexClassicalHomologyFunctor hM h𝒜 (n + (p + 1)) (p + 1)).map g c = 0)
    (i : ι) (x : ((S.m i).twistedCochainComplex dM hM).X n)
    (hx : ((S.m i).twistedCochainComplex dM hM).d n (n + 1) x = 0)
    (hf : ∀ y, p + 1 < S.ind i y →
      (twistedCochainComplexXEquiv (S.m i).mem_graded (S.m i).twisting hM n x : S.P i → M) y = 0) :
    ∃ j, ∃ g : i ⟶ j, ∃ (x' : ((S.m j).twistedCochainComplex dM hM).X n)
      (hx' : ((S.m j).twistedCochainComplex dM hM).d n (n + 1) x' = 0),
      (∀ y, p < S.ind j y →
        (twistedCochainComplexXEquiv (S.m j).mem_graded (S.m j).twisting hM n x' : S.P j → M) y =
          0) ∧
      (S.homologyFunctor hM n).map g
          (((S.m i).twistedCochainComplex dM hM).homologyπ n
            (((S.m i).twistedCochainComplex dM hM).moduleCatCyclesMk x (n + 1) (by simp) hx)) =
        ((S.m j).twistedCochainComplex dM hM).homologyπ n
          (((S.m j).twistedCochainComplex dM hM).moduleCatCyclesMk x' (n + 1) (by simp) hx') := by
  have hDf := (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl x).1 hx
  -- Some classical continuation map sends the leading family to a classical boundary.
  obtain ⟨j, g, e, he⟩ := S.exists_indexCohomologyD_eq_indexCohomologyHom hM h𝒜 i _
    (TwistingCocycle.indexCohomologyD_leadingFamily hM
      (twistedCochainComplexXEquiv (S.m i).mem_graded (S.m i).twisting hM n x).property hDf hf)
    (hcl i)
  set ν := S.ν (leOfHom g)
  -- The image of `x` at `j` is cohomologous to a cocycle of top index `p`.
  set Φx := (ν.continuationHom hM).f n x
  have hΦx : ((S.m j).twistedCochainComplex dM hM).d n (n + 1) Φx = 0 := by
    rw [HomologicalComplex.Hom.comm_apply, hx, map_zero]
  have hEΦx := ν.continuationHom_f_apply hM n x
  have hΦf : ∀ y, p + 1 < S.ind j y →
      (twistedCochainComplexXEquiv (S.m j).mem_graded (S.m j).twisting hM n Φx : S.P j → M) y =
        0 := fun y hy ↦ by
    rw [hEΦx]
    exact (mem_twistedIndexFiltration_iff _).1 (continuationMap_mem_twistedIndexFiltration ν.ν
      (fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜) ((mem_twistedIndexFiltration_iff _).2 hf)) y hy
  obtain ⟨x', hx', hf', hΦxx'⟩ := (S.m j).exists_homologyπ_eq_of_indexCohomologyD_eq hM Φx hΦx
    hΦf e (he.trans (TwistingCocycle.leadingFamily_eq_indexCohomologyHom hM h𝒜 ν _ hDf hf _
      ((twistedCochainComplex_d_eq_zero_iff _ _ _ rfl Φx).1 hΦx) hΦf hEΦx).symm)
  refine ⟨j, g, x', hx', hf', ?_⟩
  rw [homologyFunctor_map]
  exact (HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk _ x (n + 1) (by simp) hx).trans
    hΦxx'

include h𝒜 in
/-- The induction behind `exists_homologyFunctor_map_eq_zero_of_cohomologyGrading_eq_bot`, on the
top index `p` of a cocycle: below `k₀ - n` the cocycle is a coboundary, and at each index from
`k₀ - n` on, the classical continuation maps kill the leading family, which lowers the top index
after a continuation. -/
private theorem exists_homologyFunctor_map_homologyπ_eq_zero {k₀ n : ℤ}
    (hk₀ : ∀ k < k₀, hM.cohomologyGrading k = ⊥)
    (hcl : ∀ q, k₀ ≤ n + q → ∀ i (c : (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).obj i),
      ∃ j, ∃ g : i ⟶ j, (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).map g c = 0)
    (p : ℤ) (i : ι) (x : ((S.m i).twistedCochainComplex dM hM).X n)
    (hx : ((S.m i).twistedCochainComplex dM hM).d n (n + 1) x = 0)
    (hf : ∀ y, p < S.ind i y →
      (twistedCochainComplexXEquiv (S.m i).mem_graded (S.m i).twisting hM n x : S.P i → M) y = 0) :
    ∃ j, ∃ g : i ⟶ j, (S.homologyFunctor hM n).map g
      (((S.m i).twistedCochainComplex dM hM).homologyπ n
        (((S.m i).twistedCochainComplex dM hM).moduleCatCyclesMk x (n + 1) (by simp) hx)) = 0 := by
  induction p using Int.inductionOn' (b := k₀ - n - 1) generalizing i x with
  | zero =>
    exact ⟨i, 𝟙 i, (congrArg _ ((S.m i).homologyπ_eq_zero_of_lt hM hk₀ (by lia) x hx hf)).trans
      (map_zero _)⟩
  | pred p hp _ =>
    exact ⟨i, 𝟙 i, (congrArg _ ((S.m i).homologyπ_eq_zero_of_lt hM hk₀ (by lia) x hx hf)).trans
      (map_zero _)⟩
  | succ p hp ih =>
    obtain ⟨j, g, x', hx', hf', hxx'⟩ :=
      S.exists_homologyFunctor_map_homologyπ_eq_of_forall_lt hM h𝒜 (hcl (p + 1) (by lia)) i x hx hf
    obtain ⟨l, g', hg'⟩ := ih j x' hx' hf'
    refine ⟨l, g ≫ g', ?_⟩
    rw [Functor.map_comp]
    exact (congrArg ((S.homologyFunctor hM n).map g') hxx').trans hg'

include h𝒜 in
/-- **Every class of a continuation system is killed by a transition map when every class of its
classical homology is and the cohomology of `ℳ` is bounded below** (the vanishing case of Theorem
3.49(ii) of Barraud–Damian–Humilière–Oancea under condition (B)). Suppose that the cohomology of
`ℳ` vanishes in every degree below `k₀`, and that in each degree `q` with `k₀ ≤ n + q`, every class
of the classical homology in coefficient degree `n + q` is killed by some transition map. Then
every cohomology class of degree `n` of the system is killed by some transition map. For directed
`ι`, the hypothesis on the classical homology says that the second page vanishes in total degree
`n`. -/
theorem exists_homologyFunctor_map_eq_zero_of_cohomologyGrading_eq_bot {k₀ n : ℤ}
    (hk₀ : ∀ k < k₀, hM.cohomologyGrading k = ⊥)
    (hcl : ∀ q, k₀ ≤ n + q → ∀ i (c : (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).obj i),
      ∃ j, ∃ g : i ⟶ j, (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).map g c = 0)
    (i : ι) (α : (S.homologyFunctor hM n).obj i) :
    ∃ j, ∃ g : i ⟶ j, (S.homologyFunctor hM n).map g α = 0 := by
  obtain ⟨x, hx, rfl⟩ :=
    ((S.m i).twistedCochainComplex dM hM).exists_homologyπ_moduleCatCyclesMk_eq (n + 1) (by simp) α
  obtain ⟨p, hp⟩ := (Set.finite_range (S.ind i)).bddAbove
  exact S.exists_homologyFunctor_map_homologyπ_eq_zero hM h𝒜 hk₀ hcl p i x hx fun y hy ↦
    absurd (hp (Set.mem_range_self y)) (not_le.2 hy)

include h𝒜 in
/-- **The direct limit of a continuation system vanishes when every class of its classical
homology is killed by a transition map and the cohomology of `ℳ` is bounded below** (the vanishing
case of Theorem 3.49(ii) of Barraud–Damian–Humilière–Oancea under condition (B)). If the cohomology
of `ℳ` vanishes in every degree below `k₀`, and in each degree `q` with `k₀ ≤ n + q` every class of
the classical homology in coefficient degree `n + q` is killed by some transition map, then every
colimit of the cohomology of degree `n` of the system is zero. For directed `ι`, the hypothesis on
the classical homology says that the second page vanishes in total degree `n`. -/
theorem isZero_of_isColimit_homologyFunctor_of_cohomologyGrading_eq_bot {k₀ n : ℤ}
    (hk₀ : ∀ k < k₀, hM.cohomologyGrading k = ⊥)
    (hcl : ∀ q, k₀ ≤ n + q → ∀ i (c : (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).obj i),
      ∃ j, ∃ g : i ⟶ j, (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).map g c = 0)
    {c : Cocone (S.homologyFunctor hM n)} (hc : IsColimit c) : IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun i ↦ ?_
  -- Every leg vanishes: each class is killed by a transition map, through which the leg factors.
  ext α
  obtain ⟨j, g, hg⟩ :=
    S.exists_homologyFunctor_map_eq_zero_of_cohomologyGrading_eq_bot hM h𝒜 hk₀ hcl i α
  simp only [Category.comp_id, comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [← c.w g, ModuleCat.comp_apply, hg, map_zero]

include h𝒜 in
/-- The induction behind `exists_homologyFunctor_map_eq_zero_of_le_ind`, on the top index `p` of a
cocycle: below `p₀` the cocycle has no components, and at each index from `p₀` on, the classical
continuation maps kill the leading family, which lowers the top index after a continuation. -/
private theorem exists_homologyFunctor_map_homologyπ_eq_zero_of_le_ind {p₀ n : ℤ}
    (hind : ∀ i x, p₀ ≤ S.ind i x)
    (hcl : ∀ q, p₀ ≤ q → ∀ i (c : (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).obj i),
      ∃ j, ∃ g : i ⟶ j, (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).map g c = 0)
    (p : ℤ) (i : ι) (x : ((S.m i).twistedCochainComplex dM hM).X n)
    (hx : ((S.m i).twistedCochainComplex dM hM).d n (n + 1) x = 0)
    (hf : ∀ y, p < S.ind i y →
      (twistedCochainComplexXEquiv (S.m i).mem_graded (S.m i).twisting hM n x : S.P i → M) y = 0) :
    ∃ j, ∃ g : i ⟶ j, (S.homologyFunctor hM n).map g
      (((S.m i).twistedCochainComplex dM hM).homologyπ n
        (((S.m i).twistedCochainComplex dM hM).moduleCatCyclesMk x (n + 1) (by simp) hx)) = 0 := by
  induction p using Int.inductionOn' (b := p₀ - 1) generalizing i x with
  | zero =>
    exact ⟨i, 𝟙 i, (congrArg _ ((S.m i).homologyπ_eq_zero_of_forall_lt_ind hM
      (fun y ↦ by have := hind i y; lia) x hx hf)).trans (map_zero _)⟩
  | pred p hp _ =>
    exact ⟨i, 𝟙 i, (congrArg _ ((S.m i).homologyπ_eq_zero_of_forall_lt_ind hM
      (fun y ↦ by have := hind i y; lia) x hx hf)).trans (map_zero _)⟩
  | succ p hp ih =>
    obtain ⟨j, g, x', hx', hf', hxx'⟩ :=
      S.exists_homologyFunctor_map_homologyπ_eq_of_forall_lt hM h𝒜 (hcl (p + 1) (by lia)) i x hx hf
    obtain ⟨l, g', hg'⟩ := ih j x' hx' hf'
    refine ⟨l, g ≫ g', ?_⟩
    rw [Functor.map_comp]
    exact (congrArg ((S.homologyFunctor hM n).map g') hxx').trans hg'

include h𝒜 in
/-- **Every class of a continuation system is killed by a transition map when every class of its
classical homology is and the indices of the generators are bounded below** (the vanishing case of
Theorem 3.49(ii) of Barraud–Damian–Humilière–Oancea under a chain-level form of their condition
(A)). Suppose that every generator of the system has index at least `p₀`, and that in each degree
`q ≥ p₀`, every class of the classical homology in coefficient degree `n + q` is killed by some
transition map. Then every cohomology class of degree `n` of the system is killed by some
transition map. No hypothesis on the cohomology of `ℳ` is needed. For directed `ι`, the hypothesis
on the classical homology says that the second page vanishes in total degree `n`. -/
theorem exists_homologyFunctor_map_eq_zero_of_le_ind {p₀ n : ℤ} (hind : ∀ i x, p₀ ≤ S.ind i x)
    (hcl : ∀ q, p₀ ≤ q → ∀ i (c : (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).obj i),
      ∃ j, ∃ g : i ⟶ j, (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).map g c = 0)
    (i : ι) (α : (S.homologyFunctor hM n).obj i) :
    ∃ j, ∃ g : i ⟶ j, (S.homologyFunctor hM n).map g α = 0 := by
  obtain ⟨x, hx, rfl⟩ :=
    ((S.m i).twistedCochainComplex dM hM).exists_homologyπ_moduleCatCyclesMk_eq (n + 1) (by simp) α
  obtain ⟨p, hp⟩ := (Set.finite_range (S.ind i)).bddAbove
  exact S.exists_homologyFunctor_map_homologyπ_eq_zero_of_le_ind hM h𝒜 hind hcl p i x hx
    fun y hy ↦ absurd (hp (Set.mem_range_self y)) (not_le.2 hy)

include h𝒜 in
/-- **The direct limit of a continuation system vanishes when every class of its classical
homology is killed by a transition map and the indices of the generators are bounded below** (the
vanishing case of Theorem 3.49(ii) of Barraud–Damian–Humilière–Oancea under a chain-level form of
their condition (A)). If every generator of the system has index at least `p₀`, and in each degree
`q ≥ p₀` every class of the classical homology in coefficient degree `n + q` is killed by some
transition map, then every colimit of the cohomology of degree `n` of the system is zero, whatever
the cohomology of `ℳ`. For directed `ι`, the hypothesis on the classical homology says that the
second page vanishes in total degree `n`. -/
theorem isZero_of_isColimit_homologyFunctor_of_le_ind {p₀ n : ℤ} (hind : ∀ i x, p₀ ≤ S.ind i x)
    (hcl : ∀ q, p₀ ≤ q → ∀ i (c : (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).obj i),
      ∃ j, ∃ g : i ⟶ j, (S.indexClassicalHomologyFunctor hM h𝒜 (n + q) q).map g c = 0)
    {c : Cocone (S.homologyFunctor hM n)} (hc : IsColimit c) : IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun i ↦ ?_
  -- Every leg vanishes: each class is killed by a transition map, through which the leg factors.
  ext α
  obtain ⟨j, g, hg⟩ := S.exists_homologyFunctor_map_eq_zero_of_le_ind hM h𝒜 hind hcl i α
  simp only [Category.comp_id, comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [← c.w g, ModuleCat.comp_apply, hg, map_zero]

end ContinuationSystem

end TauCeti
