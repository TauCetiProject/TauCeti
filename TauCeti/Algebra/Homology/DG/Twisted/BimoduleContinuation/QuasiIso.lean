/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Data.Fintype.Lattice
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Continuation maps through a bimodule with invertible diagonal are quasi-isomorphisms

Let `ν` be a continuation cocycle through a DG `(𝒜, ℬ)`-bimodule `N`
(`TauCeti.BimoduleContinuationCocycle`) between a twisting cocycle `mP` over `𝒜` and a twisting
cocycle `mQ` over `ℬ` on the same generators `(P, ind)`. Suppose that `ν` vanishes between distinct
generators `x ≠ y` with `ind x ≤ ind y`, and that each diagonal entry makes tensoring a homotopy
equivalence `ℳ → ℳ ⊗_𝒜 N`, `m ↦ m ⊗ ν x x` (`TauCeti.IsHomotopyEquivTmul`). Then the continuation
map from the twisted complex of `ℳ` to the twisted complex of `ℳ ⊗_𝒜 N` is a quasi-isomorphism
(`TauCeti.BimoduleContinuationCocycle.quasiIso_continuationHom`). Over a bimodule concentrated in
cohomological degrees `≤ 0`, it suffices that `ν` vanishes between distinct generators of equal
index (`TauCeti.BimoduleContinuationCocycle.quasiIso_continuationHom_of_nonpos`).

This is the bimodule form of `TauCeti.ContinuationCocycle.quasiIso_continuationHom`, and the proof
is the same induction on the number of generators. A generator `x` of maximal index spans a quotient
complex, with the twisted complex of the other generators as subcomplex
(`TauCeti.TwistingCocycle.restrictShortComplex_shortExact`), and `ν` maps this short exact sequence
for `ℳ` to the one for `ℳ ⊗_𝒜 N`
(`TauCeti.BimoduleContinuationCocycle.restrictShortComplexMap`). On the quotient, which has the
single generator `x`, the twisting cocycles vanish and the continuation map is `m ↦ m ⊗ ν x x`,
generator by generator, so a homotopy inverse of tensoring gives preimages of cycles up to
boundaries and bounding chains for cycles whose image bounds. The homotopies need not be
homogeneous: a boundary of a non-homogeneous chain is the boundary of its homogeneous component of
the right degree. The two out of three property for the middle map of a morphism of short exact
sequences (`HomologicalComplex.HomologySequence.quasiIso_τ₂`) concludes.

For the chain bimodule `C_*(P_{x₀→x₁} X)` of Moore paths and diagonal entries the point chains of
paths, tensoring is the basepoint change of DG local systems along a path, which is a homotopy
equivalence. This is how changing the basepoint of the Barraud–Cornea cocycle does not change the
twisted cohomology.

## Main definitions

* `TauCeti.IsHomotopyEquivTmul M N n`: tensoring with `n : N` is a homotopy equivalence
  `ℳ → ℳ ⊗_𝒜 N` of complexes over the ground ring.
* `TauCeti.BimoduleContinuationCocycle.restrictSubcomplex`,
  `TauCeti.BimoduleContinuationCocycle.restrictQuotient`: the restrictions of a continuation
  cocycle through `N` to subcomplexes and quotient complexes.
* `TauCeti.BimoduleContinuationCocycle.restrictShortComplexMap`: the continuation morphism as a
  morphism of short exact sequences.

## Main results

* `TauCeti.BimoduleContinuationCocycle.quasiIso_continuationHom`: a continuation cocycle through
  `N`, vanishing between distinct generators `x, y` with `ind x ≤ ind y` and with diagonal entries
  along which tensoring is a homotopy equivalence, induces quasi-isomorphisms of twisted complexes.
* `TauCeti.BimoduleContinuationCocycle.quasiIso_continuationHom_of_nonpos`: over a nonpositively
  graded bimodule, it suffices that the cocycle vanishes between distinct generators of equal index.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 4 and 6.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}

/-- **Tensoring with `n` is a homotopy equivalence** `ℳ → ℳ ⊗_𝒜 N`, `m ↦ m ⊗ n`, of complexes over
the ground ring: there is a degree-preserving map `r` back, commuting with the differentials, such
that both composites differ from the identities by `d K + K d`. The homotopies need not be
homogeneous. -/
def IsHomotopyEquivTmul (M : DGRightModuleCat.{uR, uA, uM} hA)
    (N : DGBimoduleCat.{uR, uA, uB, uN} hA hB) (n : N) : Prop :=
  ∃ r : tensorBimoduleObj M N →ₗ[R] M,
    (∀ k t, t ∈ (tensorBimoduleObj M N).grading k → r t ∈ M.grading k) ∧
    (∀ t, M.differential (r t) = r ((tensorBimoduleObj M N).differential t)) ∧
    (∃ K : M →ₗ[R] M, ∀ m, r (tmul R A m n) = m + M.differential (K m) + K (M.differential m)) ∧
    ∃ K' : tensorBimoduleObj M N →ₗ[R] tensorBimoduleObj M N, ∀ t,
      tmul R A (r t) n = t + (tensorBimoduleObj M N).differential (K' t) +
        K' ((tensorBimoduleObj M N).differential t)

/-- Unfold `TauCeti.IsHomotopyEquivTmul`. -/
theorem isHomotopyEquivTmul_iff {M : DGRightModuleCat.{uR, uA, uM} hA} {n : N} :
    IsHomotopyEquivTmul M N n ↔ ∃ r : tensorBimoduleObj M N →ₗ[R] M,
      (∀ k t, t ∈ (tensorBimoduleObj M N).grading k → r t ∈ M.grading k) ∧
      (∀ t, M.differential (r t) = r ((tensorBimoduleObj M N).differential t)) ∧
      (∃ K : M →ₗ[R] M, ∀ m, r (tmul R A m n) = m + M.differential (K m) + K (M.differential m)) ∧
      ∃ K' : tensorBimoduleObj M N →ₗ[R] tensorBimoduleObj M N, ∀ t,
        tmul R A (r t) n = t + (tensorBimoduleObj M N).differential (K' t) +
          K' ((tensorBimoduleObj M N).differential t) :=
  Iff.rfl

namespace BimoduleContinuationCocycle

/-! ### Restriction to subcomplexes and quotient complexes -/

section Restrict

variable {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  (ν : BimoduleContinuationCocycle mP mQ N)

/-- The restriction of a continuation cocycle `ν : mP → mQ` through `N` to the subcomplexes of sets
`S ⊆ P` and `S' ⊆ Q` of generators which the twisted differentials never leave, when `ν` never
leaves them either: `ν x y = 0` for `x ∈ S` and `y ∉ S'`. -/
def restrictSubcomplex (S : Set P) [DecidablePred (· ∈ S)]
    (hS : ∀ x y, x ∈ S → y ∉ S → mP.m x y = 0) (S' : Set Q) [DecidablePred (· ∈ S')]
    (hS' : ∀ x y, x ∈ S' → y ∉ S' → mQ.m x y = 0) (hν : ∀ x y, x ∈ S → y ∉ S' → ν.ν x y = 0) :
    BimoduleContinuationCocycle (mP.restrict S (mP.mul_eq_zero_of_forall_eq_zero hS))
      (mQ.restrict S' (mQ.mul_eq_zero_of_forall_eq_zero hS')) N where
  ν x y := ν.ν x y
  mem_graded x y := ν.mem_graded x y
  continuation x y := by
    rw [ν.continuation]
    congr 1
    · exact Finset.sum_congr_set S _ _ (fun _ _ ↦ by rw [TwistingCocycle.restrict_m]) fun z hz ↦ by
        rw [hS x z x.property hz, zero_smul]
    · exact Finset.sum_congr_set S' _ _ (fun _ _ ↦ by rw [TwistingCocycle.restrict_m]) fun z hz ↦ by
        rw [hν x z x.property hz, smul_zero, smul_zero]

@[simp]
theorem restrictSubcomplex_ν (S : Set P) [DecidablePred (· ∈ S)]
    (hS : ∀ x y, x ∈ S → y ∉ S → mP.m x y = 0) (S' : Set Q) [DecidablePred (· ∈ S')]
    (hS' : ∀ x y, x ∈ S' → y ∉ S' → mQ.m x y = 0) (hν : ∀ x y, x ∈ S → y ∉ S' → ν.ν x y = 0)
    (x : S) (y : S') : (ν.restrictSubcomplex S hS S' hS' hν).ν x y = ν.ν x y :=
  (rfl)

/-- The restriction of a continuation cocycle `ν : mP → mQ` through `N` to the quotient complexes of
sets `T ⊆ P` and `T' ⊆ Q` of generators which the twisted differentials never enter from outside,
when `ν` never enters `T'` from outside `T`: `ν x y = 0` for `x ∉ T` and `y ∈ T'`. -/
def restrictQuotient (T : Set P) [DecidablePred (· ∈ T)]
    (hT : ∀ x y, x ∉ T → y ∈ T → mP.m x y = 0) (T' : Set Q) [DecidablePred (· ∈ T')]
    (hT' : ∀ x y, x ∉ T' → y ∈ T' → mQ.m x y = 0) (hν : ∀ x y, x ∉ T → y ∈ T' → ν.ν x y = 0) :
    BimoduleContinuationCocycle (mP.restrict T (mP.mul_eq_zero_of_forall_eq_zero' hT))
      (mQ.restrict T' (mQ.mul_eq_zero_of_forall_eq_zero' hT')) N where
  ν x y := ν.ν x y
  mem_graded x y := ν.mem_graded x y
  continuation x y := by
    rw [ν.continuation]
    congr 1
    · exact Finset.sum_congr_set T _ _ (fun _ _ ↦ by rw [TwistingCocycle.restrict_m]) fun z hz ↦ by
        rw [hν z y hz y.property, smul_zero]
    · exact Finset.sum_congr_set T' _ _ (fun _ _ ↦ by rw [TwistingCocycle.restrict_m]) fun z hz ↦ by
        rw [hT' z y hz y.property, op_zero, zero_smul, smul_zero]

@[simp]
theorem restrictQuotient_ν (T : Set P) [DecidablePred (· ∈ T)]
    (hT : ∀ x y, x ∉ T → y ∈ T → mP.m x y = 0) (T' : Set Q) [DecidablePred (· ∈ T')]
    (hT' : ∀ x y, x ∉ T' → y ∈ T' → mQ.m x y = 0) (hν : ∀ x y, x ∉ T → y ∈ T' → ν.ν x y = 0)
    (x : T) (y : T') : (ν.restrictQuotient T hT T' hT' hν).ν x y = ν.ν x y :=
  (rfl)

variable [DecidableEq P] [DecidableEq Q] (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

/-- **The continuation morphism through `N` carries the subcomplex of `S` into the subcomplex of
`S'`**, when `ν x y = 0` for `x ∈ S` and `y ∉ S'`. -/
@[reassoc]
theorem ofRestrict_continuationHom_comp (S : Set P) [DecidablePred (· ∈ S)]
    (hS : ∀ x y, x ∈ S → y ∉ S → mP.m x y = 0) (S' : Set Q) [DecidablePred (· ∈ S')]
    (hS' : ∀ x y, x ∈ S' → y ∉ S' → mQ.m x y = 0) (hν : ∀ x y, x ∈ S → y ∉ S' → ν.ν x y = 0) :
    (ContinuationCocycle.ofRestrict mP hA.map_one_eq_zero S hS).continuationHom
        M.isDGRightModule ≫ ν.continuationHom M =
      (ν.restrictSubcomplex S hS S' hS' hν).continuationHom M ≫
        (ContinuationCocycle.ofRestrict mQ hB.map_one_eq_zero S' hS').continuationHom
          (tensorBimoduleObj M N).isDGRightModule := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
  refine (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
    (tensorBimoduleObj M N).isDGRightModule n).injective (Subtype.ext (funext fun y ↦ ?_))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ContinuationCocycle.continuationHom_f_apply,
    ContinuationCocycle.continuationMap_ofRestrict_apply]
  rw [continuationHom_f_apply, ContinuationCocycle.continuationHom_f_apply,
    bimoduleContinuationMap_apply]
  simp only [ContinuationCocycle.continuationMap_ofRestrict_apply]
  split_ifs with hy
  · rw [continuationHom_f_apply, bimoduleContinuationMap_apply]
    exact Finset.sum_congr_set S _ _ (fun x hx ↦ by simp [hx]) fun x hx ↦ by simp [hx]
  · exact Finset.sum_eq_zero fun x _ ↦ by
      split_ifs with hx
      · rw [hν x y hx hy, tmul_zero]
      · rw [zero_tmul]

/-- **The continuation morphism through `N` commutes with the projections onto quotient
complexes**, when `ν` never enters `T'` from outside `T`. -/
@[reassoc]
theorem toRestrict_continuationHom_comp (T : Set P) [DecidablePred (· ∈ T)]
    (hT : ∀ x y, x ∉ T → y ∈ T → mP.m x y = 0) (T' : Set Q) [DecidablePred (· ∈ T')]
    (hT' : ∀ x y, x ∉ T' → y ∈ T' → mQ.m x y = 0) (hν : ∀ x y, x ∉ T → y ∈ T' → ν.ν x y = 0) :
    (ContinuationCocycle.toRestrict mP hA.map_one_eq_zero T hT).continuationHom
        M.isDGRightModule ≫ (ν.restrictQuotient T hT T' hT' hν).continuationHom M =
      ν.continuationHom M ≫
        (ContinuationCocycle.toRestrict mQ hB.map_one_eq_zero T' hT').continuationHom
          (tensorBimoduleObj M N).isDGRightModule := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
  refine (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _) (TwistingCocycle.twisting _)
    (tensorBimoduleObj M N).isDGRightModule n).injective (Subtype.ext (funext fun y ↦ ?_))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [continuationHom_f_apply, ContinuationCocycle.continuationHom_f_apply,
    ContinuationCocycle.continuationHom_f_apply,
    ContinuationCocycle.continuationMap_toRestrict_apply, continuationHom_f_apply,
    bimoduleContinuationMap_apply, bimoduleContinuationMap_apply]
  simp only [restrictQuotient_ν, ContinuationCocycle.continuationMap_toRestrict_apply]
  exact (Finset.sum_congr_set T _ _ (fun _ _ ↦ rfl) fun x hx ↦ by
    rw [hν x y hx y.property, tmul_zero]).symm

variable (S T : Set P) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
  (hS : ∀ x y, x ∈ S → y ∉ S → mP.m x y = 0) (hST : ∀ x, x ∈ T ↔ x ∉ S)
  (S' T' : Set Q) [DecidablePred (· ∈ S')] [DecidablePred (· ∈ T')]
  (hS' : ∀ x y, x ∈ S' → y ∉ S' → mQ.m x y = 0) (hST' : ∀ x, x ∈ T' ↔ x ∉ S')
  (hν : ∀ x y, x ∈ S → y ∉ S' → ν.ν x y = 0)

/-- **The continuation morphism through `N` as a morphism of short exact sequences**: when `ν` never
leaves the subcomplexes of `S` and `S'`, it maps the extension of the twisted complex of `ℳ` on the
complement `T` of `S` by the one on `S` to the extension of the twisted complex of `ℳ ⊗_𝒜 N` on
`T'` by the one on `S'`. -/
noncomputable def restrictShortComplexMap :
    mP.restrictShortComplex M.isDGRightModule S T hS hST ⟶
      mQ.restrictShortComplex (tensorBimoduleObj M N).isDGRightModule S' T' hS' hST' where
  τ₁ := (ν.restrictSubcomplex S hS S' hS' hν).continuationHom M
  τ₂ := ν.continuationHom M
  τ₃ := (ν.restrictQuotient T (mP.forall_eq_zero_of_compl hS hST) T'
    (mQ.forall_eq_zero_of_compl hS' hST')
    (fun x y hx hy ↦ hν x y (by simpa [hST] using hx) ((hST' y).1 hy))).continuationHom M
  comm₁₂ := (ν.ofRestrict_continuationHom_comp M S hS S' hS' hν).symm
  comm₂₃ := (ν.toRestrict_continuationHom_comp M T _ T' _ _).symm

@[simp]
theorem restrictShortComplexMap_τ₁ :
    (ν.restrictShortComplexMap M S T hS hST S' T' hS' hST' hν).τ₁ =
      (ν.restrictSubcomplex S hS S' hS' hν).continuationHom M :=
  (rfl)

@[simp]
theorem restrictShortComplexMap_τ₂ :
    (ν.restrictShortComplexMap M S T hS hST S' T' hS' hST' hν).τ₂ = ν.continuationHom M :=
  (rfl)

@[simp]
theorem restrictShortComplexMap_τ₃ :
    (ν.restrictShortComplexMap M S T hS hST S' T' hS' hST' hν).τ₃ =
      (ν.restrictQuotient T (mP.forall_eq_zero_of_compl hS hST) T'
        (mQ.forall_eq_zero_of_compl hS' hST')
        (fun x y hx hy ↦ hν x y (by simpa [hST] using hx) ((hST' y).1 hy))).continuationHom M :=
  (rfl)

end Restrict

/-! ### At most one generator -/

section Subsingleton

variable {P : Type uP} [Fintype P] [Subsingleton P] {ind : P → ℤ}
  {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB P ind}
  (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

omit [GradedAlgebra 𝒜] in
/-- On at most one generator a twisting cocycle vanishes, by one-sidedness. -/
private theorem m_eq_zero_of_subsingleton (m : TwistingCocycle 𝒜 dA P ind) (x y : P) :
    m.m x y = 0 :=
  m.one_sided x y (congrArg ind (Subsingleton.elim x y)).le

omit [GradedAlgebra 𝒜] in
/-- On at most one generator the twisted differential is the differential of the coefficients,
applied pointwise. -/
private theorem twistedDifferential_of_subsingleton {L : Type*} [AddCommGroup L] [Module R L]
    [Module Aᵐᵒᵖ L] [SMulCommClass R Aᵐᵒᵖ L] {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ]
    (m : TwistingCocycle 𝒜 dA P ind) (dL : L →ₗ[R] L) (g : P → L) :
    twistedDifferential m.m ℒ dL g = fun p ↦ dL (g p) := by
  funext p
  simp [twistedDifferential_apply, m_eq_zero_of_subsingleton]

/-- On one generator, `Ψ (α ⊗ x) = (α ⊗ ν x x) ⊗ x`. -/
private theorem bimoduleContinuationMap_apply_of_subsingleton
    (ν : BimoduleContinuationCocycle mP mQ N) (f : P → M) (p : P) :
    bimoduleContinuationMap M N ν.ν f p = tmul R A (f p) (ν.ν p p) := by
  rw [bimoduleContinuationMap_apply, Fintype.sum_subsingleton _ p]

/-- On at most one generator, with diagonal entries along which tensoring is a homotopy equivalence,
every cycle `g` of the target is the image of the cycle `r ∘ g` up to the boundary of `-K' ∘ g`. -/
private theorem exists_d_eq_sub_continuationHom_f_of_subsingleton
    (ν : BimoduleContinuationCocycle mP mQ N) (hdiag : ∀ x, IsHomotopyEquivTmul M N (ν.ν x x))
    (n : ℤ) (y : (mQ.twistedCochainComplex (tensorBimoduleObj M N).differential
      (tensorBimoduleObj M N).isDGRightModule).X n)
    (hy : ((mQ.twistedCochainComplex (tensorBimoduleObj M N).differential
      (tensorBimoduleObj M N).isDGRightModule).d n (n + 1)).hom y = 0) :
    ∃ x : (mP.twistedCochainComplex M.differential M.isDGRightModule).X n,
      ((mP.twistedCochainComplex M.differential M.isDGRightModule).d n (n + 1)).hom x = 0 ∧
      ∃ b, ((mQ.twistedCochainComplex (tensorBimoduleObj M N).differential
        (tensorBimoduleObj M N).isDGRightModule).d (n - 1) n).hom b =
          y - ((ν.continuationHom M).f n).hom x := by
  choose r hr hdr _ hK' using fun x ↦ isHomotopyEquivTmul_iff.1 (hdiag x)
  choose K' hK' using hK'
  set g := (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
    (tensorBimoduleObj M N).isDGRightModule n y : P → tensorBimoduleObj M N)
  have hdg : ∀ p, (tensorBimoduleObj M N).differential (g p) = 0 := fun p ↦ by
    have := (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl y).1 hy
    rw [twistedDifferential_of_subsingleton] at this
    exact congrFun this p
  refine ⟨(twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule n).symm
    ⟨fun p ↦ r p (g p), (mem_twistedTotalGrading_iff).2 fun p ↦
      hr p _ _ ((mem_twistedTotalGrading_iff).1
        (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
          (tensorBimoduleObj M N).isDGRightModule n y).property p)⟩, ?_, ?_⟩
  · rw [twistedCochainComplex_d_eq_zero_iff _ _ _ rfl, LinearEquiv.apply_symm_apply,
      twistedDifferential_of_subsingleton]
    funext p
    simp [hdr, hdg]
  · refine LinearMap.mem_range.1 (mem_range_twistedCochainComplex_d_of_twistedDifferential_eq
      _ _ _ (sub_add_cancel n 1) _ (v := fun p ↦ -K' p (g p)) ?_)
    rw [twistedDifferential_of_subsingleton, map_sub, Submodule.coe_sub, continuationHom_f_apply,
      LinearEquiv.apply_symm_apply]
    funext p
    rw [Pi.sub_apply, bimoduleContinuationMap_apply_of_subsingleton, hK', hdg, map_zero, add_zero,
      map_neg]
    abel

/-- On at most one generator, with diagonal entries along which tensoring is a homotopy equivalence,
a cycle `f` of the source whose image is the boundary of `g` is the boundary of `r ∘ g - K ∘ f`. -/
private theorem exists_d_eq_of_continuationHom_f_eq_d_of_subsingleton
    (ν : BimoduleContinuationCocycle mP mQ N) (hdiag : ∀ x, IsHomotopyEquivTmul M N (ν.ν x x))
    (n : ℤ) (x : (mP.twistedCochainComplex M.differential M.isDGRightModule).X n)
    (hx : ((mP.twistedCochainComplex M.differential M.isDGRightModule).d n (n + 1)).hom x = 0)
    (b : (mQ.twistedCochainComplex (tensorBimoduleObj M N).differential
      (tensorBimoduleObj M N).isDGRightModule).X (n - 1))
    (hb : ((mQ.twistedCochainComplex (tensorBimoduleObj M N).differential
      (tensorBimoduleObj M N).isDGRightModule).d (n - 1) n).hom b =
        ((ν.continuationHom M).f n).hom x) :
    ∃ a, ((mP.twistedCochainComplex M.differential M.isDGRightModule).d (n - 1) n).hom a = x := by
  choose r _ hdr hK _ using fun x ↦ isHomotopyEquivTmul_iff.1 (hdiag x)
  choose K hK using hK
  set f := (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule n x : P → M)
  set g := (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
    (tensorBimoduleObj M N).isDGRightModule (n - 1) b : P → tensorBimoduleObj M N)
  have hdf : ∀ p, M.differential (f p) = 0 := fun p ↦ by
    have := (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl x).1 hx
    rw [twistedDifferential_of_subsingleton] at this
    exact congrFun this p
  have hdg : ∀ p, (tensorBimoduleObj M N).differential (g p) = tmul R A (f p) (ν.ν p p) :=
    fun p ↦ by
      have := congrArg (fun z ↦ (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
        (tensorBimoduleObj M N).isDGRightModule n z : P → tensorBimoduleObj M N) p) hb
      simp only at this
      rwa [twistedCochainComplexXEquiv_d_of_add_one_eq _ _ _ (sub_add_cancel n 1),
        twistedDifferential_of_subsingleton, continuationHom_f_apply,
        bimoduleContinuationMap_apply_of_subsingleton] at this
  refine LinearMap.mem_range.1 (mem_range_twistedCochainComplex_d_of_twistedDifferential_eq
    _ _ _ (sub_add_cancel n 1) _ (v := fun p ↦ r p (g p) - K p (f p)) ?_)
  rw [twistedDifferential_of_subsingleton]
  funext p
  rw [map_sub, hdr, hdg, hK, hdf, map_zero, add_zero, add_sub_cancel_right]

/-- On at most one generator, a continuation cocycle through `N` whose diagonal entries `ν x x` make
tensoring a homotopy equivalence induces a quasi-isomorphism of twisted complexes. -/
private theorem quasiIso_continuationHom_of_subsingleton (ν : BimoduleContinuationCocycle mP mQ N)
    (hdiag : ∀ x, IsHomotopyEquivTmul M N (ν.ν x x)) : QuasiIso (ν.continuationHom M) :=
  ⟨fun n ↦ (CochainComplex.moduleCat_quasiIsoAt_iff _ n).2
    ⟨exists_d_eq_sub_continuationHom_f_of_subsingleton M ν hdiag n,
      exists_d_eq_of_continuationHom_f_eq_d_of_subsingleton M ν hdiag n⟩⟩

end Subsingleton

/-! ### The induction on the number of generators -/

variable (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

/-- The induction behind `TauCeti.BimoduleContinuationCocycle.quasiIso_continuationHom`, on the
number `n` of generators: a generator of maximal index spans a quotient complex, on which the
continuation map is a quasi-isomorphism by the case of one generator, and the other generators span
a subcomplex, on which it is a quasi-isomorphism by induction. -/
private theorem quasiIso_continuationHom_of_card_eq (n : ℕ) :
    ∀ {P : Type uP} [Fintype P] {ind : P → ℤ} {mP : TwistingCocycle 𝒜 dA P ind}
      {mQ : TwistingCocycle ℬ dB P ind} (ν : BimoduleContinuationCocycle mP mQ N),
      Fintype.card P = n → (∀ x y, ind x ≤ ind y → x ≠ y → ν.ν x y = 0) →
      (∀ x, IsHomotopyEquivTmul M N (ν.ν x x)) → QuasiIso (ν.continuationHom M) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ ind mP mQ ν hn hν hdiag
  classical
  cases isEmpty_or_nonempty P with
  | inl _ => exact quasiIso_continuationHom_of_subsingleton M ν hdiag
  | inr _ =>
    -- Split off a generator `x` of maximal index: the others span a subcomplex `S`, and `x`
    -- spans the quotient complex `T`.
    obtain ⟨x, hx⟩ := Finite.exists_max ind
    let S : Set P := {y | y ≠ x}
    let T : Set P := {y | y = x}
    have hST : ∀ y, y ∈ T ↔ y ∉ S := fun y ↦ by simp [S, T]
    have hSP : ∀ a b, a ∈ S → b ∉ S → mP.m a b = 0 :=
      fun a b _ hb ↦ mP.one_sided a b (by rw [not_not.1 hb]; exact hx a)
    have hSQ : ∀ a b, a ∈ S → b ∉ S → mQ.m a b = 0 :=
      fun a b _ hb ↦ mQ.one_sided a b (by rw [not_not.1 hb]; exact hx a)
    have hνS : ∀ a b, a ∈ S → b ∉ S → ν.ν a b = 0 := fun a b ha hb ↦
      hν a b (by rw [not_not.1 hb]; exact hx a) (by rw [not_not.1 hb]; exact ha)
    let φ := ν.restrictShortComplexMap M S T hSP hST S T hSQ hST hνS
    -- On the subcomplex of `S` the continuation map is a quasi-isomorphism by induction.
    have h₁ : QuasiIso φ.τ₁ := by
      rw [restrictShortComplexMap_τ₁]
      exact ih _ (hn ▸ Fintype.card_subtype_lt (x := x) (by simp [S])) _ rfl
        (fun a b hab hne ↦ by simpa using hν a b hab (Subtype.coe_injective.ne hne))
        fun a ↦ hdiag a
    -- On the quotient complex of `T = {x}` it is a quasi-isomorphism by the case of one
    -- generator.
    have : Subsingleton T := ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
    have h₃ : QuasiIso φ.τ₃ := quasiIso_continuationHom_of_subsingleton M _ fun a ↦ hdiag a
    -- So it is a quasi-isomorphism on the whole complex, by two out of three.
    have := HomologicalComplex.HomologySequence.quasiIso_τ₂ φ
      (mP.restrictShortComplex_shortExact M.isDGRightModule S T hSP hST)
      (mQ.restrictShortComplex_shortExact (tensorBimoduleObj M N).isDGRightModule S T hSQ hST)
      h₁ h₃
    rwa [restrictShortComplexMap_τ₂] at this

variable {P : Type uP} [Fintype P] {ind : P → ℤ} {mP : TwistingCocycle 𝒜 dA P ind}
  {mQ : TwistingCocycle ℬ dB P ind}

/-- **A continuation cocycle through `N` with homotopy-invertible diagonal induces
quasi-isomorphisms.** Let `ν` be a continuation cocycle through `N` between twisting cocycles on the
same generators `(P, ind)`, which vanishes between distinct generators `x ≠ y` with
`ind x ≤ ind y`, and whose diagonal entries make tensoring a homotopy equivalence
`ℳ → ℳ ⊗_𝒜 N`, `m ↦ m ⊗ ν x x`. Then its continuation map from the twisted complex of `ℳ` to the
twisted complex of `ℳ ⊗_𝒜 N` is a quasi-isomorphism. -/
theorem quasiIso_continuationHom (ν : BimoduleContinuationCocycle mP mQ N)
    (hν : ∀ x y, ind x ≤ ind y → x ≠ y → ν.ν x y = 0)
    (hdiag : ∀ x, IsHomotopyEquivTmul M N (ν.ν x x)) : QuasiIso (ν.continuationHom M) :=
  quasiIso_continuationHom_of_card_eq M _ ν rfl hν hdiag

/-- Over a bimodule concentrated in cohomological degrees `≤ 0`, the entries `ν x y` with
`ind x < ind y` vanish for degree reasons. -/
theorem ν_eq_zero_of_lt_of_nonpos (ν : BimoduleContinuationCocycle mP mQ N)
    (hN : ∀ n, 0 < n → N.grading n = ⊥) {x y : P} (hxy : ind x < ind y) : ν.ν x y = 0 := by
  have h := ν.mem_graded x y
  rwa [hN _ (by omega), Submodule.mem_bot] at h

/-- **A continuation cocycle through a nonpositively graded bimodule induces quasi-isomorphisms
when it vanishes between distinct generators of equal index and its diagonal is invertible up to
homotopy.** -/
theorem quasiIso_continuationHom_of_nonpos (ν : BimoduleContinuationCocycle mP mQ N)
    (hN : ∀ n, 0 < n → N.grading n = ⊥) (hν : ∀ x y, ind x = ind y → x ≠ y → ν.ν x y = 0)
    (hdiag : ∀ x, IsHomotopyEquivTmul M N (ν.ν x x)) : QuasiIso (ν.continuationHom M) :=
  ν.quasiIso_continuationHom M (fun x y hxy hne ↦ hxy.lt_or_eq.elim
    (fun hlt ↦ ν.ν_eq_zero_of_lt_of_nonpos hN hlt) (fun heq ↦ hν x y heq hne)) hdiag

end BimoduleContinuationCocycle

end TauCeti
