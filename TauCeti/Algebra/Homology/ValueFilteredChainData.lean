/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.PiDegree
public import TauCeti.Algebra.Homology.CochainComplex.Offset
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.LinearAlgebra.Pi.RestrictProj
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Complexes on a product filtered by a value on the generators

Value-filtered chain data (`TauCeti.ValueFilteredChainData`) on modules `N i` indexed by
generators `i : ι` consist of a value `v i` in a linear order, a degree `deg i : ℤ`, and a
square-zero differential `d` on the product `∀ i, N i`, of degree one for the grading by `deg`
(`TauCeti.piDegreePiece`), whose component from `i` to `j` vanishes unless `v j < v i`. The Morse
complex of a Morse function, with generators the critical points valued by the critical values, is
the motivating example. This file filters such data by values.

* **Chains with values in a set.** For a set `s` of values, the chains with values in `s`
  (`TauCeti.ValueFilteredChainData.chainsOn`) are the families vanishing at the generators whose
  value lies outside `s`, and `TauCeti.ValueFilteredChainData.restrict` projects onto them. The
  differential with values in `s` (`TauCeti.ValueFilteredChainData.boundaryOn`) is `d` followed by
  this projection. For an order-connected `s` it squares to zero on the chains with values in `s`,
  because a composite `i → j → k` of nonzero components has `v k < v j < v i`. So the chains with
  values in `s`, graded by degree (`TauCeti.ValueFilteredChainData.gradingOn`), form the
  **complex with values in `s`** (`TauCeti.ValueFilteredChainData.complexOn`).
* **Inclusions and restrictions.** The chains with values in a lower part of `t` form a subcomplex
  of those with values in `t` (`TauCeti.ValueFilteredChainData.complexOnInclusion`), and projecting
  onto an upper part of `t` is a cochain map
  (`TauCeti.ValueFilteredChainData.complexOnRestriction`).
* **Sublevels and bands.** For `a ≤ b`, the sequence `0 → C(Iic a) → C(Iic b) → C(Ioc a b) → 0` of
  the sublevel of `a`, the sublevel of `b` and the band between them is short exact
  (`TauCeti.ValueFilteredChainData.bandSequence_shortExact`). When all values in a set agree, its
  complex has zero differential (`TauCeti.ValueFilteredChainData.complexOn_d_eq_zero`).
* **Comparison along a linear equivalence.** A linear equivalence `Φ` between the products of the
  modules of two value-filtered chain data, commuting with the projections onto the chains with
  values in `s`, shifting the degree by a constant `m` and intertwining the differentials,
  identifies the cohomology in degree `i` of the complex of the first with values in `s` with the
  cohomology in degree `i + m` of the complex of the second
  (`TauCeti.ValueFilteredChainData.complexOnHomologyEquivOfLinearEquiv`). Reading Morse cochains of
  `f` as Morse chains of `-f` is such an equivalence, with `m = -n` on a manifold of dimension `n`,
  which gives Poincaré–Lefschetz duality for the bands of a Morse function.

The projection onto the chains with values in `s` is the projection `TauCeti.restrictProj` onto the
generators with value in `s`. The lemma `TauCeti.ValueFilteredChainData.restrict_eq_restrictProj`
lets one use any decidable predicate selecting those generators.

## Main declarations

* `TauCeti.ValueFilteredChainData`: value-filtered chain data.
* `TauCeti.ValueFilteredChainData.chainsOn`, `TauCeti.ValueFilteredChainData.restrict`: the chains
  with values in a set, and the projection onto them.
* `TauCeti.ValueFilteredChainData.boundaryOn`: the differential with values in a set.
* `TauCeti.ValueFilteredChainData.complexOn`: the complex with values in a set.
* `TauCeti.ValueFilteredChainData.complexOnInclusion`,
  `TauCeti.ValueFilteredChainData.complexOnRestriction`: the cochain maps for a lower and for an
  upper part.
* `TauCeti.ValueFilteredChainData.bandSequence`,
  `TauCeti.ValueFilteredChainData.bandSequence_shortExact`: the short exact sequence of a sublevel,
  a larger sublevel and the band between them.
* `TauCeti.ValueFilteredChainData.complexOn_d_eq_zero`: with a single value, the differential
  vanishes.
* `TauCeti.ValueFilteredChainData.complexOnHomOfLinearEquiv`,
  `TauCeti.ValueFilteredChainData.complexOnHomologyEquivOfLinearEquiv`: the comparison along a
  linear equivalence, degreewise and on cohomology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtration of the Morse complex by critical values).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Set

namespace TauCeti

/-- **Value-filtered chain data** on modules `N i` indexed by generators `i : ι`: a value of each
generator in a linear order `α`, a degree of each generator, and a square-zero differential on the
product `∀ i, N i` of degree one for the grading by the degree, whose component from `i` to `j`
vanishes unless the value drops. The last condition is stated on chains: the `j`-component of the
differential of a chain vanishing at every generator of value above that of `j` is zero. -/
structure ValueFilteredChainData (R : Type*) [Ring R] {ι : Type*} (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (α : Type*) [LinearOrder α] where
  /-- The value of a generator. -/
  value : ι → α
  /-- The degree of a generator. -/
  degree : ι → ℤ
  /-- The differential. -/
  d : (∀ i, N i) →ₗ[R] ∀ i, N i
  /-- The differential has degree one. -/
  isHomogeneous_d : d.IsHomogeneous (piDegreePiece R N degree) (piDegreePiece R N degree) 1
  /-- The differential squares to zero. -/
  d_comp_d : d ∘ₗ d = 0
  /-- The differential lowers the value. -/
  d_apply_eq_zero_of_forall (c : ∀ i, N i) (j : ι) (h : ∀ i, c i ≠ 0 → value i ≤ value j) :
    d c j = 0

namespace ValueFilteredChainData

variable {R : Type*} [Ring R] {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)]
  [∀ i, Module R (N i)] {α : Type*} [LinearOrder α] (D : ValueFilteredChainData R N α)

/-- The `j`-component of the differential of a chain only depends on its values at the generators
above `j`: two chains whose values differ only at generators of value at most that of `j` have the
same `j`-component of their differentials. -/
theorem d_apply_eq_of_forall {c c' : ∀ i, N i} {j : ι}
    (h : ∀ i, c i ≠ c' i → D.value i ≤ D.value j) : D.d c j = D.d c' j := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact D.d_apply_eq_zero_of_forall _ j fun i hi ↦ h i fun he ↦ hi (sub_eq_zero.2 he)

/-! ### Chains with values in a set -/

section Chains

/-- **The chains with values in `s`**: the families vanishing at every generator whose value lies
outside `s`. -/
def chainsOn (s : Set α) : Submodule R (∀ i, N i) :=
  Submodule.pi {i | D.value i ∉ s} fun _ ↦ ⊥

variable {D}

@[simp]
theorem mem_chainsOn_iff {s : Set α} {c : ∀ i, N i} :
    c ∈ D.chainsOn s ↔ ∀ i, D.value i ∉ s → c i = 0 := by
  simp [chainsOn, Submodule.mem_pi]

/-- A chain with values in `s` has its support on the generators with value in `s`. -/
theorem value_mem_of_mem_chainsOn {s : Set α} {c : ∀ i, N i} (hc : c ∈ D.chainsOn s) {i : ι}
    (hi : c i ≠ 0) : D.value i ∈ s :=
  by_contra fun his ↦ hi (mem_chainsOn_iff.1 hc i his)

/-- The chains with values in `s` are chains with values in any larger set. -/
theorem chainsOn_mono {s t : Set α} (hst : s ⊆ t) : D.chainsOn s ≤ D.chainsOn t :=
  fun _ hc ↦ mem_chainsOn_iff.2 fun i hi ↦ mem_chainsOn_iff.1 hc i fun hs ↦ hi (hst hs)

variable (D) in
/-- Every chain has values in `univ`. -/
@[simp]
theorem chainsOn_univ : D.chainsOn univ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_chainsOn_iff.2 fun _ hi ↦ (hi (mem_univ _)).elim

variable (D) in
/-- **The projection onto the chains with values in `s`**, which keeps the value of a chain at the
generators with value in `s` and replaces the others by zero. -/
def restrict (s : Set α) : (∀ i, N i) →ₗ[R] ∀ i, N i :=
  letI := Classical.decPred fun i ↦ D.value i ∈ s
  restrictProj R fun i ↦ D.value i ∈ s

@[simp]
theorem restrict_apply_of_mem {s : Set α} (c : ∀ i, N i) {i : ι} (hi : D.value i ∈ s) :
    D.restrict s c i = c i := by
  simp [restrict, hi]

@[simp]
theorem restrict_apply_of_notMem {s : Set α} (c : ∀ i, N i) {i : ι} (hi : D.value i ∉ s) :
    D.restrict s c i = 0 := by
  simp [restrict, hi]

variable (D) in
/-- Restriction to values in `s` is the coordinate projection for any decidable predicate `P`
selecting exactly the generators whose values belong to `s`. -/
theorem restrict_eq_restrictProj (s : Set α) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ i, D.value i ∈ s ↔ P i) :
    D.restrict s = restrictProj R P := by
  ext c i
  simp [restrict, hP]

/-- The projection onto the chains with values in `s` lands in them. -/
theorem restrict_mem_chainsOn (s : Set α) (c : ∀ i, N i) : D.restrict s c ∈ D.chainsOn s :=
  mem_chainsOn_iff.2 fun _ hi ↦ restrict_apply_of_notMem c hi

/-- A chain has values in `s` exactly when the projection onto the chains with values in `s` fixes
it. -/
theorem restrict_eq_self_iff {s : Set α} {c : ∀ i, N i} :
    D.restrict s c = c ↔ c ∈ D.chainsOn s := by
  refine ⟨fun h ↦ h ▸ restrict_mem_chainsOn s c, fun hc ↦ funext fun i ↦ ?_⟩
  by_cases hi : D.value i ∈ s
  · exact restrict_apply_of_mem c hi
  · rw [restrict_apply_of_notMem c hi, mem_chainsOn_iff.1 hc i hi]

variable (D) in
/-- Projecting onto the chains with values in `univ` is the identity. -/
@[simp]
theorem restrict_univ : D.restrict univ = LinearMap.id :=
  LinearMap.ext fun _ ↦ restrict_eq_self_iff.2 (by simp)

/-- The projection onto the chains with values in `s` preserves the grading by degree. -/
theorem restrict_mem_piDegreePiece (s : Set α) {n : ℤ} {c : ∀ i, N i}
    (hc : c ∈ piDegreePiece R N D.degree n) : D.restrict s c ∈ piDegreePiece R N D.degree n := by
  rw [mem_piDegreePiece_iff] at hc ⊢
  intro i hi
  by_cases his : D.value i ∈ s
  · rw [restrict_apply_of_mem c his, hc i hi]
  · exact restrict_apply_of_notMem c his

variable (D) in
/-- **The grading of the chains with values in `s`.** In degree `n`, the chains with values in `s`
supported on the generators of degree `n`. -/
def gradingOn (s : Set α) (n : ℤ) : Submodule R (∀ i, N i) :=
  piDegreePiece R N D.degree n ⊓ D.chainsOn s

@[simp]
theorem mem_gradingOn_iff {s : Set α} {n : ℤ} {c : ∀ i, N i} :
    c ∈ D.gradingOn s n ↔ c ∈ piDegreePiece R N D.degree n ∧ c ∈ D.chainsOn s :=
  Submodule.mem_inf

variable (D) in
/-- With all values, the grading of the chains with values in `s` is the grading by degree. -/
@[simp]
theorem gradingOn_univ : D.gradingOn univ = piDegreePiece R N D.degree := by
  funext n
  simp [gradingOn]

/-- The projection onto the chains with values in `s` sends the chains of degree `n` to the chains
of degree `n` with values in `s`. -/
theorem restrict_mem_gradingOn (s : Set α) {n : ℤ} {c : ∀ i, N i}
    (hc : c ∈ piDegreePiece R N D.degree n) : D.restrict s c ∈ D.gradingOn s n :=
  mem_gradingOn_iff.2 ⟨restrict_mem_piDegreePiece s hc, restrict_mem_chainsOn s c⟩

end Chains

/-! ### The differential with values in a set -/

/-- **The differential with values in `s`**: the differential followed by the projection onto the
chains with values in `s`. -/
def boundaryOn (s : Set α) : (∀ i, N i) →ₗ[R] ∀ i, N i :=
  D.restrict s ∘ₗ D.d

theorem boundaryOn_apply (s : Set α) (c : ∀ i, N i) :
    D.boundaryOn s c = D.restrict s (D.d c) :=
  (rfl)

/-- At a generator with value in `s`, the differential with values in `s` is the differential. -/
@[simp]
theorem boundaryOn_apply_of_mem {s : Set α} (c : ∀ i, N i) {j : ι} (hj : D.value j ∈ s) :
    D.boundaryOn s c j = D.d c j :=
  restrict_apply_of_mem _ hj

/-- At a generator with value outside `s`, the differential with values in `s` vanishes. -/
@[simp]
theorem boundaryOn_apply_of_notMem {s : Set α} (c : ∀ i, N i) {j : ι} (hj : D.value j ∉ s) :
    D.boundaryOn s c j = 0 :=
  restrict_apply_of_notMem _ hj

/-- With all values, the differential with values in `s` is the differential. -/
@[simp]
theorem boundaryOn_univ : D.boundaryOn univ = D.d := by
  rw [boundaryOn, restrict_univ, LinearMap.id_comp]

/-- **The differential with values in `s` has degree one** on the chains with values in `s`. -/
theorem isHomogeneous_boundaryOn (s : Set α) :
    LinearMap.IsHomogeneous (D.boundaryOn s) (D.gradingOn s) (D.gradingOn s) 1 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hc ↦
    restrict_mem_gradingOn s (D.isHomogeneous_d.map_mem (mem_gradingOn_iff.1 hc).1)

/-- **The differential with values in an order-connected set squares to zero** on the chains with
values in `s`. A composite `i → j → k` of nonzero components has `v k < v j < v i`, so if the values
of `i` and `k` lie in `s`, so does that of `j`. -/
theorem boundaryOn_boundaryOn {s : Set α} [s.OrdConnected] {c : ∀ i, N i}
    (hc : c ∈ D.chainsOn s) : D.boundaryOn s (D.boundaryOn s c) = 0 := by
  funext k
  by_cases hk : D.value k ∈ s
  · rw [boundaryOn_apply_of_mem _ _ hk, boundaryOn_apply, D.d_apply_eq_of_forall (c' := D.d c),
      ← LinearMap.comp_apply, D.d_comp_d, LinearMap.zero_apply, Pi.zero_apply]
    -- The projection only changes the differential of `c` at generators `j` with value outside
    -- `s`, and there the differential of `c` vanishes unless `v j ≤ v k`.
    intro j hj
    by_contra hkj
    have hjs : D.value j ∉ s := fun hjs ↦ hj (restrict_apply_of_mem _ hjs)
    refine hj ?_
    rw [restrict_apply_of_notMem _ hjs, D.d_apply_eq_zero_of_forall]
    intro i hi
    exact not_lt.1 fun hji ↦ hjs (Set.OrdConnected.out ‹_› hk (value_mem_of_mem_chainsOn hc hi)
      ⟨(not_le.1 hkj).le, hji.le⟩)
  · exact boundaryOn_apply_of_notMem _ _ hk

/-- With all values in `s` equal, the differential with values in `s` vanishes on the chains with
values in `s`. -/
theorem boundaryOn_eq_zero {s : Set α}
    (hs : ∀ i j, D.value i ∈ s → D.value j ∈ s → D.value i = D.value j) {c : ∀ i, N i}
    (hc : c ∈ D.chainsOn s) : D.boundaryOn s c = 0 := by
  funext j
  by_cases hj : D.value j ∈ s
  · rw [boundaryOn_apply_of_mem _ _ hj, Pi.zero_apply]
    exact D.d_apply_eq_zero_of_forall _ _ fun i hi ↦
      (hs i j (value_mem_of_mem_chainsOn hc hi) hj).le
  · exact boundaryOn_apply_of_notMem _ _ hj

/-- On the chains with values in a lower part `s` of `t`, the differentials with values in `s` and
in `t` agree: no nonzero component leaves `s` within `t`. -/
theorem boundaryOn_eq_of_lower {s t : Set α} (hst : s ⊆ t)
    (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) {c : ∀ i, N i} (hc : c ∈ D.chainsOn s) :
    D.boundaryOn t c = D.boundaryOn s c := by
  funext j
  by_cases hjs : D.value j ∈ s
  · rw [boundaryOn_apply_of_mem _ _ hjs, boundaryOn_apply_of_mem _ _ (hst hjs)]
  by_cases hjt : D.value j ∈ t
  · rw [boundaryOn_apply_of_notMem _ _ hjs, boundaryOn_apply_of_mem _ _ hjt]
    exact D.d_apply_eq_zero_of_forall _ _ fun i hi ↦
      not_lt.1 fun hji ↦ hjs (hlow _ hjt _ (value_mem_of_mem_chainsOn hc hi) hji)
  · rw [boundaryOn_apply_of_notMem _ _ hjs, boundaryOn_apply_of_notMem _ _ hjt]

/-- On the chains with values in `t`, projecting onto an upper part `s` of `t` commutes with the
differentials with values in `t` and in `s`: no nonzero component enters `s` from outside within
`t`. -/
theorem boundaryOn_restrict_of_upper {s t : Set α} (hst : s ⊆ t)
    (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s) {c : ∀ i, N i} (hc : c ∈ D.chainsOn t) :
    D.boundaryOn s (D.restrict s c) = D.restrict s (D.boundaryOn t c) := by
  funext k
  by_cases hks : D.value k ∈ s
  · rw [boundaryOn_apply_of_mem _ _ hks, restrict_apply_of_mem _ hks,
      boundaryOn_apply_of_mem _ _ (hst hks)]
    refine D.d_apply_eq_of_forall fun i hi ↦ ?_
    have his : D.value i ∉ s := fun his ↦ hi (restrict_apply_of_mem _ his)
    have hit : D.value i ∈ t :=
      value_mem_of_mem_chainsOn hc fun h ↦ hi (by rw [restrict_apply_of_notMem _ his, h])
    exact not_lt.1 fun hki ↦ his (hup _ hit _ hks hki)
  · rw [boundaryOn_apply_of_notMem _ _ hks, restrict_apply_of_notMem _ hks]

/-! ### The complex with values in a set -/

/-- **The complex with values in `s`**, for an order-connected set `s`. Its term of degree `n` is
the module of chains with values in `s` supported on the generators of degree `n`
(`TauCeti.ValueFilteredChainData.gradingOn`), and its differential is the differential with values
in `s`. -/
def complexOn (s : Set α) [s.OrdConnected] : CochainComplex (ModuleCat R) ℤ :=
  gradedCochainComplex _ (D.boundaryOn s) (D.isHomogeneous_boundaryOn s) fun _ c ↦
    D.boundaryOn_boundaryOn (mem_gradingOn_iff.1 c.property).2

variable (s t u : Set α) [s.OrdConnected] [t.OrdConnected] [u.OrdConnected]

/-- The term of degree `n` of the complex with values in `s` is the module of chains with values in
`s` supported on the generators of degree `n`. -/
def complexOnXEquiv (n : ℤ) : (D.complexOn s).X n ≃ₗ[R] D.gradingOn s n :=
  gradedCochainComplexXEquiv n

/-- Two elements of a term of the complex with values in `s` are equal when their underlying
chains are. -/
theorem coe_complexOnXEquiv_injective (n : ℤ) :
    Function.Injective fun c : (D.complexOn s).X n ↦ (D.complexOnXEquiv s n c : ∀ i, N i) :=
  fun _ _ h ↦ (D.complexOnXEquiv s n).injective (Subtype.ext h)

/-- Under `complexOnXEquiv`, the differential of the complex with values in `s` between any two
consecutive degrees is the differential with values in `s`. -/
theorem complexOnXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n') (c : (D.complexOn s).X n) :
    (D.complexOnXEquiv s n' (((D.complexOn s).d n n').hom c) : ∀ i, N i) =
      D.boundaryOn s (D.complexOnXEquiv s n c) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq hn c

/-- **With a single value, the complex has zero differential.** If all values of generators in `s`
agree, every differential of the complex with values in `s` vanishes. -/
theorem complexOn_d_eq_zero
    (hs : ∀ i j, D.value i ∈ s → D.value j ∈ s → D.value i = D.value j) (n n' : ℤ) :
    (D.complexOn s).d n n' = 0 := by
  by_cases hn : n + 1 = n'
  · ext c
    refine D.coe_complexOnXEquiv_injective s n' ?_
    dsimp only
    rw [complexOnXEquiv_d_of_add_one_eq _ _ hn,
      D.boundaryOn_eq_zero hs (mem_gradingOn_iff.1 (D.complexOnXEquiv s n c).property).2]
    simp
  · exact (D.complexOn s).shape n n' hn

/-- Two cochain maps into the complex with values in `s` agree when they agree on chains, under
`complexOnXEquiv`. -/
theorem complexOn_hom_ext {C : CochainComplex (ModuleCat R) ℤ} {φ ψ : C ⟶ D.complexOn s}
    (hφψ : ∀ n (x : C.X n), (D.complexOnXEquiv s n ((φ.f n).hom x) : ∀ i, N i) =
      D.complexOnXEquiv s n ((ψ.f n).hom x)) : φ = ψ := by
  ext n x
  exact D.coe_complexOnXEquiv_injective s n (hφψ n x)

/-! ### Inclusions and restrictions -/

variable {s t u}

/-- **The inclusion of a lower part.** If `s ⊆ t` and every value in `t` below a value of `s` lies
in `s`, the chains with values in `s` form a subcomplex of those with values in `t`: no nonzero
component of the differential leaves `s` within `t`. -/
def complexOnInclusion (hst : s ⊆ t) (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) :
    D.complexOn s ⟶ D.complexOn t :=
  gradedCochainComplexHom LinearMap.id
    (LinearMap.isHomogeneous_def.2 fun _ c hc ↦ by
      rw [add_zero, LinearMap.id_apply]
      exact mem_gradingOn_iff.2
        ⟨(mem_gradingOn_iff.1 hc).1, chainsOn_mono hst (mem_gradingOn_iff.1 hc).2⟩)
    fun _ c ↦ by
      rw [LinearMap.id_apply, LinearMap.id_apply,
        D.boundaryOn_eq_of_lower hst hlow (mem_gradingOn_iff.1 c.property).2]

/-- The inclusion of a lower part sends a chain to the same chain. -/
@[simp]
theorem complexOnXEquiv_complexOnInclusion_f_apply (hst : s ⊆ t)
    (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) (n : ℤ) (c : (D.complexOn s).X n) :
    (D.complexOnXEquiv t n (((D.complexOnInclusion hst hlow).f n).hom c) : ∀ i, N i) =
      D.complexOnXEquiv s n c :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n c

/-- The inclusions of lower parts compose. -/
@[reassoc (attr := simp)]
theorem complexOnInclusion_comp_complexOnInclusion (hst : s ⊆ t) (htu : t ⊆ u)
    (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) (hlow' : ∀ x ∈ u, ∀ y ∈ t, x < y → x ∈ t) :
    D.complexOnInclusion hst hlow ≫ D.complexOnInclusion htu hlow' =
      D.complexOnInclusion (hst.trans htu)
        (fun x hx y hy hxy ↦ hlow x (hlow' x hx y (hst hy) hxy) y hy hxy) :=
  D.complexOn_hom_ext u fun _ _ ↦ by simp

/-- The inclusion of a lower part is injective in every degree. -/
theorem complexOnInclusion_f_injective (hst : s ⊆ t) (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s)
    (n : ℤ) : Function.Injective ((D.complexOnInclusion hst hlow).f n).hom :=
  fun c d hcd ↦ D.coe_complexOnXEquiv_injective s n <| by
    simpa using (D.coe_complexOnXEquiv_injective t n).eq_iff.2 hcd

instance mono_complexOnInclusion (hst : s ⊆ t) (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) :
    Mono (D.complexOnInclusion hst hlow) :=
  mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).2 <|
    D.complexOnInclusion_f_injective hst hlow n

/-- **The restriction to an upper part.** If `s ⊆ t` and every value in `t` above a value of `s`
lies in `s`, projecting the chains with values in `t` onto those with values in `s` is a cochain
map: no nonzero component of the differential enters `s` from outside within `t`. -/
def complexOnRestriction (hst : s ⊆ t) (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s) :
    D.complexOn t ⟶ D.complexOn s :=
  gradedCochainComplexHom (D.restrict s)
    (LinearMap.isHomogeneous_def.2 fun _ _ hc ↦ by
      rw [add_zero]
      exact restrict_mem_gradingOn s (mem_gradingOn_iff.1 hc).1)
    fun _ c ↦ D.boundaryOn_restrict_of_upper hst hup (mem_gradingOn_iff.1 c.property).2

/-- The restriction to an upper part projects a chain onto the generators with value in `s`. -/
@[simp]
theorem complexOnXEquiv_complexOnRestriction_f_apply (hst : s ⊆ t)
    (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s) (n : ℤ) (c : (D.complexOn t).X n) :
    (D.complexOnXEquiv s n (((D.complexOnRestriction hst hup).f n).hom c) : ∀ i, N i) =
      D.restrict s (D.complexOnXEquiv t n c) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n c

/-- The restriction to an upper part is surjective in every degree: a chain with values in `s` is
the restriction of itself, read as a chain with values in `t`. -/
theorem complexOnRestriction_f_surjective (hst : s ⊆ t) (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s)
    (n : ℤ) : Function.Surjective ((D.complexOnRestriction hst hup).f n).hom := by
  intro c
  have hc := mem_gradingOn_iff.1 (D.complexOnXEquiv s n c).property
  refine ⟨(D.complexOnXEquiv t n).symm ⟨_, mem_gradingOn_iff.2 ⟨hc.1, chainsOn_mono hst hc.2⟩⟩,
    D.coe_complexOnXEquiv_injective s n ?_⟩
  simp only [complexOnXEquiv_complexOnRestriction_f_apply, LinearEquiv.apply_symm_apply]
  exact restrict_eq_self_iff.2 hc.2

instance epi_complexOnRestriction (hst : s ⊆ t) (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s) :
    Epi (D.complexOnRestriction hst hup) :=
  epi_of_epi_f _ fun n ↦ (ModuleCat.epi_iff_surjective _).2 <|
    D.complexOnRestriction_f_surjective hst hup n

/-! ### Sublevels and bands -/

/-- **The sublevel–band sequence.** For `a ≤ b`, the short complex of cochain maps
`C(Iic a) → C(Iic b) → C(Ioc a b)` including the chains of the sublevel of `a` into those of the
sublevel of `b`, and projecting these onto the band between them. -/
-- The body is exposed so that the terms and maps of the sequence compute to the sublevel and band
-- complexes and the inclusion and restriction between them, which the `@[simps]` lemmas state.
@[expose, simps]
def bandSequence {a b : α} (hab : a ≤ b) : ShortComplex (CochainComplex (ModuleCat R) ℤ) :=
  ShortComplex.mk
    (D.complexOnInclusion (Iic_subset_Iic.2 hab) fun _ _ _ hy hxy ↦ hxy.le.trans hy)
    (D.complexOnRestriction (s := Ioc a b) Ioc_subset_Iic_self
      fun _ hx _ hy hyx ↦ ⟨hy.1.trans hyx, hx⟩) <|
    D.complexOn_hom_ext _ fun n c ↦ by
      have hc := (mem_gradingOn_iff.1 (D.complexOnXEquiv (Iic a) n c).property).2
      refine funext fun i ↦ ?_
      by_cases hi : D.value i ∈ Ioc a b
      · simp [restrict_apply_of_mem _ hi, mem_chainsOn_iff.1 hc i (not_le.2 hi.1)]
      · simp [restrict_apply_of_notMem _ hi]

/-- A chain of the sublevel of `b` whose restriction to the band `Ioc a b` vanishes comes from the
sublevel of `a`. -/
-- The order hypotheses are arguments, so that by proof irrelevance the maps are those of
-- `bandSequence` without restating its proofs.
private theorem exists_complexOnInclusion_f_eq {a b : α} (hab : a ≤ b)
    (hlow : ∀ x ∈ Iic b, ∀ y ∈ Iic a, x < y → x ∈ Iic a)
    (hup : ∀ x ∈ Iic b, ∀ y ∈ Ioc a b, y < x → x ∈ Ioc a b) (n : ℤ)
    (c : (D.complexOn (Iic b)).X n)
    (hc : ((D.complexOnRestriction Ioc_subset_Iic_self hup).f n).hom c = 0) :
    ∃ c', ((D.complexOnInclusion (Iic_subset_Iic.2 hab) hlow).f n).hom c' = c := by
  have hc' : D.restrict (Ioc a b) (D.complexOnXEquiv (Iic b) n c) = 0 := by
    simpa using (D.coe_complexOnXEquiv_injective (Ioc a b) n).eq_iff.2 hc
  have hb := mem_gradingOn_iff.1 (D.complexOnXEquiv (Iic b) n c).property
  -- The chain vanishes outside the sublevel of `b`, and on the band by `hc'`.
  have ha : (D.complexOnXEquiv (Iic b) n c : ∀ i, N i) ∈ D.chainsOn (Iic a) :=
    mem_chainsOn_iff.2 fun i hi ↦ by
      by_cases hib : D.value i ∈ Iic b
      · rw [← restrict_apply_of_mem (s := Ioc a b) (D.complexOnXEquiv (Iic b) n c : ∀ i, N i)
          ⟨not_le.1 hi, hib⟩, hc', Pi.zero_apply]
      · exact mem_chainsOn_iff.1 hb.2 i hib
  exact ⟨(D.complexOnXEquiv (Iic a) n).symm ⟨_, mem_gradingOn_iff.2 ⟨hb.1, ha⟩⟩,
    D.coe_complexOnXEquiv_injective (Iic b) n (by simp)⟩

/-- **The sublevel–band sequence is short exact.** For `a ≤ b`, the chains of the sublevel of `a`
are the chains of the sublevel of `b` which vanish on the band `Ioc a b`. -/
theorem bandSequence_shortExact {a b : α} (hab : a ≤ b) : (D.bandSequence hab).ShortExact := by
  -- A chain of the sublevel of `b` vanishing on the band is a chain of the sublevel of `a`.
  refine shortExact_of_degreewise_shortExact _ fun n ↦ .mk'
    ((ShortComplex.moduleCat_exact_iff _).2 (D.exists_complexOnInclusion_f_eq hab _ _ n))
    ((ModuleCat.mono_iff_injective _).2 (D.complexOnInclusion_f_injective _ _ n))
    ((ModuleCat.epi_iff_surjective _).2 (D.complexOnRestriction_f_surjective _ _ n))

end ValueFilteredChainData

/-! ### Comparison along a linear equivalence -/

namespace ValueFilteredChainData

universe u v

variable {R : Type*} [Ring R] {ι ι' : Type u} {N : ι → Type v} {N' : ι' → Type v}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, AddCommGroup (N' i)]
  [∀ i, Module R (N' i)] {α : Type*} [LinearOrder α] {D : ValueFilteredChainData R N α}
  {D' : ValueFilteredChainData R N' α} {Φ : (∀ i, N i) ≃ₗ[R] ∀ i, N' i} {m : ℤ} {s : Set α}
  -- `Φ` commutes with the projections onto the chains with values in `s`, shifts the degree by `m`,
  -- and intertwines the differentials.
  (hres : ∀ c, Φ (D.restrict s c) = D'.restrict s (Φ c))
  (hdeg : ∀ n c, Φ c ∈ piDegreePiece R N' D'.degree (n + m) ↔ c ∈ piDegreePiece R N D.degree n)
  (hd : ∀ c, Φ (D.d c) = D'.d (Φ c))

include hres in
/-- A linear equivalence commuting with the projections onto the chains with values in `s`
preserves the chains with values in `s`. -/
theorem apply_mem_chainsOn_iff {c : ∀ i, N i} :
    Φ c ∈ D'.chainsOn s ↔ c ∈ D.chainsOn s := by
  rw [← restrict_eq_self_iff, ← restrict_eq_self_iff, ← hres, Φ.injective.eq_iff]

include hres hdeg in
/-- A linear equivalence commuting with the projections onto the chains with values in `s` and
shifting the degree by `m` sends the chains of degree `n` with values in `s` onto those of degree
`n + m`. -/
theorem apply_mem_gradingOn_iff {n : ℤ} {c : ∀ i, N i} :
    Φ c ∈ D'.gradingOn s (n + m) ↔ c ∈ D.gradingOn s n := by
  rw [mem_gradingOn_iff, mem_gradingOn_iff, hdeg, apply_mem_chainsOn_iff hres]

include hres hd in
/-- A linear equivalence commuting with the projections onto the chains with values in `s` and
with the differentials commutes with the differentials with values in `s`. -/
theorem apply_boundaryOn (c : ∀ i, N i) :
    Φ (D.boundaryOn s c) = D'.boundaryOn s (Φ c) := by
  rw [boundaryOn_apply, boundaryOn_apply, hres, hd]

variable [s.OrdConnected]

include hres hdeg in
/-- The chains read by `Φ` from the term of degree `i` of the complex of `D` with values in `s` lie
in degree `j` of the complex of `D'` when `i + m = j`. -/
private theorem apply_complexOnXEquiv_mem_gradingOn {i j : ℤ} (hij : i + m = j)
    (c : (D.complexOn s).X i) :
    (Φ.toLinearMap ∘ₗ (D.gradingOn s i).subtype ∘ₗ (D.complexOnXEquiv s i).toLinearMap) c ∈
      D'.gradingOn s j := by
  subst hij
  exact (apply_mem_gradingOn_iff hres hdeg).2 (D.complexOnXEquiv s i c).property

variable (Φ) in
/-- **The comparison along a linear equivalence, degreewise.** For a linear equivalence `Φ`
commuting with the projections onto the chains with values in `s` and shifting the degree by `m`,
the map from the term of degree `i` of the complex of `D` with values in `s` to the term of
degree `j` of the complex of `D'` with values in `s`: when `i + m = j` it is `Φ`, and otherwise it
is zero. It is `TauCeti.gradedCochainComplexHomOfMem` for the maps `Φ` on chains. -/
noncomputable def complexOnHomOfLinearEquiv (i j : ℤ) :
    (D.complexOn s).X i ⟶ (D'.complexOn s).X j :=
  gradedCochainComplexHomOfMem
    (fun i ↦ Φ.toLinearMap ∘ₗ (D.gradingOn s i).subtype ∘ₗ (D.complexOnXEquiv s i).toLinearMap)
    (apply_complexOnXEquiv_mem_gradingOn hres hdeg) i j

/-- When `i + m = j`, the degreewise comparison `complexOnHomOfLinearEquiv` is `Φ` on chains. -/
@[simp]
theorem complexOnXEquiv_complexOnHomOfLinearEquiv {i j : ℤ} (hij : i + m = j)
    (c : (D.complexOn s).X i) :
    (D'.complexOnXEquiv s j ((complexOnHomOfLinearEquiv Φ hres hdeg i j).hom c) : ∀ i, N' i) =
      Φ (D.complexOnXEquiv s i c) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem _
    (apply_complexOnXEquiv_mem_gradingOn hres hdeg) hij c

/-- Outside the degrees `i + m = j`, the degreewise comparison `complexOnHomOfLinearEquiv` is
zero. -/
theorem complexOnHomOfLinearEquiv_eq_zero {i j : ℤ} (hij : i + m ≠ j) :
    complexOnHomOfLinearEquiv Φ hres hdeg i j = 0 :=
  gradedCochainComplexHomOfMem_eq_zero _ (apply_complexOnXEquiv_mem_gradingOn hres hdeg) hij

include hd in
/-- **The comparison along a linear equivalence commutes with the differentials.** -/
theorem d_comp_complexOnHomOfLinearEquiv {i i' j j' : ℤ} (hi : i + 1 = i') (hj : j + 1 = j') :
    (D.complexOn s).d i i' ≫ complexOnHomOfLinearEquiv Φ hres hdeg i' j' =
      complexOnHomOfLinearEquiv Φ hres hdeg i j ≫ (D'.complexOn s).d j j' :=
  d_comp_gradedCochainComplexHomOfMem _ (apply_complexOnXEquiv_mem_gradingOn hres hdeg)
    (fun i c ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
      rw [complexOnXEquiv_d_of_add_one_eq _ _ rfl, apply_boundaryOn hres hd]) hi hj

/-- **The comparison along a linear equivalence is an isomorphism in degrees `i + m = j`.** -/
theorem isIso_complexOnHomOfLinearEquiv {i j : ℤ} (hij : i + m = j) :
    IsIso (complexOnHomOfLinearEquiv Φ hres hdeg i j) :=
  isIso_gradedCochainComplexHomOfMem _ (apply_complexOnXEquiv_mem_gradingOn hres hdeg)
    (fun i ↦ Φ.injective.comp (D.coe_complexOnXEquiv_injective s i))
    (fun {i _} hij c hc ↦ by
      subst hij
      refine ⟨(D.complexOnXEquiv s i).symm ⟨Φ.symm c, (apply_mem_gradingOn_iff hres hdeg).1 ?_⟩, ?_⟩
      · rwa [LinearEquiv.apply_symm_apply]
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
          Submodule.subtype_apply])
    hij

/-- **Comparison of cohomology along a linear equivalence.** Let `s` be an order-connected set and
`Φ` a linear equivalence between the products of the modules of two value-filtered chain data `D`
and `D'`, commuting with the projections onto the chains with values in `s`, shifting the degree by
`m` and intertwining the differentials. Then for `i + m = j`, `Φ` identifies the cohomology in
degree `i` of the complex of `D` with values in `s` with the cohomology in degree `j` of the complex
of `D'` with values in `s`. -/
noncomputable def complexOnHomologyEquivOfLinearEquiv {i j : ℤ} (hij : i + m = j) :
    (D.complexOn s).homology i ≃ₗ[R] (D'.complexOn s).homology j :=
  (CochainComplex.homologyIsoOfOffsetInt _ _ (complexOnHomOfLinearEquiv Φ hres hdeg)
    (d_comp_complexOnHomOfLinearEquiv hres hdeg hd)
    (fun _ _ ↦ isIso_complexOnHomOfLinearEquiv hres hdeg) hij).toLinearEquiv

/-- **The comparison of cohomology along a linear equivalence on classes.** For `i + m = j`,
`complexOnHomologyEquivOfLinearEquiv` sends the class of a cocycle `x` to the class of the cocycle
`Φ x`. -/
theorem complexOnHomologyEquivOfLinearEquiv_homologyπ {i j : ℤ} (hij : i + m = j)
    (x : (D.complexOn s).cycles i) :
    complexOnHomologyEquivOfLinearEquiv hres hdeg hd hij ((D.complexOn s).homologyπ i x) =
      (D'.complexOn s).homologyπ j ((D'.complexOn s).liftCycles
        ((D.complexOn s).iCycles i ≫ complexOnHomOfLinearEquiv Φ hres hdeg i j) (j + 1)
          (by simp) (by
            rw [Category.assoc, ← d_comp_complexOnHomOfLinearEquiv hres hdeg hd rfl rfl,
              HomologicalComplex.iCycles_d_assoc, zero_comp]) x) := by
  rw [complexOnHomologyEquivOfLinearEquiv, Iso.toLinearEquiv_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (CochainComplex.homologyπ_comp_homologyIsoOfOffsetInt_hom
    _ _ _ _ _ _) x

end ValueFilteredChainData

end TauCeti
