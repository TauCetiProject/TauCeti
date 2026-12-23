/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.SimpleZero
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Cuspidal
public import TauCeti.RepresentationTheory.Level.Algebra
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Powers
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.LevelCut.Cuspidal
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.LevelCut.Trace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Auxiliary
import TauCeti.RepresentationTheory.Subrepresentation.Invariants
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Parahoric

/-!
# Traces for cuspidal test functions from traces with simple zeros at a split place

Let `ρ` and `ρ'` be unitary representations of the finite adelic unitary group `G_f` of rank
`n ≥ 2` over a CM field `E`, with finite-dimensional spaces of vectors fixed by a compact open
subgroup. For two spaces of automorphic forms, a comparison of trace formulas shows that `ρ` and
`ρ'` give the same traces for test functions subject to two conditions:

* the test function is cuspidal at a split place `w` (`TauCeti.IsCuspidalAt`);
* at a split place `v`, the components of the elements of its support have a characteristic
  polynomial with a simple zero at `0` modulo `v` (`Matrix.HasSimpleZero`). This makes the rational
  elements that contribute to the trace formula easier to control.

This file removes the second condition. Given a test function `a ⋆ 1_K` that is cuspidal at `w`,
choose a split place `v` other than `w` and `conj w` at which `K` and `a` are unramified, and let
`J ⊆ GL_n(𝒪_v)` be the stabiliser of a coordinate line modulo `v`. The trace of `a` on the vectors
fixed by `K` is determined by the traces of `ι_v(u) ^ m * a' ^ l`, `l, m ≥ 1`, on the vectors fixed
by `K' = {k ∈ K | k_v ∈ J}`, where `a'` is `a` with its components at `v` and `conj v` removed, `u`
is the sum of representatives of the left cosets of `J` in `J diag(1, …, ϖ, …, 1) J`, and `ι_v` is
the embedding of `GL_n(E_v)`
(`TauCeti.finiteAdelicUnitaryGroup.trace_eq_of_trace_cut_eq`). The test functions of these elements
are still cuspidal at `w`, and on their supports the component at `v` has a simple zero modulo `v`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.trace_eq_of_forall_hasSimpleZero`: if `ρ` and `ρ'` have equal
  traces for all test functions that satisfy both conditions, they have equal traces for all test
  functions that are cuspidal at `w`.
* `TauCeti.finiteAdelicUnitaryGroup.trace_eq_of_forall_hasSimpleZero_of_subrepresentation`: the
  same for subrepresentations `S` and `S'` of `ρ` and `ρ'`, with the vectors of `S` fixed by `K`
  taken as a subspace of the space of `ρ`. Spaces of automorphic forms of given level are of this
  form.

## Attribution

Adapted from `New.trace_eq_of_isCuspidalAt` in
`src/Lib/Adelic/TraceFormula/CuspidalComparison.lean` and
`New.exists_atPlace_eq_of_convIndicator_ne_zero` in `src/Lib/Adelic/TraceFormula/OffPlace.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descended from https://github.com/lsernau/grh-lean. There `ρ` and
`ρ'` are the spaces of automorphic forms of a fixed discrete series type on two hermitian spaces,
and the comparison of traces under both conditions is part of the proof.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField Representation
  HeckeRing.GLn IsLocalRing MonoidAlgebra

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

section Cut

variable {v : HeightOneSpectrum (𝓞 E)}

/-- The stabiliser of the line of `eᵢ` modulo `v`, as an open subgroup of `GL_n(E_v)`. -/
private noncomputable def lineOpenSubgroup (v : HeightOneSpectrum (𝓞 E)) (i : ι) :
    OpenSubgroup (GL ι (v.adicCompletion E)) :=
  ⟨lineParahoric (v.adicCompletionIntegers E) (v.adicCompletion E) i, by
    simp only [lineParahoric_def]
    exact isOpen_map_parahoricSubgroup _⟩

/-- Let `K'` be a compact open subgroup whose components at `v` lie in the stabiliser `J` of the
line of `eᵢ` modulo `v`, and let `u` be the sum of elements `r c` of the double coset of
`diag(1, …, ϖ, …, 1)` for `J`. For `m ≠ 0`, multiply `u ^ m`, placed at `v`, by an element `b` with
its components at `v` and `conj v` removed. On the support of the resulting test function of level
`K'` the component at `v` has a simple zero modulo `v`. -/
private theorem hasSimpleZero_of_convIndicator_ne_zero {hv : v.conjPlace ≠ v}
    {K' : OpenSubgroup (finiteAdelicUnitaryGroup E ι)} {i : ι}
    (hK'_le : ∀ k ∈ K', proj E ι v k ∈ lineOpenSubgroup v i)
    {hK' : IsCompact (K' : Set (finiteAdelicUnitaryGroup E ι))}
    {ϖ : v.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (v.adicCompletion E)ˣ}
    (hπ : (ϖ : v.adicCompletion E) = π) {κ : Type*} [Fintype κ] {r : κ → GL ι (v.adicCompletion E)}
    (hr : ∀ c, r c ∈ DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric (v.adicCompletionIntegers E) (v.adicCompletion E) i : Set (GL ι _))
      (lineParahoric (v.adicCompletionIntegers E) (v.adicCompletion E) i))
    {m : ℕ} (hm : m ≠ 0) (b : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι))
    {y : finiteAdelicUnitaryGroup E ι}
    (hy : (convIndicator ℂ K' hK' (mapDomain (ofSplitPlace E ι v hv)
        ((∑ c, MonoidAlgebra.single (r c) (1 : ℂ)) ^ m) *
      mapDomain (cut E ι {v, v.conjPlace}ᶜ (preimage_conjPlace_compl_pair v)) b)).val y ≠ 0) :
    HasSimpleZero (v.adicCompletionIntegers E)
      (proj E ι v y : Matrix ι ι (v.adicCompletion E)) := by
  classical
  obtain ⟨y₀, hy₀, k, hk, rfl⟩ := support_convIndicator_subset _ hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset _ _ hy₀)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy₁)
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy₂)
  have hx' := MonoidAlgebra.support_coeff_pow_subset
    (S := DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric (v.adicCompletionIntegers E) (v.adicCompletion E) i : Set (GL ι _))
      (lineParahoric (v.adicCompletionIntegers E) (v.adicCompletion E) i)) (fun x hx ↦ by
    rw [Finset.mem_coe, MonoidAlgebra.coeff_sum] at hx
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    rw [coeff_single] at hc
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc)]
    exact hr c) m hx
  refine hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric (i := i) (π := π)
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hϖ ▸
      Ideal.mem_span_singleton_self ϖ) hπ hm ?_
  have h := DoubleCoset.mul_mem_doubleCoset_pow_of_mem_right hm hx' (hK'_le k hk)
  rwa [map_mul, map_mul, proj_ofSplitPlace_self, proj_cut_of_notMem _ z (by simp), mul_one]

/-- Let `v` be a split place other than `w` and `conj w` where `K` contains the image of
`GL_n(𝒪_v)` and `a` is supported on elements with component in `GL_n(𝒪_v)`. If the test function
`a ⋆ 1_K` is cuspidal at `w`, so is the test function of `u * a' ^ l`, `l ≠ 0`, at the level
`{k ∈ K | k_v ∈ J}`, where `a' ^ l` is `a ^ l` with its components at `v` and `conj v` removed. -/
private theorem isCuspidalAt_convIndicator_cut {w : HeightOneSpectrum (𝓞 E)}
    {hw : w.conjPlace ≠ w} (hv : v.conjPlace ≠ v) (hvw : v ≠ w) (hvw' : v ≠ w.conjPlace)
    {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    {hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))}
    (hK_v : sphericalSubgroup E ι v hv ≤ K) {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    (h_int : ∀ b ∈ a.coeff.support,
      proj E ι v b ∈ integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) ι)
    (h_cusp : IsCuspidalAt hw (convIndicator ℂ K hK a).val)
    (J : OpenSubgroup (GL ι (v.adicCompletion E))) {l : ℕ} (hl : l ≠ 0)
    (u : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) :
    IsCuspidalAt hw (convIndicator ℂ (K ⊓ J.comap (proj E ι v) (continuous_proj v))
      (hK.inter_right (J.comap (proj E ι v) (continuous_proj v)).isClosed)
      (u * mapDomain (cut E ι {v, v.conjPlace}ᶜ (preimage_conjPlace_compl_pair v))
        (a ^ l))).val := by
  refine IsCuspidalAt.convIndicator_mul (IsCuspidalAt.convIndicator_mapDomain_cut_compl
    (K := K) (hK := hK) ?_ J (S := {v, v.conjPlace}) (preimage_conjPlace_pair v)
      (Set.mem_insert v _) hvw hvw' ?_) _
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    rw [Nat.succ_eq_add_one, pow_succ]
    exact h_cusp.convIndicator_mul _
  · intro b hb
    have hb_int := MonoidAlgebra.support_coeff_pow_subset
      (S := (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) ι).comap
        (proj E ι v)) (fun b hb ↦ h_int b hb) l hb
    rw [_root_.coe_set_pow hl] at hb_int
    refine hK_v (mem_sphericalSubgroup_of_mem_supportedOn hv (cut_mem_supportedOn _ b) ?_)
    rw [proj_cut_of_mem _ _ (Set.mem_insert v _)]
    exact hb_int

end Cut

open scoped Pointwise in
/-- **Traces for cuspidal test functions from those with simple zeros at a split place.** Let `ρ`
and `ρ'` be representations of the finite adelic unitary group `G_f` of rank `n ≥ 2` with invariant
inner products `c` and `c'`, such that the spaces of vectors fixed by a compact open subgroup are
finite-dimensional. Let `w` be a split place. Suppose that, for every compact open subgroup `K` and
every element `b` of the group algebra whose test function `b ⋆ 1_K` is cuspidal at `w` and, for
some split place `v`, is supported on elements with component at `v` having a simple zero modulo
`v`, operators that act as `b` on the `K`-fixed vectors of `ρ` and of `ρ'` have the same trace.

Then the same holds without the condition at `v`: if `a` preserves the `K`-fixed vectors in every
representation (`Submonoid.universalLevelAlgebra`) and `a ⋆ 1_K` is cuspidal at `w`, operators that
act as `a` on the `K`-fixed vectors of `ρ` and of `ρ'` have the same trace. -/
theorem trace_eq_of_forall_hasSimpleZero (hn : 2 ≤ Fintype.card ι)
    {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    {ρ : Representation ℂ (finiteAdelicUnitaryGroup E ι) M}
    {ρ' : Representation ℂ (finiteAdelicUnitaryGroup E ι) M'}
    (c : InnerProductSpace.Core ℂ M) (hc : ∀ g x y, c.inner (ρ g x) (ρ g y) = c.inner x y)
    (c' : InnerProductSpace.Core ℂ M')
    (hc' : ∀ g x y, c'.inner (ρ' g x) (ρ' g y) = c'.inner x y)
    (h_fin : ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) →
        FiniteDimensional ℂ (invariants (ρ.comp K.toSubgroup.subtype)))
    (h_fin' : ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) →
        FiniteDimensional ℂ (invariants (ρ'.comp K.toSubgroup.subtype)))
    {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w}
    (h_trace : ∀ (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
      (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
      (b : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) (v : HeightOneSpectrum (𝓞 E)),
      v.conjPlace ≠ v → IsCuspidalAt hw (convIndicator ℂ K hK b).val →
      (∀ y, (convIndicator ℂ K hK b).val y ≠ 0 → HasSimpleZero (v.adicCompletionIntegers E)
        (proj E ι v y : Matrix ι ι (v.adicCompletion E))) →
      ∀ (T : Module.End ℂ (invariants (ρ.comp K.toSubgroup.subtype)))
        (T' : Module.End ℂ (invariants (ρ'.comp K.toSubgroup.subtype))),
        (∀ y, (T y).val = ρ.asAlgebraHom b y.val) → (∀ y, (T' y).val = ρ'.asAlgebraHom b y.val) →
          LinearMap.trace ℂ _ T = LinearMap.trace ℂ _ T')
    {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    (ha : a ∈ K.toSubgroup.toSubmonoid.universalLevelAlgebra ℂ)
    (h_cusp : IsCuspidalAt hw (convIndicator ℂ K hK a).val)
    {T : Module.End ℂ (invariants (ρ.comp K.toSubgroup.subtype))}
    {T' : Module.End ℂ (invariants (ρ'.comp K.toSubgroup.subtype))}
    (hT : ∀ y, (T y).val = ρ.asAlgebraHom a y.val)
    (hT' : ∀ y, (T' y).val = ρ'.asAlgebraHom a y.val) :
    LinearMap.trace ℂ _ T = LinearMap.trace ℂ _ T' := by
  classical
  -- an auxiliary split place `v` where the points of `K` and of the support of `a` are integral
  obtain ⟨v, hv, hvw, hvw', hK_v, h_int⟩ := exists_conjPlace_ne_and_sphericalSubgroup_le
    (hK.union a.coeff.support.finite_toSet.isCompact) K.isOpen (Set.finite_singleton w)
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers E)
  let π : (v.adicCompletion E)ˣ := Units.mk0 ϖ (by simpa using hϖ.ne_zero)
  have hπ : (ϖ : v.adicCompletion E) = π := rfl
  -- representatives of the double coset of `t = diag(1, …, ϖ, …, 1)`
  let L := lineParahoric (v.adicCompletionIntegers E) (v.adicCompletion E) i
  let t : GL ι (v.adicCompletion E) := GeneralLinearGroup.diagonal (Pi.mulSingle i π)
  have : (ConjAct.toConjAct t • L).IsFiniteRelIndex L :=
    isFiniteRelIndex_conjAct_lineParahoric (i := i) hϖ hπ
  let : Fintype (DoubleCoset.DecompQuotient L L t) := Fintype.ofFinite _
  have hr := Subgroup.isCosetSystem_out_mul L L t
  let K' : OpenSubgroup (finiteAdelicUnitaryGroup E ι) :=
    K ⊓ (lineOpenSubgroup v i).comap (proj E ι v) (continuous_proj v)
  have hK' : IsCompact (K' : Set (finiteAdelicUnitaryGroup E ι)) :=
    hK.inter_right ((lineOpenSubgroup v i).comap (proj E ι v) (continuous_proj v)).isClosed
  have := h_fin K' hK'
  have := h_fin' K' hK'
  let := c.toNormedAddCommGroup
  let := c'.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  let := InnerProductSpace.ofCore c'.toCore
  refine trace_eq_of_trace_cut_eq (ρ := ρ) (ρ' := ρ') hv ha
    (fun x hx ↦ hK_v ((ofSplitPlace_mem_sphericalSubgroup_iff hv).2 hx))
    (fun k hk ↦ h_int k (.inl hk)) hn hϖ hπ hr hc hc' (K' := K'.toSubgroup) rfl
    (fun b hb ↦ h_int b (.inr hb)) ?_ hT hT'
  intro l m hl hm S S' b hS hS'
  exact h_trace K' hK' b v hv
    (isCuspidalAt_convIndicator_cut hv hvw (fun h ↦ hvw' (by simp [h])) hK_v
      (fun b hb ↦ h_int b (.inr hb)) h_cusp _ hl.ne' _)
    (fun y hy ↦ hasSimpleZero_of_convIndicator_ne_zero (K' := K') (i := i)
      (fun k hk ↦ (OpenSubgroup.mem_inf.1 hk).2) hϖ hπ
      hr.mem_doubleCoset hm.ne' _ hy) S S' hS hS'

/-- **The comparison of traces for subrepresentations.** The statement of
`TauCeti.finiteAdelicUnitaryGroup.trace_eq_of_forall_hasSimpleZero` for subrepresentations `S` of
`ρ` and `S'` of `ρ'` with invariant inner products. The vectors of `S` fixed by a compact open
subgroup `K`, a finite-dimensional space, are taken as a subspace of the space of `ρ`, and the
operators act on them by elements of the group algebra through `ρ`; likewise for `S'`. -/
theorem trace_eq_of_forall_hasSimpleZero_of_subrepresentation (hn : 2 ≤ Fintype.card ι)
    {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    {ρ : Representation ℂ (finiteAdelicUnitaryGroup E ι) M}
    {ρ' : Representation ℂ (finiteAdelicUnitaryGroup E ι) M'}
    (S : Subrepresentation ρ) (S' : Subrepresentation ρ')
    (c : InnerProductSpace.Core ℂ S.toSubmodule)
    (hc : ∀ g x y, c.inner (S.toRepresentation g x) (S.toRepresentation g y) = c.inner x y)
    (c' : InnerProductSpace.Core ℂ S'.toSubmodule)
    (hc' : ∀ g x y, c'.inner (S'.toRepresentation g x) (S'.toRepresentation g y) = c'.inner x y)
    (h_fin : ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) →
        FiniteDimensional ℂ ↥(S.toSubmodule ⊓ invariants (ρ.comp K.toSubgroup.subtype)))
    (h_fin' : ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) →
        FiniteDimensional ℂ ↥(S'.toSubmodule ⊓ invariants (ρ'.comp K.toSubgroup.subtype)))
    {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w}
    (h_trace : ∀ (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
      (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
      (b : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) (v : HeightOneSpectrum (𝓞 E)),
      v.conjPlace ≠ v → IsCuspidalAt hw (convIndicator ℂ K hK b).val →
      (∀ y, (convIndicator ℂ K hK b).val y ≠ 0 → HasSimpleZero (v.adicCompletionIntegers E)
        (proj E ι v y : Matrix ι ι (v.adicCompletion E))) →
      ∀ (T : Module.End ℂ ↥(S.toSubmodule ⊓ invariants (ρ.comp K.toSubgroup.subtype)))
        (T' : Module.End ℂ ↥(S'.toSubmodule ⊓ invariants (ρ'.comp K.toSubgroup.subtype))),
        (∀ y, (T y).val = ρ.asAlgebraHom b y.val) → (∀ y, (T' y).val = ρ'.asAlgebraHom b y.val) →
          LinearMap.trace ℂ _ T = LinearMap.trace ℂ _ T')
    {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    (ha : a ∈ K.toSubgroup.toSubmonoid.universalLevelAlgebra ℂ)
    (h_cusp : IsCuspidalAt hw (convIndicator ℂ K hK a).val)
    {T : Module.End ℂ ↥(S.toSubmodule ⊓ invariants (ρ.comp K.toSubgroup.subtype))}
    {T' : Module.End ℂ ↥(S'.toSubmodule ⊓ invariants (ρ'.comp K.toSubgroup.subtype))}
    (hT : ∀ y, (T y).val = ρ.asAlgebraHom a y.val)
    (hT' : ∀ y, (T' y).val = ρ'.asAlgebraHom a y.val) :
    LinearMap.trace ℂ _ T = LinearMap.trace ℂ _ T' := by
  let e (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) :=
    S.infInvariantsEquiv K.toSubgroup.subtype
  let e' (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) :=
    S'.infInvariantsEquiv K.toSubgroup.subtype
  rw [← LinearMap.trace_conj' T (e K), ← LinearMap.trace_conj' T' (e' K)]
  refine trace_eq_of_forall_hasSimpleZero (hw := hw) hn c hc c' hc'
    (fun K hK ↦ have := h_fin K hK; .of_surjective _ (e K).surjective)
    (fun K hK ↦ have := h_fin' K hK; .of_surjective _ (e' K).surjective)
    (fun K hK b v hv hb_cusp hb_simple T T' hT hT' ↦ ?_) hK ha h_cusp
    ((S.forall_infInvariantsEquiv_conj_apply_iff _).2 hT)
    ((S'.forall_infInvariantsEquiv_conj_apply_iff _).2 hT')
  -- transport the operators `T` and `T'` back to subspaces of the spaces of `ρ` and `ρ'`
  obtain ⟨T, rfl⟩ := (e K).conj.surjective T
  obtain ⟨T', rfl⟩ := (e' K).conj.surjective T'
  rw [LinearMap.trace_conj', LinearMap.trace_conj']
  exact h_trace K hK b v hv hb_cusp hb_simple T T'
    ((S.forall_infInvariantsEquiv_conj_apply_iff _).1 hT)
    ((S'.forall_infInvariantsEquiv_conj_apply_iff _).1 hT')

end TauCeti.finiteAdelicUnitaryGroup
