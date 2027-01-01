/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GoodForms.Hecke
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.LabelIdempotentCuspidal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.LevelCut.Cuspidal.Trace
public import TauCeti.NumberTheory.SecondMoment.GoodIdempotent

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Determinant
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.OffLevelSeries

/-!
# Equal traces, dimensions, and off-level series determinants on good forms

Let `E` be a CM field, `w` a finite family of distinct, pairwise non-conjugate finite places of
`E`, and `ρ` a family of representations of the finite adelic unitary group `G_f` of rank `|ι|`
over `E`. Let `τ` be a compatible residue-group action on the principal-level invariants at `w`,
and let `e₀ = SecondMoment.goodIdempotent T ι π M` be the good idempotent attached to characters
`T` of extensions `K` of the residue fields.

Suppose the principal-level invariants of `ρ j` are finite-dimensional and `e₀` acts on them by an
idempotent. Then the trace of a spherical Hecke operator `A` away from `w` on the good forms
`range (τ.asAlgebraHom e₀)` is the sum over the good tuples `c` of the traces of
`A * τ.asAlgebraHom (tupleIdempotent T ι c)` on the full principal-level invariants
(`TauCeti.trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq_sum`).

Let `c` be a tuple with an irreducible component `c x`, where `K x` is algebraically closed and
`T x` is injective on the `(q ^ deg P - 1)`-th roots of unity for every irreducible `P ∣ c x`, with
`q` the order of the residue field at `w x`. The inflated idempotent `tupleIdempotent T ι c`
multiplied on the left by a spherical element then yields a test function cuspidal at `w x`
(`TauCeti.isCuspidalAt_convIndicator_tupleIdempotent`). Let `ρ j` and `ρ j'` be unitary
representations of rank at least `2` with finite-dimensional invariants at every compact open
subgroup, and suppose they have equal traces on test functions that are cuspidal at `w x` and for
which, at some split place `v`, every element of the support has integral `v`-component whose
reduced characteristic polynomial has a simple root at zero. Then
`A * τ.asAlgebraHom (tupleIdempotent T ι c)` has the same trace on both
(`TauCeti.trace_mul_tupleIdempotent_eq`).

Fix `i₀ : σ`. Every good tuple has an irreducible component at some `x` with `π x = π i₀`. So if
every `K i` is algebraically closed, every `T i` is injective on the roots of unity attached to
degrees at most `|ι|`, and the comparison of traces above holds at the places `w x` with
`π x = π i₀`, then summing over good tuples yields equal traces of every spherical Hecke operator
away from `w` on the good forms of `ρ j` and `ρ j'`
(`TauCeti.trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq`). Equal
characteristic polynomials (`AlgHom.charpoly_apply_eq_of_trace_eq`), equal determinants
(`LinearMap.det_eq_of_charpoly_eq`), and equal dimensions (`A = 1`) follow directly.

Finally, suppose that for a finite family of representations `ρ (idx b)` the full principal-level
invariants are finite-dimensional, pairing with a principal-level invariant vector is unchanged by
the part of the principal level supported away from `w`, and every spherical Hecke operator away
from `w` has the same trace on each residue image as on a reference member `j₀`. Then any family of
endomorphisms of the principal-level invariants whose matrix coefficients are given by a common
convergent off-level translate series (in particular the Rallis series) is realized by a single
spherical Hecke operator, preserves every residue image, and has the same determinant on each as on
`j₀` (`TauCeti.exists_heckeAlgebraAwayFromLevel_eq_and_det_restrict_eq_of_hasSum_translates`, with
pair specialization
`TauCeti.exists_heckeAlgebraAwayFromLevel_eq_and_det_restrict_eq_of_hasSum_translates_pair`).

## Attribution

Adapted from `New.Data.trace_heckeOnGood_eq_sum`, `New.Data.trace_mul_tupleIdem_eq`,
`New.Data.trace_heckeOnGood_eq`, `New.Data.exists_hecke_eq_rallisOperator`, and
`New.Data.det_rallisOnGood_eq` in `src/New/Spanning/Multiplicities/EqualMultiplicities.lean` of
`leanprover-community/riemann-hypothesis`
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the
spaces are forms on concrete hermitian spaces of admissible data; here the theorems are stated for
arbitrary representations with compatible residue actions and off-level translate series.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix Module MonoidAlgebra
  NumberField NumberField.IsCMField Polynomial Representation
open TauCeti.finiteAdelicUnitaryGroup TauCeti.integralAdelicUnitaryGroup
open scoped InnerProductSpace

namespace TauCeti

section TraceSum

variable {E ι σ J : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] [Fintype σ]
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {κ : Type*} {V : κ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  (ρ : ∀ k, Representation ℂ (finiteAdelicUnitaryGroup E ι) (V k))
  {j : κ}
  (τ : Representation ℂ (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
    (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype)))
  (hτ : ∀ (g : integralAdelicUnitaryGroup E ι),
    (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) →
    ∀ v : invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype),
    (τ (residuePi E ι w g) v : V j) = ρ j (g : finiteAdelicUnitaryGroup E ι) v)
  (hw : Function.Injective w) (hconj : ∀ i l, (w i).conjPlace ≠ w l)

include hτ hw hconj in
/-- **Trace on good forms as a sum over good tuples.** Suppose the principal-level invariants of
`ρ j` are finite-dimensional and the good idempotent `e₀` acts on them by an idempotent. Then the
trace of a spherical Hecke operator `A` away from `w` on the good forms
`range (τ.asAlgebraHom e₀)` equals the sum over the good tuples `c` of the trace of
`A * τ.asAlgebraHom (tupleIdempotent T ι c)` on the full principal-level invariants. -/
theorem trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq_sum
    {K : σ → Type*} [∀ i, Field (K i)]
    [∀ i, Algebra (ResidueField ((w i).adicCompletionIntegers E)) (K i)]
    (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ)
    (he : IsIdempotentElem (τ.asAlgebraHom (SecondMoment.goodIdempotent
      (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M)))
    [FiniteDimensional ℂ (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype))]
    (A : (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ) :
    LinearMap.trace ℂ
        (LinearMap.range (τ.asAlgebraHom (SecondMoment.goodIdempotent
          (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M)))
        (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj
          (SecondMoment.goodIdempotent
            (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M) A) =
      ∑ c ∈ (SecondMoment.finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber
          (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E))
          π M (Fintype.card ι)).toFinset,
        LinearMap.trace ℂ (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype))
          (A.val j * τ.asAlgebraHom (HallAlgebra.tupleIdempotent T ι c)) := by
  let e₀ := SecondMoment.goodIdempotent
    (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M
  have hmaps : ∀ y ∈ LinearMap.range (τ.asAlgebraHom e₀),
      A.val j y ∈ LinearMap.range (τ.asAlgebraHom e₀) :=
    fun _ ↦ heckeAlgebraAwayFromLevel_apply_mem_range ρ τ hτ hw hconj e₀ A
  have hrest : heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e₀ A =
      (A.val j).restrict hmaps :=
    LinearMap.ext fun y ↦ Subtype.ext (by simp)
  have htr := LinearMap.trace_mul_eq_mul_trace_restrict_range (a := (1 : ℂ))
    (by rw [one_smul]; exact he.eq) hmaps
  rw [hrest, ← one_mul (LinearMap.trace ℂ _ _), ← htr, _root_.LinearMap.trace_mul_comm]
  simp only [e₀, SecondMoment.goodIdempotent_def, map_sum, Finset.mul_sum]

end TraceSum

section EqualTraces

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] [Fintype σ]
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {κ : Type*} {V : κ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  (ρ : ∀ k, Representation ℂ (finiteAdelicUnitaryGroup E ι) (V k))
  {j j' : κ}
  (τ : Representation ℂ (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
    (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype)))
  (hτ : ∀ (g : integralAdelicUnitaryGroup E ι),
    (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) →
    ∀ v : invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype),
    (τ (residuePi E ι w g) v : V j) = ρ j (g : finiteAdelicUnitaryGroup E ι) v)
  (τ' : Representation ℂ (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
    (invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype)))
  (hτ' : ∀ (g : integralAdelicUnitaryGroup E ι),
    (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) →
    ∀ v : invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype),
    (τ' (residuePi E ι w g) v : V j') = ρ j' (g : finiteAdelicUnitaryGroup E ι) v)
  (hw : Function.Injective w) (hconj : ∀ i l, (w i).conjPlace ≠ w l)

include hτ hτ' hw hconj in
/-- **Equal traces for an irreducible tuple idempotent.** Suppose `ρ j` and `ρ j'` are unitary
representations of `G_f` of rank at least `2` with finite-dimensional spaces of vectors fixed by
every compact open subgroup, and suppose they have equal traces on test functions that are cuspidal
at `w x` and for which, at some split place `v`, every element of the support has integral
`v`-component whose reduced characteristic polynomial has a simple root at zero. Suppose also that
`K x` is algebraically closed, that `c x` is irreducible, and that `T x` is injective on the
`(q ^ deg P - 1)`-th roots of unity for every irreducible `P ∣ c x`, with `q` the order of the
residue field at `w x`. Then for every spherical Hecke operator `A` away from `w`, the operators
`A * τ(e_c)` and `A * τ'(e_c)` have the same trace on the principal-level invariants. -/
theorem trace_mul_tupleIdempotent_eq (hn : 2 ≤ Fintype.card ι)
    (cV : InnerProductSpace.Core ℂ (V j))
    (hcV : ∀ g x y, cV.inner (ρ j g x) (ρ j g y) = cV.inner x y)
    (cV' : InnerProductSpace.Core ℂ (V j'))
    (hcV' : ∀ g x y, cV'.inner (ρ j' g x) (ρ j' g y) = cV'.inner x y)
    (h_fin : ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) →
        FiniteDimensional ℂ (invariants ((ρ j).comp K.toSubgroup.subtype)))
    (h_fin' : ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) →
        FiniteDimensional ℂ (invariants ((ρ j').comp K.toSubgroup.subtype)))
    {K : σ → Type*} [∀ i, Field (K i)]
    [∀ i, Algebra (ResidueField ((w i).adicCompletionIntegers E)) (K i)]
    {x : σ} [IsAlgClosed (K x)]
    (T : ∀ i, MulChar (K i) ℂ)
    {c : ∀ i, (ResidueField ((w i).adicCompletionIntegers E))[X]}
    (hirr : Irreducible (c x))
    (hT : ∀ P : (ResidueField ((w x).adicCompletionIntegers E))[X], Irreducible P → P ∣ c x →
      Set.InjOn (T x)
        {z | z ^ (Nat.card (ResidueField ((w x).adicCompletionIntegers E)) ^ P.natDegree - 1) = 1})
    (h_trace : ∀ (U : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
      (hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)))
      (b : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) (v : HeightOneSpectrum (𝓞 E)),
      v.conjPlace ≠ v → IsCuspidalAt (hconj x x) (convIndicator ℂ U hU b).val →
      (∀ y, (convIndicator ℂ U hU b).val y ≠ 0 → HasSimpleZero (v.adicCompletionIntegers E)
        (proj E ι v y : Matrix ι ι (v.adicCompletion E))) →
      ∀ (S : Module.End ℂ (invariants ((ρ j).comp U.toSubgroup.subtype)))
        (S' : Module.End ℂ (invariants ((ρ j').comp U.toSubgroup.subtype))),
        (∀ y, (S y).val = (ρ j).asAlgebraHom b y.val) →
        (∀ y, (S' y).val = (ρ j').asAlgebraHom b y.val) →
          LinearMap.trace ℂ _ S = LinearMap.trace ℂ _ S')
    (A : (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ) :
    LinearMap.trace ℂ (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype))
        (A.val j * τ.asAlgebraHom (HallAlgebra.tupleIdempotent T ι c)) =
      LinearMap.trace ℂ (invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype))
        (A.val j' * τ'.asAlgebraHom (HallAlgebra.tupleIdempotent T ι c)) := by
  classical
  obtain ⟨a, ha⟩ := Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mp A.property
  let U : OpenSubgroup (finiteAdelicUnitaryGroup E ι) :=
    ⟨residueLevel E ι w ⊥, (isUnitaryLevel_residueLevel (Set.finite_range w)).isOpen⟩
  have hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)) :=
    (isUnitaryLevel_residueLevel (Set.finite_range w)).isCompact
  -- Choose a section `s` of `residuePi` supported on `⋃ i, {w i, conj (w i)}`.
  choose s hs_supp hs_eq using fun g ↦ exists_mem_supportedOn_residuePi_eq (ι := ι) hw hconj g
  let b : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι) :=
    mapDomainAlgHom ℂ ℂ (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ).subtype a.val
  let f : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι) :=
    b * mapDomain ((integralAdelicUnitaryGroup E ι).subtype ∘ s)
      (HallAlgebra.tupleIdempotent T ι c)
  have hf_mem : f ∈ U.toSubgroup.toSubmonoid.universalLevelAlgebra ℂ :=
    mul_mem
      (Subgroup.mem_sphericalSubalgebra_iff_mapDomainAlgHom_mem_universalLevelAlgebra.mp a.property)
      (Submonoid.mapDomain_mem_universalLevelAlgebra_of_forall_conj_mem fun g _ k hk ↦
        (Subgroup.mem_normalizer_iff''.mp
          (integralAdelicUnitaryGroup_le_normalizer_residueLevel_bot (s g).property) k).mp hk)
  have hf_cusp : IsCuspidalAt (hconj x x) (convIndicator ℂ U hU f).val :=
    isCuspidalAt_convIndicator_tupleIdempotent (fun i hi ↦ fun h ↦ hi (hw h)) (hconj x) hU rfl
      hs_eq T hirr hT b
  have hact {k : κ}
      (σ_res : Representation ℂ (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
        (invariants ((ρ k).comp (residueLevel E ι w ⊥).subtype)))
      (hσ : ∀ (g : integralAdelicUnitaryGroup E ι),
        (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) →
        ∀ v : invariants ((ρ k).comp (residueLevel E ι w ⊥).subtype),
        (σ_res (residuePi E ι w g) v : V k) = ρ k (g : finiteAdelicUnitaryGroup E ι) v)
      (y : invariants ((ρ k).comp U.toSubgroup.subtype)) :
      ((A.val k * σ_res.asAlgebraHom (HallAlgebra.tupleIdempotent T ι c)) y).val =
        (ρ k).asAlgebraHom f y.val := by
    have hres : ∀ e : MonoidAlgebra ℂ (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))),
        (σ_res.asAlgebraHom e y).val =
          (ρ k).asAlgebraHom
            (mapDomain ((integralAdelicUnitaryGroup E ι).subtype ∘ s) e) y.val := by
      intro e
      induction e using MonoidAlgebra.induction_linear with
      | zero => simp
      | add e₁ e₂ he₁ he₂ =>
        simp only [mapDomain_add, map_add, LinearMap.add_apply, Submodule.coe_add, he₁, he₂]
      | single g r =>
        simp only [mapDomain_single, Function.comp_apply, Subgroup.coe_subtype, asAlgebraHom_single,
          LinearMap.smul_apply, Submodule.coe_smul]
        congr 1
        simpa only [hs_eq g] using hσ (s g) (hs_supp g) y
    rw [mul_apply_eq_comp, ← ha k, Subgroup.coe_sphericalAction_apply, hres, map_mul,
      mul_apply_eq_comp]
  exact trace_eq_of_forall_hasSimpleZero hn cV hcV cV' hcV' h_fin h_fin' h_trace hU hf_mem hf_cusp
    (hact τ hτ) (hact τ' hτ')

include hτ hτ' hw hconj in
/-- **Equal traces of spherical Hecke operators on good forms.** Suppose `ρ j` and `ρ j'` are
unitary representations of `G_f` of rank at least `2` with finite-dimensional spaces of vectors
fixed by every compact open subgroup. Let every `K i` be algebraically closed and every `T i`
injective on the `(q ^ deg P - 1)`-th roots of unity for irreducible `P` of degree at most `|ι|`,
with `q` the order of the residue field at `w i`. Fix `i₀ : σ` and suppose that, for every `x` with
`π x = π i₀`, the two representations have equal traces on test functions that are cuspidal at
`w x` and for which, at some split place `v`, every element of the support has integral
`v`-component whose reduced characteristic polynomial has a simple root at zero. Then every
spherical Hecke operator `A` away from `w` has the same trace on the good forms of `ρ j` and
`ρ j'`. No irreducibility is assumed: every good tuple has an irreducible component at some `x`
with `π x = π i₀`. -/
theorem trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq {J : Type*}
    (hn : 2 ≤ Fintype.card ι)
    (cV : InnerProductSpace.Core ℂ (V j))
    (hcV : ∀ g x y, cV.inner (ρ j g x) (ρ j g y) = cV.inner x y)
    (cV' : InnerProductSpace.Core ℂ (V j'))
    (hcV' : ∀ g x y, cV'.inner (ρ j' g x) (ρ j' g y) = cV'.inner x y)
    (h_fin : ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) →
        FiniteDimensional ℂ (invariants ((ρ j).comp K.toSubgroup.subtype)))
    (h_fin' : ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)) →
        FiniteDimensional ℂ (invariants ((ρ j').comp K.toSubgroup.subtype)))
    {K : σ → Type*} [∀ i, Field (K i)]
    [∀ i, Algebra (ResidueField ((w i).adicCompletionIntegers E)) (K i)] [∀ i, IsAlgClosed (K i)]
    (T : ∀ i, MulChar (K i) ℂ)
    (hT : ∀ i (P : (ResidueField ((w i).adicCompletionIntegers E))[X]), Irreducible P →
      P.natDegree ≤ Fintype.card ι → Set.InjOn (T i)
        {z | z ^ (Nat.card (ResidueField ((w i).adicCompletionIntegers E)) ^ P.natDegree - 1) = 1})
    (π : σ → J) (M : ℕ) (i₀ : σ)
    (h_trace : ∀ x, π x = π i₀ → ∀ (U : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
      (hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)))
      (b : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) (v : HeightOneSpectrum (𝓞 E)),
      v.conjPlace ≠ v → IsCuspidalAt (hconj x x) (convIndicator ℂ U hU b).val →
      (∀ y, (convIndicator ℂ U hU b).val y ≠ 0 → HasSimpleZero (v.adicCompletionIntegers E)
        (proj E ι v y : Matrix ι ι (v.adicCompletion E))) →
      ∀ (S : Module.End ℂ (invariants ((ρ j).comp U.toSubgroup.subtype)))
        (S' : Module.End ℂ (invariants ((ρ j').comp U.toSubgroup.subtype))),
        (∀ y, (S y).val = (ρ j).asAlgebraHom b y.val) →
        (∀ y, (S' y).val = (ρ j').asAlgebraHom b y.val) →
          LinearMap.trace ℂ _ S = LinearMap.trace ℂ _ S')
    (A : (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ) :
    LinearMap.trace ℂ
        (LinearMap.range (τ.asAlgebraHom (SecondMoment.goodIdempotent
          (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M)))
        (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj
          (SecondMoment.goodIdempotent
            (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M) A) =
      LinearMap.trace ℂ
        (LinearMap.range (τ'.asAlgebraHom (SecondMoment.goodIdempotent
          (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M)))
        (heckeAlgebraAwayFromLevelOnResidueImage ρ τ' hτ' hw hconj
          (SecondMoment.goodIdempotent
            (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M) A) := by
  let U : OpenSubgroup (finiteAdelicUnitaryGroup E ι) :=
    ⟨residueLevel E ι w ⊥, (isUnitaryLevel_residueLevel (Set.finite_range w)).isOpen⟩
  have hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)) :=
    (isUnitaryLevel_residueLevel (Set.finite_range w)).isCompact
  have : FiniteDimensional ℂ (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype)) :=
    h_fin U hU
  have : FiniteDimensional ℂ (invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype)) :=
    h_fin' U hU
  have he := SecondMoment.isIdempotentElem_goodIdempotent
    (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T hT π M
  rw [trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq_sum ρ τ hτ hw hconj T π M
      (he.map τ.asAlgebraHom),
    trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq_sum ρ τ' hτ' hw hconj T π M
      (he.map τ'.asAlgebraHom)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' := (Set.Finite.mem_toFinset _).mp hc
  obtain ⟨⟨x, hx⟩, hx_prim⟩ := (SecondMoment.isGoodTuple_iff.mp (hc'.2 i₀)).2
  exact trace_mul_tupleIdempotent_eq ρ τ hτ τ' hτ' hw hconj hn cV hcV cV' hcV' h_fin h_fin' T
    hx_prim.irreducible
    (fun P hP hPdvd ↦ hT x P hP
      ((Polynomial.natDegree_le_of_dvd hPdvd hx_prim.irreducible.ne_zero).trans (hc'.1 x).le))
    (h_trace x hx) A

end EqualTraces

section TranslateSeriesDet

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι]
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {𝕜 κ : Type*} [RCLike 𝕜] {V : κ → Type*}
  [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace 𝕜 (V k)]
  (ρ : ∀ k, Representation 𝕜 (finiteAdelicUnitaryGroup E ι) (V k))
  (hw : Function.Injective w) (hconj : ∀ i l, (w i).conjPlace ≠ w l)

include hw hconj in
/-- **Equal determinants of an off-level translate series on a finite family of residue images.**
Suppose that for a finite family of representations `ρ (idx b)` the full spaces of principal-level
invariants are finite-dimensional, and that pairing with a principal-level invariant vector is
unchanged by the elements of the principal level supported away from `w` (as for unitary
representations). Suppose also that every spherical Hecke operator away from `w` has the same trace
on each residue image `range ((τ b).asAlgebraHom (e b))` as on `j₀`, and that `R b` are
endomorphisms of the full spaces whose matrix coefficients are given by a common convergent series
`∑_i a i * ⟪y, ρ (idx b) (g i) x⟫` of off-level translates (as in the Rallis inner product formula).
Then one spherical Hecke operator away from `w` realizes every `R b`; in particular every `R b`
preserves its residue image and has the same determinant on it as `R j₀`. -/
theorem exists_heckeAlgebraAwayFromLevel_eq_and_det_restrict_eq_of_hasSum_translates
    {J : Type*} [Finite J] (idx : J → κ) (j₀ : J)
    (τ : ∀ b, Representation 𝕜 (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype)))
    (hτ : ∀ b (g : integralAdelicUnitaryGroup E ι),
      (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) →
      ∀ v : invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype),
      (τ b (residuePi E ι w g) v : V (idx b)) = ρ (idx b) (g : finiteAdelicUnitaryGroup E ι) v)
    (e : J → MonoidAlgebra 𝕜 (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))))
    [∀ b, FiniteDimensional 𝕜 (invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype))]
    (hρ : ∀ b (k : ↥(residueLevel E ι w ⊥ ⊓
        supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ))
      (y : invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype)) (z : V (idx b)),
      ⟪(y : V (idx b)), ρ (idx b) (k : finiteAdelicUnitaryGroup E ι) z⟫_𝕜 =
        ⟪(y : V (idx b)), z⟫_𝕜)
    (htrace : ∀ b (A : (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
        (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ),
      LinearMap.trace 𝕜 (LinearMap.range ((τ b).asAlgebraHom (e b)))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ (τ b) (hτ b) hw hconj (e b) A) =
        LinearMap.trace 𝕜 (LinearMap.range ((τ j₀).asAlgebraHom (e j₀)))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ (τ j₀) (hτ j₀) hw hconj (e j₀) A))
    {I : Type*} (g : I → supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) (a : I → 𝕜)
    {R : ∀ b, Module.End 𝕜 (invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype))}
    (hR : ∀ b (x y : invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype)),
      HasSum (fun i ↦ a i * ⟪(y : V (idx b)), ρ (idx b) (g i) x⟫_𝕜) ⟪y, R b x⟫_𝕜) :
    ∃ A : (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
        (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      (∀ b, A.val (idx b) = R b) ∧
      ∃ hPR : ∀ b, ∀ x ∈ LinearMap.range ((τ b).asAlgebraHom (e b)),
          R b x ∈ LinearMap.range ((τ b).asAlgebraHom (e b)),
        ∀ b, ((R b).restrict (hPR b)).det = ((R j₀).restrict (hPR j₀)).det := by
  let H := (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
    (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ
  -- Lift each translate to a Hecke operator with the same matrix coefficients.
  choose T hT using fun i ↦ exists_heckeAlgebraAwayFromLevel_inner_eq_inner_translate w ⊥ ρ (g i)
  let F (b : J) := invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype)
  let ev (b : J) : H →ₐ[𝕜] Module.End 𝕜 (F b) := (Pi.evalAlgHom 𝕜 (fun k ↦ Module.End 𝕜
    (invariants ((ρ k).comp (residueLevel E ι w ⊥).subtype))) (idx b)).comp H.val
  have ev_apply (b : J) (B : H) : ev b B = B.val (idx b) := by
    simp only [ev, AlgHom.comp_apply, Pi.evalAlgHom_apply, Subalgebra.val_apply]
  let P (b : J) : Submodule 𝕜 (F b) := LinearMap.range ((τ b).asAlgebraHom (e b))
  have hP (b : J) (B : H) (x : F b) (hx : x ∈ P b) : ev b B x ∈ P b := by
    rw [ev_apply]
    exact heckeAlgebraAwayFromLevel_apply_mem_range ρ (τ b) (hτ b) hw hconj (e b) B hx
  have hev (b : J) (B : H) : (ev b).restrictEnd (P b) (hP b) B =
      heckeAlgebraAwayFromLevelOnResidueImage ρ (τ b) (hτ b) hw hconj (e b) B :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [AlgHom.coe_restrictEnd_apply, ev_apply, coe_heckeAlgebraAwayFromLevelOnResidueImage_apply]
  have hsum (b : J) (x y : F b) :
      HasSum (fun i ↦ ⟪y, ev b (a i • T i) x⟫_𝕜) ⟪y, R b x⟫_𝕜 := by
    convert hR b x y using 2 with i
    rw [map_smul, ev_apply, LinearMap.smul_apply, inner_smul_right]
    exact congrArg _ (hT i (idx b) (hρ b) x y)
  obtain ⟨A, hA, hQ, hdet⟩ :=
    AlgHom.exists_eq_and_det_restrict_eq_of_trace_eq_of_hasSum_inner_apply ev P hP j₀
      (fun b B ↦ by rw [hev b B, hev j₀ B]; exact htrace b B) hsum
  exact ⟨A, fun b ↦ (ev_apply b A).symm.trans (hA b), hQ, hdet⟩

include hw hconj in
/-- **Equal determinants of an off-level translate series on two residue images.** Specialization
of `exists_heckeAlgebraAwayFromLevel_eq_and_det_restrict_eq_of_hasSum_translates` to a pair of
representations `ρ j` and `ρ j'`. -/
theorem exists_heckeAlgebraAwayFromLevel_eq_and_det_restrict_eq_of_hasSum_translates_pair
    {j j' : κ}
    (τ : Representation 𝕜 (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype)))
    (hτ : ∀ (g : integralAdelicUnitaryGroup E ι),
      (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) →
      ∀ v : invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype),
      (τ (residuePi E ι w g) v : V j) = ρ j (g : finiteAdelicUnitaryGroup E ι) v)
    (τ' : Representation 𝕜 (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype)))
    (hτ' : ∀ (g : integralAdelicUnitaryGroup E ι),
      (g : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) →
      ∀ v : invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype),
      (τ' (residuePi E ι w g) v : V j') = ρ j' (g : finiteAdelicUnitaryGroup E ι) v)
    (e e' : MonoidAlgebra 𝕜 (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))))
    [FiniteDimensional 𝕜 (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype))]
    [FiniteDimensional 𝕜 (invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype))]
    (hρ : ∀ (k : ↥(residueLevel E ι w ⊥ ⊓
        supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ))
      (y : invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype)) (z : V j),
      ⟪(y : V j), ρ j (k : finiteAdelicUnitaryGroup E ι) z⟫_𝕜 = ⟪(y : V j), z⟫_𝕜)
    (hρ' : ∀ (k : ↥(residueLevel E ι w ⊥ ⊓
        supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ))
      (y : invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype)) (z : V j'),
      ⟪(y : V j'), ρ j' (k : finiteAdelicUnitaryGroup E ι) z⟫_𝕜 = ⟪(y : V j'), z⟫_𝕜)
    (htrace : ∀ A : (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
        (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      LinearMap.trace 𝕜 (LinearMap.range (τ.asAlgebraHom e))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e A) =
        LinearMap.trace 𝕜 (LinearMap.range (τ'.asAlgebraHom e'))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ' hτ' hw hconj e' A))
    {I : Type*} (g : I → supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) (a : I → 𝕜)
    {R : Module.End 𝕜 (invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype))}
    {R' : Module.End 𝕜 (invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype))}
    (hR : ∀ x y : invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype),
      HasSum (fun i ↦ a i * ⟪(y : V j), ρ j (g i) x⟫_𝕜) ⟪y, R x⟫_𝕜)
    (hR' : ∀ x y : invariants ((ρ j').comp (residueLevel E ι w ⊥).subtype),
      HasSum (fun i ↦ a i * ⟪(y : V j'), ρ j' (g i) x⟫_𝕜) ⟪y, R' x⟫_𝕜) :
    ∃ A : (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
        (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      A.val j = R ∧ A.val j' = R' ∧
      ∃ (hPR : ∀ x ∈ LinearMap.range (τ.asAlgebraHom e), R x ∈ LinearMap.range (τ.asAlgebraHom e))
        (hPR' : ∀ x ∈ LinearMap.range (τ'.asAlgebraHom e'),
          R' x ∈ LinearMap.range (τ'.asAlgebraHom e')),
        (R.restrict hPR).det = (R'.restrict hPR').det := by
  have : ∀ b : Bool, FiniteDimensional 𝕜
      (invariants ((ρ (Bool.rec j' j b)).comp (residueLevel E ι w ⊥).subtype)) := by
    rintro (_ | _) <;> assumption
  obtain ⟨A, hA, hPR, hdet⟩ :=
    exists_heckeAlgebraAwayFromLevel_eq_and_det_restrict_eq_of_hasSum_translates
      ρ hw hconj (Bool.rec j' j) true (Bool.rec τ' τ) (Bool.rec hτ' hτ) (Bool.rec e' e)
      (Bool.rec hρ' hρ)
      (fun b B ↦ by cases b with | false => exact (htrace B).symm | true => rfl)
      g a (R := Bool.rec R' R) (Bool.rec hR' hR)
  exact ⟨A, hA true, hA false, hPR true, hPR false, (hdet false).symm⟩

end TranslateSeriesDet

end TauCeti
