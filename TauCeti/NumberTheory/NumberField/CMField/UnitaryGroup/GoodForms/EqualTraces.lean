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
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.OffLevelSeries
public import TauCeti.NumberTheory.SecondMoment.GoodIdempotent

import Mathlib.LinearAlgebra.PID
import TauCeti.LinearAlgebra.Charpoly.AlgebraAction
import TauCeti.LinearAlgebra.Charpoly.Trace

/-!
# Equal traces, dimensions, and off-level series determinants on good forms

Let `E` be a CM field, `w` a finite family of distinct, pairwise non-conjugate finite places of
`E`, and `ρ` a family of representations of the finite adelic unitary group `G_f` of rank `|ι|`
over `E`. Let `τ` be a compatible residue-group action on the principal-level invariants at `w`,
and let `e₀ = SecondMoment.goodIdempotent T ι π M` be the good idempotent attached to characters
`T` of extensions `K` of the residue fields.

When `e₀` is idempotent, the trace of a spherical Hecke operator `A` away from `w` on the good
forms `range (τ.asAlgebraHom e₀)` is the sum over the good tuples `c` of the traces of
`A * τ.asAlgebraHom (tupleIdempotent T ι c)` on the full principal-level invariants
(`TauCeti.trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq_sum`). For a tuple `c`
whose component `c x` is irreducible, the inflated idempotent `tupleIdempotent T ι c` multiplied
on the left by a spherical element yields a test function cuspidal at `w x`
(`TauCeti.isCuspidalAt_convIndicator_tupleIdempotent`). Consequently, for two unitary
representations `ρ j` and `ρ j'` of rank at least `2` that have equal traces on cuspidal test
functions with a simple zero at a split place, `A * τ.asAlgebraHom (tupleIdempotent T ι c)` has
the same trace on both (`TauCeti.trace_mul_tupleIdempotent_eq`).

Summing over good tuples yields equal traces of every spherical Hecke operator away from `w` on
the good forms of `ρ j` and `ρ j'`
(`TauCeti.trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq`), from which equal
characteristic polynomials (`AlgHom.charpoly_apply_eq_of_trace_eq`), equal determinants
(`LinearMap.det_eq_of_charpoly_eq`), and equal dimensions (`A = 1`) follow directly. Finally,
whenever every spherical Hecke operator away from `w` has the same trace on two residue images,
any pair of endomorphisms whose matrix coefficients are given by a common convergent off-level
translate series (in particular the Rallis series) is realized by a single spherical Hecke
operator, preserves both residue images, and has the same determinant on both
(`TauCeti.exists_heckeAlgebraAwayFromLevel_eq_and_det_restrict_eq_of_hasSum_translates`).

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
/-- **Trace on good forms as a sum over good tuples.** When the good idempotent `e₀` is
idempotent, the trace of a spherical Hecke operator `A` away from `w` on the good forms
`range (τ.asAlgebraHom e₀)` equals the sum over the good tuples `c` of the trace of
`A * τ.asAlgebraHom (tupleIdempotent T ι c)` on the full principal-level invariants. -/
theorem trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq_sum
    {K : σ → Type*} [∀ i, Field (K i)]
    [∀ i, Algebra (ResidueField ((w i).adicCompletionIntegers E)) (K i)]
    (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ)
    (he : IsIdempotentElem (SecondMoment.goodIdempotent
      (k := fun i ↦ ResidueField ((w i).adicCompletionIntegers E)) T ι π M))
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
  have he_op : IsIdempotentElem (τ.asAlgebraHom e₀) := he.map τ.asAlgebraHom
  have hmaps : ∀ y : invariants ((ρ j).comp (residueLevel E ι w ⊥).subtype),
      (A.val j * τ.asAlgebraHom e₀) y ∈ LinearMap.range (τ.asAlgebraHom e₀) := fun y ↦
    heckeAlgebraAwayFromLevel_apply_mem_range ρ τ hτ hw hconj e₀ A (LinearMap.mem_range_self _ y)
  have hrest : heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e₀ A =
      (A.val j * τ.asAlgebraHom e₀).restrict fun y _ ↦ hmaps y := by
    ext y : 2
    rcases y with ⟨_, ⟨z, rfl⟩⟩
    simp only [coe_heckeAlgebraAwayFromLevelOnResidueImage_apply, LinearMap.restrict_apply,
      mul_apply_eq_comp, ← mul_apply_eq_comp (τ.asAlgebraHom e₀), he_op.eq]
  rw [hrest, LinearMap.trace_restrict_eq_of_forall_mem _ _ hmaps]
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

omit [Fintype σ] in
/-- Any element lifted from the residue group algebra by a map into `K₀` lies in the universal
level algebra of the principal residue level `residueLevel E ι w ⊥`. -/
private theorem mapDomain_mem_universalLevelAlgebra_residueLevel
    (s : (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) →
      integralAdelicUnitaryGroup E ι)
    (e : MonoidAlgebra ℂ (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))) :
    mapDomain ((integralAdelicUnitaryGroup E ι).subtype ∘ s) e ∈
      (residueLevel E ι w ⊥).toSubmonoid.universalLevelAlgebra ℂ := by
  refine Submonoid.mem_universalLevelAlgebra.2 fun M _ _ σ_rep ↦
    mem_levelAlgebra_toSubmonoid_iff.2 fun y hy ↦ ?_
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  rw [Representation.weightSpace_one] at hy ⊢
  induction e using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simpa only [mapDomain_add, map_add, LinearMap.add_apply] using Submodule.add_mem _ ha hb
  | single g r =>
    rw [mapDomain_single, Function.comp_apply, Subgroup.coe_subtype, asAlgebraHom_single,
      LinearMap.smul_apply]
    refine Submodule.smul_mem _ r ((mem_invariants _ _).2 fun k ↦ ?_)
    have hconj_k :
        (s g : finiteAdelicUnitaryGroup E ι)⁻¹ * k.val * (s g : finiteAdelicUnitaryGroup E ι) ∈
          residueLevel E ι w ⊥ := by
      obtain ⟨hk₀, hk₁⟩ := mem_residueLevel_iff.1 k.property
      refine mem_residueLevel_iff.2
        ⟨mul_mem (mul_mem (inv_mem (s g).property) hk₀) (s g).property, ?_⟩
      have hmul :
          (⟨(s g : finiteAdelicUnitaryGroup E ι)⁻¹ * k.val * (s g : finiteAdelicUnitaryGroup E ι),
            mul_mem (mul_mem (inv_mem (s g).property) hk₀) (s g).property⟩ :
              integralAdelicUnitaryGroup E ι) = (s g)⁻¹ * ⟨k.val, hk₀⟩ * s g := by
        ext : 1
        rfl
      rw [hmul, map_mul, map_mul, map_inv, Subgroup.mem_bot.1 hk₁, mul_one, inv_mul_cancel]
      exact Subgroup.one_mem ⊥
    have hfix := (mem_invariants _ _).1 hy ⟨_, hconj_k⟩
    have heq : k.val * (s g : finiteAdelicUnitaryGroup E ι) =
        (s g : finiteAdelicUnitaryGroup E ι) *
          ((s g : finiteAdelicUnitaryGroup E ι)⁻¹ * k.val *
            (s g : finiteAdelicUnitaryGroup E ι)) := by
      group
    calc σ_rep k.val (σ_rep (s g : finiteAdelicUnitaryGroup E ι) y)
        = σ_rep (k.val * (s g : finiteAdelicUnitaryGroup E ι)) y := by rw [map_mul]; rfl
      _ = σ_rep (s g : finiteAdelicUnitaryGroup E ι)
            (σ_rep ((s g : finiteAdelicUnitaryGroup E ι)⁻¹ * k.val *
              (s g : finiteAdelicUnitaryGroup E ι)) y) := by rw [heq, map_mul]; rfl
      _ = σ_rep (s g : finiteAdelicUnitaryGroup E ι) y := by simpa using congrArg (σ_rep (s g)) hfix

omit [Fintype σ] in
/-- A spherical element away from `w` pushes forward into the universal level algebra of
`residueLevel E ι w ⊥`. -/
private theorem mapDomainAlgHom_mem_universalLevelAlgebra_of_mem_sphericalSubalgebra
    {a : MonoidAlgebra ℂ (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ)}
    (ha : a ∈ (residueLevel E ι w ⊥).sphericalSubalgebra ℂ
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ)) :
    mapDomainAlgHom ℂ ℂ (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ).subtype a ∈
      (residueLevel E ι w ⊥).toSubmonoid.universalLevelAlgebra ℂ :=
  Submonoid.mem_universalLevelAlgebra.2 fun M _ _ σ_rep ↦
    mem_levelAlgebra_toSubmonoid_iff.2 fun _ hy ↦ by
      let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
      rw [Representation.weightSpace_one] at hy ⊢
      exact Subgroup.mapsTo_invariants_of_mem_sphericalSubalgebra ha σ_rep hy

include hτ hτ' hw hconj in
/-- **Equal traces for an irreducible tuple idempotent.** Suppose `ρ j` and `ρ j'` are unitary
representations of `G_f` of rank at least `2` with finite-dimensional spaces of vectors fixed by
every compact open subgroup, and suppose they have equal traces on test functions that are cuspidal
at `w x` and have a simple zero at some split place `v`. If `c x` is irreducible and `T x` is
injective on the relevant roots of unity, then for every spherical Hecke operator `A` away from
`w`, the operators `A * τ(e_c)` and `A * τ'(e_c)` have the same trace on the principal-level
invariants. -/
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
    mul_mem (mapDomainAlgHom_mem_universalLevelAlgebra_of_mem_sphericalSubalgebra a.property)
      (mapDomain_mem_universalLevelAlgebra_residueLevel s _)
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
/-- **Equal traces of spherical Hecke operators on good forms.** Under the hypotheses of
`TauCeti.trace_mul_tupleIdempotent_eq` at every place `w x`, with `σ` nonempty, every spherical
Hecke operator `A` away from `w` has the same trace on the good forms of `ρ j` and `ρ j'`. -/
theorem trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq [Nonempty σ] {J : Type*}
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
    (π : σ → J) (M : ℕ)
    (h_trace : ∀ (x : σ) (U : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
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
  rw [trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq_sum ρ τ hτ hw hconj T π M he,
    trace_heckeAlgebraAwayFromLevelOnResidueImage_goodIdempotent_eq_sum ρ τ' hτ' hw hconj T π M he]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' := (Set.Finite.mem_toFinset _).mp hc
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  obtain ⟨⟨x, _⟩, hx_prim⟩ := (SecondMoment.isGoodTuple_iff.mp (hc'.2 i₀)).2
  exact trace_mul_tupleIdempotent_eq ρ τ hτ τ' hτ' hw hconj hn cV hcV cV' hcV' h_fin h_fin' T
    hx_prim.irreducible
    (fun P hP hPdvd ↦ hT x P hP
      ((Polynomial.natDegree_le_of_dvd hPdvd hx_prim.irreducible.ne_zero).trans (hc'.1 x).le))
    (h_trace x) A

end EqualTraces

section TranslateSeriesDet

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι]
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {𝕜 κ : Type*} [RCLike 𝕜] {V : κ → Type*}
  [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace 𝕜 (V k)]
  (ρ : ∀ k, Representation 𝕜 (finiteAdelicUnitaryGroup E ι) (V k))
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
  (hw : Function.Injective w) (hconj : ∀ i l, (w i).conjPlace ≠ w l)

include hτ hτ' hw hconj in
/-- **Equal determinants of an off-level translate series on two residue images.** Suppose that
every spherical Hecke operator away from `w` has the same trace on two finite-dimensional residue
images `range (τ.asAlgebraHom e)` and `range (τ'.asAlgebraHom e')`, and that `R`, `R'` are
endomorphisms of the principal-level invariants of `ρ j`, `ρ j'` whose matrix coefficients are
given by a common convergent series `∑_i a i * ⟪y, ρ (g i) x⟫` of off-level translates (as in the
Rallis inner product formula). Then one spherical Hecke operator away from `w` realizes both `R`
and `R'`; in particular `R` and `R'` preserve the residue images and have the same determinant on
them. -/
theorem exists_heckeAlgebraAwayFromLevel_eq_and_det_restrict_eq_of_hasSum_translates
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
  let idx : Bool → κ := fun b ↦ bif b then j else j'
  have : ∀ b : Bool,
      FiniteDimensional 𝕜 (invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype)) := by
    rintro (_ | _) <;> assumption
  have : ∀ b : Bool, FiniteDimensional 𝕜
      (Module.End 𝕜 (invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype))) :=
    fun _ ↦ Module.Finite.linearMap 𝕜 𝕜 _ _
  have : FiniteDimensional 𝕜 (∀ b : Bool,
      Module.End 𝕜 (invariants ((ρ (idx b)).comp (residueLevel E ι w ⊥).subtype))) :=
    Module.Finite.pi
  have : FiniteDimensional 𝕜 (LinearMap.pi fun b : Bool ↦ (1 : 𝕜) •
      ((residueLevel E ι w ⊥).sphericalAction
        (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) (ρ (idx b))).toLinearMap).range :=
    FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨T, hT⟩ := exists_heckeAlgebraAwayFromLevel_inner_eq_of_hasSum_residueLevel_translates
    (w := w) (H := ⊥) (ρ := fun b : Bool ↦ ρ (idx b))
    (fun b ↦ match b with | true => hρ | false => hρ') g a (fun _ ↦ (1 : 𝕜))
    (B := fun b ↦ match b with
      | true => fun x y ↦ ⟪y, R x⟫_𝕜 | false => fun x y ↦ ⟪y, R' x⟫_𝕜)
    (fun b x y ↦ by cases b <;> simp_rw [one_mul]; exacts [hR' x y, hR x y])
  obtain ⟨s, hs⟩ := Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mp T.property
  let A : (residueLevel E ι w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E ι (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ :=
    ⟨fun k ↦ (residueLevel E ι w ⊥).sphericalAction _ (ρ k) s,
      Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mpr ⟨s, fun _ ↦ rfl⟩⟩
  have hAj : A.val j = R := LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ by
    have h := hT true x y
    rw [one_mul, ← hs true] at h
    exact h
  have hAj' : A.val j' = R' := LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ by
    have h := hT false x y
    rw [one_mul, ← hs false] at h
    exact h
  have hPR : ∀ x ∈ LinearMap.range (τ.asAlgebraHom e), R x ∈ LinearMap.range (τ.asAlgebraHom e) :=
    fun x hx ↦ hAj ▸ heckeAlgebraAwayFromLevel_apply_mem_range ρ τ hτ hw hconj e A hx
  have hPR' : ∀ x ∈ LinearMap.range (τ'.asAlgebraHom e'),
      R' x ∈ LinearMap.range (τ'.asAlgebraHom e') :=
    fun x hx ↦ hAj' ▸ heckeAlgebraAwayFromLevel_apply_mem_range ρ τ' hτ' hw hconj e' A hx
  refine ⟨A, hAj, hAj', hPR, hPR', ?_⟩
  have hR_eq : R.restrict hPR = heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e A :=
    LinearMap.ext fun x ↦ Subtype.ext (by simp [hAj])
  have hR'_eq : R'.restrict hPR' =
      heckeAlgebraAwayFromLevelOnResidueImage ρ τ' hτ' hw hconj e' A :=
    LinearMap.ext fun x ↦ Subtype.ext (by simp [hAj'])
  rw [hR_eq, hR'_eq]
  exact LinearMap.det_eq_of_charpoly_eq (AlgHom.charpoly_apply_eq_of_trace_eq _ _ htrace A)

end TranslateSeriesDet

end TauCeti
