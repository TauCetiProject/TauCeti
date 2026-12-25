/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Algebra.Subalgebra.Pi
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.RingTheory.Etale.Trace
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.IntegralClosure.Pi

/-!
# The tensor factor selected by a CM type

A CM type `Φ` on a finite étale rational algebra `E` selects a factor of `k ⊗[ℚ] E` whenever
the subfield `k ⊆ ℂ` contains its reflex field. The factor is the image of simultaneous
evaluation at the embeddings in `Φ` (`TauCeti.CMType.typeFactor`). The two evaluation
projections give the product decomposition `TauCeti.CMType.typeFactorProdEquiv`.
`TauCeti.CMType.trace_typeFactor` computes the trace on the selected factor as a coordinate sum.
`TauCeti.CMType.trace_typeFactor_tmul` gives the type trace formula on pure tensors, and
`TauCeti.CMType.finrank_typeFactor` shows that the selected factor has dimension `Nat.card Φ`.

For a finite CM type whose selected images lie in `k`, the selected factor is the full product
of copies of `k`, and its integral closure over `𝓞 k` is the product of rings of integers.

The construction uses `TauCeti.ratTensorProductAlgHomEquiv` to extend the embeddings,
`TauCeti.CMType.typeTrace_mem_reflexField` to descend the partial trace,
and `TauCeti.Algebra.Etale.exists_isIdempotentElem_algHom_apply_eq_indicator` to separate the two
sets of embeddings. The trace formula uses
`TauCeti.Algebra.Etale.algebraMap_trace_eq_finsum`. Over the reflex field, the selected factor
is the rational algebra in which the reflex order is defined. See Yuan and Zhang,
*On the averaged Colmez conjecture*, §2.2, p. 546.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] [Algebra ℚ E]

/-- Simultaneous evaluation of `k ⊗[ℚ] E` at the complex embeddings selected by `Φ`. -/
noncomputable def typeEvaluation (Φ : CMType E) (k : IntermediateField ℚ ℂ) :
    k ⊗[ℚ] E →ₐ[k] (Φ → ℂ) :=
  AlgHom.pi fun φ ↦ ratTensorProductAlgHomEquiv k E ℂ φ.val

/-- Compute a coordinate using the extended embedding. Keep arbitrary tensors in evaluation
form in simp, with `typeEvaluation_tmul` handling pure tensors. -/
theorem typeEvaluation_apply (Φ : CMType E) (k : IntermediateField ℚ ℂ)
    (x : k ⊗[ℚ] E) (φ : Φ) :
    Φ.typeEvaluation k x φ = ratTensorProductAlgHomEquiv k E ℂ φ.val x :=
  (rfl)

/-- The simp rule for evaluating a pure tensor at a selected embedding. -/
@[simp]
theorem typeEvaluation_tmul (Φ : CMType E) (k : IntermediateField ℚ ℂ)
    (r : k) (a : E) (φ : Φ) :
    Φ.typeEvaluation k (r ⊗ₜ a) φ = (r : ℂ) * (φ : E →+* ℂ) a := by
  simp only [typeEvaluation_apply, ratTensorProductAlgHomEquiv_tmul,
    IntermediateField.algebraMap_apply]

/-- The evaluation of `1 ⊗ a` is the simultaneous evaluation `(φ(a))_{φ ∈ Φ}` of `a`. -/
@[simp]
theorem typeEvaluation_one_tmul (Φ : CMType E) (k : IntermediateField ℚ ℂ) (a : E) :
    Φ.typeEvaluation k (1 ⊗ₜ a) = Φ.evaluation a := by
  funext φ
  simp

/-- The algebra selected by `Φ`, realized as the image of simultaneous evaluation. The map
onto it is `(Φ.typeEvaluation k).rangeRestrict`. -/
noncomputable abbrev typeFactor (Φ : CMType E) (k : IntermediateField ℚ ℂ) : Subalgebra k (Φ → ℂ) :=
  (Φ.typeEvaluation k).range

section Split

open scoped _root_.NumberField

variable {Φ : CMType E} {k : IntermediateField ℚ ℂ}

/-- For a finite CM type over a field containing the selected images, the selected factor
consists of all tuples with entries in that field. -/
theorem mem_typeFactor_iff_of_forall_mem [Finite Φ]
    (hk : ∀ φ : Φ, ∀ a : E, φ.val a ∈ k) {x : Φ → ℂ} :
    x ∈ Φ.typeFactor k ↔ ∀ φ, x φ ∈ k := by
  constructor
  · rw [AlgHom.mem_range]
    rintro ⟨t, rfl⟩ φ
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simpa only [map_add, Pi.add_apply] using k.add_mem h₁ h₂
    | tmul r a => rw [typeEvaluation_tmul]; exact k.mul_mem r.property (hk φ a)
  · intro hx
    let ι : (Φ → k) →ₐ[k] (Φ → ℂ) :=
      (Algebra.ofId k ℂ).compLeft Φ
    have htop : (Φ.typeFactor k).comap ι = ⊤ := by
      apply Subalgebra.eq_top_of_separatesPoints
      intro φ ψ h
      obtain ⟨a, ha⟩ := DFunLike.exists_ne (Subtype.coe_ne_coe.mpr h)
      refine ⟨fun χ => ⟨χ.val a, hk χ a⟩, ?_, fun e => ha (congrArg Subtype.val e)⟩
      rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.mem_range]
      refine ⟨1 ⊗ₜ a, (Φ.typeEvaluation_one_tmul k a).trans ?_⟩
      exact funext (Φ.evaluation_apply a)
    have hy : (fun φ => (⟨x φ, hx φ⟩ : k)) ∈ (Φ.typeFactor k).comap ι := by
      rw [htop]
      exact Algebra.mem_top
    -- The comap sends the tuple of subtypes back to its underlying complex tuple.
    exact (Subalgebra.mem_comap _ _ _).mp hy

/-- For a finite CM type over a field containing the selected images, the integral closure
of the selected factor over the scalar ring of integers is the product of rings of integers. -/
theorem mem_integralClosure_typeFactor_iff_of_forall_mem [Finite Φ]
    (hk : ∀ φ : Φ, ∀ a : E, φ.val a ∈ k) {x : Φ.typeFactor k} :
    x ∈ integralClosure (𝓞 k) (Φ.typeFactor k) ↔
      ∀ φ, ∃ r : 𝓞 k, algebraMap (𝓞 k) ℂ r = x.val φ := by
  rw [mem_integralClosure_iff, ← isIntegral_algHom_iff
    ((Φ.typeFactor k).val.restrictScalars (𝓞 k)) Subtype.val_injective,
    AlgHom.restrictScalars_apply, Subalgebra.val_apply]
  -- The product algebra instance on functions reduces to the dependent Pi instance.
  refine (isIntegral_pi_iff (B := fun _ : Φ => ℂ) (R := 𝓞 k) (x := x.val)).trans ?_
  constructor
  · intro h φ
    have hm := (mem_typeFactor_iff_of_forall_mem hk).mp x.property φ
    exact (IsIntegralClosure.mem_range_algebraMap (𝓞 k) (B := k)
      (isIntegral_trans (R := ℤ) _ (h φ))).mp ⟨⟨_, hm⟩, rfl⟩
  · intro h φ
    obtain ⟨r, hr⟩ := h φ
    simpa only [hr] using
      (isIntegral_algebraMap (R := 𝓞 k) (A := ℂ) (x := r))

end Split

section FiniteEmbeddings

variable [Finite (E →+* ℂ)]

/-- The partial trace on the base-changed algebra takes values in every field containing the
reflex field. Here the embeddings of the tensor product are indexed by the embeddings of
`E` via the tensor product universal property. -/
theorem finsum_ratTensorProductAlgHomEquiv_image_mem_range (Φ : CMType E)
    {k : IntermediateField ℚ ℂ} (hk : Φ.reflexField ≤ k) (x : k ⊗[ℚ] E) :
    ∑ᶠ ψ ∈ ratTensorProductAlgHomEquiv k E ℂ '' (Φ : Set (E →+* ℂ)), ψ x
      ∈ Set.range (algebraMap k ℂ) := by
  rw [finsum_mem_image (ratTensorProductAlgHomEquiv k E ℂ).injective.injOn]
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    refine ⟨r * ⟨Φ.typeTrace a, hk (Φ.typeTrace_mem_reflexField a)⟩, ?_⟩
    simp only [ratTensorProductAlgHomEquiv_tmul, map_mul, typeTrace_apply,
      IntermediateField.algebraMap_apply]
    exact mul_finsum_mem' _ _ (Set.toFinite _)
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    refine ⟨r + s, ?_⟩
    simp only [map_add, hr, hs, finsum_mem_add_distrib (Set.toFinite _)]

end FiniteEmbeddings

/-- The pair of range projections selected by a CM type and its complement. -/
noncomputable def typeFactorProd (Φ : CMType E) (k : IntermediateField ℚ ℂ) :
    k ⊗[ℚ] E →ₐ[k] Φ.typeFactor k × (star Φ).typeFactor k :=
  (Φ.typeEvaluation k).rangeRestrict.prod ((star Φ).typeEvaluation k).rangeRestrict

/-- Compute the joint projection using the canonical range projections. -/
@[simp]
theorem typeFactorProd_apply (Φ : CMType E) (k : IntermediateField ℚ ℂ) (x : k ⊗[ℚ] E) :
    Φ.typeFactorProd k x =
      ((Φ.typeEvaluation k).rangeRestrict x, ((star Φ).typeEvaluation k).rangeRestrict x) :=
  (rfl)

/-- The two types exhaust the complex embeddings. Their evaluation projections jointly
separate points of a reduced tensor algebra of finite type. -/
theorem typeFactorProd_injective (Φ : CMType E) (k : IntermediateField ℚ ℂ)
    [Algebra.FiniteType k (k ⊗[ℚ] E)] [IsReduced (k ⊗[ℚ] E)] :
    Function.Injective (Φ.typeFactorProd k) := by
  classical
  intro x y h
  refine eq_of_forall_algHom_apply_eq (k := k) (K := ℂ) fun ψ ↦ ?_
  obtain ⟨φ, rfl⟩ := (ratTensorProductAlgHomEquiv k E ℂ).surjective ψ
  by_cases hφ : φ ∈ Φ
  · have hxy : Φ.typeEvaluation k x ⟨φ, hφ⟩ = Φ.typeEvaluation k y ⟨φ, hφ⟩ :=
      congrArg (fun p : Φ.typeFactor k × (star Φ).typeFactor k ↦ p.1.val ⟨φ, hφ⟩) h
    simpa only [typeEvaluation_apply] using hxy
  · have hφ' : φ ∈ star Φ := mem_star.mpr hφ
    have hxy : (star Φ).typeEvaluation k x ⟨φ, hφ'⟩ = (star Φ).typeEvaluation k y ⟨φ, hφ'⟩ :=
      congrArg (fun p : Φ.typeFactor k × (star Φ).typeFactor k ↦ p.2.val ⟨φ, hφ'⟩) h
    simpa only [typeEvaluation_apply] using hxy

section Finite

variable [Module.Finite ℚ E]

/-- The evaluation image of a finite rational algebra is finite étale over `k`. -/
instance etale_typeFactor (Φ : CMType E) (k : IntermediateField ℚ ℂ) :
    Algebra.Etale k (Φ.typeFactor k) := by
  refine algebraEtale_iff_finite_and_isReduced.mpr ⟨?_, ?_⟩
  · infer_instance
  · exact isReduced_of_injective (Φ.typeFactor k).val Subtype.val_injective

/-- Over a field containing the reflex field, the relative trace of an element of the selected
factor is the sum of its selected coordinates. See Yuan and Zhang, §2.2, p. 546. -/
theorem trace_typeFactor (Φ : CMType E) {k : IntermediateField ℚ ℂ}
    (hk : Φ.reflexField ≤ k) (y : Φ.typeFactor k) :
    (Algebra.trace k (Φ.typeFactor k) y : ℂ) = ∑ᶠ φ : Φ, y.val φ := by
  classical
  let eval (φ : Φ) : Φ.typeFactor k →ₐ[k] ℂ :=
    (Pi.evalAlgHom k (fun _ : Φ ↦ ℂ) φ).comp (Φ.typeFactor k).val
  have hcoord (φ : Φ) (z : Φ.typeFactor k) : eval φ z = z.val φ := calc
    eval φ z = Pi.evalAlgHom k (fun _ : Φ ↦ ℂ) φ ((Φ.typeFactor k).val z) :=
      AlgHom.comp_apply _ _ _
    _ = z.val φ := by rw [Pi.evalAlgHom_apply, Subalgebra.val_apply]
  have hproj (φ : Φ) (x : k ⊗[ℚ] E) :
      eval φ ((Φ.typeEvaluation k).rangeRestrict x) =
        ratTensorProductAlgHomEquiv k E ℂ φ.val x := by
    simp only [hcoord, AlgHom.coe_codRestrict, typeEvaluation_apply]
  have hinj : Function.Injective eval := by
    intro φ ψ h
    apply Subtype.ext
    apply (ratTensorProductAlgHomEquiv k E ℂ).injective
    exact AlgHom.ext fun x ↦ by rw [← hproj, ← hproj, h]
  have hpartial (z : Φ.typeFactor k) :
      ∑ᶠ ψ ∈ Set.range eval, ψ z ∈ Set.range (algebraMap k ℂ) := by
    obtain ⟨x, rfl⟩ := (Φ.typeEvaluation k).rangeRestrict_surjective z
    rw [finsum_mem_range hinj]
    simp_rw [hproj]
    have h := Φ.finsum_ratTensorProductAlgHomEquiv_image_mem_range hk x
    rw [finsum_mem_image (ratTensorProductAlgHomEquiv k E ℂ).injective.injOn,
      ← finsum_set_coe_eq_finsum_mem] at h
    simpa only [← SetLike.coe_sort_coe] using h
  -- The idempotent for the selected coordinates is one in every coordinate, hence is one.
  obtain ⟨c, -, hc⟩ := Algebra.Etale.exists_isIdempotentElem_algHom_apply_eq_indicator
    (Set.range eval) hpartial
  have hc₁ : c = 1 := Subtype.ext (funext fun φ ↦ by
    rw [← hcoord, hc, Set.indicator_of_mem (Set.mem_range_self φ)]
    rfl)
  have hsurj : Function.Surjective eval := by
    intro ψ
    by_contra hψ
    have h := hc ψ
    rw [hc₁, map_one, Set.indicator_of_notMem hψ] at h
    exact one_ne_zero h
  rw [← IntermediateField.algebraMap_apply, Algebra.Etale.algebraMap_trace_eq_finsum ℂ,
    ← finsum_comp eval ⟨hinj, hsurj⟩]
  simp only [hcoord]

/-- The relative trace of a projected pure tensor is its scalar times the type trace.
See Yuan and Zhang, §2.2, p. 546. -/
@[simp]
theorem trace_typeFactor_tmul (Φ : CMType E) {k : IntermediateField ℚ ℂ}
    (hk : Φ.reflexField ≤ k) (r : k) (a : E) :
    (Algebra.trace k (Φ.typeFactor k) ((Φ.typeEvaluation k).rangeRestrict (r ⊗ₜ a)) : ℂ) =
      (r : ℂ) * Φ.typeTrace a := by
  rw [trace_typeFactor Φ hk, typeTrace_apply,
    ← finsum_set_coe_eq_finsum_mem, mul_finsum]
  simp only [AlgHom.coe_codRestrict, typeEvaluation_tmul]
  simp only [← SetLike.coe_sort_coe]

-- Instance search for the `k`-module structure of the selected factor times out; it is the
-- algebra one.
attribute [local instance 2000] Algebra.toModule in
/-- Over a field containing the reflex field, the selected factor has dimension the number of
selected embeddings: the trace of `1` is the sum of its `Nat.card Φ` coordinates. -/
theorem finrank_typeFactor (Φ : CMType E) {k : IntermediateField ℚ ℂ}
    (hk : Φ.reflexField ≤ k) : Module.finrank k (Φ.typeFactor k) = Nat.card Φ := by
  have h := Φ.trace_typeFactor hk 1
  rw [← map_one (algebraMap k (Φ.typeFactor k)), Algebra.trace_algebraMap] at h
  simp only [nsmul_eq_mul, mul_one, SubringClass.coe_natCast, map_one, OneMemClass.coe_one,
    Pi.one_apply] at h
  rcases finite_or_infinite Φ with _ | _
  · cases nonempty_fintype Φ
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one] at h
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast h
  · rw [finsum_of_infinite_support (by simpa using Set.infinite_univ (α := Φ))] at h
    rw [Nat.card_eq_zero_of_infinite]
    exact_mod_cast h

variable [IsReduced E]

/-- The two evaluation projections together are bijective over any field containing the
reflex field. -/
theorem typeFactorProd_bijective (Φ : CMType E)
    {k : IntermediateField ℚ ℂ} (hk : Φ.reflexField ≤ k) :
    Function.Bijective (Φ.typeFactorProd k) := by
  classical
  have : Algebra.Etale ℚ E :=
    algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, inferInstance⟩
  have : IsReduced (k ⊗[ℚ] E) := Algebra.FormallyUnramified.isReduced_of_field k (k ⊗[ℚ] E)
  refine ⟨Φ.typeFactorProd_injective k, ?_⟩
  rintro ⟨u, v⟩
  obtain ⟨x, rfl⟩ := (Φ.typeEvaluation k).rangeRestrict_surjective u
  obtain ⟨y, rfl⟩ := ((star Φ).typeEvaluation k).rangeRestrict_surjective v
  -- The descended idempotent is one on the selected embeddings and zero on the others.
  obtain ⟨c, -, hc⟩ := TauCeti.Algebra.Etale.exists_isIdempotentElem_algHom_apply_eq_indicator
    (K := k) (A := k ⊗[ℚ] E) (Ω := ℂ)
    (ratTensorProductAlgHomEquiv k E ℂ '' (Φ : Set (E →+* ℂ)))
    (Φ.finsum_ratTensorProductAlgHomEquiv_image_mem_range hk)
  have hmem (φ : E →+* ℂ) :
      ratTensorProductAlgHomEquiv k E ℂ φ ∈ ratTensorProductAlgHomEquiv k E ℂ '' (Φ : Set _) ↔
        φ ∈ Φ :=
    Set.ext_iff.mp (Set.preimage_image_eq _ (ratTensorProductAlgHomEquiv k E ℂ).injective) φ
  have h₁ : Φ.typeEvaluation k c = 1 := funext fun φ ↦ by
    rw [typeEvaluation_apply, hc (ratTensorProductAlgHomEquiv k E ℂ φ.val)]
    exact Set.indicator_of_mem ((hmem _).mpr φ.property) _
  have h₀ : (star Φ).typeEvaluation k c = 0 := funext fun φ ↦ by
    rw [typeEvaluation_apply, hc (ratTensorProductAlgHomEquiv k E ℂ φ.val)]
    exact Set.indicator_of_notMem (fun h ↦ mem_star.mp φ.property ((hmem _).mp h)) _
  refine ⟨c * x + (1 - c) * y, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · simp [h₁]
  · simp [h₀]

-- Instance search for the `k`-action on the product times out; it is the algebra action.
attribute [local instance 2000] Algebra.toSMul in
/-- The decomposition of the tensor product into the factors selected by `Φ` and its
complementary CM type. -/
noncomputable def typeFactorProdEquiv (Φ : CMType E)
    {k : IntermediateField ℚ ℂ} (hk : Φ.reflexField ≤ k) :
    k ⊗[ℚ] E ≃ₐ[k] Φ.typeFactor k × (star Φ).typeFactor k :=
  AlgEquiv.ofBijective (Φ.typeFactorProd k) (Φ.typeFactorProd_bijective hk)

/-- Compute the two components of the splitting using the canonical range projections. -/
@[simp]
theorem typeFactorProdEquiv_apply (Φ : CMType E)
    {k : IntermediateField ℚ ℂ} (hk : Φ.reflexField ≤ k) (x : k ⊗[ℚ] E) :
    Φ.typeFactorProdEquiv hk x =
      ((Φ.typeEvaluation k).rangeRestrict x, ((star Φ).typeEvaluation k).rangeRestrict x) :=
  typeFactorProd_apply Φ k x

end Finite

end TauCeti.CMType
