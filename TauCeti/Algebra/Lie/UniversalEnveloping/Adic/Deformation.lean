/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Banach
public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Lift
public import TauCeti.Algebra.Lie.Subalgebra.SMulTop

import TauCeti.Data.Finsupp.Multiset
import TauCeti.Order.Filter.Cofinite.Basic
import TauCeti.LinearAlgebra.FreeModule.LinearOrder

/-!
# Deformations of completed enveloping algebras

Let `K` be a complete nonarchimedean field with ring of integers `R`, let `ϖ ∈ R` with
`0 < ‖ϖ‖ < 1`, and write `Û(L)_K = K ⊗[R] Û(L)` for the `K`-Banach algebra of a Lie algebra `L`
that is free over `R` (`TauCeti.envelopingAdicBaseChangeNormedRing`). For a complete discrete
valuation ring `R` with uniformiser `π = ϖ`, the algebras `Û(πⁿ L)_K` are the deformations
`Û(L)_{n,K}` of Ardakov and Wadsley, and the inclusions of Lie lattices
`πⁿ⁺¹ L ⊆ πⁿ L ⊆ L` induce the dense inclusions `Û(L)_{n+1,K} ⊂ Û(L)_{n,K} ⊂ Û(L)_K`. This file
proves these properties of the transition maps.

The computations work for any Lie algebra map `f : L' → L` that rescales a basis: there are ordered
bases `b'` of `L'` and `b` of `L` and scalars `a i` with `f (b' i) = a i • b i`. Then:

* `f` multiplies the PBW coefficient of the monomial `u^α` by `∏ i, a i ^ α i`, in `U(L)`
  (`Module.Basis.pbwBasis_repr_map_of_apply_eq_smul`), in `Û(L)`
  (`Module.Basis.envelopingAdicCoeff_envelopingAdicMap_of_apply_eq_smul`) and in `Û(L)_K`
  (`Module.Basis.envelopingAdicBaseChangeCoeff_lTensor_envelopingAdicMap_of_apply_eq_smul`);
* if every `a i` is nonzero, the induced map `Û(L')_K → Û(L)_K` is injective with dense range
  (`Module.Basis.lTensor_envelopingAdicMap_injective_of_apply_eq_smul`,
  `Module.Basis.denseRange_lTensor_envelopingAdicMap_of_apply_eq_smul`);
* if some `‖a i‖ < 1`, it is not surjective
  (`Module.Basis.not_surjective_lTensor_envelopingAdicMap_of_apply_eq_smul`).

For every Lie algebra map, the induced map does not increase the norms
(`LieHom.norm_lTensor_envelopingAdicMap_le`).

For the rescaled Lie subalgebras `a • L` (`LieSubalgebra.smulTop`) of a free `L` and nonzero `a`
and `c`, this gives that `Û(a • L)_K → Û(L)_K` and `Û((a * c) • L)_K → Û(c • L)_K` are injective
with dense range, and that the first is not surjective when `‖a‖ < 1` and `L ≠ 0`: so `Û(L)_K`
depends on the lattice `L` and not only on `K ⊗[R] L`.

## Main results

* `LieSubalgebra.lTensor_envelopingAdicMap_incl_smulTop_injective`,
  `LieSubalgebra.denseRange_lTensor_envelopingAdicMap_incl_smulTop`: `Û(a • L)_K` is a dense
  subalgebra of `Û(L)_K`.
* `LieSubalgebra.lTensor_envelopingAdicMap_inclusion_smulTop_mul_injective`,
  `LieSubalgebra.denseRange_lTensor_envelopingAdicMap_inclusion_smulTop_mul`: `Û((a * c) • L)_K`
  is a dense subalgebra of `Û(c • L)_K`.
* `LieSubalgebra.not_surjective_lTensor_envelopingAdicMap_incl_smulTop`: `Û(a • L)_K` is a proper
  subalgebra of `Û(L)_K` when `‖a‖ < 1` and `L ≠ 0`.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.5 and §3.7.
-/

public section

open Filter TensorProduct
open scoped Topology

noncomputable section

namespace Module.Basis

open TauCeti.UniversalEnvelopingAlgebra

variable {R : Type*} [CommRing R] {L L' : Type*} [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L'] {ι : Type*} [LinearOrder ι] (b : Basis ι R L) (b' : Basis ι R L')
  {f : L' →ₗ⁅R⁆ L} {a : ι → R}

omit [LinearOrder ι] in
/-- A PBW monomial in a rescaled family is the product of the scalars times the PBW monomial. -/
private theorem pbwMonomial_smul (word : List ι) :
    pbwMonomial R L (fun i => a i • b i) word = (word.map a).prod • pbwMonomial R L b word := by
  induction word with
  | nil => simp
  | cons i word ih =>
    rw [pbwMonomial_cons, pbwMonomial_cons, ih, map_smul, List.map_cons,
      List.prod_cons, smul_mul_smul_comm]

/-- **PBW monomials under a Lie map rescaling a basis.** If `f` sends the basis vector `b' i` to
`a i • b i`, it sends the PBW monomial `b'^α` to `(∏ i, a i ^ α i) • b^α`. -/
theorem map_pbwBasis_of_apply_eq_smul (h : ∀ i, f (b' i) = a i • b i) (α : ι →₀ ℕ) :
    map R f (b'.pbwBasis α) = (α.prod fun i k => a i ^ k) • b.pbwBasis α := by
  rw [pbwBasis_apply, map_pbwMonomial, pbwBasis_apply]
  simp only [h]
  rw [pbwMonomial_smul, ← Finsupp.prod_map_toMultiset, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.sort_eq]

/-- **PBW coordinates under a Lie map rescaling a basis.** If `f` sends `b' i` to `a i • b i`, the
`α`-th PBW coordinate of `f u` is `∏ i, a i ^ α i` times the `α`-th PBW coordinate of `u`. -/
theorem pbwBasis_repr_map_of_apply_eq_smul (h : ∀ i, f (b' i) = a i • b i)
    (u : UniversalEnvelopingAlgebra R L') (α : ι →₀ ℕ) :
    b.pbwBasis.repr (map R f u) α = (α.prod fun i k => a i ^ k) * b'.pbwBasis.repr u α := by
  have key : (b.pbwBasis.coord α).comp (map R f).toLinearMap =
      (α.prod fun i k => a i ^ k) • b'.pbwBasis.coord α := b'.pbwBasis.ext fun β => by
    obtain rfl | hβ := eq_or_ne β α <;>
      simp [map_pbwBasis_of_apply_eq_smul b b' h, *]
  simpa using LinearMap.congr_fun key u

variable (I : Ideal R) [IsAdicComplete I R]

/-- **PBW coefficients in `Û(L)` under a Lie map rescaling a basis.** If `f` sends `b' i` to
`a i • b i`, the `α`-th PBW coefficient of the image of `x ∈ Û(L')` in `Û(L)` is `∏ i, a i ^ α i`
times the `α`-th PBW coefficient of `x`. -/
theorem envelopingAdicCoeff_envelopingAdicMap_of_apply_eq_smul (h : ∀ i, f (b' i) = a i • b i)
    (x : I.envelopingAdicCompletion L') (α : ι →₀ ℕ) :
    b.envelopingAdicCoeff I α (I.envelopingAdicMap f x) =
      (α.prod fun i k => a i ^ k) * b'.envelopingAdicCoeff I α x := by
  refine congrFun (IsHausdorff.StrictMono.funext' I (strictMono_id.add_const 1)
    (f := fun x => b.envelopingAdicCoeff I α (I.envelopingAdicMap f x))
    (g := fun x => (α.prod fun i k => a i ^ k) * b'.envelopingAdicCoeff I α x)
    fun k x => ?_) x
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.extendedIdealCompletionProjection I k x)
  simp only [id, map_mul, mk_envelopingAdicCoeff,
    Ideal.extendedIdealCompletionProjection_envelopingAdicMap, ← hu, Ideal.quotient_map_mkₐ,
    Ideal.Quotient.mkₐ_eq_mk, adicQuotientPBWEquiv_mk, pbwBasis_repr_map_of_apply_eq_smul b b' h]

variable (K : Type*) [CommRing K] [Algebra R K]

/-- **PBW coefficients in `Û(L)_K` under a Lie map rescaling a basis.** If `f` sends `b' i` to
`a i • b i`, the `α`-th PBW coefficient of the image of `y ∈ K ⊗[R] Û(L')` in `K ⊗[R] Û(L)` is
`∏ i, a i ^ α i` times the `α`-th PBW coefficient of `y`. -/
theorem envelopingAdicBaseChangeCoeff_lTensor_envelopingAdicMap_of_apply_eq_smul
    (h : ∀ i, f (b' i) = a i • b i) (y : K ⊗[R] I.envelopingAdicCompletion L') (α : ι →₀ ℕ) :
    b.envelopingAdicBaseChangeCoeff I K α
        (Algebra.TensorProduct.lTensor (S := K) K (I.envelopingAdicMap f) y) =
      algebraMap R K (α.prod fun i k => a i ^ k) * b'.envelopingAdicBaseChangeCoeff I K α y := by
  induction y using TensorProduct.inductionOn with
  | tmul k x =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id,
      envelopingAdicBaseChangeCoeff_tmul,
      envelopingAdicCoeff_envelopingAdicMap_of_apply_eq_smul b b' I h, map_mul]
    ring
  | add y z hy hz => simp only [map_add, hy, hz, mul_add]

end Module.Basis

/-! ### Over the ring of integers of a nonarchimedean field -/

/-- The scalar `∏ i, a i ^ α i` is nonzero in a field `K` containing `R` when every `a i` is
nonzero. -/
private theorem algebraMap_prod_pow_ne_zero {R K ι : Type*} [CommRing R] [Field K] [Algebra R K]
    (hR : Function.Injective (algebraMap R K)) {a : ι → R} (ha : ∀ i, a i ≠ 0) (α : ι →₀ ℕ) :
    algebraMap R K (α.prod fun i k => a i ^ k) ≠ 0 := by
  rw [map_finsuppProd]
  exact Finsupp.prod_ne_zero_iff.2 fun i _ => by
    rw [map_pow]
    exact pow_ne_zero _ ((map_ne_zero_iff _ hR).2 (ha i))

namespace Module.Basis

variable {R : Type*} [CommRing R] {L L' : Type*} [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L'] {ι : Type*} [LinearOrder ι] (b : Basis ι R L) (b' : Basis ι R L')
  {f : L' →ₗ⁅R⁆ L} {a : ι → R}
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra R K]
  (hR : (NormedField.valuation (K := K)).Integers R) {ϖ : R} (hϖ : ϖ ≠ 0)
  (hϖ₁ : ‖algebraMap R K ϖ‖ < 1)

/-- The map `Û(L')_K → Û(L)_K` induced by a Lie algebra map `f : L' → L`. -/
local notation "Φ" f => Algebra.TensorProduct.lTensor (S := K) K
  (Ideal.envelopingAdicMap (Ideal.span (singleton ϖ)) f)

section Integral

variable [IsAdicComplete (Ideal.span {ϖ}) R]

include hR hϖ hϖ₁

/-- **A Lie map rescaling a basis by nonzero scalars induces an injection `Û(L')_K → Û(L)_K`.** -/
theorem lTensor_envelopingAdicMap_injective_of_apply_eq_smul (h : ∀ i, f (b' i) = a i • b i)
    (ha : ∀ i, a i ≠ 0) : Function.Injective (Φ f) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy =>
    b'.envelopingAdicBaseChangeCompletion_ext_elem_of_integers hR hϖ hϖ₁ fun α => ?_
  rw [map_zero]
  have hα := b.envelopingAdicBaseChangeCoeff_lTensor_envelopingAdicMap_of_apply_eq_smul b' _ K h y α
  rw [hy, map_zero, eq_comm, mul_eq_zero] at hα
  exact hα.resolve_left (algebraMap_prod_pow_ne_zero hR.hom_inj ha α)

/-- **A Lie map contracting a basis direction is not onto after completion.** If `f` sends `b' i`
to `a i • b i` and `‖a i‖ < 1` for some `i`, then `Û(L')_K → Û(L)_K` is not surjective. For
`a i ≠ 0`, the convergent series `∑ k, a i ^ k • (b i) ^ k` of `Û(L)_K` is not in the image, since
it would be the image of the divergent series `∑ k, (b' i) ^ k`; for `a i = 0`, `b i` is not. -/
theorem not_surjective_lTensor_envelopingAdicMap_of_apply_eq_smul
    (h : ∀ i, f (b' i) = a i • b i) {i : ι} (hai : ‖algebraMap R K (a i)‖ < 1) :
    ¬ Function.Surjective (Φ f) := by
  intro hs
  have hc : ∀ (y : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L') (k : ℕ),
      b.envelopingAdicBaseChangeCoeff _ K (Finsupp.single i k) ((Φ f) y) =
        algebraMap R K (a i) ^ k * b'.envelopingAdicBaseChangeCoeff _ K (Finsupp.single i k) y :=
    fun y k => by
      rw [b.envelopingAdicBaseChangeCoeff_lTensor_envelopingAdicMap_of_apply_eq_smul b' _ K h,
        Finsupp.prod_single_index (h := fun i k => a i ^ k) (pow_zero _), map_pow]
  obtain hai₀ | hai₀ := eq_or_ne (a i) 0
  · -- The image of every element has vanishing coefficient at `b i`, unlike `b i` itself.
    obtain ⟨y, hy⟩ := hs ((1 : K) ⊗ₜ (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L
      (b.pbwBasis (Finsupp.single i 1)))
    have := hc y 1
    simp only [hy, hai₀, map_zero, pow_one, zero_mul, envelopingAdicBaseChangeCoeff_tmul,
      TauCeti.AlgFiltration.toCompletionₐ_apply, envelopingAdicCoeff_toCompletion,
      Basis.repr_self, Finsupp.single_eq_same, map_one, one_mul] at this
    exact one_ne_zero this
  · -- The series `∑ k, a i ^ k • (b i) ^ k` would be the image of `∑ k, (b' i) ^ k`.
    obtain ⟨y, hy⟩ := b.exists_envelopingAdicBaseChangeCoeff_eq_of_tendsto hR hϖ hϖ₁
      (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hai).mono_left
        Nat.cofinite_eq_atTop.le).extend_cofinite (Finsupp.single i) (pure_le_nhds 0))
    obtain ⟨z, rfl⟩ := hs y
    have h1 : ∀ k, b'.envelopingAdicBaseChangeCoeff _ K (Finsupp.single i k) z = 1 := fun k => by
      have := hy (Finsupp.single i k)
      rw [hc, (Finsupp.single_injective i).extend_apply] at this
      exact (mul_eq_left₀ (pow_ne_zero _ ((map_ne_zero_iff _ hR.hom_inj).2 hai₀))).1 this
    have h0 := ((b'.tendsto_envelopingAdicBaseChangeCoeff hR hϖ hϖ₁ z).comp
      ((Finsupp.single_injective i).tendsto_cofinite)).congr' (Eventually.of_forall
        fun k => h1 k)
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

end Integral

variable [CompleteSpace K] [Module.Free R L]

include hR hϖ hϖ₁ in
/-- **A Lie map rescaling a basis by nonzero scalars induces a map `Û(L')_K → Û(L)_K` with dense
range**, for the norm on `Û(L)_K` whose unit ball is `Û(L)`. -/
theorem denseRange_lTensor_envelopingAdicMap_of_apply_eq_smul (h : ∀ i, f (b' i) = a i • b i)
    (ha : ∀ i, a i ≠ 0) :
    letI := TauCeti.envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    DenseRange (Φ f) := by
  let := TauCeti.envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  set e : (ι →₀ ℕ) → K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L := fun α =>
    (1 : K) ⊗ₜ[R] (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L (b.pbwBasis α)
  have he : ∀ α, (Φ f) ((1 : K) ⊗ₜ[R] (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L'
      (b'.pbwBasis α)) = algebraMap R K (α.prod fun i k => a i ^ k) • e α := fun α => by
    have hmap : (Ideal.span {ϖ}).envelopingAdicMap f
        ((Ideal.span {ϖ}).envelopingAdicToCompletionₐ L' (b'.pbwBasis α)) =
        (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L
          (TauCeti.UniversalEnvelopingAlgebra.map R f (b'.pbwBasis α)) := by
      simp
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hmap,
      map_pbwBasis_of_apply_eq_smul b b' h, map_smul, tmul_smul, algebraMap_smul]
  have hspan : Submodule.span K (Set.range e) ≤ LinearMap.range (Φ f).toLinearMap :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun α =>
      ⟨(algebraMap R K (α.prod fun i k => a i ^ k))⁻¹ • (1 : K) ⊗ₜ[R]
        (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L' (b'.pbwBasis α), by
        rw [AlgHom.toLinearMap_apply, map_smul, he, smul_smul,
          inv_mul_cancel₀ (algebraMap_prod_pow_ne_zero hR.hom_inj ha α), one_smul]⟩
  refine (b.isOrthonormalBasis_envelopingAdicBaseChange L hR hϖ hϖ₁).dense_span.mono
    fun y hy => ?_
  obtain ⟨z, rfl⟩ := hspan hy
  exact ⟨z, rfl⟩

end Module.Basis

namespace LieHom

variable {R : Type*} [CommRing R] {L L' : Type*} [LieRing L] [LieAlgebra R L] [Module.Free R L]
  [LieRing L'] [LieAlgebra R L'] [Module.Free R L'] {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [Algebra R K]

/-- **Induced maps of completed enveloping algebras are contractive.** For every Lie algebra map
`f : L' → L`, the induced map `Û(L')_K → Û(L)_K` does not increase the norms whose unit balls are
`Û(L')` and `Û(L)`. -/
theorem norm_lTensor_envelopingAdicMap_le (f : L' →ₗ⁅R⁆ L)
    (hR : (NormedField.valuation (K := K)).Integers R) {ϖ : R} (hϖ : ϖ ≠ 0)
    (hϖ₁ : ‖algebraMap R K ϖ‖ < 1) (y : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L') :
    letI := TauCeti.envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    letI := TauCeti.envelopingAdicBaseChangeNormedRing L' hR hϖ hϖ₁
    ‖Algebra.TensorProduct.lTensor (S := K) K ((Ideal.span {ϖ}).envelopingAdicMap f) y‖ ≤
      ‖y‖ := by
  let := TauCeti.envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  let := TauCeti.envelopingAdicBaseChangeNormedRing L' hR hϖ hϖ₁
  let := TauCeti.envelopingAdicBaseChangeNormedAlgebra L' hR hϖ hϖ₁
  have hball : (Set.range fun x : (Ideal.span {ϖ}).envelopingAdicCompletion L' =>
      (1 : K) ⊗ₜ[R] x) = Metric.closedBall 0 1 := by
    ext y
    simp [TauCeti.envelopingAdicBaseChangeNormedRing_norm_le_one_iff L' hR hϖ hϖ₁]
  rw [TauCeti.envelopingAdicBaseChangeNormedRing_norm,
    TauCeti.envelopingAdicBaseChangeNormedRing_norm]
  refine TauCeti.latticeGauge_map_le
    (Algebra.TensorProduct.lTensor (S := K) K ((Ideal.span {ϖ}).envelopingAdicMap f)).toLinearMap
    ?_ ?_ y
  · rw [hball]
    exact absorbent_nhds_zero (Metric.closedBall_mem_nhds 0 one_pos)
  · rintro _ ⟨x, rfl⟩
    exact ⟨(Ideal.span {ϖ}).envelopingAdicMap f x, by simp⟩

end LieHom

/-! ### The deformations `Û(a • L)_K` -/

namespace LieSubalgebra

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L] [Module.Free R L]
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra R K]
  (hR : (NormedField.valuation (K := K)).Integers R) {ϖ : R} (hϖ : ϖ ≠ 0)
  (hϖ₁ : ‖algebraMap R K ϖ‖ < 1) {a c : R}

/-- The map `Û(L')_K → Û(L)_K` induced by a Lie algebra map `f : L' → L`. -/
local notation "Φ" f => Algebra.TensorProduct.lTensor (S := K) K
  (Ideal.envelopingAdicMap (Ideal.span (singleton ϖ)) f)

include hR in
/-- Over the integers of a field, a nonzero scalar is regular on a free module. -/
private theorem isSMulRegular_of_ne_zero (ha : a ≠ 0) : IsSMulRegular L a :=
  have : IsDomain R := hR.hom_inj.isDomain (algebraMap R K)
  smul_right_injective L ha

section Integral

variable [IsAdicComplete (Ideal.span {ϖ}) R]

include hR hϖ hϖ₁

/-- **`Û(a • L)_K` embeds in `Û(L)_K`** for every nonzero scalar `a`. -/
theorem lTensor_envelopingAdicMap_incl_smulTop_injective (ha : a ≠ 0) :
    Function.Injective (Φ (smulTop R L a).incl) := by
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  exact b.lTensor_envelopingAdicMap_injective_of_apply_eq_smul
    (b.smulTop (isSMulRegular_of_ne_zero hR ha)) hR hϖ hϖ₁ (b.coe_smulTop_apply _) fun _ => ha

/-- **`Û((a * c) • L)_K` embeds in `Û(c • L)_K`** for all nonzero scalars `a` and `c`. -/
theorem lTensor_envelopingAdicMap_inclusion_smulTop_mul_injective (ha : a ≠ 0) (hc : c ≠ 0) :
    Function.Injective (Φ (inclusion (smulTop_mul_le (L := L) a c))) := by
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  have hac := (isSMulRegular_of_ne_zero (L := L) hR ha).mul (isSMulRegular_of_ne_zero hR hc)
  exact (b.smulTop hac.of_mul).lTensor_envelopingAdicMap_injective_of_apply_eq_smul
    (b.smulTop hac) hR hϖ hϖ₁ (b.inclusion_smulTop_mul_smulTop hac) fun _ => ha

/-- **`Û(a • L)_K` is a proper subalgebra of `Û(L)_K`** for a nonzero scalar `a` with `‖a‖ < 1`
and a nonzero Lie algebra `L`: the induced map `Û(a • L)_K → Û(L)_K` is not surjective. -/
theorem not_surjective_lTensor_envelopingAdicMap_incl_smulTop [Nontrivial L] (ha : a ≠ 0)
    (ha₁ : ‖algebraMap R K a‖ < 1) : ¬ Function.Surjective (Φ (smulTop R L a).incl) := by
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  obtain ⟨i⟩ := b.index_nonempty
  exact b.not_surjective_lTensor_envelopingAdicMap_of_apply_eq_smul
    (b.smulTop (isSMulRegular_of_ne_zero hR ha)) hR hϖ hϖ₁ (a := fun _ => a) (b.coe_smulTop_apply _)
    (i := i) ha₁

end Integral

variable [CompleteSpace K]

include hR hϖ hϖ₁

/-- **`Û(a • L)_K` is dense in `Û(L)_K`** for every nonzero scalar `a`, for the norm on `Û(L)_K`
whose unit ball is `Û(L)`. -/
theorem denseRange_lTensor_envelopingAdicMap_incl_smulTop (ha : a ≠ 0) :
    letI := TauCeti.envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    DenseRange (Φ (smulTop R L a).incl) := by
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  exact b.denseRange_lTensor_envelopingAdicMap_of_apply_eq_smul
    (b.smulTop (isSMulRegular_of_ne_zero hR ha)) hR hϖ hϖ₁ (b.coe_smulTop_apply _) fun _ => ha

/-- **`Û((a * c) • L)_K` is dense in `Û(c • L)_K`** for all nonzero scalars `a` and `c`, for the
norm on `Û(c • L)_K` whose unit ball is `Û(c • L)`. -/
theorem denseRange_lTensor_envelopingAdicMap_inclusion_smulTop_mul [Module.Free R (smulTop R L c)]
    (ha : a ≠ 0) (hc : c ≠ 0) :
    letI := TauCeti.envelopingAdicBaseChangeNormedRing (smulTop R L c) hR hϖ hϖ₁
    DenseRange (Φ (inclusion (smulTop_mul_le (L := L) a c))) := by
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  have hac := (isSMulRegular_of_ne_zero (L := L) hR ha).mul (isSMulRegular_of_ne_zero hR hc)
  exact (b.smulTop hac.of_mul).denseRange_lTensor_envelopingAdicMap_of_apply_eq_smul
    (b.smulTop hac) hR hϖ hϖ₁ (b.inclusion_smulTop_mul_smulTop hac) fun _ => ha

end LieSubalgebra
