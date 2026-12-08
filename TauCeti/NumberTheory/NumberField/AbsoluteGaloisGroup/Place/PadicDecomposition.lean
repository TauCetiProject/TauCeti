/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.Analysis.Normed.Field.Approximation
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

/-!
# Decomposition groups of places above `p` as subgroups of `Gal(ℚ_pᵃˡᵍ/ℚ_p)`

Let `K` be a field, `Ω` an algebraic closure of `K`, `e : Ω →+* PadicAlgCl p` an embedding, and
`A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` it induces. For a number field `K`, every place of `Ω`
above a prime of `K` over `p` is of this form
(`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`). Write `D_A ≤ Gal(Ω/K)` for
the decomposition group of `A` and `U ≤ Gal(ℚ_pᵃˡᵍ/ℚ_p)` for the subgroup fixing `ℚ_p(e(K))`: the
Galois group of `ℚ_pᵃˡᵍ` over the closure of `e(K)`, which for a number field `K` is the completion
of `K` at the prime induced by `e`.

An element `g ∈ U` maps `e(Ω)` to itself, because `Ω/K` is normal, and so restricts along `e` to
`PadicAlgCl.restrictFixingSubgroup K e g ∈ Gal(Ω/K)`; it lies in `D_A` because `g` preserves the
norm of `ℚ_pᵃˡᵍ`. Restriction is injective because `e(Ω)` is dense in `ℚ_pᵃˡᵍ`, and it is onto
`D_A`: an element of `D_A` fixes every point of `Ω` whose image lies in the closure of `e(K)`, and
the fixed field of the image of `U` consists of such points. As `U` is compact, restriction is an
isomorphism of topological groups, and its inverse `j = PadicAlgCl.decompositionSubgroupEquiv K e`
satisfies `j(g)(e x) = e(g x)`. For a number field `K`, `U` is open, so `j` is an open embedding of
`D_A` in `Gal(ℚ_pᵃˡᵍ/ℚ_p)` with image the Galois group over the completion: `D_A` acts on `ℚ_pᵃˡᵍ`
as the absolute Galois group of the completion, compatibly with `e`.

## Main definitions

* `PadicAlgCl.restrictFixingSubgroup K e`: restriction along `e` from the subgroup of
  `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `e(K)` to `Gal(Ω/K)`.
* `PadicAlgCl.decompositionSubgroupEquiv K e`: the decomposition group of the place induced by
  `e` is isomorphic, as a topological group, to the subgroup of `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `e(K)`.

## Main results

* `PadicAlgCl.denseRange_ringHom`: an embedding of an algebraically closed field in `ℚ_pᵃˡᵍ` has
  dense image.
* `PadicAlgCl.apply_eq_self_of_mem_decompositionSubgroup_of_mem_closure`: an element of the
  decomposition group fixes every point whose image lies in the closure of `e(K)`.
* `PadicAlgCl.range_restrictFixingSubgroup`: restriction is onto the decomposition group.
* `PadicAlgCl.decompositionSubgroupEquiv_apply_apply`: `j(g)(e x) = e(g x)`.
* `PadicAlgCl.isOpenEmbedding_decompositionSubgroupEquiv`: for a number field `K`, `j` is an open
  embedding into `Gal(ℚ_pᵃˡᵍ/ℚ_p)`.
* `PadicAlgCl.mem_fixingSubgroup_adjoin_range_iff` and
  `PadicAlgCl.mem_fixingSubgroup_adjoin_range_iff_of_denseRange`: the image of `j` consists of the
  automorphisms fixing `e(K)` pointwise, equivalently the image of any continuous map from a space
  in which `K` is dense, such as the completion `K_v`, that extends `e` on `K`.

## Provenance

The statements are the counterparts, for Mathlib's decomposition subgroups
`ValuationSubring.decompositionSubgroup` and for any algebraic closure of any field, of
`New.exists_inducesPlace`, `New.GaloisRep.InducesPlace`, `New.denseRange_emb_padicAlgCl` and
`New.smul_eq_self_of_mem_decompGroup_of_mem_closure` in
leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(`src/Lib/ClassField/Places/DecompositionCompletion.lean`), which descends from grh-lean
(https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC. The restriction
map is built here from Tau Ceti's `AlgHom.restrictNormalHom`, and the decomposition group is
compared with `U` through a comparison of norms against powers of `p` rather than through
equivalence of valuations.
-/

public section

open IntermediateField Topology

namespace PadicAlgCl

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]

/-- An automorphism of `ℚ_pᵃˡᵍ` over `ℚ_p` is continuous, being an isometry. -/
theorem continuous_algEquiv (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Continuous g :=
  (AddMonoidHomClass.isometry_of_norm g (AlgEquiv.norm_apply g)).continuous

/-- The subgroup of `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing a subextension is compact, being closed. -/
instance compactSpace_fixingSubgroup (M : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    CompactSpace M.fixingSubgroup :=
  isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed M).isCompact

section Dense

/-- **An embedding of an algebraically closed field in `ℚ_pᵃˡᵍ` has dense image.** The image
contains every element of `ℚ_pᵃˡᵍ` algebraic over `ℚ`, and these are dense since `ℚ` is dense in
`ℚ_p`. -/
theorem denseRange_ringHom [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p) : DenseRange e := by
  have : CharZero Ω := (RingHom.charZero_iff e.injective).mpr inferInstance
  let := e.toAlgebra
  have : IsScalarTower ℚ Ω (PadicAlgCl p) := .of_algebraMap_eq fun q ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have h_range : {y : PadicAlgCl p | IsAlgebraic ℚ y} ⊆ Set.range e := fun y hy ↦
    (TauCeti.IsAlgClosed.isIntegral_iff_mem_range (K := Ω)).mp hy.isIntegral.tower_top
  intro x
  exact closure_mono h_range ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x)
    |>.mem_closure_setOf_isAlgebraic (Padic.denseRange_ratCast p))

end Dense

variable (K : Type*) [Field K] [Algebra K Ω]

section Closure

variable {K}

/-- **The decomposition group fixes the closure of `K`.** Let `σ ∈ Gal(Ω/K)` lie in the
decomposition group of the place of `Ω` induced by `e : Ω →+* PadicAlgCl p`. If `e x` lies in the
closure of `e(K)`, then `σ x = x`. -/
theorem apply_eq_self_of_mem_decompositionSubgroup_of_mem_closure (e : Ω →+* PadicAlgCl p)
    {σ : Ω ≃ₐ[K] Ω} (hσ : σ ∈ ((integerValuationSubring p).comap e).decompositionSubgroup K)
    {x : Ω} (hx : e x ∈ closure (Set.range (e.comp (algebraMap K Ω)))) : σ x = x := by
  have hp0 (n : ℕ) : 0 < ‖(p : PadicAlgCl p)‖ ^ n :=
    pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n
  -- `σ` preserves the elements whose image has norm at most `‖p‖ ^ n`, as `σ (p ^ n) = p ^ n`.
  have h_le (n : ℕ) (y : Ω) (hy : ‖e y‖ ≤ ‖(p : PadicAlgCl p)‖ ^ n) :
      ‖e (σ y)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ n := by
    have hmem := (ValuationSubring.mem_decompositionSubgroup_iff _ σ).mp hσ (y / (p : Ω) ^ n)
    simp only [ValuationSubring.mem_comap, mem_integerValuationSubring, map_div₀, map_pow,
      map_natCast, norm_div, norm_pow, div_le_one (hp0 n)] at hmem
    exact hmem.mpr hy
  by_contra hne
  have hd : 0 < ‖e (σ x) - e x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (e.injective.ne hne))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hd) (PadicAlgCl.norm_p_lt_one p)
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hx _ (hp0 n)
  -- `c = x - a` is small, so `σ c = σ x - a` is small, and so is `σ x - x = σ c - c`.
  have hc : ‖e (x - algebraMap K Ω a)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ n := by
    rw [map_sub, ← dist_eq_norm]
    exact ha.le
  have hσc := h_le n _ hc
  rw [map_sub, AlgEquiv.commutes, map_sub] at hσc
  rw [map_sub] at hc
  have := norm_sub_le (e (σ x) - e (algebraMap K Ω a)) (e x - e (algebraMap K Ω a))
  rw [sub_sub_sub_cancel_right] at this
  linarith

end Closure

/-- An automorphism of `ℚ_pᵃˡᵍ` fixes `ℚ_p(e(K))` pointwise exactly when it fixes `e(K)`
pointwise. -/
theorem mem_fixingSubgroup_adjoin_range_iff (e : Ω →+* PadicAlgCl p)
    {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} :
    g ∈ (adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))).fixingSubgroup ↔
      ∀ x : K, g (e (algebraMap K Ω x)) = e (algebraMap K Ω x) := by
  refine ⟨fun h x ↦ (mem_fixingSubgroup_iff _ _).mp h _ (subset_adjoin _ _ ⟨x, rfl⟩), fun h ↦ ?_⟩
  rw [← Subgroup.zpowers_le, ← le_fixedField_iff_le_fixingSubgroup, adjoin_le_iff]
  rintro _ ⟨x, rfl⟩ f
  have hf : (f : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ∈
      MulAction.stabilizer _ (e.comp (algebraMap K Ω) x) :=
    (Subgroup.zpowers_le (H := MulAction.stabilizer _ _)).mpr
      (by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h x) f.property
  rwa [Subgroup.smul_def, ← MulAction.mem_stabilizer_iff]

section Restrict

variable [Normal K Ω]

/-- **Restriction along an embedding in `ℚ_pᵃˡᵍ`.** An automorphism `g` of `ℚ_pᵃˡᵍ` over `ℚ_p` that
fixes `e(K)` pointwise maps `e(Ω)` to itself, because `Ω/K` is normal, and so restricts along `e`
to an automorphism of `Ω` over `K`, with `e (restrictFixingSubgroup K e g x) = g (e x)`
(`PadicAlgCl.restrictFixingSubgroup_apply`). -/
noncomputable def restrictFixingSubgroup (e : Ω →+* PadicAlgCl p) :
    (adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))).fixingSubgroup →* Ω ≃ₐ[K] Ω :=
  letI : Algebra K (PadicAlgCl p) := (e.comp (algebraMap K Ω)).toAlgebra
  -- an element of the subgroup is a `K`-automorphism for this algebra structure
  let toAlgEquiv : (adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))).fixingSubgroup →*
      PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    { toFun g := AlgEquiv.ofCommutes (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv
        ((mem_fixingSubgroup_adjoin_range_iff K e).mp g.property)
      map_one' := rfl
      map_mul' _ _ := rfl }
  (AlgHom.restrictNormalHom { e with commutes' := fun _ ↦ rfl }).comp toAlgEquiv

/-- The restriction of `g` along `e` is intertwined with `g` by `e`. -/
theorem restrictFixingSubgroup_apply (e : Ω →+* PadicAlgCl p)
    (g : (adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))).fixingSubgroup) (x : Ω) :
    e (restrictFixingSubgroup K e g x) = (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (e x) := by
  let : Algebra K (PadicAlgCl p) := (e.comp (algebraMap K Ω)).toAlgebra
  delta restrictFixingSubgroup
  -- after unfolding, this is the defining property of `AlgHom.restrictNormalHom`, whose `K`-linear
  -- automorphism of `ℚ_pᵃˡᵍ` has `g` as its underlying function
  exact AlgHom.restrictNormalHom_commutes { e with commutes' := fun _ ↦ rfl } _ x

/-- The restriction of `g` along `e` lies in the decomposition group of the place induced by `e`,
since `g` preserves the norm of `ℚ_pᵃˡᵍ`. -/
theorem restrictFixingSubgroup_mem_decompositionSubgroup (e : Ω →+* PadicAlgCl p)
    (g : (adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))).fixingSubgroup) :
    restrictFixingSubgroup K e g ∈ ((integerValuationSubring p).comap e).decompositionSubgroup K :=
  (ValuationSubring.mem_decompositionSubgroup_iff _ _).mpr fun x ↦ by
    simp only [ValuationSubring.mem_comap, mem_integerValuationSubring,
      restrictFixingSubgroup_apply, AlgEquiv.norm_apply]

/-- Restriction along an embedding of an algebraically closed field is injective, since the image
of the embedding is dense. -/
theorem injective_restrictFixingSubgroup [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p) :
    Function.Injective (restrictFixingSubgroup K e) := fun g g' h ↦ by
  refine Subtype.ext (AlgEquiv.ext fun y ↦ congrFun ((denseRange_ringHom e).equalizer
    (continuous_algEquiv _) (continuous_algEquiv _) (funext fun x ↦ ?_)) y)
  simp only [Function.comp_apply, ← restrictFixingSubgroup_apply, h]

/-- Restriction along `e` is continuous for the Krull topologies: an automorphism near `1` fixes
the images of a basis of a given finite extension of `K` inside `Ω`. -/
theorem continuous_restrictFixingSubgroup (e : Ω →+* PadicAlgCl p) :
    Continuous (restrictFixingSubgroup K e) := by
  let : Algebra K (PadicAlgCl p) := (e.comp (algebraMap K Ω)).toAlgebra
  refine continuous_of_continuousAt_one _ fun s hs ↦ ?_
  rw [map_one] at hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).mp hs
  have : FiniteDimensional K E := hE
  let : Algebra E (PadicAlgCl p) := (e.comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower K E (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hev := AlgEquiv.eventually_fix_algebraMap_of_finite (M := ℚ_[p]) (K := K) (F := E)
    (E := PadicAlgCl p) fun _ ↦ Algebra.IsIntegral.isIntegral _
  rw [Filter.mem_map, nhds_subtype_eq_comap, Filter.mem_comap]
  refine ⟨_, hev, fun g hg ↦ hEs ((mem_fixingSubgroup_iff E _).mpr fun x hx ↦ e.injective ?_)⟩
  rw [restrictFixingSubgroup_apply]
  exact hg (AlgEquiv.ofCommutes (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv
    ((mem_fixingSubgroup_adjoin_range_iff K e).mp g.property)) (fun _ ↦ rfl) ⟨x, hx⟩

/-- **Restriction is onto the decomposition group.** Every element of the decomposition group of
the place of `Ω` induced by `e` is the restriction of an automorphism of `ℚ_pᵃˡᵍ` fixing `e(K)`. -/
theorem range_restrictFixingSubgroup (e : Ω →+* PadicAlgCl p) :
    (restrictFixingSubgroup K e).range =
      ((integerValuationSubring p).comap e).decompositionSubgroup K := by
  refine le_antisymm (by
    rintro _ ⟨g, rfl⟩
    exact restrictFixingSubgroup_mem_decompositionSubgroup K e g) fun σ hσ ↦ ?_
  have : CharZero K :=
    (RingHom.charZero_iff (e.comp (algebraMap K Ω)).injective).mpr inferInstance
  have : IsGalois K Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have : T2Space (Ω ≃ₐ[K] Ω) := krullTopology_t2
  let M := adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))
  -- the range is compact, hence closed, so it is the fixing subgroup of its fixed field
  have h_closed : IsClosed ((restrictFixingSubgroup K e).range : Set (Ω ≃ₐ[K] Ω)) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range (continuous_restrictFixingSubgroup K e)).isClosed
  refine (InfiniteGalois.fixingSubgroup_fixedField ⟨_, h_closed⟩).le <|
    (mem_fixingSubgroup_iff _ _).mpr fun x hx ↦
    apply_eq_self_of_mem_decompositionSubgroup_of_mem_closure e hσ ?_
  -- `e x` is fixed by the automorphisms fixing `ℚ_p(e(K))`, so lies in it
  have hM : e x ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M]
    rintro ⟨g, hg⟩
    rw [Subgroup.smul_def, AlgEquiv.smul_def, ← restrictFixingSubgroup_apply K e ⟨g, hg⟩]
    exact congrArg e (hx ⟨_, ⟨g, hg⟩, rfl⟩)
  -- `ℚ_p(e(K))` lies in the closure of `e(K)`, a subfield containing `ℚ_p`
  let k := e.comp (algebraMap K Ω)
  have hℚ (y : ℚ_[p]) : algebraMap ℚ_[p] (PadicAlgCl p) y ∈ k.fieldRange.topologicalClosure :=
    map_mem_closure (by fun_prop) (Padic.denseRange_ratCast p y) <| by
      rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, map_ratCast]
      exact SubfieldClass.ratCast_mem k.fieldRange q
  have hT : M ≤ k.fieldRange.topologicalClosure.toIntermediateField hℚ :=
    adjoin_le_iff.mpr fun _ hy ↦ subset_closure (by rwa [RingHom.coe_fieldRange])
  -- the carrier of `Subfield.topologicalClosure` is the closure of the carrier
  have h : e x ∈ closure (k.fieldRange : Set (PadicAlgCl p)) := hT hM
  rwa [RingHom.coe_fieldRange] at h

section Decomposition

variable [IsAlgClosed Ω]

/-- **The decomposition group at a place of `Ω` above `p` as a subgroup of `Gal(ℚ_pᵃˡᵍ/ℚ_p)`.**
For an embedding `e : Ω →+* PadicAlgCl p` of an algebraic closure `Ω` of `K` (a normal,
algebraically closed extension), the decomposition group of the place `e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` is
isomorphic, as a topological group, to the subgroup of `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `e(K)`; the
isomorphism `j` satisfies `j(g)(e x) = e(g x)`
(`PadicAlgCl.decompositionSubgroupEquiv_apply_apply`). It is the inverse of
`PadicAlgCl.restrictFixingSubgroup`. -/
noncomputable def decompositionSubgroupEquiv (e : Ω →+* PadicAlgCl p) :
    ((integerValuationSubring p).comap e).decompositionSubgroup K ≃ₜ*
      (adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))).fixingSubgroup :=
  have : T2Space (Ω ≃ₐ[K] Ω) := krullTopology_t2
  let f := (restrictFixingSubgroup K e).codRestrict _
    (restrictFixingSubgroup_mem_decompositionSubgroup K e)
  have hf : Function.Bijective f := by
    refine ⟨fun g g' h ↦ injective_restrictFixingSubgroup K e (congrArg Subtype.val h),
      fun σ ↦ ?_⟩
    obtain ⟨g, hg⟩ := (range_restrictFixingSubgroup K e).ge σ.property
    exact ⟨g, Subtype.ext hg⟩
  let φ := MulEquiv.ofBijective f hf
  let h := ((continuous_restrictFixingSubgroup K e).subtype_mk
    (restrictFixingSubgroup_mem_decompositionSubgroup K e)).homeoOfEquivCompactToT2 (f := φ.toEquiv)
  ContinuousMulEquiv.symm
    { toMulEquiv := φ
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

/-- The inverse of `decompositionSubgroupEquiv K e` is restriction along `e`. -/
theorem coe_decompositionSubgroupEquiv_symm_apply (e : Ω →+* PadicAlgCl p)
    (g : (adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))).fixingSubgroup) :
    ((decompositionSubgroupEquiv K e).symm g : Ω ≃ₐ[K] Ω) = restrictFixingSubgroup K e g :=
  -- the inverse is the codomain restriction of `restrictFixingSubgroup K e`, by construction
  (rfl)

/-- `decompositionSubgroupEquiv K e g` is intertwined with `g` by `e`. -/
theorem decompositionSubgroupEquiv_apply_apply (e : Ω →+* PadicAlgCl p)
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) (x : Ω) :
    (decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (e x) =
      e ((g : Ω ≃ₐ[K] Ω) x) := by
  rw [← restrictFixingSubgroup_apply, ← coe_decompositionSubgroupEquiv_symm_apply,
    ContinuousMulEquiv.symm_apply_apply]

/-- `ℚ_p(e(K))` is finite over `ℚ_p`, as the image of a number field generates it. -/
instance finiteDimensional_adjoin_range [NumberField K] (e : K →+* PadicAlgCl p) :
    FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range e)) := by
  have := RingHom.finiteDimensional_adjoin_range (L := ℚ_[p]) e
  rwa [← adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x] at this

/-- For a number field `K`, the decomposition group of the place induced by `e` embeds in
`Gal(ℚ_pᵃˡᵍ/ℚ_p)` as an open subgroup. -/
theorem isOpenEmbedding_decompositionSubgroupEquiv [NumberField K] (e : Ω →+* PadicAlgCl p) :
    IsOpenEmbedding fun g ↦
      (decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
  (fixingSubgroup_isOpen _).isOpenEmbedding_subtypeVal.comp
    (decompositionSubgroupEquiv K e).toHomeomorph.isOpenEmbedding

end Decomposition

end Restrict

/-- **The image of `decompositionSubgroupEquiv K e` is the Galois group over the completion.**
If a continuous map `φ` from a space in which `K` is dense, such as the completion `K_v`, extends
`e` on `K`, then an automorphism of `ℚ_pᵃˡᵍ` fixes `e(K)` pointwise exactly when it fixes the image
of `φ` pointwise. -/
theorem mem_fixingSubgroup_adjoin_range_iff_of_denseRange (e : Ω →+* PadicAlgCl p)
    {X : Type*} [TopologicalSpace X] {i : K → X} (hi : DenseRange i) {φ : X → PadicAlgCl p}
    (hφ : Continuous φ) (hφi : ∀ x, φ (i x) = e (algebraMap K Ω x))
    {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} :
    g ∈ (adjoin ℚ_[p] (Set.range (e.comp (algebraMap K Ω)))).fixingSubgroup ↔
      ∀ y, g (φ y) = φ y := by
  rw [mem_fixingSubgroup_adjoin_range_iff K]
  refine ⟨fun h y ↦ ?_, fun h x ↦ by rw [← hφi, h]⟩
  exact congrFun (hi.equalizer ((continuous_algEquiv g).comp hφ) hφ
    (funext fun x ↦ by simp [hφi, h])) y

end PadicAlgCl
