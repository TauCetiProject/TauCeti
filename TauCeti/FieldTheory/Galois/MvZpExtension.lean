/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.CharZero.Infinite
public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Product
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Multivariate `ℤ_p`-extensions and uniform layers

A multivariate `ℤ_p`-extension is a Galois extension whose Galois group, with its Krull topology,
is identified with a product of copies of the additive group of the p-adic integers. The index
type can be empty or infinite. The rank-one case recovers `ZpExtension`.

The uniform layer of index n is the fixed field of the closed subgroup of pⁿ-th powers.
These subgroups and their fixed fields depend only on the extension. They
are carried to one another by isomorphisms of extensions. The uniform layers increase from
the base field to the whole extension, strictly when there is at least one coordinate.
In finite rank the defining subgroups are open.

The construction follows the rank-one API in `TauCeti.FieldTheory.Galois.ZpExtension` and uses
the uniform power subgroups of p-adic products from
`TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Product`.

## References

* K. Rubin, [*Euler systems*](https://swc-math.github.io/notes/files/99RubinES.pdf#page=31),
  Definition II.1.1(ii), p. 21, for the Galois group in positive finite rank.
* D. Wan, [*Class numbers and p-ranks in ℤₚᵈ-towers*](https://arxiv.org/pdf/1712.02906#page=1),
  §1, for the uniform layers in finite rank.

## Provenance

Jz Pan's [lean-iwasawa implementation of multivariate towers and their layers](https://github.com/acmepjz/lean-iwasawa/blob/autoformalize.v1/Iwasawalib/FieldTheory/ZpExtension/Basic.lean#L35-L72)
was consulted as an implementation guide. The structure and proofs here use the rank-one and
product APIs cited above, with independently written Lean code.
-/

public section

open IntermediateField Multiplicative

namespace TauCeti

/-- A Galois extension with product coordinates on its Galois group in the Krull topology. -/
@[ext]
structure MvZpExtension (p : ℕ) [Fact p.Prime] (ι K L : Type*)
    [Field K] [Field L] [Algebra K L] where
  /-- The extension is Galois. -/
  isGalois : IsGalois K L
  /-- The identification with a product of additive p-adic integer groups. -/
  galEquiv : Gal(L/K) ≃ₜ* Multiplicative (ι → ℤ_[p])

namespace MvZpExtension

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {K L : Type*}
    [Field K] [Field L] [Algebra K L] (E : MvZpExtension p ι K L)

/-- Evaluation in the unique coordinate of a rank-one multivariate extension. -/
noncomputable def toZpExtension [Unique ι] : ZpExtension p K L where
  isGalois := E.isGalois
  galEquiv := E.galEquiv.trans
    (ContinuousLinearEquiv.funUnique ι ℤ_[p] ℤ_[p]).toContinuousAddEquiv.toMultiplicative

/-- The rank-one coordinate is evaluation at the unique index. -/
@[simp]
theorem toZpExtension_galEquiv_apply [Unique ι] (σ : Gal(L/K)) :
    (E.toZpExtension.galEquiv σ).toAdd = (E.galEquiv σ).toAdd default := by
  simp [toZpExtension, ContinuousLinearEquiv.coe_funUnique]

end MvZpExtension

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [Algebra K L] (E : ZpExtension p K L) (ι : Type*)

/-- Write a rank-one coordinate as a constant function on a singleton index type. -/
noncomputable def toMvZpExtension [Unique ι] : MvZpExtension p ι K L where
  isGalois := E.isGalois
  galEquiv := E.galEquiv.trans
    (ContinuousLinearEquiv.funUnique ι ℤ_[p] ℤ_[p]).symm.toContinuousAddEquiv.toMultiplicative

/-- Each coordinate of the multivariate presentation is the original rank-one coordinate. -/
@[simp]
theorem toMvZpExtension_galEquiv_apply [Unique ι] (σ : Gal(L/K)) (i : ι) :
    ((E.toMvZpExtension ι).galEquiv σ).toAdd i = (E.galEquiv σ).toAdd := by
  simp [toMvZpExtension, ContinuousLinearEquiv.coe_funUnique_symm]

/-- Evaluation after forming the constant function recovers the original rank-one extension. -/
@[simp]
theorem toMvZpExtension_toZpExtension [Unique ι] :
    (E.toMvZpExtension ι).toZpExtension = E := by
  ext σ
  simp

end ZpExtension

namespace MvZpExtension

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {K L : Type*}
    [Field K] [Field L] [Algebra K L] (E : MvZpExtension p ι K L)

/-- Forming a constant function after evaluating a singleton product recovers the original
multivariate extension. -/
@[simp]
theorem toZpExtension_toMvZpExtension [Unique ι] :
    E.toZpExtension.toMvZpExtension ι = E := by
  ext σ i
  simp [Subsingleton.elim i default]

/-- Relabel the product coordinates along an equivalence of index types. -/
noncomputable def reindex {ι' : Type*} (e : ι ≃ ι') : MvZpExtension p ι' K L where
  isGalois := E.isGalois
  galEquiv := E.galEquiv.trans <| ContinuousAddEquiv.toMultiplicative
    (ContinuousLinearEquiv.piCongrLeft ℤ_[p] (fun _ : ι' ↦ ℤ_[p]) e).toContinuousAddEquiv

/-- The new coordinate at an index is the old coordinate at its inverse image. -/
@[simp]
theorem reindex_galEquiv_apply {ι' : Type*} (e : ι ≃ ι') (σ : Gal(L/K)) (i : ι') :
    ((E.reindex e).galEquiv σ).toAdd i = (E.galEquiv σ).toAdd (e.symm i) := by
  simp [reindex, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

include E in
/-- A multivariate p-adic extension is abelian Galois. -/
theorem isAbelianGalois : IsAbelianGalois K L :=
  have := E.isGalois
  { is_comm.comm σ τ := E.galEquiv.injective (by simp [mul_comm]) }

include E in
/-- The Galois group of a multivariate p-adic extension is pro-p. -/
theorem isProP : IsProP p Gal(L/K) :=
  (isProP_multiplicative_pi_padicInt p ι).of_equiv E.galEquiv.symm

include E in
/-- The Galois group of a multivariate p-adic extension with at least one coordinate is infinite. -/
theorem infinite_gal [Nonempty ι] : Infinite Gal(L/K) :=
  Infinite.of_injective (fun z : ℤ_[p] ↦ E.galEquiv.symm (ofAdd (Function.const ι z)))
    (E.galEquiv.symm.injective.comp (ofAdd.injective.comp Function.const_injective))

include E in
/-- With no coordinates the Galois group of a multivariate p-adic extension is trivial. -/
theorem subsingleton_gal [IsEmpty ι] : Subsingleton Gal(L/K) :=
  E.galEquiv.injective.subsingleton

include E in
/-- The product has no coordinates exactly when the extension is trivial, i.e. its algebra map is
surjective (and hence bijective). -/
theorem isEmpty_iff_surjective_algebraMap : IsEmpty ι ↔ Function.Surjective (algebraMap K L) := by
  have := E.isGalois
  constructor
  · intro h
    have := E.subsingleton_gal
    intro x
    exact IntermediateField.mem_bot.mp <| (InfiniteGalois.mem_bot_iff_fixed x).mpr fun σ ↦ by
      rw [Subsingleton.elim σ 1, AlgEquiv.one_apply]
  · intro h
    by_contra hι
    have : Nonempty ι := not_isEmpty_iff.mp hι
    have hsub : Subsingleton Gal(L/K) := ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := h x
      simp⟩
    have := E.infinite_gal
    exact not_finite Gal(L/K)

include E in
/-- The prime of a multivariate extension with at least one coordinate is intrinsic. -/
theorem prime_eq [Nonempty ι] {q : ℕ} [Fact q.Prime] {ι' : Type*}
    (E' : MvZpExtension q ι' K L) : p = q := by
  have := E.isGalois
  by_contra hpq
  have := E.isProP.subsingleton_of_ne E'.isProP hpq
  have := E.infinite_gal
  exact not_finite Gal(L/K)

include E in
/-- A multivariate p-adic extension with at least one coordinate has infinite degree. -/
theorem not_finiteDimensional [Nonempty ι] : ¬ FiniteDimensional K L := by
  intro h
  have := E.infinite_gal
  exact not_finite Gal(L/K)

/-! ## Uniform layers -/

/-- The closed subgroup of the Galois group corresponding to multiplication by pⁿ in every
coordinate. -/
noncomputable def layerSubgroup (n : ℕ) : ClosedSubgroup Gal(L/K) where
  toSubgroup := (padicIntPiPowSubgroup p ι n).comap E.galEquiv.toMonoidHom
  isClosed' := (isClosed_padicIntPiPowSubgroup p ι n).preimage E.galEquiv.continuous

/-- The underlying subgroup of the uniform layer subgroup is the preimage of the product level. -/
theorem layerSubgroup_toSubgroup (n : ℕ) :
    (E.layerSubgroup n).toSubgroup =
      (padicIntPiPowSubgroup p ι n).comap E.galEquiv.toMonoidHom := (rfl)

/-- The uniform layer subgroup is normal. -/
instance layerSubgroup_normal (n : ℕ) : (E.layerSubgroup n).toSubgroup.Normal := by
  rw [layerSubgroup_toSubgroup]
  infer_instance

/-- The open normal subgroup defining the uniform layer in finite rank. -/
noncomputable def layerOpenSubgroup [Finite ι] (n : ℕ) : OpenNormalSubgroup Gal(L/K) :=
  (padicIntPiLevel p ι n).comap E.galEquiv.toMonoidHom (by exact E.galEquiv.continuous)

/-- Forgetting openness gives the underlying closed layer subgroup. -/
@[simp]
theorem layerOpenSubgroup_toSubgroup [Finite ι] (n : ℕ) :
    (E.layerOpenSubgroup n).toSubgroup = (E.layerSubgroup n).toSubgroup := by
  exact SetLike.ext fun σ ↦
    (OpenNormalSubgroup.mem_comap.trans (mem_padicIntPiLevel_iff p ι n)).trans
      (mem_padicIntPiPowSubgroup_iff p ι n).symm

/-- Membership in the layer subgroup means divisibility by pⁿ in every coordinate. -/
theorem mem_layerSubgroup_iff {n : ℕ} {σ : Gal(L/K)} :
    σ ∈ E.layerSubgroup n ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ (E.galEquiv σ).toAdd i :=
  mem_padicIntPiPowSubgroup_iff p ι n

/-- An automorphism belongs to the layer subgroup exactly when it is a pⁿ-th power. -/
theorem mem_layerSubgroup_iff_exists_pow_eq {n : ℕ} {σ : Gal(L/K)} :
    σ ∈ E.layerSubgroup n ↔ ∃ τ : Gal(L/K), τ ^ p ^ n = σ := by
  -- Membership of a closed subgroup is membership of its underlying subgroup.
  change σ ∈ (E.layerSubgroup n).toSubgroup ↔ _
  rw [layerSubgroup_toSubgroup, Subgroup.mem_comap,
    padicIntPiPowSubgroup_eq_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨E.galEquiv.symm z, E.galEquiv.injective ?_⟩
    rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
    exact hz
  · rintro ⟨τ, rfl⟩
    exact ⟨E.galEquiv τ, (map_pow E.galEquiv τ _).symm⟩

/-- The layer subgroup is the range of the intrinsic pⁿ-power map on the Galois group. -/
theorem coe_layerSubgroup_eq_range (n : ℕ) :
    (E.layerSubgroup n : Set Gal(L/K)) = Set.range fun σ : Gal(L/K) ↦ σ ^ p ^ n :=
  Set.ext fun _ ↦ E.mem_layerSubgroup_iff_exists_pow_eq

/-- The closed layer subgroup is independent of the realization of the multivariate extension. -/
theorem layerSubgroup_eq {q : ℕ} [Fact q.Prime] {ι' : Type*}
    (E' : MvZpExtension q ι' K L) (n : ℕ) : E.layerSubgroup n = E'.layerSubgroup n := by
  by_cases hpq : p = q
  · subst q
    exact SetLike.ext fun _ ↦ by
      rw [mem_layerSubgroup_iff_exists_pow_eq, mem_layerSubgroup_iff_exists_pow_eq]
  · have hι : IsEmpty ι := not_nonempty_iff.mp fun h ↦ hpq (E.prime_eq E')
    have : IsEmpty ι' :=
      E'.isEmpty_iff_surjective_algebraMap.mpr (E.isEmpty_iff_surjective_algebraMap.mp hι)
    exact SetLike.ext fun _ ↦ ⟨fun _ ↦ E'.mem_layerSubgroup_iff.mpr isEmptyElim,
      fun _ ↦ E.mem_layerSubgroup_iff.mpr isEmptyElim⟩

/-- The zeroth layer subgroup is the whole group. -/
@[simp]
theorem layerSubgroup_zero : (E.layerSubgroup 0).toSubgroup = ⊤ := by
  exact eq_top_iff.mpr fun σ _ ↦ E.mem_layerSubgroup_iff.mpr (by simp)

/-- The uniform layer subgroups decrease with the layer index. -/
theorem layerSubgroup_antitone : Antitone E.layerSubgroup := fun _ _ hmn ↦
  Subgroup.comap_mono (f := E.galEquiv.toMonoidHom) (padicIntPiPowSubgroup_antitone p ι hmn)

/-- The uniform layer subgroups have trivial intersection. -/
theorem iInf_layerSubgroup : ⨅ n, (E.layerSubgroup n).toSubgroup = ⊥ := by
  simp_rw [layerSubgroup_toSubgroup, ← Subgroup.comap_iInf,
    iInf_padicIntPiPowSubgroup_eq_bot, MonoidHom.comap_bot]
  exact E.galEquiv.toMonoidHom.ker_eq_bot E.galEquiv.injective

/-- The uniform layer is the fixed field of the closed subgroup of pⁿ-th powers of automorphisms. -/
noncomputable def layer (n : ℕ) : IntermediateField K L :=
  fixedField (E.layerSubgroup n).toSubgroup

/-- The `n`-th uniform layer is the fixed field of the closed subgroup of
`pⁿ`-th powers of automorphisms. -/
theorem layer_def (n : ℕ) : E.layer n = fixedField (E.layerSubgroup n).toSubgroup :=
  (rfl)

/-- An element of the extension belongs to the uniform layer exactly when every pⁿ-th power
of an automorphism fixes it. -/
theorem mem_layer_iff {n : ℕ} {x : L} :
    x ∈ E.layer n ↔ ∀ σ : Gal(L/K), (σ ^ p ^ n) x = x := by
  rw [layer_def, mem_fixedField_iff]
  constructor
  · intro h σ
    exact h _ (E.mem_layerSubgroup_iff_exists_pow_eq.mpr ⟨σ, rfl⟩)
  · intro h σ hσ
    obtain ⟨τ, rfl⟩ := E.mem_layerSubgroup_iff_exists_pow_eq.mp hσ
    exact h τ

/-- Uniform layers are independent of the realization of the multivariate extension. -/
theorem layer_eq {q : ℕ} [Fact q.Prime] {ι' : Type*} (E' : MvZpExtension q ι' K L) (n : ℕ) :
    E.layer n = E'.layer n := by
  rw [layer_def, layer_def, E.layerSubgroup_eq E' n]

/-- The subgroup fixing a uniform layer is precisely its defining closed subgroup. -/
theorem fixingSubgroup_layer (n : ℕ) :
    (E.layer n).fixingSubgroup = (E.layerSubgroup n).toSubgroup :=
  have := E.isGalois
  InfiniteGalois.fixingSubgroup_fixedField (E.layerSubgroup n)

/-- The zeroth uniform layer is the base field. -/
@[simp]
theorem layer_zero : E.layer 0 = ⊥ := by
  have := E.isGalois
  rw [layer_def, layerSubgroup_zero, InfiniteGalois.fixedField_bot]

/-- Every uniform layer of a rank-zero extension is the base field. -/
@[simp]
theorem layer_eq_bot_of_isEmpty [IsEmpty ι] (n : ℕ) : E.layer n = ⊥ := by
  have := E.isGalois
  have htop : (E.layerSubgroup n).toSubgroup = ⊤ :=
    eq_top_iff.mpr fun σ _ ↦ E.mem_layerSubgroup_iff.mpr fun i ↦ isEmptyElim i
  rw [layer_def, htop, InfiniteGalois.fixedField_bot]

/-- The uniform layers increase with the layer index. -/
theorem layer_mono : Monotone E.layer := fun _ _ hmn ↦
  fixedField_antitone (E.layerSubgroup_antitone hmn)

/-- When there is at least one coordinate, every inclusion into a higher uniform layer is strict. -/
theorem layer_strictMono [Nonempty ι] : StrictMono E.layer := by
  refine E.layer_mono.strictMono_of_injective fun m n h ↦ ?_
  have heq := congrArg IntermediateField.fixingSubgroup h
  rw [E.fixingSubgroup_layer, E.fixingSubgroup_layer] at heq
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hdiv (a b : ℕ) (hab : (E.layerSubgroup a).toSubgroup = (E.layerSubgroup b).toSubgroup) :
      b ≤ a := by
    let σ := E.galEquiv.symm (Multiplicative.ofAdd (fun _ : ι ↦ (p : ℤ_[p]) ^ a))
    have ha : σ ∈ E.layerSubgroup a := E.mem_layerSubgroup_iff.mpr (by simp [σ])
    have hb : σ ∈ E.layerSubgroup b := SetLike.ext_iff.mp hab σ |>.mp ha
    have hd := E.mem_layerSubgroup_iff.mp hb i
    simp only [σ, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd] at hd
    have hd' : (p : ℤ_[p]) ^ b ∣ ((p ^ a : ℕ) : ℤ_[p]) := by exact_mod_cast hd
    rw [PadicInt.pow_p_dvd_natCast_iff] at hd'
    exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hd'
  exact le_antisymm (hdiv n m heq.symm) (hdiv m n heq)

/-- Each uniform layer is abelian Galois over the base field. -/
instance isAbelianGalois_layer (n : ℕ) : IsAbelianGalois K (E.layer n) :=
  have := E.isAbelianGalois
  inferInstance

/-- The union of the uniform layers is the whole extension, in arbitrary rank. -/
theorem iSup_layer : ⨆ n, E.layer n = ⊤ := by
  have := E.isGalois
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ n, E.layer n), fixingSubgroup_iSup]
  simp only [fixingSubgroup_layer, iInf_layerSubgroup, fixedField_bot]

/-- On a singleton index type the uniform layer subgroups agree with those of the rank-one
extension obtained by evaluation. -/
@[simp]
theorem toZpExtension_layerSubgroup_toSubgroup [Unique ι] (n : ℕ) :
    (E.toZpExtension.layerSubgroup n).toSubgroup = (E.layerSubgroup n).toSubgroup := by
  ext σ
  exact E.toZpExtension.mem_layerSubgroup_iff_exists_pow_eq.trans
    E.mem_layerSubgroup_iff_exists_pow_eq.symm

/-- Evaluation on a singleton index type preserves every uniform layer. -/
@[simp]
theorem toZpExtension_layer [Unique ι] (n : ℕ) : E.toZpExtension.layer n = E.layer n := by
  have := E.isGalois
  rw [← InfiniteGalois.fixedField_fixingSubgroup (E.toZpExtension.layer n),
    ZpExtension.fixingSubgroup_layer, toZpExtension_layerSubgroup_toSubgroup, layer_def]

/-- Reindexing preserves every uniform layer. -/
@[simp]
theorem reindex_layer {ι' : Type*} (e : ι ≃ ι') (n : ℕ) :
    (E.reindex e).layer n = E.layer n :=
  (E.reindex e).layer_eq E n

end MvZpExtension

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [Algebra K L] (E : ZpExtension p K L) (ι : Type*)

/-- The singleton product presentation of a rank-one extension preserves its layers. -/
@[simp]
theorem toMvZpExtension_layer [Unique ι] (n : ℕ) :
    (E.toMvZpExtension ι).layer n = E.layer n := by
  rw [← MvZpExtension.toZpExtension_layer, toMvZpExtension_toZpExtension]

end ZpExtension

namespace MvZpExtension

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {K L K' L' : Type*}
    [Field K] [Field L] [Algebra K L] [Field K'] [Field L'] [Algebra K' L']
    (E : MvZpExtension p ι K L)

/-- Transport product coordinates along compatible isomorphisms of the base and extension
fields. The new coordinates are the old coordinates of the inverse conjugate automorphism. -/
noncomputable def transport (e : K ≃+* K') (f : L ≃+* L')
    (h : ∀ c, f (algebraMap K L c) = algebraMap K' L' (e c)) :
    MvZpExtension p ι K' L' where
  isGalois :=
    have := E.isGalois
    IsGalois.of_equiv_equiv (RingHom.ext fun c ↦ (h c).symm)
  galEquiv := (ContinuousMulEquiv.mk (e.algAutCongr f h).symm
    (by
      rw [RingEquiv.algAutCongr_symm]
      exact e.symm.continuous_algAutCongr f.symm _)
    (by
      rw [MulEquiv.invFun_eq_symm, MulEquiv.symm_symm]
      exact e.continuous_algAutCongr f h)).trans E.galEquiv

/-- The coordinates of a conjugated automorphism in the transported extension agree with those
of the original automorphism. -/
@[simp]
theorem transport_galEquiv_apply (e : K ≃+* K') (f : L ≃+* L')
    (h : ∀ c, f (algebraMap K L c) = algebraMap K' L' (e c)) (σ : Gal(L/K)) :
    (E.transport e f h).galEquiv (e.algAutCongr f h σ) = E.galEquiv σ := by
  simp only [transport, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_mk,
    MulEquiv.symm_apply_apply]

/-- Transport carries the uniform layers onto the corresponding uniform layers, elementwise. -/
@[simp]
theorem transport_mem_layer_iff (e : K ≃+* K') (f : L ≃+* L')
    (h : ∀ c, f (algebraMap K L c) = algebraMap K' L' (e c)) (n : ℕ) (x : L) :
    f x ∈ (E.transport e f h).layer n ↔ x ∈ E.layer n := by
  rw [mem_layer_iff, mem_layer_iff]
  constructor
  · intro hx σ
    apply f.injective
    simpa only [← map_pow, RingEquiv.algAutCongr_apply, RingEquiv.symm_apply_apply] using
      hx (e.algAutCongr f h σ)
  · intro hx τ
    obtain ⟨σ, rfl⟩ := (e.algAutCongr f h).surjective τ
    simp only [← map_pow, RingEquiv.algAutCongr_apply, RingEquiv.symm_apply_apply, hx σ]

/-- As subsets of the extension field, the uniform layers transport by the field isomorphism. -/
theorem image_layer (e : K ≃+* K') (f : L ≃+* L')
    (h : ∀ c, f (algebraMap K L c) = algebraMap K' L' (e c)) (n : ℕ) :
    f '' (E.layer n : Set L) = ((E.transport e f h).layer n : Set L') := by
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [Set.mem_image_iff_of_inverse f.symm_apply_apply f.apply_symm_apply,
    RingEquiv.symm_apply_apply, SetLike.mem_coe, SetLike.mem_coe, transport_mem_layer_iff]

end MvZpExtension

end TauCeti
