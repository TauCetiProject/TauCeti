/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Algebra.BigOperators.MultiIndexChoose
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# The Hilbert space of partially periodic Sobolev functions

Let `Λ` be a discrete additive subgroup of `EuclideanSpace ℝ (Fin n)`, of any rank. The mixed
Sobolev space `Hᵏ_Λ` consists of the almost everywhere classes of `Λ`-periodic, locally square
integrable functions whose weak derivatives through order `k` exist on the whole space and are
square integrable over a fundamental domain of `Λ`. For `Λ = 0` this is the Sobolev space of the
Euclidean space, for a lattice that of a torus, and in between that of a cylinder.

The squared norm `sobolevNormSq F k` does not depend on the fundamental domain `F`
(`MeasureTheory.IsAddFundamentalDomain.sobolevNormSq_eq`), so the space, its norm and its inner
product are defined without choosing one. Every statement about them holds for an arbitrary
fundamental domain.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.sobolevSpace Λ k`: the space `Hᵏ_Λ` of real-valued functions, a
  submodule of the almost everywhere classes on the covering space, with its inner product.
* `TauCeti.PartiallyPeriodicSobolev.MemSobolev.toSobolevSpace`: the element of `Hᵏ_Λ` given by a
  mixed Sobolev function.
* `TauCeti.PartiallyPeriodicSobolev.sobolevSpaceVec Λ k N`: the space of maps to `ℝᴺ`, and
  `TauCeti.PartiallyPeriodicSobolev.MemSobolev.toSobolevSpaceVec`: its element given by a mixed
  Sobolev field.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.mem_sobolevSpace_iff_ae`: membership is almost everywhere
  periodicity and finiteness of the norm; local square integrability is a consequence.
* `TauCeti.PartiallyPeriodicSobolev.eNorm_sq_eq_sobolevNormSq`,
  `TauCeti.PartiallyPeriodicSobolev.inner_eq_sum_setIntegral`: the norm and the inner product, in
  terms of any families of weak derivatives and any fundamental domain.
* `TauCeti.PartiallyPeriodicSobolev.inner_eq_setIntegral`: the inner product of `H⁰_Λ` is that of
  `L²` over any fundamental domain.
* `TauCeti.PartiallyPeriodicSobolev.instCompleteSpaceSobolevSpace`: `Hᵏ_Λ` is complete.

The completeness proof uses that a compact set meets each orbit of `Λ` in boundedly many points, so
that convergence in `L²` over a fundamental domain, which may be unbounded, implies convergence in
`L²` over compact sets.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {k : ℕ}
  {F : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
  {g h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### The space -/

/-- Almost everywhere periodicity and finiteness of the mixed Sobolev norm depend only on the
almost everywhere class of the function. -/
private theorem ae_periodic_and_lt_top_congr (huv : u =ᵐ[volume] v) :
    ((∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[volume] u) ∧ sobolevNormSq F k u < ⊤) ↔
      (∀ a ∈ Λ, (fun x ↦ v (x + a)) =ᵐ[volume] v) ∧ sobolevNormSq F k v < ⊤ := by
  rw [sobolevNormSq_congr_ae huv]
  exact and_congr_left fun _ ↦ forall₂_congr fun a _ ↦
    (measurePreserving_add_right volume a).quasiMeasurePreserving.comp_ae_eq_self_congr huv

variable [DiscreteTopology Λ]

variable (Λ) in
/-- A fundamental domain of `Λ`, used to define the norm. -/
private noncomputable def fundamentalDomain : Set (EuclideanSpace ℝ (Fin n)) :=
  (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain.choose

variable (Λ) in
private theorem isAddFundamentalDomain_fundamentalDomain :
    IsAddFundamentalDomain Λ (fundamentalDomain Λ) volume :=
  (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain.choose_spec

variable (Λ k) in
/-- **The mixed Sobolev space** `Hᵏ_Λ` of a discrete subgroup `Λ` of a Euclidean space: the classes
of the functions `u` that are periodic under `Λ`, locally square integrable, and have finite mixed
Sobolev norm `sobolevNormSq F k u` over a fundamental domain `F` of `Λ`. The domain does not matter,
see `mem_sobolevSpace_iff`. -/
def sobolevSpace : Submodule ℝ (EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) where
  carrier := {x | (∀ a ∈ Λ, (fun y ↦ x (y + a)) =ᵐ[volume] x) ∧
    sobolevNormSq (fundamentalDomain Λ) k x < ⊤}
  zero_mem' := by
    have h0 : ⇑(0 : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] 0 := AEEqFun.coeFn_zero
    refine (ae_periodic_and_lt_top_congr h0).2 ⟨fun _ _ ↦ .rfl, ?_⟩
    rw [isWeakDerivFamily_zero.sobolevNormSq_eq]
    simp [derivativeFamilyNormSq_def]
  add_mem' {x y} hx hy := by
    refine (ae_periodic_and_lt_top_congr (AEEqFun.coeFn_add x y)).2
      ⟨fun a ha ↦ (hx.1 a ha).add (hy.1 a ha), ?_⟩
    exact sobolevNormSq_add_lt_top x.aestronglyMeasurable y.aestronglyMeasurable hx.2 hy.2
  smul_mem' c x hx := by
    have hsmul : ⇑(c • x) =ᵐ[volume] fun z ↦ c * x z := AEEqFun.coeFn_smul c x
    exact (ae_periodic_and_lt_top_congr hsmul).2
      ⟨fun a ha ↦ (hx.1 a ha).const_smul c, sobolevNormSq_const_mul_lt_top hx.2 c⟩

/-- **Membership in `Hᵏ_Λ`**, for any fundamental domain: almost everywhere periodicity and
finiteness of the mixed Sobolev norm. -/
theorem mem_sobolevSpace_iff_ae (hF : IsAddFundamentalDomain Λ F volume)
    {x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ} :
    x ∈ sobolevSpace Λ k ↔
      (∀ a ∈ Λ, (fun y ↦ x (y + a)) =ᵐ[volume] x) ∧ sobolevNormSq F k x < ⊤ :=
  and_congr_right fun h ↦ by
    have : Countable Λ := countable_of_Lindelof_of_discrete
    rw [(isAddFundamentalDomain_fundamentalDomain Λ).sobolevNormSq_eq hF h]

/-- Elements of `Hᵏ_Λ` that agree almost everywhere are equal. -/
@[ext]
theorem sobolevSpace.ext {x y : sobolevSpace Λ k}
    (h : (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)) : x = y :=
  Subtype.ext (AEEqFun.ext h)

/-- An element of `Hᵏ_Λ` is almost everywhere periodic. -/
theorem ae_periodic (x : sobolevSpace Λ k) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Λ) :
    (fun y ↦ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (y + a)) =ᵐ[volume]
      (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) :=
  x.property.1 a ha

/-- An element of `Hᵏ_Λ` has weak derivatives through order `k` on the whole covering space. -/
theorem exists_isWeakDerivFamily (x : sobolevSpace Λ k) :
    ∃ g, IsWeakDerivFamily k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) g :=
  (sobolevNormSq_lt_top_iff.1 x.property.2).imp fun _ ↦ And.left

/-- The weak derivatives through order `k` of an element of `Hᵏ_Λ` are square integrable over every
fundamental domain. -/
theorem memLp_of_isWeakDerivFamily (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ k)
    (hg : IsWeakDerivFamily k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) g) {α : Fin n → ℕ}
    (hα : ∑ j, α j ≤ k) : MemLp (g α) 2 (volume.restrict F) := by
  refine (hg.derivativeFamilyNormSq_lt_top_iff (AEEqFun.aestronglyMeasurable _)).1 ?_ α hα
  rw [← hg.sobolevNormSq_eq]
  exact ((mem_sobolevSpace_iff_ae hF).1 x.property).2

/-- The class of a function in `Hᵏ_Λ`: it is enough to have almost everywhere periodicity and
finite mixed Sobolev norm over some fundamental domain. -/
theorem mk_mem_sobolevSpace (hF : IsAddFundamentalDomain Λ F volume)
    (hu : AEStronglyMeasurable u volume) (hper : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[volume] u)
    (hn : sobolevNormSq F k u < ⊤) : AEEqFun.mk u hu ∈ sobolevSpace Λ k :=
  (mem_sobolevSpace_iff_ae hF).2
    ((ae_periodic_and_lt_top_congr (AEEqFun.coeFn_mk u hu)).2 ⟨hper, hn⟩)

/-- The element of `Hᵏ_Λ` given by a mixed Sobolev function. -/
noncomputable def MemSobolev.toSobolevSpace (hF : IsAddFundamentalDomain Λ F volume)
    (hu : MemSobolev Λ (sobolevNormSq F k) u) : sobolevSpace Λ k :=
  ⟨AEEqFun.mk u hu.aestronglyMeasurable,
    mk_mem_sobolevSpace hF hu.aestronglyMeasurable (fun _ ha ↦ .of_forall (hu.periodic ha))
      hu.lt_top⟩

/-- The element of `Hᵏ_Λ` given by `u` is the class of `u`. -/
theorem MemSobolev.coeFn_toSobolevSpace (hF : IsAddFundamentalDomain Λ F volume)
    (hu : MemSobolev Λ (sobolevNormSq F k) u) :
    ((hu.toSobolevSpace hF : sobolevSpace Λ k) : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      =ᵐ[volume] u :=
  AEEqFun.coeFn_mk _ _

/-- The element of `Hᵏ_Λ` given by a sum of mixed Sobolev functions is the sum of their elements. -/
theorem MemSobolev.toSobolevSpace_add (hF : IsAddFundamentalDomain Λ F volume)
    (hu : MemSobolev Λ (sobolevNormSq F k) u) (hv : MemSobolev Λ (sobolevNormSq F k) v) :
    (hu.add hv).toSobolevSpace hF = hu.toSobolevSpace hF + hv.toSobolevSpace hF :=
  sobolevSpace.ext <| ((hu.add hv).coeFn_toSobolevSpace hF).trans <|
    ((hu.coeFn_toSobolevSpace hF).add (hv.coeFn_toSobolevSpace hF)).symm.trans
      (AEEqFun.coeFn_add _ _).symm

/-- The element of `Hᵏ_Λ` given by a constant multiple of a mixed Sobolev function is the multiple
of its element. -/
theorem MemSobolev.toSobolevSpace_const_mul (hF : IsAddFundamentalDomain Λ F volume)
    (hu : MemSobolev Λ (sobolevNormSq F k) u) (c : ℝ) :
    (hu.const_mul c).toSobolevSpace hF = c • hu.toSobolevSpace hF :=
  sobolevSpace.ext <| ((hu.const_mul c).coeFn_toSobolevSpace hF).trans <|
    ((hu.coeFn_toSobolevSpace hF).const_smul c).symm.trans (AEEqFun.coeFn_smul _ _).symm

/-- **Every element of `Hᵏ_Λ` is the class of a mixed Sobolev function**, periodic at every
point. -/
theorem exists_memSobolev_toSobolevSpace_eq (hF : IsAddFundamentalDomain Λ F volume)
    (x : sobolevSpace Λ k) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemSobolev Λ (sobolevNormSq F k) u),
      hu.toSobolevSpace hF = x := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨u, hinv, hu⟩ := hF.exists_invariant_ae_eq
    (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic x ha)
  have hper (a) (ha : a ∈ Λ) : Periodic u a := fun y ↦ by
    simpa only [AddSubgroup.vadd_def, vadd_eq_add, add_comm] using hinv ⟨a, ha⟩ y
  have hum : AEStronglyMeasurable u :=
    (AEEqFun.aestronglyMeasurable (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)).congr hu.symm
  have hL2 : MemLp u 2 (volume.restrict F) := by
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    have h0 := memLp_of_isWeakDerivFamily hF x hg (α := 0) (by simp)
    rw [hg.zero_eq] at h0
    exact h0.ae_eq (ae_restrict_of_ae hu.symm)
  have hmem : MemSobolev Λ (sobolevNormSq F k) u :=
    .intro hper (hF.memLpLoc hum (fun a ↦ .of_forall (hinv a)) two_ne_zero ENNReal.ofNat_ne_top
      hL2)
      (by rw [sobolevNormSq_congr_ae hu]; exact ((mem_sobolevSpace_iff_ae hF).1 x.property).2)
  exact ⟨u, hmem, sobolevSpace.ext ((hmem.coeFn_toSobolevSpace hF).trans hu)⟩

/-- **Membership in `Hᵏ_Λ`**, for any fundamental domain: the space consists of the classes of mixed
Sobolev functions. -/
theorem mem_sobolevSpace_iff (hF : IsAddFundamentalDomain Λ F volume)
    {x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ} :
    x ∈ sobolevSpace Λ k ↔ ∃ u, MemSobolev Λ (sobolevNormSq F k) u ∧ u =ᵐ[volume] x := by
  constructor
  · intro hx
    obtain ⟨u, hu, h⟩ := exists_memSobolev_toSobolevSpace_eq hF ⟨x, hx⟩
    exact ⟨u, hu, (hu.coeFn_toSobolevSpace hF).symm.trans (.of_eq (by rw [h]))⟩
  · rintro ⟨u, hu, h⟩
    have hx : x = hu.toSobolevSpace hF :=
      AEEqFun.ext (h.symm.trans (hu.coeFn_toSobolevSpace hF).symm)
    exact hx ▸ (hu.toSobolevSpace hF).property

/-! ### The inner product -/

variable (Λ k) in
/-- The Hilbert space of families of square integrable functions on the chosen fundamental domain,
indexed by the multi-indices of order at most `k`. -/
private abbrev Jet : Type :=
  PiLp 2 fun _ : multiIndicesLE (Fin n) k ↦ Lp ℝ 2 (volume.restrict (fundamentalDomain Λ))

private noncomputable def jetFun (x : sobolevSpace Λ k) : Jet Λ k :=
  WithLp.toLp 2 fun α ↦ (memLp_of_isWeakDerivFamily (isAddFundamentalDomain_fundamentalDomain Λ) x
    (exists_isWeakDerivFamily x).choose_spec (mem_multiIndicesLE.1 α.property)).toLp

/-- The components of `jetFun x` are given by any family of weak derivatives of any representative
of `x`. -/
private theorem jetFun_ae_eq {x : sobolevSpace Λ k} (hg : IsWeakDerivFamily k u g)
    (hu : u =ᵐ[volume] (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)) (α : multiIndicesLE (Fin n) k) :
    jetFun x α =ᵐ[volume.restrict (fundamentalDomain Λ)] g α := by
  refine (MemLp.coeFn_toLp (memLp_of_isWeakDerivFamily
    (isAddFundamentalDomain_fundamentalDomain Λ) x (exists_isWeakDerivFamily x).choose_spec
    (mem_multiIndicesLE.1 α.property))).trans (ae_restrict_of_ae ?_)
  exact (exists_isWeakDerivFamily x).choose_spec.ae_eq_of_ae_eq hg hu.symm α
    (mem_multiIndicesLE.1 α.property)

variable (Λ k) in
/-- The weak derivatives of an element of `Hᵏ_Λ`, restricted to the chosen fundamental domain. -/
private noncomputable def jet : sobolevSpace Λ k →ₗ[ℝ] Jet Λ k where
  toFun := jetFun
  map_add' x y := by
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    obtain ⟨h, hh⟩ := exists_isWeakDerivFamily y
    refine PiLp.ext fun α ↦ Lp.ext ?_
    filter_upwards [jetFun_ae_eq (x := x + y) (hg.add hh) (AEEqFun.coeFn_add x.val y.val).symm α,
      jetFun_ae_eq hg .rfl α, jetFun_ae_eq hh .rfl α, Lp.coeFn_add (jetFun x α) (jetFun y α)]
      with z h₁ h₂ h₃ h₄
    rw [h₁, PiLp.add_apply, h₄, Pi.add_apply, Pi.add_apply, Pi.add_apply, h₂, h₃]
  map_smul' c x := by
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    refine PiLp.ext fun α ↦ Lp.ext ?_
    filter_upwards [jetFun_ae_eq (x := c • x) (hg.const_mul c) (AEEqFun.coeFn_smul c x.val).symm α,
      jetFun_ae_eq hg .rfl α, Lp.coeFn_smul c (jetFun x α)] with z h₁ h₂ h₃
    rw [h₁, RingHom.id_apply, PiLp.smul_apply, h₃, Pi.smul_apply, h₂, smul_eq_mul]

private theorem jet_ae_eq {x : sobolevSpace Λ k} (hg : IsWeakDerivFamily k u g)
    (hu : u =ᵐ[volume] (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)) (α : multiIndicesLE (Fin n) k) :
    jet Λ k x α =ᵐ[volume.restrict (fundamentalDomain Λ)] g α :=
  jetFun_ae_eq hg hu α

private theorem jet_injective : Injective (jet Λ k) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ sobolevSpace.ext ?_
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  have h0 := jet_ae_eq hg .rfl ⟨0, zero_mem_multiIndicesLE k⟩
  rw [hx] at h0
  have hzero : (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      =ᵐ[volume.restrict (fundamentalDomain Λ)] fun _ ↦ 0 := by
    filter_upwards [h0, Lp.coeFn_zero ℝ 2 (volume.restrict (fundamentalDomain Λ))] with z h₁ h₂
    rw [← hg.zero_eq, ← h₁, PiLp.zero_apply, h₂, Pi.zero_apply]
  exact ((isAddFundamentalDomain_fundamentalDomain Λ).ae_eq_of_ae_eq_restrict
    (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic x ha) (fun _ ↦ .rfl) hzero).trans
    AEEqFun.coeFn_zero.symm

variable (Λ k) in
/-- The inner product of `Hᵏ_Λ`: the sum over the multi-indices `α` of order at most `k` of the `L²`
inner products of the derivatives `∂^α` over a fundamental domain. It does not depend on the choice
of the fundamental domain, see `inner_eq_sum_setIntegral`. -/
@[instance_reducible]
noncomputable def innerProductCore : InnerProductSpace.Core ℝ (sobolevSpace Λ k) :=
  -- The inner product is induced by the private map `jet Λ k` into an `L²` space. The body of this
  -- definition is not exposed, while that of an instance would be and could not mention `jet`.
  letI := NormedAddCommGroup.induced _ _ (jet Λ k) jet_injective
  letI := InnerProductSpace.induced (jet Λ k)
  InnerProductSpace.toCore

noncomputable instance instNormedAddCommGroupSobolevSpace : NormedAddCommGroup (sobolevSpace Λ k) :=
  (innerProductCore Λ k).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceSobolevSpace :
    InnerProductSpace ℝ (sobolevSpace Λ k) :=
  .ofCore (innerProductCore Λ k).toCore

private theorem inner_jet (x y : sobolevSpace Λ k) : ⟪jet Λ k x, jet Λ k y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (inner_induced_eq x y (jet Λ k)).symm

private theorem norm_jet (x : sobolevSpace Λ k) : ‖jet Λ k x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_real_inner, @norm_eq_sqrt_real_inner (x := x), inner_jet]

/-- **The inner product of `Hᵏ_Λ`**, for any weak derivative families and any fundamental domain. -/
theorem inner_eq_sum_setIntegral (hF : IsAddFundamentalDomain Λ F volume) {x y : sobolevSpace Λ k}
    (hg : IsWeakDerivFamily k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) g)
    (hh : IsWeakDerivFamily k (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) h) :
    ⟪x, y⟫_ℝ = ∑ m ∈ Finset.range (k + 1), ∑ α ∈ Finset.Nat.antidiagonalTuple n m,
      ∫ z in F, g α z * h α z := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  rw [← inner_jet, PiLp.inner_apply, ← sum_multiIndicesLE_eq_sum_antidiagonalTuple,
    ← Finset.sum_coe_sort (multiIndicesLE (Fin n) k) fun α ↦ ∫ z in F, g α z * h α z]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα := mem_multiIndicesLE.1 α.property
  rw [L2.inner_def, ← (isAddFundamentalDomain_fundamentalDomain Λ).setIntegral_eq_of_ae hF
    (f := fun z ↦ g α z * h α z)]
  · refine integral_congr_ae ?_
    filter_upwards [jet_ae_eq hg .rfl α, jet_ae_eq hh .rfl α] with z h₁ h₂
    rw [h₁, h₂, Real.inner_apply]
  · exact fun a ↦ (Λ.forall_vadd_ae_eq_iff.2
      (fun _ hb ↦ hg.comp_add_right_ae_eq (ae_periodic x hb) hα) a).mul
      (Λ.forall_vadd_ae_eq_iff.2 (fun _ hb ↦ hh.comp_add_right_ae_eq (ae_periodic y hb) hα) a)

/-- The inner product of `H⁰_Λ` is the `L²` inner product over any fundamental domain. -/
theorem inner_eq_setIntegral (hF : IsAddFundamentalDomain Λ F volume) (x y : sobolevSpace Λ 0) :
    ⟪x, y⟫_ℝ = ∫ z in F, (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z *
      (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  obtain ⟨h, hh⟩ := exists_isWeakDerivFamily y
  rw [inner_eq_sum_setIntegral hF hg hh]
  simp [Finset.Nat.antidiagonalTuple_zero_right, hg.zero_eq, hh.zero_eq]

/-- **The norm of `Hᵏ_Λ`** is the mixed Sobolev norm over any fundamental domain. -/
theorem eNorm_sq_eq_sobolevNormSq (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ k) :
    ‖x‖ₑ ^ 2 = sobolevNormSq F k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  rw [(isAddFundamentalDomain_fundamentalDomain Λ).sobolevNormSq_eq hF
    (fun _ ha ↦ ae_periodic x ha) |>.symm, hg.sobolevNormSq_eq, derivativeFamilyNormSq_def,
    ← sum_multiIndicesLE_eq_sum_antidiagonalTuple,
    ← Finset.sum_coe_sort (multiIndicesLE (Fin n) k)
      fun α ↦ ∫⁻ z in fundamentalDomain Λ, ‖g α z‖ₑ ^ 2]
  rw [← ofReal_norm, ← norm_jet, ofReal_norm, PiLp.eNorm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Lp.eNorm_def, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [jet_ae_eq hg .rfl α] with z hz
  rw [hz]

/-- **The norm of `H⁰_Λ`** is the `L²` norm over any fundamental domain. -/
theorem eNorm_eq_eLpNorm (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ 0) :
    ‖x‖ₑ = eLpNorm (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) 2 (volume.restrict F) := by
  rw [← (ENNReal.pow_right_strictMono two_ne_zero).injective.eq_iff, eNorm_sq_eq_sobolevNormSq hF,
    sobolevNormSq_zero,
    eLpNorm_two_sq_eq_lintegral (AEEqFun.aestronglyMeasurable _).restrict]

/-- The real form of `eNorm_sq_eq_sobolevNormSq`. -/
theorem norm_sq_eq_toReal_sobolevNormSq (hF : IsAddFundamentalDomain Λ F volume)
    (x : sobolevSpace Λ k) :
    ‖x‖ ^ 2 = (sobolevNormSq F k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)).toReal := by
  rw [← eNorm_sq_eq_sobolevNormSq hF, ENNReal.toReal_pow, toReal_eNorm]

/-- The norm of the element of `Hᵏ_Λ` given by a mixed Sobolev function `u`. -/
@[simp]
theorem MemSobolev.eNorm_toSobolevSpace_sq (hF : IsAddFundamentalDomain Λ F volume)
    (hu : MemSobolev Λ (sobolevNormSq F k) u) :
    ‖(hu.toSobolevSpace hF : sobolevSpace Λ k)‖ₑ ^ 2 = sobolevNormSq F k u := by
  rw [eNorm_sq_eq_sobolevNormSq hF, sobolevNormSq_congr_ae (hu.coeFn_toSobolevSpace hF)]

/-! ### Completeness -/

/-- If the restrictions to the fundamental domain of the weak derivatives of `x m` converge in `L²`,
then the derivatives themselves converge in `L¹` on compact sets to any periodic extension of the
limit. -/
private theorem tendsto_lintegral_enorm_sub {x : ℕ → sobolevSpace Λ k} {H : Jet Λ k}
    (hx : Tendsto (fun m ↦ jet Λ k (x m)) atTop (𝓝 H))
    {g : ℕ → (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ m, IsWeakDerivFamily k (x m : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (g m))
    (α : multiIndicesLE (Fin n) k) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : AEStronglyMeasurable f)
    (hper : ∀ a ∈ Λ, (fun y ↦ f (y + a)) =ᵐ[volume] f)
    (hfH : f =ᵐ[volume.restrict (fundamentalDomain Λ)] H α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    Tendsto (fun m ↦ ∫⁻ z in K, ‖g m α z - f z‖ₑ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hle⟩ := (isAddFundamentalDomain_fundamentalDomain Λ).exists_eLpNorm_restrict_le
    (E := ℝ) hK one_le_two ENNReal.ofNat_ne_top
  have hgm (m) : AEStronglyMeasurable (g m α) :=
    (hg m).aestronglyMeasurable (AEEqFun.aestronglyMeasurable _) α (mem_multiIndicesLE.1 α.property)
  have hnorm (m) : eLpNorm (g m α - f) 2 (volume.restrict (fundamentalDomain Λ)) =
      ‖jet Λ k (x m) α - H α‖ₑ := by
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [jet_ae_eq (hg m) .rfl α, hfH, Lp.coeFn_sub (jet Λ k (x m) α) (H α)]
      with z h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, Pi.sub_apply, h₁, h₂]
  have hlim : Tendsto (fun m ↦ C * ‖jet Λ k (x m) α - H α‖ₑ) atTop (𝓝 0) := by
    have h := tendsto_iff_eNorm_sub_tendsto_zero.1
      (((PiLp.continuous_apply 2 _ α).tendsto H).comp hx)
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun m ↦ ?_
  refine lintegral_eNorm_le_eLpNorm_one.trans
    ((hle _ ((hgm m).sub hfm) (Λ.forall_vadd_ae_eq_iff.2 fun a ha ↦ ?_)).trans (by rw [hnorm]))
  exact ((hg m).comp_add_right_ae_eq (ae_periodic (x m) ha) (mem_multiIndicesLE.1 α.property)).sub
    (hper a ha)

/-- The range of `jet` is sequentially closed. -/
private theorem exists_jet_eq_of_tendsto {x : ℕ → sobolevSpace Λ k} {H : Jet Λ k}
    (hx : Tendsto (fun m ↦ jet Λ k (x m)) atTop (𝓝 H)) : ∃ y, jet Λ k y = H := by
  classical
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hD := isAddFundamentalDomain_fundamentalDomain Λ
  -- Extend the components of the limit to periodic functions `f α` on the covering space.
  have hex (α : Fin n → ℕ) : ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ (a : Λ) y, f (a +ᵥ y) = f y) ∧ MemLp f 2 (volume.restrict (fundamentalDomain Λ)) ∧
        ∀ hα : α ∈ multiIndicesLE (Fin n) k,
          f =ᵐ[volume.restrict (fundamentalDomain Λ)] H ⟨α, hα⟩ := by
    by_cases hα : α ∈ multiIndicesLE (Fin n) k
    · obtain ⟨f, hinv, hf⟩ := hD.exists_invariant_ae_eq_restrict (H ⟨α, hα⟩)
      exact ⟨f, hinv, (Lp.memLp (H ⟨α, hα⟩)).ae_eq hf.symm, fun _ ↦ hf⟩
    · exact ⟨0, fun _ _ ↦ rfl, .zero, fun h ↦ absurd h hα⟩
  choose f hinv hfL hfH using hex
  have hper (α) (a) (ha : a ∈ Λ) : (fun y ↦ f α (y + a)) =ᵐ[volume] f α := .of_forall fun y ↦ by
    simpa only [AddSubgroup.vadd_def, vadd_eq_add, add_comm] using hinv α ⟨a, ha⟩ y
  have hfm (α) : AEStronglyMeasurable (f α) :=
    hD.aestronglyMeasurable_of_restrict (hinv α) (hfL α).aestronglyMeasurable
  have hfint (α) : LocallyIntegrable (f α) := locallyIntegrableOn_univ.1
    ((hD.memLpLoc (hfm α) (fun a ↦ .of_forall (hinv α a)) two_ne_zero ENNReal.ofNat_ne_top
      (hfL α)).locallyIntegrableOn one_le_two
      isOpen_univ.isLocallyClosed)
  choose g hg using fun m ↦ exists_isWeakDerivFamily (x m)
  -- The derivatives converge on compact sets, so the `f α` are the weak derivatives of `f 0`.
  have hfam : IsWeakDerivFamily k (f 0) f :=
    .of_tendsto_lintegral_enorm_sub hg (fun α _ ↦ hfint α)
    fun α hα K hK ↦ tendsto_lintegral_enorm_sub hx hg ⟨α, mem_multiIndicesLE.2 hα⟩ (hfm α) (hper α)
      (hfH α _) hK
  have hn : sobolevNormSq (fundamentalDomain Λ) k (f 0) < ⊤ := by
    rw [hfam.sobolevNormSq_eq, hfam.derivativeFamilyNormSq_lt_top_iff (hfm 0)]
    exact fun α _ ↦ hfL α
  exact ⟨⟨_, mk_mem_sobolevSpace hD (hfm 0) (hper 0) hn⟩, PiLp.ext fun α ↦ Lp.ext <|
    (jet_ae_eq hfam (AEEqFun.coeFn_mk _ _).symm α).trans (hfH α α.property)⟩

/-- **`Hᵏ_Λ` is complete**, so it is a real Hilbert space. -/
instance instCompleteSpaceSobolevSpace : CompleteSpace (sobolevSpace Λ k) := by
  have hiso : Isometry (jet Λ k) := AddMonoidHomClass.isometry_of_norm _ norm_jet
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hx)
  obtain ⟨y, rfl⟩ := exists_jet_eq_of_tendsto hH
  exact ⟨y, hiso.isEmbedding.tendsto_nhds_iff.2 hH⟩

/-! ### Vector-valued functions -/

variable (Λ k) in
/-- **The mixed Sobolev space of maps to `ℝᴺ`**, whose norm is the Euclidean norm of the norms of
the coordinates. -/
abbrev sobolevSpaceVec (N : ℕ) : Type :=
  PiLp 2 fun _ : Fin N ↦ sobolevSpace Λ k

/-- The norm of `sobolevSpaceVec` is the mixed Sobolev norm `sobolevNormSqVec` over any fundamental
domain. -/
theorem eNorm_sq_eq_sobolevNormSqVec {N : ℕ} (hF : IsAddFundamentalDomain Λ F volume)
    (x : sobolevSpaceVec Λ k N) :
    ‖x‖ₑ ^ 2 = sobolevNormSqVec F k
      fun z j ↦ (x j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  simp only [sobolevNormSqVec_def, PiLp.eNorm_sq_eq_of_L2, eNorm_sq_eq_sobolevNormSq hF]

section ToSobolevSpaceVec

variable {N : ℕ} {w w' : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}

/-- The element of `sobolevSpaceVec Λ k N` given by a mixed Sobolev field: its components are the
elements of `Hᵏ_Λ` given by the coordinates of the field. -/
noncomputable def MemSobolev.toSobolevSpaceVec (hF : IsAddFundamentalDomain Λ F volume)
    (hw : MemSobolev Λ (sobolevNormSqVec F k) w) : sobolevSpaceVec Λ k N :=
  WithLp.toLp 2 fun j ↦ (memSobolev_sobolevNormSqVec_iff.1 hw j).toSobolevSpace hF

/-- The components of the element given by a mixed Sobolev field. -/
@[simp]
theorem MemSobolev.toSobolevSpaceVec_apply (hF : IsAddFundamentalDomain Λ F volume)
    (hw : MemSobolev Λ (sobolevNormSqVec F k) w) (j : Fin N) :
    (hw.toSobolevSpaceVec hF : sobolevSpaceVec Λ k N) j =
      (memSobolev_sobolevNormSqVec_iff.1 hw j).toSobolevSpace hF :=
  (rfl)

/-- The components of the element given by a mixed Sobolev field are the classes of its
coordinates. -/
theorem MemSobolev.coeFn_toSobolevSpaceVec (hF : IsAddFundamentalDomain Λ F volume)
    (hw : MemSobolev Λ (sobolevNormSqVec F k) w) (j : Fin N) :
    (((hw.toSobolevSpaceVec hF : sobolevSpaceVec Λ k N) j : sobolevSpace Λ k) :
      EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] fun x ↦ w x j := by
  rw [hw.toSobolevSpaceVec_apply hF]
  exact MemSobolev.coeFn_toSobolevSpace hF _

/-- The element given by a sum of mixed Sobolev fields is the sum of their elements. -/
theorem MemSobolev.toSobolevSpaceVec_add (hF : IsAddFundamentalDomain Λ F volume)
    (hw : MemSobolev Λ (sobolevNormSqVec F k) w) (hw' : MemSobolev Λ (sobolevNormSqVec F k) w') :
    (hw.vec_add hw').toSobolevSpaceVec hF = hw.toSobolevSpaceVec hF + hw'.toSobolevSpaceVec hF :=
  PiLp.ext fun j ↦ by
    simpa only [PiLp.add_apply, toSobolevSpaceVec_apply] using
      MemSobolev.toSobolevSpace_add hF (memSobolev_sobolevNormSqVec_iff.1 hw j)
        (memSobolev_sobolevNormSqVec_iff.1 hw' j)

/-- The element given by a constant multiple of a mixed Sobolev field is the multiple of its
element. -/
theorem MemSobolev.toSobolevSpaceVec_const_smul (hF : IsAddFundamentalDomain Λ F volume)
    (hw : MemSobolev Λ (sobolevNormSqVec F k) w) (c : ℝ) :
    (hw.vec_const_smul c).toSobolevSpaceVec hF = c • hw.toSobolevSpaceVec hF :=
  PiLp.ext fun j ↦ by
    simpa only [PiLp.smul_apply, toSobolevSpaceVec_apply] using
      MemSobolev.toSobolevSpace_const_mul hF (memSobolev_sobolevNormSqVec_iff.1 hw j) c

/-- The norm of the element given by a mixed Sobolev field `w`. -/
@[simp]
theorem MemSobolev.eNorm_toSobolevSpaceVec_sq (hF : IsAddFundamentalDomain Λ F volume)
    (hw : MemSobolev Λ (sobolevNormSqVec F k) w) :
    ‖(hw.toSobolevSpaceVec hF : sobolevSpaceVec Λ k N)‖ₑ ^ 2 = sobolevNormSqVec F k w := by
  simp only [PiLp.eNorm_sq_eq_of_L2, toSobolevSpaceVec_apply, eNorm_toSobolevSpace_sq,
    sobolevNormSqVec_def]

/-- **Every element of `sobolevSpaceVec Λ k N` is given by a mixed Sobolev field**, periodic at
every point. -/
theorem exists_memSobolev_toSobolevSpaceVec_eq (hF : IsAddFundamentalDomain Λ F volume)
    (x : sobolevSpaceVec Λ k N) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) (hw : MemSobolev Λ (sobolevNormSqVec F k) w),
      hw.toSobolevSpaceVec hF = x := by
  choose u hu hux using fun j ↦ exists_memSobolev_toSobolevSpace_eq hF (x j)
  exact ⟨fun z j ↦ u j z, memSobolev_sobolevNormSqVec_iff.2 hu, PiLp.ext fun j ↦ by
    rw [MemSobolev.toSobolevSpaceVec_apply, hux]⟩

end ToSobolevSpaceVec

end TauCeti.PartiallyPeriodicSobolev
