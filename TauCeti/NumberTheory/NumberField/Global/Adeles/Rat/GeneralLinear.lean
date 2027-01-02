/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Algebra.Units.Real
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.FundamentalDomain
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Compact.Powers
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.NormalizeDetScalar

/-!
# Rational points and unipotent radicals of `GLₙ` over the adeles of `ℚ`

Write `𝔸_f` for the finite adeles of `ℚ` and `ℤ̂` for the integral ones. This file is about the
group `GLₙ(ℝ) × GLₙ(𝔸_f)`, its subgroup `GLₙ(ℚ)` and its subgroups `N` of block unipotent matrices
`[[1, X], [0, 1]]`, for a partition of the indices into two sets. These are the unipotent radicals
of maximal parabolic subgroups, if both sets are nonempty. The group `GLₙ(ℚ)` is discrete. By strong
approximation, every element of `N` can be moved by a rational one to an element with bounded real
component and finite component in a given open subgroup. So the rational points of `N` are cocompact
in `N`.

The quotient of `GLₙ(ℝ) × GLₙ(𝔸_f)` by `GLₙ(ℚ)` has infinite volume for `n ≥ 1`, because of the
positive real scalars. The group `ℝ_{>0} GLₙ(ℚ)`, with the positive scalars in the real component,
is closed as well, and its elements in `N` are rational.

## Main definitions

* `TauCeti.AdelicGL.rationalSubgroup`: `GLₙ(ℚ)` as a subgroup of `GLₙ(ℝ) × GLₙ(𝔸_f)`.
* `TauCeti.AdelicGL.scaledRationalSubgroup`: the group `ℝ_{>0} GLₙ(ℚ)`.
* `TauCeti.AdelicGL.unipotentRadical`: the unipotent radical of the maximal parabolic subgroup for
  a partition of the indices into two sets.

## Main results

* `TauCeti.AdelicGL.exists_mul_mem_of_mem_unipotentRadical`: strong approximation for these
  unipotent radicals, with bounded real component.
* `TauCeti.AdelicGL.discreteTopology_rationalSubgroup` and
  `TauCeti.AdelicGL.compactSpace_quotient_unipotentRadical`: `GLₙ(ℚ)` is discrete, and its
  intersection with each of these unipotent radicals is cocompact there.
* `TauCeti.AdelicGL.isClosed_unipotentRadical`,
  `TauCeti.AdelicGL.locallyCompactSpace_unipotentRadical` and
  `TauCeti.AdelicGL.secondCountableTopology_unipotentRadical`: these unipotent radicals are closed,
  locally compact and second countable.
* `TauCeti.AdelicGL.isClosed_scaledRationalSubgroup`,
  `TauCeti.AdelicGL.scaledRationalSubgroup_inf_unipotentRadical`: `ℝ_{>0} GLₙ(ℚ)` is closed, and it
  has the same intersection with these unipotent radicals as `GLₙ(ℚ)`.
-/

public section

noncomputable section

open Matrix NumberField Set

namespace TauCeti

namespace AdelicGL

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### Rational points and unipotent radicals -/

variable (m) in
/-- The group `GLₙ(ℚ)`, embedded diagonally in `GLₙ(ℝ) × GLₙ(𝔸_f)`. -/
def rationalSubgroup : Subgroup (GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]) :=
  ((GeneralLinearGroup.map (algebraMap ℚ ℝ)).prod
    (GeneralLinearGroup.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]))).range

/-- The elements of `rationalSubgroup m` are the diagonal images of the rational matrices. -/
@[simp]
theorem mem_rationalSubgroup_iff {x : GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]} :
    x ∈ rationalSubgroup m ↔ ∃ γ : GL m ℚ, (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ,
      GeneralLinearGroup.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) γ) = x :=
  Iff.rfl

/-- The group of the matrices `[[1, X], [0, 1]]` in `GLₙ(ℝ) × GLₙ(𝔸_f)` with two diagonal blocks,
the first for the indices that satisfy `p` and the second for the others. If both occur, it is the
unipotent radical of a maximal parabolic subgroup. For the indices in `Fin n` and `p = (· < j)`,
where `j` is not the first index, these are the standard maximal parabolic subgroups. -/
def unipotentRadical (p : m → Prop) [DecidablePred p] : Subgroup (GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]) :=
  (unitriangularSubgroup (fun i ↦ decide (¬ p i)) ℝ).prod
    (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸ᶠ[ℤ, ℚ])

/-- Membership in `unipotentRadical p` is a condition on each component. -/
@[simp]
theorem mem_unipotentRadical_iff {p : m → Prop} [DecidablePred p] {x : GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]} :
    x ∈ unipotentRadical p ↔ x.1 ∈ unitriangularSubgroup (fun i ↦ decide (¬ p i)) ℝ ∧
      x.2 ∈ unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸ᶠ[ℤ, ℚ] :=
  Subgroup.mem_prod

/-! ### Approximation by rational matrices -/

/-- A pair of block unipotent matrices, one real and one finite adelic, can be translated by the
same rational block unipotent matrix to a real matrix with entries bounded by `max M 1` and a
matrix in the principal congruence subgroup of level `M` of `GLₙ(ℤ̂)`. -/
private theorem exists_map_mul_eq_integralGL {M : ℕ} (hM : M ≠ 0) {p : m → Prop} [DecidablePred p]
    {g : GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]} (hg : g ∈ unipotentRadical p) :
    ∃ γ ∈ rationalSubgroup m ⊓ unipotentRadical p,
      (∀ i j, |((γ * g).1 : Matrix m m ℝ) i j| ≤ max (M : ℝ) 1) ∧
        ∃ w ∈ (GeneralLinearGroup.map (n := m)
          (Ideal.Quotient.mk (completedIdeal ℚ (Ideal.span {(M : ℤ)})))).ker,
            integralGL ℚ m w = (γ * g).2 := by
  obtain ⟨g, g'⟩ := g
  obtain ⟨hg, hg'⟩ := mem_unipotentRadical_iff.1 hg
  have hU (R : Type) [CommRing R] (x : GL m R) :=
    mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL p (g := x)
  obtain ⟨X, rfl⟩ := (hU _ _).1 hg
  obtain ⟨Y, rfl⟩ := (hU _ _).1 hg'
  choose q hq z hz hzq using fun i j ↦
    GlobalNumberFields.exists_rat_add_mem_Ico_and_mem_span hM (X i j) (Y i j)
  refine ⟨_, ⟨⟨(Equiv.sumCompl p).reindexGL ℚ (upperBlockGL (.of q)), rfl⟩,
    mem_unipotentRadical_iff.2 ⟨(hU _ _).2 ⟨(Matrix.of q).map (algebraMap ℚ ℝ), by simp⟩,
      (hU _ _).2 ⟨(Matrix.of q).map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]), by simp⟩⟩⟩, fun i j ↦ ?_,
        (Equiv.sumCompl p).reindexGL _ (upperBlockGL (.of z)), ?_, ?_⟩
  · rw [Prod.fst_mul, MonoidHom.prod_apply, ← reindexGL_sumCompl_upperBlockGL_add_map,
      coe_reindexGL_sumCompl_upperBlockGL_apply]
    split_ifs with hlm
    · exact (abs_of_nonneg (hq _ _).1).trans_le ((hq _ _).2.le.trans (le_max_left _ _))
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · have h0 : (Matrix.of z).map (Ideal.Quotient.mk (completedIdeal ℚ (Ideal.span {(M : ℤ)}))) = 0 :=
      Matrix.ext fun i j ↦ by
        rw [completedIdeal_span_natCast]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hz i j)
    simp [MonoidHom.mem_ker, h0]
  · have h : (Matrix.of z).map (integralAdeles ℤ ℚ).val.toRingHom =
        Y + (Matrix.of q).map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) := Matrix.ext hzq
    rw [Prod.snd_mul, MonoidHom.prod_apply, ← reindexGL_sumCompl_upperBlockGL_add_map, ← h,
      integralGL_def]
    simp

/-- **Strong approximation for the unipotent radicals.** Let `J` be an open subgroup of
`GLₙ(𝔸_f)`. Every element of a unipotent radical `N = unipotentRadical p` of `GLₙ(ℝ) × GLₙ(𝔸_f)` has
a translate by a rational element of `N` whose real component has bounded entries, and whose finite
component lies in `GLₙ(ℤ̂)` and in the conjugate `κ J κ⁻¹`, for a given `κ` in `GLₙ(ℤ̂)`. The bound
depends only on `J`. -/
theorem exists_mul_mem_of_mem_unipotentRadical {J : Subgroup (GL m 𝔸ᶠ[ℤ, ℚ])}
    (hJ : IsOpen (J : Set (GL m 𝔸ᶠ[ℤ, ℚ]))) :
    ∃ L : ℝ, ∀ (p : m → Prop) [DecidablePred p], ∀ g ∈ unipotentRadical p,
      ∀ κ ∈ (integralGL (R := ℤ) ℚ m).range,
        ∃ γ ∈ rationalSubgroup m ⊓ unipotentRadical p, κ⁻¹ * (γ * g).2 * κ ∈ J ∧
          (γ * g).2 ∈ (integralGL (R := ℤ) ℚ m).range ∧
            ∀ i j, |((γ * g).1 : Matrix m m ℝ) i j| ≤ L := by
  obtain ⟨M, hM, hMJ⟩ :=
    (hasBasis_nhds_one_map_ker_integralGL_natCast (R := ℤ) ℚ m).mem_iff.1
      (hJ.mem_nhds J.one_mem)
  refine ⟨max M 1, fun p _ g hg ↦ ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨γ, hγ, hL, w, hw, hwγ⟩ := exists_map_mul_eq_integralGL hM hg
  refine ⟨γ, hγ, hMJ ⟨k⁻¹ * w * k, ?_, ?_⟩, ⟨w, hwγ⟩, hL⟩
  · -- the principal congruence subgroup is normal in `GLₙ(ℤ̂)`
    simpa using (MonoidHom.normal_ker _).conj_mem w hw k⁻¹
  · rw [map_mul, map_mul, map_inv, hwγ]

/-! ### Topology of the rational points and the unipotent radicals -/

/-- The unipotent radicals `unipotentRadical p` are closed. -/
theorem isClosed_unipotentRadical (p : m → Prop) [DecidablePred p] :
    IsClosed (unipotentRadical p : Set (GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ])) := by
  rw [unipotentRadical, Subgroup.coe_prod]
  exact (isClosed_unitriangularSubgroup _ _).prod (isClosed_unitriangularSubgroup _ _)

/-- The unipotent radicals `unipotentRadical p` are locally compact. -/
instance locallyCompactSpace_unipotentRadical (p : m → Prop) [DecidablePred p] :
    LocallyCompactSpace (unipotentRadical p) :=
  (isClosed_unipotentRadical p).locallyCompactSpace

/-- The unipotent radicals `unipotentRadical p` are second countable. -/
instance secondCountableTopology_unipotentRadical (p : m → Prop) [DecidablePred p] :
    SecondCountableTopology (unipotentRadical p) := by
  have : SecondCountableTopology (GL m 𝔸ᶠ[ℤ, ℚ]) := inferInstance
  have : SecondCountableTopology (GL m ℝ) := inferInstance
  infer_instance

/-- `GLₙ(ℚ)` is discrete in `GLₙ(ℝ) × GLₙ(𝔸_f)`. -/
instance discreteTopology_rationalSubgroup : DiscreteTopology (rationalSubgroup m) := by
  -- `GLₙ(ℚ)` is discrete in `GLₙ(𝔸)`, where the finite adeles are formed with `𝓞 ℚ`; the two groups
  -- are identified by a continuous isomorphism `e` of `ℝ × 𝔸_f` with `𝔸`
  let e : ℝ × 𝔸ᶠ[ℤ, ℚ] →+* AdeleRing (𝓞 ℚ) ℚ := (AdeleRing.ratEquiv (R := 𝓞 ℚ)).symm.toRingHom.comp
    ((RingHom.id ℝ).prodMap (finiteAdeleExtensionEquiv ℤ ℚ (𝓞 ℚ)).toRingEquiv.toRingHom)
  have he : Continuous e := AdeleRing.continuous_ratEquiv_symm.comp
    (continuous_id.prodMap (finiteAdeleExtensionEquiv ℤ ℚ (𝓞 ℚ)).continuous)
  have hinj : Function.Injective e := AdeleRing.ratEquiv.symm.injective.comp
    (Function.injective_id.prodMap (finiteAdeleExtensionEquiv ℤ ℚ (𝓞 ℚ)).injective)
  let S : Subgroup (GL m (AdeleRing (𝓞 ℚ) ℚ)) :=
    (GeneralLinearGroup.map (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ))).range
  have : DiscreteTopology (S : Set (GL m (AdeleRing (𝓞 ℚ) ℚ))) :=
    GlobalNumberFields.discreteTopology_range_generalLinearGroupMap ℚ
  refine .of_subset (.preimage_of_continuous_injective (S : Set (GL m (AdeleRing (𝓞 ℚ) ℚ)))
    (he.generalLinearGroup_map.comp GeneralLinearGroup.continuous_prodEquiv_symm)
    ((GeneralLinearGroup.map_injective hinj).comp
      (GeneralLinearGroup.prodEquiv m ℝ 𝔸ᶠ[ℤ, ℚ]).symm.injective)) ?_
  rintro _ ⟨γ, rfl⟩
  have h : (GeneralLinearGroup.prodEquiv m ℝ 𝔸ᶠ[ℤ, ℚ]).symm
      (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ,
        GeneralLinearGroup.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) γ) =
        GeneralLinearGroup.map ((algebraMap ℚ ℝ).prod (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ])) γ := by
    ext <;> simp
  refine ⟨γ, ?_⟩
  rw [MonoidHom.prod_apply, Function.comp_apply, h]
  -- there is at most one ring homomorphism from `ℚ` to a given ring
  have hℚ : e.comp ((algebraMap ℚ ℝ).prod (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ])) =
      algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) :=
    Subsingleton.elim _ _
  rw [← hℚ, GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

/-- The rational points of `unipotentRadical p` are cocompact. -/
instance compactSpace_quotient_unipotentRadical (p : m → Prop) [DecidablePred p] :
    CompactSpace (unipotentRadical p ⧸ (rationalSubgroup m).subgroupOf (unipotentRadical p)) := by
  obtain ⟨L, hL⟩ := exists_mul_mem_of_mem_unipotentRadical (m := m) (J := ⊤) isOpen_univ
  have hK := (GeneralLinearGroup.isCompact_setOf_abs_apply_le_and_le_abs_det (ι := m) L
    one_pos).prod (isCompact_range_integralGL (R := ℤ) ℚ m)
  have hC := (isClosed_unipotentRadical p).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  refine QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ hC
    (eq_univ_of_forall fun g ↦ ?_)
  obtain ⟨γ, hγ, -, h2, h1⟩ := hL p g g.property 1 (one_mem _)
  let δ : unipotentRadical p := ⟨γ, hγ.2⟩
  have hδ : δ ∈ (rationalSubgroup m).subgroupOf (unipotentRadical p) := hγ.1
  have hdet := ((mem_unitriangularSubgroup _).1
    (mem_unipotentRadical_iff.1 (δ * g).property).1).det_eq_one
  exact mem_mul.2 ⟨δ⁻¹, inv_mem hδ, δ * g,
    ⟨⟨h1, (abs_one.symm.trans (congrArg abs hdet.symm)).le⟩, h2⟩, inv_mul_cancel_left δ g⟩

/-! ### Rational points and positive scalars -/

variable (m) in
/-- The group `ℝ_{>0} GLₙ(ℚ)`: the products of a matrix in `GLₙ(ℚ)`, embedded diagonally in
`GLₙ(ℝ) × GLₙ(𝔸_f)`, and a positive scalar in the real component. -/
def scaledRationalSubgroup : Subgroup (GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]) :=
  rationalSubgroup m ⊔ (Units.posRealSubgroup (Matrix m m ℝ)).prod ⊥

theorem rationalSubgroup_le_scaledRationalSubgroup :
    rationalSubgroup m ≤ scaledRationalSubgroup m :=
  le_sup_left

theorem posRealSubgroup_prod_bot_le_scaledRationalSubgroup :
    (Units.posRealSubgroup (Matrix m m ℝ)).prod ⊥ ≤ scaledRationalSubgroup m :=
  le_sup_right

/-- The elements of `scaledRationalSubgroup m` are the pairs `(z γ, γ)`, for a rational matrix `γ`
and a positive real scalar `z`. -/
@[simp]
theorem mem_scaledRationalSubgroup_iff {x : GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]} :
    x ∈ scaledRationalSubgroup m ↔ ∃ γ : GL m ℚ, ∃ z ∈ Units.posRealSubgroup (Matrix m m ℝ),
      (z * GeneralLinearGroup.map (algebraMap ℚ ℝ) γ,
        GeneralLinearGroup.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) γ) = x := by
  have hA : (Units.posRealSubgroup (Matrix m m ℝ)).Normal :=
    Subgroup.normal_of_le_center Units.posRealSubgroup_le_center
  rw [scaledRationalSubgroup, sup_comm, Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨⟨z, w⟩, hzw, y, hy, rfl⟩
    obtain ⟨hz, hw⟩ := Subgroup.mem_prod.1 hzw
    obtain rfl : w = 1 := Subgroup.mem_bot.1 hw
    obtain ⟨γ, rfl⟩ := mem_rationalSubgroup_iff.1 hy
    exact ⟨γ, z, hz, by simp⟩
  · rintro ⟨γ, z, hz, rfl⟩
    exact ⟨(z, 1), Subgroup.mem_prod.2 ⟨hz, one_mem _⟩, _, mem_rationalSubgroup_iff.2 ⟨γ, rfl⟩,
      by simp⟩

/-- The elements of `ℝ_{>0} GLₙ(ℚ)` in a unipotent radical `unipotentRadical p` lie in `GLₙ(ℚ)`. -/
theorem scaledRationalSubgroup_inf_unipotentRadical (p : m → Prop) [DecidablePred p] :
    scaledRationalSubgroup m ⊓ unipotentRadical p = rationalSubgroup m ⊓ unipotentRadical p := by
  refine le_antisymm (fun x hx ↦ ⟨?_, hx.2⟩)
    (inf_le_inf_right _ rationalSubgroup_le_scaledRationalSubgroup)
  obtain ⟨γ, z, hz, rfl⟩ := mem_scaledRationalSubgroup_iff.1 hx.1
  obtain ⟨h₁, h₂⟩ := mem_unipotentRadical_iff.1 hx.2
  have hγ : (γ : Matrix m m ℚ).det = 1 :=
    FiniteAdeleRing.algebraMap_injective ℚ Int.not_isField <| by
      simpa [RingHom.map_det] using ((mem_unitriangularSubgroup _).1 h₂).det_eq_one
  have hz1 : (z : Matrix m m ℝ).det = 1 := by
    have h := ((mem_unitriangularSubgroup _).1 h₁).det_eq_one
    have hγ' : ((GeneralLinearGroup.map (algebraMap ℚ ℝ) γ : GL m ℝ) : Matrix m m ℝ).det = 1 := by
      simp [← RingHom.mapMatrix_apply, ← RingHom.map_det, hγ]
    rwa [Units.val_mul, det_mul, hγ', mul_one] at h
  exact ⟨γ, by
    simp [GeneralLinearGroup.eq_one_of_mem_posRealSubgroup_of_abs_det_eq_one hz
      (by rw [hz1, abs_one])]⟩

/-- The rational points of `unipotentRadical p` in `ℝ_{>0} GLₙ(ℚ)` and in `GLₙ(ℚ)` agree. -/
private theorem scaledRationalSubgroup_subgroupOf_unipotentRadical (p : m → Prop)
    [DecidablePred p] : (scaledRationalSubgroup m).subgroupOf (unipotentRadical p) =
      (rationalSubgroup m).subgroupOf (unipotentRadical p) := by
  rw [← Subgroup.inf_subgroupOf_right, scaledRationalSubgroup_inf_unipotentRadical,
    Subgroup.inf_subgroupOf_right]

/-- `ℝ_{>0} GLₙ(ℚ)` meets `unipotentRadical p` in a discrete subgroup. -/
instance discreteTopology_scaledRationalSubgroup_subgroupOf (p : m → Prop) [DecidablePred p] :
    DiscreteTopology ((scaledRationalSubgroup m).subgroupOf (unipotentRadical p)) := by
  rw [scaledRationalSubgroup_subgroupOf_unipotentRadical]
  infer_instance

/-- `ℝ_{>0} GLₙ(ℚ)` meets `unipotentRadical p` in a cocompact subgroup. -/
instance compactSpace_quotient_scaledRationalSubgroup_subgroupOf (p : m → Prop) [DecidablePred p] :
    CompactSpace (unipotentRadical p ⧸
      (scaledRationalSubgroup m).subgroupOf (unipotentRadical p)) := by
  rw [scaledRationalSubgroup_subgroupOf_unipotentRadical]
  infer_instance

/-- **`ℝ_{>0} GLₙ(ℚ)` is closed** in `GLₙ(ℝ) × GLₙ(𝔸_f)`. -/
instance isClosed_scaledRationalSubgroup :
    IsClosed (scaledRationalSubgroup m : Set (GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ])) := by
  -- On the open subgroup `U = GLₙ(ℝ) × GLₙ(ℤ̂)`, the elements of `ℝ_{>0} GLₙ(ℚ)` are the pairs
  -- `(z γ, γ)` with `γ` in `GLₙ(ℤ)`, so scaling the determinant to `±1` carries them into `GLₙ(ℚ)`.
  let U : Subgroup (GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]) := .prod ⊤ (integralGL (R := ℤ) ℚ m).range
  have hU : IsOpen (U : Set (GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ])) := by
    rw [Subgroup.coe_prod]
    exact isOpen_univ.prod (isOpen_range_integralGL ℚ m)
  let r (x : GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ]) := (GeneralLinearGroup.normalizeDetScalar x.1 * x.1, x.2)
  have hr : Continuous r :=
    ((GeneralLinearGroup.continuous_normalizeDetScalar.comp continuous_fst).mul
      continuous_fst).prodMk continuous_snd
  have hr' : IsClosed (r ⁻¹' rationalSubgroup m) :=
    (Subgroup.isClosed_of_discreteTopology (U := rationalSubgroup m)).preimage hr
  have hsub : (scaledRationalSubgroup m : Set (GL m ℝ × GL m 𝔸ᶠ[ℤ, ℚ])) ∩ U ⊆
      r ⁻¹' rationalSubgroup m := by
    rintro _ ⟨hx, hxU⟩
    obtain ⟨γ, z, hz, rfl⟩ := mem_scaledRationalSubgroup_iff.1 hx
    obtain ⟨δ, rfl⟩ := map_algebraMap_mem_range_integralGL_iff.1 (Subgroup.mem_prod.1 hxU).2
    set γ : GL m ℝ := GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (GeneralLinearGroup.map (algebraMap ℤ ℚ) δ) with hγ
    have hdet : |(γ : Matrix m m ℝ).det| = 1 := by
      have h : (γ : Matrix m m ℝ) = (δ : Matrix m m ℤ).map (Int.cast : ℤ → ℝ) := by ext; simp [hγ]
      rw [h, ← Int.cast_det, ← Int.cast_abs,
        Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 δ.isUnit), Int.cast_one]
    have h : GeneralLinearGroup.normalizeDetScalar (z * γ) = z⁻¹ :=
      GeneralLinearGroup.normalizeDetScalar_eq_of_mem_posRealSubgroup (inv_mem hz)
        (by rw [inv_mul_cancel_left, hdet])
    exact mem_rationalSubgroup_iff.2 ⟨GeneralLinearGroup.map (algebraMap ℤ ℚ) δ,
      Prod.ext (by simp only [r, h, inv_mul_cancel_left]; exact hγ.symm) rfl⟩
  refine Subgroup.isClosed_of_isLocallyClosedAt _ (one_mem _)
    (isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.2 ⟨_, hr', ?_⟩)
  filter_upwards [hU.mem_nhds U.one_mem] with x hxU
  refine ⟨fun hx ↦ hsub ⟨hx, hxU⟩, fun hx ↦ mem_scaledRationalSubgroup_iff.2 ?_⟩
  obtain ⟨δ, hδ⟩ := mem_rationalSubgroup_iff.1 hx
  obtain ⟨hδ₁, hδ₂⟩ := Prod.ext_iff.1 hδ
  exact ⟨δ, _, inv_mem (GeneralLinearGroup.normalizeDetScalar_mem_posRealSubgroup x.1),
    Prod.ext (inv_mul_eq_of_eq_mul hδ₁) hδ₂⟩

end AdelicGL

end TauCeti
