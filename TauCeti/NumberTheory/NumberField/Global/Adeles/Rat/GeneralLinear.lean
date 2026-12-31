/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.FundamentalDomain
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.CompactPowers

/-!
# Rational points and unipotent radicals of `GLₙ` over the adeles of `ℚ`

Write `𝔸_f` for the finite adeles of `ℚ` and `ℤ̂` for the integral ones. This file is about the
group `GLₙ(ℝ) × GLₙ(𝔸_f)`, its subgroup `GLₙ(ℚ)` and the unipotent radicals `N` of its standard
maximal parabolic subgroups. The group `GLₙ(ℚ)` is discrete. By strong approximation, every element
of `N` can be moved by a rational one to an element with bounded real component and finite component
in a given open subgroup. So the rational points of `N` are cocompact in `N`.

## Main definitions

* `TauCeti.AdelicGL.rationalSubgroup`: `GLₙ(ℚ)` as a subgroup of `GLₙ(ℝ) × GLₙ(𝔸_f)`.
* `TauCeti.AdelicGL.unipotentSubgroup`: the unipotent radicals of the standard maximal parabolic
  subgroups.

## Main results

* `TauCeti.AdelicGL.exists_mul_mem_of_mem_unipotentSubgroup`: strong approximation for these
  unipotent radicals, with bounded real component.
* `TauCeti.AdelicGL.discreteTopology_rationalSubgroup` and
  `TauCeti.AdelicGL.compactSpace_quotient_unipotentSubgroup`: `GLₙ(ℚ)` is discrete, and its
  intersection with each of these unipotent radicals is cocompact there.
* `TauCeti.AdelicGL.isClosed_unipotentSubgroup`,
  `TauCeti.AdelicGL.locallyCompactSpace_unipotentSubgroup` and
  `TauCeti.AdelicGL.secondCountableTopology_unipotentSubgroup`: these unipotent radicals are closed,
  locally compact and second countable.
-/

public section

noncomputable section

open Matrix NumberField Set

namespace TauCeti

namespace AdelicGL

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

local notation "𝔸f" => FiniteAdeleRing ℤ ℚ

variable {n : ℕ}

/-! ### Rational points and unipotent radicals -/

variable (n) in
/-- The group `GLₙ(ℚ)`, embedded diagonally in `GLₙ(ℝ) × GLₙ(𝔸_f)`. -/
def rationalSubgroup : Subgroup (GL (Fin n) ℝ × GL (Fin n) 𝔸f) :=
  ((GeneralLinearGroup.map (Rat.castHom ℝ)).prod
    (GeneralLinearGroup.map (algebraMap ℚ 𝔸f))).range

/-- The elements of `rationalSubgroup n` are the diagonal images of the rational matrices. -/
@[simp]
theorem mem_rationalSubgroup_iff {x : GL (Fin n) ℝ × GL (Fin n) 𝔸f} :
    x ∈ rationalSubgroup n ↔ ∃ γ : GL (Fin n) ℚ, (GeneralLinearGroup.map (Rat.castHom ℝ) γ,
      GeneralLinearGroup.map (algebraMap ℚ 𝔸f) γ) = x :=
  Iff.rfl

/-- The group of the matrices `[[1, X], [0, 1]]` in `GLₙ(ℝ) × GLₙ(𝔸_f)` with two diagonal blocks, of
which the second one starts at the index `j`. If `j` is not the first index, it is the unipotent
radical of a standard maximal parabolic subgroup, and all of these arise for a unique `j`. -/
def unipotentSubgroup (j : Fin n) : Subgroup (GL (Fin n) ℝ × GL (Fin n) 𝔸f) :=
  (unitriangularSubgroup (fun l ↦ decide (¬ l < j)) ℝ).prod
    (unitriangularSubgroup (fun l ↦ decide (¬ l < j)) 𝔸f)

/-- Membership in `unipotentSubgroup j` is a condition on each component. -/
@[simp]
theorem mem_unipotentSubgroup_iff {j : Fin n} {x : GL (Fin n) ℝ × GL (Fin n) 𝔸f} :
    x ∈ unipotentSubgroup j ↔ x.1 ∈ unitriangularSubgroup (fun l ↦ decide (¬ l < j)) ℝ ∧
      x.2 ∈ unitriangularSubgroup (fun l ↦ decide (¬ l < j)) 𝔸f :=
  Subgroup.mem_prod

/-! ### Approximation by rational matrices -/

/-- A pair of block unipotent matrices, one real and one finite adelic, can be translated by the
same rational block unipotent matrix to a real matrix with entries bounded by `max M 1` and a
matrix in the principal congruence subgroup of level `M` of `GLₙ(ℤ̂)`. -/
private theorem exists_map_mul_eq_integralGL {M : ℕ} (hM : M ≠ 0) {j : Fin n}
    {g : GL (Fin n) ℝ × GL (Fin n) 𝔸f} (hg : g ∈ unipotentSubgroup j) :
    ∃ γ ∈ rationalSubgroup n ⊓ unipotentSubgroup j,
      (∀ l m, |((γ * g).1 : Matrix (Fin n) (Fin n) ℝ) l m| ≤ max (M : ℝ) 1) ∧
        ∃ w ∈ (GeneralLinearGroup.map (n := Fin n)
          (Ideal.Quotient.mk (completedIdeal ℚ (Ideal.span {(M : ℤ)})))).ker,
            integralGL ℚ (Fin n) w = (γ * g).2 := by
  obtain ⟨g, g'⟩ := g
  obtain ⟨hg, hg'⟩ := mem_unipotentSubgroup_iff.1 hg
  have hU (R : Type) [CommRing R] (x : GL (Fin n) R) :=
    mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL (· < j) (g := x)
  obtain ⟨X, rfl⟩ := (hU _ _).1 hg
  obtain ⟨Y, rfl⟩ := (hU _ _).1 hg'
  choose q hq z hz hzq using fun l m ↦
    GlobalNumberFields.exists_rat_add_mem_Ico_and_mem_span hM (X l m) (Y l m)
  refine ⟨_, ⟨⟨(Equiv.sumCompl (· < j)).reindexGL ℚ (upperBlockGL (.of q)), rfl⟩,
    mem_unipotentSubgroup_iff.2 ⟨(hU _ _).2 ⟨(Matrix.of q).map (Rat.castHom ℝ), by simp⟩,
      (hU _ _).2 ⟨(Matrix.of q).map (algebraMap ℚ 𝔸f), by simp⟩⟩⟩, fun l m ↦ ?_,
        (Equiv.sumCompl (· < j)).reindexGL _ (upperBlockGL (.of z)), ?_, ?_⟩
  · rw [Prod.fst_mul, MonoidHom.prod_apply, ← reindexGL_sumCompl_upperBlockGL_add_map,
      coe_reindexGL_sumCompl_upperBlockGL_apply]
    split_ifs with hlm
    · exact (abs_of_nonneg (hq _ _).1).trans_le ((hq _ _).2.le.trans (le_max_left _ _))
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · have h0 : (Matrix.of z).map (Ideal.Quotient.mk (completedIdeal ℚ (Ideal.span {(M : ℤ)}))) = 0 :=
      Matrix.ext fun l m ↦ by
        rw [completedIdeal_span_natCast]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hz l m)
    simp [MonoidHom.mem_ker, h0]
  · have h : (Matrix.of z).map (integralAdeles ℤ ℚ).val.toRingHom =
        Y + (Matrix.of q).map (algebraMap ℚ 𝔸f) := Matrix.ext hzq
    rw [Prod.snd_mul, MonoidHom.prod_apply, ← reindexGL_sumCompl_upperBlockGL_add_map, ← h,
      integralGL_def]
    simp

/-- **Strong approximation for the unipotent radicals.** Let `J` be an open subgroup of
`GLₙ(𝔸_f)`. Every element of a standard unipotent radical `N` of `GLₙ(ℝ) × GLₙ(𝔸_f)` has a
translate by a rational element of `N` whose real component has bounded entries, and whose finite
component lies in `GLₙ(ℤ̂)` and in the conjugate `κ J κ⁻¹`, for a given `κ` in `GLₙ(ℤ̂)`. The bound
depends only on `J`. -/
theorem exists_mul_mem_of_mem_unipotentSubgroup {J : Subgroup (GL (Fin n) 𝔸f)}
    (hJ : IsOpen (J : Set (GL (Fin n) 𝔸f))) :
    ∃ L : ℝ, ∀ j : Fin n, ∀ g ∈ unipotentSubgroup j,
      ∀ κ ∈ (integralGL (R := ℤ) ℚ (Fin n)).range,
        ∃ γ ∈ rationalSubgroup n ⊓ unipotentSubgroup j, κ⁻¹ * (γ * g).2 * κ ∈ J ∧
          (γ * g).2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range ∧
            ∀ l m, |((γ * g).1 : Matrix (Fin n) (Fin n) ℝ) l m| ≤ L := by
  obtain ⟨M, hM, hMJ⟩ :=
    (hasBasis_nhds_one_map_ker_integralGL_natCast (R := ℤ) ℚ (Fin n)).mem_iff.1
      (hJ.mem_nhds J.one_mem)
  refine ⟨max M 1, fun j g hg ↦ ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨γ, hγ, hL, w, hw, hwγ⟩ := exists_map_mul_eq_integralGL hM hg
  refine ⟨γ, hγ, hMJ ⟨k⁻¹ * w * k, ?_, ?_⟩, ⟨w, hwγ⟩, hL⟩
  · -- the principal congruence subgroup is normal in `GLₙ(ℤ̂)`
    simpa using (MonoidHom.normal_ker _).conj_mem w hw k⁻¹
  · rw [map_mul, map_mul, map_inv, hwγ]

/-! ### Topology of the rational points and the unipotent radicals -/

/-- The standard unipotent radicals are closed. -/
theorem isClosed_unipotentSubgroup (j : Fin n) :
    IsClosed (unipotentSubgroup j : Set (GL (Fin n) ℝ × GL (Fin n) 𝔸f)) := by
  rw [unipotentSubgroup, Subgroup.coe_prod]
  exact (isClosed_unitriangularSubgroup _ _).prod (isClosed_unitriangularSubgroup _ _)

/-- The standard unipotent radicals are locally compact. -/
instance locallyCompactSpace_unipotentSubgroup (j : Fin n) :
    LocallyCompactSpace (unipotentSubgroup j) :=
  (isClosed_unipotentSubgroup j).locallyCompactSpace

/-- The standard unipotent radicals are second countable. -/
instance secondCountableTopology_unipotentSubgroup (j : Fin n) :
    SecondCountableTopology (unipotentSubgroup j) := by
  have : SecondCountableTopology (GL (Fin n) 𝔸f) := inferInstance
  have : SecondCountableTopology (GL (Fin n) ℝ) := inferInstance
  infer_instance

/-- `GLₙ(ℚ)` is discrete in `GLₙ(ℝ) × GLₙ(𝔸_f)`. -/
instance discreteTopology_rationalSubgroup : DiscreteTopology (rationalSubgroup n) := by
  -- `GLₙ(ℚ)` is discrete in `GLₙ(𝔸)`, where the finite adeles are formed with `𝓞 ℚ`; the two groups
  -- are identified by a continuous isomorphism `e` of `ℝ × 𝔸_f` with `𝔸`
  let e : ℝ × 𝔸f →+* AdeleRing (𝓞 ℚ) ℚ := (AdeleRing.ratEquiv (R := 𝓞 ℚ)).symm.toRingHom.comp
    ((RingHom.id ℝ).prodMap (finiteAdeleExtensionEquiv ℤ ℚ (𝓞 ℚ)).toRingEquiv.toRingHom)
  have he : Continuous e := AdeleRing.continuous_ratEquiv_symm.comp
    (continuous_id.prodMap (finiteAdeleExtensionEquiv ℤ ℚ (𝓞 ℚ)).continuous)
  have hinj : Function.Injective e := AdeleRing.ratEquiv.symm.injective.comp
    (Function.injective_id.prodMap (finiteAdeleExtensionEquiv ℤ ℚ (𝓞 ℚ)).injective)
  let S : Subgroup (GL (Fin n) (AdeleRing (𝓞 ℚ) ℚ)) :=
    (GeneralLinearGroup.map (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ))).range
  have : DiscreteTopology (S : Set (GL (Fin n) (AdeleRing (𝓞 ℚ) ℚ))) :=
    GlobalNumberFields.discreteTopology_range_generalLinearGroupMap ℚ
  refine .of_subset (.preimage_of_continuous_injective (S : Set (GL (Fin n) (AdeleRing (𝓞 ℚ) ℚ)))
    (he.generalLinearGroup_map.comp GeneralLinearGroup.continuous_prodEquiv_symm)
    ((GeneralLinearGroup.map_injective hinj).comp
      (GeneralLinearGroup.prodEquiv (Fin n) ℝ 𝔸f).symm.injective)) ?_
  rintro _ ⟨γ, rfl⟩
  have h : (GeneralLinearGroup.prodEquiv (Fin n) ℝ 𝔸f).symm
      (GeneralLinearGroup.map (Rat.castHom ℝ) γ, GeneralLinearGroup.map (algebraMap ℚ 𝔸f) γ) =
        GeneralLinearGroup.map ((Rat.castHom ℝ).prod (algebraMap ℚ 𝔸f)) γ := by
    rw [MulEquiv.symm_apply_eq, GeneralLinearGroup.prodEquiv_apply,
      ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp_apply,
      ← GeneralLinearGroup.map_comp, ← GeneralLinearGroup.map_comp, RingHom.fst_comp_prod,
      RingHom.snd_comp_prod]
  refine ⟨γ, ?_⟩
  -- there is at most one ring homomorphism from `ℚ` to a given ring
  rw [MonoidHom.prod_apply, Function.comp_apply, h, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, Subsingleton.elim (e.comp _) (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ))]

/-- The rational points of a standard unipotent radical are cocompact. -/
instance compactSpace_quotient_unipotentSubgroup (j : Fin n) :
    CompactSpace (unipotentSubgroup j ⧸ (rationalSubgroup n).subgroupOf (unipotentSubgroup j)) := by
  obtain ⟨L, hL⟩ := exists_mul_mem_of_mem_unipotentSubgroup (n := n) (J := ⊤) isOpen_univ
  have hK := (GeneralLinearGroup.isCompact_setOf_abs_apply_le_and_le_abs_det (ι := Fin n) L
    one_pos).prod (isCompact_range_integralGL (R := ℤ) ℚ (Fin n))
  have hC := (isClosed_unipotentSubgroup j).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hC.inv (eq_univ_of_forall fun g ↦ ?_)
  obtain ⟨γ, hγ, -, h2, h1⟩ := hL j g⁻¹ (inv_mem g.property) 1 (one_mem _)
  refine ⟨g * ⟨γ, hγ.2⟩⁻¹, ?_, ⟨γ, hγ.2⟩, hγ.1, by simp⟩
  rw [Set.mem_inv, _root_.mul_inv_rev, inv_inv]
  refine ⟨⟨h1, ?_⟩, h2⟩
  have hmem := (unipotentSubgroup j).mul_mem hγ.2 ((unipotentSubgroup j).inv_mem g.property)
  have hdet := ((mem_unitriangularSubgroup _).1 (mem_unipotentSubgroup_iff.1 hmem).1).det_eq_one
  exact (abs_one.symm.trans (congrArg abs hdet.symm)).le

end AdelicGL

end TauCeti
