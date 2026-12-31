/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.RapidDecay
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Contraction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.CompactPowers

/-!
# Cusp forms on `GLₙ` over the adeles of `ℚ` are rapidly decreasing

Write `𝔸_f` for the finite adeles of `ℚ` and `ℤ̂` for the integral ones. By reduction theory every
point of `GLₙ(ℝ) × GLₙ(𝔸_f)` is a translate, by a matrix in `GLₙ(ℚ)`, of a point of
`Σₙ(u, t) × GLₙ(ℤ̂)`, where `Σₙ(u, t)` is a Siegel domain. This file shows that on the points of
this set with real component of determinant `±1` a cusp form and all its derivatives decrease faster
than every power of the height.

This follows from the general criterion of
`TauCeti.adelicSmoothFunctions.representation_isBigO_rpow_of_mem_cuspForms`: at every such point the
unipotent radical `N` of one of the standard maximal parabolic subgroups is contracted into
`H ^ (-ε) • B`, for a fixed compact set `B`. At the real place this is
`TauCeti.RealSiegel.exists_isCompact_forall_conj_eq_smul`, for the elements of `N` with bounded real
component. By strong approximation every element of `N` can be moved by a rational one to an element
with bounded real component and finite component in a given open subgroup.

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
* `TauCeti.AdelicGL.exists_forall_isContractedAt_unipotentSubgroup`: the contraction on Siegel
  domains.
* `TauCeti.AdelicGL.representation_isBigO_rpow_of_mem_cuspForms`: the rapid decay of cusp forms.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge Tracts
  in Mathematics 113 (1995), §I.2.
-/

public section

noncomputable section

open Asymptotics Filter Matrix Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator Pointwise TensorProduct

namespace TauCeti

namespace AdelicGL

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

local notation "𝔸f" => FiniteAdeleRing ℤ ℚ

variable {n : ℕ} {t : ℝ}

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

private theorem sub_one_apply_eq_zero {R : Type*} [CommRing R] {j : Fin n} {g : GL (Fin n) R}
    (hg : g ∈ unitriangularSubgroup (fun l ↦ decide (¬ l < j)) R) {l m : Fin n}
    (hlm : ¬(l < j ∧ j ≤ m)) : ((g : Matrix (Fin n) (Fin n) R) - 1) l m = 0 := by
  rw [Matrix.sub_apply, sub_eq_zero]
  refine blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hg) l m ?_
  by_cases hl : l < j <;> by_cases hm : m < j <;> simp_all

/-! ### Approximation by rational matrices -/

/-- **Approximation modulo an integer**: for `M ≥ 1`, a real number `x` and a finite adele `η` can
be translated by the same rational number to a real number in `[0, M]` and an element of `M ℤ̂`. -/
private theorem exists_rat_add_mem_Icc_and_mem_span {M : ℕ} (hM : M ≠ 0) (x : ℝ) (η : 𝔸f) :
    ∃ q : ℚ, q + x ∈ Icc (0 : ℝ) M ∧
      ∃ z ∈ Ideal.span {(M : integralAdeles ℤ ℚ)}, (z : 𝔸f) = algebraMap ℚ 𝔸f q + η := by
  have hU : IsOpen ((↑) '' (Ideal.span {(M : integralAdeles ℤ ℚ)} : Set (integralAdeles ℤ ℚ)) :
      Set 𝔸f) := by
    refine (isOpen_integralAdeles ℤ ℚ).isOpenMap_subtypeVal _ ?_
    rw [← completedIdeal_span_natCast (R := ℤ) (K := ℚ)]
    exact isOpen_completedIdeal ℚ (by simpa using hM)
  -- `ℚ` is dense in the finite adeles; the real number is then corrected by a multiple of `M`
  obtain ⟨q, z, hz, hzq⟩ := (denseRange_algebraMap ℤ ℚ).exists_mem_open
    (hU.preimage (continuous_add_const η)) ⟨-η, 0, zero_mem _, by simp⟩
  have hM' : (0 : ℝ) < M := by positivity
  let k : ℤ := ⌊(q + x) / M⌋
  refine ⟨q - k * M, ⟨?_, ?_⟩, z - k * M, sub_mem hz (Ideal.mul_mem_left _ _
    (Ideal.mem_span_singleton_self _)), ?_⟩
  · have := (le_div_iff₀ hM').1 (Int.floor_le ((q + x) / M))
    push_cast
    linarith
  · have := (div_lt_iff₀ hM').1 (Int.lt_floor_add_one ((q + x) / M))
    push_cast
    linarith
  · simp only [map_sub, map_mul, map_intCast, map_natCast]
    push_cast
    rw [hzq]
    ring

private theorem map_reindexGL_upperBlockGL {m R S : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [CommRing S] (p : m → Prop) [DecidablePred p] (f : R →+* S)
    (X : Matrix {i // p i} {i // ¬ p i} R) :
    GeneralLinearGroup.map f ((Equiv.sumCompl p).reindexGL R (upperBlockGL X)) =
      (Equiv.sumCompl p).reindexGL S (upperBlockGL (X.map f)) := by
  simp

private theorem reindexGL_upperBlockGL_mul {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (p : m → Prop) [DecidablePred p] (X Y : Matrix {i // p i} {i // ¬ p i} R) :
    (Equiv.sumCompl p).reindexGL R (upperBlockGL X) *
      (Equiv.sumCompl p).reindexGL R (upperBlockGL Y) =
        (Equiv.sumCompl p).reindexGL R (upperBlockGL (X + Y)) := by
  simp [← map_mul]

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
  choose q hq z hz hzq using fun l m ↦ exists_rat_add_mem_Icc_and_mem_span hM (X l m) (Y l m)
  refine ⟨_, ⟨⟨(Equiv.sumCompl (· < j)).reindexGL ℚ (upperBlockGL (.of q)), rfl⟩,
    mem_unipotentSubgroup_iff.2 ⟨(hU _ _).2 ⟨_, (map_reindexGL_upperBlockGL _ _ _).symm⟩,
      (hU _ _).2 ⟨_, (map_reindexGL_upperBlockGL _ _ _).symm⟩⟩⟩, fun l m ↦ ?_,
        (Equiv.sumCompl (· < j)).reindexGL _ (upperBlockGL (.of z)), ?_, ?_⟩
  · have h : |(((Equiv.sumCompl (· < j)).reindexGL ℝ (upperBlockGL
        ((Matrix.of q).map (Rat.castHom ℝ) + X))) : Matrix (Fin n) (Fin n) ℝ) l m| ≤
          max (M : ℝ) 1 := by
      rw [coe_reindexGL_sumCompl_upperBlockGL_apply]
      split_ifs with hlm
      · exact (abs_of_nonneg (hq _ _).1).trans_le ((hq _ _).2.trans (le_max_left _ _))
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    rwa [← reindexGL_upperBlockGL_mul, ← map_reindexGL_upperBlockGL] at h
  · have h0 : (Matrix.of z).map (Ideal.Quotient.mk (completedIdeal ℚ (Ideal.span {(M : ℤ)}))) = 0 :=
      Matrix.ext fun l m ↦ by
        rw [completedIdeal_span_natCast]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hz l m)
    rw [MonoidHom.mem_ker, map_reindexGL_upperBlockGL, h0]
    simp
  · rw [integralGL_def, map_reindexGL_upperBlockGL]
    have h : (Matrix.of z).map (integralAdeles ℤ ℚ).val.toRingHom =
        (Matrix.of q).map (algebraMap ℚ 𝔸f) + Y := Matrix.ext hzq
    rw [h, ← reindexGL_upperBlockGL_mul, ← map_reindexGL_upperBlockGL]
    rfl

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

/-- The standard unipotent radicals are locally compact. -/
instance locallyCompactSpace_unipotentSubgroup (j : Fin n) :
    LocallyCompactSpace (unipotentSubgroup j) := by
  have : LocallyCompactSpace (unitriangularSubgroup (fun l ↦ decide (¬ l < j)) ℝ ×
    unitriangularSubgroup (fun l ↦ decide (¬ l < j)) 𝔸f) := inferInstance
  exact (Homeomorph.Set.prod (unitriangularSubgroup (fun l ↦ decide (¬ l < j)) ℝ :
    Set (GL (Fin n) ℝ)) (unitriangularSubgroup (fun l ↦ decide (¬ l < j)) 𝔸f :
      Set (GL (Fin n) 𝔸f))).isClosedEmbedding.locallyCompactSpace

/-- The standard unipotent radicals are second countable. -/
instance secondCountableTopology_unipotentSubgroup (j : Fin n) :
    SecondCountableTopology (unipotentSubgroup j) := by
  have : SecondCountableTopology (GL (Fin n) 𝔸f) := inferInstance
  have : SecondCountableTopology (GL (Fin n) ℝ) := inferInstance
  infer_instance

/-- `GLₙ(ℚ)` is discrete in `GLₙ(ℝ) × GLₙ(𝔸_f)`. -/
instance discreteTopology_rationalSubgroup : DiscreteTopology (rationalSubgroup n) := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  -- a rational matrix that is integral at all finite places and has distance less than `1` from the
  -- identity at the real place is the identity
  have hU : IsOpen {p : GL (Fin n) ℝ × GL (Fin n) 𝔸f |
      (∀ l m, |(p.1 : Matrix (Fin n) (Fin n) ℝ) l m - (1 : Matrix (Fin n) (Fin n) ℝ) l m| < 1) ∧
        p.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range} := by
    simp only [ofPred_and, ofPred_forall]
    refine .inter (isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun m ↦ ?_)
      ((isOpen_range_integralGL ℚ (Fin n)).preimage continuous_snd)
    exact isOpen_lt (((Units.continuous_val.comp continuous_fst).matrix_elem l m).sub
      continuous_const).abs continuous_const
  convert hU.preimage (continuous_subtypeVal (p := (· ∈ rationalSubgroup n)))
  ext ⟨_, γ, rfl⟩
  refine ⟨fun h ↦ ?_, fun ⟨h, h'⟩ ↦ ?_⟩
  · rw [Set.mem_singleton_iff.1 h]
    exact ⟨fun l m ↦ by simp, one_mem _⟩
  · obtain ⟨δ, rfl⟩ := map_algebraMap_mem_range_integralGL_iff.1 h'
    have hδ : δ = 1 := by
      ext l m
      have h1 : |((δ l m - (1 : Matrix (Fin n) (Fin n) ℤ) l m : ℤ) : ℝ)| < 1 := by
        convert h l m using 2
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp [GeneralLinearGroup.map_apply]
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h1))
    simp [hδ]

/-- The rational points of a standard unipotent radical are cocompact. -/
instance compactSpace_quotient_unipotentSubgroup (j : Fin n) :
    CompactSpace (unipotentSubgroup j ⧸ (rationalSubgroup n).subgroupOf (unipotentSubgroup j)) := by
  obtain ⟨L, hL⟩ := exists_mul_mem_of_mem_unipotentSubgroup (n := n) (J := ⊤) isOpen_univ
  have hK := (GeneralLinearGroup.isCompact_setOf_abs_apply_le_and_le_abs_det (ι := Fin n) L
    one_pos).prod (isCompact_range_integralGL (R := ℤ) ℚ (Fin n))
  have hN : IsClosed (unipotentSubgroup j : Set (GL (Fin n) ℝ × GL (Fin n) 𝔸f)) :=
    (isClosed_unitriangularSubgroup _ _).prod (isClosed_unitriangularSubgroup _ _)
  have hC := hN.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hC.inv (eq_univ_of_forall fun g ↦ ?_)
  obtain ⟨γ, hγ, -, h2, h1⟩ := hL j g⁻¹ (inv_mem g.property) 1 (one_mem _)
  refine ⟨g * ⟨γ, hγ.2⟩⁻¹, ?_, ⟨γ, hγ.2⟩, hγ.1, by simp⟩
  rw [Set.mem_inv, _root_.mul_inv_rev, inv_inv]
  refine ⟨⟨h1, ?_⟩, h2⟩
  have hdet := ((mem_unitriangularSubgroup _).1
    ((unipotentSubgroup j).mul_mem hγ.2 ((unipotentSubgroup j).inv_mem g.property)).1).det_eq_one
  exact (abs_one.symm.trans (congrArg abs hdet.symm)).le

/-! ### Contraction and rapid decay on Siegel domains -/

attribute [local instance] Matrix.l2OpNormedAlgebraReal normedAlgebraRatOfReal

/-- If the height `H` is polynomially bounded by the norm on the real component, a bound for the
product of the norm and `r ^ n` bounds the product of `r` and a positive power of `H`. -/
private theorem exists_forall_mul_rpow_le (hn : 0 < n)
    {H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸f)}
    (hH : HasModerateGrowth (GroupHeight.ofMonoidHom
      (Units.coeHom (Matrix (Fin n) (Fin n) ℝ)) Units.continuous_val) H.restrictFst) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, ∃ c₁ : ℝ, ∀ (y : GL (Fin n) ℝ),
      ∀ κ ∈ (integralGL (R := ℤ) ℚ (Fin n)).range, ∀ r : ℝ, 0 < r →
        (1 + ‖(y : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(↑y⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖) * r ^ n ≤ c →
          r * H (y, κ) ^ ε ≤ c₁ := by
  obtain ⟨k, hk, C, hC, hHk⟩ := hasModerateGrowth_iff.1 hH
  obtain ⟨C', hC', hHC⟩ := H.exists_forall_mem_le_restrictFst
    (isCompact_range_integralGL (R := ℤ) ℚ (Fin n))
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨(n * (k + 1))⁻¹, by positivity, fun c ↦
    ⟨(C' * C * c ^ (k + 1)) ^ ((n * (k + 1))⁻¹ : ℝ), fun y κ hκ r hr hrc ↦ ?_⟩⟩
  set H₀ := 1 + ‖(y : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(↑y⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ with hH₀
  have h1 : 1 ≤ H₀ := by
    rw [hH₀, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hHy : H.restrictFst y ≤ C * H₀ ^ (k + 1) := (le_abs_self _).trans <|
    ((hHk y).trans_eq (congrArg (C * · ^ k) (GroupHeight.ofMonoidHom_apply _ _ y))).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hC
  have h2 : r ^ (n * (k + 1)) * H (y, κ) ≤ C' * C * c ^ (k + 1) :=
    calc r ^ (n * (k + 1)) * H (y, κ) ≤ r ^ (n * (k + 1)) * (C' * (C * H₀ ^ (k + 1))) := by
          gcongr
          exact (hHC y κ hκ).1.trans (mul_le_mul_of_nonneg_left hHy hC'.le)
      _ = C' * C * (H₀ * r ^ n) ^ (k + 1) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hr.le, Real.rpow_natCast]
          ring
      _ ≤ _ := by gcongr
  calc r * H (y, κ) ^ ((n * (k + 1))⁻¹ : ℝ) =
        (r ^ (n * (k + 1)) * H (y, κ)) ^ ((n * (k + 1))⁻¹ : ℝ) := by
        rw [Real.mul_rpow (by positivity) (H.nonneg _), ← Real.rpow_mul hr.le,
          mul_inv_cancel₀ (by positivity), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (by positivity) (H.nonneg _)) h2 (by positivity)

/-- A block unipotent matrix `v` with `y⁻¹ (v - 1) y = X` satisfies `v y = y exp X`, since `X` has
square zero. -/
private theorem mul_eq_mul_mulInvariantExp {j : Fin n} {v y : GL (Fin n) ℝ}
    (hv : v ∈ unitriangularSubgroup (fun l ↦ decide (¬ l < j)) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : (↑y⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ((v : Matrix (Fin n) (Fin n) ℝ) - 1) * y = X) :
    v * y = y * mulInvariantExp (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (G := GL (Fin n) ℝ) X := by
  have hZ : ((v : Matrix (Fin n) (Fin n) ℝ) - 1) * ((v : Matrix (Fin n) (Fin n) ℝ) - 1) = 0 := by
    ext l m
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p < j
    · rw [sub_one_apply_eq_zero hv fun h ↦ h.2.not_gt hp, zero_mul]
    · rw [sub_one_apply_eq_zero hv fun h ↦ hp h.1, mul_zero]
  have hsq : X ^ 2 = 0 := by
    rw [← hX, sq]
    calc _ = (↑y⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (((v : Matrix (Fin n) (Fin n) ℝ) - 1) *
          (y * ↑y⁻¹) * ((v : Matrix (Fin n) (Fin n) ℝ) - 1)) * y := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Units.mul_inv, Matrix.mul_one, hZ, Matrix.mul_zero, Matrix.zero_mul]
  refine Eq.trans (Units.ext ?_) (congrArg (y * ·) (mulInvariantExp_eq_expUnit X).symm)
  rw [Units.val_mul, Units.val_mul, expUnit_coe, NormedSpace.exp_eq_one_add_of_sq_eq_zero ℝ hsq,
    ← hX, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]

/-- **The unipotent radicals are contracted on the Siegel domains of `GLₙ`.** Let `H` be a height
on `GLₙ(ℝ) × GLₙ(𝔸_f)` that is polynomially bounded by the norm on `GLₙ(ℝ)`. There is `ε > 0` such
that for every open subgroup `J` of `GLₙ(𝔸_f)` there is a compact set `B` of matrices as follows: at
every point `x` of `Σₙ(u, t) × GLₙ(ℤ̂)` with real component of determinant `±1`, the unipotent
radical of one of the standard maximal parabolic subgroups is contracted into `H x ^ (-ε) • B`. -/
theorem exists_forall_isContractedAt_unipotentSubgroup [Nontrivial (Fin n)]
    {H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸f)}
    (hH : HasModerateGrowth (GroupHeight.ofMonoidHom
      (Units.coeHom (Matrix (Fin n) (Fin n) ℝ)) Units.continuous_val) H.restrictFst)
    (u : ℝ) (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : Subgroup (GL (Fin n) 𝔸f), IsOpen (J : Set (GL (Fin n) 𝔸f)) →
      ∃ B : Set (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)), IsCompact B ∧
        ∀ x : GL (Fin n) ℝ × GL (Fin n) 𝔸f, x.1 ∈ RealSiegel.standardDomain n u t →
          |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 →
            x.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range →
              ∃ j : {j : Fin n // ¬ IsMin j},
                IsContractedAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup n)
                  (unipotentSubgroup j.val) J (H x ^ (-ε) • B) x := by
  obtain ⟨ε, hε, hHε⟩ := exists_forall_mul_rpow_le (Fin.pos (Classical.arbitrary (Fin n))) hH
  refine ⟨ε, hε, fun J hJ ↦ ?_⟩
  obtain ⟨L, hL⟩ := exists_mul_mem_of_mem_unipotentSubgroup hJ
  obtain ⟨B, c, hB, h⟩ := RealSiegel.exists_isCompact_forall_conj_eq_smul (n := n) u ht (L + 1)
  obtain ⟨c₁, hc₁⟩ := hHε c
  have hB' : IsCompact ((fun p : ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 • p.2) '' (Icc 0 c₁ ×ˢ B)) :=
    (isCompact_Icc.prod hB).image continuous_smul
  refine ⟨_, hB', ?_⟩
  rintro ⟨y, κ⟩ hy hdet hκ
  obtain ⟨i, j, hij, r, hr, hrc, hZ⟩ := h y hy hdet
  refine ⟨⟨j, hij.lt.not_isMin⟩, isContractedAt_iff.2 fun g hg ↦ ?_⟩
  obtain ⟨γ, hγ, hγJ, -, hγL⟩ := hL j g hg κ hκ
  have hγg := (unipotentSubgroup j).mul_mem hγ.2 hg
  obtain ⟨Y, hY, hYZ⟩ := hZ (((γ * g).1 : Matrix (Fin n) (Fin n) ℝ) - 1) (fun l m ↦ by
      rw [Matrix.sub_apply]
      refine (abs_sub _ _).trans (add_le_add (hγL l m) ?_)
      rw [Matrix.one_apply]
      split_ifs <;> simp) fun l m hlm ↦ sub_one_apply_eq_zero hγg.1 hlm
  have hYr : H (y, κ) ^ (-ε) • ((r * H (y, κ) ^ ε) • Y) = r • Y := by
    rw [smul_smul, mul_left_comm, ← Real.rpow_add (H.pos _), neg_add_cancel, Real.rpow_zero,
      mul_one]
  exact ⟨γ, hγ, H (y, κ) ^ (-ε) • ((r * H (y, κ) ^ ε) • Y), smul_mem_smul_set ⟨(_, Y),
    ⟨⟨mul_nonneg hr.le (Real.rpow_nonneg (H.nonneg _) _), hc₁ y κ hκ r hr hrc⟩, hY⟩, rfl⟩,
      κ⁻¹ * (γ * g).2 * κ, hγJ, Prod.ext (mul_eq_mul_mulInvariantExp hγg.1 (hYZ.trans hYr.symm))
        (by simp [mul_assoc])⟩

/-- **Cusp forms on `GLₙ` are rapidly decreasing on Siegel domains**, together with all their
derivatives. Let `n ≥ 2` and let `f` be a cusp form for `GLₙ(ℚ)` on `GLₙ(ℝ) × GLₙ(𝔸_f)`: an
automorphic form, for the maximal compact subgroup of a Cartan datum `C` of `GLₙ(ℝ)`, whose constant
terms along the standard maximal parabolic subgroups vanish. Then on the points of
`Σₙ(u, t) × GLₙ(ℤ̂)` with real component of determinant `±1`, every derivative of `f` is `O(H ^ b)`
for every real number `b`. The height `H` can be any height that is polynomially bounded by the norm
on `GLₙ(ℝ)`. For `n ≤ 1` there are no proper parabolic subgroups, and the set in question is
compact.

For `u ≥ 1 / 2` and `t ≤ 1 / √2`, the translates of `Σₙ(u, t) × GLₙ(ℤ̂)` by `GLₙ(ℚ)` cover
`GLₙ(ℝ) × GLₙ(𝔸_f)`; see `TauCeti.RealSiegel.range_map_mul_adelicDomain_standardDomain`. -/
theorem representation_isBigO_rpow_of_mem_cuspForms [Nontrivial (Fin n)]
    {H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸f)}
    (hH : HasModerateGrowth (GroupHeight.ofMonoidHom
      (Units.coeHom (Matrix (Fin n) (Fin n) ℝ)) Units.continuous_val) H.restrictFst)
    (C : Lie.ReductiveCartanDatum 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ))
    {f : adelicSmoothFunctions 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸f)}
    (hf : f ∈ adelicSmoothFunctions.cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup n)
      C.fixedSubgroup (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentSubgroup j.val) H.one_le)
    (u : ℝ) (ht : 0 < t)
    (X : UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ))) (b : ℝ) :
    (UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸f)) X f).val
        =O[𝓟 {x | x.1 ∈ RealSiegel.standardDomain n u t ∧
          |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧
            x.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range}] fun x ↦ H x ^ b := by
  obtain ⟨ε, hε, h⟩ := exists_forall_isContractedAt_unipotentSubgroup hH u ht
  refine adelicSmoothFunctions.representation_isBigO_rpow_of_mem_cuspForms C hf hε
    (fun J hJ ↦ ?_) X b
  obtain ⟨B, hB, hx⟩ := h J hJ
  exact ⟨B, hB, fun x hxS ↦ hx x hxS.1 hxS.2.1 hxS.2.2⟩

end AdelicGL

end TauCeti
