/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FunctorOfLattices
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Panel
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# The chains in the relative position of a simple reflection over a perfect ring

Let `S` be a perfect ring of characteristic `p`, let `L` be the standard chain of lattices in
`W(S)[1/p]^(n+1)`, and let `s` be the simple reflection of a node `t` of the affine Dynkin diagram
of `GL_(n+1)`. Let `m_s` be its lift to a monomial matrix and `x_t` the root subgroup of its affine
root. We show that the tuples `Λ` of lattices which are in relative position `s` to a translate
`g L` at all perfect field points of `S` are the chains

`Λ = g x_t([c]) m_s L`

for `c ∈ S`, where `[c]` is the Teichmüller representative, and that `c` is unique. So they form an
affine line, the panel of type `t` through `g L` without `g L`. This is the rank one case of the
Bruhat decomposition, in families.

For the transposition of two adjacent indices, that is, for a node `t` other than the affine one,
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.PanelLine` has the corresponding description of
the chains which are in relative position `s` to `g L` over `S` itself. Here we only assume this at
the perfect field points, as for the points of the affine flag variety
`TauCeti.AffineGrassmannian.wittFlags`.

The proof takes `g = 1`. Let `(a, b)` be the position of the affine root. Only the member `Λ a`
differs from the standard chain, and it lies between two diagonal lattices. At no perfect field
point is the `b`-th coordinate of `Λ a` divisible by an additional factor `p`, and therefore some
vector of `Λ a` has the `b`-th coordinate `1` modulo `p`, in the scale of `m_s L a`. Its `a`-th
coordinate modulo `p` is `c`.

## Main results

* `TauCeti.AffineGrassmannian.forall_hasChainPosition_affineSimpleReflection_iff_existsUnique`: the
  chains in relative position `s` to `g L` at all perfect field points, and their coordinate `c`.
* `TauCeti.AffineGrassmannian.smul_standardChain_affineSimpleTransvection_teichmuller_eq_iff`: the
  chains `g x_t([c]) m_s L` are distinct.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.4.2.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
-/

public section

open Equiv _root_.Matrix TauCeti.GeneralLinear TauCeti.ProjectiveLattice
open scoped WittVector

namespace TauCeti.AffineGrassmannian

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "𝕎" => WittVector p

variable {S : Type u} [CommRing S]
  {Λ : Fin (n + 1) → ProjectiveLattice (WittVector p S) (Localization.Away (p : WittVector p S))
      (Fin (n + 1) → Localization.Away (p : WittVector p S))}

variable (hp : IsUnit (algebraMap (WittVector p S) (Localization.Away (p : WittVector p S)) p))

/-- The ideal of the `y ∈ W(S)` such that `p ^ e * y` is the `b`-th coordinate of some vector in
`Λ`. -/
private noncomputable def coordIdeal (Λ : ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))) (b : Fin (n + 1)) (e : ℤ) : Ideal (𝕎 S) :=
  (Λ.toSubmodule.map (((hp.unit ^ (-e) : (Localization.Away (p : 𝕎 S))ˣ) :
      Localization.Away (p : 𝕎 S)) • LinearMap.proj (R := Localization.Away (p : 𝕎 S))
        (φ := fun _ : Fin (n + 1) ↦ Localization.Away (p : 𝕎 S)) b |>.restrictScalars (𝕎 S))).comap
      (Algebra.linearMap (𝕎 S) (Localization.Away (p : 𝕎 S)))

private theorem mem_coordIdeal {Λ : ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))} {b : Fin (n + 1)} {e : ℤ} {y : 𝕎 S} :
    y ∈ coordIdeal hp Λ b e ↔ ∃ v ∈ Λ, v b = (hp.unit ^ e : (Localization.Away (p : 𝕎 S))ˣ) *
      algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) y := by
  rw [coordIdeal, Submodule.mem_comap, Submodule.mem_map]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [← Units.inv_mul_eq_iff_eq_mul, ← _root_.zpow_neg]
  simp [eq_comm]

/-- If `Λ` lies in a diagonal lattice, but at no perfect field point in the smaller diagonal lattice
with one more factor `p` in the `b`-th coordinate, then some vector of `Λ` has a `b`-th coordinate
which is `1` modulo `p`, up to the power of `p` in the first lattice. -/
private theorem exists_coord
    [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))] (hS : (p : S) = 0)
    {Λ : ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))} {b : Fin (n + 1)} {k : Fin (n + 1) → ℤ}
    (h : Λ ≤ ProjectiveLattice.diagonal k hp)
    (h' : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K)
      (hpK : IsUnit (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)) p)),
      ¬ Λ.awayNatCastBaseChange (WittVector.map φ) ≤
        ProjectiveLattice.diagonal (k + Pi.single b 1) hpK) :
    ∃ y : 𝕎 S, y.coeff 0 = 1 ∧ ∃ v ∈ Λ, v b = (hp.unit ^ k b : (Localization.Away (p : 𝕎 S))ˣ) *
      algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) y := by
  suffices h : (coordIdeal hp Λ b (k b)).map WittVector.constantCoeff = ⊤ by
    obtain ⟨y, hy, hy1⟩ := (Ideal.mem_map_iff_of_surjective _
      (WittVector.constantCoeff_surjective p)).1 (h ▸ Submodule.mem_top (x := 1))
    exact ⟨y, by rw [← hy1, WittVector.constantCoeff_apply], (mem_coordIdeal hp).1 hy⟩
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨K, _, _, _, φ, hφ⟩ := 𝔪.exists_ringHom_perfectField_ker_eq hS
  have hpK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  refine h' φ hpK ?_
  rw [← toSubmodule_le_toSubmodule, toSubmodule_awayNatCastBaseChange_le_iff]
  intro v hv
  rw [mem_toSubmodule, mem_diagonal]
  intro i
  obtain ⟨y, hy⟩ := mem_diagonal.1 (h hv) i
  have hu : Localization.awayNatCastMap p (WittVector.map φ)
      ((hp.unit ^ k i : (Localization.Away (p : 𝕎 S))ˣ)) =
    ((hpK.unit ^ k i : (Localization.Away (p : 𝕎 K))ˣ) : (Localization.Away (p : 𝕎 K))) := by
    rw [← Localization.unitsMap_awayNatCastMap_unit p (WittVector.map φ) hp hpK, ← map_zpow]
    rfl
  have hφi : (Localization.awayNatCastMap p (WittVector.map φ)).compLeft (Fin (n + 1)) v i =
      (hpK.unit ^ k i : (Localization.Away (p : 𝕎 K))ˣ) * algebraMap _ _ (WittVector.map φ y) := by
    rw [RingHom.compLeft_apply, Function.comp_apply, hy, map_mul, hu,
      Localization.awayNatCastMap_algebraMap]
  rw [hφi]
  obtain rfl | hi := eq_or_ne i b
  · have h0 : (WittVector.map φ y).coeff 0 = 0 := by
      rw [WittVector.map_coeff, ← RingHom.mem_ker, hφ]
      exact hle (Ideal.mem_map_of_mem _ ((mem_coordIdeal hp).2 ⟨v, hv, hy⟩))
    obtain ⟨z, hz⟩ := (WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius K p) _).1 h0
    refine ⟨z, ?_⟩
    rw [hz, map_mul, ← mul_assoc, Pi.add_apply, Pi.single_eq_same, _root_.zpow_add_one,
      Units.val_mul, hpK.unit_spec]
  · exact ⟨_, by rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]⟩

variable {t : Option (Fin n)}

/-- The chains `g x_t([c]) m_s L` for distinct `c ∈ S` are distinct. -/
theorem smul_standardChain_affineSimpleTransvection_teichmuller_eq_iff
    [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))]
    (hS : (p : S) = 0) (hn : n ≠ 0)
    {g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S))} {c d : S} :
    ((fun i : Fin (n + 1) ↦ (g * affineSimpleTransvection t
        (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
        (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
          iwahoriWeylLift hp.unit (affineSimpleReflection n t)) • standardChain hp i) = fun i ↦
      (g * affineSimpleTransvection t (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
        (algebraMap (𝕎 S) _ (WittVector.teichmuller p d)) *
          iwahoriWeylLift hp.unit (affineSimpleReflection n t)) • standardChain hp i) ↔ c = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  -- The zeroth coefficient of a multiple of `p` vanishes.
  have h := map_dvd (WittVector.constantCoeff (p := p) (R := S))
    ((smul_standardChain_affineSimpleTransvection_eq_iff hn).1 h)
  rw [map_natCast, hS, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa using h.symm

variable [PerfectRing S p]

/-- All members but one of a chain in relative position `s` to the standard chain are standard. -/
private theorem apply_eq_standardChain_of_forall_perfectField (hS : (p : S) = 0)
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K)
      (hpK : IsUnit (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)) p)),
      HasChainPosition hpK (affineSimpleReflection n t) (standardChain hpK)
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    {i : Fin (n + 1)} (hi : i ≠ (affineSimpleRootIndex n t).1) : Λ i = standardChain hp i :=
  (eq_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦
    have hpK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
    ((h φ hpK).apply_eq_of_ne hi).symm.trans
      (awayNatCastBaseChange_standardChain (WittVector.map φ) hp hpK i).symm

/-- The remaining member `Λ a` of a chain in relative position `s` to the standard chain contains
the translate of the corresponding standard lattice by `x_t([c]) m_s` for some `c`. -/
private theorem exists_smul_standardChain_le_of_forall_perfectField (hS : (p : S) = 0)
    (hn : n ≠ 0)
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K)
      (hpK : IsUnit (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)) p)),
      HasChainPosition hpK (affineSimpleReflection n t) (standardChain hpK)
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) :
    ∃ c : S, (transvectionUnit (affineSimpleRootIndex_fst_ne_snd hn t)
      (if (affineSimpleRootIndex n t).1 < (affineSimpleRootIndex n t).2 then
        algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) (WittVector.teichmuller p c)
      else algebraMap (𝕎 S) _ p * algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
        iwahoriWeylLift hp.unit (affineSimpleReflection n t)) •
          standardChain hp (affineSimpleRootIndex n t).1 ≤ Λ (affineSimpleRootIndex n t).1 := by
  cases subsingleton_or_nontrivial S
  · exact ⟨0, (le_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦
      (not_nontrivial S φ.domain_nontrivial).elim⟩
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hS
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  have hpK (K : Type u) [Field K] :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  have hlow : ProjectiveLattice.diagonal _ hp ≤ Λ (affineSimpleRootIndex n t).1 :=
    (le_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦ by
      rw [awayNatCastBaseChange_diagonal _ _ hp (hpK K)]
      exact (h φ (hpK K)).diagonal_le_apply_and_apply_le_diagonal.1
  have hup : Λ (affineSimpleRootIndex n t).1 ≤ ProjectiveLattice.diagonal _ hp :=
    (le_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦ by
      rw [awayNatCastBaseChange_diagonal _ _ hp (hpK K)]
      exact (h φ (hpK K)).diagonal_le_apply_and_apply_le_diagonal.2
  obtain ⟨y, hy, v, hv, hvy⟩ := exists_coord hp hS (b := (affineSimpleRootIndex n t).2) hup
    fun K _ _ _ φ hpK ↦ by
      have := (h φ hpK).not_apply_le (WittVector.irreducible p).not_isUnit hn
      rw [standardChain_def] at this
      convert this using 3
      ext k
      simp [Pi.single_apply]
  obtain ⟨z, hz⟩ := mem_diagonal.1 (hup hv) (affineSimpleRootIndex n t).1
  have hdvd (x : 𝕎 S) (hx : x.coeff 0 = 0) : (p : 𝕎 S) ∣ x :=
    (WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius S p) x).1 hx
  refine ⟨z.coeff 0, transvectionUnit_mul_smul_standardChain_le hn hlow hv (hup hv) (y := y)
    (c := z) (by simpa using hvy) (by simpa [hab] using hz) (hdvd _ ?_) (hdvd _ ?_)⟩
  · rw [WittVector.sub_coeff_zero, hy, WittVector.one_coeff_zero, sub_self]
  · rw [WittVector.sub_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self]

/-- The case `g = 1` of the existence of the coordinate. -/
private theorem exists_eq_smul_standardChain_of_forall_perfectField (hS : (p : S) = 0)
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K)
      (hpK : IsUnit (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)) p)),
      HasChainPosition hpK (affineSimpleReflection n t) (standardChain hpK)
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) :
    ∃ c : S, Λ = fun i ↦ (affineSimpleTransvection t
      (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
      (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
        iwahoriWeylLift hp.unit (affineSimpleReflection n t)) • standardChain hp i := by
  obtain rfl | hn := eq_or_ne n 0
  · -- The simple reflection is `1`.
    have hs : affineSimpleReflection 0 t = 1 := by simp
    refine ⟨0, funext fun i ↦ (eq_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦ ?_⟩
    have hpK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
    have h := (hasChainPosition_one_iff.1 (hs ▸ h φ hpK)).2
    rw [hs, WittVector.teichmuller_zero, map_zero, affineSimpleTransvection_zero, one_mul, map_one,
      one_smul, ← congrFun h i, awayNatCastBaseChange_standardChain (WittVector.map φ) hp hpK]
  obtain ⟨c, hle⟩ := exists_smul_standardChain_le_of_forall_perfectField hp hS hn h
  rw [← affineSimpleTransvection_of_ne_zero _ _ _ hn] at hle
  refine ⟨c, ?_⟩
  set X := affineSimpleTransvection t (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
    (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
      iwahoriWeylLift hp.unit (affineSimpleReflection n t) with hX
  have hXne (i) (hi : i ≠ (affineSimpleRootIndex n t).1) : X • standardChain hp i = Λ i := by
    rw [hX, mul_smul, iwahoriWeylLift_affineSimpleReflection_smul_standardChain_of_ne hi,
      affineSimpleTransvection_smul_standardChain,
      apply_eq_standardChain_of_forall_perfectField hp hS h hi]
  refine funext fun i ↦ ?_
  obtain rfl | hi := eq_or_ne i (affineSimpleRootIndex n t).1
  · -- At a perfect field, the two chains agree or are in relative position `s`.
    refine le_antisymm ((le_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦ ?_) hle
    have hpK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
    have hX' : IsStandardChain hpK fun i ↦
        (X • standardChain hp i).awayNatCastBaseChange (WittVector.map φ) :=
      (isStandardChain_iff.2 ⟨X, fun _ ↦ rfl⟩ :
        IsStandardChain hp fun i ↦ X • standardChain hp i).awayNatCastBaseChange _ _
    obtain h' | h' := (h φ hpK).isStandardChain_right.eq_or_hasChainPosition_affineSimpleReflection
      hX' (WittVector.irreducible p) hn fun i hi ↦ by rw [hXne i hi]
    · exact (congrFun h' _).le
    · exact absurd (awayNatCastBaseChange_mono _ hle)
        (h'.not_apply_le (WittVector.irreducible p).not_isUnit hn)
  · exact (hXne i hi).symm

/-- **The chains in the relative position of a simple reflection form an affine line.** Let `S` be a
perfect ring with `p = 0`, let `s` be the simple reflection of the node `t`, and let `n ≠ 0`. A
tuple `Λ` of lattices is in relative position `s` to `g L` at all perfect field points of `S` if and
only if `Λ = g x_t([c]) m_s L` for a unique `c ∈ S`, where `[c]` is the Teichmüller representative.
-/
theorem forall_hasChainPosition_affineSimpleReflection_iff_existsUnique (hS : (p : S) = 0)
    (hn : n ≠ 0) (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S))) :
    (∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        (affineSimpleReflection n t)
        (fun i ↦ (g • standardChain hp i).awayNatCastBaseChange (WittVector.map φ))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) ↔
    ∃! c : S, (fun i ↦ (g * affineSimpleTransvection t
      (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
      (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
        iwahoriWeylLift hp.unit (affineSimpleReflection n t)) • standardChain hp i) = Λ := by
  refine ⟨fun h ↦ existsUnique_of_exists_of_unique ?_ fun c d hc hd ↦
    (smul_standardChain_affineSimpleTransvection_teichmuller_eq_iff hp hS hn).1
      (hc.trans hd.symm), ?_⟩
  · -- It suffices to treat the chain `g⁻¹ Λ`, which is in relative position `s` to `L`.
    obtain ⟨c, hc⟩ := exists_eq_smul_standardChain_of_forall_perfectField
      (Λ := fun i ↦ g⁻¹ • Λ i) hp hS fun K _ _ _ φ hpK ↦ by
        rw [← hasChainPosition_smul_iff
          (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ)) g)]
        simpa only [← awayNatCastBaseChange_GL_smul, smul_inv_smul,
          ← awayNatCastBaseChange_standardChain (WittVector.map φ) hp hpK] using h φ
    exact ⟨c, funext fun i ↦ by rw [mul_assoc, mul_smul, ← congrFun hc i, smul_inv_smul]⟩
  · rintro ⟨c, rfl, -⟩ K _ _ _ φ
    exact (hasChainPosition_smul_affineSimpleTransvection g t _).awayNatCastBaseChange _ _

end TauCeti.AffineGrassmannian
