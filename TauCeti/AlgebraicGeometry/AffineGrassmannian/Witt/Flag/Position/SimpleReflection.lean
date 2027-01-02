/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Panel
public import TauCeti.RingTheory.WittVector.Units
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Minors
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# The chains in the relative position of a simple reflection over a perfect ring

Let `S` be a perfect ring of characteristic `p`, let `L` be the standard chain of lattices in
`W(S)[1/p]^(n+1)`, and let `s` be the simple reflection of a node `t` of the affine Dynkin diagram
of `GL_(n+1)`, where `n ≠ 0`. Let `m_s` be its lift to a monomial matrix and `x_t` the root subgroup
of its affine root. We show that the tuples `Λ` of lattices which are in relative position `s` to a
translate `g L` at all perfect field points of `S` are the chains

`Λ = g x_t([c]) m_s L`

for a unique `c ∈ S`, where `[c]` is the Teichmüller representative. So they form an affine line,
the panel of type `t` through `g L` without `g L`. This is the rank one case of the Bruhat
decomposition, in families.

For the transposition of two adjacent indices, that is, for a node `t` other than the affine one,
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.PanelLine` has the corresponding description of
the chains which are in relative position `s` to `g L` over `S` itself. Here we only assume this at
the perfect field points, as for the points of the affine flag variety
`TauCeti.AffineGrassmannian.wittFlags`.

The proof takes `g = 1`. Let `(a, b)` be the position of the affine root. Only the member `Λ a`
differs from the standard chain, and it lies between two diagonal lattices. At no perfect field
point is the `b`-th coordinate of `Λ a` divisible by an additional factor `p`, and therefore some
vector of `Λ a` has the `b`-th coordinate `1`, in the scale of `m_s L a`. Its `a`-th coordinate
modulo `p` is `c`.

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

/-- The image of `p` in `W(S)[1/p]` is a unit. -/
local notation "hp" => IsLocalization.Away.algebraMap_isUnit
  (S := Localization.Away (p : WittVector p S)) (p : WittVector p S)

variable {t : Option (Fin n)}

/-- Let `p = 0` in `S`, let `W(S) → W(S)[1/p]` be injective, and let `n ≠ 0`. Then the chains
`g x_t([c]) m_s L` for distinct `c ∈ S` are distinct. -/
theorem smul_standardChain_affineSimpleTransvection_teichmuller_eq_iff
    [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))]
    (hS : (p : S) = 0) (hn : n ≠ 0)
    {g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S))} {c d : S} :
    ((fun i : Fin (n + 1) ↦ (g * affineSimpleTransvection t
        (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
        (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
          iwahoriWeylLift (hp).unit (affineSimpleReflection n t)) • standardChain hp i) = fun i ↦
      (g * affineSimpleTransvection t (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
        (algebraMap (𝕎 S) _ (WittVector.teichmuller p d)) *
          iwahoriWeylLift (hp).unit (affineSimpleReflection n t)) • standardChain hp i) ↔
      c = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  -- The zeroth coefficient of a multiple of `p` vanishes.
  have h := map_dvd (WittVector.constantCoeff (p := p) (R := S))
    ((smul_standardChain_affineSimpleTransvection_eq_iff hn).1 h)
  rw [map_natCast, hS, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa using h.symm

variable [PerfectRing S p]

/-- All members but one of a chain in relative position `s` to the standard chain are standard. -/
private theorem apply_eq_standardChain_of_forall_perfectField (hS : (p : S) = 0)
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        (affineSimpleReflection n t)
        (standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    {i : Fin (n + 1)} (hi : i ≠ (affineSimpleRootIndex n t).1) : Λ i = standardChain hp i :=
  (eq_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦
    have hpK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
    ((h φ).apply_eq_of_ne hi).symm.trans
      (awayNatCastBaseChange_standardChain (WittVector.map φ) hp hpK i).symm

/-- For `n = 0` the simple reflection is `1`, and so `Λ` is the standard chain. -/
private theorem eq_standardChain_of_forall_perfectField {t : Option (Fin 0)}
    {Λ : Fin (0 + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (0 + 1) → Localization.Away (p : 𝕎 S))} (hS : (p : S) = 0)
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        (affineSimpleReflection 0 t)
        (standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) : Λ = standardChain hp := by
  refine funext fun i ↦ (eq_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦ ?_
  have h := (hasChainPosition_one_iff.1 (affineSimpleReflection_zero t ▸ h φ)).2
  rw [← congrFun h i, awayNatCastBaseChange_standardChain (WittVector.map φ) hp]

/-- The remaining member `Λ a` of a chain in relative position `s` to the standard chain contains
the translate of the corresponding standard lattice by `x_t([c]) m_s` for some `c`. -/
private theorem exists_smul_standardChain_le_of_forall_perfectField (hS : (p : S) = 0)
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        (affineSimpleReflection n t)
        (standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) :
    ∃ c : S, (affineSimpleTransvection t (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
      (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
        iwahoriWeylLift (hp).unit (affineSimpleReflection n t)) •
          standardChain hp (affineSimpleRootIndex n t).1 ≤ Λ (affineSimpleRootIndex n t).1 := by
  cases subsingleton_or_nontrivial S
  · exact ⟨0, (le_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦
      (not_nontrivial S φ.domain_nontrivial).elim⟩
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨0, by simp [eq_standardChain_of_forall_perfectField hS h]⟩
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hS
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  have hpK (K : Type u) [Field K] :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  have hlow : ProjectiveLattice.diagonal
      (fun k ↦ if (affineSimpleRootIndex n t).1 ≤ k then 1 else 0) hp ≤
        Λ (affineSimpleRootIndex n t).1 :=
    (le_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦ by
      rw [awayNatCastBaseChange_diagonal _ _ hp (hpK K)]
      exact (h φ).diagonal_le_apply_and_apply_le_diagonal.1
  have hup : Λ (affineSimpleRootIndex n t).1 ≤ ProjectiveLattice.diagonal
      (fun k ↦ (if (affineSimpleRootIndex n t).1 < k then 1 else 0) -
        if k = (affineSimpleRootIndex n t).2 then 1 else 0) hp :=
    (le_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦ by
      rw [awayNatCastBaseChange_diagonal _ _ hp (hpK K)]
      exact (h φ).diagonal_le_apply_and_apply_le_diagonal.2
  obtain ⟨v, hv, hvb⟩ := exists_mem_apply_eq_zpow_of_forall_perfectField hS
    (b := (affineSimpleRootIndex n t).2)
    (m := (if (affineSimpleRootIndex n t).1 < (affineSimpleRootIndex n t).2 then 1 else 0) - 1)
    (fun v hv ↦ by
      obtain ⟨y, hy⟩ := mem_diagonal.1 (hup hv) (affineSimpleRootIndex n t).2
      rw [ite_eq_left rfl] at hy
      exact Submodule.mem_span_singleton.2 ⟨y, by rw [hy, Algebra.smul_def, mul_comm]⟩)
    fun K _ _ _ φ ↦ by
      -- Otherwise the base change of `Λ a` is contained in the standard lattice `L a`.
      by_contra! hK
      refine (h φ).not_apply_le (WittVector.irreducible p).not_isUnit hn fun v hv ↦ ?_
      rw [standardChain_def, mem_diagonal]
      intro i
      obtain rfl | hi := eq_or_ne i (affineSimpleRootIndex n t).2
      · obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 (hK v hv)
        exact ⟨y, by rw [← hy, Algebra.smul_def, mul_comm]; simp⟩
      · simpa [hi] using mem_diagonal.1 ((h φ).diagonal_le_apply_and_apply_le_diagonal.2 hv) i
  obtain ⟨z, hz⟩ := mem_diagonal.1 (hup hv) (affineSimpleRootIndex n t).1
  refine ⟨z.coeff 0, affineSimpleTransvection_mul_smul_standardChain_le hlow hv (hup hv)
    (c := z) hvb (by simpa [hab] using hz)
    ((WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius S p) _).1 ?_)⟩
  rw [WittVector.sub_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self]

/-- The case `g = 1` of the existence of the coordinate. -/
private theorem exists_eq_smul_standardChain_of_forall_perfectField (hS : (p : S) = 0)
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        (affineSimpleReflection n t)
        (standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) :
    ∃ c : S, Λ = fun i ↦ (affineSimpleTransvection t
      (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
      (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
        iwahoriWeylLift (hp).unit (affineSimpleReflection n t)) • standardChain hp i := by
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨0, by simpa using eq_standardChain_of_forall_perfectField hS h⟩
  obtain ⟨c, hle⟩ := exists_smul_standardChain_le_of_forall_perfectField hS h
  refine ⟨c, ?_⟩
  set X := affineSimpleTransvection t (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) p)
    (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
      iwahoriWeylLift (hp).unit (affineSimpleReflection n t) with hX
  have hXne (i) (hi : i ≠ (affineSimpleRootIndex n t).1) : X • standardChain hp i = Λ i := by
    rw [hX, mul_smul, iwahoriWeylLift_affineSimpleReflection_smul_standardChain_of_ne hi,
      affineSimpleTransvection_smul_standardChain,
      apply_eq_standardChain_of_forall_perfectField hS h hi]
  refine funext fun i ↦ ?_
  obtain rfl | hi := eq_or_ne i (affineSimpleRootIndex n t).1
  · -- At a perfect field, the two chains agree or are in relative position `s`.
    refine le_antisymm ((le_iff_forall_perfectField hS).2 fun K _ _ _ φ ↦ ?_) hle
    have hpK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
    have hX' : IsStandardChain hpK fun i ↦
        (X • standardChain hp i).awayNatCastBaseChange (WittVector.map φ) :=
      (isStandardChain_iff.2 ⟨X, fun _ ↦ rfl⟩ :
        IsStandardChain hp fun i ↦ X • standardChain hp i).awayNatCastBaseChange _ _
    obtain h' | h' := (h φ).isStandardChain_right.eq_or_hasChainPosition_affineSimpleReflection
      hX' (PrincipalIdealRing.isMaximal_of_irreducible (WittVector.irreducible p)) hn
      fun i hi ↦ by rw [hXne i hi]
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
        iwahoriWeylLift (hp).unit (affineSimpleReflection n t)) • standardChain hp i) = Λ := by
  refine ⟨fun h ↦ existsUnique_of_exists_of_unique ?_ fun c d hc hd ↦
    (smul_standardChain_affineSimpleTransvection_teichmuller_eq_iff hS hn).1
      (hc.trans hd.symm), ?_⟩
  · -- It suffices to treat the chain `g⁻¹ Λ`, which is in relative position `s` to `L`.
    obtain ⟨c, hc⟩ := exists_eq_smul_standardChain_of_forall_perfectField
      (Λ := fun i ↦ g⁻¹ • Λ i) hS fun K _ _ _ φ ↦ by
        rw [← hasChainPosition_smul_iff
          (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ)) g)]
        simpa only [← awayNatCastBaseChange_GL_smul, smul_inv_smul,
          ← awayNatCastBaseChange_standardChain (WittVector.map φ) hp] using h φ
    exact ⟨c, funext fun i ↦ by rw [mul_assoc, mul_smul, ← congrFun hc i, smul_inv_smul]⟩
  · rintro ⟨c, rfl, -⟩ K _ _ _ φ
    exact (hasChainPosition_affineSimpleReflection_smul_standardChain_iff.2
      ⟨_, rfl⟩).awayNatCastBaseChange _ _

end TauCeti.AffineGrassmannian
