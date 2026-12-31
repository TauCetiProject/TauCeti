/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Complement.Local
public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum.Levi
public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum.Unipotent
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Stabilizer

/-!
# The Levi decomposition of the flag stabilizer of an orthogonal Bessel datum

Let `D` be an orthogonal Bessel datum of index `ℓ` for a quadratic form `Q` over a commutative ring
in which `2` is invertible, with isotropic vectors `e₁, …, e_ℓ` and dual vectors `e₋₁, …, e₋ℓ`. Let
`P` be the stabilizer in `SO(Q)` of the flag `⟨e₁⟩ ⊂ ⋯ ⊂ ⟨e₁, …, e_ℓ⟩`, let `L` be its Levi
subgroup, preserving every line `⟨eᵢ⟩` and `⟨e₋ᵢ⟩`, and let `N_ℓ` be the Bessel unipotent subgroup,
acting trivially on the successive quotients of the flag and on `X^⊥ / X`, `X = ⟨e₁, …, e_ℓ⟩`. This
file proves that `P = N_ℓ ⋊ L`: the subgroup `N_ℓ` is normal in `P`, and `L` is a complement of it,
in the sense of `Subgroup.IsLocalComplement`. The general theory of local complements then provides
the unique factorization `p = n m` (`Subgroup.IsLocalComplement.existsUnique`), the projection
`P →* L` with kernel `N_ℓ` (`Subgroup.IsLocalComplement.rightProjection`) and the isomorphism
`N_ℓ ⋊ L ≃* P` (`Subgroup.IsLocalComplement.semidirectProductMulEquiv`). This file describes the
projection on `X` and on `X^⊥`.

No finiteness of the module and no regularity of `Q` are needed. The factorization is found by
moving `g e₋₁, …, g e₋ℓ` back to the lines `⟨e₋₁⟩, …, ⟨e₋ℓ⟩` one at a time by Eichler
transvections `E_{eᵢ, x}` in `N_ℓ`. These have determinant one on any module, so the factor
in `L` has determinant one as well.

## Main results

* `TauCeti.OrthogonalBesselDatum.besselUnipotent_le_flagStabilizer`,
  `TauCeti.OrthogonalBesselDatum.normal_besselUnipotent_subgroupOf` (an instance): `N_ℓ` is a
  normal subgroup of `P`.
* `TauCeti.OrthogonalBesselDatum.isLocalComplement_besselUnipotent_leviSubgroup`: the Levi
  decomposition, `N_ℓ ∩ L = 1` and `P = N_ℓ L`.
* `TauCeti.OrthogonalBesselDatum.coe_leviUnits_rightProjection`: the projection of `p ∈ P` to `L`
  scales `eᵢ` by `B (e₋ᵢ, p eᵢ)`, where `B = QuadraticMap.associated Q`.
* `TauCeti.OrthogonalBesselDatum.apply_sub_rightProjection_apply_mem_spanFlag`: on `X^⊥`, the
  element `p ∈ P` and its projection to `L` agree modulo `X`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 (the parabolic subgroups of isotropic flags) and §2.4 (the
  unipotent group `N_ℓ`).
* The statement of the decomposition is adapted from the Levi decomposition of the flag stabilizers
  of `GSpin(V)` in GSpinGGP (https://github.com/SamPease/GSpinGGP at commit
  b69447a05c3d3594b785b81228655c65062a7365, Apache 2.0, Copyright 2026 Samantha Pease):
  `GSpinGGP/GGP/Cocharacter.lean` (`IsFlagSplitting.exists_levi_decomp`) and
  `GSpinGGP/GGP/LeviSubgroup.lean` (`IsFlagSplitting.flagLevi_inf_flagUnip`). The proofs, for
  `SO(Q)` over a commutative ring, are new.
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace TauCeti

namespace OrthogonalBesselDatum

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

/-! ### The Bessel unipotent subgroup in the flag stabilizer -/

/-- The Bessel unipotent subgroup `N_ℓ` stabilizes the isotropic flag. -/
theorem besselUnipotent_le_flagStabilizer : D.besselUnipotent ≤ D.flagStabilizer :=
  fun _ hn ↦ D.mem_flagStabilizer_iff.mpr (D.map_spanFlag_of_mem_besselUnipotent hn)

/-- The Bessel unipotent subgroup `N_ℓ` is normal in the flag stabilizer. -/
instance normal_besselUnipotent_subgroupOf :
    (D.besselUnipotent.subgroupOf D.flagStabilizer).Normal where
  conj_mem _ hn g :=
    D.mul_mul_inv_mem_besselUnipotent (D.mem_flagStabilizer_iff.mp g.property) hn

/-! ### The Levi decomposition -/

variable {D} in
/-- An orthogonal map preserving the lines `⟨eₖ⟩` and `⟨e₋ₖ⟩` preserves orthogonality to `eₖ` and
to `e₋ₖ`. -/
private theorem associated_apply_eq_zero {g : M ≃ₗ[R] M} (hg : g ∈ orthogonalGroup Q) {k : Fin ℓ}
    (he : g (D.e k) ∈ R ∙ D.e k) (hf : g (D.f k) ∈ R ∙ D.f k) {v : M} :
    (associated Q (D.e k) v = 0 → associated Q (D.e k) (g v) = 0) ∧
      (associated Q (D.f k) v = 0 → associated Q (D.f k) (g v) = 0) := by
  have hO := associated_apply_of_mem_orthogonalGroup hg
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hf
  have hab : a * b = 1 := by simpa [← ha, ← hb, mul_comm] using hO (D.e k) (D.f k)
  have hav := hO (D.e k) v
  have hbv := hO (D.f k) v
  rw [← ha, map_smul, LinearMap.smul_apply, smul_eq_mul] at hav
  rw [← hb, map_smul, LinearMap.smul_apply, smul_eq_mul] at hbv
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · linear_combination b * hav + b * hv - associated Q (D.e k) (g v) * hab
  · linear_combination a * hbv + a * hv - associated Q (D.f k) (g v) * hab

/-- The Bessel unipotent subgroup and the Levi subgroup meet trivially. -/
private theorem disjoint_besselUnipotent_leviSubgroup :
    Disjoint D.besselUnipotent D.leviSubgroup := by
  refine Subgroup.disjoint_def.mpr fun {g} hN hL ↦ ?_
  obtain ⟨hNe, hNv⟩ := D.mem_besselUnipotent_iff.mp hN
  have hO := specialOrthogonalGroup_le_orthogonalGroup Q g.property
  have hLe := D.mem_leviSubgroup_iff.mp hL
  -- The scalars by which `g` acts on the `eᵢ` are trivial, so `g` fixes every `eᵢ` and `e₋ᵢ`.
  have ht : D.leviUnits ⟨g, hL⟩ = 1 := by
    funext i
    ext
    have h := D.associated_f_eq_zero_of_mem_spanFlag (hNe i)
    rw [map_sub, LinearMap.sub_apply, D.associated_e_f, ite_eq_left rfl, sub_eq_zero] at h
    rw [coe_leviUnits_apply, associated_isSymm, h, Pi.one_apply, Units.val_one]
  -- On the middle space `g v - v` lies in `X` and in the middle space, hence vanishes.
  have hm {v : M} (hv : v ∈ D.middleSpace) : (g : M ≃ₗ[R] M) v = v := by
    obtain ⟨hve, hvf⟩ := D.mem_middleSpace_iff.mp hv
    refine sub_eq_zero.mp (Submodule.disjoint_def.mp D.isCompl_span_middleSpace.disjoint _
      (spanFlag_le_iff.mpr (fun k _ ↦ Submodule.subset_span (Or.inl ⟨k, rfl⟩)) (hNv v hve))
      (sub_mem (D.mem_middleSpace_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩) hv))
    · exact (associated_apply_eq_zero hO (hLe i).1 (hLe i).2).1 (hve i)
    · exact (associated_apply_eq_zero hO (hLe i).1 (hLe i).2).2 (hvf i)
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.ext_on_codisjoint
    D.isCompl_span_middleSpace.codisjoint (LinearMap.eqOn_span' ?_)
    fun v hv ↦ by simpa using hm hv))
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · simpa [ht] using D.apply_e_eq_leviUnits_smul ⟨g, hL⟩ i
  · simpa [ht] using D.apply_f_eq_leviUnits_inv_smul ⟨g, hL⟩ i

/-- For an isotropic `y` with `B (eᵢ, y) = 1` orthogonal to `eₖ` and `e₋ₖ` for `k < i`, an Eichler
transvection in `N_ℓ` sends `e₋ᵢ` to `y` and fixes `eᵢ` and all `eₖ`, `e₋ₖ` with `k < i`. -/
private theorem exists_mem_besselUnipotent_apply_f_eq (i : Fin ℓ) {y : M} (hy : Q y = 0)
    (hey : associated Q (D.e i) y = 1)
    (hky : ∀ k < i, associated Q (D.e k) y = 0 ∧ associated Q (D.f k) y = 0) :
    ∃ n ∈ D.besselUnipotent, (n : M ≃ₗ[R] M) (D.f i) = y ∧ (n : M ≃ₗ[R] M) (D.e i) = D.e i ∧
      ∀ k < i, (n : M ≃ₗ[R] M) (D.e k) = D.e k ∧ (n : M ≃ₗ[R] M) (D.f k) = D.f k := by
  obtain ⟨x, hex, hf, hfix⟩ := exists_transvection_apply_eq_of_isUnit_polar (D.apply_e i)
    (x := D.f i) (y := y) (by rw [hy, D.apply_f])
    (by simp [polar_eq_two_nsmul_associated, isUnit_of_invertible])
    (by simp [polar_eq_two_nsmul_associated, hey])
  have he : ∀ k ≤ i, transvection Q (D.apply_e i) hex (D.e k) = D.e k := fun k hk ↦ by
    refine hfix _ (by simp [polar_eq_two_nsmul_associated]) ?_
    rcases hk.eq_or_lt with rfl | hk
    · simp [polar_eq_two_nsmul_associated, hey]
    · simp [polar_eq_two_nsmul_associated, (hky k hk).1, hk.ne]
  -- The transvection moves `eₖ` by `-polar Q eₖ x • eᵢ`, so `x` is orthogonal to `eₖ` for `k ≤ i`.
  have hx : ∀ k ≤ i, polar Q (D.e k) x = 0 := fun k hk ↦ by
    have hki : polar Q (D.e k) (D.e i) = 0 := by simp [polar_eq_two_nsmul_associated]
    have h := congrArg (associated Q (D.f i)) (he k hk)
    simpa [transvection_apply, hki] using h
  refine ⟨_, D.transvection_mem_besselUnipotent i hx, hf, he i le_rfl, fun k hk ↦
    ⟨he k hk.le, hfix _ ?_ ?_⟩⟩
  · simp [polar_eq_two_nsmul_associated, hk.ne]
  · simp [polar_eq_two_nsmul_associated, (hky k hk).2]

/-- If `g` stabilizes the flag and preserves the lines `⟨eₖ⟩`, `⟨e₋ₖ⟩` for `k < i`, it preserves
the line `⟨eᵢ⟩`. -/
private theorem apply_e_mem_of_forall_lt {g : specialOrthogonalGroup Q} (hg : g ∈ D.flagStabilizer)
    (i : Fin ℓ) (hgk : ∀ k < i, (g : M ≃ₗ[R] M) (D.e k) ∈ R ∙ D.e k ∧
      (g : M ≃ₗ[R] M) (D.f k) ∈ R ∙ D.f k) : (g : M ≃ₗ[R] M) (D.e i) ∈ R ∙ D.e i := by
  have hO := specialOrthogonalGroup_le_orthogonalGroup Q g.property
  have hmem : (g : M ≃ₗ[R] M) (D.e i) ∈ spanFlag R D.e (i + 1) :=
    (D.mem_flagStabilizer_iff.mp hg _).le
      (Submodule.mem_map_of_mem (apply_mem_spanFlag (Nat.lt_succ_self i)))
  obtain ⟨c, hc, hce⟩ := mem_spanFlag_iff.mp hmem
  -- The coefficient of `g eᵢ` on `eₖ` is its pairing with `e₋ₖ`, which vanishes for `k < i`.
  have hck (k : Fin ℓ) (hk : k ≠ i) : c k = 0 := by
    rcases lt_or_gt_of_ne hk with hk | hk
    · have h := (associated_apply_eq_zero hO (hgk k hk).1 (hgk k hk).2 (v := D.e i)).2
        (by simp [hk.ne])
      simpa [← hce] using h
    · exact hc k hk
  rw [← hce, Finset.sum_eq_single i (fun k _ hk ↦ by rw [hck k hk, zero_smul]) (by simp)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- One step of the factorization: if `g` stabilizes the flag and preserves the lines `⟨eₖ⟩`,
`⟨e₋ₖ⟩` for `k < i`, then `n⁻¹ g` preserves them for `k ≤ i`, for some `n ∈ N_ℓ`. -/
private theorem exists_inv_mul_apply_mem {g : specialOrthogonalGroup Q}
    (hg : g ∈ D.flagStabilizer) (i : Fin ℓ)
    (hgk : ∀ k < i, (g : M ≃ₗ[R] M) (D.e k) ∈ R ∙ D.e k ∧
      (g : M ≃ₗ[R] M) (D.f k) ∈ R ∙ D.f k) :
    ∃ n ∈ D.besselUnipotent, ∀ k ≤ i,
      ((n⁻¹ * g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e k) ∈ R ∙ D.e k ∧
        ((n⁻¹ * g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.f k) ∈ R ∙ D.f k := by
  have hO := specialOrthogonalGroup_le_orthogonalGroup Q g.property
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (D.apply_e_mem_of_forall_lt hg i hgk)
  -- `g e₋ᵢ` pairs with `eᵢ` to `t⁻¹`, so `y = t • g e₋ᵢ` satisfies the previous lemma.
  have hts : t * associated Q (D.e i) ((g : M ≃ₗ[R] M) (D.f i)) = 1 := by
    simpa [← ht] using associated_apply_of_mem_orthogonalGroup hO (D.e i) (D.f i)
  obtain ⟨n, hn, hnf, hne, hnk⟩ := D.exists_mem_besselUnipotent_apply_f_eq i
    (y := t • (g : M ≃ₗ[R] M) (D.f i))
    (by rw [QuadraticMap.map_smul, map_app_of_mem_orthogonalGroup hO, D.apply_f, smul_zero])
    (by simpa using hts) fun k hk ↦ by
      have h := associated_apply_eq_zero hO (hgk k hk).1 (hgk k hk).2 (v := D.f i)
      simp [h.1 (by simp [hk.ne]), h.2 (by simp)]
  refine ⟨n, hn, fun k hk ↦ ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp, LinearEquiv.coe_inv]
  rcases hk.eq_or_lt with rfl | hk
  · refine ⟨?_, Submodule.mem_span_singleton.mpr
      ⟨associated Q (D.e k) ((g : M ≃ₗ[R] M) (D.f k)), ?_⟩⟩
    · rw [← ht, map_smul, (LinearEquiv.symm_apply_eq _).mpr hne.symm]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [LinearEquiv.eq_symm_apply, map_smul, hnf, smul_smul, mul_comm, hts, one_smul]
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (hgk k hk).imp Submodule.mem_span_singleton.mp
      Submodule.mem_span_singleton.mp
    rw [← ha, ← hb, map_smul, map_smul, (LinearEquiv.symm_apply_eq _).mpr (hnk k hk).1.symm,
      (LinearEquiv.symm_apply_eq _).mpr (hnk k hk).2.symm]
    exact ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

/-- Every element of the flag stabilizer is a product `n m` with `n ∈ N_ℓ` and `m` in the Levi
subgroup. -/
private theorem exists_inv_mul_mem_leviSubgroup {g : specialOrthogonalGroup Q}
    (hg : g ∈ D.flagStabilizer) : ∃ n ∈ D.besselUnipotent, n⁻¹ * g ∈ D.leviSubgroup := by
  -- After `j` steps, `n⁻¹ g` preserves the lines `⟨eₖ⟩` and `⟨e₋ₖ⟩` for `k < j`.
  have key (j : ℕ) : ∃ n ∈ D.besselUnipotent, ∀ k : Fin ℓ, (k : ℕ) < j →
      ((n⁻¹ * g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e k) ∈ R ∙ D.e k ∧
        ((n⁻¹ * g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.f k) ∈ R ∙ D.f k := by
    induction j with
    | zero => exact ⟨1, one_mem _, fun k hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨n, hn, hnk⟩ := ih
      by_cases hj : j < ℓ
      · obtain ⟨n', hn', hnk'⟩ := D.exists_inv_mul_apply_mem
          (mul_mem (inv_mem (D.besselUnipotent_le_flagStabilizer hn)) hg) ⟨j, hj⟩ hnk
        refine ⟨n * n', mul_mem hn hn', fun k hk ↦ ?_⟩
        rw [mul_inv_rev, mul_assoc]
        exact hnk' k (Nat.lt_succ_iff.mp hk)
      · exact ⟨n, hn, fun k _ ↦ hnk k (k.isLt.trans_le (not_lt.mp hj))⟩
  obtain ⟨n, hn, hnk⟩ := key ℓ
  exact ⟨n, hn, D.mem_leviSubgroup_iff.mpr fun k ↦ hnk k k.isLt⟩

/-- **The Levi decomposition.** In the flag stabilizer `P`, the Levi subgroup `L` is a complement of
the Bessel unipotent subgroup `N_ℓ`: `N_ℓ ∩ L = 1` and `P = N_ℓ L`. As `N_ℓ` is normal in `P`
(`normal_besselUnipotent_subgroupOf`), `P` is the semidirect product `N_ℓ ⋊ L`
(`Subgroup.IsLocalComplement.semidirectProductMulEquiv`). -/
theorem isLocalComplement_besselUnipotent_leviSubgroup :
    D.besselUnipotent.IsLocalComplement D.leviSubgroup D.flagStabilizer where
  inf_eq_bot := D.disjoint_besselUnipotent_leviSubgroup.eq_bot
  sup_eq := by
    refine le_antisymm (sup_le D.besselUnipotent_le_flagStabilizer D.leviSubgroup_le_flagStabilizer)
      fun g hg ↦ ?_
    obtain ⟨n, hn, hm⟩ := D.exists_inv_mul_mem_leviSubgroup hg
    simpa using Subgroup.mul_mem_sup hn hm

/-! ### The projection to the Levi subgroup -/

/-- An element `p` of the flag stabilizer acts as its projection to the Levi subgroup followed by
its component in `N_ℓ`. -/
private theorem leftProjection_apply_rightProjection_apply (p : D.flagStabilizer) (v : M) :
    ((D.isLocalComplement_besselUnipotent_leviSubgroup.leftProjection p :
      specialOrthogonalGroup Q) : M ≃ₗ[R] M)
        (((D.isLocalComplement_besselUnipotent_leviSubgroup.rightProjection p :
          specialOrthogonalGroup Q) : M ≃ₗ[R] M) v) =
      ((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v := by
  rw [← mul_apply_eq_comp, ← Subgroup.coe_mul,
    D.isLocalComplement_besselUnipotent_leviSubgroup.leftProjection_mul_rightProjection]

/-- The projection of `p` to the Levi subgroup along `N_ℓ` scales `eᵢ` by `B (e₋ᵢ, p eᵢ)`. -/
@[simp]
theorem coe_leviUnits_rightProjection (p : D.flagStabilizer) (i : Fin ℓ) :
    (D.leviUnits (D.isLocalComplement_besselUnipotent_leviSubgroup.rightProjection p) i : R) =
      associated Q (D.f i) (((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e i)) := by
  set m := D.isLocalComplement_besselUnipotent_leviSubgroup.rightProjection p with hm
  -- The factor of `p` in `N_ℓ` moves `m eᵢ` only within `⟨e₁, …, e_{i-1}⟩`, orthogonal to `e₋ᵢ`.
  have hmem : ((m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e i) ∈ spanFlag R D.e (i + 1) := by
    rw [apply_e_eq_leviUnits_smul]
    exact Submodule.smul_mem _ _ (apply_mem_spanFlag (Nat.lt_succ_self i))
  have h := D.associated_f_eq_zero_of_mem_spanFlag
    (D.apply_sub_mem_spanFlag_of_mem_besselUnipotent
      (D.isLocalComplement_besselUnipotent_leviSubgroup.leftProjection p).property hmem)
  rw [hm, leftProjection_apply_rightProjection_apply, ← hm, associated_isSymm, map_sub,
    sub_eq_zero] at h
  rw [coe_leviUnits_apply, h]

/-- The projection of `p` to the Levi subgroup along `N_ℓ` acts on the vectors orthogonal to every
`eᵢ` as `p` does, modulo the span of the `eᵢ`. -/
theorem apply_sub_rightProjection_apply_mem_spanFlag (p : D.flagStabilizer) {v : M}
    (hv : ∀ i, associated Q (D.e i) v = 0) :
    ((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v -
      ((D.isLocalComplement_besselUnipotent_leviSubgroup.rightProjection p :
        specialOrthogonalGroup Q) : M ≃ₗ[R] M) v ∈ spanFlag R D.e ℓ := by
  set m := D.isLocalComplement_besselUnipotent_leviSubgroup.rightProjection p with hm
  have hm' := D.mem_leviSubgroup_iff.mp m.property
  -- The vector `m v` is orthogonal to every `eᵢ` too, so the factor of `p` in `N_ℓ` moves it
  -- only within the span of the `eᵢ`.
  have h := (D.mem_besselUnipotent_iff.mp
    (D.isLocalComplement_besselUnipotent_leviSubgroup.leftProjection p).property).2
    (((m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v) fun i ↦
      (associated_apply_eq_zero (specialOrthogonalGroup_le_orthogonalGroup Q m.val.property)
        (hm' i).1 (hm' i).2).1 (hv i)
  rwa [hm, leftProjection_apply_rightProjection_apply] at h

end OrthogonalBesselDatum

end TauCeti
