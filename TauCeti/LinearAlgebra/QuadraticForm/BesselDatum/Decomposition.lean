/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum.Levi
public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum.Unipotent
import TauCeti.GroupTheory.Complement.Basic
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
file proves that `P = L ⋉ N_ℓ`, so that `N_ℓ` is the kernel of a projection `P → L` restricting to
the identity on `L`.

No finiteness of the module and no regularity of `Q` are needed. The factorization is found by
moving `g e₋₁, …, g e₋ℓ` back to the lines `⟨e₋₁⟩, …, ⟨e₋ℓ⟩` one at a time by Eichler
transvections `E_{eᵢ, x}` in `N_ℓ`. These have determinant one on any module, so the factor
in `L` has determinant one as well.

## Main definitions

* `TauCeti.OrthogonalBesselDatum.flagProjection`: the projection `P →* L` along `N_ℓ`.

## Main results

* `TauCeti.OrthogonalBesselDatum.besselUnipotent_le_flagStabilizer`,
  `TauCeti.OrthogonalBesselDatum.normal_besselUnipotent_subgroupOf` (an instance): `N_ℓ` is a
  normal subgroup of `P`.
* `TauCeti.OrthogonalBesselDatum.disjoint_leviSubgroup_besselUnipotent`: `L ∩ N_ℓ = 1`.
* `TauCeti.OrthogonalBesselDatum.exists_mem_leviSubgroup_mem_besselUnipotent_mul_eq`,
  `TauCeti.OrthogonalBesselDatum.leviSubgroup_sup_besselUnipotent`: `P = L N_ℓ`.
* `TauCeti.OrthogonalBesselDatum.isComplement'_leviSubgroup_besselUnipotent`: every element of `P`
  is uniquely `m n` with `m ∈ L` and `n ∈ N_ℓ`.
* `TauCeti.OrthogonalBesselDatum.ker_flagProjection`: the kernel of the projection is `N_ℓ`.
* `TauCeti.OrthogonalBesselDatum.coe_leviUnits_flagProjection`,
  `TauCeti.OrthogonalBesselDatum.apply_sub_flagProjection_apply_mem_spanFlag`: the projection of
  `p` scales `eᵢ` by `B (e₋ᵢ, p eᵢ)`, and acts on `X^⊥` as `p` does modulo `X`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 (the parabolic subgroups of isotropic flags) and §2.4 (the
  unipotent group `N_ℓ`).
* The statements of the decomposition and the construction of the projection are adapted from the
  Levi decomposition of the flag stabilizers of `GSpin(V)` in GSpinGGP
  (https://github.com/SamPease/GSpinGGP at commit b69447a05c3d3594b785b81228655c65062a7365,
  Apache 2.0, Copyright 2026 Samantha Pease): `GSpinGGP/GGP/Cocharacter.lean`
  (`IsFlagSplitting.exists_levi_decomp`), `GSpinGGP/GGP/LeviSubgroup.lean`
  (`IsFlagSplitting.flagLevi_inf_flagUnip`) and `GSpinGGP/HarmonicAnalysis/LeviComplement.lean`
  (`Subgroup.IsComplement'.proj`). The proofs of the trivial intersection and of the factorization
  (by Eichler transvections), for `SO(Q)` over a commutative ring, are new.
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

/-- The Levi subgroup and the Bessel unipotent subgroup meet trivially. -/
theorem disjoint_leviSubgroup_besselUnipotent : Disjoint D.leviSubgroup D.besselUnipotent := by
  refine Subgroup.disjoint_def.mpr fun {g} hL hN ↦ ?_
  obtain ⟨hNe, hNv⟩ := D.mem_besselUnipotent_iff.mp hN
  have hO := associated_apply_of_mem_orthogonalGroup
    (specialOrthogonalGroup_le_orthogonalGroup Q g.property)
  -- The scalars by which `g` acts on the `eᵢ` are trivial, so `g` fixes every `eᵢ` and `e₋ᵢ`.
  have ht : D.leviUnits ⟨g, hL⟩ = 1 := by
    funext i
    ext
    have h := D.associated_f_eq_zero_of_mem_spanFlag (hNe i)
    rw [map_sub, LinearMap.sub_apply, D.associated_e_f, ite_eq_left rfl, sub_eq_zero] at h
    rw [coe_leviUnits_apply, associated_isSymm, h, Pi.one_apply, Units.val_one]
  have he (i : Fin ℓ) : (g : M ≃ₗ[R] M) (D.e i) = D.e i := by
    simpa [ht] using D.apply_e_eq_leviUnits_smul ⟨g, hL⟩ i
  have hf (i : Fin ℓ) : (g : M ≃ₗ[R] M) (D.f i) = D.f i := by
    simpa [ht] using D.apply_f_eq_leviUnits_inv_smul ⟨g, hL⟩ i
  -- On the middle space `g v - v` lies in `X` and in the middle space, hence vanishes.
  have hm {v : M} (hv : v ∈ D.middleSpace) : (g : M ≃ₗ[R] M) v = v := by
    obtain ⟨hve, hvf⟩ := D.mem_middleSpace_iff.mp hv
    refine sub_eq_zero.mp (Submodule.disjoint_def.mp D.isCompl_span_middleSpace.disjoint _
      (spanFlag_le_iff.mpr (fun k _ ↦ Submodule.subset_span (Or.inl ⟨k, rfl⟩)) (hNv v hve))
      (D.mem_middleSpace_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩))
    · rw [map_sub, hve, sub_zero, ← he i, hO, hve]
    · rw [map_sub, hvf, sub_zero, ← hf i, hO, hvf]
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.ext_on_codisjoint
    D.isCompl_span_middleSpace.codisjoint (LinearMap.eqOn_span' ?_)
    fun v hv ↦ by simpa using hm hv))
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · simpa using he i
  · simpa using hf i

/-! ### The Levi decomposition -/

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

/-- **The Levi decomposition, existence.** Every element of the flag stabilizer is a product `m n`
of an element `m` of the Levi subgroup and an element `n` of the Bessel unipotent subgroup. -/
theorem exists_mem_leviSubgroup_mem_besselUnipotent_mul_eq {g : specialOrthogonalGroup Q}
    (hg : g ∈ D.flagStabilizer) :
    ∃ m ∈ D.leviSubgroup, ∃ n ∈ D.besselUnipotent, m * n = g := by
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
  have hm : n⁻¹ * g ∈ D.leviSubgroup := D.mem_leviSubgroup_iff.mpr fun k ↦ hnk k k.isLt
  -- `g = n m = m (m⁻¹ n m)`, and `m` normalizes `N_ℓ`.
  refine ⟨n⁻¹ * g, hm, (n⁻¹ * g)⁻¹ * n * (n⁻¹ * g), ?_, by group⟩
  simpa using D.mul_mul_inv_mem_besselUnipotent
    (D.mem_flagStabilizer_iff.mp (D.leviSubgroup_le_flagStabilizer (inv_mem hm))) hn

/-- The Levi subgroup and the Bessel unipotent subgroup generate the flag stabilizer. -/
theorem leviSubgroup_sup_besselUnipotent :
    D.leviSubgroup ⊔ D.besselUnipotent = D.flagStabilizer := by
  refine le_antisymm (sup_le D.leviSubgroup_le_flagStabilizer D.besselUnipotent_le_flagStabilizer)
    fun g hg ↦ ?_
  obtain ⟨m, hm, n, hn, rfl⟩ := D.exists_mem_leviSubgroup_mem_besselUnipotent_mul_eq hg
  exact Subgroup.mul_mem_sup hm hn

/-- **The Levi decomposition.** Inside the flag stabilizer, the Levi subgroup and the Bessel
unipotent subgroup are complements: every element of the flag stabilizer is uniquely `m n` with `m`
in the Levi subgroup and `n` in `N_ℓ`. As `N_ℓ` is normal
(`normal_besselUnipotent_subgroupOf`), the flag stabilizer is the semidirect product of the two. -/
theorem isComplement'_leviSubgroup_besselUnipotent :
    (D.leviSubgroup.subgroupOf D.flagStabilizer).IsComplement'
      (D.besselUnipotent.subgroupOf D.flagStabilizer) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_def.mpr fun hL hN ↦ Subtype.ext <|
      Subgroup.disjoint_def.mp D.disjoint_leviSubgroup_besselUnipotent hL hN)
    (Set.eq_univ_iff_forall.mpr fun g ↦ ?_)
  obtain ⟨m, hm, n, hn, hmn⟩ :=
    D.exists_mem_leviSubgroup_mem_besselUnipotent_mul_eq g.property
  exact ⟨⟨m, D.leviSubgroup_le_flagStabilizer hm⟩, hm,
    ⟨n, D.besselUnipotent_le_flagStabilizer hn⟩, hn, Subtype.ext hmn⟩

/-! ### The projection to the Levi subgroup -/

/-- The projection of the flag stabilizer to its Levi subgroup along the Bessel unipotent subgroup
`N_ℓ`: it sends `m n` to `m` for `m` in the Levi subgroup and `n ∈ N_ℓ`
(`flagProjection_eq_iff`). -/
noncomputable def flagProjection : D.flagStabilizer →* D.leviSubgroup :=
  (D.isComplement'_leviSubgroup_besselUnipotent.QuotientMulEquiv.trans
    (Subgroup.subgroupOfEquivOfLe D.leviSubgroup_le_flagStabilizer)).toMonoidHom.comp
    (QuotientGroup.mk' _)

/-- The kernel of the projection to the Levi subgroup is the Bessel unipotent subgroup. -/
@[simp]
theorem ker_flagProjection :
    D.flagProjection.ker = D.besselUnipotent.subgroupOf D.flagStabilizer := by
  ext p
  rw [MonoidHom.mem_ker, flagProjection, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    EmbeddingLike.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- The projection to the Levi subgroup restricts to the identity on the Levi subgroup. -/
@[simp]
theorem flagProjection_inclusion (m : D.leviSubgroup) :
    D.flagProjection (Subgroup.inclusion D.leviSubgroup_le_flagStabilizer m) = m := by
  have h := D.isComplement'_leviSubgroup_besselUnipotent.equiv_fst_eq_self_of_mem_of_one_mem
    (one_mem _) (g := Subgroup.inclusion D.leviSubgroup_le_flagStabilizer m)
    (Subgroup.mem_subgroupOf.mpr m.property)
  simp only [flagProjection, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, Subgroup.IsComplement'.quotientMulEquiv_mk]
  exact Subtype.ext (by rw [Subgroup.subgroupOfEquivOfLe_apply_coe, h, Subgroup.coe_inclusion])

/-- The projection of `p` is the element `m` of the Levi subgroup with `m⁻¹ p ∈ N_ℓ`. -/
theorem flagProjection_eq_iff {p : D.flagStabilizer} {m : D.leviSubgroup} :
    D.flagProjection p = m ↔
      (m : specialOrthogonalGroup Q)⁻¹ * (p : specialOrthogonalGroup Q) ∈ D.besselUnipotent := by
  conv_lhs => rw [← D.flagProjection_inclusion m, MonoidHom.eq_iff, ker_flagProjection,
    Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]

/-- The projection to the Levi subgroup is surjective. -/
theorem flagProjection_surjective : Function.Surjective D.flagProjection :=
  fun m ↦ ⟨_, D.flagProjection_inclusion m⟩

/-- Let `m` be the projection of `p` to the Levi subgroup. If `m⁻¹ p` moves `v` only within a
subspace of the flag, then `p v - m v` lies in that subspace. -/
private theorem apply_sub_flagProjection_apply_mem {p : D.flagStabilizer} {j : ℕ} {v : M}
    (hv : (((D.flagProjection p : specialOrthogonalGroup Q)⁻¹ * (p : specialOrthogonalGroup Q) :
      specialOrthogonalGroup Q) : M ≃ₗ[R] M) v - v ∈ spanFlag R D.e j) :
    ((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v -
      ((D.flagProjection p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v ∈ spanFlag R D.e j := by
  have h := (D.mem_flagStabilizer_iff.mp
    (D.leviSubgroup_le_flagStabilizer (D.flagProjection p).property) j).le
    (Submodule.mem_map_of_mem hv)
  simpa [mul_apply_eq_comp] using h

/-- The projection of `p` to the Levi subgroup scales `eᵢ` by `B (e₋ᵢ, p eᵢ)`. -/
theorem coe_leviUnits_flagProjection (p : D.flagStabilizer) (i : Fin ℓ) :
    (D.leviUnits (D.flagProjection p) i : R) =
      associated Q (D.f i) (((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e i)) := by
  have h := D.associated_f_eq_zero_of_mem_spanFlag
    (D.apply_sub_flagProjection_apply_mem (p := p)
      ((D.mem_besselUnipotent_iff.mp (D.flagProjection_eq_iff.mp rfl)).1 i))
  rw [associated_isSymm, map_sub, sub_eq_zero] at h
  rw [coe_leviUnits_apply, h]

/-- The projection of `p` to the Levi subgroup acts on the vectors orthogonal to every `eᵢ` as `p`
does, modulo the span of the `eᵢ`. -/
theorem apply_sub_flagProjection_apply_mem_spanFlag (p : D.flagStabilizer) {v : M}
    (hv : ∀ i, associated Q (D.e i) v = 0) :
    ((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v -
      ((D.flagProjection p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v ∈ spanFlag R D.e ℓ :=
  D.apply_sub_flagProjection_apply_mem
    ((D.mem_besselUnipotent_iff.mp (D.flagProjection_eq_iff.mp rfl)).2 v hv)

end OrthogonalBesselDatum

end TauCeti
