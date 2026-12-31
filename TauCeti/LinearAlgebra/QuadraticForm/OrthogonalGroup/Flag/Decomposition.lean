/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Complement.Local
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Flag.Levi
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Stabilizer

/-!
# The Levi decomposition of the stabilizer of an isotropic flag

Let `(e₁, f₁), …, (e_r, f_r)` be mutually orthogonal hyperbolic pairs for a quadratic form `Q` over
a commutative ring (`QuadraticMap.IsHyperbolicFamily`), with polar form `B = polar Q`. Let `P` be
the stabilizer in `SO(Q)` of the isotropic flag `⟨e₁⟩ ⊂ ⋯ ⊂ ⟨e₁, …, e_r⟩ = X`, let `L` be its Levi
subgroup, preserving every line `⟨eᵢ⟩` and `⟨fᵢ⟩`, and let `N` be its unipotent subgroup, acting
trivially on the successive quotients of the flag and on `X^⊥ / X`. This file proves that
`P = N ⋊ L`: the subgroup `N` is normal in `P`
(`QuadraticMap.normal_flagUnipotent_subgroupOf`), and `L` is a complement of it, in the sense of
`Subgroup.IsLocalComplement`. The general theory of local complements then provides the unique
factorization `p = n m` (`Subgroup.IsLocalComplement.existsUnique`), the projection `P →* L` with
kernel `N` (`Subgroup.IsLocalComplement.rightProjection`) and the isomorphism `N ⋊ L ≃* P`
(`Subgroup.IsLocalComplement.semidirectProductMulEquiv`). This file describes the projection on the
`eᵢ` and on `X^⊥`.

The ring is arbitrary, and neither finiteness of the module nor regularity of `Q` is needed. The
orthogonal complement of the `eᵢ` and `fᵢ` may be zero, so the maximal flags of split forms are
included. Over a field of characteristic not two, for a finite-dimensional nondegenerate `Q`, the
groups `P`, `N` and `L` are the groups of rational points of a parabolic subgroup, of its unipotent
radical and of a Levi subgroup; in general, "Levi decomposition" means just the statement above,
that `N` is normal in `P` with complement `L`. An orthogonal Bessel datum is a hyperbolic family
with an anisotropic vector orthogonal to it, and `TauCeti.OrthogonalBesselDatum.isHyperbolicFamily`
gives the decomposition of the flag stabilizer of the datum.

The factorization is found by moving `g f₁, …, g f_r` back to the lines `⟨f₁⟩, …, ⟨f_r⟩` one at a
time by Eichler transvections `E_{eᵢ, x}` in `N`. These have determinant one on any module, so the
factor in `L` has determinant one as well.

## Main results

* `QuadraticMap.IsHyperbolicFamily.isLocalComplement_flagUnipotent_leviSubgroup`: the Levi
  decomposition, `N ∩ L = 1` and `P = N L`.
* `QuadraticMap.IsHyperbolicFamily.coe_leviUnits_rightProjection`: the projection of `p ∈ P` to `L`
  scales `eᵢ` by `B (fᵢ, p eᵢ)`.
* `QuadraticMap.IsHyperbolicFamily.apply_sub_rightProjection_apply_mem_spanFlag`: on `X^⊥`, the
  element `p ∈ P` and its projection to `L` agree modulo `X`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 (the parabolic subgroups of isotropic flags) and §2.4 (the
  unipotent group of a complete isotropic flag).
* The statement of the decomposition is adapted from the Levi decomposition of the flag stabilizers
  of `GSpin(V)` in GSpinGGP (https://github.com/SamPease/GSpinGGP at commit
  b69447a05c3d3594b785b81228655c65062a7365, Apache 2.0, Copyright 2026 Samantha Pease):
  `GSpinGGP/GGP/Cocharacter.lean` (`IsFlagSplitting.exists_levi_decomp`) and
  `GSpinGGP/GGP/LeviSubgroup.lean` (`IsFlagSplitting.flagLevi_inf_flagUnip`). The proofs, for
  `SO(Q)` over a commutative ring, are new.
-/

public section

open TauCeti TauCeti.QuadraticMap

namespace QuadraticMap.IsHyperbolicFamily

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} {r : ℕ}
  {e f : Fin r → M} (h : IsHyperbolicFamily Q e f)

include h

/-! ### The Levi decomposition -/

/-- The coefficients of a combination of the `eᵢ` are its pairings with the `fᵢ`. -/
private theorem polar_right_sum_smul_left (c : Fin r → R) (k : Fin r) :
    polar Q (f k) (∑ i, c i • e i) = c k := by
  rw [← polarBilin_apply_apply, map_sum]
  simp [polar_comm Q (f k), h.polar_left_right_eq_ite]

/-- The unipotent subgroup and the Levi subgroup meet trivially. -/
private theorem disjoint_flagUnipotent_leviSubgroup :
    Disjoint (flagUnipotent Q e) h.leviSubgroup := by
  refine Subgroup.disjoint_def.mpr fun {g} hN hL ↦ ?_
  obtain ⟨hNe, hNv⟩ := mem_flagUnipotent_iff.mp hN
  have hO := polar_apply_of_mem_orthogonalGroup
    (specialOrthogonalGroup_le_orthogonalGroup Q g.property)
  -- The scalars by which `g` acts on the `eᵢ` are trivial, so `g` fixes every `fᵢ`.
  have ht : h.leviUnits ⟨g, hL⟩ = 1 := by
    funext i
    ext
    have hi := h.polar_right_eq_zero_of_mem_spanFlag (hNe i)
    rw [polar_sub_left, h.polar_left_right, sub_eq_zero] at hi
    simpa only [coe_leviUnits_apply, polar_comm Q (f i), Pi.one_apply, Units.val_one] using hi
  have hf (i : Fin r) : (g : M ≃ₗ[R] M) (f i) = f i := by
    simpa [ht] using h.apply_right_eq_leviUnits_inv_smul ⟨g, hL⟩ i
  -- For `v` orthogonal to the `eᵢ`, `g v - v` lies in `X` and is orthogonal to every `fᵢ`.
  have hX {v : M} (hv : ∀ i, polar Q (e i) v = 0) : (g : M ≃ₗ[R] M) v = v := by
    obtain ⟨c, -, hc⟩ := mem_spanFlag_iff.mp (hNv v hv)
    have hc0 (k : Fin r) : c k = 0 := by
      rw [← h.polar_right_sum_smul_left c k, hc, polar_sub_right, sub_eq_zero]
      simpa only [hf k] using hO (f k) v
    rw [← sub_eq_zero, ← hc]
    simp [hc0]
  -- Every vector is the sum of such a `v` and a combination of the `fᵢ`.
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  have hv := hX (v := v - ∑ i, polar Q (e i) v • f i) fun k ↦ by
    rw [← polarBilin_apply_apply, map_sub, map_sum]
    simp [h.polar_left_right_eq_ite]
  simpa [hf] using hv

/-- For a singular `y` with `B (eᵢ, y) = 1` orthogonal to `eₖ` and `fₖ` for `k < i`, an element of
`N` sends `fᵢ` to `y` and fixes all `fₖ` with `k < i`. -/
private theorem exists_mem_flagUnipotent_apply_right_eq (i : Fin r) {y : M} (hy : Q y = 0)
    (hey : polar Q (e i) y = 1)
    (hky : ∀ k < i, polar Q (e k) y = 0 ∧ polar Q (f k) y = 0) :
    ∃ n ∈ flagUnipotent Q e, (n : M ≃ₗ[R] M) (f i) = y ∧
      ∀ k < i, (n : M ≃ₗ[R] M) (f k) = f k := by
  obtain ⟨x, hex, hf, hfix⟩ := exists_transvection_apply_eq_of_isUnit_polar (h.left_isotropic i)
    (x := f i) (y := y) (by rw [hy, h.right_isotropic]) (by simp [h.polar_left_right])
    (by rw [hey, h.polar_left_right])
  -- The transvection fixes `eₖ` for `k ≤ i` and moves it by `-B (eₖ, x) • eᵢ`, so `x` is
  -- orthogonal to these `eₖ`.
  have hx (k : Fin r) (hk : k ≤ i) : polar Q (e k) x = 0 := by
    have he := hfix (e k) (h.polar_left_left_eq_zero k i) (by
      rcases hk.eq_or_lt with rfl | hk
      · rw [hey, h.polar_left_right]
      · rw [(hky k hk).1, h.polar_left_right_of_ne hk.ne])
    simpa [transvection_apply, h.polar_left_left_eq_zero k i, polar_smul_right, polar_sub_right,
      polar_comm Q (f i), h.polar_left_right] using congrArg (polar Q (f i)) he
  exact ⟨_, transvection_mem_flagUnipotent (h.left_isotropic i)
    (fun k ↦ h.polar_left_left_eq_zero k i) hx, hf, fun k hk ↦
    hfix _ (h.polar_right_left_of_ne hk.ne) (by rw [h.polar_right_right hk.ne, (hky k hk).2])⟩

/-- If `g` stabilizes the flag and preserves the lines `⟨fₖ⟩` for `k < i`, it preserves the line
`⟨eᵢ⟩`. -/
private theorem apply_left_mem_of_forall_lt {g : specialOrthogonalGroup Q}
    (hg : g ∈ flagStabilizer Q e) (i : Fin r)
    (hgk : ∀ k < i, (g : M ≃ₗ[R] M) (f k) ∈ R ∙ f k) : (g : M ≃ₗ[R] M) (e i) ∈ R ∙ e i := by
  obtain ⟨c, hc, hce⟩ := mem_spanFlag_iff.mp
    (apply_mem_spanFlag_of_mem_flagStabilizer hg (apply_mem_spanFlag (Nat.lt_succ_self i)))
  -- The coefficient of `g eᵢ` on `eₖ` is its pairing with `fₖ`, which vanishes for `k < i`.
  have hck (k : Fin r) (hk : k ≠ i) : c k = 0 := by
    rcases lt_or_gt_of_ne hk with hk | hk
    · calc c k = polar Q (f k) ((g : M ≃ₗ[R] M) (e i)) := by
            rw [← hce, h.polar_right_sum_smul_left]
        _ = polar Q (f k) ((g : M ≃ₗ[R] M) (e k)) * polar Q (f k) (e i) :=
            polar_apply_of_apply_mem_span_singleton
              (specialOrthogonalGroup_le_orthogonalGroup Q g.property) (hgk k hk)
              ((polar_comm _ _ _).trans (h.polar_left_right k)) _
        _ = 0 := by rw [h.polar_right_left_of_ne hk.ne, mul_zero]
    · exact hc k hk
  rw [← hce, Finset.sum_eq_single i (fun k _ hk ↦ by rw [hck k hk, zero_smul]) (by simp)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- One step of the factorization: if `g` stabilizes the flag and preserves the lines `⟨fₖ⟩` for
`k < i`, then `n⁻¹ g` preserves the line `⟨fᵢ⟩` for some `n ∈ N` fixing all `fₖ` with `k < i`. -/
private theorem exists_inv_mul_apply_right_mem {g : specialOrthogonalGroup Q}
    (hg : g ∈ flagStabilizer Q e) (i : Fin r)
    (hgk : ∀ k < i, (g : M ≃ₗ[R] M) (f k) ∈ R ∙ f k) :
    ∃ n ∈ flagUnipotent Q e, ((n⁻¹ * g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (f i) ∈ R ∙ f i ∧
      ∀ k < i, (n : M ≃ₗ[R] M) (f k) = f k := by
  have hO := specialOrthogonalGroup_le_orthogonalGroup Q g.property
  have hge (k : Fin r) (hk : k ≤ i) : (g : M ≃ₗ[R] M) (e k) ∈ R ∙ e k :=
    h.apply_left_mem_of_forall_lt hg k fun l hl ↦ hgk l (hl.trans_le hk)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hge i le_rfl)
  -- `g fᵢ` pairs with `eᵢ` to `t⁻¹`, so `y = t • g fᵢ` satisfies the previous lemma.
  have hts : polar Q (e i) ((g : M ≃ₗ[R] M) (f i)) * t = 1 := by
    simpa only [← ht, polar_smul_left, smul_eq_mul, h.polar_left_right, mul_comm t] using
      polar_apply_of_mem_orthogonalGroup hO (e i) (f i)
  obtain ⟨n, hn, hnf, hnk⟩ := h.exists_mem_flagUnipotent_apply_right_eq i
    (y := t • (g : M ≃ₗ[R] M) (f i))
    (by rw [QuadraticMap.map_smul, map_app_of_mem_orthogonalGroup hO, h.right_isotropic,
      smul_zero])
    (by rw [polar_smul_right, smul_eq_mul, mul_comm, hts]) fun k hk ↦ by
      have hek : polar Q (e k) ((g : M ≃ₗ[R] M) (f i)) = 0 := by
        rw [polar_apply_of_apply_mem_span_singleton hO (hge k hk.le) (h.polar_left_right k),
          h.polar_left_right_of_ne hk.ne, mul_zero]
      have hfk : polar Q (f k) ((g : M ≃ₗ[R] M) (f i)) = 0 := by
        rw [polar_apply_of_apply_mem_span_singleton hO (hgk k hk)
          ((polar_comm _ _ _).trans (h.polar_left_right k)), h.polar_right_right hk.ne, mul_zero]
      simp [polar_smul_right, hek, hfk]
  refine ⟨n, hn, Submodule.mem_span_singleton.mpr
    ⟨polar Q (e i) ((g : M ≃ₗ[R] M) (f i)), ?_⟩, hnk⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp, LinearEquiv.coe_inv]
  refine (LinearEquiv.eq_symm_apply _).mpr ?_
  calc (n : M ≃ₗ[R] M) (polar Q (e i) ((g : M ≃ₗ[R] M) (f i)) • f i)
      = polar Q (e i) ((g : M ≃ₗ[R] M) (f i)) • t • (g : M ≃ₗ[R] M) (f i) := by
        rw [map_smul, hnf]
    _ = (g : M ≃ₗ[R] M) (f i) := by rw [smul_smul, hts, one_smul]

/-- Every element of the flag stabilizer is a product `n m` with `n ∈ N` and `m` in the Levi
subgroup. -/
private theorem exists_inv_mul_mem_leviSubgroup {g : specialOrthogonalGroup Q}
    (hg : g ∈ flagStabilizer Q e) : ∃ n ∈ flagUnipotent Q e, n⁻¹ * g ∈ h.leviSubgroup := by
  have hP {n : specialOrthogonalGroup Q} (hn : n ∈ flagUnipotent Q e) :
      n⁻¹ * g ∈ flagStabilizer Q e :=
    mul_mem (inv_mem (flagUnipotent_le_flagStabilizer hn)) hg
  -- After `j` steps, `n⁻¹ g` preserves the lines `⟨fₖ⟩` for `k < j`.
  have key (j : ℕ) : ∃ n ∈ flagUnipotent Q e, ∀ k : Fin r, (k : ℕ) < j →
      ((n⁻¹ * g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (f k) ∈ R ∙ f k := by
    induction j with
    | zero => exact ⟨1, one_mem _, fun k hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨n, hn, hnk⟩ := ih
      by_cases hj : j < r
      · obtain ⟨n', hn', hni, hnk'⟩ := h.exists_inv_mul_apply_right_mem (hP hn) ⟨j, hj⟩ hnk
        refine ⟨n * n', mul_mem hn hn', fun k hk ↦ ?_⟩
        rw [mul_inv_rev, mul_assoc]
        rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with hkj | hkj
        · rwa [show k = ⟨j, hj⟩ from Fin.ext hkj]
        · -- `n'⁻¹` fixes `fₖ`, so it maps the line `⟨fₖ⟩` into itself.
          have hfix : (n' : M ≃ₗ[R] M).symm (f k) = f k :=
            (LinearEquiv.symm_apply_eq _).mpr (hnk' k hkj).symm
          have hle : R ∙ f k ≤ (R ∙ f k).comap (n' : M ≃ₗ[R] M).symm.toLinearMap :=
            (Submodule.span_singleton_le_iff_mem _ _).mpr
              (by simp [hfix, Submodule.mem_span_singleton_self])
          simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp, LinearEquiv.coe_inv,
            Submodule.mem_comap, LinearEquiv.coe_toLinearMap] using hle (hnk k hkj)
      · exact ⟨n, hn, fun k _ ↦ hnk k (k.isLt.trans_le (not_lt.mp hj))⟩
  obtain ⟨n, hn, hnk⟩ := key r
  exact ⟨n, hn, h.mem_leviSubgroup_iff.mpr fun k ↦
    ⟨h.apply_left_mem_of_forall_lt (hP hn) k fun l _ ↦ hnk l l.isLt, hnk k k.isLt⟩⟩

/-- **The Levi decomposition.** In the stabilizer `P` of the flag of the `eᵢ`, the Levi subgroup `L`
is a complement of the unipotent subgroup `N`: `N ∩ L = 1` and `P = N L`. As `N` is normal in `P`
(`QuadraticMap.normal_flagUnipotent_subgroupOf`), `P` is the semidirect product `N ⋊ L`
(`Subgroup.IsLocalComplement.semidirectProductMulEquiv`). -/
theorem isLocalComplement_flagUnipotent_leviSubgroup :
    (flagUnipotent Q e).IsLocalComplement h.leviSubgroup (flagStabilizer Q e) where
  inf_eq_bot := h.disjoint_flagUnipotent_leviSubgroup.eq_bot
  sup_eq := by
    refine le_antisymm (sup_le flagUnipotent_le_flagStabilizer h.leviSubgroup_le_flagStabilizer)
      fun g hg ↦ ?_
    obtain ⟨n, hn, hm⟩ := h.exists_inv_mul_mem_leviSubgroup hg
    simpa using Subgroup.mul_mem_sup hn hm

/-! ### The projection to the Levi subgroup -/

/-- An element `p` of the flag stabilizer acts as its projection to the Levi subgroup followed by
its component in `N`. -/
private theorem leftProjection_apply_rightProjection_apply (p : flagStabilizer Q e) (v : M) :
    ((h.isLocalComplement_flagUnipotent_leviSubgroup.leftProjection p :
      specialOrthogonalGroup Q) : M ≃ₗ[R] M)
        (((h.isLocalComplement_flagUnipotent_leviSubgroup.rightProjection p :
          specialOrthogonalGroup Q) : M ≃ₗ[R] M) v) =
      ((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v := by
  rw [← mul_apply_eq_comp, ← Subgroup.coe_mul,
    h.isLocalComplement_flagUnipotent_leviSubgroup.leftProjection_mul_rightProjection]

/-- The projection of `p` to the Levi subgroup along `N` scales `eᵢ` by `B (fᵢ, p eᵢ)`. -/
@[simp]
theorem coe_leviUnits_rightProjection (p : flagStabilizer Q e) (i : Fin r) :
    (h.leviUnits (h.isLocalComplement_flagUnipotent_leviSubgroup.rightProjection p) i : R) =
      polar Q (f i) (((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (e i)) := by
  -- With `m` the projection of `p`, the factor of `p` in `N` moves `m eᵢ` only within
  -- `⟨e₁, …, e_{i-1}⟩`, orthogonal to `fᵢ`.
  have hmem := h.polar_right_eq_zero_of_mem_spanFlag
    (apply_sub_mem_spanFlag_of_mem_flagUnipotent
      (h.isLocalComplement_flagUnipotent_leviSubgroup.leftProjection p).property
      (apply_mem_spanFlag_of_mem_flagStabilizer (h.leviSubgroup_le_flagStabilizer
        (h.isLocalComplement_flagUnipotent_leviSubgroup.rightProjection p).property)
        (apply_mem_spanFlag (Nat.lt_succ_self i))))
  rw [leftProjection_apply_rightProjection_apply, polar_sub_left, sub_eq_zero] at hmem
  simpa only [coe_leviUnits_apply, polar_comm Q (f i)] using hmem.symm

/-- The projection of `p` to the Levi subgroup along `N` acts on the vectors orthogonal to every
`eᵢ` as `p` does, modulo the span of the `eᵢ`. -/
theorem apply_sub_rightProjection_apply_mem_spanFlag (p : flagStabilizer Q e) {v : M}
    (hv : ∀ i, polar Q (e i) v = 0) :
    ((p : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v -
      ((h.isLocalComplement_flagUnipotent_leviSubgroup.rightProjection p :
        specialOrthogonalGroup Q) : M ≃ₗ[R] M) v ∈ spanFlag R e r := by
  set m := h.isLocalComplement_flagUnipotent_leviSubgroup.rightProjection p with hm
  -- The vector `m v` is orthogonal to every `eᵢ` too, so the factor of `p` in `N` moves it only
  -- within the span of the `eᵢ`.
  have hmem := (mem_flagUnipotent_iff.mp
    (h.isLocalComplement_flagUnipotent_leviSubgroup.leftProjection p).property).2
    (((m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v) fun i ↦ by
      rw [polar_apply_of_apply_mem_span_singleton
        (specialOrthogonalGroup_le_orthogonalGroup Q m.val.property)
        (h.mem_leviSubgroup_iff.mp m.property i).1 (h.polar_left_right i), hv, mul_zero]
  rwa [hm, leftProjection_apply_rightProjection_apply] at hmem

end QuadraticMap.IsHyperbolicFamily
