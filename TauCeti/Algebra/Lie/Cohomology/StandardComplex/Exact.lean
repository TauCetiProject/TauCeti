/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.StandardComplex.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symbol
public import TauCeti.RingTheory.KoszulComplex.BaseChange
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Module.Filtration.Exact
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Exactness of the standard complex

Let `L` be a Lie algebra over a commutative ring `R` that is free of finite rank as an
`R`-module, and `U = U(L)`. The standard complex `U ⊗ ⋀• L` is exact in positive degrees
(`TauCeti.LieAlgebra.standardComplex_exactAt`). Together with exactness in degree zero
(`TauCeti.LieAlgebra.standardComplex.exact_d_zero_ε`), this makes the standard complex,
augmented by the counit, a resolution of the trivial module `R`.

The proof filters `U ⊗ ⋀ʲ L` by the PBW filtration: in degree `p`, by the image of
`U_{≤ p - j} ⊗ ⋀ʲ L` (`TauCeti.LieAlgebra.standardComplex.filtration`). The differential
`d(u ⊗ x₀ ∧ ⋯ ∧ xₖ) = ∑ ± u xᵢ ⊗ ⋯ + ∑ ± u ⊗ ⁅xᵢ, xⱼ⁆ ∧ ⋯` respects it, and on graded pieces
only the first sum survives. Through the PBW symbol `U_{≤ n} → Sym L`
(`TauCeti.UniversalEnvelopingAlgebra.pbwSymbol`), the graded pieces become `Symⁿ L ⊗ ⋀ʲ L` and
the differential becomes the Koszul differential of `Sym L ⊗ ⋀ L`, which is exact in positive
degrees (`TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`). Exactness on graded
pieces then gives exactness (`TauCeti.exact_of_exact_gradedPiece_map`). Freeness of `L` is used
twice: for the PBW theorem, and to make `⋀ʲ L` flat, so that `U_{≤ n} ⊗ ⋀ʲ L` is a submodule of
`U ⊗ ⋀ʲ L`.

## Main definitions

* `TauCeti.LieAlgebra.standardComplex.filtration`: the PBW filtration of `U ⊗ ⋀ʲ L`.

## Main results

* `TauCeti.LieAlgebra.standardComplex.filtration_le_comap_d`: the differential respects the
  filtration.
* `TauCeti.LieAlgebra.standardComplex.exact_d`: the differentials are exact.
* `TauCeti.LieAlgebra.standardComplex_exactAt`: the standard complex is exact in positive
  degrees.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956,
  Chapter XIII.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  §7.7.
-/

public section

open TensorProduct TauCeti.UniversalEnvelopingAlgebra

universe u v

namespace TauCeti.LieAlgebra.standardComplex

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- The PBW filtration of `U(L) ⊗ ⋀ʲ L` in degree `p`: the span of the `u ⊗ y` with `u` of PBW
degree at most `p - j`. -/
noncomputable def filtration (j : ℕ) (p : ℤ) : Submodule R (U ⊗[R] ⋀[R]^j L) :=
  ⨆ (n : ℕ) (_ : (n + j : ℤ) ≤ p),
    LinearMap.range ((pbwFiltration R L n).subtype.rTensor (⋀[R]^j L))

variable {R L}

/-- A pure tensor `u ⊗ y` with `u ∈ U_{≤ n}` lies in the filtration in every degree `p ≥ n + j`. -/
theorem tmul_mem_filtration {j n : ℕ} {p : ℤ} (hp : (n + j : ℤ) ≤ p) {u : U}
    (hu : u ∈ pbwFiltration R L n) (y : ⋀[R]^j L) : u ⊗ₜ y ∈ filtration R L j p :=
  Submodule.mem_iSup_of_mem n <| Submodule.mem_iSup_of_mem hp ⟨⟨u, hu⟩ ⊗ₜ y, rfl⟩

/-- A pure tensor whose first factor has PBW degree below `n` lies in the filtration in degree
`n + j - 1`. -/
theorem tmul_mem_filtration_of_mem_previous {j n : ℕ} {u : U}
    (hu : u ∈ pbwFiltrationPrevious R L n) (y : ⋀[R]^j L) :
    u ⊗ₜ y ∈ filtration R L j (n + j - 1) := by
  cases n with
  | zero =>
    rw [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu
    simp [hu]
  | succ m =>
    rw [pbwFiltrationPrevious_succ] at hu
    exact tmul_mem_filtration (by push_cast; omega) hu y

variable (R L)

/-- The filtration is increasing. -/
theorem filtration_mono (j : ℕ) : Monotone (filtration R L j) := fun _ _ hpq ↦
  iSup_mono fun _ ↦ iSup_mono' fun h ↦ ⟨h.trans hpq, le_rfl⟩

/-- The filtration vanishes below degree `j`. -/
theorem filtration_eq_bot {j : ℕ} {p : ℤ} (hp : p < j) : filtration R L j p = ⊥ := by
  simp only [filtration, iSup_eq_bot]
  intro n hn
  omega

/-- The filtration is exhaustive. -/
theorem iSup_filtration (j : ℕ) : ⨆ p, filtration R L j p = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | tmul u y =>
    obtain ⟨n, hn⟩ := exists_mem_pbwFiltration R L u
    exact Submodule.mem_iSup_of_mem ((n + j : ℕ) : ℤ) (tmul_mem_filtration (by simp) hn y)
  | add z z' hz hz' => exact add_mem hz hz'

/-- In degree `n + j`, the filtration of `U(L) ⊗ ⋀ʲ L` is the image of `U_{≤ n} ⊗ ⋀ʲ L`. -/
theorem filtration_natCast_add (n j : ℕ) :
    filtration R L j (n + j) =
      LinearMap.range ((pbwFiltration R L n).subtype.rTensor (⋀[R]^j L)) := by
  refine le_antisymm (iSup₂_le fun m hm ↦ ?_) (le_iSup₂_of_le n le_rfl le_rfl)
  have hmn : pbwFiltration R L m ≤ pbwFiltration R L n := pbwFiltration_mono R L (by omega)
  rw [← Submodule.subtype_comp_inclusion _ _ hmn, LinearMap.rTensor_comp]
  exact LinearMap.range_comp_le_range _ _

/-- **The differential of the standard complex respects the PBW filtration.** -/
theorem filtration_le_comap_d (k : ℕ) (p : ℤ) :
    filtration R L (k + 1) p ≤ (filtration R L k p).comap ((d R L k).restrictScalars R) := by
  refine iSup₂_le fun n hn ↦ ?_
  rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.tmul_ιMulti_induction with
  | add w w' hw hw' => rw [map_add]; exact add_mem hw hw'
  | tmul u v =>
    have hι (x : L) : (u * _root_.UniversalEnvelopingAlgebra.ι R x : U) ∈
        pbwFiltration R L (n + 1) :=
      mul_mem_pbwFiltration R L u.property (ι_mem_pbwFiltration_one R L x)
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, Submodule.mem_comap,
      LinearMap.restrictScalars_apply]
    cases k with
    | zero =>
      rw [d_zero_tmul_ιMulti]
      exact tmul_mem_filtration (by push_cast at hn ⊢; omega) (hι _) _
    | succ k =>
      rw [d_succ_tmul_ιMulti]
      refine add_mem (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_of_tower_mem _ _ ?_)
        (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_of_tower_mem _ _ ?_)
      · exact tmul_mem_filtration (by push_cast at hn ⊢; omega) (hι _) _
      · exact tmul_mem_filtration (by push_cast at hn ⊢; omega) u.property _

/-! ### Symbols in the standard complex -/

section Symbol

variable {R L} [Module.Free R L]

/-- The symbol of `w ∈ U_{≤ n} ⊗ ⋀ʲ L` vanishes exactly when `w` lies in the filtration in
degree `n + j - 1`. -/
theorem rTensor_pbwSymbol_eq_zero_iff {n j : ℕ} (w : pbwFiltration R L n ⊗[R] ⋀[R]^j L) :
    (pbwSymbol R L n).rTensor _ w = 0 ↔
      (pbwFiltration R L n).subtype.rTensor _ w ∈ filtration R L j (n + j - 1) := by
  have hinj (S : Submodule R U) : Function.Injective (S.subtype.rTensor (⋀[R]^j L)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ S.injective_subtype
  cases n with
  | zero =>
    have h0 : filtration R L j ((0 : ℕ) + j - 1) = ⊥ := filtration_eq_bot R L (by omega)
    rw [h0, Submodule.mem_bot, (injective_iff_map_eq_zero' _).1 (hinj _),
      (injective_iff_map_eq_zero' _).1
        (Module.Flat.rTensor_preserves_injective_linearMap _ (pbwSymbol_zero_injective R L))]
  | succ m =>
    have hmn : pbwFiltration R L m ≤ pbwFiltration R L (m + 1) :=
      pbwFiltration_mono R L m.le_succ
    rw [Module.Flat.rTensor_exact _ (exact_inclusion_pbwSymbol hmn) w,
      show ((m + 1 : ℕ) : ℤ) + j - 1 = m + j by push_cast; ring, filtration_natCast_add]
    constructor
    · rintro ⟨w', rfl⟩
      exact ⟨w', by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion]⟩
    · rintro ⟨w', hw'⟩
      refine ⟨w', hinj _ ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion, hw']

/-- The differential lifts to `U_{≤ n} ⊗ ⋀ᵏ⁺¹ L → U_{≤ n + 1} ⊗ ⋀ᵏ L`, where it takes symbols to
Koszul differentials of symbols. -/
theorem exists_rTensor_subtype_eq_d (n k : ℕ) (w : pbwFiltration R L n ⊗[R] ⋀[R]^(k + 1) L) :
    ∃ w' : pbwFiltration R L (n + 1) ⊗[R] ⋀[R]^k L,
      (pbwFiltration R L (n + 1)).subtype.rTensor _ w' =
          d R L k ((pbwFiltration R L n).subtype.rTensor _ w) ∧
        (pbwSymbol R L (n + 1)).rTensor _ w' =
          (SymmetricAlgebra.ι R L).baseChangeKoszulDifferential k
            ((pbwSymbol R L n).rTensor _ w) := by
  induction w using TensorProduct.tmul_ιMulti_induction with
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨w₁', h₁d, h₁σ⟩ := h₁
    obtain ⟨w₂', h₂d, h₂σ⟩ := h₂
    exact ⟨w₁' + w₂', by rw [map_add, map_add, map_add, h₁d, h₂d],
      by rw [map_add, map_add, map_add, h₁σ, h₂σ]⟩
  | tmul u v =>
    have hmn : pbwFiltration R L n ≤ pbwFiltration R L (n + 1) :=
      pbwFiltration_mono R L n.le_succ
    cases k with
    | zero =>
      refine ⟨⟨u * _root_.UniversalEnvelopingAlgebra.ι R (v 0),
        mul_mem_pbwFiltration R L u.property (ι_mem_pbwFiltration_one R L (v 0))⟩ ⊗ₜ
          exteriorPower.ιMulti R 0 ![], ?_, ?_⟩
      · rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Submodule.subtype_apply,
          Submodule.subtype_apply, d_zero_tmul_ιMulti]
      · rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, pbwSymbol_mul_ι,
          LinearMap.baseChangeKoszulDifferential_tmul_ιMulti]
        simp [Subsingleton.elim (Fin.tail v) ![]]
    | succ k =>
      refine ⟨∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
          ⟨u * _root_.UniversalEnvelopingAlgebra.ι R (v i),
            mul_mem_pbwFiltration R L u.property (ι_mem_pbwFiltration_one R L (v i))⟩ ⊗ₜ
            exteriorPower.ιMulti R (k + 1) (i.removeNth v) +
        ∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          Submodule.inclusion hmn u ⊗ₜ exteriorPower.ιMulti R (k + 1)
            (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))),
        ?_, ?_⟩
      · rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, d_succ_tmul_ιMulti]
        simp only [map_add, map_sum, map_zsmul, LinearMap.rTensor_tmul, Submodule.subtype_apply,
          Submodule.coe_inclusion]
      · rw [LinearMap.rTensor_tmul, LinearMap.baseChangeKoszulDifferential_tmul_ιMulti]
        simp only [map_add, map_sum, map_zsmul, LinearMap.rTensor_tmul, pbwSymbol_mul_ι,
          (exact_inclusion_pbwSymbol hmn).apply_apply_eq_zero, zero_tmul, smul_zero,
          Finset.sum_const_zero, add_zero]

/-- **The graded pieces of the standard complex are exact**, in the form used by
`TauCeti.exact_of_exact_gradedPiece_map`: an element `y` of the filtration in degree `p` whose
differential lies in degree `p - 1` is, up to degree `p - 1`, the differential of an element of
degree `p`. -/
theorem exists_d_sub_mem_filtration [Module.Finite R L] (k : ℕ) {p : ℤ}
    {y : U ⊗[R] ⋀[R]^(k + 1) L} (hy : y ∈ filtration R L (k + 1) p)
    (hdy : d R L k y ∈ filtration R L k (p - 1)) :
    ∃ x ∈ filtration R L (k + 1 + 1) p, d R L (k + 1) x - y ∈ filtration R L (k + 1) (p - 1) := by
  rcases lt_or_ge p (k + 1 : ℕ) with hp | hp
  · rw [filtration_eq_bot R L hp, Submodule.mem_bot] at hy
    exact ⟨0, zero_mem _, by simp [hy]⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n + (k + 1 : ℕ) := ⟨(p - (k + 1 : ℕ)).toNat, by omega⟩
  rw [filtration_natCast_add] at hy
  obtain ⟨w, rfl⟩ := hy
  obtain ⟨w', hw'd, hw'σ⟩ := exists_rTensor_subtype_eq_d n k w
  -- The symbol of `w` is a Koszul cycle, hence a Koszul boundary `κ t`.
  have hcycle : (SymmetricAlgebra.ι R L).baseChangeKoszulDifferential k
      ((pbwSymbol R L n).rTensor _ w) = 0 := by
    have hidx : ((n + 1 : ℕ) : ℤ) + k - 1 = n + (k + 1 : ℕ) - 1 := by push_cast; ring
    rw [← hw'σ, rTensor_pbwSymbol_eq_zero_iff, hidx, hw'd]
    exact hdy
  obtain ⟨t, ht⟩ := (exact_baseChangeKoszulDifferential_symmetricAlgebra k _).1 hcycle
  have hproj : GradedAlgebra.proj (SymmetricAlgebra.homogeneousSubmodule R L) n ∘ₗ
      pbwSymbol R L n = pbwSymbol R L n := LinearMap.ext fun u ↦
    TauCeti.GradedAlgebra.proj_of_mem_same (pbwSymbol_mem_homogeneousSubmodule u)
  have hdeg : (GradedAlgebra.proj (SymmetricAlgebra.homogeneousSubmodule R L) n).rTensor _
      ((pbwSymbol R L n).rTensor (⋀[R]^(k + 1) L) w) = (pbwSymbol R L n).rTensor _ w := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hproj]
  cases n with
  | zero =>
    -- In degree zero the symbol of `w` vanishes, as `κ t` has no component of degree zero.
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, zero_sub, neg_mem_iff]
    have h0 : (pbwSymbol R L 0).rTensor _ w = 0 := by
      rw [← hdeg, ← ht,
        (SymmetricAlgebra.ι R L).rTensor_proj_baseChangeKoszulDifferential_of_not_le
          (SymmetricAlgebra.ι_mem_homogeneousSubmodule R L) (not_le.2 zero_lt_one)]
    exact (rTensor_pbwSymbol_eq_zero_iff w).1 h0
  | succ m =>
    -- Lift the degree-`m` component of `t` to `v`; then `d v - y` has symbol zero.
    obtain ⟨v, hv⟩ := exists_rTensor_pbwSymbol_eq_rTensor_proj m t
    obtain ⟨v', hv'd, hv'σ⟩ := exists_rTensor_subtype_eq_d m (k + 1) v
    refine ⟨(pbwFiltration R L m).subtype.rTensor _ v, ?_, ?_⟩
    · rw [show ((m + 1 : ℕ) : ℤ) + (k + 1 : ℕ) = m + (k + 1 + 1 : ℕ) by push_cast; ring,
        filtration_natCast_add]
      exact ⟨v, rfl⟩
    · rw [← hv'd, ← map_sub]
      refine (rTensor_pbwSymbol_eq_zero_iff _).1 ?_
      rw [map_sub, hv'σ, hv, ← (SymmetricAlgebra.ι R L).rTensor_proj_baseChangeKoszulDifferential
        (SymmetricAlgebra.ι_mem_homogeneousSubmodule R L), ht, hdeg, sub_self]

/-- **The differentials of the standard complex are exact.** For a Lie algebra `L` that is free
of finite rank over `R`, the differentials `U(L) ⊗ ⋀ᵏ⁺² L → U(L) ⊗ ⋀ᵏ⁺¹ L → U(L) ⊗ ⋀ᵏ L` are
exact. -/
theorem exact_d [Module.Finite R L] (k : ℕ) : Function.Exact (d R L (k + 1)) (d R L k) := by
  have hgf : (d R L k).restrictScalars R ∘ₗ (d R L (k + 1)).restrictScalars R = 0 := by
    rw [← LinearMap.restrictScalars_comp, d_comp_d, LinearMap.restrictScalars_zero]
  have h := exact_of_exact_gradedPiece_map (filtration_le_comap_d R L (k + 1))
    (filtration_le_comap_d R L k) hgf (filtration_mono R L (k + 1)) (iSup_filtration R L (k + 1))
    (p₀ := k) (filtration_eq_bot R L (by omega)) fun p ↦ by
      refine LinearMap.exact_of_comp_of_mem_range ?_ fun z hz ↦ ?_
      · refine LinearMap.ext fun z ↦ ?_
        induction z using Submodule.Quotient.induction_on with
        | _ x =>
          rw [LinearMap.comp_apply, GradedPiece.map_mk, GradedPiece.map_mk, LinearMap.zero_apply,
            Submodule.Subquotient.mk_eq_zero_iff]
          simp [← LinearMap.comp_apply]
      · induction z using Submodule.Quotient.induction_on with
        | _ y =>
          rw [GradedPiece.map_mk, Submodule.Subquotient.mk_eq_zero_iff] at hz
          obtain ⟨x, hx, hxy⟩ := exists_d_sub_mem_filtration k y.property hz
          refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
          rw [GradedPiece.map_mk, Submodule.Subquotient.mk_eq_mk_iff]
          exact hxy
  rwa [LinearMap.coe_restrictScalars, LinearMap.coe_restrictScalars] at h

end Symbol

end TauCeti.LieAlgebra.standardComplex

namespace TauCeti.LieAlgebra

/-- **The standard complex is exact in positive degrees** for a Lie algebra that is free of finite
rank as a module. -/
theorem standardComplex_exactAt (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] [Module.Free R L] [Module.Finite R L] (k : ℕ) :
    (standardComplex R L).ExactAt (k + 1) :=
  (standardComplex_exactAt_succ_iff R L k).2 (standardComplex.exact_d k)

end TauCeti.LieAlgebra
