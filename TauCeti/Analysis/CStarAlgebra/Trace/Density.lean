/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.LeftIdeal
import TauCeti.Analysis.CStarAlgebra.PedersenIdeal

/-!
# Density of the domain of a trace and semifiniteness

For a trace `τ` on a C⋆-algebra `B` (`TauCeti.IsTrace`), the three density conditions on its
domains agree: `𝔪_τ⁺` is dense in `B₊` (`TauCeti.IsDenselyDefined`) iff `𝔪_τ` is dense in `B`
iff `𝔫_τ` is dense in `B` (`TauCeti.IsTrace.isDenselyDefined_iff_dense_domain`,
`TauCeti.IsTrace.isDenselyDefined_iff_dense_sqIntegrable`). The forward implications are
`TauCeti.IsDenselyDefined.dense_domain` and `𝔪_τ ⊆ 𝔫_τ`. For the converse, when the left ideal
`𝔫_τ` is dense it contains an increasing approximate unit `e` of `B`
(`TauCeti.IsTrace.exists_isIncreasingApproximateUnit`, from
`Submodule.exists_isIncreasingApproximateUnit_of_dense`). For `x ∈ B₊` with square root `s`, the
elements `(es)⋆(es) = s e² s` then lie in `𝔪_τ⁺` (as `es ∈ 𝔫_τ`), lie below `‖e‖² x ≤ x`, and
converge to `x` (`TauCeti.IsTrace.mem_closure_finitePart_inter_Iic`).

The same minorants give Dixmier's semifiniteness for lower semicontinuous traces
(`TauCeti.IsTrace.isSemifinite_of_isDenselyDefined`; Dixmier 1963, Remarque 3, pp. 227–228):
lower semicontinuity at `x` bounds `τ(x)` by the values of `τ` on minorants of `x` in `𝔪_τ⁺`
close to `x`. Without lower semicontinuity this fails: on `c₀`, the trace summing finitely
supported sequences and equal to `∞` elsewhere is densely defined but not semifinite.

## Main results

* `TauCeti.IsTrace.exists_isIncreasingApproximateUnit`: if `𝔫_τ` is dense, it contains an
  increasing approximate unit of `B`.
* `TauCeti.IsTrace.mem_closure_finitePart_inter_Iic`: if `𝔫_τ` is dense, every `x ∈ B₊` is a
  norm limit of elements of `𝔪_τ⁺` lying below `x`.
* `TauCeti.IsTrace.isDenselyDefined_iff_dense_domain`,
  `TauCeti.IsTrace.isDenselyDefined_iff_dense_sqIntegrable`: the three density conditions agree;
  `TauCeti.IsTrace.isDenselyDefined_of_dense_sqIntegrable` is the nontrivial implication.
* `TauCeti.IsTrace.isDenselyDefined_add`: the sum of densely defined traces is densely defined.
* `TauCeti.IsTrace.isDenselyDefined_comp`: the pullback of a densely defined trace along a star
  homomorphism is densely defined.
* `TauCeti.IsTrace.isSemifinite_of_isDenselyDefined`: a densely defined lower semicontinuous trace
  is semifinite.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I: Définition 2, p. 224; Remarque 3, pp. 227–228.
-/

public section

open scoped ENNReal NNReal
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

namespace IsTrace

/-- If the square-integrable elements `𝔫_τ` of a trace are dense in `B`, the left ideal `𝔫_τ`
contains an increasing approximate unit of `B`. -/
theorem exists_isIncreasingApproximateUnit (hτ : IsTrace τ) (hd : Dense (sqIntegrable τ)) :
    ∃ l : Filter B, l.IsIncreasingApproximateUnit ∧ ∀ᶠ e in l, e ∈ sqIntegrable τ := by
  obtain ⟨l, hl, hlτ⟩ := hτ.sqIntegrableSubmodule.exists_isIncreasingApproximateUnit_of_dense
    (fun a _ hy ↦ hτ.mem_sqIntegrableSubmodule.2
      (hτ.mul_mem_sqIntegrable_left a (hτ.mem_sqIntegrableSubmodule.1 hy)))
    (by simpa only [hτ.coe_sqIntegrableSubmodule] using hd)
  exact ⟨l, hl, hlτ.mono fun _ ↦ hτ.mem_sqIntegrableSubmodule.1⟩

/-- **Minorants in the finite part.** If the square-integrable elements `𝔫_τ` of a trace are
dense in `B`, every positive `x` is a norm limit of elements of `𝔪_τ⁺` lying below `x`. -/
theorem mem_closure_finitePart_inter_Iic (hτ : IsTrace τ) (hd : Dense (sqIntegrable τ)) {x : B}
    (hx : 0 ≤ x) : x ∈ closure (finitePart τ ∩ Set.Iic x) := by
  obtain ⟨l, hl, hmem⟩ := hτ.exists_isIncreasingApproximateUnit hd
  have := hl.neBot
  set s := CFC.sqrt x
  have hs₀ : IsSelfAdjoint s := (CFC.sqrt_nonneg x).isSelfAdjoint
  have hs : Tendsto (s * ·) l (𝓝 s) := hl.tendsto_mul_left s
  -- Eventually `(es)⋆(es) = (se)(se)⋆`, which tends to `s s⋆ = x`.
  have hconv : Tendsto (fun e ↦ star (e * s) * (e * s)) l (𝓝 x) := by
    have h := hs.mul hs.star
    rw [hs₀.star_eq, CFC.sqrt_mul_sqrt_self x] at h
    refine h.congr' (hl.eventually_star_eq.mono fun e he ↦ ?_)
    simp [star_mul, he, hs₀.star_eq]
  refine mem_closure_of_tendsto hconv ?_
  filter_upwards [hmem, hl.eventually_norm] with e he he₁
  refine ⟨star_mul_self_mem_finitePart_iff.2 (hτ.mul_mem_sqIntegrable_right s he), ?_⟩
  -- `(es)⋆(es) = s (e⋆e) s ≤ ‖e⋆e‖ x ≤ x`.
  have hle := CStarAlgebra.star_left_conjugate_le_norm_smul s (star e * e)
  rw [hs₀.star_eq, CFC.sqrt_mul_sqrt_self x] at hle
  have hee : ‖star e * e‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg e]
  calc star (e * s) * (e * s) = s * (star e * e) * s := by
        simp [star_mul, hs₀.star_eq, mul_assoc]
    _ ≤ ‖star e * e‖ • x := hle
    _ ≤ x := smul_le_of_le_one_left hx hee

/-- A trace whose square-integrable elements `𝔫_τ` are dense is densely defined. -/
theorem isDenselyDefined_of_dense_sqIntegrable (hτ : IsTrace τ) (hd : Dense (sqIntegrable τ)) :
    IsDenselyDefined τ :=
  isDenselyDefined_iff.2 fun _ hx ↦
    closure_mono Set.inter_subset_left (hτ.mem_closure_finitePart_inter_Iic hd hx)

/-- **Density of the domain.** A trace is densely defined iff its square-integrable elements `𝔫_τ`
are dense in `B`. -/
theorem isDenselyDefined_iff_dense_sqIntegrable (hτ : IsTrace τ) :
    IsDenselyDefined τ ↔ Dense (sqIntegrable τ) :=
  ⟨hτ.dense_sqIntegrable_of_isDenselyDefined, hτ.isDenselyDefined_of_dense_sqIntegrable⟩

/-- **Density of the domain.** A trace is densely defined iff its domain `𝔪_τ` is dense in `B`. -/
theorem isDenselyDefined_iff_dense_domain (hτ : IsTrace τ) :
    IsDenselyDefined τ ↔ Dense (domain τ : Set B) :=
  ⟨IsDenselyDefined.dense_domain, fun hd ↦
    hτ.isDenselyDefined_of_dense_sqIntegrable (hd.mono hτ.domain_subset_sqIntegrable)⟩

/-- **Sums of densely defined traces.** If the traces `τ` and `σ` are densely defined, so is
`τ + σ`: below a minorant `a ≤ x` in `𝔪_τ⁺` lie minorants `b ≤ a` in `𝔪_σ⁺`, and `τ(b) ≤ τ(a)`. -/
theorem isDenselyDefined_add {σ : B → ℝ≥0∞} (hτ : IsTrace τ) (hσ : IsTrace σ)
    (hdτ : IsDenselyDefined τ) (hdσ : IsDenselyDefined σ) : IsDenselyDefined (τ + σ) := by
  refine isDenselyDefined_iff.2 fun x hx ↦ closure_minimal ?_ isClosed_closure
    (hτ.mem_closure_finitePart_inter_Iic (hτ.dense_sqIntegrable_of_isDenselyDefined hdτ) hx)
  rintro a ⟨ha, -⟩
  refine closure_mono ?_ (hσ.mem_closure_finitePart_inter_Iic
    (hσ.dense_sqIntegrable_of_isDenselyDefined hdσ) (mem_finitePart.1 ha).1)
  rintro b ⟨hb, hba⟩
  exact mem_finitePart.2 ⟨(mem_finitePart.1 hb).1, ENNReal.add_lt_top.2
    ⟨(hτ.mono (mem_finitePart.1 hb).1 hba).trans_lt (mem_finitePart.1 ha).2,
      (mem_finitePart.1 hb).2⟩⟩

/-- **Pullbacks of densely defined traces.** If the trace `τ` on `B` is densely defined, so is
`τ ∘ φ` for every star homomorphism `φ : A → B`: `φ` maps the Pedersen ideal of `A`, which is dense
in `A`, into that of `B`, which lies in the dense ideal `𝔪_τ`. -/
theorem isDenselyDefined_comp {A F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (hτ : IsTrace τ) (hd : IsDenselyDefined τ) (φ : F) : IsDenselyDefined (τ ∘ φ) := by
  have hI : Dense (hτ.domainIdeal : Set B) := by
    rw [hτ.coe_domainIdeal]
    exact hd.dense_domain
  refine (hτ.comp φ).isDenselyDefined_of_dense_sqIntegrable (dense_pedersenIdeal.mono fun x hx ↦ ?_)
  have hφx : φ x ∈ domain τ := hτ.mem_domainIdeal.1 <|
    pedersenIdeal_le_of_dense hI ((TwoSidedIdeal.mem_comap φ).1 (pedersenIdeal_le_comap φ hx))
  simpa only [mem_sqIntegrable, Function.comp_apply, map_mul, map_star] using
    hτ.domain_subset_sqIntegrable hφx

/-- **Density gives semifiniteness** for lower semicontinuous traces (Dixmier 1963, Remarque 3,
pp. 227–228): `τ(x) = sup{τ(y) : y ∈ B₊, y ≤ x, τ(y) < ∞}` for every `x ∈ B₊`. -/
theorem isSemifinite_of_isDenselyDefined (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (hd : IsDenselyDefined τ) : IsSemifinite τ := by
  refine isSemifinite_iff.2 fun x hx ↦ ?_
  refine le_antisymm (le_of_forall_lt fun t ht ↦ ?_) (iSup₂_le fun _ hy ↦ hτ.mono hy.1 hy.2.1)
  -- Minorants of `x` in `𝔪_τ⁺` accumulate at `x`, where `τ > t` nearby by lower semicontinuity.
  have hcl := hτ.mem_closure_finitePart_inter_Iic (hτ.dense_sqIntegrable_of_isDenselyDefined hd) hx
  rw [mem_closure_iff_nhdsWithin_neBot] at hcl
  have hev : ∀ᶠ y in 𝓝[finitePart τ ∩ Set.Iic x] x, t < τ y :=
    (hlsc x hx t ht).filter_mono <| nhdsWithin_mono _ fun y (hy : y ∈ finitePart τ ∩ _) ↦
      (mem_finitePart.1 hy.1).1
  obtain ⟨y, hy, hty⟩ := (eventually_mem_nhdsWithin.and hev).exists
  exact hty.trans_le (le_iSup₂_of_le y
    ⟨(mem_finitePart.1 hy.1).1, hy.2, (mem_finitePart.1 hy.1).2⟩ le_rfl)

end IsTrace

end TauCeti
