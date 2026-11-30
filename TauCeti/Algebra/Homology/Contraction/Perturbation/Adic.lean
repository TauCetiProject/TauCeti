/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Perturbation.Filtered
public import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
public import TauCeti.RingTheory.AdicCompletion.Map
public import TauCeti.RingTheory.Ideal.Operations

/-!
# The perturbation lemma on adically complete modules and on adic completions

Let `I` be an ideal of a commutative ring `R`, such as `I = (U)` in `R = 𝔽₂[U]`, and let
`(i, p, h)` be a special contraction of `(M, dM)` onto `(N, dN)` by `R`-linear maps. The basic
perturbation lemma (`TauCeti.LinearSpecialContraction.perturb`) transfers a perturbation `δ` of
`dM` as soon as `1 + δ h` is invertible. This file treats perturbations divisible by `I`, that is
with values in `I • M`, and the passage to `I`-adic completions.

**Adically complete modules.** If `M` is `I`-adically complete and `δ` takes its values in
`I • M`, then `δ h` raises the `I`-adic filtration `Iⁿ • M`, which is complete and separated, so
`1 + δ h` is invertible
(`TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_isAdicComplete`): every
perturbation divisible by `I` can be transferred, the perturbation operator
`X = (1 + δ h)⁻¹ δ` being the `I`-adically convergent series `∑ₖ (-1)ᵏ (δ h)ᵏ δ`
(`TauCeti.LinearSpecialContraction.perturbationSeries_apply_sub_sum_mem`). In any case `X`
again takes its values in `I • M`
(`TauCeti.LinearSpecialContraction.perturbationSeries_apply_mem_smul_top`), so modulo `I` nothing
changes: the transferred differential `dN + p X i` and the perturbed inclusion, projection and
homotopy agree with `dN`, `i`, `p` and `h` modulo `I • N` and `I • M`
(`perturbedDifferential_apply_sub_mem_smul_top` and its companions). In Heegaard Floer terms, a
perturbation divisible by `U` does not change the complex obtained by setting `U = 0`.

**Adic completions.** The `I`-adic completion (`AdicCompletion.map I`) of a special contraction is
a special contraction of the completed modules over the completed ring
(`TauCeti.LinearSpecialContraction.adicCompletion`). When `1 + δ h` is already invertible, as for
the strictly triangular arrows of a cube of complexes, whose transfer is a finite sum over strictly
increasing paths
(`TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_isStrictlyTriangular`), completion
commutes with the transfer: the perturbation operator, the transferred differential and the
perturbed contraction of the completion are the completions of those of `c`
(`TauCeti.LinearSpecialContraction.adicCompletion_perturbationSeries` and its companions). On the
completion, however, a perturbation divisible by `I` can always be transferred, when `I` is
finitely generated, even when `1 + δ h` is not invertible before completion
(`TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_adicCompletion`). For instance on
`M = 𝔽₂[U]` with `δ h` multiplication by `U`, the inverse of `1 + U` is the power series
`1 + U + U² + ⋯`, which exists in `𝔽₂[[U]]` but not in `𝔽₂[U]`.

## Main definitions

* `TauCeti.LinearSpecialContraction.adicCompletion`: the `I`-adic completion of a special
  contraction.

## Main results

* `TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_isAdicComplete`: on an
  `I`-adically complete module, perturbations divisible by `I` satisfy the invertibility
  hypothesis of the perturbation lemma.
* `TauCeti.LinearSpecialContraction.perturbationSeries_apply_mem_smul_top`,
  `TauCeti.LinearSpecialContraction.perturbedDifferential_apply_sub_mem_smul_top`,
  `TauCeti.LinearSpecialContraction.perturb_incl_apply_sub_mem_smul_top`,
  `TauCeti.LinearSpecialContraction.perturb_proj_apply_sub_mem_smul_top`,
  `TauCeti.LinearSpecialContraction.perturb_homotopy_apply_sub_mem_smul_top`: a perturbation
  divisible by `I` changes the transferred data only modulo `I`.
* `TauCeti.LinearSpecialContraction.one_add_mul_homotopy_adicCompletion`,
  `TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_adicCompletion_of_isUnit`:
  `1 + δ' h'` is the completion of `1 + δ h`, hence invertible when `1 + δ h` is.
* `TauCeti.LinearSpecialContraction.adicCompletion_perturbationSeries`,
  `TauCeti.LinearSpecialContraction.adicCompletion_perturbedDifferential`,
  `TauCeti.LinearSpecialContraction.adicCompletion_perturb_incl`,
  `TauCeti.LinearSpecialContraction.adicCompletion_perturb_proj`,
  `TauCeti.LinearSpecialContraction.adicCompletion_perturb_homotopy`: completion commutes with the
  transfer.
* `TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_adicCompletion`: on the completion,
  perturbations divisible by a finitely generated `I` satisfy the invertibility hypothesis.

## References

* V. K. A. M. Gugenheim, L. A. Lambe, and J. D. Stasheff, *Perturbation theory in differential
  homological algebra II*, Illinois Journal of Mathematics 35 (1991), 357--373.
* M. Crainic, *On the perturbation lemma, and deformations*, Section 2.
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (homological perturbation of hypercubes over power series rings).
-/

public section

namespace TauCeti.LinearSpecialContraction

variable {R M N : Type*} [CommRing R] {I : Ideal R} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {dM : Module.End R M} {dN : Module.End R N}
  (c : LinearSpecialContraction dM dN) (δ : Module.End R M)

/-! ### Perturbations divisible by `I` -/

section Divisible

variable (hδ : ∀ x, δ x ∈ I • (⊤ : Submodule R M))
include hδ

/-- **The perturbation lemma on adically complete modules.** If `M` is `I`-adically complete and
the perturbation `δ` takes its values in `I • M`, then `1 + δ h` is invertible, so the basic
perturbation lemma `LinearSpecialContraction.perturb` applies to `δ`. -/
theorem isUnit_one_add_mul_homotopy_of_isAdicComplete [IsAdicComplete I M] :
    IsUnit (1 + δ * c.homotopy) :=
  c.isUnit_one_add_mul_homotopy_of_isCompleteFiltration δ (by simp)
    (fun n ↦ Submodule.map_le_iff_le_comap.2 (Submodule.smul_top_le_comap_smul_top _ _))
    (δ.map_pow_smul_top_le hδ) (isCompleteFiltration_pow_smul_top I)

/-- If `δ` takes its values in `I • M`, then so does the perturbation operator
`X = (1 + δ h)⁻¹ δ`, whose values lie in the range of `δ`. -/
theorem perturbationSeries_apply_mem_smul_top (x : M) :
    c.perturbationSeries δ x ∈ I • (⊤ : Submodule R M) := by
  obtain ⟨y, hy⟩ := c.perturbationSeries_apply_mem_range δ x
  exact hy ▸ hδ y

/-- A perturbation divisible by `I` changes the differential of the retract only modulo `I`: the
transferred differential `dN + p X i` agrees with `dN` modulo `I • N`. -/
theorem perturbedDifferential_apply_sub_mem_smul_top (y : N) :
    c.perturbedDifferential δ y - dN y ∈ I • (⊤ : Submodule R N) := by
  rw [perturbedDifferential_def, LinearMap.add_apply, add_sub_cancel_left]
  exact Submodule.smul_top_le_comap_smul_top I c.proj
    (c.perturbationSeries_apply_mem_smul_top δ hδ (c.incl y))

variable (hU : IsUnit (1 + δ * c.homotopy)) (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM)

/-- A perturbation divisible by `I` changes the inclusion only modulo `I`: `i' = i - h X i`
agrees with `i` modulo `I • M`. -/
theorem perturb_incl_apply_sub_mem_smul_top (y : N) :
    (c.perturb δ hsq hU).incl y - c.incl y ∈ I • (⊤ : Submodule R M) := by
  rw [perturb_incl, LinearMap.sub_apply, sub_sub_cancel_left]
  exact neg_mem (Submodule.smul_top_le_comap_smul_top I c.homotopy
    (c.perturbationSeries_apply_mem_smul_top δ hδ (c.incl y)))

/-- A perturbation divisible by `I` changes the projection only modulo `I`: `p' = p - p X h`
agrees with `p` modulo `I • N`. -/
theorem perturb_proj_apply_sub_mem_smul_top (x : M) :
    (c.perturb δ hsq hU).proj x - c.proj x ∈ I • (⊤ : Submodule R N) := by
  rw [perturb_proj, LinearMap.sub_apply, sub_sub_cancel_left]
  exact neg_mem (Submodule.smul_top_le_comap_smul_top I c.proj
    (c.perturbationSeries_apply_mem_smul_top δ hδ (c.homotopy x)))

/-- A perturbation divisible by `I` changes the homotopy only modulo `I`: `h' = h - h X h` agrees
with `h` modulo `I • M`. -/
theorem perturb_homotopy_apply_sub_mem_smul_top (x : M) :
    (c.perturb δ hsq hU).homotopy x - c.homotopy x ∈ I • (⊤ : Submodule R M) := by
  rw [perturb_homotopy, LinearMap.sub_apply, sub_sub_cancel_left]
  exact neg_mem (Submodule.smul_top_le_comap_smul_top I c.homotopy
    (c.perturbationSeries_apply_mem_smul_top δ hδ (c.homotopy x)))

end Divisible

/-! ### Adic completions of contractions -/

section Completion

variable (I)

/-- The **`I`-adic completion of a special contraction** `(i, p, h)` of `(M, dM)` onto `(N, dN)`:
the special contraction of the completed modules over the completed ring `AdicCompletion I R`,
whose maps are the completions `AdicCompletion.map I` of those of `c`. -/
noncomputable def adicCompletion :
    LinearSpecialContraction (AdicCompletion.map I dM) (AdicCompletion.map I dN) where
  incl := AdicCompletion.map I c.incl
  proj := AdicCompletion.map I c.proj
  homotopy := AdicCompletion.map I c.homotopy
  dM_comp_incl := by rw [AdicCompletion.map_comp, AdicCompletion.map_comp, c.dM_comp_incl]
  proj_comp_dM := by rw [AdicCompletion.map_comp, AdicCompletion.map_comp, c.proj_comp_dM]
  proj_comp_incl := by rw [AdicCompletion.map_comp, c.proj_comp_incl, AdicCompletion.map_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    rw [AdicCompletion.map_comp, AdicCompletion.map_comp, AdicCompletion.map_comp, ← map_add,
      c.dM_comp_homotopy_add_homotopy_comp_dM, map_sub, AdicCompletion.map_id]
  homotopy_comp_incl := by
    rw [AdicCompletion.map_comp, c.homotopy_comp_incl, AdicCompletion.map_zero]
  proj_comp_homotopy := by
    rw [AdicCompletion.map_comp, c.proj_comp_homotopy, AdicCompletion.map_zero]
  homotopy_comp_homotopy := by
    rw [AdicCompletion.map_comp, c.homotopy_comp_homotopy, AdicCompletion.map_zero]

/-- The inclusion of the completed contraction is the completion of the inclusion. -/
@[simp]
theorem adicCompletion_incl : (c.adicCompletion I).incl = AdicCompletion.map I c.incl := (rfl)

/-- The projection of the completed contraction is the completion of the projection. -/
@[simp]
theorem adicCompletion_proj : (c.adicCompletion I).proj = AdicCompletion.map I c.proj := (rfl)

/-- The homotopy of the completed contraction is the completion of the homotopy. -/
@[simp]
theorem adicCompletion_homotopy :
    (c.adicCompletion I).homotopy = AdicCompletion.map I c.homotopy := (rfl)

/-- `1 + δ' h'` for the completions `δ'` and `h'` of `δ` and `h` is the completion of `1 + δ h`. -/
theorem one_add_mul_homotopy_adicCompletion :
    1 + AdicCompletion.map I δ * (c.adicCompletion I).homotopy =
      AdicCompletion.mapEnd I M (1 + δ * c.homotopy) := by
  rw [map_add, map_one, map_mul, AdicCompletion.mapEnd_apply, AdicCompletion.mapEnd_apply,
    adicCompletion_homotopy]

section Units

variable (hU : IsUnit (1 + δ * c.homotopy))
include hU

/-- If `1 + δ h` is invertible, then so is `1 + δ' h'` for the completions `δ'` and `h'` of `δ`
and `h`, so the basic perturbation lemma applies to the completed contraction and the completed
perturbation. -/
theorem isUnit_one_add_mul_homotopy_adicCompletion_of_isUnit :
    IsUnit (1 + AdicCompletion.map I δ * (c.adicCompletion I).homotopy) := by
  rw [one_add_mul_homotopy_adicCompletion]
  exact hU.map (AdicCompletion.mapEnd I M)

/-- **Completion commutes with the perturbation operator.** If `1 + δ h` is invertible, then the
perturbation operator of the completed contraction and the completed perturbation is the
completion of the perturbation operator `X = (1 + δ h)⁻¹ δ`. -/
theorem adicCompletion_perturbationSeries :
    (c.adicCompletion I).perturbationSeries (AdicCompletion.map I δ) =
      AdicCompletion.map I (c.perturbationSeries δ) := by
  rw [perturbationSeries_def, perturbationSeries_def, one_add_mul_homotopy_adicCompletion,
    ← hU.map_ringInverse, ← AdicCompletion.mapEnd_apply I M δ, ← map_mul,
    AdicCompletion.mapEnd_apply]

/-- **Completion commutes with the transferred differential.** If `1 + δ h` is invertible, then
the transferred differential of the completed contraction and the completed perturbation is the
completion of the transferred differential `dN + p X i`. -/
theorem adicCompletion_perturbedDifferential :
    (c.adicCompletion I).perturbedDifferential (AdicCompletion.map I δ) =
      AdicCompletion.map I (c.perturbedDifferential δ) := by
  rw [perturbedDifferential_def, perturbedDifferential_def,
    c.adicCompletion_perturbationSeries I δ hU, adicCompletion_proj, adicCompletion_incl,
    AdicCompletion.map_comp, AdicCompletion.map_comp, map_add]

variable (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM)

/-- Completion commutes with the perturbed inclusion `i' = i - h X i`. -/
theorem adicCompletion_perturb_incl :
    ((c.adicCompletion I).perturb (AdicCompletion.map I δ)
      (AdicCompletion.map_add_comp_map_add I hsq)
      (c.isUnit_one_add_mul_homotopy_adicCompletion_of_isUnit I δ hU)).incl =
      AdicCompletion.map I (c.perturb δ hsq hU).incl := by
  rw [perturb_incl, perturb_incl, c.adicCompletion_perturbationSeries I δ hU, adicCompletion_incl,
    adicCompletion_homotopy, AdicCompletion.map_comp, AdicCompletion.map_comp, map_sub]

/-- Completion commutes with the perturbed projection `p' = p - p X h`. -/
theorem adicCompletion_perturb_proj :
    ((c.adicCompletion I).perturb (AdicCompletion.map I δ)
      (AdicCompletion.map_add_comp_map_add I hsq)
      (c.isUnit_one_add_mul_homotopy_adicCompletion_of_isUnit I δ hU)).proj =
      AdicCompletion.map I (c.perturb δ hsq hU).proj := by
  rw [perturb_proj, perturb_proj, c.adicCompletion_perturbationSeries I δ hU, adicCompletion_proj,
    adicCompletion_homotopy, AdicCompletion.map_comp, AdicCompletion.map_comp, map_sub]

/-- Completion commutes with the perturbed homotopy `h' = h - h X h`. -/
theorem adicCompletion_perturb_homotopy :
    ((c.adicCompletion I).perturb (AdicCompletion.map I δ)
      (AdicCompletion.map_add_comp_map_add I hsq)
      (c.isUnit_one_add_mul_homotopy_adicCompletion_of_isUnit I δ hU)).homotopy =
      AdicCompletion.map I (c.perturb δ hsq hU).homotopy := by
  rw [perturb_homotopy, perturb_homotopy, c.adicCompletion_perturbationSeries I δ hU,
    adicCompletion_homotopy, AdicCompletion.map_comp, AdicCompletion.map_comp, map_sub]

end Units

/-- **The perturbation lemma on adic completions.** If `I` is finitely generated and the
perturbation `δ` takes its values in `I • M`, then on the `I`-adic completion `1 + δ' h'` is
invertible, for the completions `δ'` and `h'` of `δ` and `h`. So the basic perturbation lemma
`LinearSpecialContraction.perturb` applies to the completed contraction and the completed
perturbation, even when `1 + δ h` is not invertible on `M` itself. -/
theorem isUnit_one_add_mul_homotopy_adicCompletion (hI : I.FG)
    (hδ : ∀ x, δ x ∈ I • (⊤ : Submodule R M)) :
    IsUnit (1 + AdicCompletion.map I δ * (c.adicCompletion I).homotopy) := by
  have := AdicCompletion.isAdicComplete (M := M) hI
  -- Work with the `R`-linear endomorphism `T = δ' h'` of the completions, which raises the
  -- `I`-adic filtration of the completion because `δ'` takes its values in `I • ⊤`.
  let T : Module.End R (AdicCompletion I M) :=
    ((AdicCompletion.map I δ).restrictScalars R) ∘ₗ
      ((AdicCompletion.map I c.homotopy).restrictScalars R)
  have hT : IsUnit (1 + T) := (isCompleteFiltration_pow_smul_top I).isUnit_one_add (by simp)
    (T.map_pow_smul_top_le fun y ↦ AdicCompletion.map_apply_mem_smul_top hI hδ _)
  -- Invertibility of an endomorphism is bijectivity, whatever the ring of scalars, and `1 + T` is
  -- `1 + δ' h'` with its scalars restricted to `R`, with the same underlying function.
  rw [Module.End.isUnit_iff] at hT ⊢
  convert hT using 1
  ext y
  simp [T]

end Completion

end TauCeti.LinearSpecialContraction
