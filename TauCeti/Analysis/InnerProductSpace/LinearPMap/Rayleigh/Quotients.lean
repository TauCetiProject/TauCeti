/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing

/-!
# Rayleigh quotients of a partial linear map on a subspace

For a partial linear map `A` on an inner product space and a subspace `K`, this file defines the set
`A.rayleighQuotients K` of the values `re ⟪A x, x⟫ / ‖x‖ ^ 2` for the nonzero vectors `x` of the
domain of `A` that lie in `K`. Its lower bounds are the numbers `t` with
`t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on `dom A ∩ K`.

The infimum of the set is `LinearPMap.rayleighBottom`. The set is nonempty when `A` is densely
defined and `K ≠ 0` reduces `A`. For a subspace that does not reduce `A` it can be empty, since `K`
can meet the domain only in `0`.

## Main declarations

* `LinearPMap.rayleighQuotients`: the set of Rayleigh quotients of `A` on `K`.
* `LinearPMap.mem_rayleighQuotients_iff`: its elements.
* `LinearPMap.mem_lowerBounds_rayleighQuotients_iff`: its lower bounds.
* `TauCeti.mem_lowerBounds_div_norm_sq_iff`: lower bounds of Rayleigh quotients, in homogeneous
  form.
* `LinearPMap.rayleighQuotients_restrict_top`: they are the Rayleigh quotients of the restriction of
  `A` to an invariant subspace `K`.
* `LinearPMap.IsReducing.rayleighQuotients_nonempty`: it is nonempty for reducing `K ≠ 0`.
-/

public section

open RCLike
open scoped InnerProductSpace

/-- **Lower bounds of Rayleigh quotients, in homogeneous form.** A real `c` is a lower bound of the
quotients `f i / ‖v i‖²` over the `i` with `v i` a nonzero element of `S` exactly when
`c ‖v i‖² ≤ f i` for every `i` with `v i ∈ S`, provided that `f` is nonnegative where `v` vanishes.
For a quadratic form `f`, `v` is the inclusion of its domain. -/
theorem TauCeti.mem_lowerBounds_div_norm_sq_iff {ι E : Type*} [NormedAddCommGroup E] {S : Set E}
    {v : ι → E} {f : ι → ℝ} (hf : ∀ i, v i = 0 → 0 ≤ f i) {c : ℝ} :
    c ∈ lowerBounds ((fun i ↦ f i / ‖v i‖ ^ 2) '' {i | v i ∈ S ∧ v i ≠ 0}) ↔
      ∀ i, v i ∈ S → c * ‖v i‖ ^ 2 ≤ f i := by
  rw [mem_lowerBounds, Set.forall_mem_image]
  refine ⟨fun h i hi ↦ ?_, fun h i ⟨hi, hi0⟩ ↦ (le_div_iff₀ (by positivity)).2 (h i hi)⟩
  rcases eq_or_ne (v i) 0 with hi0 | hi0
  · simpa [hi0] using hf i hi0
  · exact (le_div_iff₀ (by positivity)).1 (h ⟨hi, hi0⟩)

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E} {K : Submodule 𝕜 E}

/-- The **Rayleigh quotients** of a partial linear map `A` on a subspace `K`: the values
`re ⟪A x, x⟫ / ‖x‖ ^ 2` for the nonzero vectors `x` of the domain of `A` that lie in `K`. -/
noncomputable def rayleighQuotients (A : E →ₗ.[𝕜] E) (K : Submodule 𝕜 E) : Set ℝ :=
  (fun x : A.domain ↦ re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2) '' {x | (x : E) ∈ K ∧ (x : E) ≠ 0}

/-- The definition of `LinearPMap.rayleighQuotients`. -/
theorem rayleighQuotients_def (A : E →ₗ.[𝕜] E) (K : Submodule 𝕜 E) :
    A.rayleighQuotients K =
      (fun x : A.domain ↦ re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2) '' {x | (x : E) ∈ K ∧ (x : E) ≠ 0} :=
  (rfl)

/-- The Rayleigh quotients of `A` on `K` are the numbers `re ⟪A x, x⟫ / ‖x‖ ^ 2` for the nonzero
vectors `x` of `dom A ∩ K`. -/
theorem mem_rayleighQuotients_iff {r : ℝ} :
    r ∈ A.rayleighQuotients K ↔
      ∃ x : A.domain, (x : E) ∈ K ∧ (x : E) ≠ 0 ∧ re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2 = r := by
  simp only [rayleighQuotients_def, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

/-- A nonzero vector of `dom A ∩ K` gives a Rayleigh quotient of `A` on `K`. -/
theorem div_mem_rayleighQuotients {x : A.domain} (hx : (x : E) ∈ K) (h0 : (x : E) ≠ 0) :
    re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2 ∈ A.rayleighQuotients K :=
  mem_rayleighQuotients_iff.2 ⟨x, hx, h0, rfl⟩

/-- The set of Rayleigh quotients of `A` grows with the subspace. -/
@[gcongr]
theorem rayleighQuotients_mono {K' : Submodule 𝕜 E} (h : K ≤ K') :
    A.rayleighQuotients K ⊆ A.rayleighQuotients K' :=
  Set.image_mono fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- There are no Rayleigh quotients on the zero subspace. -/
@[simp]
theorem rayleighQuotients_bot : A.rayleighQuotients ⊥ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun r hr ↦ ?_
  obtain ⟨x, hx, h0, -⟩ := mem_rayleighQuotients_iff.1 hr
  exact h0 ((Submodule.mem_bot 𝕜).1 hx)

/-- A number `t` is a lower bound of the Rayleigh quotients of `A` on `K` exactly when
`t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` for every `x` in `dom A ∩ K`. -/
theorem mem_lowerBounds_rayleighQuotients_iff {t : ℝ} :
    t ∈ lowerBounds (A.rayleighQuotients K) ↔
      ∀ x : A.domain, (x : E) ∈ K → t * ‖(x : E)‖ ^ 2 ≤ re ⟪A x, (x : E)⟫_𝕜 :=
  TauCeti.mem_lowerBounds_div_norm_sq_iff (S := (K : Set E)) fun x hx ↦ by simp [hx]

/-- The Rayleigh quotients of `A` on an invariant subspace `K` are those of the restriction of `A`
to `K`, on the whole of `K`. -/
theorem rayleighQuotients_restrict_top (hK : ∀ x : A.domain, (x : E) ∈ K → A x ∈ K) :
    (A.restrict hK).rayleighQuotients ⊤ = A.rayleighQuotients K := by
  ext r
  rw [mem_rayleighQuotients_iff, mem_rayleighQuotients_iff]
  constructor
  · rintro ⟨x, -, h0, rfl⟩
    refine ⟨⟨(x : K), (mem_restrict_domain hK).1 x.property⟩,
      (x : K).property, fun h ↦ h0 (Subtype.ext h), ?_⟩
    simp only [Submodule.coe_inner, coe_restrict_apply, Submodule.norm_coe]
  · rintro ⟨x, hx, h0, rfl⟩
    refine ⟨⟨⟨x, hx⟩, (mem_restrict_domain hK).2 x.property⟩,
      Submodule.mem_top, fun h ↦ h0 (congrArg Subtype.val h), ?_⟩
    simp only [Submodule.coe_inner, coe_restrict_apply, ← Submodule.norm_coe]

/-- **A nonzero reducing subspace has Rayleigh quotients.** If `A` is densely defined and `K ≠ 0`
reduces `A`, then `dom A ∩ K` is dense in `K`, so it contains a nonzero vector. -/
theorem IsReducing.rayleighQuotients_nonempty [K.HasOrthogonalProjection] (hR : A.IsReducing K)
    (hA : Dense (A.domain : Set E)) (hK : K ≠ ⊥) : (A.rayleighQuotients K).Nonempty := by
  obtain ⟨y, hyK, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨x, hx0, hx⟩ := (hR.dense_restrict_domain hA).inter_open_nonempty {0}ᶜ
    isOpen_compl_singleton ⟨⟨y, hyK⟩, fun h ↦ hy (congrArg Subtype.val h)⟩
  have hxA : (x : E) ∈ A.domain := (mem_restrict_domain _).1 hx
  exact ⟨_, div_mem_rayleighQuotients (A := A) (x := ⟨x, hxA⟩) x.property
    fun h ↦ hx0 (Subtype.ext h)⟩

end LinearPMap
