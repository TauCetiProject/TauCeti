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

The set is nonempty when `A` is densely defined and `K ≠ 0` reduces `A`. For a subspace that does
not reduce `A` it can be empty, since `K` can meet the domain only in `0`.

## Main declarations

* `LinearPMap.rayleighQuotients`: the set of Rayleigh quotients of `A` on `K`.
* `LinearPMap.mem_lowerBounds_rayleighQuotients_iff`: its lower bounds.
* `LinearPMap.rayleighQuotients_restrict_top`: they are the Rayleigh quotients of the restriction of
  `A` to an invariant subspace `K`.
* `LinearPMap.IsReducing.rayleighQuotients_nonempty`: it is nonempty for reducing `K ≠ 0`.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E} {K : Submodule 𝕜 E}

/-- The **Rayleigh quotients** of a partial linear map `A` on a subspace `K`: the values
`re ⟪A x, x⟫ / ‖x‖ ^ 2` for the nonzero vectors `x` of the domain of `A` that lie in `K`. -/
noncomputable def rayleighQuotients (A : E →ₗ.[𝕜] E) (K : Submodule 𝕜 E) : Set ℝ :=
  (fun x : A.domain ↦ re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2) '' {x | (x : E) ∈ K ∧ x ≠ 0}

/-- The definition of `LinearPMap.rayleighQuotients`. -/
theorem rayleighQuotients_def (A : E →ₗ.[𝕜] E) (K : Submodule 𝕜 E) :
    A.rayleighQuotients K =
      (fun x : A.domain ↦ re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2) '' {x | (x : E) ∈ K ∧ x ≠ 0} :=
  (rfl)

/-- A nonzero vector of `dom A ∩ K` gives a Rayleigh quotient of `A` on `K`. -/
theorem div_mem_rayleighQuotients {x : A.domain} (hx : (x : E) ∈ K) (h0 : x ≠ 0) :
    re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2 ∈ A.rayleighQuotients K :=
  ⟨x, ⟨hx, h0⟩, rfl⟩

/-- The set of Rayleigh quotients of `A` grows with the subspace. -/
@[gcongr]
theorem rayleighQuotients_mono {K' : Submodule 𝕜 E} (h : K ≤ K') :
    A.rayleighQuotients K ⊆ A.rayleighQuotients K' :=
  Set.image_mono fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- There are no Rayleigh quotients on the zero subspace. -/
@[simp]
theorem rayleighQuotients_bot : A.rayleighQuotients ⊥ = ∅ := by
  rw [rayleighQuotients_def, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
  exact fun x hx ↦ hx.2 (Subtype.ext ((Submodule.mem_bot 𝕜).1 hx.1))

/-- A number `t` is a lower bound of the Rayleigh quotients of `A` on `K` exactly when
`t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` for every `x` in `dom A ∩ K`. -/
theorem mem_lowerBounds_rayleighQuotients_iff {t : ℝ} :
    t ∈ lowerBounds (A.rayleighQuotients K) ↔
      ∀ x : A.domain, (x : E) ∈ K → t * ‖(x : E)‖ ^ 2 ≤ re ⟪A x, (x : E)⟫_𝕜 := by
  refine ⟨fun h x hx ↦ ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | h0
    · simp
    · have h0' : 0 < ‖(x : E)‖ ^ 2 := by
        have : (x : E) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
        positivity
      exact (le_div_iff₀ h0').1 (h (div_mem_rayleighQuotients hx h0))
  · rintro h _ ⟨x, ⟨hx, h0⟩, rfl⟩
    have h0' : 0 < ‖(x : E)‖ ^ 2 := by
      have : (x : E) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
      positivity
    exact (le_div_iff₀ h0').2 (h x hx)

/-- The Rayleigh quotients of `A` on an invariant subspace `K` are those of the restriction of `A`
to `K`, on the whole of `K`. -/
theorem rayleighQuotients_restrict_top (hK : ∀ x : A.domain, (x : E) ∈ K → A x ∈ K) :
    (A.restrict hK).rayleighQuotients ⊤ = A.rayleighQuotients K := by
  ext r
  constructor
  · rintro ⟨x, ⟨-, h0⟩, rfl⟩
    refine ⟨⟨(x : K), (mem_restrict_domain hK).1 x.property⟩,
      ⟨(x : K).property, fun h ↦ h0 ?_⟩, ?_⟩
    · exact Subtype.ext (Subtype.ext (congrArg (fun z : A.domain ↦ (z : E)) h))
    · simp only [Submodule.coe_inner, coe_restrict_apply, Submodule.norm_coe]
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    refine ⟨⟨⟨x, hx⟩, (mem_restrict_domain hK).2 x.property⟩,
      ⟨Submodule.mem_top, fun h ↦ h0 ?_⟩, ?_⟩
    · exact Subtype.ext (congrArg (fun z : (A.restrict hK).domain ↦ ((z : K) : E)) h)
    · simp only [Submodule.coe_inner, coe_restrict_apply, ← Submodule.norm_coe]

/-- **A nonzero reducing subspace has Rayleigh quotients.** If `A` is densely defined and `K ≠ 0`
reduces `A`, then `dom A ∩ K` is dense in `K`, so it contains a nonzero vector. -/
theorem IsReducing.rayleighQuotients_nonempty [K.HasOrthogonalProjection] (hR : A.IsReducing K)
    (hA : Dense (A.domain : Set E)) (hK : K ≠ ⊥) : (A.rayleighQuotients K).Nonempty := by
  obtain ⟨y, hyK, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨x, hx0, hx⟩ := (hR.dense_restrict_domain hA).inter_open_nonempty {0}ᶜ
    isOpen_compl_singleton ⟨⟨y, hyK⟩, fun h ↦ hy (congrArg Subtype.val h)⟩
  have hxA : (x : E) ∈ A.domain := (mem_restrict_domain _).1 hx
  exact ⟨_, div_mem_rayleighQuotients (A := A) (x := ⟨x, hxA⟩) x.property
    fun h ↦ hx0 (Subtype.ext (congrArg (fun z : A.domain ↦ (z : E)) h))⟩

end LinearPMap
