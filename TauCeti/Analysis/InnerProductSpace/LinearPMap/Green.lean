/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# The Green operator of a self-adjoint operator with compact resolvent

Let `A` be a self-adjoint partial linear map with compact resolvent on a complex Hilbert space
`H`, such as a self-adjoint elliptic operator on a closed manifold, or the Laplacian of an
elliptic complex. Its kernel `ker A` is finite-dimensional, and `A` is bounded below on
`D(A) ∩ (ker A)ᗮ`: there is `c > 0`, the least absolute value of a nonzero eigenvalue when there
is one, with `c ‖u‖ ≤ ‖A u‖` there. Consequently the range of `A` is closed and equals
`(ker A)ᗮ`, so that `A u = f` is solvable exactly when `f` is orthogonal to `ker A`, and
`H = ker A ⊕ range A` is an orthogonal splitting, the abstract Hodge decomposition.

The **Green operator** `G = A.greenOperator hA h` is the bounded operator that vanishes on
`ker A` and inverts `A` on `(ker A)ᗮ`. With `Π` the orthogonal projection onto `ker A`, it
satisfies

`A G f = f - Π f`, `G A u = u - Π u`,

for `f ∈ H` and `u ∈ D(A)`. It is self-adjoint and compact, its range is `D(A) ∩ (ker A)ᗮ`, its
norm is at most `c⁻¹`, and it acts on an eigenvector of `A` with nonzero eigenvalue `μ` as
multiplication by `μ⁻¹`. If `ker A = H` then `G = 0`.

## Main results

* `IsSelfAdjoint.exists_pos_mul_norm_le_norm_apply_of_mem_orthogonal_ker`: with compact
  resolvent, `A` is bounded below on `D(A) ∩ (ker A)ᗮ`.
* `IsSelfAdjoint.range_eq_orthogonal_ker`, `IsSelfAdjoint.exists_apply_eq_iff_mem_orthogonal_ker`
  and `IsSelfAdjoint.isCompl_ker_range`: the range is closed and equal to `(ker A)ᗮ`, the
  solvability criterion, and the orthogonal splitting `H = ker A ⊕ range A`.
* `LinearPMap.greenOperator`: the Green operator, with `LinearPMap.apply_greenOperator`,
  `LinearPMap.greenOperator_apply_apply`, `LinearPMap.isSelfAdjoint_greenOperator`,
  `LinearPMap.isCompactOperator_greenOperator` and `LinearPMap.norm_greenOperator_le`.
* `LinearPMap.IsFormalAdjoint.re_inner_apply_eq_zero_iff` and
  `LinearPMap.IsFormalAdjoint.ker_eq_bot_of_mul_re_inner_le`: the quadratic form of a symmetric
  operator with dense domain, `0 ≤ re ⟪A u, u⟫` and `ker A = 0` is definite, so a form dominating
  it has trivial kernel.
* `LinearPMap.greenOperator_nonneg`, `LinearPMap.greenOperator_injective` and
  `LinearPMap.commute_greenOperator`: for a strictly positive `A`, with `0 ≤ re ⟪A u, u⟫` and
  `ker A = 0`, the Green operator is a positive injective inverse of `A`, commuting with every
  bounded operator that commutes with `A`.
* `LinearPMap.inv_smul_greenOperator_le_greenOperator`: if `D(A) ⊆ D(B)` and
  `re ⟪B u, u⟫ ≤ c re ⟪A u, u⟫` on `D(A)`, for a strictly positive `B`, then `c⁻¹ G_A ≤ G_B`. The
  proof tests the positivity of `B` on `c⁻¹ G_A f - G_B f`, the variational characterization
  `re ⟪f, G_B f⟫ = sup (2 re ⟪f, w⟫ - re ⟪B w, w⟫)` of the inverse.
* `ContinuousLinearMap.isInvertible_of_ker_domainOperator_eq_bot` and
  `ContinuousLinearMap.greenOperator_domainOperator`: for an injective `ι : D →L H` from a Banach
  space `D` and `T : D →L H`, if the operator `ι x ↦ T x` with domain the range of `ι`
  (`LinearMap.domainOperator`) is self-adjoint with compact resolvent and injective, then `T` is
  invertible and the Green operator is `ι ∘ T⁻¹`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  §§6.8–6.10.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14.
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

/-! ### Definiteness of a nonnegative form -/

section Form

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E}

/-- The quadratic form of a strictly positive symmetric operator is definite: if `A` is symmetric
with dense domain, `0 ≤ re ⟪A u, u⟫` and `ker A = 0`, then `re ⟪A u, u⟫ = 0` only for `u = 0`. By
the Cauchy–Schwarz inequality for the nonnegative form `⟪A u, v⟫`, `re ⟪A u, u⟫ = 0` makes `A u`
orthogonal to the dense domain. -/
theorem IsFormalAdjoint.re_inner_apply_eq_zero_iff (hA : A.IsFormalAdjoint A)
    (hd : Dense (A.domain : Set E)) (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : E)⟫_𝕜)
    (hker : A.ker = ⊥) {u : A.domain} :
    RCLike.re ⟪A u, (u : E)⟫_𝕜 = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, by rintro rfl; simp⟩
  -- The form `⟪A x, y⟫` is a semi-inner product on `D(A)`.
  let c : PreInnerProductSpace.Core 𝕜 A.domain :=
    { inner x y := ⟪A x, (y : E)⟫_𝕜
      conj_inner_symm x y := by rw [inner_conj_symm, hA x y]
      re_inner_nonneg := hpos
      add_left x y z := by simp only [LinearPMap.map_add, inner_add_left]
      smul_left x y r := by simp only [LinearPMap.map_smul, inner_smul_left] }
  -- The `inner` field of `c` is the form `⟪A x, y⟫` by its definition above.
  have hc (x y : A.domain) : c.inner x y = ⟪A x, (y : E)⟫_𝕜 := rfl
  have hAu : A u = 0 := hd.eq_zero_of_inner_left 𝕜 fun v hv ↦ by
    have hcs := @InnerProductSpace.Core.inner_mul_inner_self_le 𝕜 A.domain _ _ _ c u ⟨v, hv⟩
    rw [InnerProductSpace.Core.norm_inner_symm (c := c) ⟨v, hv⟩ u, hc, hc, hc, hu, zero_mul] at hcs
    exact norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm hcs (mul_self_nonneg _)))
  have hmem : (u : E) ∈ A.ker := coe_mem_ker_iff.2 hAu
  rw [hker, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

/-- A quadratic form that dominates that of a strictly positive symmetric operator has trivial
kernel: if `D(B) ⊆ D(A)` and `c re ⟪A u, u⟫ ≤ re ⟪B u, u⟫` on `D(B)` for some `c > 0`, where `A`
is symmetric with dense domain, `0 ≤ re ⟪A u, u⟫` and `ker A = 0`, then `ker B = 0`. -/
theorem IsFormalAdjoint.ker_eq_bot_of_mul_re_inner_le (hA : A.IsFormalAdjoint A)
    (hd : Dense (A.domain : Set E)) (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : E)⟫_𝕜)
    (hker : A.ker = ⊥) {B : E →ₗ.[𝕜] E} (hdom : B.domain ≤ A.domain) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u : B.domain, c * RCLike.re ⟪A (Submodule.inclusion hdom u), (u : E)⟫_𝕜 ≤
      RCLike.re ⟪B u, (u : E)⟫_𝕜) :
    B.ker = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  obtain ⟨u, rfl, hu⟩ := mem_ker_iff.1 hf
  -- `c re ⟪A u, u⟫ ≤ re ⟪B u, u⟫ = 0` forces `u = 0`, since the form of `A` is definite.
  have h0 := (hle u).trans_eq (by rw [hu, inner_zero_left, _root_.map_zero])
  have hu0 := (hA.re_inner_apply_eq_zero_iff hd hpos hker).1
    (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (hpos _))
  exact (Submodule.mem_bot 𝕜).2 (congrArg Subtype.val hu0)

end Form

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- **Spectral gap on the kernel complement.** A self-adjoint operator with compact resolvent is
bounded below on `D(A) ∩ (ker A)ᗮ`: there is `c > 0` with `c ‖u‖ ≤ ‖A u‖` there. When `A` has a
nonzero eigenvalue, `c` can be taken to be the least absolute value of one. -/
theorem _root_.IsSelfAdjoint.exists_pos_mul_norm_le_norm_apply_of_mem_orthogonal_ker
    (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    ∃ c > 0, ∀ u : A.domain, (u : H) ∈ A.kerᗮ → c * ‖(u : H)‖ ≤ ‖A u‖ := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  obtain ⟨c, hc, hgap⟩ := h.exists_pos_mul_norm_le_norm_apply b hA.isFormalAdjoint hb
  refine ⟨c, hc, fun u hu ↦ hgap u fun k hk ↦ ?_⟩
  obtain ⟨hk', hbk⟩ := hb k
  refine Submodule.inner_right_of_mem_orthogonal (mem_ker_iff.2 ⟨⟨b k, hk'⟩, rfl, ?_⟩) hu
  rw [hbk, hk, Complex.ofReal_zero, zero_smul]

/-- **Closed range.** A self-adjoint operator with compact resolvent has closed range. -/
theorem _root_.IsSelfAdjoint.isClosed_range (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    _root_.IsClosed (LinearMap.range A.toFun : Set H) := by
  obtain ⟨c, hc, hbound⟩ := hA.exists_pos_mul_norm_le_norm_apply_of_mem_orthogonal_ker h
  exact isClosed_range_of_norm_le_mul_norm hA.isClosed fun u hu ↦
    (le_inv_mul_iff₀ hc).2 (hbound u hu)

/-- **Fredholm alternative.** The range of a self-adjoint operator with compact resolvent is the
orthogonal complement of its kernel. -/
theorem _root_.IsSelfAdjoint.range_eq_orthogonal_ker (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) : LinearMap.range A.toFun = A.kerᗮ := by
  rw [← hA.orthogonal_range_eq_ker, Submodule.orthogonal_orthogonal_eq_closure,
    (hA.isClosed_range h).submodule_topologicalClosure_eq]

/-- **Solvability.** For a self-adjoint operator with compact resolvent, `A u = f` has a solution
`u ∈ D(A)` exactly when `f` is orthogonal to the kernel of `A`. -/
theorem _root_.IsSelfAdjoint.exists_apply_eq_iff_mem_orthogonal_ker (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) {f : H} : (∃ u : A.domain, A u = f) ↔ f ∈ A.kerᗮ := by
  rw [← hA.range_eq_orthogonal_ker h, LinearMap.mem_range]
  rfl

/-- **Hodge splitting.** For a self-adjoint operator with compact resolvent, `H` is the orthogonal
direct sum of the kernel and the range. -/
theorem _root_.IsSelfAdjoint.isCompl_ker_range (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) : IsCompl A.ker (LinearMap.range A.toFun) := by
  have := h.hasOrthogonalProjection_ker
  rw [hA.range_eq_orthogonal_ker h]
  exact A.ker.isCompl_orthogonal

/-! ### The Green operator -/

/-- The restriction of `A` to `D(A) ∩ (ker A)ᗮ`, with values in `(ker A)ᗮ`. -/
private def kerOrthogonalPart (A : H →ₗ.[ℂ] H) (hA : A.IsFormalAdjoint A) :
    A.kerᗮ.comap A.domain.subtype →ₗ[ℂ] A.kerᗮ :=
  LinearMap.codRestrict A.kerᗮ (A.toFun ∘ₗ (A.kerᗮ.comap A.domain.subtype).subtype) fun x ↦
    hA.range_le_orthogonal_ker (LinearMap.mem_range_self A.toFun x)

omit [CompleteSpace H] in
private theorem coe_kerOrthogonalPart (hA : A.IsFormalAdjoint A)
    (x : A.kerᗮ.comap A.domain.subtype) : (kerOrthogonalPart A hA x : H) = A x :=
  rfl

private theorem bijective_kerOrthogonalPart (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    Function.Bijective (kerOrthogonalPart A hA.isFormalAdjoint) := by
  have := h.hasOrthogonalProjection_ker
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun f ↦ ?_⟩
  · -- An element of the kernel orthogonal to the kernel vanishes.
    have hx' : ((x : A.domain) : H) ∈ A.ker ⊓ A.kerᗮ :=
      ⟨coe_mem_ker_iff.2 (by
        rw [← coe_kerOrthogonalPart hA.isFormalAdjoint, hx, ZeroMemClass.coe_zero]), x.property⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hx'
    exact Subtype.ext (Subtype.ext hx')
  · obtain ⟨u, hu⟩ := (hA.exists_apply_eq_iff_mem_orthogonal_ker h).2 f.property
    obtain ⟨v, hv, hAv⟩ := exists_coe_eq_sub_starProjection u
    refine ⟨⟨v, ?_⟩, Subtype.ext ?_⟩
    · rw [Submodule.mem_comap, Submodule.subtype_apply, hv]
      exact A.ker.sub_starProjection_mem_orthogonal _
    · rw [coe_kerOrthogonalPart, hAv, hu]

/-- The Green operator as a linear map: invert `kerOrthogonalPart` after projecting onto
`(ker A)ᗮ`. -/
private def greenLinearMap (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    H →ₗ[ℂ] H :=
  haveI := h.hasOrthogonalProjection_ker
  A.domain.subtype ∘ₗ (A.kerᗮ.comap A.domain.subtype).subtype ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_kerOrthogonalPart hA h)).symm.toLinearMap ∘ₗ
      (A.kerᗮ.orthogonalProjectionOnto : H →ₗ[ℂ] A.kerᗮ)

/-- The characteristic properties of `greenLinearMap`: its values lie in `D(A) ∩ (ker A)ᗮ` and
`A` maps them back to `f - Π f`. -/
private theorem greenLinearMap_spec [A.ker.HasOrthogonalProjection] (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) (f : H) :
    ∃ u : A.domain, (u : H) = greenLinearMap A hA h f ∧ (u : H) ∈ A.kerᗮ ∧
      A u = f - A.ker.starProjection f := by
  set e := LinearEquiv.ofBijective _ (bijective_kerOrthogonalPart hA h)
  set w := e.symm (A.kerᗮ.orthogonalProjectionOnto f)
  have hw : kerOrthogonalPart A hA.isFormalAdjoint w = A.kerᗮ.orthogonalProjectionOnto f :=
    e.apply_symm_apply _
  refine ⟨w, rfl, w.property, ?_⟩
  rw [← coe_kerOrthogonalPart hA.isFormalAdjoint, hw, ← Submodule.starProjection_apply,
    Submodule.starProjection_orthogonal_val]

/-- The Green operator is bounded by `c⁻¹` whenever `A` is bounded below by `c` on the kernel
complement. -/
private theorem norm_greenLinearMap_le (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ u : A.domain, (u : H) ∈ A.kerᗮ → c * ‖(u : H)‖ ≤ ‖A u‖) (f : H) :
    ‖greenLinearMap A hA h f‖ ≤ c⁻¹ * ‖f‖ := by
  have := h.hasOrthogonalProjection_ker
  obtain ⟨u, hu, huK, hAu⟩ := greenLinearMap_spec hA h f
  rw [← hu, le_inv_mul_iff₀ hc]
  refine (hbound u huK).trans ?_
  rw [hAu, ← Submodule.starProjection_orthogonal_val]
  exact A.kerᗮ.norm_starProjection_apply_le f

/-- The **Green operator** of a self-adjoint operator `A` with compact resolvent on a complex
Hilbert space: the bounded operator vanishing on `ker A` and inverting `A` on `(ker A)ᗮ`. For
`f ∈ H`, `G f` is the unique `u ∈ D(A) ∩ (ker A)ᗮ` with `A u = f - Π f`, where `Π` is the
orthogonal projection onto `ker A` (`LinearPMap.apply_greenOperator`,
`LinearPMap.greenOperator_eq_of_apply_eq`). -/
def greenOperator (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    H →L[ℂ] H :=
  (greenLinearMap A hA h).mkContinuousOfExistsBound <| by
    obtain ⟨c, hc, hbound⟩ := hA.exists_pos_mul_norm_le_norm_apply_of_mem_orthogonal_ker h
    exact ⟨c⁻¹, norm_greenLinearMap_le hA h hc hbound⟩

variable (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)

/-- The Green operator takes values in the domain of `A`. -/
theorem greenOperator_mem_domain (f : H) : A.greenOperator hA h f ∈ A.domain := by
  have := h.hasOrthogonalProjection_ker
  obtain ⟨u, hu, -, -⟩ := greenLinearMap_spec hA h f
  exact hu ▸ u.property

/-- The Green operator takes values in the orthogonal complement of the kernel of `A`. -/
theorem greenOperator_mem_orthogonal_ker (f : H) : A.greenOperator hA h f ∈ A.kerᗮ := by
  have := h.hasOrthogonalProjection_ker
  obtain ⟨u, hu, huK, -⟩ := greenLinearMap_spec hA h f
  exact hu ▸ huK

/-- **`A G = 1 - Π`**: the Green operator inverts `A` up to the projection `Π` onto its kernel. -/
@[simp]
theorem apply_greenOperator [A.ker.HasOrthogonalProjection] (f : H) :
    A ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩ = f - A.ker.starProjection f := by
  obtain ⟨u, hu, -, hAu⟩ := greenLinearMap_spec hA h f
  have hu' : u = ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩ := Subtype.ext hu
  rw [← hu', hAu]

/-- **Uniqueness.** `G f` is the only `u ∈ D(A) ∩ (ker A)ᗮ` with `A u = f - Π f`. -/
theorem greenOperator_eq_of_apply_eq [A.ker.HasOrthogonalProjection] {f : H} {u : A.domain}
    (hu : (u : H) ∈ A.kerᗮ) (hAu : A u = f - A.ker.starProjection f) :
    A.greenOperator hA h f = u := by
  set g : A.domain := ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩
  -- The difference `G f - u` lies in the kernel and in its orthogonal complement.
  have hmem : ((g - u : A.domain) : H) ∈ A.ker ⊓ A.kerᗮ :=
    ⟨coe_mem_ker_iff.2 (by rw [map_sub, apply_greenOperator, hAu, sub_self]),
      sub_mem (A.greenOperator_mem_orthogonal_ker hA h f) hu⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, Submodule.coe_sub, sub_eq_zero] at hmem
  exact hmem

/-- **`G A = 1 - Π`** on the domain of `A`. -/
@[simp]
theorem greenOperator_apply_apply [A.ker.HasOrthogonalProjection] (u : A.domain) :
    A.greenOperator hA h (A u) = u - A.ker.starProjection u := by
  obtain ⟨v, hv, hAv⟩ := exists_coe_eq_sub_starProjection u
  rw [← hv]
  refine A.greenOperator_eq_of_apply_eq hA h (hv ▸ A.ker.sub_starProjection_mem_orthogonal _) ?_
  rw [hAv, (A.ker.starProjection_apply_eq_zero_iff).2
    (hA.isFormalAdjoint.apply_mem_orthogonal_ker u), sub_zero]

/-- The Green operator vanishes on the kernel of `A`. -/
theorem greenOperator_apply_of_mem_ker {f : H} (hf : f ∈ A.ker) : A.greenOperator hA h f = 0 := by
  have := h.hasOrthogonalProjection_ker
  have h0 := A.greenOperator_eq_of_apply_eq hA h (u := 0) (Submodule.zero_mem _)
    (by rw [map_zero, Submodule.starProjection_eq_self_iff.2 hf, sub_self])
  rwa [ZeroMemClass.coe_zero] at h0

/-- The kernel of the Green operator is the kernel of `A`. -/
theorem ker_greenOperator : LinearMap.ker (A.greenOperator hA h : H →ₗ[ℂ] H) = A.ker := by
  have := h.hasOrthogonalProjection_ker
  refine le_antisymm (fun f hf ↦ ?_) fun f hf ↦ A.greenOperator_apply_of_mem_ker hA h hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have hA0 := A.apply_greenOperator hA h f
  have h0 : (⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩ : A.domain) = 0 :=
    Subtype.ext hf
  rw [h0, map_zero, eq_comm, sub_eq_zero] at hA0
  exact Submodule.starProjection_eq_self_iff.1 hA0.symm

/-- The range of the Green operator is `D(A) ∩ (ker A)ᗮ`. -/
theorem range_greenOperator :
    LinearMap.range (A.greenOperator hA h : H →ₗ[ℂ] H) = A.domain ⊓ A.kerᗮ := by
  have := h.hasOrthogonalProjection_ker
  refine le_antisymm ?_ fun u ⟨hu, huK⟩ ↦ ⟨A ⟨u, hu⟩, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact ⟨A.greenOperator_mem_domain hA h f, A.greenOperator_mem_orthogonal_ker hA h f⟩
  · rw [ContinuousLinearMap.coe_coe, greenOperator_apply_apply,
      (A.ker.starProjection_apply_eq_zero_iff).2 huK, sub_zero]

/-- The Green operator vanishes exactly when the kernel of `A` is the whole space. -/
theorem greenOperator_eq_zero_iff : A.greenOperator hA h = 0 ↔ A.ker = ⊤ := by
  rw [← A.ker_greenOperator hA h, LinearMap.ker_eq_top, ← ContinuousLinearMap.toLinearMap_zero,
    ContinuousLinearMap.coe_inj]

/-- The Green operator acts on an eigenvector of `A` for a nonzero eigenvalue `μ` as multiplication
by `μ⁻¹`. -/
theorem greenOperator_apply_of_apply_eq_smul (x : A.domain) {μ : ℂ} (hμ : μ ≠ 0)
    (hx : A x = μ • (x : H)) : A.greenOperator hA h x = μ⁻¹ • (x : H) := by
  have := h.hasOrthogonalProjection_ker
  -- An eigenvector for a nonzero eigenvalue lies in the range, hence is orthogonal to the kernel.
  have hxK : (x : H) ∈ A.kerᗮ := by
    rw [← inv_smul_smul₀ hμ (x : H), ← hx]
    exact Submodule.smul_mem _ _ (hA.isFormalAdjoint.apply_mem_orthogonal_ker x)
  have hGA := A.greenOperator_apply_apply hA h x
  rw [hx, ContinuousLinearMap.map_smul, (A.ker.starProjection_apply_eq_zero_iff).2 hxK,
    sub_zero] at hGA
  exact (eq_inv_smul_iff₀ hμ).2 hGA

/-- The Green operator is self-adjoint. -/
theorem isSelfAdjoint_greenOperator : IsSelfAdjoint (A.greenOperator hA h) := by
  have := h.hasOrthogonalProjection_ker
  refine LinearMap.IsSymmetric.isSelfAdjoint fun f g ↦ ?_
  simp only [ContinuousLinearMap.coe_coe]
  -- Write `f = A (G f) + Π f` and `g = A (G g) + Π g`, and use the symmetry of `A`.
  have hf := A.apply_greenOperator hA h f
  have hg := A.apply_greenOperator hA h g
  have hGf := A.greenOperator_mem_orthogonal_ker hA h f
  have hGg := A.greenOperator_mem_orthogonal_ker hA h g
  calc ⟪A.greenOperator hA h f, g⟫_ℂ
      = ⟪A.greenOperator hA h f, (g - A.ker.starProjection g) + A.ker.starProjection g⟫_ℂ := by
        rw [sub_add_cancel]
    _ = ⟪A.greenOperator hA h f, g - A.ker.starProjection g⟫_ℂ := by
        rw [inner_add_right,
          Submodule.inner_left_of_mem_orthogonal (A.ker.starProjection_apply_mem g) hGf, add_zero]
    _ = ⟪f - A.ker.starProjection f, A.greenOperator hA h g⟫_ℂ := by
        rw [← hf, ← hg]
        exact (hA.isFormalAdjoint _ _).symm
    _ = ⟪f, A.greenOperator hA h g⟫_ℂ := by
        rw [inner_sub_left,
          Submodule.inner_right_of_mem_orthogonal (A.ker.starProjection_apply_mem f) hGg, sub_zero]

/-- The Green operator is compact: `G = R(i) (i G - 1 + Π)` for the compact resolvent `R(i)`. -/
theorem isCompactOperator_greenOperator : IsCompactOperator (A.greenOperator hA h) := by
  have := h.hasOrthogonalProjection_ker
  have hi := hA.I_mem_resolventSet
  have hG : A.greenOperator hA h = A.resolvent Complex.I ∘L
      (Complex.I • A.greenOperator hA h - ContinuousLinearMap.id ℂ H + A.ker.starProjection) := by
    ext f
    set g : A.domain := ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩
    have hf : Complex.I • (g : H) - A g =
        Complex.I • A.greenOperator hA h f - f + A.ker.starProjection f := by
      rw [apply_greenOperator]
      abel
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply]
    rw [← hf, resolvent_smul_sub_apply hi]
  rw [hG, ContinuousLinearMap.coe_comp]
  exact (h.isCompactOperator_resolvent hi).comp_clm _

/-- **Norm bound.** If `c ‖u‖ ≤ ‖A u‖` on `D(A) ∩ (ker A)ᗮ` with `c > 0`, for instance for `c` the
least absolute value of a nonzero eigenvalue, then `‖G‖ ≤ c⁻¹`. -/
theorem norm_greenOperator_le {c : ℝ} (hc : 0 < c)
    (hbound : ∀ u : A.domain, (u : H) ∈ A.kerᗮ → c * ‖(u : H)‖ ≤ ‖A u‖) :
    ‖A.greenOperator hA h‖ ≤ c⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le)
    (norm_greenLinearMap_le hA h hc hbound)


/-! ### Strictly positive operators -/

/-- The Green operator of a self-adjoint operator with compact resolvent and nonnegative quadratic
form is a positive operator. -/
theorem greenOperator_nonneg (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) :
    0 ≤ A.greenOperator hA h := by
  have := h.hasOrthogonalProjection_ker
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨(A.isSelfAdjoint_greenOperator hA h).isSymmetric, fun f ↦ ?_⟩
  set u : A.domain := ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩
  -- Write `f = A (G f) + Π f`; the projection onto the kernel is orthogonal to `G f`.
  have hf : f = A u + A.ker.starProjection f := by
    rw [apply_greenOperator, sub_add_cancel]
  have horth : ⟪A.ker.starProjection f, (u : H)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (A.ker.starProjection_apply_mem f)
      (A.greenOperator_mem_orthogonal_ker hA h f)
  have hGf : A.greenOperator hA h f = (u : H) := rfl
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_re_symm, hGf, hf, inner_add_left, horth,
    add_zero]
  exact hpos u

/-- If `ker A = 0`, the Green operator is a right inverse of `A`: `A (G f) = f`. -/
theorem apply_greenOperator_of_ker_eq_bot (hker : A.ker = ⊥) (f : H) :
    A ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩ = f := by
  have := h.hasOrthogonalProjection_ker
  rw [apply_greenOperator, (A.ker.starProjection_apply_eq_zero_iff).2 (by simp [hker]), sub_zero]

/-- If `ker A = 0`, the Green operator is a left inverse of `A`: `G (A u) = u`. -/
theorem greenOperator_apply_apply_of_ker_eq_bot (hker : A.ker = ⊥) (u : A.domain) :
    A.greenOperator hA h (A u) = u := by
  have := h.hasOrthogonalProjection_ker
  rw [greenOperator_apply_apply, (A.ker.starProjection_apply_eq_zero_iff).2 (by simp [hker]),
    sub_zero]

/-- If `ker A = 0`, the Green operator is injective. -/
theorem greenOperator_injective (hker : A.ker = ⊥) :
    Function.Injective (A.greenOperator hA h) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, ker_greenOperator, hker]

/-- If `ker A = 0`, the range of the Green operator is the domain of `A`. -/
theorem range_greenOperator_of_ker_eq_bot (hker : A.ker = ⊥) :
    LinearMap.range (A.greenOperator hA h : H →ₗ[ℂ] H) = A.domain := by
  rw [range_greenOperator, hker, Submodule.bot_orthogonal_eq_top, inf_top_eq]

omit [CompleteSpace H] in
/-- The eigenvalues of a strictly positive operator are positive: if `0 ≤ re ⟪A u, u⟫` on the
domain and `ker A = 0`, then `A u = λ u` with `u ≠ 0` forces `0 < λ`. -/
theorem pos_of_apply_eq_smul (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
    (hker : A.ker = ⊥) {u : A.domain} (hu0 : (u : H) ≠ 0) {lam : ℝ}
    (hu : A u = (lam : ℂ) • (u : H)) : 0 < lam := by
  have hnorm : 0 < ‖(u : H)‖ ^ 2 := by positivity
  have hre : RCLike.re ⟪A u, (u : H)⟫_ℂ = lam * ‖(u : H)‖ ^ 2 := by
    rw [hu, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    exact Complex.re_ofReal_mul lam _ |>.trans (by norm_cast)
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left (hre ▸ hpos u) hnorm) fun hlam ↦ hu0 ?_
  have hmem : (u : H) ∈ A.ker := coe_mem_ker_iff.2 (by rw [hu, ← hlam, Complex.ofReal_zero,
    zero_smul])
  rwa [hker, Submodule.mem_bot] at hmem

/-- A bounded operator commuting with a strictly positive operator `A` commutes with its Green
operator. -/
theorem commute_greenOperator {U : H →L[ℂ] H} (hUdom : ∀ u ∈ A.domain, U u ∈ A.domain)
    (hUA : ∀ u : A.domain, A ⟨U u, hUdom u u.property⟩ = U (A u)) (hker : A.ker = ⊥) :
    Commute (A.greenOperator hA h) U := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  -- Both `G (U f)` and `U (G f)` solve `A v = U f`.
  set u : A.domain := ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩
  have h1 := A.greenOperator_apply_apply_of_ker_eq_bot hA h hker ⟨U u, hUdom u u.property⟩
  rw [hUA, A.apply_greenOperator_of_ker_eq_bot hA h hker] at h1
  exact h1

/-- **Comparison of Green operators.** Let `A` and `B` be self-adjoint operators with compact
resolvent, `B` with nonnegative quadratic form and trivial kernel, such that `D(A) ⊆ D(B)` and
`re ⟪B u, u⟫ ≤ c re ⟪A u, u⟫` on `D(A)` for some `c > 0`. Then the Green operators satisfy
`c⁻¹ G_A ≤ G_B`: inverting reverses the comparison of the quadratic forms. -/
theorem inv_smul_greenOperator_le_greenOperator {B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) (hBc : B.HasCompactResolvent)
    (hBpos : ∀ u : B.domain, 0 ≤ RCLike.re ⟪B u, (u : H)⟫_ℂ) (hBker : B.ker = ⊥)
    (hdom : A.domain ≤ B.domain) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u : A.domain, RCLike.re ⟪B (Submodule.inclusion hdom u), (u : H)⟫_ℂ ≤
      c * RCLike.re ⟪A u, (u : H)⟫_ℂ) :
    c⁻¹ • A.greenOperator hA h ≤ B.greenOperator hB hBc := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨((B.isSelfAdjoint_greenOperator hB hBc).sub
    ((IsSelfAdjoint.all c⁻¹).smul (A.isSelfAdjoint_greenOperator hA h))).isSymmetric, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  -- `z = G_B f` and `u = G_A f` solve `B z = f` and `A u = f - Π f`.
  set z : B.domain := ⟨B.greenOperator hB hBc f, B.greenOperator_mem_domain hB hBc f⟩
  set u : A.domain := ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩
  have hz : B z = f := B.apply_greenOperator_of_ker_eq_bot hB hBc hBker f
  have := h.hasOrthogonalProjection_ker
  have hu : A u = f - A.ker.starProjection f := A.apply_greenOperator hA h f
  -- The projection of `f` onto `ker A` is orthogonal to `u = G_A f`.
  have hPu : ⟪A.ker.starProjection f, (u : H)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (A.ker.starProjection_apply_mem f)
      (A.greenOperator_mem_orthogonal_ker hA h f)
  -- Test the positivity of `B` on `w - z`, where `w = c⁻¹ u` minimizes `re ⟪B w, w⟫ - 2 re ⟪f, w⟫`
  -- for the larger form `c A`. Everything is expressed through `X = re ⟪f, G_A f⟫` and
  -- `re ⟪f, G_B f⟫`.
  set X := RCLike.re ⟪f, A.greenOperator hA h f⟫_ℂ
  set w : B.domain := Submodule.inclusion hdom ((c⁻¹ : ℂ) • u)
  have hw : (w : H) = ((c⁻¹ : ℝ) : ℂ) • A.greenOperator hA h f := by
    simp [w, u, Complex.ofReal_inv]
  have hre (x : ℂ) : RCLike.re (((c⁻¹ : ℝ) : ℂ) * x) = c⁻¹ * RCLike.re x :=
    Complex.re_ofReal_mul _ _
  have hwf : RCLike.re ⟪(w : H), f⟫_ℂ = c⁻¹ * X := by
    rw [hw, inner_smul_left, Complex.conj_ofReal, hre, inner_re_symm]
  have hfw : RCLike.re ⟪f, (w : H)⟫_ℂ = c⁻¹ * X := by
    rw [hw, inner_smul_right, hre]
  have hBw : RCLike.re ⟪B w, (w : H)⟫_ℂ ≤ c⁻¹ * X := by
    have hAw : A ((c⁻¹ : ℂ) • u) = ((c⁻¹ : ℝ) : ℂ) • (f - A.ker.starProjection f) := by
      rw [LinearPMap.map_smul, hu, Complex.ofReal_inv]
    have hcw : (((c⁻¹ : ℂ) • u : A.domain) : H) = (w : H) :=
      (Submodule.coe_inclusion hdom _).symm
    have hfPw : RCLike.re ⟪f - A.ker.starProjection f, (w : H)⟫_ℂ = c⁻¹ * X := by
      rw [inner_sub_left, _root_.map_sub, hfw, hw, inner_smul_right, hPu, mul_zero, RCLike.zero_re,
        sub_zero]
    have := hle ((c⁻¹ : ℂ) • u)
    rw [hAw, hcw, inner_smul_left, Complex.conj_ofReal, hre, hfPw] at this
    calc _ ≤ c * (c⁻¹ * (c⁻¹ * X)) := this
      _ = c⁻¹ * X := by field_simp
  have hpos := hBpos (w - z)
  rw [map_sub, hz, Submodule.coe_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    hB.isFormalAdjoint w z, hz] at hpos
  simp only [_root_.map_sub, hwf, hfw] at hpos
  simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_left, _root_.map_sub,
    inner_smul_left_eq_smul, RCLike.smul_re]
  rw [inner_re_symm (B.greenOperator hB hBc f), inner_re_symm (A.greenOperator hA h f)]
  have hzf : (z : H) = B.greenOperator hB hBc f := rfl
  rw [← hzf]
  linarith

end Complex

end LinearPMap

namespace ContinuousLinearMap

open Function

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D] {ι : D →L[ℂ] H} {hι : Injective ι}
  {T : D →L[ℂ] H}
  (hA : IsSelfAdjoint (ι.toLinearMap.domainOperator T.toLinearMap hι))
  (h : (ι.toLinearMap.domainOperator T.toLinearMap hι).HasCompactResolvent)
  (hker : (ι.toLinearMap.domainOperator T.toLinearMap hι).ker = ⊥)

include hA h hker in
/-- **Invertibility on a common domain.** If the operator `ι x ↦ T x` with domain the range of an
injective `ι : D →L H`, for a Banach space `D`, is self-adjoint with compact resolvent and
injective, then `T : D →L H` is invertible. -/
theorem isInvertible_of_ker_domainOperator_eq_bot : T.IsInvertible := by
  set A := ι.toLinearMap.domainOperator T.toLinearMap hι
  refine isInvertible_iff_bijective.2 ⟨fun x y hxy ↦ hι ?_, fun f ↦ ?_⟩
  · -- `ι x = G (T x)`, and likewise for `y`.
    have hx := A.greenOperator_apply_apply_of_ker_eq_bot hA h hker
      ⟨ι x, LinearMap.apply_mem_domain_domainOperator _ _ hι x⟩
    have hy := A.greenOperator_apply_apply_of_ker_eq_bot hA h hker
      ⟨ι y, LinearMap.apply_mem_domain_domainOperator _ _ hι y⟩
    rw [LinearMap.domainOperator_apply _ _ hι rfl] at hx hy
    exact hx.symm.trans (hxy ▸ hy)
  · -- `G f = ι x` for some `x`, and then `T x = A (G f) = f`.
    obtain ⟨x, hx⟩ := (LinearMap.mem_domain_domainOperator_iff _ _ hι).1
      (A.greenOperator_mem_domain hA h f)
    refine ⟨x, ?_⟩
    rw [← A.apply_greenOperator_of_ker_eq_bot hA h hker f]
    exact (LinearMap.domainOperator_apply _ _ hι (y := ⟨_, A.greenOperator_mem_domain hA h f⟩)
      hx).symm

include hA h hker in
/-- **The Green operator on a common domain.** If the operator `A : ι x ↦ T x` with domain the
range of an injective `ι : D →L H`, for a Banach space `D`, is self-adjoint with compact resolvent
and injective, then its Green operator is `ι ∘ T⁻¹`. -/
theorem greenOperator_domainOperator :
    (ι.toLinearMap.domainOperator T.toLinearMap hι).greenOperator hA h = ι ∘L T.inverse := by
  have hT := isInvertible_of_ker_domainOperator_eq_bot hA h hker
  ext f
  have hf := (ι.toLinearMap.domainOperator T.toLinearMap hι).greenOperator_apply_apply_of_ker_eq_bot
    hA h hker ⟨ι (T.inverse f), LinearMap.apply_mem_domain_domainOperator _ _ hι _⟩
  rwa [LinearMap.domainOperator_apply _ _ hι rfl, coe_coe, hT.self_apply_inverse] at hf

end ContinuousLinearMap
