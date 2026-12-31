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
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Inverse

/-!
# The Green operator of a self-adjoint operator with compact resolvent

Let `A` be a self-adjoint partial linear map with compact resolvent on a complex Hilbert space
`H`, such as a self-adjoint elliptic operator on a closed manifold, or the Laplacian of an
elliptic complex. Its kernel `ker A` is finite-dimensional, and `A` is bounded below on
`D(A) ∩ (ker A)ᗮ`: there is `c > 0`, the least absolute value of a nonzero eigenvalue when there
is one, with `c ‖u‖ ≤ ‖A u‖` there. The range of `A` is closed
(`LinearPMap.HasCompactResolvent.isClosed_range`), so it equals `(ker A)ᗮ`, `A u = f` is
solvable exactly when `f` is orthogonal to `ker A`, and `H = ker A ⊕ range A` is an orthogonal
splitting, the abstract Hodge decomposition. These three statements need only a closed range, and
hold over real Hilbert spaces as well: they are `IsSelfAdjoint.range_eq_orthogonal_ker`,
`IsSelfAdjoint.exists_apply_eq_iff_mem_orthogonal_ker` and `IsSelfAdjoint.isCompl_ker_range` in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint`.

The **Green operator** `G = A.greenOperator hA h` is the bounded operator that vanishes on
`ker A` and inverts `A` on `(ker A)ᗮ`. With `Π` the orthogonal projection onto `ker A`, it
satisfies

`A G f = f - Π f`, `G A u = u - Π u`,

for `f ∈ H` and `u ∈ D(A)`. It is self-adjoint and compact, its range is `D(A) ∩ (ker A)ᗮ`, its
norm is at most `c⁻¹`, and it acts on an eigenvector of `A` with nonzero eigenvalue `μ` as
multiplication by `μ⁻¹`. If `ker A = H` then `G = 0`. For nonnegative `A` its norm is exactly the
inverse of the first positive eigenvalue of `A`
(`LinearPMap.norm_greenOperator_eq_inv_firstPositiveEigenvalue`, in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.FirstPositiveEigenvalue`).

## Main results

* `IsSelfAdjoint.exists_pos_mul_norm_le_norm_apply_of_mem_orthogonal_ker`: with compact
  resolvent, `A` is bounded below on `D(A) ∩ (ker A)ᗮ`.
* `LinearPMap.greenOperator`: the Green operator, with `LinearPMap.apply_greenOperator`,
  `LinearPMap.greenOperator_apply_apply`, `LinearPMap.isSelfAdjoint_greenOperator`,
  `LinearPMap.isCompactOperator_greenOperator` and `LinearPMap.norm_greenOperator_le`.
* `LinearPMap.greenOperator_eq_comp_resolvent`: at every resolvent point `z`,
  `G = (z G - (1 - Π)) (z - A)⁻¹`, so `G` is a bounded operator times any resolvent of `A`.
* `LinearPMap.greenOperator_nonneg_iff`: the Green operator is nonnegative exactly when the
  quadratic form of `A` is nonnegative, even when `A` has a nontrivial kernel.
* `LinearPMap.greenOperator_nonneg`, `LinearPMap.greenOperator_injective`: for a strictly
  positive `A`, the Green operator is a positive injective inverse of `A`.
* `LinearPMap.eq_inverse_toPMap_top_greenOperator`: if `ker A = 0`, then `A` is the inverse of its
  Green operator `G`. So `z` is a resolvent point of `A` exactly when `1 - z G` is invertible
  (`LinearPMap.mem_continuousResolventSet_iff_isUnit_one_sub_smul_greenOperator`), and then
  `(z - A)⁻¹ = -G (1 - z G)⁻¹` (`LinearPMap.resolvent_eq_neg_greenOperator_mul_ringInverse`).
* `LinearPMap.Intertwines.comp_greenOperator`: if a bounded operator `X : H → K` intertwines
  self-adjoint operators with compact resolvent, `X A ⊆ B X`, then `X G_A = G_B X`, even with
  nontrivial kernels. The case `B = A` gives `LinearPMap.commute_greenOperator`.
* `LinearPMap.inv_smul_greenOperator_le_greenOperator`: if `D(A) ⊆ D(B)` and
  `re ⟪B u, u⟫ ≤ c re ⟪A u, u⟫` on `D(A)`, for a strictly positive `B`, then `c⁻¹ G_A ≤ G_B`. The
  proof applies the variational inequality of `B`
  (`LinearPMap.IsFormalAdjoint.two_mul_re_inner_sub_le`) at `G_B f` and `c⁻¹ G_A f`, that is the
  characterization `re ⟪f, G_B f⟫ = sup (2 re ⟪f, w⟫ - re ⟪B w, w⟫)` of the inverse.
* `LinearPMap.greenOperator_map_of_intertwines`: a continuous additive map `J`, possibly between
  spaces over different fields, with `A (J v) = J (T v)` on the domain of a self-adjoint `T`,
  carries solutions `w ⊥ ker T` of `T w = f - Π f` to `G_A (J f)`. The example is `1 ⊗ ·` from a
  real operator to a complex one restricting to it.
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
  · obtain ⟨u, hu⟩ := (hA.exists_apply_eq_iff_mem_orthogonal_ker h.isClosed_range).2 f.property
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

/-- **The Green operator through a resolvent.** At every resolvent point `z` of `A`,
`G = (z G - (1 - Π)) (z - A)⁻¹`, where `Π` is the orthogonal projection onto `ker A`. So `G` is a
bounded operator times any resolvent of `A`, and its approximation numbers are at most a constant
times those of the resolvent. -/
theorem greenOperator_eq_comp_resolvent [A.ker.HasOrthogonalProjection] {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) :
    A.greenOperator hA h =
      (z • A.greenOperator hA h - (1 - A.ker.starProjection)) ∘L A.resolvent z := by
  ext f
  -- Write `f = z u - A u` with `u = (z - A)⁻¹ f` and apply `G A = 1 - Π`.
  set u : A.domain := ⟨A.resolvent z f, resolvent_mem_domain hz f⟩
  have hf : f = z • (u : H) - A u := (smul_sub_apply_resolvent hz f).symm
  conv_lhs => rw [hf]
  simp [u]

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

/-- The Green operator acts on an eigenvector of `A` for the eigenvalue `μ` as multiplication by
`μ⁻¹`, read as `0` when `μ = 0`. -/
theorem greenOperator_apply_of_apply_eq_smul (x : A.domain) {μ : ℂ}
    (hx : A x = μ • (x : H)) : A.greenOperator hA h x = μ⁻¹ • (x : H) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [inv_zero, zero_smul]
    exact A.greenOperator_apply_of_mem_ker hA h (mem_ker_iff.2 ⟨x, rfl, by rw [hx, zero_smul]⟩)
  have := h.hasOrthogonalProjection_ker
  have hxK := hA.isFormalAdjoint.mem_orthogonal_ker_of_apply_eq_smul x hμ hx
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
  have hi := hA.I_mem_continuousResolventSet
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


/-! ### Nonnegativity and invertibility -/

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

/-- A self-adjoint operator with compact resolvent has a nonnegative Green operator exactly
when its quadratic form is nonnegative. The kernel may be nontrivial. -/
theorem greenOperator_nonneg_iff :
    0 ≤ A.greenOperator hA h ↔ ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ := by
  refine ⟨fun hG u ↦ ?_, greenOperator_nonneg hA h⟩
  -- Test positivity at `A u`. The kernel component of `u` is orthogonal to `A u`.
  have := h.hasOrthogonalProjection_ker
  have hu := (ContinuousLinearMap.nonneg_iff_isPositive.mp hG).re_inner_nonneg_right (A u)
  rwa [greenOperator_apply_apply, inner_sub_right,
    Submodule.inner_left_of_mem_orthogonal (A.ker.starProjection_apply_mem _)
      (hA.isFormalAdjoint.apply_mem_orthogonal_ker u), sub_zero] at hu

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

/-- If `ker A = 0`, then `A` is the inverse of its Green operator. -/
theorem eq_inverse_toPMap_top_greenOperator (hker : A.ker = ⊥) :
    A = ((A.greenOperator hA h : H →ₗ[ℂ] H).toPMap ⊤).inverse := by
  refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
  · ext x
    rw [ContinuousLinearMap.mem_domain_inverse_toPMap_top_iff,
      ← range_greenOperator_of_ker_eq_bot hA h hker]
    exact LinearMap.mem_range
  · obtain ⟨w, rfl⟩ := (ContinuousLinearMap.mem_domain_inverse_toPMap_top_iff _).1 hy
    rw [apply_greenOperator_of_ker_eq_bot hA h hker,
      ContinuousLinearMap.inverse_toPMap_top_apply _ (greenOperator_injective hA h hker)]

/-- If `ker A = 0`, a scalar `z` is a resolvent point of `A` exactly when `1 - z G` is invertible
for the Green operator `G`. -/
theorem mem_continuousResolventSet_iff_isUnit_one_sub_smul_greenOperator (hker : A.ker = ⊥)
    (z : ℂ) : z ∈ A.continuousResolventSet ↔ IsUnit (1 - z • A.greenOperator hA h) := by
  rw [← ContinuousLinearMap.mem_continuousResolventSet_inverse_toPMap_top_iff _
    (greenOperator_injective hA h hker), ← eq_inverse_toPMap_top_greenOperator hA h hker]

/-- **The resolvent through the Green operator.** If `ker A = 0` and `1 - z G` is invertible for
the Green operator `G`, then the resolvent of `A` at `z` is `(z - A)⁻¹ = -G (1 - z G)⁻¹`; such a
`z` is a resolvent point by
`LinearPMap.mem_continuousResolventSet_iff_isUnit_one_sub_smul_greenOperator`. -/
theorem resolvent_eq_neg_greenOperator_mul_ringInverse (hker : A.ker = ⊥) {z : ℂ}
    (hz : IsUnit (1 - z • A.greenOperator hA h)) :
    A.resolvent z = -(A.greenOperator hA h * Ring.inverse (1 - z • A.greenOperator hA h)) := by
  have := ContinuousLinearMap.resolvent_inverse_toPMap_top _
    (greenOperator_injective hA h hker) hz
  rw [← eq_inverse_toPMap_top_greenOperator hA h hker] at this
  rw [this]
  conv_rhs => rw [← hz.unit_spec, Ring.inverse_unit]

omit [CompleteSpace H] in
/-- The eigenvalues of an operator with nonnegative quadratic form are nonnegative: if
`0 ≤ re ⟪A u, u⟫` on the domain, then `A u = λ u` with `u ≠ 0` forces `0 ≤ λ`. -/
theorem nonneg_of_apply_eq_smul (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
    {u : A.domain} (hu0 : (u : H) ≠ 0) {lam : ℝ} (hu : A u = (lam : ℂ) • (u : H)) : 0 ≤ lam := by
  have hnorm : 0 < ‖(u : H)‖ ^ 2 := by positivity
  have hre : RCLike.re ⟪A u, (u : H)⟫_ℂ = lam * ‖(u : H)‖ ^ 2 := by
    rw [hu, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    exact Complex.re_ofReal_mul lam _ |>.trans (by norm_cast)
  exact nonneg_of_mul_nonneg_left (hre ▸ hpos u) hnorm

omit [CompleteSpace H] in
/-- The eigenvalues of a strictly positive operator are positive: if `0 ≤ re ⟪A u, u⟫` on the
domain and `ker A = 0`, then `A u = λ u` with `u ≠ 0` forces `0 < λ`. -/
theorem pos_of_apply_eq_smul (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ)
    (hker : A.ker = ⊥) {u : A.domain} (hu0 : (u : H) ≠ 0) {lam : ℝ}
    (hu : A u = (lam : ℂ) • (u : H)) : 0 < lam := by
  refine lt_of_le_of_ne (nonneg_of_apply_eq_smul hpos hu0 hu) fun hlam ↦ hu0 ?_
  have hmem : (u : H) ∈ A.ker := coe_mem_ker_iff.2 (by rw [hu, ← hlam, Complex.ofReal_zero,
    zero_smul])
  rwa [hker, Submodule.mem_bot] at hmem

/-- **Green operators along an intertwining map.** Let `T` be a self-adjoint operator on a Hilbert
space `E` over `𝕜`, and `J : E → H` a continuous additive map sending the domain of `T` into that of
`A`, with `A (J v) = J (T v)`. If `w ∈ D(T)` is orthogonal to `ker T` and solves `T w = f` up to an
element of `ker T`, then `G_A (J f) = J w`. Since `T w ⊥ ker T`, the condition on `w` says that
`T w = f - Π f`, where `Π` is the orthogonal projection onto `ker T`. -/
theorem greenOperator_map_of_intertwines {𝕜 E 𝓕 : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [FunLike 𝓕 E H] [AddMonoidHomClass 𝓕 E H]
    [ContinuousMapClass 𝓕 E H] {T : E →ₗ.[𝕜] E} (hT : IsSelfAdjoint T) {J : 𝓕}
    (hJ : ∀ v : T.domain, ∃ h : J v ∈ A.domain, A ⟨J v, h⟩ = J (T v)) {f : E} (w : T.domain)
    (hw : (w : E) ∈ T.kerᗮ) (hf : f - T w ∈ T.ker) :
    A.greenOperator hA h (J f) = J w := by
  have := h.hasOrthogonalProjection_ker
  obtain ⟨hwd, hAw⟩ := hJ w
  refine greenOperator_eq_of_apply_eq hA h (u := ⟨J w, hwd⟩)
    (hT.map_mem_orthogonal_ker_of_intertwines hA.isFormalAdjoint (map_continuous J) hJ hw) ?_
  -- The projection of `J f` onto `ker A` is `J (f - T w)`, since `T w` is orthogonal to `ker T`.
  rw [hT.starProjection_ker_map_eq_of_intertwines hA.isFormalAdjoint hJ hf
    (by rw [sub_sub_cancel]; exact hT.isFormalAdjoint.apply_mem_orthogonal_ker w), hAw,
    _root_.map_sub, sub_sub_cancel]

variable {hA h} in
/-- **Intertwiners of Green operators.** A bounded operator `X : H → K` intertwining two
self-adjoint operators `A` and `B` with compact resolvent also intertwines their Green operators,
`X G_A = G_B X`. Neither operator needs to be injective. -/
theorem Intertwines.comp_greenOperator {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {B : K →ₗ.[ℂ] K} {hB : IsSelfAdjoint B}
    {h' : B.HasCompactResolvent} {X : H →L[ℂ] K} (hX : A.Intertwines B X) :
    X ∘L A.greenOperator hA h = B.greenOperator hB h' ∘L X := by
  have := h.hasOrthogonalProjection_ker
  ext f
  -- The error in solving `A w = f` with `w = G_A f` is the projection onto the kernel.
  refine (B.greenOperator_map_of_intertwines hB h' hA (J := X)
    (fun v ↦ ⟨hX.mem_domain v, (hX.apply_eq v).symm⟩)
    (f := f) ⟨_, A.greenOperator_mem_domain hA h f⟩
    (A.greenOperator_mem_orthogonal_ker hA h f) ?_).symm
  rw [apply_greenOperator, sub_sub_cancel]
  exact A.ker.starProjection_apply_mem f

/-- A bounded operator preserving the domain of a self-adjoint operator `A` with compact
resolvent and commuting with `A` there commutes with its Green operator. -/
theorem commute_greenOperator {U : H →L[ℂ] H} (hUdom : ∀ u ∈ A.domain, U u ∈ A.domain)
    (hUA : ∀ u : A.domain, A ⟨U u, hUdom u u.property⟩ = U (A u)) :
    Commute (A.greenOperator hA h) U :=
  (Intertwines.comp_greenOperator ⟨fun u ↦ hUdom u u.property, fun u ↦ (hUA u).symm⟩).symm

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
  -- Apply the variational inequality of `B` at `z` and `w = c⁻¹ u`, which minimizes
  -- `re ⟪B w, w⟫ - 2 re ⟪f, w⟫` for the larger form `c A`. Everything is expressed through
  -- `X = re ⟪f, G_A f⟫` and `re ⟪f, G_B f⟫`.
  set X := RCLike.re ⟪f, A.greenOperator hA h f⟫_ℂ
  set w : B.domain := Submodule.inclusion hdom ((c⁻¹ : ℂ) • u)
  have hw : (w : H) = ((c⁻¹ : ℝ) : ℂ) • A.greenOperator hA h f := by
    simp [w, u, Complex.ofReal_inv]
  have hre (x : ℂ) : RCLike.re (((c⁻¹ : ℝ) : ℂ) * x) = c⁻¹ * RCLike.re x :=
    Complex.re_ofReal_mul _ _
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
  have hpos := hB.isFormalAdjoint.two_mul_re_inner_sub_le (t := 0) (by simpa using hBpos) z w
  simp only [RCLike.ofReal_zero, zero_smul, sub_zero, hz, hfw] at hpos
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
