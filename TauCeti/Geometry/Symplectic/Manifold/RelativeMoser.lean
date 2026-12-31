/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Related
import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.PartialDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.Diffeomorph.Extend.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# The relative Moser theorem

Let `σ₀`, `σ₁` be closed two-forms on a boundaryless Hausdorff second-countable manifold `M` which
agree, as bilinear forms on the full tangent spaces of `M`, at every point of a compact embedded
submanifold `f : Q → M`, with `σ₀` nondegenerate along `f(Q)`. The **relative Moser theorem**
(`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq`) gives a
diffeomorphism `Φ` of `M` which fixes every point of `f(Q)`, moves only the points of a compact
set, and pulls `σ₁` back to `σ₀` on a neighbourhood of `f(Q)`. Between neighbourhoods, the
theorem needs no compactness of `Q`: there are open neighbourhoods `U₀` and `U₁` of `f(Q)` and a
diffeomorphism `U₀ → U₁` which fixes `f(Q)` pointwise and carries `σ₀` on `U₀` to `σ₁` on `U₁`
(`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_of_eq_along`). Both diffeomorphisms fix `f(Q)` to
first order: their differential at every point of `f(Q)` is the identity of the full ambient
tangent space. This first-order statement needs the agreement of the full ambient forms along
`f(Q)`; agreement of their pullbacks to `Q` is a weaker condition.

Agreement of the pullbacks still suffices for the rest, provided the affine path
`σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, is nondegenerate at every point of `f(Q)`
(`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq_of_mpullback_eq`,
and for a possibly noncompact submanifold, as a partial diffeomorphism of `M`,
`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_embedding_mpullback_eq_of_mpullback_eq`).
The resulting diffeomorphism fixes `f(Q)` pointwise and has identity differential exactly at the
points where the two forms agree on the full ambient tangent space. Along a coisotropic
submanifold, for instance, two symplectic forms with the same pullback need not agree on the
ambient tangent space, while their path can still be nondegenerate there.

The proof is Moser's argument relative to a compact set
(`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub`).
Suppose `σ₁ - σ₀ = dβ` for a smooth one-form `β` which vanishes on a compact set `K`, and the path
`σ_s = σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, is nondegenerate along `K`. Since nondegeneracy is an open
condition and `[0, 1] × K` is compact, the path stays nondegenerate on a neighbourhood `N` of `K`.
Reparametrize the path by the smooth step function `c = Real.smoothTransition`, which is `0` for
`t ≤ 0` and `1` for `t ≥ 1`, and cut the Moser field off by a smooth function `ρ` which equals `1`
near `K` and has compact support in `N`:

`X_t = ρ (σ_{c(t)}♭)⁻¹ (-c'(t) β)`.

This time-dependent field is smooth and compactly supported, so its flow `φ_{0,t}` is defined for
all times; it vanishes on `K`, which the flow therefore fixes. Where `ρ = 1`, Cartan's formula gives
Moser's equation `∂_t σ_{c(t)} + L_{X_t} σ_{c(t)} = c'(t) dβ - c'(t) dβ = 0`. Trajectories starting
near `K` stay in this region up to time `1`, and along them the pullbacks `φ_{0,t}^* σ_{c(t)}` are
constant (`TauCeti.mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_of_forall_mem_uIcc`).
So `Φ = φ_{0,1}` pulls `σ₁` back to `σ₀` near `K`.

If moreover `β` has zero first jet at a point `x` of `K`, so has every `X_t`: in the chart at `x`,
`ι_{X_t} σ_{c(t)} = -ρ c'(t) β` expresses the coordinate field as the image of the coordinate
expression of `β` under the inverse flat map of the slice, which stays bounded near `x`. At a
common rest point of a field with zero first jet the linearized flow is constant
(`TauCeti.mfderiv_timeDependentFlowOf_eq_id_of_forall_eq_zero`), so the differential of `Φ` at `x`
is the identity.

The construction is natural. With the cut-off `ρ` given rather than chosen
(`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_eventually_mpullback_eq_of_cutoff`), it only needs
`dβ = σ₁ - σ₀` on the support of `ρ`, and `Φ` commutes with every diffeomorphism `g` which
preserves `σ₀`, `σ₁`, `β` and `ρ`: such a `g` carries the Moser field to itself, so it commutes with
its flow (`MDifferentiable.apply_timeDependentFlowOf`). This is the input of the equivariant
relative Moser theorem, in `TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Equivariant`.

No cut-off is needed at all if one only asks for a partial diffeomorphism. When `dβ = σ₁ - σ₀`
and the path `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, is nondegenerate on all of `M`, the uncut Moser
field is smooth, and its time-one map, defined on the open set of points whose trajectory exists up
to time one, is a partial diffeomorphism `Φ`
(`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_mextDeriv_eq_sub`). Its
source and target contain every zero of `β`, which `Φ` fixes, since the Moser field vanishes there
and those trajectories are stationary, and Moser's equation holds along every trajectory, so `Φ`
pulls `σ₁` back to `σ₀` on its whole source. Uniqueness of solutions makes `Φ` natural: a
diffeomorphism `g` preserving `σ₀`, `σ₁` and `β` carries the Moser field to itself, so it maps the
source of `Φ` into itself and commutes with `Φ` there
(`MDifferentiable.mem_timeDependentFlowDomain`, `MDifferentiable.apply_timeDependentFlowOf`).
Neither `M` nor the zero set of `β` need be compact.

The nondegeneracy of the path only serves to construct the field. For closed forms, possibly
degenerate, and any smooth field `X_t` with `ι_{X_t} σ_{c(t)} = -c'(t) β`, the time-one map `Φ` of
the flow of `X` pulls `σ₁` back to `σ₀` on its source, fixes the common zeros of the fields `X_t`,
and commutes with the diffeomorphisms carrying every `X_t` to itself
(`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_eq_timeDependentFlowOf_of_interior_eq`). When the
forms are degenerate, `β` does not determine `X_t`, so `Φ` need not fix the zeros of `β` or commute
with the diffeomorphisms preserving `σ₀`, `σ₁` and `β`. The case of forms with prescribed null
directions is in `TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Presymplectic`.

Run on an open subset `W` of `M` where `dβ = σ₁ - σ₀` and the path is nondegenerate, and read
in `M`
(`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_opens`),
this gives a germ of diffeomorphisms along the zero set `K` of `β`, fixing `K` and pulling `σ₁`
back to `σ₀`, which commutes with every symmetry of the data. This is Moser's argument along an
orbit `K` of a proper group action, which may be noncompact, on an invariant neighbourhood of `K`
where an invariant primitive is given and the path stays nondegenerate.

For the submanifold version, the relative Poincaré lemma
(`TauCeti.SmoothEmbedding.exists_isSmoothForm_relative_primitive`) writes `σ₁ - σ₀`, whose
pullback along `f` vanishes, as `dβ` on a tubular neighbourhood `W` of `f(Q)`, with `β` vanishing
along `f(Q)`. At the points where `σ₁ - σ₀` itself vanishes as a full ambient tensor, `β` has zero
first jet (`TauCeti.SmoothTwoForm.exists_relative_primitive_sub_of_mpullback_eq`, shared with the
equivariant version). For compact `Q`, Moser's argument on the open submanifold `W` gives a
compactly supported diffeomorphism of `W`, which extends by the identity to `M`. For arbitrary `Q`,
the path is nondegenerate on an open neighbourhood of `f(Q)`, since it is near each point of
`f(Q)` by compactness of `[0, 1]` (`TauCeti.SmoothTwoForm.exists_isOpen_forall_nondegenerate`);
choosing `W` inside it, the uncut Moser flow on `W` gives the partial diffeomorphism.

## Main results

* `TauCeti.SmoothTwoForm.exists_isOpen_forall_nondegenerate`: a path of two-forms nondegenerate
  along a set stays nondegenerate on a neighbourhood of it.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_fix_eventually_mpullback_eq_of_cutoff`: Moser's theorem
  with a given primitive and cut-off, commuting with the diffeomorphisms preserving these data.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub`:
  Moser's theorem relative to a compact set along which a given primitive of `σ₁ - σ₀` vanishes,
  with identity differential wherever the primitive has zero first jet.
* `TauCeti.SmoothTwoForm.contMDiff_flat_add_smoothTransition_smul_sub`: the flat maps of the
  reparametrized path `σ₀ + c(t) (σ₁ - σ₀)` depend smoothly on `t` and on the point.
* `TauCeti.SmoothTwoForm.contMDiff_neg_deriv_smoothTransition_smul_degreeOneEquiv`: the
  right-hand side `-c'(t) β` of Moser's equation depends smoothly on `t` and on the point.
* `TauCeti.SmoothTwoForm.flat_add_smul_sub_apply_mfderiv_of_mpullback_eq`: a map preserving `σ₀`
  and `σ₁` preserves every form of the path between them.
* `TauCeti.SmoothTwoForm.exists_partialDiffeomorph_eq_timeDependentFlowOf_of_interior_eq`: Moser's
  argument for a given solution `X` of Moser's equation, with no nondegeneracy assumption.
* `TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_mextDeriv_eq_sub`: Moser's
  theorem on the domain of the uncut Moser flow, with no compactness, natural with respect to the
  diffeomorphisms preserving the data.
* `TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_opens`: the
  same theorem on an open subset, read in the ambient manifold.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq_of_mpullback_eq`:
  the relative Moser theorem for closed two-forms with equal pullbacks to a compact embedded
  submanifold, joined by a path nondegenerate along it.
* `TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_embedding_mpullback_eq_of_mpullback_eq`:
  the same theorem along an embedded submanifold, compact or not, as a partial diffeomorphism.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq`: the relative
  Moser theorem for closed two-forms agreeing along a compact embedded submanifold, with identity
  differential along it.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_opens_of_eq_along`: the relative Moser theorem as a
  diffeomorphism between open neighbourhoods of an embedded submanifold, compact or not.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294.
* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in Mathematics
  6 (1971), 329–346.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 7.4 (the relative Moser theorem) and Proposition 6.8.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 3.2.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### The Moser family and the cut-off Moser field -/

/-- The smooth path `σ₀ + c(t) (σ₁ - σ₀)` of two-forms, as a form on `ℝ × M`, where `c` is the
smooth step function `Real.smoothTransition`. -/
private def moserFamily (σ₀ σ₁ : SmoothTwoForm I M) :
    SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2 :=
  SmoothForm.lineMapFamily σ₀ σ₁ (Real.smoothTransition.contDiff (n := ⊤))

/-- The slices of the Moser family, as rough forms. -/
private theorem mpullback_prodMk_moserFamily_coe (σ₀ σ₁ : SmoothTwoForm I M) (t : ℝ) :
    mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) (moserFamily σ₀ σ₁).val =
      (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).val :=
  (SmoothForm.coe_mpullback _ _ _).symm.trans
    (congrArg Subtype.val (SmoothForm.mpullback_prodMk_lineMapFamily σ₀ σ₁ _ t))

/-- The time-`0` slice of the Moser family is `σ₀`. -/
private theorem mpullback_prodMk_zero_moserFamily_coe (σ₀ σ₁ : SmoothTwoForm I M) :
    mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk 0) (moserFamily σ₀ σ₁).val = σ₀.val := by
  rw [mpullback_prodMk_moserFamily_coe, Real.smoothTransition.zero, zero_smul, add_zero]

/-- The time-`1` slice of the Moser family is `σ₁`. -/
private theorem mpullback_prodMk_one_moserFamily_coe (σ₀ σ₁ : SmoothTwoForm I M) :
    mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk 1) (moserFamily σ₀ σ₁).val = σ₁.val := by
  rw [mpullback_prodMk_moserFamily_coe, Real.smoothTransition.one, one_smul, add_sub_cancel]

/-- Where `σ₁` agrees with `σ₀`, every point of the path `σ₀ + s (σ₁ - σ₀)` has the bilinear form of
`σ₀`. -/
theorem bilinFormAt_add_smul_sub_of_eq {σ₀ σ₁ : SmoothTwoForm I M} {x : M}
    (h : σ₁.val x = σ₀.val x) (s : ℝ) :
    (σ₀ + s • (σ₁ - σ₀)).bilinFormAt x = σ₀.bilinFormAt x := by
  have h : (σ₁ - σ₀).val x = 0 := by rw [AddSubgroupClass.coe_sub, Pi.sub_apply, h, sub_self]
  rw [SmoothForm.bilinFormAt_add, SmoothForm.bilinFormAt_smul,
    (SmoothForm.bilinFormAt_eq_zero_iff _ _).2 h, smul_zero, add_zero]

/-- The Moser vector field of the path `σ₀ + c(t) (σ₁ - σ₀)` and the primitive `β`, cut off by
`ρ`: `X_t = ρ (σ_t♭)⁻¹ (-c'(t) β)`. -/
private def moserField (σ₀ σ₁ : SmoothTwoForm I M) (β : SmoothForm I M ℝ 1) (ρ : M → ℝ)
    (t : ℝ) (x : M) : TangentSpace I x :=
  ρ x • ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).inverse
    (-deriv Real.smoothTransition t • SmoothForm.degreeOneEquiv β x)

/-- The Moser field vanishes where the primitive does. -/
private theorem moserField_eq_zero {σ₀ σ₁ : SmoothTwoForm I M} {β : SmoothForm I M ℝ 1}
    (ρ : M → ℝ) {x : M} (hx : β.val x = 0) (t : ℝ) : moserField σ₀ σ₁ β ρ t x = 0 := by
  have h : SmoothForm.degreeOneEquiv β x = 0 := ContinuousLinearMap.ext fun v ↦ by
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, hx, FunLike.coe_zero,
      Pi.zero_apply, zero_apply]
  simp [moserField, h]

/-- Where the slice is nondegenerate, the Moser field satisfies `ι_{X_t} σ_t = -ρ c'(t) β`. -/
private theorem interior_moserField {σ₀ σ₁ : SmoothTwoForm I M} (β : SmoothForm I M ℝ 1)
    (ρ : M → ℝ) {t : ℝ} {x : M}
    (hx : ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible) :
    RoughForm.interior (moserField σ₀ σ₁ β ρ t) (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).val x =
      (ρ x * -deriv Real.smoothTransition t) • β.val x := by
  rw [interior_apply_eq_ofSubsingleton_flat, moserField, map_smul, hx.self_apply_inverse]
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  simp [mul_assoc]

/-- When the slices are nondegenerate on the support of `ρ`, the Moser field satisfies
`ι_{X_t} σ_t = -ρ c'(t) β` everywhere: off the support of `ρ` both sides vanish. -/
private theorem interior_moserField_eq {σ₀ σ₁ : SmoothTwoForm I M} (β : SmoothForm I M ℝ 1)
    {ρ : M → ℝ}
    (hinv : ∀ t, ∀ x ∈ tsupport ρ,
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible) (t : ℝ) :
    RoughForm.interior (moserField σ₀ σ₁ β ρ t) (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).val =
      fun y ↦ (ρ y * -deriv Real.smoothTransition t) • β.val y := by
  funext y
  by_cases hy : y ∈ tsupport ρ
  · exact interior_moserField β ρ (hinv t y hy)
  · have hρy : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hX : moserField σ₀ σ₁ β ρ t y = 0 := by simp only [moserField, hρy, zero_smul]
    rw [interior_apply_eq_ofSubsingleton_flat, hX, map_zero, hρy, zero_mul, zero_smul]
    ext v
    simp

/-- A map `g` preserving `σ₀` and `σ₁` preserves every form `σ = σ₀ + s (σ₁ - σ₀)` of the path
between them: `σ♭_(g x) (dg v) (dg w) = σ♭_x v w`. -/
theorem flat_add_smul_sub_apply_mfderiv_of_mpullback_eq {σ₀ σ₁ : SmoothTwoForm I M} {g : M → M}
    (hg₀ : mpullback I I g σ₀.val = σ₀.val) (hg₁ : mpullback I I g σ₁.val = σ₁.val) (s : ℝ)
    (x : M) (v w : TangentSpace I x) :
    (σ₀ + s • (σ₁ - σ₀)).flat (g x) (mfderiv I I g x v) (mfderiv I I g x w) =
      (σ₀ + s • (σ₁ - σ₀)).flat x v w := by
  have hgσ : mpullback I I g (σ₀ + s • (σ₁ - σ₀)).val = (σ₀ + s • (σ₁ - σ₀)).val := by
    simp only [AddSubgroupClass.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      map_add, mpullback_smul, map_sub, hg₀, hg₁]
  rw [flat_apply, flat_apply, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
    ← mpullback_apply_pair, hgσ]

/-- **The Moser field is natural.** A diffeomorphism which preserves `σ₀`, `σ₁`, the primitive
`β` and the cut-off `ρ` carries the Moser field to itself: `dg (X_t x) = X_t (g x)`. -/
private theorem mfderiv_moserField {σ₀ σ₁ : SmoothTwoForm I M} {β : SmoothForm I M ℝ 1}
    {ρ : M → ℝ}
    (hinv : ∀ t, ∀ x ∈ tsupport ρ,
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible)
    (g : M ≃ₘ⟮I, I⟯ M) (hg₀ : mpullback I I g σ₀.val = σ₀.val)
    (hg₁ : mpullback I I g σ₁.val = σ₁.val) (hgβ : mpullback I I g β.val = β.val)
    (hgρ : ∀ x, ρ (g x) = ρ x) (t : ℝ) (x : M) :
    mfderiv I I g x (moserField σ₀ σ₁ β ρ t x) = moserField σ₀ σ₁ β ρ t (g x) := by
  set σ := σ₀ + Real.smoothTransition t • (σ₁ - σ₀)
  by_cases hx : ρ x = 0
  · simp [moserField, hx, hgρ]
  have hA := hinv t x (subset_tsupport _ hx)
  have hB := hinv t (g x) (subset_tsupport _ (by rwa [Function.mem_support, hgρ]))
  have hL : (mfderiv I I g x).IsInvertible := g.isInvertible_mfderiv (by simp)
  -- `g` preserves the slice `σ`, so `σ_(g x) (dg v, dg w) = σ_x (v, w)`.
  have key := flat_add_smul_sub_apply_mfderiv_of_mpullback_eq hg₀ hg₁ (Real.smoothTransition t) x
  -- Both sides solve `σ♭_(g x) v = β_(g x)`, tested on the vectors `dg w`.
  have hv : mfderiv I I g x ((σ.flat x).inverse (SmoothForm.degreeOneEquiv β x)) =
      (σ.flat (g x)).inverse (SmoothForm.degreeOneEquiv β (g x)) := by
    refine (hB.inverse_apply_self _).symm.trans (congrArg _ (ContinuousLinearMap.ext fun w' ↦ ?_))
    obtain ⟨w, rfl⟩ := hL.surjective w'
    rw [key, hA.self_apply_inverse, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_apply_apply_vec, ← mpullback_apply_one, hgβ]
  simp only [moserField, hgρ, map_smul]
  rw [hv]

/-- In the chart at `x`, the identity `ι_{X_t} σ_t = -ρ c'(t) β` of the Moser field gives the norm
of the flat map of the coordinate expression `σ'_t` applied to the coordinate expression `X'_t`:
`‖σ'_t♭(z) (X'_t(z))‖ = ‖ρ c'(t)‖ ‖β'(z)‖` at every point `z` of the chart target. -/
private theorem norm_flatL_inChartAt_mpullbackWithin_moserField [IsManifold I 1 M]
    {σ₀ σ₁ : SmoothTwoForm I M} (β : SmoothForm I M ℝ 1) {ρ : M → ℝ}
    (hinv : ∀ t, ∀ x ∈ tsupport ρ,
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible)
    {x : M} {z : E} (hz : z ∈ (extChartAt I x).target) (t : ℝ) :
    ‖ContinuousAlternatingMap.flatL ℝ E ℝ
        (RoughForm.inChartAt (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).val x z)
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (moserField σ₀ σ₁ β ρ t) (range I) z : E)‖ =
      ‖ρ ((extChartAt I x).symm z) * -deriv Real.smoothTransition t‖ *
        ‖RoughForm.inChartAt β.val x z‖ := by
  have h := RoughForm.inChartAt_interior (moserField σ₀ σ₁ β ρ t)
    (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).val hz
  rw [interior_moserField_eq β hinv t, RoughForm.inChartAt_fun_smul] at h
  refine (ContinuousAlternatingMap.norm_ofSubsingleton (ι := Fin 1) 0 _).symm.trans ?_
  exact (congrArg norm (ContinuousAlternatingMap.ofSubsingleton_flatL_apply _ _)).trans
    ((congrArg norm h.symm).trans (norm_smul _ _))

/-- The flat maps of the slices `σ₀ + c(t) (σ₁ - σ₀)` of the Moser family form a smooth section
along the projection `ℝ × M → M`, where `c` is the smooth step function `Real.smoothTransition`. -/
theorem contMDiff_flat_add_smoothTransition_smul_sub (σ₀ σ₁ : SmoothTwoForm I M) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((σ₀ + Real.smoothTransition p.1 • (σ₁ - σ₀)).flat p.2)) := by
  intro p
  have hσ := SmoothForm.contMDiff_mpullback_prodMk (moserFamily σ₀ σ₁) p
  simp only [moserFamily, SmoothForm.mpullback_prodMk_lineMapFamily] at hσ
  simpa only [← flat_def] using contMDiffAt_sectionAlong_flatL (b := Prod.snd) hσ

/-- The right-hand side `(t, x) ↦ -c'(t) β_x` of Moser's equation is a smooth section along the
projection `ℝ × M → M`, where `c` is the smooth step function `Real.smoothTransition`. -/
theorem contMDiff_neg_deriv_smoothTransition_smul_degreeOneEquiv (β : SmoothForm I M ℝ 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) p.2
        (-deriv Real.smoothTransition p.1 • SmoothForm.degreeOneEquiv β p.2)) := by
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.1 (Real.smoothTransition.contDiff (n := ⊤))).2
  exact fun p ↦ (hd.neg.contMDiff.comp contMDiff_fst).contMDiffAt.smul_totalSpace
    (SmoothForm.contMDiffAt_sectionAlong_degreeOneEquiv_iff (α := fun _ ↦ β).2
      ((β.contMDiff.comp contMDiff_snd).contMDiffAt))

variable [FiniteDimensional ℝ E]

/-- The Moser field `(t, x) ↦ X_t(x)` is jointly smooth when the slices are nondegenerate on the
support of `ρ`: near that support it is built from smooth sections by fibrewise inversion and
evaluation, and away from it it vanishes. -/
private theorem contMDiff_moserField {σ₀ σ₁ : SmoothTwoForm I M} (β : SmoothForm I M ℝ 1)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hinv : ∀ t, ∀ x ∈ tsupport ρ,
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, moserField σ₀ σ₁ β ρ p.1 p.2⟩ : TangentBundle I M)) := by
  rintro ⟨t₀, x₀⟩
  by_cases hx₀ : x₀ ∈ tsupport ρ
  · have h := (ContMDiffAt.clm_bundle_inverse (x := (t₀, x₀)) (b := Prod.snd)
      (ϕ := fun p : ℝ × M ↦ (σ₀ + Real.smoothTransition p.1 • (σ₁ - σ₀)).flat p.2)
      (contMDiff_flat_add_smoothTransition_smul_sub σ₀ σ₁ _)
      (hinv t₀ x₀ hx₀)).clm_bundle_apply
        (contMDiff_neg_deriv_smoothTransition_smul_degreeOneEquiv β _)
    exact (hρ.comp contMDiff_snd).contMDiffAt.smul_totalSpace h
  · -- Away from the support of `ρ` the field vanishes identically.
    refine ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd).contMDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (t₀, x₀)).eventually
      (notMem_tsupport_iff_eventuallyEq.1 hx₀)] with p hp
    simp only [moserField, hp, Pi.zero_apply, zero_smul]
    -- The zero section at `p.2` is the pair `⟨p.2, 0⟩` by definition.
    rfl

/-- If the path `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, is nondegenerate along a compact set `K`, it is
nondegenerate on a whole open neighbourhood of `K`, and so are all the slices of the Moser family
there. -/
private theorem exists_isOpen_isInvertible_flat {σ₀ σ₁ : SmoothTwoForm I M} {K : Set M}
    (hK : IsCompact K)
    (hnd : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ ∀ t, ∀ x ∈ N,
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible := by
  set O := {p : ℝ × M | ((σ₀ + Real.smoothTransition p.1 • (σ₁ - σ₀)).flat p.2).IsInvertible}
  -- The bundles and the base map are given explicitly: unification would otherwise read the
  -- section along the identity of `M`.
  have hO : IsOpen O := Continuous.isOpen_setOf_clm_bundle_isInvertible (𝕜 := ℝ) (F₁ := E)
    (F₂ := E →L[ℝ] ℝ) (E₁ := TangentSpace I) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    (b := Prod.snd) (ϕ := fun p : ℝ × M ↦ (σ₀ + Real.smoothTransition p.1 • (σ₁ - σ₀)).flat p.2)
    (contMDiff_flat_add_smoothTransition_smul_sub σ₀ σ₁).continuous
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ O := fun p hp ↦ isInvertible_flat_iff.2
    (hnd p.2 hp.2 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  obtain ⟨u, N, -, hN, hu, hKN, huN⟩ := generalized_tube_lemma isCompact_Icc hK hO hsub
  -- The step function takes the same value at `t` and at its projection to `[0, 1]`.
  refine ⟨N, hN, hKN, fun t x hx ↦ ?_⟩
  have h := huN (mk_mem_prod (hu (projIcc (0 : ℝ) 1 zero_le_one t).property) hx)
  simpa only [O, mem_ofPred_eq, Real.smoothTransition.projIcc] using h

/-- If the path `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, is nondegenerate along a set `K`, compact or
not, it stays nondegenerate on an open neighbourhood of `K`. -/
theorem exists_isOpen_forall_nondegenerate {σ₀ σ₁ : SmoothTwoForm I M} {K : Set M}
    (hnd : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧
      ∀ x ∈ N, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate := by
  have h (x : M) (hx : x ∈ K) : ∃ N, IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt y).Nondegenerate := by
    obtain ⟨N, hN, hxN, hinvN⟩ := exists_isOpen_isInvertible_flat isCompact_singleton
      fun y hy ↦ by rw [mem_singleton_iff.1 hy]; exact hnd x hx
    refine ⟨N, hN, hxN (mem_singleton x), fun y hy s hs ↦ ?_⟩
    obtain ⟨t, -, rfl⟩ := Real.smoothTransition.surjOn_Icc hs
    exact isInvertible_flat_iff.1 (hinvN t y hy)
  choose! N hN hxN hndN using h
  refine ⟨⋃ x ∈ K, N x, isOpen_biUnion hN, fun x hx ↦ mem_biUnion hx (hxN x hx), ?_⟩
  simp only [mem_iUnion]
  rintro y ⟨x, hx, hy⟩
  exact hndN x hx y hy

/-! ### Moser's equation and the relative Moser theorems -/

variable [I.Boundaryless]

/-- **The Moser field inherits a zero first jet from the primitive.** If `β` vanishes at `x`,
its coordinate expression in the chart at `x` has zero derivative there, and the slice `σ_t` is
nondegenerate at `x`, then the coordinate expression of the Moser field `X_t` in the chart at `x`
also has zero derivative at the chart point of `x`.

Write `σ'_t`, `X'_t` and `β'` for the coordinate expressions in the chart at `x`. There
`ι_{X_t} σ_t = -ρ c'(t) β` reads `σ'_t♭(z) (X'_t(z)) = -ρ c'(t) β'(z)`, and the inverse of
`σ'_t♭(z)` stays bounded near the chart point `z₀` of `x`, so `X'_t = O(β') = o(z - z₀)`. -/
private theorem hasFDerivAt_mpullbackWithin_moserField
    {σ₀ σ₁ : SmoothTwoForm I M} {β : SmoothForm I M ℝ 1} {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hinv : ∀ t, ∀ x ∈ tsupport ρ,
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible)
    {x : M} (hx : x ∈ tsupport ρ) (hβx : β.val x = 0)
    (hβ : HasFDerivAt (RoughForm.inChartAt β.val x) (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)
      (extChartAt I x x)) (t : ℝ) :
    HasFDerivAt (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
      (moserField σ₀ σ₁ β ρ t) (range I)) (0 : E →L[ℝ] E) (extChartAt I x x) := by
  set z₀ := extChartAt I x x
  set σt := σ₀ + Real.smoothTransition t • (σ₁ - σ₀)
  set V : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
    (moserField σ₀ σ₁ β ρ t) (range I)
  -- The flat maps of the coordinate expression of the slice, and the coefficient `-ρ c'(t)`.
  set F : E → E →L[ℝ] E →L[ℝ] ℝ := fun z ↦ ContinuousAlternatingMap.flatL ℝ E ℝ
    (RoughForm.inChartAt σt.val x z)
  set κ : E → ℝ := fun z ↦ ρ ((extChartAt I x).symm z) * -deriv Real.smoothTransition t
  have hFc : ContinuousAt F z₀ := by
    have h := (σt.isSmoothForm.contDiffWithinAt_inChartAt_self x).continuousWithinAt
    rw [I.range_eq_univ, continuousWithinAt_univ] at h
    exact (ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.continuousAt.comp h
  have hF₀ : (F z₀).IsInvertible := by
    simp only [F, z₀, RoughForm.inChartAt_extChartAt_self, ← flat_def]
    exact hinv t x hx
  have hκc : ContinuousAt κ z₀ :=
    ((hρ.continuous.continuousAt).comp (continuousAt_extChartAt_symm x)).mul continuousAt_const
  -- In the chart, `σ'_t♭(z) (X'_t(z)) = -ρ c'(t) β'(z)`.
  have hkey : ∀ᶠ z in 𝓝 z₀, ‖F z (V z)‖ = ‖κ z‖ * ‖RoughForm.inChartAt β.val x z‖ :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz ↦
      norm_flatL_inChartAt_mpullbackWithin_moserField β hinv hz t
  -- The inverses of `σ'_t♭(z)` are bounded near `z₀`, so `X'_t = O(β')`.
  set G : E → (E →L[ℝ] ℝ) →L[ℝ] E := fun z ↦ (F z).inverse
  -- Name the operator norm instance: inferring it through the dual space times out.
  let : NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  have hGc : ContinuousAt G z₀ :=
    (hF₀.contDiffAt_map_inverse (n := 0)).continuousAt.comp hFc
  have hbig : V =O[𝓝 z₀] RoughForm.inChartAt β.val x := by
    refine Asymptotics.IsBigO.of_bound ((‖G z₀‖ + 1) * (‖κ z₀‖ + 1)) ?_
    filter_upwards [hFc.eventually hF₀.eventually_nhds, hkey,
      hGc.norm.eventually (gt_mem_nhds (lt_add_one ‖G z₀‖)),
      hκc.norm.eventually (gt_mem_nhds (lt_add_one ‖κ z₀‖))] with z hzF hzk hzG hzκ
    calc ‖V z‖ = ‖G z (F z (V z))‖ := by rw [hzF.inverse_apply_self]
      _ ≤ ‖G z‖ * ‖F z (V z)‖ := (G z).le_opNorm _
      _ = ‖G z‖ * (‖κ z‖ * ‖RoughForm.inChartAt β.val x z‖) := by rw [hzk]
      _ ≤ (‖G z₀‖ + 1) * ((‖κ z₀‖ + 1) * ‖RoughForm.inChartAt β.val x z‖) := by
        gcongr
      _ = _ := by ring
  -- The primitive vanishes to first order at `z₀`, hence so does `X'_t`.
  have hβ₀ : RoughForm.inChartAt β.val x z₀ = 0 := (RoughForm.inChartAt_extChartAt_self _ x).trans
      hβx
  have hV₀ : V z₀ = 0 := by
    have h : moserField σ₀ σ₁ β ρ t ((extChartAt I x).symm z₀) = 0 :=
      moserField_eq_zero ρ (by rw [extChartAt_to_inv]; exact hβx) t
    simp only [V]
    rw [VectorField.mpullbackWithin_apply, h, map_zero]
    -- The zero of the tangent space of the model space is the zero of `E`.
    rfl
  have hβo := hβ.isLittleO
  simp only [hβ₀, sub_zero, zero_apply] at hβo
  exact .of_isLittleO (by simpa only [hV₀, sub_zero, zero_apply] using hbig.trans_isLittleO hβo)

omit [FiniteDimensional ℝ E] in
/-- **Moser's equation.** Let `X` be a time-dependent field with `ι_{X_t} σ_t = -c'(t) β` near `y`,
where `σ_t = σ₀ + c(t) (σ₁ - σ₀)` is the Moser family and `dβ = σ₁ - σ₀` at `y`. Then the rate
`∂_t σ_t + L_{X_t} σ_t` vanishes at `y`: `∂_t σ_t = c'(t) dβ`, while Cartan's formula gives
`L_{X_t} σ_t = d (ι_{X_t} σ_t) = -c'(t) dβ`. -/
private theorem moserRate_eq_zero {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed) {β : SmoothForm I M ℝ 1} {X : ℝ → (x : M) → TangentSpace I x} {t : ℝ} {y : M}
    (hβ : mextDeriv β.val y = (σ₁ - σ₀).val y)
    (hX : MDifferentiableAt I I.tangent (fun z ↦ (⟨z, X t z⟩ : TangentBundle I M)) y)
    (hint : ∀ᶠ z in 𝓝 y, RoughForm.interior (X t)
      (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).val z =
        (-deriv Real.smoothTransition t • β.val) z) :
    (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) (moserFamily σ₀ σ₁).val) +
      mlieDerivForm (X t)
        (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) (moserFamily σ₀ σ₁).val)) y = 0 := by
  -- The slices `σ₀ + c(u) (σ₁ - σ₀)` have velocity `c'(t) (σ₁ - σ₀)`.
  have hvel : mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
      (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) (moserFamily σ₀ σ₁).val) y =
      deriv Real.smoothTransition t • (σ₁ - σ₀).val y := by
    simpa only [moserFamily, SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv, Submodule.coe_smul,
      Pi.smul_apply] using
      congrArg (fun β ↦ β.val y) (SmoothForm.mpullback_prodMk_timeDeriv_lineMapFamily σ₀ σ₁
        (Real.smoothTransition.contDiff (n := ⊤)) t)
  -- The slice at time `t` is closed, since `σ₀` and `σ₁` are.
  have hclosed : (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).IsClosed :=
    h₀.add ((h₁.sub h₀).smul _)
  -- Near `y` the contraction `ι_{X_t} σ_t` is `-c'(t) β`, whose exterior derivative is
  -- `-c'(t) (σ₁ - σ₀)`.
  have hL : mlieDerivForm (X t) (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).val y =
      -deriv Real.smoothTransition t • (σ₁ - σ₀).val y := by
    rw [mlieDerivForm_eq_mextDeriv_interior_apply (SmoothForm.mdifferentiableAt _ y) hX
      (congrFun ((SmoothForm.isClosed_def _).1 hclosed) y), mextDeriv_congr_of_eventuallyEq hint,
      mextDeriv_smul, Pi.smul_apply, hβ]
  rw [Pi.add_apply, hvel, mpullback_prodMk_moserFamily_coe, hL, neg_smul, add_neg_cancel]

/-- **Moser's equation for the cut-off Moser field.** At a point around which `ρ = 1`, the rate
`∂_t σ_t + L_{X_t} σ_t` of the Moser family along the Moser field vanishes. -/
private theorem moserRate_moserField_eq_zero {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed) {β : SmoothForm I M ℝ 1} {ρ : M → ℝ}
    (hβ : ∀ x ∈ tsupport ρ, mextDeriv β.val x = (σ₁ - σ₀).val x)
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hinv : ∀ t, ∀ x ∈ tsupport ρ,
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible)
    (t : ℝ) {y : M} (hy : ∀ᶠ z in 𝓝 y, ρ z = 1) :
    (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) (moserFamily σ₀ σ₁).val) +
      mlieDerivForm (moserField σ₀ σ₁ β ρ t)
        (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) (moserFamily σ₀ σ₁).val)) y = 0 := by
  refine moserRate_eq_zero h₀ h₁ (hβ y (subset_tsupport _ (by simp [hy.self_of_nhds])))
    (((contMDiff_moserField β hρ hinv).comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) ?_
  filter_upwards [hy] with z hz
  rw [interior_moserField_eq β hinv]
  simp only [hz, one_mul, Pi.smul_apply]

variable [T2Space M]

/-- The flow of the Moser field fixes to first order every point of the support of `ρ` at which
`β` vanishes with zero first jet: its differential there is the identity. -/
private theorem mfderiv_timeDependentFlowOf_moserField_eq_id {σ₀ σ₁ : SmoothTwoForm I M}
    {β : SmoothForm I M ℝ 1} {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hinv : ∀ t, ∀ x ∈ tsupport ρ,
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible)
    {x : M} (hx : x ∈ tsupport ρ) (hβx : β.val x = 0)
    (hβ : HasFDerivAt (RoughForm.inChartAt β.val x) (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)
      (extChartAt I x x)) (s t : ℝ) :
    mfderiv I I (timeDependentFlowOf (moserField σ₀ σ₁ β ρ) s t) x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  mfderiv_timeDependentFlowOf_eq_id_of_forall_eq_zero
    ((contMDiff_moserField β hρ hinv).of_le (by simp)) (moserField_eq_zero ρ hβx) fun u _ ↦
      (hasFDerivAt_mpullbackWithin_moserField hρ hinv hx hβx hβ u).fderiv

/-- **Moser's theorem relative to a compact set, with a given primitive and cut-off.** Let `σ₀`,
`σ₁` be closed two-forms on a boundaryless manifold, let `ρ` be a smooth compactly supported
function, equal to `1` near a compact set `K`, and let `β` be a smooth one-form with `dβ = σ₁ - σ₀`
on the support of `ρ`, vanishing along `K`. Suppose the path `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, is
nondegenerate on the support of `ρ`. Then there is a diffeomorphism `Φ` of the manifold which fixes
every point of `K` and every point off the support of `ρ`, and pulls `σ₁` back to `σ₀` on a
neighbourhood of `K`. It fixes to first order every point of `K` at which `β` has zero first jet.

The diffeomorphism is natural: it commutes with every diffeomorphism `g` which preserves `σ₀`,
`σ₁`, `β` and `ρ`. This is how the equivariant relative Moser theorem is obtained, from invariant
primitives and cut-offs. -/
theorem exists_diffeomorph_fix_eventually_mpullback_eq_of_cutoff {σ₀ σ₁ : SmoothTwoForm I M}
    (h₀ : σ₀.IsClosed) (h₁ : σ₁.IsClosed) {β : SmoothForm I M ℝ 1} {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hβ : ∀ x ∈ tsupport ρ, mextDeriv β.val x = (σ₁ - σ₀).val x)
    (hnd : ∀ x ∈ tsupport ρ, ∀ s ∈ Icc (0 : ℝ) 1,
      ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate)
    {K : Set M} (hK : IsCompact K) (hβK : ∀ x ∈ K, β.val x = 0) (hρ1 : ∀ᶠ x in 𝓝ˢ K, ρ x = 1) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, (∀ x ∈ K, Φ x = x) ∧ (∀ x ∉ tsupport ρ, Φ x = x) ∧
      (∀ᶠ x in 𝓝ˢ K, (SmoothForm.mpullback Φ Φ.contMDiff σ₁).val x = σ₀.val x) ∧
      (∀ x ∈ K, HasFDerivAt (RoughForm.inChartAt β.val x) (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)
        (extChartAt I x x) → mfderiv I I Φ x = ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
      ∀ g : M ≃ₘ⟮I, I⟯ M, mpullback I I g σ₀.val = σ₀.val → mpullback I I g σ₁.val = σ₁.val →
        mpullback I I g β.val = β.val → (∀ x, ρ (g x) = ρ x) → ∀ x, Φ (g x) = g (Φ x) := by
  have hinv (t : ℝ) (x : M) (hx : x ∈ tsupport ρ) :
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible :=
    isInvertible_flat_iff.2
      (hnd x hx _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  have hX := contMDiff_moserField β hρ hinv
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hzero (x : M) (hx : ∀ u, moserField σ₀ σ₁ β ρ u x = 0) :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero (fun _ ↦ hX₁.contMDiffAt) hx
  have hXρ (u : ℝ) (y : M) (hy : y ∉ tsupport ρ) : moserField σ₀ σ₁ β ρ u y = 0 := by
    simp [moserField, image_eq_zero_of_notMem_tsupport hy]
  have hc := isCompleteVectorField_timeDependentSuspensionField hX₁ hρc hXρ
  let Φ := timeDependentFlowDiffeomorph hc le_top hX 0 1
  have hΦ : ⇑Φ = timeDependentFlowOf (moserField σ₀ σ₁ β ρ) 0 1 :=
    funext (timeDependentFlowDiffeomorph_apply hc le_top hX 0 1)
  have hKρ : K ⊆ tsupport ρ := fun x hx ↦ subset_tsupport _
    (by simp [(eventually_nhdsSet_iff_forall.1 hρ1 x hx).self_of_nhds])
  refine ⟨Φ, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, fun x hx hjet ↦ hΦ ▸
    mfderiv_timeDependentFlowOf_moserField_eq_id hρ hinv (hKρ hx) (hβK x hx) hjet 0 1,
    fun g hg₀ hg₁ hgβ hgρ x ↦ ?_⟩
  · exact hΦ ▸ hzero x (moserField_eq_zero ρ (hβK x hx)) 0 1
  · exact hΦ ▸ hzero x (fun u ↦ hXρ u x hx) 0 1
  rotate_left
  · -- The flow of a natural field commutes with the symmetry.
    rw [hΦ]
    exact ((g.mdifferentiable (by simp)).apply_timeDependentFlowOf
      (fun _ _ _ ↦ hX₁.contMDiffAt)
      (mfderiv_moserField hinv g hg₀ hg₁ hgβ hgρ)
      ((timeDependentFlowDomain_eq_univ hc).symm ▸ mem_univ _)).symm
  -- The trajectories starting near `K` stay, up to time `1`, where `ρ = 1` near each point.
  set V := {y : M | ∀ᶠ z in 𝓝 y, ρ z = 1}
  have hKV : K ⊆ V := fun x hx ↦ (eventually_nhdsSet_iff_forall.1 hρ1) x hx
  have hφ : Continuous fun p : ℝ × M ↦ timeDependentFlowOf (moserField σ₀ σ₁ β ρ) 0 p.1 p.2 :=
    ((contMDiff_timeDependentFlowOf hc le_top hX).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)).continuous
  have hS : IsOpen {p : ℝ × M | timeDependentFlowOf (moserField σ₀ σ₁ β ρ) 0 p.1 p.2 ∈ V} :=
    isOpen_setOfPred_eventually_nhds.preimage hφ
  obtain ⟨u, W, -, hW, hu, hKW, huW⟩ := generalized_tube_lemma isCompact_Icc hK hS
    fun p hp ↦ by
      rw [mem_ofPred_eq, hzero p.2 (moserField_eq_zero ρ (hβK p.2 hp.2))]
      exact hKV hp.2
  filter_upwards [hW.mem_nhdsSet.2 hKW] with x hx
  -- Along these trajectories Moser's equation holds, so the flow carries `σ₁` back to `σ₀`.
  have h := mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_of_forall_mem_uIcc
    (hX.of_le (by simp)) hc (fun _ _ ↦ ((moserFamily σ₀ σ₁).contMDiff.of_le (by simp)).contMDiffAt)
    fun t ht ↦ moserRate_moserField_eq_zero h₀ h₁ hβ hρ hinv t
      (huW (mk_mem_prod (hu ((uIcc_of_le (zero_le_one' ℝ)).subset ht)) hx))
  rw [mpullback_prodMk_one_moserFamily_coe, mpullback_prodMk_zero_moserFamily_coe] at h
  rw [SmoothForm.coe_mpullback, hΦ]
  exact h

/-- **Moser's theorem relative to a compact set, with a given primitive.** Let `σ₀`, `σ₁` be
two-forms on a boundaryless manifold, with `σ₀` closed and `σ₁ - σ₀ = dβ` for a smooth one-form
`β`. Let `K` be a compact set along which `β` vanishes and along which the path
`σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, stays nondegenerate. Then there is a diffeomorphism `Φ` of the
manifold which fixes every point of `K`, moves only the points of a compact set, and pulls `σ₁`
back to `σ₀` on a neighbourhood of `K`. Moreover `Φ` fixes to first order every point of `K` at
which `β` has zero first jet: where the coordinate expression of `β` in the chart at `x` has zero
derivative at the chart point of `x`, the differential of `Φ` at `x` is the identity. -/
theorem exists_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub
    {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed) {β : SmoothForm I M ℝ 1}
    (hβ : mextDeriv β.val = (σ₁ - σ₀).val)
    {K : Set M} (hK : IsCompact K) (hβK : ∀ x ∈ K, β.val x = 0)
    (hnd : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, (∀ x ∈ K, Φ x = x) ∧ (∃ C, IsCompact C ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ᶠ x in 𝓝ˢ K, (SmoothForm.mpullback Φ Φ.contMDiff σ₁).val x = σ₀.val x) ∧
      ∀ x ∈ K, HasFDerivAt (RoughForm.inChartAt β.val x) (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)
        (extChartAt I x x) → mfderiv I I Φ x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have h₁ := h₀.of_mextDeriv_eq_sub hβ
  -- Cut the Moser field off outside a neighbourhood of `K` on which the path stays nondegenerate.
  obtain ⟨N, hN, hKN, hndN⟩ := exists_isOpen_forall_nondegenerate hnd
  obtain ⟨ρ, hρ, hρ1, hρc, hρN, -⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset I hN hKN
  obtain ⟨Φ, hΦK, hΦρ, hΦ, hΦ1, -⟩ := exists_diffeomorph_fix_eventually_mpullback_eq_of_cutoff
    h₀ h₁ hρ hρc (fun x _ ↦ congrFun hβ x) (fun x hx ↦ hndN x (hρN hx)) hK hβK hρ1
  exact ⟨Φ, hΦK, ⟨tsupport ρ, hρc, hΦρ⟩, hΦ, hΦ1⟩

/-! ### Moser's argument on the domain of the flow -/

/-- **Moser's argument with a given field.** Let `σ₀`, `σ₁` be closed two-forms on a boundaryless
Hausdorff manifold `M`, with `σ₁ - σ₀ = dβ` for a smooth one-form `β`, and let `X` be a smooth
time-dependent vector field with `ι_{X_t} σ_t = -c'(t) β`, where `σ_t = σ₀ + c(t) (σ₁ - σ₀)` and
`c` is the smooth step function `Real.smoothTransition`. Then there is a smooth partial
diffeomorphism `Φ` of `M`, whose underlying map is the time-one map `timeDependentFlowOf X 0 1` of
the flow of `X`, such that

* its source and its target contain every common zero of the fields `X_t`, and `Φ` fixes it;
* `Φ` pulls `σ₁` back to `σ₀` at every point of its source;
* for every diffeomorphism `g` of `M` carrying the fields `X_t` to themselves, the source of `Φ` is
  invariant under `g` and `Φ ∘ g = g ∘ Φ` there.

The forms may be degenerate. If the `σ_t` are nondegenerate, `X` is determined by `β`
(`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_mextDeriv_eq_sub`). -/
theorem exists_partialDiffeomorph_eq_timeDependentFlowOf_of_interior_eq {σ₀ σ₁ : SmoothTwoForm I M}
    (h₀ : σ₀.IsClosed) {β : SmoothForm I M ℝ 1} (hβ : mextDeriv β.val = (σ₁ - σ₀).val)
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hXβ : ∀ t, RoughForm.interior (X t) (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).val =
      -deriv Real.smoothTransition t • β.val) :
    ∃ Φ : PartialDiffeomorph I I M M ∞, ⇑Φ = timeDependentFlowOf X 0 1 ∧
      (∀ x, (∀ t, X t x = 0) → x ∈ Φ.source ∧ x ∈ Φ.target ∧ Φ x = x) ∧
      (∀ x ∈ Φ.source, mpullback I I Φ σ₁.val x = σ₀.val x) ∧
      ∀ g : M ≃ₘ⟮I, I⟯ M, (∀ t x, mfderiv I I g x (X t x) = X t (g x)) →
        ∀ x ∈ Φ.source, g x ∈ Φ.source ∧ Φ (g x) = g (Φ x) := by
  have h₁ := h₀.of_mextDeriv_eq_sub hβ
  have hX₁ := hX.of_le (m := 1) (by simp)
  let Φ := timeDependentFlowPartialDiffeomorph le_top hX 0 1
  have hΦ : ⇑Φ = timeDependentFlowOf X 0 1 :=
    funext (timeDependentFlowPartialDiffeomorph_apply le_top hX 0 1)
  have hsrc {x : M} : x ∈ Φ.source ↔ ((0, 1), x) ∈ timeDependentFlowDomain X :=
    mem_timeDependentFlowPartialDiffeomorph_source_iff le_top hX
  refine ⟨Φ, hΦ, fun x hx ↦ ⟨?_, ?_, ?_⟩, fun x hx ↦ ?_, fun g hg x hx ↦ ⟨?_, ?_⟩⟩
  · exact hsrc.2 (mem_timeDependentFlowDomain_of_forall_eq_zero hx 0 1)
  · exact (mem_timeDependentFlowPartialDiffeomorph_target_iff le_top hX).2
      (mem_timeDependentFlowDomain_of_forall_eq_zero hx 1 0)
  · rw [hΦ]
    exact timeDependentFlowOf_eq_self_of_forall_eq_zero (fun _ ↦ hX₁.contMDiffAt) hx 0 1
  · -- Moser's equation holds everywhere, so the flow carries `σ₁` back to `σ₀` along every
    -- trajectory defined up to time one.
    have h := mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_of_forall_mem_uIcc_of_mem
      (hX.of_le (by simp)) (hsrc.1 hx)
      (fun _ _ ↦ ((moserFamily σ₀ σ₁).contMDiff.of_le (by simp)).contMDiffAt)
      fun t _ ↦ moserRate_eq_zero h₀ h₁ (congrFun hβ _)
        ((hX.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
        (.of_forall (congrFun (hXβ t)))
    rw [mpullback_prodMk_one_moserFamily_coe, mpullback_prodMk_zero_moserFamily_coe] at h
    rw [hΦ]
    exact h
  · exact hsrc.2 ((g.mdifferentiable (by simp)).mem_timeDependentFlowDomain hg (hsrc.1 hx))
  · rw [hΦ]
    exact ((g.mdifferentiable (by simp)).apply_timeDependentFlowOf
      (fun _ _ _ ↦ hX₁.contMDiffAt) hg (hsrc.1 hx)).symm

/-- **Moser's theorem on the domain of the flow.** Let `σ₀`, `σ₁` be closed two-forms on a
boundaryless Hausdorff manifold `M`, with `σ₁ - σ₀ = dβ` for a smooth one-form `β`, and suppose
that the path `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, is nondegenerate at every point of `M`. Then there
is a smooth partial diffeomorphism `Φ` of `M` such that

* its source and its target contain every zero of `β`, and `Φ` fixes every zero of `β`;
* `Φ` pulls `σ₁` back to `σ₀` at every point of its source;
* at a zero of `β` where `β` has zero first jet, the differential of `Φ` is the identity;
* `Φ` is natural: for every diffeomorphism `g` of `M` preserving `σ₀`, `σ₁` and `β`, the source of
  `Φ` is invariant under `g` and `Φ ∘ g = g ∘ Φ` there.

Neither `M` nor the zero set of `β` need be compact, and no cut-off is used: `Φ` is the time-one map
of the uncut Moser flow, defined on the open set of points whose trajectory exists up to time
one. This is the form of Moser's argument along a noncompact orbit of a proper group action, on an
invariant neighbourhood of the orbit where the path is nondegenerate. -/
theorem exists_partialDiffeomorph_fix_mpullback_eq_of_mextDeriv_eq_sub
    {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed) {β : SmoothForm I M ℝ 1}
    (hβ : mextDeriv β.val = (σ₁ - σ₀).val)
    (hnd : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate) :
    ∃ Φ : PartialDiffeomorph I I M M ∞,
      (∀ x, β.val x = 0 → x ∈ Φ.source ∧ x ∈ Φ.target ∧ Φ x = x) ∧
      (∀ x ∈ Φ.source, mpullback I I Φ σ₁.val x = σ₀.val x) ∧
      (∀ x, β.val x = 0 → HasFDerivAt (RoughForm.inChartAt β.val x)
        (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) (extChartAt I x x) →
          mfderiv I I Φ x = ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
      ∀ g : M ≃ₘ⟮I, I⟯ M, mpullback I I g σ₀.val = σ₀.val → mpullback I I g σ₁.val = σ₁.val →
        mpullback I I g β.val = β.val → ∀ x ∈ Φ.source, g x ∈ Φ.source ∧ Φ (g x) = g (Φ x) := by
  -- The Moser field with the constant cut-off `1`, smooth since every slice is nondegenerate.
  set ρ : M → ℝ := fun _ ↦ 1
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ := contMDiff_const
  have hρs (x : M) : x ∈ tsupport ρ := subset_tsupport _ (by simp [ρ])
  have hinv (t : ℝ) (x : M) (_ : x ∈ tsupport ρ) :
      ((σ₀ + Real.smoothTransition t • (σ₁ - σ₀)).flat x).IsInvertible :=
    isInvertible_flat_iff.2
      (hnd x _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  obtain ⟨Φ, hΦ, hΦ0, hΦσ, hΦg⟩ := exists_partialDiffeomorph_eq_timeDependentFlowOf_of_interior_eq
    h₀ hβ (contMDiff_moserField β hρ hinv) fun t ↦ by
      rw [interior_moserField_eq β hinv]
      simp only [ρ, one_mul]
      -- Scalar multiplication of rough forms is pointwise.
      rfl
  refine ⟨Φ, fun x hx ↦ hΦ0 x (moserField_eq_zero ρ hx), hΦσ, fun x hx hjet ↦ ?_,
    fun g hg₀ hg₁ hgβ ↦ hΦg g (mfderiv_moserField hinv g hg₀ hg₁ hgβ fun _ ↦ rfl)⟩
  rw [hΦ]
  exact mfderiv_timeDependentFlowOf_moserField_eq_id hρ hinv (hρs x) hx hjet 0 1

open TopologicalSpace in
/-- **Moser's theorem on the domain of the flow, in an open subset.** Let `σ₀`, `σ₁` be two-forms
on a boundaryless Hausdorff manifold `M`, with `σ₀` closed, and let `W` be an open subset of `M` on
which `σ₁ - σ₀ = dβ` for a smooth one-form `β` on `W` and the path `σ₀ + s (σ₁ - σ₀)`,
`s ∈ [0, 1]`, is nondegenerate at every point. Then there is a smooth partial diffeomorphism `Φ`
of `M`, with source and target in `W`, such that

* its source and its target contain every zero of `β`, and `Φ` fixes every zero of `β`;
* `Φ` pulls `σ₁` back to `σ₀` at every point of its source;
* at a zero of `β` where `β` has zero first jet, the differential of `Φ` is the identity;
* `Φ` is natural: for every diffeomorphism `g` of `M` preserving `σ₀`, `σ₁` and `W`, and whose
  restriction to `W` preserves `β`, the source of `Φ` is invariant under `g` and `Φ ∘ g = g ∘ Φ`
  there.

So near the zero set `K` of `β`, `σ₁` pulls back to `σ₀` by a germ of diffeomorphisms fixing `K`
pointwise, which commutes with every symmetry of the data. In particular, if a group acts on
`M` by diffeomorphisms preserving `σ₀`, `σ₁` and `W`, and on `W` by maps preserving `β`, the source
of `Φ` is an invariant open neighbourhood of `K` and `Φ` commutes with the action. Neither `W` nor
`K` need be compact: `K` may be a noncompact orbit of a proper action. -/
theorem exists_partialDiffeomorph_fix_mpullback_eq_of_opens (W : Opens M)
    {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed) {β : SmoothForm I W ℝ 1}
    (hβ : mextDeriv β.val = mpullback I I (Subtype.val : W → M) (σ₁ - σ₀).val)
    (hnd : ∀ x ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate) :
    ∃ Φ : PartialDiffeomorph I I M M ∞, Φ.source ⊆ W ∧ Φ.target ⊆ W ∧
      (∀ x : W, β.val x = 0 → (x : M) ∈ Φ.source ∧ (x : M) ∈ Φ.target ∧ Φ x = x) ∧
      (∀ x ∈ Φ.source, mpullback I I Φ σ₁.val x = σ₀.val x) ∧
      (∀ x : W, β.val x = 0 → HasFDerivAt (RoughForm.inChartAt β.val x)
        (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) (extChartAt I x x) →
          mfderiv I I Φ x = ContinuousLinearMap.id ℝ (TangentSpace I (x : M))) ∧
      ∀ (g : M ≃ₘ⟮I, I⟯ M) (hgW : ∀ x, x ∈ W ↔ g x ∈ W), mpullback I I g σ₀.val = σ₀.val →
        mpullback I I g σ₁.val = σ₁.val → mpullback I I (g.subtype hgW) β.val = β.val →
          ∀ x ∈ Φ.source, g x ∈ Φ.source ∧ Φ (g x) = g (Φ x) := by
  rcases isEmpty_or_nonempty W with hW | hW
  · -- For empty `W`, the partial diffeomorphism with empty source will do.
    refine ⟨(Diffeomorph.refl I M ∞).toPartialDiffeomorph.restrOpen ∅ isOpen_empty, by simp,
      by simp, fun x ↦ (hW.false x).elim, by simp, fun x ↦ (hW.false x).elim, by simp⟩
  -- Moser's argument on the open submanifold `W`, with the restricted forms.
  let res := SmoothForm.mpullback (I := I) (I' := I) (F := ℝ) (k := 2) (Subtype.val : W → M)
    contMDiff_subtypeVal
  have hres (σ : SmoothTwoForm I M) (x : W) : (res σ).val x = σ.val x :=
    SmoothForm.coe_mpullback_subtype_val_apply σ x
  obtain ⟨Ψ, hΨK, hΨ, hΨ1, hΨg⟩ :=
    exists_partialDiffeomorph_fix_mpullback_eq_of_mextDeriv_eq_sub (σ₀ := res σ₀) (σ₁ := res σ₁)
      (h₀.mpullback _ _) (β := β)
      (by rw [hβ, ← map_sub]; exact (SmoothForm.coe_mpullback _ _ _).symm)
      (fun x s hs ↦ by
        rw [← map_sub, ← map_smul, ← map_add]
        exact (nondegenerate_bilinFormAt_mpullback_subtype_val_iff x).2 (hnd x x.property s hs))
  let Φ := Ψ.liftOpens hW
  have hsrc {x : M} : x ∈ Φ.source ↔ ∃ y ∈ Ψ.source, (y : M) = x := by
    rw [PartialDiffeomorph.liftOpens_source, Set.mem_image]
  -- A diffeomorphism of `M` preserving the data restricts to one of `W` preserving the
  -- restricted forms.
  have hresg (g : M ≃ₘ⟮I, I⟯ M) (hgW : ∀ x, x ∈ W ↔ g x ∈ W) (σ : SmoothTwoForm I M)
      (hg : mpullback I I g σ.val = σ.val) :
      mpullback I I (g.subtype hgW) (res σ).val = (res σ).val := by
    rw [SmoothForm.coe_mpullback, mpullback_subtype_mpullback_subtype_val g hgW, hg]
  refine ⟨Φ, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ⟨?_, ?_, ?_⟩, fun x hx ↦ ?_,
    fun x hx hjet ↦ ?_, fun g hgW hg₀ hg₁ hgβ x hx ↦ ?_⟩
  · obtain ⟨y, -, rfl⟩ := hsrc.1 hx
    exact y.property
  · rw [PartialDiffeomorph.liftOpens_target] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.property
  · exact hsrc.2 ⟨x, (hΨK x hx).1, rfl⟩
  · rw [PartialDiffeomorph.liftOpens_target]
    exact ⟨x, (hΨK x hx).2.1, rfl⟩
  · exact (Ψ.liftOpens_apply_coe x).trans (congrArg Subtype.val (hΨK x hx).2.2)
  · obtain ⟨y, hy, rfl⟩ := hsrc.1 hx
    rw [mpullback_liftOpens_apply_coe Ψ σ₁.val y,
      ← SmoothForm.coe_mpullback _ contMDiff_subtypeVal, hΨ y hy, hres]
  · exact ContinuousLinearMap.ext fun v ↦ (Ψ.mfderiv_liftOpens_apply_coe x v).trans
      (DFunLike.congr_fun (hΨ1 x hx hjet) v)
  · obtain ⟨y, hy, rfl⟩ := hsrc.1 hx
    obtain ⟨hgy, hΨgy⟩ := hΨg (g.subtype hgW) (hresg g hgW σ₀ hg₀) (hresg g hgW σ₁ hg₁) hgβ y hy
    refine ⟨hsrc.2 ⟨_, hgy, g.subtype_apply_coe hgW y⟩, ?_⟩
    rw [← g.subtype_apply_coe hgW y, Ψ.liftOpens_apply_coe, Ψ.liftOpens_apply_coe,
      hΨgy, g.subtype_apply_coe hgW]

/-- **A primitive of `σ₁ - σ₀` near a submanifold along which the pullbacks agree.** Let `σ₀`,
`σ₁` be closed two-forms on a boundaryless second-countable Hausdorff manifold `M` whose pullbacks
along an embedded submanifold `f : Q → M` agree, and let `O` be an open set containing `f(Q)`. Then
on an open neighbourhood `W ⊆ O` of `f(Q)` the restriction of `σ₁ - σ₀` has a smooth primitive `β`
which vanishes along `f(Q)` and has zero first jet at every point `f q` where `σ₁ - σ₀` vanishes. -/
theorem exists_relative_primitive_sub_of_mpullback_eq [SecondCountableTopology M]
    {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
    (f : SmoothEmbedding J I ∞ Q M) {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed)
    (hf : SmoothForm.mpullback f f.contMDiff σ₁ = SmoothForm.mpullback f f.contMDiff σ₀)
    {O : Set M} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ (W : TopologicalSpace.Opens M) (_ : (W : Set M) ⊆ O) (hfW : range f ⊆ W)
      (β : RoughForm I W ℝ 1),
      IsSmoothForm I ∞ β ∧ mextDeriv β = mpullback I I (Subtype.val : W → M) (σ₁ - σ₀).val ∧
      (∀ q, β ⟨f q, hfW (mem_range_self q)⟩ = 0) ∧
      ∀ q, (σ₁ - σ₀).val (f q) = 0 →
        HasFDerivAt (RoughForm.inChartAt β ⟨f q, hfW (mem_range_self q)⟩)
          (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)
          (extChartAt I (⟨f q, hfW (mem_range_self q)⟩ : W) ⟨f q, hfW (mem_range_self q)⟩) := by
  have hpull : mpullback J I f (σ₁ - σ₀).val = 0 := by
    have h := congrArg Subtype.val hf
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback] at h
    rw [AddSubgroupClass.coe_sub, map_sub, h, sub_self]
  -- This is the relative Poincaré lemma on a tubular neighbourhood of `f(Q)`.
  obtain ⟨W, hWO, hfW, hprim⟩ := f.exists_isSmoothForm_relative_primitive (F := ℝ) hO hfO
  exact ⟨W, hWO, hfW, hprim (k := 1) (r := ⊤) le_top (σ₁ - σ₀).isSmoothForm
    ((SmoothForm.isClosed_def _).1 (h₁.sub h₀)) hpull⟩

/-- **The relative Moser theorem along a possibly noncompact submanifold.** Let `σ₀`, `σ₁` be
closed two-forms on a boundaryless second-countable Hausdorff manifold `M` whose pullbacks along an
embedded submanifold `f : Q → M` agree, and suppose that the path `σ₀ + s (σ₁ - σ₀)`,
`s ∈ [0, 1]`, is nondegenerate at every point of `f(Q)`. Then there is a partial diffeomorphism
`Φ` of `M` whose source and target contain `f(Q)`, which fixes every point of `f(Q)`, and which
pulls `σ₁` back to `σ₀` at every point of its source. Its differential is the identity at every
point `f q` at which `σ₁` and `σ₀` agree as bilinear forms on the full ambient tangent space.
Neither `Q` nor `M` need be compact. -/
theorem exists_partialDiffeomorph_fix_embedding_mpullback_eq_of_mpullback_eq
    [SecondCountableTopology M]
    {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
    (f : SmoothEmbedding J I ∞ Q M) {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed)
    (hf : SmoothForm.mpullback f f.contMDiff σ₁ = SmoothForm.mpullback f f.contMDiff σ₀)
    (hnd : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt (f q)).Nondegenerate) :
    ∃ Φ : PartialDiffeomorph I I M M ∞,
      (∀ q, f q ∈ Φ.source ∧ f q ∈ Φ.target ∧ Φ (f q) = f q) ∧
      (∀ x ∈ Φ.source, mpullback I I Φ σ₁.val x = σ₀.val x) ∧
      ∀ q, σ₁.val (f q) = σ₀.val (f q) →
        mfderiv I I Φ (f q) = ContinuousLinearMap.id ℝ (TangentSpace I (f q)) := by
  -- The path stays nondegenerate on an open neighbourhood `N` of `f(Q)`, and inside `N` there is
  -- a primitive of `σ₁ - σ₀` vanishing along `f(Q)`, with zero first jet wherever `σ₁ - σ₀`
  -- vanishes.
  obtain ⟨N, hN, hfN, hndN⟩ := exists_isOpen_forall_nondegenerate (σ₀ := σ₀) (σ₁ := σ₁)
    (K := range f) (by rintro _ ⟨q, rfl⟩; exact hnd q)
  obtain ⟨W, hWN, hfW, βW, hβW, hdβW, hβW0, hβW1⟩ :=
    exists_relative_primitive_sub_of_mpullback_eq f h₀ h₁ hf hN hfN
  -- Moser's argument on the domain of the flow, on the open set `W`.
  obtain ⟨Φ, -, -, hΦK, hΦ, hΦ1, -⟩ := exists_partialDiffeomorph_fix_mpullback_eq_of_opens W h₀
    (β := ⟨βW, hβW.mem_smoothBundleForms⟩) hdβW fun x hx ↦ hndN x (hWN hx)
  refine ⟨Φ, fun q ↦ hΦK ⟨f q, hfW (mem_range_self q)⟩ (hβW0 q), hΦ, fun q hq ↦ ?_⟩
  refine hΦ1 ⟨f q, hfW (mem_range_self q)⟩ (hβW0 q) (hβW1 q ?_)
  rw [AddSubgroupClass.coe_sub, Pi.sub_apply, hq, sub_self]

/-- **The relative Moser theorem for forms with equal pullbacks.** Let `σ₀`, `σ₁` be closed
two-forms on a boundaryless second-countable Hausdorff manifold `M` whose pullbacks along a compact
embedded submanifold `f : Q → M` agree, and suppose that the path `σ₀ + s (σ₁ - σ₀)`,
`s ∈ [0, 1]`, is nondegenerate at every point of `f(Q)`. Then there is a diffeomorphism `Φ` of `M`
which fixes every point of `f(Q)`, moves only the points of a compact set, and pulls `σ₁` back to
`σ₀` on a neighbourhood of `f(Q)`. Moreover `Φ` fixes to first order every point `f q` at which
`σ₁` and `σ₀` agree as bilinear forms on the full ambient tangent space: its differential there is
the identity. -/
theorem exists_diffeomorph_fix_embedding_eventually_mpullback_eq_of_mpullback_eq
    [SecondCountableTopology M]
    {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [CompactSpace Q]
    (f : SmoothEmbedding J I ∞ Q M) {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed)
    (hf : SmoothForm.mpullback f f.contMDiff σ₁ = SmoothForm.mpullback f f.contMDiff σ₀)
    (hnd : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt (f q)).Nondegenerate) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, (∀ q, Φ (f q) = f q) ∧ (∃ C, IsCompact C ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ᶠ x in 𝓝ˢ (range f), (SmoothForm.mpullback Φ Φ.contMDiff σ₁).val x = σ₀.val x) ∧
      ∀ q, σ₁.val (f q) = σ₀.val (f q) →
        mfderiv I I Φ (f q) = ContinuousLinearMap.id ℝ (TangentSpace I (f q)) := by
  -- A primitive of `σ₁ - σ₀` on a neighbourhood `W` of `f(Q)`, vanishing along `f(Q)`, with zero
  -- first jet wherever `σ₁ - σ₀` vanishes.
  obtain ⟨W, -, hfW, βW, hβW, hdβW, hβW0, hβW1⟩ :=
    exists_relative_primitive_sub_of_mpullback_eq f h₀ h₁ hf isOpen_univ (subset_univ _)
  -- Moser's argument runs on the open submanifold `W`, with the restricted forms.
  let res := SmoothForm.mpullback (I := I) (I' := I) (F := ℝ) (k := 2) (Subtype.val : W → M)
    contMDiff_subtypeVal
  let g : Q → W := fun q ↦ ⟨f q, hfW (mem_range_self q)⟩
  have hgK : IsCompact (range g) :=
    isCompact_range (f.contMDiff.continuous.subtype_mk fun q ↦ hfW (mem_range_self q))
  obtain ⟨Ψ, hΨK, ⟨C, hC, hΨC⟩, hΨ, hΨ1⟩ :=
    exists_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub (σ₀ := res σ₀)
      (σ₁ := res σ₁) (h₀.mpullback _ _) (β := ⟨βW, hβW.mem_smoothBundleForms⟩)
    (by rw [hdβW, ← map_sub]; exact (SmoothForm.coe_mpullback _ _ _).symm) hgK
    (by rintro _ ⟨q, rfl⟩; exact hβW0 q)
    (by
      rintro _ ⟨q, rfl⟩ s hs
      rw [← map_sub, ← map_smul, ← map_add]
      exact (nondegenerate_bilinFormAt_mpullback_subtype_val_iff (g q)).2 (hnd q s hs))
  -- Extend the compactly supported diffeomorphism of `W` by the identity.
  obtain ⟨Φ, hΦW, hΦC⟩ := Ψ.exists_extend_of_isCompact hC hΨC
  have hcomp : ⇑Φ ∘ (Subtype.val : W → M) = Subtype.val ∘ ⇑Ψ := funext hΦW
  -- On `W`, the differential of `Φ` at `f q` is that of `Ψ` at `g q`.
  have hΦ1 (q : Q) (hq : σ₁.val (f q) = σ₀.val (f q)) :
      mfderiv I I Φ (f q) = ContinuousLinearMap.id ℝ (TangentSpace I (f q)) := by
    have hη : (σ₁ - σ₀).val (f q) = 0 := by
      rw [AddSubgroupClass.coe_sub, Pi.sub_apply, hq, sub_self]
    exact (Manifold.mfderiv_eq_id_iff_of_comp_subtype_val hcomp.symm).1
      (hΨ1 (g q) (mem_range_self q) (hβW1 q hη))
  have hrange : Subtype.val '' range g = range f := (range_comp _ _).symm
  exact ⟨Φ, fun q ↦ (hΦW (g q)).trans (congrArg Subtype.val (hΨK _ (mem_range_self q))),
    ⟨Subtype.val '' C, hC.image continuous_subtypeVal, hΦC⟩,
    hrange ▸ SmoothForm.eventually_mpullback_eq_of_subtype_val_comp_eq Φ.contMDiff Ψ.contMDiff
      hcomp hΨ, hΦ1⟩

/-- **The relative Moser theorem.** Let `σ₀`, `σ₁` be closed two-forms on a boundaryless
second-countable Hausdorff manifold `M` which agree, as bilinear forms on the full tangent spaces of
`M`, at every point of a compact embedded submanifold `f : Q → M`, and let `σ₀` be nondegenerate
along it. Then there is a diffeomorphism `Φ` of `M` which fixes every point of `f(Q)`, moves only
the points of a compact set, and pulls `σ₁` back to `σ₀` on a neighbourhood of `f(Q)`. Moreover
`Φ` fixes `f(Q)` to first order: its differential at every point of `f(Q)` is the identity of the
full ambient tangent space. -/
theorem exists_diffeomorph_fix_embedding_eventually_mpullback_eq [SecondCountableTopology M]
    {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [CompactSpace Q]
    (f : SmoothEmbedding J I ∞ Q M) {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed) (hnd : ∀ q, (σ₀.bilinFormAt (f q)).Nondegenerate)
    (heq : ∀ q, σ₁.val (f q) = σ₀.val (f q)) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, (∀ q, Φ (f q) = f q) ∧ (∃ C, IsCompact C ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ᶠ x in 𝓝ˢ (range f), (SmoothForm.mpullback Φ Φ.contMDiff σ₁).val x = σ₀.val x) ∧
      ∀ q, mfderiv I I Φ (f q) = ContinuousLinearMap.id ℝ (TangentSpace I (f q)) := by
  -- The forms agree along `f(Q)`, so do their pullbacks, and the path is constantly `σ₀` there.
  obtain ⟨Φ, hΦf, hΦC, hΦ, hΦ1⟩ :=
    exists_diffeomorph_fix_embedding_eventually_mpullback_eq_of_mpullback_eq f h₀ h₁
      (SmoothForm.mpullback_eq_of_forall_apply_eq f.contMDiff heq)
      fun q s _ ↦ bilinFormAt_add_smul_sub_of_eq (heq q) s ▸ hnd q
  exact ⟨Φ, hΦf, hΦC, hΦ, fun q ↦ hΦ1 q (heq q)⟩

open TopologicalSpace in
/-- **The relative Moser theorem between neighbourhoods** (Cannas da Silva, Theorem 7.4). Let `σ₀`,
`σ₁` be closed two-forms on a boundaryless second-countable Hausdorff manifold `M` which agree, as
bilinear forms on the full tangent spaces of `M`, at every point of an embedded submanifold
`f : Q → M`, compact or not, and let `σ₀` be nondegenerate along it. Then there are open
neighbourhoods `U₀`, `U₁` of `f(Q)` and a diffeomorphism `φ : U₀ → U₁` which fixes every point of
`f(Q)` and pulls the restriction of `σ₁` to `U₁` back to the restriction of `σ₀` to `U₀`. Its
differential at every point of `f(Q)` is the identity of the full ambient tangent space. -/
theorem exists_diffeomorph_opens_of_eq_along [SecondCountableTopology M]
    {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
    (f : SmoothEmbedding J I ∞ Q M) {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed) (hnd : ∀ q, (σ₀.bilinFormAt (f q)).Nondegenerate)
    (heq : ∀ q, σ₁.val (f q) = σ₀.val (f q)) :
    ∃ (U₀ U₁ : Opens M) (φ : U₀ ≃ₘ⟮I, I⟯ U₁),
      (∀ q, ∃ h : f q ∈ U₀, (φ ⟨f q, h⟩ : M) = f q ∧
        mfderiv I I φ ⟨f q, h⟩ = ContinuousLinearMap.id ℝ (TangentSpace I (⟨f q, h⟩ : U₀))) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → M) contMDiff_subtypeVal σ₁) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal σ₀ := by
  -- The forms agree along `f(Q)`, so do their pullbacks, and the path is constantly `σ₀` there.
  obtain ⟨Φ, hΦf, hΦ, hΦ1⟩ :=
    exists_partialDiffeomorph_fix_embedding_mpullback_eq_of_mpullback_eq f h₀ h₁
      (SmoothForm.mpullback_eq_of_forall_apply_eq f.contMDiff heq)
      fun q s _ ↦ bilinFormAt_add_smul_sub_of_eq (heq q) s ▸ hnd q
  -- `Φ` is a diffeomorphism from its source onto its target.
  refine ⟨⟨Φ.source, Φ.open_source⟩, ⟨Φ.target, Φ.open_target⟩, Φ.toDiffeomorphSourceTarget,
    fun q ↦ ⟨(hΦf q).1, (Φ.toDiffeomorphSourceTarget_apply_coe _).trans (hΦf q).2.2, ?_⟩, ?_⟩
  · -- It has the differential of `Φ`, read through the inclusions.
    exact ContinuousLinearMap.ext fun v ↦
      (Manifold.mfderiv_apply_of_subtype_val_comp_eq (I' := I)
        (funext Φ.toDiffeomorphSourceTarget_apply_coe) v).trans
        (DFunLike.congr_fun (hΦ1 q (heq q)) v)
  exact (SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff Φ).2 hΦ

end TauCeti.SmoothTwoForm
