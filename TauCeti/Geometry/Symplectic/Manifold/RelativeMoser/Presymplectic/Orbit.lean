/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct.FiberScaling
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Orbit
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Presymplectic
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Relative.Homotopy
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ConstMulAction.Invariant

/-!
# Orbit neighbourhoods for two-forms with null directions along the orbits

Let a compact Lie group `G` act on manifolds, preserving closed two-forms which may be degenerate.
The null directions are assumed to lie along the orbits: for a subspace `𝔨` of the Lie algebra `𝔤`
stable under the adjoint action, the fundamental vector fields `ξ_M`, `ξ ∈ 𝔨`, are null, and at the
points considered every null vector is of this form. The model case is a manifold `P` on which a
normal subgroup of `G` acts locally freely, with the pullback to `P` of a symplectic form on the
quotient; `𝔨` is then the Lie algebra of the subgroup.

This file proves that a neighbourhood of an orbit is determined by linear data at one point
(`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_apply_eq_of_ker_le`): a linear
isomorphism `T_{x₁} M₁ ≃ T_{x₂} M₂` matching the forms, the orbit directions and the tangent
representations of the common stabilizer of `x₁` and `x₂` implies the existence of a
`G`-equivariant diffeomorphism between invariant neighbourhoods which sends `x₁` to `x₂` and matches
the forms. For symplectic forms, where the diffeomorphism can moreover be chosen with the given
differential, this is `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq`.

* **The tubular comparison.** As for symplectic forms, equivariant tubes identify neighbourhoods of
  both orbits with neighbourhoods of the zero section of one balanced product `Y = G ×_K Z`, so that
  the two forms become closed invariant forms `θ₀` and `θ₁` on `Y` which agree at `y₀ = [1, 0]`.
* **A primitive vanishing on null directions.** The fibre scaling `[g, z] ↦ [g, t z]` commutes with
  `G`, so it carries `ξ_Y` to `ξ_Y`. Hence the homotopy operator gives an invariant primitive `β` of
  `θ₁ - θ₀` near the orbit which vanishes along the orbit and on the fields `ξ_Y`, `ξ ∈ 𝔨`.
* **Moser's argument.** Near the orbit the fields `ξ_Y`, `ξ ∈ 𝔨`, span the null directions of every
  form of the path from `θ₀` to `θ₁`, so Moser's theorem for degenerate forms
  (`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_ker_le_span`) applies, with
  an invariant metric.

## Main results

* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_fix_mpullback_eq_of_ker_le`: the
  equivariant Moser theorem with a given invariant primitive.
* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_fix_orbit_of_ker_le`: Moser's
  argument along an orbit with an equivariant fibre-scaling homotopy.
* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_apply_eq_of_ker_le`: orbits with the
  same linear data have isomorphic neighbourhoods.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin and S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics* (S. Sternberg, ed.), Reidel, 1984, 161–175.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 3.
-/

public section

noncomputable section

open Bundle Function Set Manifold Filter TopologicalSpace
open scoped ContDiff Manifold Pointwise Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ E H} [LieGroup I ∞ G]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold J ∞ Y]
  [MulAction G Y] [ContMDiffSMul I J ∞ G Y]

/-- The fundamental vector fields of a basis of a subspace `𝔨` of the Lie algebra span `𝔨 · y` at
every point `y`. -/
private theorem span_range_fundamental_eq_map_eval {ι : Type*}
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)} (b : Module.Basis ι ℝ 𝔨) (y : Y) :
    Submodule.span ℝ (range fun i ↦ InfinitesimalAction.fundamental I G J Y (b i) y) =
      𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval y) := by
  simpa only [InfinitesimalAction.eval_apply] using
    b.span_range_map_coe ((InfinitesimalAction.fundamental I G J Y).eval y)

variable [J.Boundaryless] [T2Space Y]

variable (I) in
/-- **The equivariant Moser theorem for forms with null directions along the orbits.** Let a
compact Lie group `G` act on a σ-compact boundaryless Hausdorff manifold `Y`, preserving two-forms
`θ₀`, which is closed, and `θ₁`, and let `θ₁ - θ₀ = dβ` for an invariant one-form `β`. Let `𝔨` be a
subspace of the Lie algebra whose fundamental vector fields are null directions of `θ₀` and `θ₁`,
let `β` vanish on them, and suppose that they span the null directions of every form
`θ₀ + s (θ₁ - θ₀)`, `s ∈ [0, 1]`. Then there is a `G`-equivariant partial diffeomorphism `Φ` of `Y`,
with invariant source, which fixes the zeros of `β` and pulls `θ₁` back to `θ₀`. -/
theorem exists_equivariant_partialDiffeomorph_fix_mpullback_eq_of_ker_le [CompactSpace G]
    [SigmaCompactSpace Y] {θ₀ θ₁ : SmoothTwoForm J Y} (hθ₀ : θ₀.IsClosed)
    (hG₀ : ∀ g : G, mpullback J J (g • ·) θ₀.val = θ₀.val)
    (hG₁ : ∀ g : G, mpullback J J (g • ·) θ₁.val = θ₁.val) {β : SmoothForm J Y ℝ 1}
    (hβ : mextDeriv β.val = (θ₁ - θ₀).val)
    (hβG : ∀ g : G, mpullback J J (g • ·) β.val = β.val)
    (𝔨 : Submodule ℝ (GroupLieAlgebra I G))
    (h𝔨₀ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₀.bilinFormAt y))
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₁.bilinFormAt y))
    (h𝔨β : ∀ ξ ∈ 𝔨, ∀ y, β.val y ![InfinitesimalAction.fundamental I G J Y ξ y] = 0)
    (hker : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, LinearMap.ker ((θ₀ + s • (θ₁ - θ₀)).bilinFormAt y) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval y)) :
    ∃ Φ : PartialDiffeomorph J J Y Y ∞,
      (∀ y, β.val y = 0 → y ∈ Φ.source ∧ y ∈ Φ.target ∧ Φ y = y) ∧
      (∀ y ∈ Φ.source, mpullback J J Φ θ₁.val y = θ₀.val y) ∧
      ∀ g : G, ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T1Space G := I.t1Space G
  -- An invariant Riemannian metric.
  obtain ⟨m₀⟩ := nonempty_contMDiffRiemannianMetric (IB := J) (n := ⊤) (F := EY)
    (E := fun y : Y ↦ TangentSpace J y)
  have : ContMDiffSMul I J (∞ + 1) G Y := by rwa [ENat.coe_top_add_one]
  obtain ⟨m, hm⟩ := exists_contMDiffRiemannianMetric_inner_mfderiv (G := G) (n := ⊤) I m₀
  -- The fundamental vector fields of a basis of `𝔨` span the null directions.
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ 𝔨
  obtain ⟨Φ, hΦ0, hΦσ, hΦh⟩ := exists_partialDiffeomorph_fix_mpullback_eq_of_ker_le_span m hθ₀ hβ
    (Z := fun i ↦ InfinitesimalAction.fundamental I G J Y (b i))
    (fun i ↦ (InfinitesimalAction.fundamental I G J Y).contMDiff _)
    (fun i ↦ h𝔨₀ _ (b i).property) (fun i ↦ h𝔨₁ _ (b i).property)
    (fun i ↦ h𝔨β _ (b i).property)
    fun y s hs ↦ (hker y s hs).trans (span_range_fundamental_eq_map_eval b y).ge
  exact ⟨Φ, hΦ0, hΦσ, fun g ↦ hΦh (Diffeomorph.smul I J ∞ g) (hG₀ g) (hG₁ g) (hβG g) (hm g)⟩

/-! ### Moser's argument along an orbit -/

omit [J.Boundaryless] [T2Space Y] in
/-- **An invariant primitive vanishing on null orbit directions.** On an invariant open set `U` with
an equivariant homotopy `S` from `S (·, 0)` to the identity, let `θ₁ - θ₀` vanish at every point of
the image of `S (·, 0)`. The homotopy operator gives an invariant primitive of the restriction of
`θ₁ - θ₀` to `U` which vanishes at the points fixed by `S` and on every fundamental vector field
which is null for both forms: the slices of `S` carry this field to itself. -/
private theorem exists_invariant_primitive_apply_fundamental_eq_zero [CompactSpace G]
    [ContinuousSMul G Y] {θ₀ θ₁ : SmoothTwoForm J Y} (hθ₀ : θ₀.IsClosed) (hθ₁ : θ₁.IsClosed)
    (hG₀ : ∀ g : G, mpullback J J (g • ·) θ₀.val = θ₀.val)
    (hG₁ : ∀ g : G, mpullback J J (g • ·) θ₁.val = θ₁.val)
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨₀ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₀.bilinFormAt y))
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₁.bilinFormAt y)) (W : Opens Y)
    (S : W.invariantCore G × Icc (0 : ℝ) 1 → W.invariantCore G)
    (hS : ContMDiff (J.prod (𝓡∂ 1)) J ∞ S) (hS1 : ∀ x, S (x, 1) = x)
    (hS0 : ∀ x, θ₁.val (S (x, 0) : Y) = θ₀.val (S (x, 0) : Y))
    (hSG : ∀ (g : G) x t, S (g • x, t) = g • S (x, t)) :
    ∃ β : SmoothForm J (W.invariantCore G) ℝ 1,
      mextDeriv β.val =
        mpullback J J (Subtype.val : W.invariantCore G → Y) (θ₁ - θ₀).val ∧
      (∀ x, (∀ t, S (x, t) = x) → β.val x = 0) ∧
      (∀ g : G, mpullback J J (g • ·) β.val = β.val) ∧
      ∀ ξ ∈ 𝔨, ∀ x,
        β.val x ![InfinitesimalAction.fundamental I G J (W.invariantCore G) ξ x] = 0 := by
  obtain ⟨β, hdβ, hβ0, -, hβv, hβG⟩ := exists_relative_primitive_of_homotopy (Δ := θ₁ - θ₀)
    (hθ₁.sub hθ₀) S hS hS1 fun x ↦ by
      rw [AddSubgroupClass.coe_sub, Pi.sub_apply, hS0, sub_self]
  have hgW (g : G) (y : Y) :
      y ∈ W.invariantCore G ↔ Diffeomorph.smul I J ∞ g y ∈ W.invariantCore G :=
    ⟨fun h ↦ Opens.smul_mem_invariantCore h g, fun h ↦ by
      simpa using Opens.smul_mem_invariantCore h g⁻¹⟩
  refine ⟨β, hdβ, hβ0, fun g ↦ ?_, fun ξ hξ x ↦ hβv x _ fun t u ↦ ?_⟩
  · have hg : ⇑((Diffeomorph.smul I J ∞ g).subtype (hgW g)) =
        fun x : W.invariantCore G ↦ g • x := funext fun x ↦ Subtype.ext (by simp)
    rw [← hg]
    refine hβG (Diffeomorph.smul I J ∞ g) (hgW g) ?_ fun x t ↦ ?_
    · rw [AddSubgroupClass.coe_sub, map_sub]
      exact congrArg₂ _ (hG₁ g) (hG₀ g)
    · rw [hg]
      exact hSG g x t
  · -- The slice of `S` at time `t` carries `ξ_U` to `ξ_Y`, a null direction of both forms.
    have hSt : ContMDiff J J ∞ fun y ↦ (S (y, t) : Y) :=
      contMDiff_subtypeVal.comp (hS.comp (contMDiff_id.prodMk contMDiff_const))
    have hd := InfinitesimalAction.mfderiv_fundamental_of_map_smul (I := I)
      (hSt.mdifferentiableAt (x := x) (by simp))
      (fun g ↦ by rw [hSG, Opens.coe_smul_invariantCore]) ξ
    refine apply_eq_zero_of_le_ker_bilinFormAt (σ := θ₁ - θ₀)
      (W := ℝ ∙ InfinitesimalAction.fundamental I G J Y ξ (S (x, t) : Y))
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) _ (j := 1) ?_
    · rw [LinearMap.mem_ker, SmoothForm.bilinFormAt_sub, LinearMap.sub_apply,
        LinearMap.mem_ker.1 (h𝔨₁ ξ hξ _), LinearMap.mem_ker.1 (h𝔨₀ ξ hξ _), sub_zero]
    · exact Submodule.mem_span_singleton.2 ⟨1, by rw [one_smul]; exact hd.symm⟩

variable (I) in
/-- Moser's argument on the invariant open set `U = W.invariantCore G`, read in `Y`. -/
private theorem exists_equivariant_partialDiffeomorph_of_invariantCore [CompactSpace G]
    [ContinuousSMul G Y] [SecondCountableTopology Y] {θ₀ θ₁ : SmoothTwoForm J Y}
    (hθ₀ : θ₀.IsClosed)
    (hG₀ : ∀ g : G, mpullback J J (g • ·) θ₀.val = θ₀.val)
    (hG₁ : ∀ g : G, mpullback J J (g • ·) θ₁.val = θ₁.val)
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨₀ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₀.bilinFormAt y))
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₁.bilinFormAt y)) (W : Opens Y)
    (hker : ∀ y ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, LinearMap.ker ((θ₀ + s • (θ₁ - θ₀)).bilinFormAt y) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval y))
    {β : SmoothForm J (W.invariantCore G) ℝ 1}
    (hβ : mextDeriv β.val =
      mpullback J J (Subtype.val : W.invariantCore G → Y) (θ₁ - θ₀).val)
    (hβG : ∀ g : G, mpullback J J (g • ·) β.val = β.val)
    (h𝔨β : ∀ ξ ∈ 𝔨, ∀ x,
      β.val x ![InfinitesimalAction.fundamental I G J (W.invariantCore G) ξ x] = 0)
    (y₀ : W.invariantCore G) :
    ∃ Φ : PartialDiffeomorph J J Y Y ∞,
      (∀ x : W.invariantCore G, β.val x = 0 → (x : Y) ∈ Φ.source ∧ Φ x = x) ∧
      IsSymplecticMapOn θ₀ θ₁ Φ Φ.source ∧
      ∀ g : G, ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y := by
  let U := W.invariantCore G
  let ι : U → Y := Subtype.val
  have hι : ContMDiff J J ∞ ι := contMDiff_subtypeVal
  have hιG (g : G) (x : U) : ι (g • x) = g • ι x := Opens.coe_smul_invariantCore W g x
  let res := SmoothForm.mpullback (F := ℝ) (k := 2) ι hι
  have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional J
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := Y) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := U) (n := ∞)
  have hdι (x : U) : Bijective (mfderiv J J ι x) := bijective_mfderiv_subtype_val x
  obtain ⟨Φ', hΦ0, hΦσ, hΦG⟩ := exists_equivariant_partialDiffeomorph_fix_mpullback_eq_of_ker_le I
    (θ₀ := res θ₀) (θ₁ := res θ₁) (β := β) (hθ₀.mpullback _ _)
    (fun g ↦ SmoothForm.mpullback_smul_mpullback_of_map_smul hι (hιG g) (hG₀ g))
    (fun g ↦ SmoothForm.mpullback_smul_mpullback_of_map_smul hι (hιG g) (hG₁ g))
    (by rw [← map_sub, SmoothForm.coe_mpullback, hβ]) hβG 𝔨
    (fun ξ hξ x ↦ fundamental_mem_ker_bilinFormAt_mpullback hι (hιG · x) (h𝔨₀ ξ hξ x))
    (fun ξ hξ x ↦ fundamental_mem_ker_bilinFormAt_mpullback hι (hιG · x) (h𝔨₁ ξ hξ x)) h𝔨β
    fun x s hs ↦ by
      rw [← map_sub, ← map_smul, ← map_add]
      exact ker_bilinFormAt_mpullback_le_map_eval hι (hιG · x) (hdι x)
        (hker x (Opens.invariantCore_le G W x.property) s hs)
  -- Read `Φ'` as a partial diffeomorphism of `Y`.
  set Φ := Φ'.liftOpens ⟨y₀⟩
  have hΦs {y : Y} : y ∈ Φ.source ↔ ∃ x ∈ Φ'.source, (x : Y) = y := by
    rw [PartialDiffeomorph.liftOpens_source, mem_image]
  have hΦv (x : U) : Φ x = Φ' x := Φ'.liftOpens_apply_coe x
  refine ⟨Φ, fun x hx ↦ ?_, isSymplecticMapOn_iff.2 fun y hy v w ↦ ?_, fun g y hy ↦ ?_⟩
  · obtain ⟨hs, -, hfix⟩ := hΦ0 x hx
    exact ⟨hΦs.2 ⟨x, hs, rfl⟩, by rw [hΦv, hfix]⟩
  · obtain ⟨x, hx, rfl⟩ := hΦs.1 hy
    have h : mpullback J J Φ θ₁.val x = θ₀.val x := by
      rw [mpullback_liftOpens_apply_coe Φ' _ x, ← SmoothForm.coe_mpullback _ hι, hΦσ x hx,
        SmoothForm.coe_mpullback_subtype_val_apply]
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, ← mpullback_apply_pair, h]
  · obtain ⟨x, hx, rfl⟩ := hΦs.1 hy
    obtain ⟨hgx, hg⟩ := hΦG g x hx
    rw [← Opens.coe_smul_invariantCore W g x, hΦv, hΦv, hg]
    exact ⟨hΦs.2 ⟨_, hgx, rfl⟩, rfl⟩

omit [J.Boundaryless] [T2Space Y] in
/-- **The null directions stay along the orbits near an orbit.** If at `y₀` the invariant forms
`θ₀`, `θ₁` agree and have only the null directions `𝔨 · y₀`, then on an open neighbourhood of the
orbit of `y₀` the forms of the path from `θ₀` to `θ₁` only have the null directions `𝔨 · y`. -/
private theorem exists_opens_forall_ker_bilinFormAt_le
    {θ₀ θ₁ : SmoothTwoForm J Y}
    (hG₀ : ∀ g : G, mpullback J J (g • ·) θ₀.val = θ₀.val)
    (hG₁ : ∀ g : G, mpullback J J (g • ·) θ₁.val = θ₁.val)
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨 : ∀ (g : G), ∀ ξ ∈ 𝔨, Lie.adjointContinuousLinearMap g ξ ∈ 𝔨)
    (h𝔨₀ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₀.bilinFormAt y))
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₁.bilinFormAt y)) {y₀ : Y}
    (hker : LinearMap.ker (θ₀.bilinFormAt y₀) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval y₀))
    (heq : θ₁.val y₀ = θ₀.val y₀) :
    ∃ N : Opens Y, (∀ g : G, g • y₀ ∈ N ∧ θ₁.val (g • y₀) = θ₀.val (g • y₀)) ∧
      ∀ y ∈ N, ∀ s ∈ Icc (0 : ℝ) 1, LinearMap.ker ((θ₀ + s • (θ₁ - θ₀)).bilinFormAt y) ≤
        𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval y) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ 𝔨
  -- The forms agree along the orbit.
  have hag (g : G) : θ₁.val (g • y₀) = θ₀.val (g • y₀) := by
    have h : (θ₁ - θ₀).val (g • y₀) = 0 := ?_
    · exact sub_eq_zero.1 h
    refine RoughForm.apply_smul_eq_zero_of_mpullback_inv_smul_eq ?_ ?_
    · rw [AddSubgroupClass.coe_sub, map_sub, hG₀, hG₁]
    · rw [AddSubgroupClass.coe_sub, Pi.sub_apply, heq, sub_self]
  obtain ⟨N, hN, hKN, hNker⟩ := exists_isOpen_forall_ker_bilinFormAt_le_span (σ₀ := θ₀) (σ₁ := θ₁)
    (Z := fun i ↦ InfinitesimalAction.fundamental I G J Y (b i))
    (fun i ↦ (InfinitesimalAction.fundamental I G J Y).contMDiff _)
    (fun i ↦ h𝔨₀ _ (b i).property) (fun i ↦ h𝔨₁ _ (b i).property)
    (K := range fun g : G ↦ g • y₀) (by
      rintro _ ⟨g, rfl⟩ s -
      rw [bilinFormAt_add_smul_sub_of_eq (hag g), span_range_fundamental_eq_map_eval]
      exact ker_bilinFormAt_smul_le_map_eval (hG₀ g) (h𝔨 g) hker)
  exact ⟨⟨N, hN⟩, fun g ↦ ⟨hKN (mem_range_self g), hag g⟩, fun y hy s hs ↦
    (hNker y hy s hs).trans (span_range_fundamental_eq_map_eval b y).le⟩

/-- **Moser's argument along an orbit, for forms with null directions along the orbits.** Let a
compact Lie group `G` act on a second-countable boundaryless Hausdorff manifold `Y`, preserving
closed two-forms `θ₀` and `θ₁` which agree at `y₀`. Let `𝔨` be a subspace of the Lie algebra, stable
under the adjoint action, whose fundamental vector fields are null directions of `θ₀` and `θ₁`, and
suppose that at `y₀` there are no other null directions. Suppose that the orbit of `y₀` has a smooth
equivariant fibre-scaling homotopy `S`: `S 1` is the identity, `S 0` maps `Y` into the orbit of
`y₀`, every `S t` fixes `y₀`, and arbitrarily small neighbourhoods of `y₀` are stable under `S t`
for `t ∈ [0, 1]`. Then there is a `G`-equivariant partial diffeomorphism `Φ` of `Y`, whose invariant
source contains the orbit of `y₀`, which fixes this orbit and pulls `θ₁` back to `θ₀`. -/
theorem exists_equivariant_partialDiffeomorph_fix_orbit_of_ker_le [CompactSpace G]
    [SecondCountableTopology Y] {θ₀ θ₁ : SmoothTwoForm J Y} (hθ₀ : θ₀.IsClosed)
    (hθ₁ : θ₁.IsClosed) (hG₀ : ∀ g : G, mpullback J J (g • ·) θ₀.val = θ₀.val)
    (hG₁ : ∀ g : G, mpullback J J (g • ·) θ₁.val = θ₁.val)
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨 : ∀ (g : G), ∀ ξ ∈ 𝔨, Lie.adjointContinuousLinearMap g ξ ∈ 𝔨)
    (h𝔨₀ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₀.bilinFormAt y))
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ y, InfinitesimalAction.fundamental I G J Y ξ y ∈
      LinearMap.ker (θ₁.bilinFormAt y)) {y₀ : Y}
    (hker : LinearMap.ker (θ₀.bilinFormAt y₀) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval y₀))
    (heq : θ₁.val y₀ = θ₀.val y₀)
    (S : ℝ → Y → Y) (hS : ContMDiff (J.prod 𝓘(ℝ)) J ∞ fun p : Y × ℝ ↦ S p.2 p.1)
    (hS1 : ∀ y, S 1 y = y) (hS0 : ∀ y, ∃ g : G, S 0 y = g • y₀)
    (hSG : ∀ (t : ℝ) (g : G) (y : Y), S t (g • y) = g • S t y) (hSy₀ : ∀ t, S t y₀ = y₀)
    (hSnhds : ∀ U ∈ 𝓝 y₀, ∃ W₀ : Set Y, IsOpen W₀ ∧ y₀ ∈ W₀ ∧ W₀ ⊆ U ∧
      ∀ y ∈ W₀, ∀ t ∈ Icc (0 : ℝ) 1, S t y ∈ W₀) :
    ∃ Φ : PartialDiffeomorph J J Y Y ∞, (∀ g : G, g • y₀ ∈ Φ.source ∧ Φ (g • y₀) = g • y₀) ∧
      (∀ g : G, ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y) ∧
      IsSymplecticMapOn θ₀ θ₁ Φ Φ.source := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G Y := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  obtain ⟨N, hN, hNker⟩ := exists_opens_forall_ker_bilinFormAt_le hG₀ hG₁ h𝔨 h𝔨₀ h𝔨₁ hker heq
  -- An invariant open neighbourhood `W` of `y₀` inside `N`, stable under the homotopy.
  obtain ⟨W₁, hW₁, hy₀W₁, hWG, hWS₁, hWN₁⟩ := exists_isOpen_invariant_mapsTo (T := Icc (0 : ℝ) 1)
    (fun t _ ↦ hSG t) (hSnhds _ ((N.invariantCore G).isOpen.mem_nhds
      (Opens.mem_invariantCore.2 fun g ↦ (hN g).1)))
  let W : Opens Y := ⟨W₁, hW₁⟩
  have hWcore (y : Y) : y ∈ W.invariantCore G ↔ y ∈ W :=
    ⟨fun h ↦ Opens.invariantCore_le G W h, fun h ↦ Opens.mem_invariantCore.2 fun g ↦ (hWG g y).2 h⟩
  have hWN (y : Y) (hy : y ∈ W) : y ∈ N := by
    obtain ⟨g, hg⟩ := hWN₁ y hy
    simpa using Opens.mem_invariantCore.1 hg g⁻¹
  have hWS (x : W.invariantCore G) (t : Icc (0 : ℝ) 1) : S t x ∈ W.invariantCore G :=
    (hWcore _).2 (hWS₁ _ ((hWcore x).1 x.property) t t.property)
  have hyW (g : G) : g • y₀ ∈ W.invariantCore G := (hWcore _).2 ((hWG g y₀).2 hy₀W₁)
  let SW : W.invariantCore G × Icc (0 : ℝ) 1 → W.invariantCore G := fun p ↦ ⟨S p.2 p.1, hWS _ _⟩
  -- By the definition of `SW`, its value is that of `S` at the underlying point and time.
  have hSWv (p : W.invariantCore G × Icc (0 : ℝ) 1) : (SW p : Y) = S p.2 p.1 := rfl
  have hSW : ContMDiff (J.prod (𝓡∂ 1)) J ∞ SW :=
    (ContMDiff.subtypeVal_comp_iff _ SW).1 (hS.comp
      ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd)))
  -- The homotopy gives an invariant primitive, to which Moser's argument applies.
  obtain ⟨β, hdβ, hβ0, hβG, h𝔨β⟩ := exists_invariant_primitive_apply_fundamental_eq_zero hθ₀ hθ₁
    hG₀ hG₁ h𝔨₀ h𝔨₁ W SW hSW
    (fun x ↦ Subtype.ext (by rw [hSWv, Icc.coe_one, hS1]))
    (fun x ↦ by
      obtain ⟨g, hg⟩ := hS0 x
      rw [hSWv, Icc.coe_zero, hg, (hN g).2])
    fun g x t ↦ Subtype.ext (by
      rw [hSWv, Opens.coe_smul_invariantCore, Opens.coe_smul_invariantCore, hSWv, hSG])
  obtain ⟨Φ, hΦ0, hΦσ, hΦG⟩ := exists_equivariant_partialDiffeomorph_of_invariantCore I hθ₀ hG₀ hG₁
    h𝔨₀ h𝔨₁ W (fun y hy ↦ hNker y (hWN y hy)) hdβ hβG h𝔨β ⟨_, hyW 1⟩
  exact ⟨Φ, fun g ↦ hΦ0 ⟨_, hyW g⟩ (hβ0 _ fun t ↦ Subtype.ext (by rw [hSWv, hSG, hSy₀])),
    hΦG, hΦσ⟩

/-! ### Orbits with the same linear data -/

section Comparison

variable {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [MulAction G M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [MulAction G M₂] [ContMDiffSMul I I₂ ∞ G M₂]
  {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}

/-- **Two equivariant charts with the same forms at a point.** Let `Φ₁ : Y → M₁` and `Φ₂ : Y → M₂`
be smooth equivariant maps which are partial diffeomorphisms near the orbit of `y₀`, and whose
pullbacks of the forms agree at `y₀`. If `Y` has a fibre-scaling homotopy onto the orbit of `y₀` and
the null directions are those of `𝔨`, the two images of the orbit have isomorphic neighbourhoods. -/
private theorem exists_partialDiffeomorph_of_eval₂_eq_of_ker_le [CompactSpace G]
    [SecondCountableTopology Y] (hσ₁ : σ₁.IsClosed) (hσ₂ : σ₂.IsClosed)
    (hG₁ : ∀ g : G, mpullback I₁ I₁ (g • ·) σ₁.val = σ₁.val)
    (hG₂ : ∀ g : G, mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val)
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨 : ∀ (g : G), ∀ ξ ∈ 𝔨, Lie.adjointContinuousLinearMap g ξ ∈ 𝔨)
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ x, InfinitesimalAction.fundamental I G I₁ M₁ ξ x ∈
      LinearMap.ker (σ₁.bilinFormAt x))
    (h𝔨₂ : ∀ ξ ∈ 𝔨, ∀ x, InfinitesimalAction.fundamental I G I₂ M₂ ξ x ∈
      LinearMap.ker (σ₂.bilinFormAt x))
    (Φ₁ : PartialDiffeomorph J I₁ Y M₁ ∞) (Φ₂ : PartialDiffeomorph J I₂ Y M₂ ∞)
    (hΦ₁ : ContMDiff J I₁ ∞ Φ₁) (hΦ₂ : ContMDiff J I₂ ∞ Φ₂)
    (hΦ₁G : ∀ (g : G) (y : Y), Φ₁ (g • y) = g • Φ₁ y)
    (hΦ₂G : ∀ (g : G) (y : Y), Φ₂ (g • y) = g • Φ₂ y) {y₀ : Y}
    (h₁ : ∀ g : G, g • y₀ ∈ Φ₁.source) (h₂ : ∀ g : G, g • y₀ ∈ Φ₂.source)
    (hker : LinearMap.ker (σ₁.bilinFormAt (Φ₁ y₀)) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G I₁ M₁).eval (Φ₁ y₀)))
    (heq : ∀ a b : TangentSpace J y₀,
      σ₂.eval₂ (Φ₂ y₀) (mfderiv J I₂ Φ₂ y₀ a) (mfderiv J I₂ Φ₂ y₀ b) =
        σ₁.eval₂ (Φ₁ y₀) (mfderiv J I₁ Φ₁ y₀ a) (mfderiv J I₁ Φ₁ y₀ b))
    (S : ℝ → Y → Y) (hS : ContMDiff (J.prod 𝓘(ℝ)) J ∞ fun p : Y × ℝ ↦ S p.2 p.1)
    (hS1 : ∀ y, S 1 y = y) (hS0 : ∀ y, ∃ g : G, S 0 y = g • y₀)
    (hSG : ∀ (t : ℝ) (g : G) (y : Y), S t (g • y) = g • S t y) (hSy₀ : ∀ t, S t y₀ = y₀)
    (hSnhds : ∀ U ∈ 𝓝 y₀, ∃ W₀ : Set Y, IsOpen W₀ ∧ y₀ ∈ W₀ ∧ W₀ ⊆ U ∧
      ∀ y ∈ W₀, ∀ t ∈ Icc (0 : ℝ) 1, S t y ∈ W₀) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, Φ₁ y₀ ∈ Φ.source ∧ Φ (Φ₁ y₀) = Φ₂ y₀ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source := by
  have : ContinuousSMul G Y := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := Y) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₁) (G := G) (M := M₁) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₂) (G := G) (M := M₂) (n := ∞)
  have hinv := Φ₁.isInvertible_mfderiv (by simp) (by simpa using h₁ 1)
  -- Moser's argument on `Y` compares `Φ₁^* σ₁` with `Φ₂^* σ₂`.
  obtain ⟨Ψ, hΨ0, hΨG, hΨσ⟩ := exists_equivariant_partialDiffeomorph_fix_orbit_of_ker_le
    (θ₀ := SmoothForm.mpullback Φ₁ hΦ₁ σ₁) (θ₁ := SmoothForm.mpullback Φ₂ hΦ₂ σ₂)
    (hσ₁.mpullback _ _) (hσ₂.mpullback _ _)
    (fun g ↦ SmoothForm.mpullback_smul_mpullback_of_map_smul hΦ₁ (hΦ₁G g) (hG₁ g))
    (fun g ↦ SmoothForm.mpullback_smul_mpullback_of_map_smul hΦ₂ (hΦ₂G g) (hG₂ g)) h𝔨
    (fun ξ hξ y ↦ fundamental_mem_ker_bilinFormAt_mpullback hΦ₁ (hΦ₁G · y) (h𝔨₁ ξ hξ _))
    (fun ξ hξ y ↦ fundamental_mem_ker_bilinFormAt_mpullback hΦ₂ (hΦ₂G · y) (h𝔨₂ ξ hξ _)) (y₀ := y₀)
    (ker_bilinFormAt_mpullback_le_map_eval hΦ₁ (hΦ₁G · y₀) ⟨hinv.injective, hinv.surjective⟩ hker)
    (SmoothBundleForm.apply_eq_of_eval₂_eq fun a b ↦ by
      rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, heq])
    S hS hS1 hS0 hSG hSy₀ hSnhds
  -- Glue `Φ₂ ∘ Ψ ∘ Φ₁⁻¹` along the invariant core of the points where it is defined.
  let W := (⟨(Ψ.trans Φ₂).source ∩ Φ₁.source,
    (Ψ.trans Φ₂).open_source.inter Φ₁.open_source⟩ : Opens Y).invariantCore G
  have hW {y} (hy : y ∈ W) : (y ∈ Ψ.source ∧ Ψ y ∈ Φ₂.source) ∧ y ∈ Φ₁.source := by
    simpa using Opens.invariantCore_le G _ hy
  have hy₀W : y₀ ∈ W := Opens.mem_invariantCore.2 fun g ↦ by
    simpa [(hΨ0 g).1, (hΨ0 g).2] using ⟨h₂ g, h₁ g⟩
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, -⟩ :=
    exists_equivariant_partialDiffeomorph_eval₂_eq_of_eval₂_eq_on (σ₁ := σ₁) (σ₂ := σ₂) Φ₁
      (Ψ.trans Φ₂) W.isOpen (fun y hy ↦ (hW hy).2)
      (fun y hy ↦ (Opens.invariantCore_le G _ hy).1)
      (fun g y hy ↦ ⟨Opens.smul_mem_invariantCore hy g, hΦ₁G g y, by
        simp [(hΨG g y (hW hy).1.1).2, hΦ₂G]⟩)
      (fun y hy a b ↦ by
        have h := hΨσ.apply (hW hy).1.1 a b
        rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback] at h
        rw [PartialDiffeomorph.coe_trans, mfderiv_comp y (hΦ₂.mdifferentiableAt (by simp))
          (Ψ.mdifferentiableAt (by simp) (hW hy).1.1)]
        exact h) hy₀W
  refine ⟨Φ, hx, hΦx.trans ?_, hΦG, isSymplecticMapOn_iff.2 hΦσ⟩
  simpa using congrArg Φ₂ (hΨ0 1).2

variable [I.Boundaryless] [CompactSpace G] [I₁.Boundaryless] [T2Space M₁] [I₂.Boundaryless]
  [T2Space M₂]

/-- **Orbits with the same linear data, for a given linear slice.** The form of
`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_apply_eq_of_ker_le` in which the
stabilizer `K` has a Lie group structure and `L : Z → T_{x₁} M₁` is a linear slice at `x₁`. Both
orbits are compared with that of `[1, 0]` in the balanced product `G ×_K Z`. -/
private theorem exists_partialDiffeomorph_of_linearSlice {K : Subgroup G}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
    [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
    {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [DistribMulAction K EZ] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ]
    (hσ₁ : σ₁.IsClosed) (hσ₂ : σ₂.IsClosed)
    (hG₁ : ∀ g : G, mpullback I₁ I₁ (g • ·) σ₁.val = σ₁.val)
    (hG₂ : ∀ g : G, mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val)
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨 : ∀ (g : G), ∀ ξ ∈ 𝔨, Lie.adjointContinuousLinearMap g ξ ∈ 𝔨)
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ x, InfinitesimalAction.fundamental I G I₁ M₁ ξ x ∈
      LinearMap.ker (σ₁.bilinFormAt x))
    (h𝔨₂ : ∀ ξ ∈ 𝔨, ∀ x, InfinitesimalAction.fundamental I G I₂ M₂ ξ x ∈
      LinearMap.ker (σ₂.bilinFormAt x)) {x₁ : M₁} {x₂ : M₂}
    (hker : LinearMap.ker (σ₁.bilinFormAt x₁) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G I₁ M₁).eval x₁))
    (hK₁ : (K : Set G) = MulAction.stabilizer G x₁) (hK₂ : (K : Set G) = MulAction.stabilizer G x₂)
    (L : EZ →L[ℝ] TangentSpace I₁ x₁) (hLinj : Injective L)
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G I₁ M₁).orbitTangent x₁)
      (LinearMap.range L.toLinearMap))
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv I₁ I₁ (fun y : M₁ ↦ (k : G) • y) x₁ (L z))
    (A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂)
    (hAK : ∀ (k : K) (v : TangentSpace I₁ x₁),
      A (mfderiv I₁ I₁ (fun y : M₁ ↦ (k : G) • y) x₁ v) =
        mfderiv I₂ I₂ (fun y : M₂ ↦ (k : G) • y) x₂ (A v))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ M₁ ξ x₁) =
      InfinitesimalAction.fundamental I G I₂ M₂ ξ x₂)
    (hA : ∀ v w : TangentSpace I₁ x₁, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := ContMDiffSMul.continuousSMul (M := M₁) (I := I) (G := G) (I' := I₁) ∞
  have := ContMDiffSMul.continuousSMul (M := M₂) (I := I) (G := G) (I' := I₂) ∞
  have := properSMul_of_compactSpace G M₁
  have := properSMul_of_compactSpace G M₂
  have : IsClosed (K : Set G) := hK₁ ▸ isClosed_stabilizer (continuous_id.smul continuous_const)
  -- Tubes around both orbits, compared on `Y = G ×_K Z` along the orbit of `y₀ = [1, 0]`.
  obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, hΦ₁G, hΦ₂G, hs₁, hs₂, hy₁, hy₂, hx₁, hx₂, hdA⟩ :=
    BalancedProduct.exists_partialDiffeomorph_pair_mfderiv_eq_comp (F := F) hK₁ hK₂ L hLinj hLc
      hL A hAK hAG
  let _ := BalancedProduct.rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H G
  have : ContinuousSMul K EZ := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EZ)) ∞
  obtain ⟨Φ, hx, hΦx, hΦ⟩ := exists_partialDiffeomorph_of_eval₂_eq_of_ker_le (I := I) hσ₁ hσ₂ hG₁
    hG₂ h𝔨 h𝔨₁ h𝔨₂ Φ₁ Φ₂ hΦ₁ hΦ₂ hΦ₁G hΦ₂G (fun g ↦ hs₁ g _ hy₁) (fun g ↦ hs₂ g _ hy₂)
    (hx₁ ▸ hker) (fun a b ↦ by rw [hdA, hdA, hx₁, hx₂]; exact hA _ _)
    (fun t ↦ BalancedProduct.fiberScaling K t) BalancedProduct.contMDiff_fiberScaling_prod
    (congrFun BalancedProduct.fiberScaling_one)
    BalancedProduct.exists_fiberScaling_zero_eq_smul BalancedProduct.fiberScaling_smul
    (fun t ↦ BalancedProduct.fiberScaling_mk_zero t _)
    fun U hU ↦ BalancedProduct.exists_isOpen_subset_fiberScaling_mem hU
  exact ⟨Φ, hx₁ ▸ hx, by rw [← hx₁, hΦx, hx₂], hΦ⟩

/-- **Orbits with the same linear data have isomorphic neighbourhoods, for forms with null
directions along the orbits.** Let a compact Lie group `G` act smoothly on boundaryless Hausdorff
manifolds `M₁` and `M₂`, preserving closed two-forms `σ₁` and `σ₂`. Let `𝔨` be a subspace of the Lie
algebra, stable under the adjoint action, whose fundamental vector fields are null directions of
`σ₁` and `σ₂`. Let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same stabilizer, and let the null directions of
`σ₁` at `x₁` all come from `𝔨`. Let `A : T_{x₁} M₁ ≃ T_{x₂} M₂` be a linear isomorphism which sends
`ξ_{M₁}(x₁)` to `ξ_{M₂}(x₂)`, intertwines the tangent representations of the stabilizer, and pulls
`σ₂` back to `σ₁`. Then there is a `G`-equivariant partial diffeomorphism `Φ` from a `G`-invariant
neighbourhood of `x₁` into `M₂`, with `Φ x₁ = x₂`, which pulls `σ₂` back to `σ₁`. -/
theorem exists_equivariant_partialDiffeomorph_apply_eq_of_ker_le (hσ₁ : σ₁.IsClosed)
    (hσ₂ : σ₂.IsClosed) (hG₁ : ∀ g : G, mpullback I₁ I₁ (g • ·) σ₁.val = σ₁.val)
    (hG₂ : ∀ g : G, mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val)
    {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨 : ∀ (g : G), ∀ ξ ∈ 𝔨, Lie.adjointContinuousLinearMap g ξ ∈ 𝔨)
    (h𝔨₁ : ∀ ξ ∈ 𝔨, ∀ x, InfinitesimalAction.fundamental I G I₁ M₁ ξ x ∈
      LinearMap.ker (σ₁.bilinFormAt x))
    (h𝔨₂ : ∀ ξ ∈ 𝔨, ∀ x, InfinitesimalAction.fundamental I G I₂ M₂ ξ x ∈
      LinearMap.ker (σ₂.bilinFormAt x)) {x₁ : M₁} {x₂ : M₂}
    (hker : LinearMap.ker (σ₁.bilinFormAt x₁) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G I₁ M₁).eval x₁))
    (hstab : MulAction.stabilizer G x₁ = MulAction.stabilizer G x₂)
    (A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂)
    (hAK : ∀ g ∈ MulAction.stabilizer G x₁, ∀ v,
      A (mfderiv I₁ I₁ (fun y : M₁ ↦ g • y) x₁ v) = mfderiv I₂ I₂ (fun y : M₂ ↦ g • y) x₂ (A v))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ M₁ ξ x₁) =
      InfinitesimalAction.fundamental I G I₂ M₂ ξ x₂)
    (hA : ∀ v w : TangentSpace I₁ x₁, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M₁ := ContMDiffSMul.continuousSMul (I := I) (I' := I₁) ∞
  set K := MulAction.stabilizer G x₁
  have hx : IsCompact (K : Set G) :=
    (TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const)).isCompact
  -- The stabilizer is a compact Lie group, with the structure of the closed-subgroup theorem.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hx.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I ∞ K G :=
    d.contMDiffSMul
  -- The linear slice: a `K`-invariant complement of the orbit tangent space.
  obtain ⟨V, _, _, hVc, hVK⟩ :=
    exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer (I' := I₁) I hx
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
  exact exists_partialDiffeomorph_of_linearSlice
    (F := (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) hσ₁ hσ₂ hG₁ hG₂ h𝔨 h𝔨₁ h𝔨₂ hker
    rfl (congrArg _ hstab) V.subtypeL Subtype.val_injective hVc hVK A
    (fun k v ↦ hAK k k.property v) hAG hA

end Comparison

end TauCeti.SmoothTwoForm
