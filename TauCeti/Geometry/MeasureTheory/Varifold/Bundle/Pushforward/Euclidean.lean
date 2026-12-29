/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.MeasureTheory.Varifold.BlowUp
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Pushforward.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Restrict
public import TauCeti.Topology.VectorBundle.GrassmannBundle.Trivial
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Convergence
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Trivial

/-!
# Push-forward of varifolds from a manifold to a Euclidean space

Let `M` be a Riemannian manifold, `O ⊆ M` open and `φ` a map from `M` to a Euclidean space `F` which
is `C¹` on `O`, for instance a chart with domain `O`. The **push-forward** `φ_# (V⌞O)` of a varifold
`V` on `M`, restricted to `O`, is

`φ_# (V⌞O) (s) = ∫_{G_k(O)} 1_s(φ y, dφ_y S) J_S φ(y) dV(y, S)`,

the integrand being `0` where `J_S φ(y) = 0`. It is read as a measure on `F × G(F, k)`, the space
that carries the varifolds on `F` in the Euclidean theory. It is the push-forward
`TauCeti.grassmannBundle.pushforward` of the restriction of `V` to `O`, along the bundle map given
by the differentials of `φ` into the trivial bundle with fibre `F`, whose Grassmann bundle is
`F × G(F, k)` (`TauCeti.grassmannBundle.trivialHomeomorph`). The values of `φ` outside `O` play no
role.

## Main declarations

* `TauCeti.grassmannBundle.euclideanJacobian`: the Jacobian `J_S φ(y)` at a point `(y, S)` of
  `G_k(M)`, and `TauCeti.grassmannBundle.euclideanImage`, the pair `(φ y, dφ_y S)`. Both are
  continuous at the planes over `O` (`TauCeti.grassmannBundle.continuousAt_euclideanJacobian`,
  `TauCeti.grassmannBundle.continuousAt_euclideanImage`). The Jacobian is an abbreviation for
  `TauCeti.grassmannBundle.jacobian`, whose lemmas apply to it.
* `TauCeti.grassmannBundle.euclideanJacobian_const_smul`,
  `TauCeti.grassmannBundle.euclideanImage_const_smul`: composing `φ` with a dilation; the lemmas
  `TauCeti.grassmannBundle.euclideanJacobian_sub_const` and
  `TauCeti.grassmannBundle.euclideanImage_sub_const` are the same for a translation.
* `TauCeti.grassmannBundle.eventually_abs_euclideanJacobian_sub_one_lt`: near a point where `dφ` is
  an isometry the Jacobian is close to `1`, uniformly in the plane.
* `TauCeti.grassmannBundle.euclideanPushforward`: the push-forward `φ_# (V⌞O)`.
* `TauCeti.grassmannBundle.lintegral_euclideanPushforward`: integrals against it.
* `TauCeti.grassmannBundle.weight_euclideanPushforward_apply`: its weight.
* `TauCeti.grassmannBundle.euclideanPushforward_lt_top_of_isCompact`,
  `TauCeti.grassmannBundle.tendsto_integral_euclideanPushforward`: finiteness on a compact set and
  convergence of integrals of a test function, when `φ` is proper over that set or over the support
  of the function.
* `TauCeti.grassmannBundle.blowUp_euclideanPushforward`: composing with a dilation of `F`.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), §3.
* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TopologicalSpace Topology
open scoped CompactlySupported ContDiff ENNReal Manifold

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {k : ℕ} {φ : M → F} {O : Set M}

/-! ### The Jacobian and the image of a plane -/

/-- A map to `F`, with values in the open set `⊤` of `F`. -/
private def toTop (φ : M → F) (y : M) : (⊤ : Opens F) :=
  ⟨φ y, Opens.mem_top _⟩

omit [TopologicalSpace M] [InnerProductSpace ℝ F] in
private theorem coe_toTop (φ : M → F) (y : M) : (toTop φ y : F) = φ y :=
  rfl

omit [TopologicalSpace M] [InnerProductSpace ℝ F] in
private theorem preimage_toTop_preimage_val (φ : M → F) (O : Set M) (s : Set F) :
    (fun y : O ↦ toTop φ y) ⁻¹' (Subtype.val ⁻¹' s) = Subtype.val ⁻¹' (φ ⁻¹' s) := by
  ext y
  simp only [mem_preimage, coe_toTop]

variable (I φ) in
/-- The differentials of `φ`, as maps of fibres from the tangent bundle to the trivial bundle. -/
private def fiberDeriv (y : M) : TangentSpace I y →L[ℝ] Trivial (⊤ : Opens F) F (toTop φ y) :=
  mvfderiv I φ y

variable (I φ) in
/-- The **Jacobian** `J_S φ(y)` of a map `φ` from a Riemannian manifold to a Euclidean space along a
`k`-plane `S` of `T_y M`: the factor by which `dφ_y` multiplies `k`-dimensional volume on `S`. -/
abbrev euclideanJacobian (p : grassmannBundle E (TangentSpace I : M → Type _) k) : ℝ :=
  -- With `Trivial F F` in place of `fun _ ↦ F`, the inner product on the fibres is not found when
  -- `F` is a tangent space, and the lemmas on `jacobian` do not apply.
  jacobian (E' := fun _ : F ↦ F) φ (fun y ↦ mvfderiv I φ y) p

private theorem jacobian_fiberDeriv (p : grassmannBundle E (TangentSpace I : M → Type _) k) :
    jacobian (toTop φ) (fiberDeriv I φ) p = euclideanJacobian I φ p := by
  rw [euclideanJacobian, jacobian_def, jacobian_def]
  -- The fibre `Trivial (⊤ : Opens F) F (toTop φ y)` is `F`, and `fiberDeriv I φ y` is
  -- `mvfderiv I φ y`, both by definition.
  rfl

/-- Subtracting a constant from `φ` does not change its Jacobian. -/
@[simp]
theorem euclideanJacobian_sub_const (a : F)
    (p : grassmannBundle E (TangentSpace I : M → Type _) k) :
    euclideanJacobian I (fun y ↦ φ y - a) p = euclideanJacobian I φ p := by
  simp only [jacobian_def, mvfderiv_sub_const]

/-- Composing `φ` with the dilation by `c` multiplies its Jacobian along `k`-planes by `|c| ^ k`. -/
@[simp]
theorem euclideanJacobian_const_smul (c : ℝ)
    (p : grassmannBundle E (TangentSpace I : M → Type _) k) :
    euclideanJacobian I (fun y ↦ c • φ y) p = |c| ^ k * euclideanJacobian I φ p := by
  have hd : mvfderiv I (fun y ↦ c • φ y) p.val.proj = c • mvfderiv I φ p.val.proj :=
    mvfderiv_const_smul_field φ p.val.proj c
  rw [euclideanJacobian, euclideanJacobian, jacobian_def, jacobian_def, hd]
  exact Euclidean.grassmannian.jacobian_smul c _ _

variable [FiniteDimensional ℝ F]

variable (I φ) in
/-- The **image** `(φ y, dφ_y S)` in `F × G(F, k)` of a `k`-plane `S` of `T_y M` along which the
Jacobian of `φ` does not vanish. -/
def euclideanImage (p : {p : grassmannBundle E (TangentSpace I : M → Type _) k //
    euclideanJacobian I φ p ≠ 0}) : (⊤ : Opens F) × Euclidean.grassmannian ℝ F k :=
  trivialHomeomorph (⊤ : Opens F) F k (imagePlane F (toTop φ) (fiberDeriv I φ)
    ⟨p.val, (jacobian_fiberDeriv p.val).trans_ne p.property⟩)

/-- The image of a plane at `y` has base point `φ y`. -/
@[simp]
theorem euclideanImage_fst (p : {p : grassmannBundle E (TangentSpace I : M → Type _) k //
    euclideanJacobian I φ p ≠ 0}) : ((euclideanImage I φ p).1 : F) = φ (proj p.val) := by
  rw [euclideanImage, trivialHomeomorph_apply_fst, proj_imagePlane, coe_toTop]

/-- The image of a plane `S` at `y` is the plane `dφ_y S`. -/
@[simp]
theorem coe_euclideanImage_snd (p : {p : grassmannBundle E (TangentSpace I : M → Type _) k //
    euclideanJacobian I φ p ≠ 0}) : ((euclideanImage I φ p).2 : F →L[ℝ] F) =
      (mvfderiv I φ p.val.val.proj ∘L p.val.val.snd).range.starProjection := by
  rw [euclideanImage, coe_trivialHomeomorph_apply_snd]
  -- The fibre component of the image plane is this projection by definition.
  exact eq_of_heq (TotalSpace.mk.inj (coe_imagePlane_apply _ _ _)).2

/-- Subtracting `a` from `φ` translates the base point of the image of a plane by `-a` and does not
change its direction. -/
theorem euclideanImage_sub_const (a : F)
    (p : {p : grassmannBundle E (TangentSpace I : M → Type _) k //
      euclideanJacobian I (fun y ↦ φ y - a) p ≠ 0}) :
    euclideanImage I (fun y ↦ φ y - a) p =
      (⟨φ (proj p.val) - a, Opens.mem_top _⟩,
        (euclideanImage I φ ⟨p.val, (euclideanJacobian_sub_const a p.val).symm.trans_ne
          p.property⟩).2) := by
  refine Prod.ext (Subtype.ext (euclideanImage_fst p)) (Subtype.ext ?_)
  simp only [coe_euclideanImage_snd, mvfderiv_sub_const]

/-- Composing `φ` with the dilation by `c ≠ 0` dilates the base point of the image of a plane and
does not change its direction. -/
theorem euclideanImage_const_smul {c : ℝ} (hc : c ≠ 0)
    (p : {p : grassmannBundle E (TangentSpace I : M → Type _) k //
      euclideanJacobian I (fun y ↦ c • φ y) p ≠ 0}) :
    euclideanImage I (fun y ↦ c • φ y) p =
      (⟨c • φ (proj p.val), Opens.mem_top _⟩,
        (euclideanImage I φ ⟨p.val, right_ne_zero_of_mul
          ((euclideanJacobian_const_smul c p.val).symm.trans_ne p.property)⟩).2) := by
  refine Prod.ext (Subtype.ext (euclideanImage_fst p)) (Subtype.ext ?_)
  have hd : mvfderiv I (fun y ↦ c • φ y) p.val.val.proj = c • mvfderiv I φ p.val.val.proj :=
    mvfderiv_const_smul_field φ p.val.val.proj c
  have hrange : ((c • mvfderiv I φ p.val.val.proj) ∘L p.val.val.snd).range =
      (mvfderiv I φ p.val.val.proj ∘L p.val.val.snd).range := by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.range_smul _ _ hc]
  simp only [coe_euclideanImage_snd, hd, hrange]

/-! ### The restriction of the differentials to an open set -/

/-- The fibres of the restricted tangent bundle are the tangent spaces, of finite dimension. -/
local instance finiteDimensional_pullback_tangentSpace (y : O) :
    FiniteDimensional ℝ ((ContinuousMap.subtypeVal O *ᵖ (TangentSpace I : M → Type _)) y) :=
  inferInstanceAs (FiniteDimensional ℝ (TangentSpace I (y : M)))

variable (I φ O) in
/-- The differentials of `φ` at the points of `O`, on the restricted tangent bundle. -/
private def restrictDeriv (y : O) :
    (ContinuousMap.subtypeVal O *ᵖ (TangentSpace I : M → Type _)) y →L[ℝ]
      Trivial (⊤ : Opens F) F (toTop φ y) :=
  fiberDeriv I φ y

omit [FiniteDimensional ℝ F] in
private theorem jacobian_restrictDeriv
    (p : grassmannBundle E (ContinuousMap.subtypeVal O *ᵖ (TangentSpace I : M → Type _)) k) :
    jacobian (fun y : O ↦ toTop φ y) (restrictDeriv I φ O) p =
      euclideanJacobian I φ (inclusion E (TangentSpace I : M → Type _) k O p) := by
  -- `coe_inclusion_apply` gives the pair underlying `inclusion p`. The type of its second component
  -- depends on the first, so instead of rewriting, replace `inclusion p` by any `q` with this pair.
  have h : ∀ q : grassmannBundle E (TangentSpace I : M → Type _) k,
      q.val = ⟨(p.val.proj : M), p.val.snd⟩ →
      euclideanJacobian I φ q = jacobian (fun y : O ↦ toTop φ y) (restrictDeriv I φ O) p := by
    rintro ⟨q, hq⟩ rfl
    rw [euclideanJacobian, jacobian_def, jacobian_def]
    -- The fibre of the restricted tangent bundle at `y` is `TangentSpace I (y : M)`, and
    -- `restrictDeriv I φ O y` is `mvfderiv I φ y`, both by definition.
    rfl
  exact (h _ (coe_inclusion_apply O p)).symm

private theorem trivialHomeomorph_imagePlane_restrictDeriv
    (p : {p : grassmannBundle E (ContinuousMap.subtypeVal O *ᵖ (TangentSpace I : M → Type _)) k //
      jacobian (fun y : O ↦ toTop φ y) (restrictDeriv I φ O) p ≠ 0}) :
    trivialHomeomorph (⊤ : Opens F) F k
        (imagePlane F (fun y : O ↦ toTop φ y) (restrictDeriv I φ O) p) =
      euclideanImage I φ ⟨inclusion E (TangentSpace I : M → Type _) k O p.val,
        (jacobian_restrictDeriv p.val).symm.trans_ne p.property⟩ := by
  -- As in `jacobian_restrictDeriv`, replace `inclusion p` by any `q` with the same underlying pair.
  have h : ∀ (q : grassmannBundle E (TangentSpace I : M → Type _) k)
      (hq : euclideanJacobian I φ q ≠ 0), q.val = ⟨(p.val.val.proj : M), p.val.val.snd⟩ →
      trivialHomeomorph (⊤ : Opens F) F k
        (imagePlane F (fun y : O ↦ toTop φ y) (restrictDeriv I φ O) p) =
          euclideanImage I φ ⟨q, hq⟩ := by
    rintro ⟨q, hq⟩ hq' rfl
    rw [euclideanImage]
    congr 1
    refine Subtype.ext ?_
    rw [coe_imagePlane_apply, coe_imagePlane_apply]
    -- The fibre of the restricted tangent bundle at `y` is `TangentSpace I (y : M)`, and
    -- `restrictDeriv I φ O y` is `fiberDeriv I φ y`, both by definition.
    rfl
  exact h _ _ (coe_inclusion_apply O p.val)

variable [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [FiniteDimensional ℝ F] in
private theorem continuousAt_inCoordinates_fiberDeriv {y₀ : M} (hφ : ContMDiffAt I 𝓘(ℝ, F) 1 φ y₀) :
    ContinuousAt (fun y ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) F
      (Trivial (⊤ : Opens F) F) y₀ y (toTop φ y₀) (toTop φ y) (fiberDeriv I φ y)) y₀ := by
  refine hφ.continuousAt_inCoordinates_mfderiv.congr (.of_forall fun y ↦ ?_)
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivial.continuousLinearMapAt_trivializationAt_apply]
  rw [TangentBundle.continuousLinearMapAt_model_space]
  -- What remains of the coordinates of the tangent bundle of `F` is the identity of `F`, and
  -- `fiberDeriv I φ y` is `mfderiv I 𝓘(ℝ, F) φ y` by definition.
  exact ContinuousLinearMap.id_apply _

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [FiniteDimensional ℝ F] in
/-- In the coordinates of the restricted tangent bundle and of the trivial bundle, the differentials
of a map that is `C¹` on the open set `O` are continuous. -/
private theorem continuousAt_inCoordinates_restrictDeriv (hO : IsOpen O)
    (hφ : ContMDiffOn I 𝓘(ℝ, F) 1 φ O) (y₀ : O) :
    ContinuousAt (fun y : O ↦ ContinuousLinearMap.inCoordinates E
      (ContinuousMap.subtypeVal O *ᵖ (TangentSpace I : M → Type _)) F (Trivial (⊤ : Opens F) F)
      y₀ y (toTop φ y₀) (toTop φ y) (restrictDeriv I φ O y)) y₀ := by
  -- `restrictDeriv` is `fiberDeriv` after the identity of the fibres of the restricted bundle.
  let ι (y : O) : (ContinuousMap.subtypeVal O *ᵖ (TangentSpace I : M → Type _)) y →L[ℝ]
      TangentSpace I (y : M) := ContinuousLinearMap.id ℝ (TangentSpace I (y : M))
  -- The trivialization of the restricted bundle at `y₀` is by definition the pullback of that of
  -- the tangent bundle at `(y₀ : M)`, so the coordinates of `v` and of `ι y v` are the same.
  have hι : ContinuousAt (fun y : O ↦ ContinuousLinearMap.inCoordinates E
      (ContinuousMap.subtypeVal O *ᵖ (TangentSpace I : M → Type _)) E (TangentSpace I : M → Type _)
      y₀ y (y₀ : M) (y : M) (ι y)) y₀ :=
    ContinuousLinearMap.continuousAt_inCoordinates_of_trivializationAt_apply
      continuous_subtypeVal.continuousAt (.of_forall fun _ _ ↦ rfl)
  have h := ContinuousAt.inCoordinates_clm_comp (b₁ := id) (b₂ := (Subtype.val : O → M))
    (b₃ := fun y : O ↦ toTop φ y) (ψ := fun y : O ↦ fiberDeriv I φ (y : M)) (ϕ := ι)
    ((continuousAt_inCoordinates_fiberDeriv (hφ.contMDiffAt (hO.mem_nhds y₀.property))).comp
      (f := (Subtype.val : O → M)) continuousAt_subtypeVal) hι continuousAt_subtypeVal
  have hc (y : O) : (fiberDeriv I φ (y : M)).comp (ι y) = restrictDeriv I φ O y :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  simp only [hc] at h
  exact h

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [IsManifold I 1 M] in
private theorem continuous_toTop_comp_val [NormedSpace ℝ F] (hφ : ContMDiffOn I 𝓘(ℝ, F) 1 φ O) :
    Continuous fun y : O ↦ toTop φ y :=
  hφ.continuousOn.domRestrict.subtype_mk _

section JacobianContinuity

variable [T2Space M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Jacobian of a map which is `C¹` on the open set `O` is continuous at the planes over
`O`. -/
theorem continuousAt_euclideanJacobian (hO : IsOpen O) (hφ : ContMDiffOn I 𝓘(ℝ, F) 1 φ O)
    {p : grassmannBundle E (TangentSpace I : M → Type _) k} (hp : proj p ∈ O) :
    ContinuousAt (euclideanJacobian I φ) p := by
  obtain ⟨p, rfl⟩ := (range_inclusion O).ge hp
  rw [← (isOpenEmbedding_inclusion O hO).continuousAt_iff]
  exact ((continuous_jacobian (A := restrictDeriv I φ O) (continuous_toTop_comp_val hφ)
    (continuousAt_inCoordinates_restrictDeriv hO hφ)).congr jacobian_restrictDeriv).continuousAt

/-- The image `(φ y, dφ_y S)` of a plane under a map which is `C¹` on the open set `O` depends
continuously on the plane, at the planes over `O` along which the Jacobian does not vanish. -/
theorem continuousAt_euclideanImage (hO : IsOpen O) (hφ : ContMDiffOn I 𝓘(ℝ, F) 1 φ O)
    {p : {p : grassmannBundle E (TangentSpace I : M → Type _) k // euclideanJacobian I φ p ≠ 0}}
    (hp : proj p.val ∈ O) : ContinuousAt (euclideanImage I φ) p := by
  obtain ⟨p, hJ⟩ := p
  obtain ⟨p, rfl⟩ := (range_inclusion O).ge hp
  have hι := (isOpenEmbedding_inclusion (F := E) (E := (TangentSpace I : M → Type _)) (k := k)
    O hO).restrictPreimage {q | euclideanJacobian I φ q ≠ 0}
  refine (hι.continuousAt_iff (x := ⟨p, hJ⟩)).1 ?_
  have hc := (trivialHomeomorph (⊤ : Opens F) F k).continuous.comp
    (continuous_imagePlane (A := restrictDeriv I φ O) (continuous_toTop_comp_val hφ)
      (continuousAt_inCoordinates_restrictDeriv hO hφ))
  exact ((hc.comp (continuous_subtypeVal.subtype_mk fun q ↦
    (jacobian_restrictDeriv q.val).trans_ne q.property)).congr fun q ↦
      trivialHomeomorph_imagePlane_restrictDeriv _).continuousAt

/-- **The Jacobian is uniformly close to `1` near a point with isometric differential**: if `φ` is
`C¹` at `x` and `dφ_x` is an isometry, then `J_S φ(y) → 1` as `y → x`, uniformly in the `k`-planes
`S` at `y`. -/
theorem eventually_abs_euclideanJacobian_sub_one_lt {x : M} (hφ : ContMDiffAt I 𝓘(ℝ, F) 1 φ x)
    (h : Isometry (mvfderiv I φ x)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ p : grassmannBundle E (TangentSpace I : M → Type _) k, proj p = y →
      |euclideanJacobian I φ p - 1| < ε := by
  obtain ⟨O, hOφ, hO, hxO⟩ :=
    eventually_nhds_iff.1 ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ)
  refine (isProperMap_proj E (TangentSpace I : M → Type _) k).isClosedMap.eventually_nhds_fiber x
    fun p hp ↦ ?_
  have hpx : proj p = x := hp
  have hc := continuousAt_euclideanJacobian (φ := φ) hO
    (fun y hy ↦ (hOφ y hy).contMDiffWithinAt) (p := p) (by rwa [hpx])
  have h₁ : euclideanJacobian I φ p = 1 :=
    jacobian_eq_one_of_isometry (by rwa [← proj_apply, hpx])
  have := hc.tendsto
  rw [h₁] at this
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 this ε hε

end JacobianContinuity

/-! ### The push-forward -/

variable [MeasurableSpace F]

variable (I φ O) in
/-- The **push-forward** `φ_# (V⌞O)` of the part over `O` of a measure `V` on the Grassmann bundle
`G_k(M)`, for instance a `k`-varifold, along a map `φ` from `M` to a Euclidean space `F`: the image
of `J_S φ(y) dV(y, S)`, restricted to the planes at points of `O`, under
`(y, S) ↦ (φ y, dφ_y S)`, read as a measure on `F × G(F, k)`. It is intended for open `O` and maps
that are `C¹` on `O`; for these `TauCeti.grassmannBundle.lintegral_euclideanPushforward` gives the
integrals against it. -/
def euclideanPushforward (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :
    Measure ((⊤ : Opens F) × Euclidean.grassmannian ℝ F k) :=
  (pushforward F (fun y : O ↦ toTop φ y) (restrictDeriv I φ O) (restrictOpens O V)).map
    (trivialHomeomorph (⊤ : Opens F) F k)

variable {V V₁ V₂ : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}

variable (I φ O) in
/-- The push-forward of the zero varifold is zero. -/
@[simp]
theorem euclideanPushforward_zero :
    euclideanPushforward I φ O (0 : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) =
      0 := by
  rw [euclideanPushforward, restrictOpens_zero, pushforward_zero, Measure.map_zero]

variable [T2Space M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [BorelSpace F]

section

variable (hO : IsOpen O) (hφ : ContMDiffOn I 𝓘(ℝ, F) 1 φ O)
include hO hφ

/-- **Integrals against a push-forward** of nonnegative functions:
`∫ Φ d(φ_# (V⌞O)) = ∫_{G_k(O)} J_S φ(y) Φ(φ y, dφ_y S) dV(y, S)`, the integrand being `0` where
`J_S φ(y) = 0`. -/
theorem lintegral_euclideanPushforward {Φ : (⊤ : Opens F) × Euclidean.grassmannian ℝ F k → ℝ≥0∞}
    (hΦ : AEMeasurable Φ (euclideanPushforward I φ O V)) :
    ∫⁻ q, Φ q ∂euclideanPushforward I φ O V =
      ∫⁻ p in proj ⁻¹' O, if h : euclideanJacobian I φ p ≠ 0 then
        ENNReal.ofReal (euclideanJacobian I φ p) * Φ (euclideanImage I φ ⟨p, h⟩) else 0 ∂V := by
  have he := (trivialHomeomorph (⊤ : Opens F) F k).measurable
  rw [euclideanPushforward] at hΦ ⊢
  rw [lintegral_map' hΦ he.aemeasurable, lintegral_pushforward (A := restrictDeriv I φ O)
    (φ := fun q ↦ Φ (trivialHomeomorph (⊤ : Opens F) F k q)) (continuous_toTop_comp_val hφ)
    (continuousAt_inCoordinates_restrictDeriv hO hφ) (hΦ.comp_aemeasurable he.aemeasurable),
    ← map_inclusion_restrictOpens V hO, (measurableEmbedding_inclusion hO).lintegral_map]
  refine lintegral_congr fun p ↦ ?_
  simp only [jacobian_restrictDeriv, trivialHomeomorph_imagePlane_restrictDeriv]

/-- **Integrals against a push-forward** of vector-valued functions:
`∫ Φ d(φ_# (V⌞O)) = ∫_{G_k(O)} J_S φ(y) Φ(φ y, dφ_y S) dV(y, S)`, the integrand being `0` where
`J_S φ(y) = 0`. -/
theorem integral_euclideanPushforward {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : (⊤ : Opens F) × Euclidean.grassmannian ℝ F k → G}
    (hΦ : AEStronglyMeasurable Φ (euclideanPushforward I φ O V)) :
    ∫ q, Φ q ∂euclideanPushforward I φ O V =
      ∫ p in proj ⁻¹' O, if h : euclideanJacobian I φ p ≠ 0 then
        euclideanJacobian I φ p • Φ (euclideanImage I φ ⟨p, h⟩) else 0 ∂V := by
  have he := (trivialHomeomorph (⊤ : Opens F) F k).measurable
  rw [euclideanPushforward] at hΦ ⊢
  rw [integral_map he.aemeasurable hΦ, integral_pushforward (A := restrictDeriv I φ O)
    (φ := fun q ↦ Φ (trivialHomeomorph (⊤ : Opens F) F k q)) (continuous_toTop_comp_val hφ)
    (continuousAt_inCoordinates_restrictDeriv hO hφ) (hΦ.comp_measurable he),
    ← map_inclusion_restrictOpens V hO, (measurableEmbedding_inclusion hO).integral_map]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [jacobian_restrictDeriv, trivialHomeomorph_imagePlane_restrictDeriv]

/-- The push-forward is additive in the varifold. -/
@[simp]
theorem euclideanPushforward_add : euclideanPushforward I φ O (V₁ + V₂) =
    euclideanPushforward I φ O V₁ + euclideanPushforward I φ O V₂ := by
  rw [euclideanPushforward, restrictOpens_add _ _ hO, pushforward_add (A := restrictDeriv I φ O)
    (continuous_toTop_comp_val hφ) (continuousAt_inCoordinates_restrictDeriv hO hφ),
    Measure.map_add _ _ (trivialHomeomorph (⊤ : Opens F) F k).measurable,
    ← euclideanPushforward, ← euclideanPushforward]

omit [T2Space M] in
/-- The push-forward commutes with multiplication by a constant. -/
@[simp]
theorem euclideanPushforward_smul (c : ℝ≥0∞) :
    euclideanPushforward I φ O (c • V) = c • euclideanPushforward I φ O V := by
  rw [euclideanPushforward, restrictOpens_smul, pushforward_smul (A := restrictDeriv I φ O)
    (continuous_toTop_comp_val hφ) (continuousAt_inCoordinates_restrictDeriv hO hφ),
    Measure.map_smul _ (trivialHomeomorph (⊤ : Opens F) F k).measurable.aemeasurable,
    ← euclideanPushforward]

/-- **Restriction**: `(φ_# (V⌞O))⌞s = φ_# ((V⌞φ⁻¹ s)⌞O)`. -/
theorem euclideanPushforward_restrict {s : Set F} (hs : MeasurableSet s) :
    euclideanPushforward I φ O (V.restrict (proj ⁻¹' (φ ⁻¹' s))) =
      (euclideanPushforward I φ O V).restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' s)) := by
  have he := (trivialHomeomorph (⊤ : Opens F) F k).measurable
  have hs' : MeasurableSet (Subtype.val ⁻¹' s : Set (⊤ : Opens F)) := measurable_subtypeVal hs
  rw [euclideanPushforward, restrictOpens_restrict _ hO, ← preimage_toTop_preimage_val,
    pushforward_restrict (A := restrictDeriv I φ O) (continuous_toTop_comp_val hφ)
      (continuousAt_inCoordinates_restrictDeriv hO hφ) hs',
    euclideanPushforward, Measure.restrict_map he (measurable_fst hs'),
    preimage_trivialHomeomorph_preimage_fst]

/-- The push-forward of the part of `V` over an open subset of `O` is the push-forward of the
restriction of `V` to the planes over that subset. -/
theorem euclideanPushforward_of_subset {O' : Set M} (hO' : IsOpen O') (h : O' ⊆ O) :
    euclideanPushforward I φ O' V = euclideanPushforward I φ O (V.restrict (proj ⁻¹' O')) := by
  refine Measure.ext_of_lintegral _ fun Φ hΦ ↦ ?_
  rw [lintegral_euclideanPushforward hO' (hφ.mono h) hΦ.aemeasurable,
    lintegral_euclideanPushforward hO hφ hΦ.aemeasurable,
    Measure.restrict_restrict (hO.preimage continuous_proj).measurableSet,
    ← preimage_inter, inter_eq_right.2 h]

/-! ### Weight -/

/-- **Weight formula**: `‖φ_# (V⌞O)‖(s)` is the integral of `J_S φ(y)` over the planes at the points
`y ∈ O` with `φ y ∈ s`. -/
theorem weight_euclideanPushforward_apply {s : Set F} (hs : MeasurableSet s) :
    Euclidean.weight (euclideanPushforward I φ O V) s =
      ∫⁻ p in proj ⁻¹' (O ∩ φ ⁻¹' s), ENNReal.ofReal (euclideanJacobian I φ p) ∂V := by
  have hs' : MeasurableSet (Subtype.val ⁻¹' s : Set (⊤ : Opens F)) := measurable_subtypeVal hs
  have hset : inclusion E (TangentSpace I : M → Type _) k O ⁻¹' (proj ⁻¹' (φ ⁻¹' s)) =
      proj ⁻¹' ((fun y : O ↦ toTop φ y) ⁻¹' (Subtype.val ⁻¹' s)) := by
    rw [preimage_toTop_preimage_val, preimage_inclusion_preimage_proj]
  -- The weight as an integral over the restricted bundle, from the formula for bundle maps.
  have hweight : Euclidean.weight (euclideanPushforward I φ O V) s =
      ∫⁻ p in inclusion E (TangentSpace I : M → Type _) k O ⁻¹' (proj ⁻¹' (φ ⁻¹' s)),
        ENNReal.ofReal (euclideanJacobian I φ (inclusion E (TangentSpace I : M → Type _) k O p))
          ∂restrictOpens O V := by
    rw [Euclidean.weight_apply hs, euclideanPushforward,
      (trivialHomeomorph (⊤ : Opens F) F k).measurableEmbedding.map_apply,
      preimage_trivialHomeomorph_preimage_fst, ← weight_apply hs',
      weight_pushforward_apply (A := restrictDeriv I φ O) (continuous_toTop_comp_val hφ)
        (continuousAt_inCoordinates_restrictDeriv hO hφ) hs', hset]
    simp only [jacobian_restrictDeriv]
  -- The inclusion of the restricted bundle carries this to an integral over the planes over `O`.
  have hrestrict : V.restrict (proj ⁻¹' (O ∩ φ ⁻¹' s)) =
      ((restrictOpens O V).map (inclusion E (TangentSpace I : M → Type _) k O)).restrict
        (proj ⁻¹' (φ ⁻¹' s)) := by
    rw [map_inclusion_restrictOpens V hO,
      Measure.restrict_restrict' (hO.preimage continuous_proj).measurableSet,
      inter_comm (proj ⁻¹' (φ ⁻¹' s)) (proj ⁻¹' O), preimage_inter]
  rw [hweight, hrestrict, (measurableEmbedding_inclusion hO).restrict_map,
    (measurableEmbedding_inclusion hO).lintegral_map]

/-! ### Dilations -/

/-- **Composition with a dilation**: for `r > 0`, the dilation of `φ_# (V⌞O)` by
`η(z) = r⁻¹ (z - x)` is the push-forward `(η ∘ φ)_# (V⌞O)`. -/
theorem blowUp_euclideanPushforward (x : F) {r : ℝ} (hr : 0 < r) :
    Euclidean.blowUp (euclideanPushforward I φ O V) x r =
      euclideanPushforward I (fun y ↦ r⁻¹ • (φ y - x)) O V := by
  have hφ' : ContMDiffOn I 𝓘(ℝ, F) 1 (fun y ↦ r⁻¹ • (φ y - x)) O :=
    (contDiff_id.sub contDiff_const |>.const_smul r⁻¹).contMDiff.comp_contMDiffOn hφ
  refine Measure.ext_of_lintegral _ fun Φ hΦ ↦ ?_
  have hr' := inv_ne_zero hr.ne'
  have hm : Measurable fun q : (⊤ : Opens F) × Euclidean.grassmannian ℝ F k ↦
      Φ (⟨r⁻¹ • ((q.1 : F) - x), Opens.mem_top _⟩, q.2) := by
    refine hΦ.comp (Measurable.prodMk (Measurable.subtype_mk ?_) measurable_snd)
    exact ((measurable_subtypeVal.comp measurable_fst).sub_const x).const_smul r⁻¹
  rw [Euclidean.lintegral_blowUp hr.ne', lintegral_euclideanPushforward hO hφ hm.aemeasurable,
    lintegral_euclideanPushforward hO hφ' hΦ.aemeasurable,
    ← lintegral_const_mul' _ _ (by simp [hr])]
  refine setLIntegral_congr_fun (hO.preimage continuous_proj).measurableSet fun p _ ↦ ?_
  have hJ : euclideanJacobian I (fun y ↦ r⁻¹ • (φ y - x)) p =
      r⁻¹ ^ k * euclideanJacobian I φ p := by
    rw [euclideanJacobian_const_smul, euclideanJacobian_sub_const, abs_of_pos (inv_pos.2 hr)]
  by_cases h : euclideanJacobian I φ p = 0
  · simp [hJ, h]
  have h' : euclideanJacobian I (fun y ↦ r⁻¹ • (φ y - x)) p ≠ 0 := by
    rw [hJ]
    exact mul_ne_zero (pow_ne_zero _ hr') h
  have himage : euclideanImage I (fun y ↦ r⁻¹ • (φ y - x)) ⟨p, h'⟩ =
      (⟨r⁻¹ • (((euclideanImage I φ ⟨p, h⟩).1 : F) - x), Opens.mem_top _⟩,
        (euclideanImage I φ ⟨p, h⟩).2) := by
    rw [euclideanImage_const_smul hr', euclideanImage_sub_const, euclideanImage_fst]
  rw [dite_eq_left h, dite_eq_left h', himage, hJ, ENNReal.ofReal_mul (by positivity), mul_assoc,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hr]

end

/-- The push-forward depends only on the values of the map on the open set `O`. -/
theorem euclideanPushforward_congr (hO : IsOpen O) (hφ : ContMDiffOn I 𝓘(ℝ, F) 1 φ O) {ψ : M → F}
    (h : EqOn φ ψ O) : euclideanPushforward I φ O V = euclideanPushforward I ψ O V := by
  refine Measure.ext_of_lintegral _ fun Φ hΦ ↦ ?_
  rw [lintegral_euclideanPushforward hO hφ hΦ.aemeasurable, lintegral_euclideanPushforward hO
    (hφ.congr h.symm) hΦ.aemeasurable]
  refine setLIntegral_congr_fun (hO.preimage continuous_proj).measurableSet fun p hp ↦ ?_
  have hp' : p.val.proj ∈ O := by rwa [← proj_apply]
  have hd : mvfderiv I φ p.val.proj = mvfderiv I ψ p.val.proj :=
    (h.eventuallyEq_of_mem (hO.mem_nhds hp')).mvfderiv_eq
  have hJ : euclideanJacobian I φ p = euclideanJacobian I ψ p := by
    rw [euclideanJacobian, euclideanJacobian, jacobian_def, jacobian_def, hd]
  by_cases h₀ : euclideanJacobian I φ p = 0
  · simp [h₀, hJ.symm.trans h₀]
  have h₀' := hJ.symm.trans_ne h₀
  have himage : euclideanImage I φ ⟨p, h₀⟩ = euclideanImage I ψ ⟨p, h₀'⟩ := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [euclideanImage_fst, h hp]
    · simp only [coe_euclideanImage_snd, hd]
  rw [dite_eq_left h₀, dite_eq_left h₀', himage, hJ]

/-! ### Local finiteness and convergence -/

omit [T2Space M] [MeasurableSpace F] [BorelSpace F] in
private theorem isCompact_preimage_toTop
    {K : Set ((⊤ : Opens F) × Euclidean.grassmannian ℝ F k)}
    (h : IsCompact (O ∩ φ ⁻¹' ((fun q ↦ (q.1 : F)) '' K))) :
    IsCompact ((fun y : O ↦ toTop φ y) ⁻¹'
      (proj '' (trivialHomeomorph (⊤ : Opens F) F k ⁻¹' K))) := by
  rw [image_proj_preimage_trivialHomeomorph, Topology.IsInducing.subtypeVal.isCompact_iff]
  convert h using 1
  ext y
  simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
    mem_inter_iff]
  constructor
  · rintro ⟨hy, q, hq, hqy⟩
    exact ⟨hy, q, hq, congrArg Subtype.val hqy⟩
  · rintro ⟨hy, q, hq, hqy⟩
    exact ⟨hy, q, hq, Subtype.ext hqy⟩

variable [HereditarilyLindelofSpace O]

/-- The push-forward of a varifold gives finite measure to a compact set `K` of pairs, provided that
the points `y ∈ O` for which `φ y` is a base point of `K` form a compact set. -/
theorem euclideanPushforward_lt_top_of_isCompact [IsFiniteMeasureOnCompacts V] (hO : IsOpen O)
    (hφ : ContMDiffOn I 𝓘(ℝ, F) 1 φ O) {K : Set ((⊤ : Opens F) × Euclidean.grassmannian ℝ F k)}
    (hK : IsCompact K) (h : IsCompact (O ∩ φ ⁻¹' ((fun q ↦ (q.1 : F)) '' K))) :
    euclideanPushforward I φ O V K < ⊤ := by
  let _ : MeasurableSpace O := borel O
  have : BorelSpace O := ⟨rfl⟩
  let e := trivialHomeomorph (⊤ : Opens F) F k
  have := isFiniteMeasureOnCompacts_restrictOpens V hO
  rw [euclideanPushforward, e.measurableEmbedding.map_apply]
  exact pushforward_lt_top_of_isCompact (A := restrictDeriv I φ O) (continuous_toTop_comp_val hφ)
    (continuousAt_inCoordinates_restrictDeriv hO hφ) (e.isCompact_preimage.2 hK)
    ((isCompact_preimage_toTop h).inter_right Measure.isClosed_support)

/-- **Continuity of the push-forward under varifold convergence.** If `V_n → V` as varifolds on
`M`, then `∫ f d(φ_# (V_n⌞O)) → ∫ f d(φ_# (V⌞O))` for every compactly supported continuous function
`f` on `F × G(F, k)` such that the points `y ∈ O` for which `φ y` is a base point of the support of
`f` form a compact set. -/
theorem tendsto_integral_euclideanPushforward
    {V : ℕ → Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}
    {V₀ : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)} (hV : VarifoldTendsto V V₀)
    (hO : IsOpen O) (hφ : ContMDiffOn I 𝓘(ℝ, F) 1 φ O)
    (f : C_c((⊤ : Opens F) × Euclidean.grassmannian ℝ F k, ℝ))
    (h : IsCompact (O ∩ φ ⁻¹' ((fun q ↦ (q.1 : F)) '' tsupport f))) :
    Tendsto (fun n ↦ ∫ q, f q ∂euclideanPushforward I φ O (V n)) atTop
      (𝓝 (∫ q, f q ∂euclideanPushforward I φ O V₀)) := by
  let _ : MeasurableSpace O := borel O
  have : BorelSpace O := ⟨rfl⟩
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have := hO.locallyCompactSpace
  let e := trivialHomeomorph (⊤ : Opens F) F k
  let g : C_c(grassmannBundle F (Trivial (⊤ : Opens F) F) k, ℝ) :=
    f.comp e.toCocompactMap
  have hg : tsupport g = e ⁻¹' tsupport f := tsupport_comp_eq_preimage f e
  simp only [euclideanPushforward]
  simp_rw [(trivialHomeomorph (⊤ : Opens F) F k).measurableEmbedding.integral_map]
  exact tendsto_integral_pushforward (A := restrictDeriv I φ O) (continuous_toTop_comp_val hφ)
    (continuousAt_inCoordinates_restrictDeriv hO hφ) (hV.grassmannBundle_restrictOpens hO) g
    (C := univ) (by rw [inter_univ, hg]; exact isCompact_preimage_toTop h)
    (fun _ ↦ subset_univ _) (subset_univ _)

end TauCeti.grassmannBundle
