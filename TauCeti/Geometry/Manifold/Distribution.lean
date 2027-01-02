/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import TauCeti.Topology.VectorBundle.Subbundle
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Smul
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Tangent distributions and involutivity

A *distribution* on a manifold `M` assigns to every point `x` a linear subspace `D x` of the
tangent space `T_x M`. It is a `C^n` distribution of rank `k` when near every point it is spanned
by `k` vector fields of class `C^n` whose values are linearly independent, that is, when it admits
`C^n` local frames. It is *involutive* when the Lie bracket of two vector fields tangent to `D` is
again tangent to `D`. Involutivity is the hypothesis of the Frobenius theorem, which is not proved
here: on a real manifold modelled on a finite-dimensional space, it makes an involutive smooth
distribution the tangent field of a foliation.

The distribution is recorded as the family of subspaces `D : Π x, Submodule 𝕜 (TangentSpace I x)`,
while its regularity and involutivity are predicates on that family.

## Main definitions

* `TauCeti.distributionModelFiber`: a tangent-space fibre of a distribution on a normed space,
  transported to the model vector space.
* `TauCeti.IsDistributionFrameOn I n D X U`: the vector fields `X i` form a `C^n` local frame of
  `D` on `U`.
* `TauCeti.IsContMDiffDistribution I n k D`: `D` is a `C^n` distribution of rank `k`.
* `TauCeti.IsInvolutiveDistribution I D`: `D` is involutive.
* `TauCeti.IsInvolutiveDistributionOn I D s`: `D` is involutive on `s`.
* `TauCeti.standardContactDistribution 𝕜`: the kernel of `dz - x dy` on `𝕜³`.

## Main results

* `TauCeti.IsDistributionFrameOn.isSubbundleFrameOn`: a `C^n` local frame of `D` is a continuous
  local frame of `D` as a family of subspaces of the tangent bundle, in the sense of
  `TauCeti.IsSubbundleFrameOn`.
* `TauCeti.isDistributionFrameOn_top_iff`: local frames of the whole tangent bundle, in the sense
  of `IsLocalFrameOn`, are the local frames of the distribution `⊤`.
* `TauCeti.IsContMDiffDistribution.finrank_eq`: a distribution of rank `k` has `k`-dimensional
  fibres.
* `TauCeti.IsContMDiffDistribution.exists_contMDiffOn_apply_eq`: every vector of `D x` extends to a
  `C^n` vector field tangent to `D` near `x`.
* `TauCeti.isContMDiffDistribution_top` and `TauCeti.isInvolutiveDistribution_top`: the whole
  tangent bundle is a `C^n` involutive distribution.
* `TauCeti.isContMDiffDistribution_bot`: the zero distribution is a `C^n` distribution of rank `0`.
* `TauCeti.IsInvolutiveDistribution.isInvolutiveDistributionOn`: an involutive distribution is
  involutive on every set.
* `TauCeti.isInvolutiveDistributionOn_of_locally_isInvolutiveDistributionOn` and
  `TauCeti.isInvolutiveDistribution_of_locally_isInvolutiveDistributionOn`: involutivity is a local
  property.
* `TauCeti.mlieBracket_sum_smul_mem`: if vector fields differentiable at `x` have values and
  pairwise Lie brackets at `x` in a subspace `D` of the tangent space there, then so does the Lie
  bracket of any two of their combinations with coefficients differentiable at `x`. This is the
  computation behind the frame criterion for involutivity.
* `TauCeti.isInvolutiveDistribution_of_finrank_eq_one`: every family of lines in the tangent spaces
  is involutive. The pointwise statement is `TauCeti.mlieBracket_mem_of_finrank_eq_one`.
* `TauCeti.isContMDiffDistribution_span_singleton`: a nowhere vanishing `C^n` vector field spans a
  `C^n` distribution of rank one. Conversely
  (`TauCeti.IsContMDiffDistribution.exists_span_singleton_eq`), a `C^n` distribution of rank one is
  spanned near each point by one `C^n` vector field without zeros there.
* `TauCeti.isContMDiffDistribution_const` and `TauCeti.isInvolutiveDistribution_const`: a fixed
  finite-dimensional (respectively closed) subspace `S` of a normed space `E`, taken at every
  point, is a `C^n` (respectively involutive) distribution on `E`.
* `TauCeti.lieBracket_standardContactFrame` and
  `TauCeti.not_isInvolutiveDistribution_standardContactDistribution`: the frame fields `∂_x` and
  `∂_y + x ∂_z` of the standard contact distribution have Lie bracket `∂_z`, so this smooth
  distribution of rank two is not involutive.

## Implementation notes

Involutivity quantifies over vector fields that are only differentiable on the open set where they
are tangent to `D`: one derivative is all the Lie bracket uses. Every `C^n` vector field with
`1 ≤ n` is among them, so an involutive distribution in this sense satisfies the usual condition on
smooth local sections.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 19
  (distributions, local frames, involutivity, and the Frobenius theorem).
* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 1.
-/

public section

noncomputable section

open Set Filter Function Module Bundle VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n m : ℕ∞ω} {k : ℕ} {ι : Type*}

section ModelFiber

/-- The fibre of a distribution on a normed space, transported from the tangent space to the model
vector space by its canonical identification. -/
noncomputable def distributionModelFiber
    (D : (x : E) → Submodule 𝕜 (TangentSpace 𝓘(𝕜, E) x)) (p : E) : Submodule 𝕜 E :=
  (D p).map (NormedSpace.fromTangentSpace (𝕜 := 𝕜) p).toLinearMap

/-- Membership in `distributionModelFiber`, expressed in the original tangent-space fibre. -/
@[simp]
theorem mem_distributionModelFiber
    {D : (x : E) → Submodule 𝕜 (TangentSpace 𝓘(𝕜, E) x)} {p v : E} :
    v ∈ distributionModelFiber D p ↔
      (NormedSpace.fromTangentSpace (𝕜 := 𝕜) p).symm v ∈ D p := by
  unfold distributionModelFiber
  convert Submodule.mem_map_equiv (p := D p)
    (e := (NormedSpace.fromTangentSpace (𝕜 := 𝕜) p).toLinearEquiv) (x := v) using 1
  rfl

/-- On a normed space, transporting a distribution fibre through the canonical tangent-model
identification leaves the submodule unchanged. -/
theorem distributionModelFiber_eq
    {D : (x : E) → Submodule 𝕜 (TangentSpace 𝓘(𝕜, E) x)} (p : E) :
    distributionModelFiber D p = D p := by
  -- Mathlib's canonical tangent-model identification is definitionally the identity linear map.
  unfold distributionModelFiber
  exact Submodule.map_id (D p)

end ModelFiber

section Frame

variable (I n) in
/-- The vector fields `X i` form a `C^n` local frame of the distribution `D` on the set `U`: each
`X i` is `C^n` on `U`, and at every point `x` of `U` the values `X i x` form a basis of `D x`. -/
structure IsDistributionFrameOn (D : Π x : M, Submodule 𝕜 (TangentSpace I x))
    (X : ι → Π x : M, TangentSpace I x) (U : Set M) : Prop where
  /-- Each member of the frame is a `C^n` vector field on `U`. -/
  contMDiffOn (i : ι) : CMDiff[U] n (T% (X i))
  /-- The values of the frame at a point of `U` are linearly independent. -/
  linearIndependent {x : M} (hx : x ∈ U) : LinearIndependent 𝕜 (X · x)
  /-- The values of the frame at a point of `U` span the subspace of the distribution there. -/
  span_eq {x : M} (hx : x ∈ U) : Submodule.span 𝕜 (range (X · x)) = D x

namespace IsDistributionFrameOn

variable {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} {X : ι → Π x : M, TangentSpace I x}
  {U U' : Set M}

/-- A local frame of `D` on `U` is a local frame of `D` on every subset of `U`. -/
theorem mono (hX : IsDistributionFrameOn I n D X U) (hU : U' ⊆ U) :
    IsDistributionFrameOn I n D X U' where
  contMDiffOn i := (hX.contMDiffOn i).mono hU
  linearIndependent hx := hX.linearIndependent (hU hx)
  span_eq hx := hX.span_eq (hU hx)

/-- A `C^n` local frame is a `C^m` local frame for every `m ≤ n`. -/
theorem of_le (hX : IsDistributionFrameOn I n D X U) (hmn : m ≤ n) :
    IsDistributionFrameOn I m D X U where
  contMDiffOn i := (hX.contMDiffOn i).of_le hmn
  linearIndependent := hX.linearIndependent
  span_eq := hX.span_eq

/-- A `C^n` local frame of `D` is a continuous local frame of `D`, viewed as a family of subspaces
of the fibres of the tangent bundle. Its algebraic consequences, such as the basis of each fibre
`hX.isSubbundleFrameOn.basis`, are those of `TauCeti.IsSubbundleFrameOn`. -/
theorem isSubbundleFrameOn (hX : IsDistributionFrameOn I n D X U) :
    IsSubbundleFrameOn E D X U where
  continuousOn i := (hX.contMDiffOn i).continuousOn
  linearIndependent := hX.linearIndependent
  span_eq := hX.span_eq

/-- The operator of a `C^n` distribution frame, read in the tangent-bundle trivialization at
`x`, is `C^n` where both the frame and the trivialization are defined. -/
theorem contMDiffOn_trivOperator [Fintype ι] [IsManifold I (n + 1) M]
    (hX : IsDistributionFrameOn I n D X U) (x : M) :
    ContMDiffOn I 𝓘(𝕜, (ι → 𝕜) →L[𝕜] E) n
      (IsSubbundleFrameOn.trivOperator 𝕜 E X x)
      (U ∩ (trivializationAt E (TangentSpace I) x).baseSet) := by
  let : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) x
  have heq : IsSubbundleFrameOn.trivOperator 𝕜 E X x = fun y ↦
      ∑ i, ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 (ι → 𝕜) E
        (ContinuousLinearMap.proj i) (e ⟨y, X i y⟩).2 :=
    funext fun y ↦ IsSubbundleFrameOn.trivOperator_eq_sum (𝕜 := 𝕜) (F := E) (X := X) x y
  rw [heq]
  apply contMDiffOn_finsetSum
  intro i _
  exact (ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 (ι → 𝕜) E
    (ContinuousLinearMap.proj i)).contMDiff.comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn
        (e.contMDiffOn.comp ((hX.contMDiffOn i).mono inter_subset_left)
          (fun y hy ↦ e.mem_source.mpr hy.2)))

/-- A `C^n` local frame `X` of a distribution on a normed space `V`, on a set `U`, gives a
`C^n` family of continuous linear maps `Φ p : (ι → 𝕜) →L[𝕜] V`, namely `c ↦ ∑ i, c i • X i p`,
which on `U` is injective with range `D p`. -/
theorem exists_contDiffOn_clm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] {ι : Type*} [Fintype ι] {n : ℕ∞ω} {D : V → Submodule 𝕜 V}
    {X : ι → V → V} {U : Set V} (hX : IsDistributionFrameOn 𝓘(𝕜, V) n D X U) :
    ∃ Φ : V → (ι → 𝕜) →L[𝕜] V, ContDiffOn 𝕜 n Φ U ∧
      ∀ p ∈ U, Injective (Φ p) ∧ LinearMap.range (Φ p : (ι → 𝕜) →ₗ[𝕜] V) = D p := by
  classical
  refine ⟨fun p ↦ ∑ i, (ContinuousLinearMap.proj i).smulRight (X i p), ?_, fun p hp ↦ ?_⟩
  · exact ContDiffOn.sum fun i _ ↦ contDiffOn_const.smulRight
      (contMDiffOn_vectorSpace_iff_contDiffOn.1 (hX.contMDiffOn i))
  · -- As a linear map, `Φ p` is the linear combination map of the frame at `p`.
    have hΦ : ((∑ i, (ContinuousLinearMap.proj i).smulRight (X i p) : (ι → 𝕜) →L[𝕜] V) :
        (ι → 𝕜) →ₗ[𝕜] V) = Fintype.linearCombination 𝕜 (X · p) := by
      ext c
      simp [Fintype.linearCombination_apply]
    beta_reduce
    rw [← ContinuousLinearMap.coe_coe, hΦ, Fintype.range_linearCombination]
    exact ⟨linearIndependent_iff_injective_fintypeLinearCombination.1 (hX.linearIndependent hp),
      hX.span_eq hp⟩

end IsDistributionFrameOn

/-- The local frames of the distribution `⊤` are exactly the local frames of the tangent bundle. -/
theorem isDistributionFrameOn_top_iff {X : ι → Π x : M, TangentSpace I x} {U : Set M} :
    IsDistributionFrameOn I n (fun _ ↦ ⊤) X U ↔ IsLocalFrameOn I E n X U :=
  ⟨fun hX ↦ ⟨hX.linearIndependent, fun hx ↦ (hX.span_eq hx).ge, hX.contMDiffOn⟩,
    fun hX ↦ ⟨hX.contMDiffOn, hX.linearIndependent, fun hx ↦ top_le_iff.mp (hX.generating hx)⟩⟩

end Frame

section ContMDiff

variable (I n k) in
/-- `D` is a `C^n` distribution of rank `k`: every point has an open neighbourhood on which `D` has
a `C^n` local frame of `k` vector fields. -/
def IsContMDiffDistribution (D : Π x : M, Submodule 𝕜 (TangentSpace I x)) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ X : Fin k → Π y : M, TangentSpace I y, IsDistributionFrameOn I n D X U

variable {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}

/-- The defining property of a `C^n` distribution of rank `k`. -/
theorem isContMDiffDistribution_iff : IsContMDiffDistribution I n k D ↔
    ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ X : Fin k → Π y : M, TangentSpace I y, IsDistributionFrameOn I n D X U :=
  Iff.rfl

/-- A distribution has rank `k` and class `C^n` as soon as every point has a neighbourhood, not
necessarily open, on which it has a `C^n` local frame of `k` vector fields. -/
theorem IsContMDiffDistribution.of_mem_nhds
    (h : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ X : Fin k → Π y : M, TangentSpace I y,
      IsDistributionFrameOn I n D X U) :
    IsContMDiffDistribution I n k D := fun x ↦ by
  obtain ⟨U, hU, X, hX⟩ := h x
  exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU, X,
    hX.mono interior_subset⟩

/-- Every vector of `D x`, for a `C^n` distribution `D`, is the value at `x` of a vector field which
is `C^n` and tangent to `D` on an open neighbourhood of `x`. -/
theorem IsContMDiffDistribution.exists_contMDiffOn_apply_eq (hD : IsContMDiffDistribution I n k D)
    {x : M} (v : D x) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Π y : M, TangentSpace I y,
      CMDiff[U] n (T% V) ∧ (∀ y ∈ U, V y ∈ D y) ∧ V x = v := by
  obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.mp hD x
  let hF := hX.isSubbundleFrameOn
  exact ⟨U, hU, hxU, hF.extend hxU v, hF.contMDiffOn_extend hX.contMDiffOn hxU v,
    fun _ hy ↦ hF.extend_mem hxU v hy, hF.extend_apply_self hxU v⟩

/-- A distribution with a global `C^n` frame of `k` vector fields is a `C^n` distribution of
rank `k`. -/
theorem IsDistributionFrameOn.isContMDiffDistribution {X : Fin k → Π x : M, TangentSpace I x}
    (hX : IsDistributionFrameOn I n D X univ) : IsContMDiffDistribution I n k D := fun x ↦
  ⟨univ, isOpen_univ, mem_univ x, X, hX⟩

/-- A distribution of rank `k` has `k`-dimensional subspaces. -/
theorem IsContMDiffDistribution.finrank_eq (hD : IsContMDiffDistribution I n k D) (x : M) :
    finrank 𝕜 (D x) = k := by
  obtain ⟨U, -, hx, X, hX⟩ := hD x
  simpa using hX.isSubbundleFrameOn.finrank_eq hx

/-- A `C^n` distribution is a `C^m` distribution for every `m ≤ n`. -/
theorem IsContMDiffDistribution.of_le (hD : IsContMDiffDistribution I n k D) (hmn : m ≤ n) :
    IsContMDiffDistribution I m k D := fun x ↦ by
  obtain ⟨U, hU, hx, X, hX⟩ := hD x
  exact ⟨U, hU, hx, X, hX.of_le hmn⟩

/-- The zero distribution is a `C^n` distribution of rank `0`: the empty family is a global frame
of it. -/
theorem isContMDiffDistribution_bot : IsContMDiffDistribution I n 0 (fun _ : M ↦ ⊥) :=
  IsDistributionFrameOn.isContMDiffDistribution (X := finZeroElim)
    ⟨fun i ↦ i.elim0, fun _ ↦ linearIndependent_empty_type, fun _ ↦ by simp⟩

/-- On a manifold modelled on a finite-dimensional space, the whole tangent bundle is a `C^n`
distribution whose rank is the dimension. The local frames are those of the trivializations of the
tangent bundle. -/
theorem isContMDiffDistribution_top [FiniteDimensional 𝕜 E] [IsManifold I (n + 1) M] :
    IsContMDiffDistribution I n (finrank 𝕜 E) (fun _ : M ↦ ⊤) := fun x ↦ by
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  exact ⟨e.baseSet, e.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x,
    e.localFrame (Module.finBasis 𝕜 E), isDistributionFrameOn_top_iff.mpr
      (e.isLocalFrameOn_localFrame_baseSet I n (Module.finBasis 𝕜 E))⟩

/-- A finite-dimensional subspace `S` of `E`, taken at every point of `E`, is a `C^n` distribution
on `E` whose rank is the dimension of `S`. Its local frames are constant. -/
theorem isContMDiffDistribution_const (S : Submodule 𝕜 E) [FiniteDimensional 𝕜 S] :
    IsContMDiffDistribution 𝓘(𝕜, E) n (finrank 𝕜 S) (fun _ : E ↦ S) := by
  let b := Module.finBasis 𝕜 S
  refine IsDistributionFrameOn.isContMDiffDistribution (X := fun i _ ↦ (b i : E))
    ⟨fun i ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const
  · exact b.linearIndependent.map' S.subtype S.ker_subtype
  · have hspan : Submodule.span 𝕜 (range fun i ↦ (b i : E)) = S := by
      have hrange : (range fun i ↦ (b i : E)) = S.subtype '' range b := range_comp S.subtype b
      rw [hrange, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    -- The tangent spaces of the model space `E` are `E` itself, by definition.
    exact hspan

/-- **A nowhere vanishing vector field spans a line field.** The lines `𝕜 ∙ X x` spanned by a
`C^n` vector field `X` with no zeros form a `C^n` distribution of rank one, with global frame
`X`. -/
theorem isContMDiffDistribution_span_singleton {X : Π x : M, TangentSpace I x}
    (hX : CMDiff n (T% X)) (hX₀ : ∀ x, X x ≠ 0) :
    IsContMDiffDistribution I n 1 fun x ↦ 𝕜 ∙ X x :=
  IsDistributionFrameOn.isContMDiffDistribution (X := fun _ ↦ X)
    ⟨fun _ ↦ hX.contMDiffOn, fun _ ↦ linearIndependent_unique_iff.mpr (hX₀ _),
      fun _ ↦ by rw [range_const]⟩

/-- **A line field is locally spanned by one vector field.** A `C^n` distribution of rank one is
spanned near each point by a single vector field, `C^n` and nonzero there. This is the local
converse of `TauCeti.isContMDiffDistribution_span_singleton`. -/
theorem IsContMDiffDistribution.exists_span_singleton_eq (hD : IsContMDiffDistribution I n 1 D)
    (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ X : Π y : M, TangentSpace I y,
      CMDiff[U] n (T% X) ∧ ∀ y ∈ U, D y = 𝕜 ∙ X y ∧ X y ≠ 0 := by
  obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.1 hD x
  refine ⟨U, hU, hxU, X 0, hX.contMDiffOn 0,
    fun y hy ↦ ⟨?_, (hX.linearIndependent hy).ne_zero 0⟩⟩
  rw [← hX.span_eq hy, range_unique, Fin.default_eq_zero]

end ContMDiff

section Involutive

variable (I) in
/-- `D` is involutive: whenever two vector fields are differentiable and tangent to `D` on an open
set `U`, their Lie bracket is tangent to `D` on `U`. -/
def IsInvolutiveDistribution (D : Π x : M, Submodule 𝕜 (TangentSpace I x)) : Prop :=
  ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
    MDiff[U] (T% V) → MDiff[U] (T% W) → (∀ x ∈ U, V x ∈ D x) → (∀ x ∈ U, W x ∈ D x) →
      ∀ x ∈ U, mlieBracket I V W x ∈ D x

variable (I) in
/-- `D` is involutive on `s`: whenever two vector fields are differentiable and tangent to `D` on
an open subset of `s`, their Lie bracket is tangent to `D` there. -/
def IsInvolutiveDistributionOn (D : Π x : M, Submodule 𝕜 (TangentSpace I x))
    (s : Set M) : Prop :=
  ∀ ⦃U : Set M⦄, IsOpen U → U ⊆ s → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
    MDiff[U] (T% V) → MDiff[U] (T% W) → (∀ x ∈ U, V x ∈ D x) →
      (∀ x ∈ U, W x ∈ D x) → ∀ x ∈ U, mlieBracket I V W x ∈ D x

variable {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}

/-- The defining property of an involutive distribution. -/
theorem isInvolutiveDistribution_iff : IsInvolutiveDistribution I D ↔
    ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
      MDiff[U] (T% V) → MDiff[U] (T% W) → (∀ x ∈ U, V x ∈ D x) → (∀ x ∈ U, W x ∈ D x) →
        ∀ x ∈ U, mlieBracket I V W x ∈ D x :=
  Iff.rfl

/-- The defining property of a distribution that is involutive on a set. -/
theorem isInvolutiveDistributionOn_iff {s : Set M} : IsInvolutiveDistributionOn I D s ↔
    ∀ ⦃U : Set M⦄, IsOpen U → U ⊆ s → ∀ ⦃V W : Π x : M, TangentSpace I x⦄,
      MDiff[U] (T% V) → MDiff[U] (T% W) → (∀ x ∈ U, V x ∈ D x) →
        (∀ x ∈ U, W x ∈ D x) → ∀ x ∈ U, mlieBracket I V W x ∈ D x :=
  Iff.rfl

/-- The Lie bracket of two vector fields that are differentiable and tangent to an involutive
distribution on an open set is tangent to it there. -/
theorem IsInvolutiveDistribution.mlieBracket_mem (hD : IsInvolutiveDistribution I D) {U : Set M}
    (hU : IsOpen U) {V W : Π x : M, TangentSpace I x} (hV : MDiff[U] (T% V))
    (hW : MDiff[U] (T% W)) (hVD : ∀ x ∈ U, V x ∈ D x) (hWD : ∀ x ∈ U, W x ∈ D x) {x : M}
    (hx : x ∈ U) : mlieBracket I V W x ∈ D x :=
  hD hU hV hW hVD hWD x hx

/-- The Lie bracket of two vector fields that are differentiable and tangent to a distribution on
an open subset of its involutivity set is tangent to the distribution there. -/
theorem IsInvolutiveDistributionOn.mlieBracket_mem {s U : Set M}
    (hD : IsInvolutiveDistributionOn I D s) (hU : IsOpen U) (hUs : U ⊆ s)
    {V W : Π x : M, TangentSpace I x} (hV : MDiff[U] (T% V))
    (hW : MDiff[U] (T% W)) (hVD : ∀ x ∈ U, V x ∈ D x)
    (hWD : ∀ x ∈ U, W x ∈ D x) {x : M} (hx : x ∈ U) :
    mlieBracket I V W x ∈ D x :=
  hD hU hUs hV hW hVD hWD x hx

/-- An involutive distribution is involutive on every set. -/
theorem IsInvolutiveDistribution.isInvolutiveDistributionOn
    (hD : IsInvolutiveDistribution I D) (s : Set M) :
    IsInvolutiveDistributionOn I D s :=
  fun _ hU _ _ _ hV hW hVD hWD _x hx ↦ hD.mlieBracket_mem hU hV hW hVD hWD hx

/-- A distribution that is involutive on `s` is involutive on every subset of `s`. -/
theorem IsInvolutiveDistributionOn.mono {s t : Set M}
    (hD : IsInvolutiveDistributionOn I D s) (ht : t ⊆ s) :
    IsInvolutiveDistributionOn I D t :=
  fun _ hU hUt _ _ hV hW hVD hWD ↦ hD hU (hUt.trans ht) hV hW hVD hWD

/-- Involutivity on the whole manifold is equivalent to involutivity. -/
@[simp]
theorem isInvolutiveDistributionOn_univ :
    IsInvolutiveDistributionOn I D univ ↔ IsInvolutiveDistribution I D := by
  refine ⟨fun hD U hU V W hV hW hVD hWD ↦
    hD hU (subset_univ U) hV hW hVD hWD, fun hD ↦ ?_⟩
  exact hD.isInvolutiveDistributionOn univ

/-- **Involutivity is local.** A distribution is involutive on `s` if every point of `s` has an
open neighbourhood `u` such that it is involutive on `s ∩ u`. -/
theorem isInvolutiveDistributionOn_of_locally_isInvolutiveDistributionOn {s : Set M}
    (h : ∀ x ∈ s, ∃ u, IsOpen u ∧ x ∈ u ∧ IsInvolutiveDistributionOn I D (s ∩ u)) :
    IsInvolutiveDistributionOn I D s := by
  intro U hU hUs V W hV hW hVD hWD x hx
  obtain ⟨u, hu, hxu, hDu⟩ := h x (hUs hx)
  exact hDu (hU.inter hu) (inter_subset_inter_left u hUs) (hV.mono inter_subset_left)
    (hW.mono inter_subset_left) (fun y hy ↦ hVD y hy.1) (fun y hy ↦ hWD y hy.1) x ⟨hx, hxu⟩

/-- **Involutivity is local.** A distribution is involutive if every point has an open
neighbourhood on which it is involutive. -/
theorem isInvolutiveDistribution_of_locally_isInvolutiveDistributionOn
    (h : ∀ x, ∃ u, IsOpen u ∧ x ∈ u ∧ IsInvolutiveDistributionOn I D u) :
    IsInvolutiveDistribution I D := by
  rw [← isInvolutiveDistributionOn_univ]
  exact isInvolutiveDistributionOn_of_locally_isInvolutiveDistributionOn fun x _ ↦ by
    simpa only [univ_inter] using h x

/-- The whole tangent bundle is involutive. -/
theorem isInvolutiveDistribution_top : IsInvolutiveDistribution I (fun _ : M ↦ ⊤) :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ Submodule.mem_top

/-- A closed subspace `S` of `E`, taken at every point of `E`, is an involutive distribution on
`E`: the Lie bracket of two vector fields with values in `S` has values in `S`. -/
theorem isInvolutiveDistribution_const {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E)) :
    IsInvolutiveDistribution 𝓘(𝕜, E) (fun _ : E ↦ S) := by
  intro U hU V W _ _ hV hW x hx
  have hVS := fderiv_apply_mem_of_eventually_sub_mem (f := V) hS
    (eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ S.sub_mem (hV y hy) (hV x hx))
  have hWS := fderiv_apply_mem_of_eventually_sub_mem (f := W) hS
    (eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ S.sub_mem (hW y hy) (hW x hx))
  rw [mlieBracket_eq_lieBracket]
  -- `lieBracket 𝕜 V W x` is by definition `fderiv 𝕜 W x (V x) - fderiv 𝕜 V x (W x)`.
  exact S.sub_mem (hWS _) (hVS _)

section Combination

variable {X : ι → Π x : M, TangentSpace I x} {x : M}

/-- A finite combination of vector fields differentiable at `x`, with coefficients differentiable
at `x`, is differentiable at `x`. -/
private theorem mdifferentiableAt_sum_smul {s : Finset ι} {f : ι → M → 𝕜}
    (hf : ∀ i ∈ s, MDiffAt (f i) x) (hX : ∀ i ∈ s, MDiffAt (T% (X i)) x) :
    MDiffAt (T% (∑ i ∈ s, f i • X i)) x := by
  rw [Finset.sum_fn]
  exact MDifferentiableAt.sum_section fun i hi ↦ (hf i hi).smul_section (hX i hi)

/-- Let the vector fields `X i` be differentiable at `x`, with values at `x` and pairwise Lie
brackets at `x` in a subspace `D` of the tangent space there. Then the Lie bracket at `x` of two
combinations `∑ i, f i • X i` and `∑ j, g j • X j` whose coefficients are differentiable at `x`
also lies in `D`.

This is the pointwise computation behind the classical criterion for involutivity: a distribution
whose local frames are closed under the Lie bracket is involutive. -/
theorem mlieBracket_sum_smul_mem [IsManifold I 2 M] [CompleteSpace E]
    {D : Submodule 𝕜 (TangentSpace I x)} {s : Finset ι}
    (hX : ∀ i ∈ s, MDiffAt (T% (X i)) x) (hXD : ∀ i ∈ s, X i x ∈ D)
    (hXX : ∀ i ∈ s, ∀ j ∈ s, mlieBracket I (X i) (X j) x ∈ D) {f g : ι → M → 𝕜}
    (hf : ∀ i ∈ s, MDiffAt (f i) x) (hg : ∀ i ∈ s, MDiffAt (g i) x) :
    mlieBracket I (∑ i ∈ s, f i • X i) (∑ j ∈ s, g j • X j) x ∈ D := by
  classical
  -- Expand the right-hand combination against a vector field `Y` whose brackets with the frame
  -- lie in `D`.
  have right {Y : Π x : M, TangentSpace I x} (hY : ∀ j ∈ s, mlieBracket I Y (X j) x ∈ D) :
      ∀ t ⊆ s, mlieBracket I Y (∑ j ∈ t, g j • X j) x ∈ D := by
    intro t hts
    induction t using Finset.induction_on with
    | empty => simp [mlieBracket_zero_right]
    | insert a t hat ih =>
      obtain ⟨ha, ht⟩ := Finset.insert_subset_iff.mp hts
      rw [Finset.sum_insert hat, mlieBracket_add_right ((hg a ha).smul_section (hX a ha))
        (mdifferentiableAt_sum_smul (fun i hi ↦ hg i (ht hi)) fun i hi ↦ hX i (ht hi)),
        mlieBracket_smul_right (hg a ha) (hX a ha)]
      exact D.add_mem (D.add_mem (D.smul_mem _ (hXD a ha)) (D.smul_mem _ (hY a ha))) (ih ht)
  -- Then expand the left-hand combination, reducing to brackets of frame fields with the
  -- right-hand combination.
  have left : ∀ t ⊆ s, mlieBracket I (∑ i ∈ t, f i • X i) (∑ j ∈ s, g j • X j) x ∈ D := by
    intro t hts
    induction t using Finset.induction_on with
    | empty => simp [mlieBracket_zero_left]
    | insert a t hat ih =>
      obtain ⟨ha, ht⟩ := Finset.insert_subset_iff.mp hts
      rw [Finset.sum_insert hat, mlieBracket_add_left ((hf a ha).smul_section (hX a ha))
        (mdifferentiableAt_sum_smul (fun i hi ↦ hf i (ht hi)) fun i hi ↦ hX i (ht hi)),
        mlieBracket_smul_left (hf a ha) (hX a ha)]
      exact D.add_mem (D.add_mem (D.smul_mem _ (hXD a ha))
        (D.smul_mem _ (right (hXX a ha) s subset_rfl))) (ih ht)
  exact left s subset_rfl

end Combination

/-! ### Line fields -/

section LineField

variable [IsManifold I 2 M] [CompleteSpace E] [SeparatingDual 𝕜 E]
  {V W : Π x : M, TangentSpace I x} {x : M}

private theorem mlieBracket_mem_of_finrank_eq_one_of_ne_zero
    (hD : ∀ᶠ y in 𝓝 x, finrank 𝕜 (D y) = 1) (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y) (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) (hVx : V x ≠ 0) :
    mlieBracket I V W x ∈ D x := by
  -- Near `x`, the field `W` is a multiple of `V`, with a factor differentiable at `x`.
  have hWV : ∀ᶠ y in 𝓝 x, ∃ c : 𝕜, W y = c • V y := by
    filter_upwards [hD, hVD, hWD, hV.continuousAt.eventually_section_ne_zero 𝕜 hVx]
      with y hy hyV hyW hy0
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hy hyV hy0] at hyW
    exact (Submodule.mem_span_singleton.1 hyW).imp fun _ h ↦ h.symm
  obtain ⟨c, hc⟩ := hWV.choice
  have hx := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  have hcx : MDifferentiableAt I 𝓘(𝕜, 𝕜) c x :=
    Manifold.mdifferentiableAt_of_eventually_eq_smul_sectionAlong (F := E) (γ := id)
      (Manifold.mdifferentiableAt_sectionCoord id V hV hx)
      (Manifold.mdifferentiableAt_sectionCoord id W hW hx) hc hVx
  have hWc : W =ᶠ[𝓝 x] c • V := hc
  rw [EventuallyEq.rfl.mlieBracket_vectorField_eq hWc, mlieBracket_smul_right hcx hV,
    mlieBracket_self, Pi.zero_apply, smul_zero, add_zero]
  exact Submodule.smul_mem _ _ hVD.self_of_nhds

/-- Let the subspaces `D y` be lines for `y` near `x`, and let two vector fields be differentiable
at `x` and tangent to `D` near `x`. Then their Lie bracket at `x` lies in `D x`. The family `D` need
not be continuous. -/
theorem mlieBracket_mem_of_finrank_eq_one (hD : ∀ᶠ y in 𝓝 x, finrank 𝕜 (D y) = 1)
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y)
    (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) : mlieBracket I V W x ∈ D x := by
  by_cases hV0 : V x = 0
  · by_cases hW0 : W x = 0
    · rw [mlieBracket_eq_zero_of_eq_zero hV0 hW0]
      exact Submodule.zero_mem _
    · rw [mlieBracket_swap_apply]
      exact Submodule.neg_mem _
        (mlieBracket_mem_of_finrank_eq_one_of_ne_zero hD hW hV hWD hVD hW0)
  · exact mlieBracket_mem_of_finrank_eq_one_of_ne_zero hD hV hW hVD hWD hV0

/-- **Line fields are involutive.** A family of lines in the tangent spaces is involutive. It need
not be continuous. -/
theorem isInvolutiveDistribution_of_finrank_eq_one (hD : ∀ x, finrank 𝕜 (D x) = 1) :
    IsInvolutiveDistribution I D :=
  isInvolutiveDistribution_iff.mpr fun _ hU _ _ hV hW hVD hWD x hx ↦
    have hUx := hU.mem_nhds hx
    mlieBracket_mem_of_finrank_eq_one (.of_forall hD) ((hV x hx).mdifferentiableAt hUx)
      ((hW x hx).mdifferentiableAt hUx) (eventually_of_mem hUx hVD) (eventually_of_mem hUx hWD)

end LineField

end Involutive

section Contact

variable (𝕜) in
/-- The standard contact distribution on `𝕜³`: at `p = (x, y, z)` it is the kernel of the contact
form `dz - x dy`, consisting of the vectors `(a, b, c)` with `c = x b`. -/
def standardContactDistribution (p : 𝕜 × 𝕜 × 𝕜) : Submodule 𝕜 (𝕜 × 𝕜 × 𝕜) where
  carrier := {v | v.2.2 = p.1 * v.2.1}
  add_mem' {v w} hv hw := by simp_all [mul_add]
  zero_mem' := by simp
  smul_mem' c v hv := by simp_all [mul_left_comm]

@[simp]
theorem mem_standardContactDistribution {p v : 𝕜 × 𝕜 × 𝕜} :
    v ∈ standardContactDistribution 𝕜 p ↔ v.2.2 = p.1 * v.2.1 :=
  (Iff.rfl)

variable (𝕜) in
/-- The frame of the standard contact distribution: the constant vector field `(1, 0, 0)` and the
vector field `(0, 1, x)`. -/
private def contactFrame : Fin 2 → Π p : 𝕜 × 𝕜 × 𝕜, TangentSpace 𝓘(𝕜, 𝕜 × 𝕜 × 𝕜) p
  | 0 => fun _ ↦ ((1, 0, 0) : 𝕜 × 𝕜 × 𝕜)
  | 1 => fun p ↦ ((0, 1, p.1) : 𝕜 × 𝕜 × 𝕜)

private theorem contactFrame_apply (p : 𝕜 × 𝕜 × 𝕜) :
    (contactFrame 𝕜 · p) = ![((1, 0, 0) : 𝕜 × 𝕜 × 𝕜), (0, 1, p.1)] := by
  funext i
  fin_cases i <;> rfl

/-- The vector fields `(1, 0, 0)` and `(0, 1, x)` form a `C^n` frame of the standard contact
distribution on all of `𝕜³`. -/
private theorem isDistributionFrameOn_contactFrame :
    IsDistributionFrameOn 𝓘(𝕜, 𝕜 × 𝕜 × 𝕜) n (standardContactDistribution 𝕜) (contactFrame 𝕜)
      univ where
  contMDiffOn i := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    fin_cases i
    · exact contDiffOn_const
    · exact (contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).contDiffOn
  linearIndependent {p} _ := by
    have h : LinearIndependent 𝕜 ![((1, 0, 0) : 𝕜 × 𝕜 × 𝕜), (0, 1, p.1)] := by
      refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
        zero_add, Prod.mk_eq_zero] at hst
      exact ⟨hst.1, hst.2.1⟩
    rw [contactFrame_apply]
    -- The tangent spaces of the model space `𝕜³` are `𝕜³` itself, by definition.
    exact h
  span_eq {p} _ := by
    have h : Submodule.span 𝕜 {((1, 0, 0) : 𝕜 × 𝕜 × 𝕜), (0, 1, p.1)} =
        standardContactDistribution 𝕜 p := by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
      · rintro _ (rfl | rfl) <;> simp
      · refine Submodule.mem_span_pair.mpr ⟨v.1, v.2.1, ?_⟩
        rw [mem_standardContactDistribution] at hv
        ext <;> simp [hv, mul_comm]
    rw [contactFrame_apply]
    exact (congrArg (Submodule.span 𝕜) (Matrix.range_cons_cons_empty _ _ _)).trans h

variable (n) in
/-- The standard contact distribution is a `C^n` distribution of rank two. -/
theorem isContMDiffDistribution_standardContactDistribution :
    IsContMDiffDistribution 𝓘(𝕜, 𝕜 × 𝕜 × 𝕜) n 2 (standardContactDistribution 𝕜) :=
  isDistributionFrameOn_contactFrame.isContMDiffDistribution

/-- The Lie bracket of the frame fields `∂_x = (1, 0, 0)` and `∂_y + x ∂_z = (0, 1, x)` of the
standard contact distribution is the constant vector field `∂_z = (0, 0, 1)`. -/
theorem lieBracket_standardContactFrame (p : 𝕜 × 𝕜 × 𝕜) :
    lieBracket 𝕜 (fun _ : 𝕜 × 𝕜 × 𝕜 ↦ ((1, 0, 0) : 𝕜 × 𝕜 × 𝕜))
      (fun q ↦ ((0, 1, q.1) : 𝕜 × 𝕜 × 𝕜)) p = (0, 0, 1) := by
  have hW : HasFDerivAt (fun q : 𝕜 × 𝕜 × 𝕜 ↦ ((0, 1, q.1) : 𝕜 × 𝕜 × 𝕜))
      ((0 : 𝕜 × 𝕜 × 𝕜 →L[𝕜] 𝕜).prod ((0 : 𝕜 × 𝕜 × 𝕜 →L[𝕜] 𝕜).prod
        (ContinuousLinearMap.fst 𝕜 𝕜 (𝕜 × 𝕜)))) p :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_fst)
  simp [lieBracket_eq, hW.fderiv]

/-- The standard contact distribution is not involutive: the Lie bracket of its frame fields
`(1, 0, 0)` and `(0, 1, x)` is the vector field `(0, 0, 1)`, which is nowhere tangent to it. -/
theorem not_isInvolutiveDistribution_standardContactDistribution :
    ¬IsInvolutiveDistribution 𝓘(𝕜, 𝕜 × 𝕜 × 𝕜) (standardContactDistribution 𝕜) := by
  intro h
  have hframe := isDistributionFrameOn_contactFrame (𝕜 := 𝕜) (n := 1)
  have hmem := h isOpen_univ ((hframe.contMDiffOn 0).mdifferentiableOn one_ne_zero)
    ((hframe.contMDiffOn 1).mdifferentiableOn one_ne_zero)
    (fun p hp ↦ hframe.isSubbundleFrameOn.apply_mem 0 hp)
    (fun p hp ↦ hframe.isSubbundleFrameOn.apply_mem 1 hp) 0 (mem_univ 0)
  rw [mlieBracket_eq_lieBracket] at hmem
  -- The frame fields `contactFrame 𝕜 0` and `contactFrame 𝕜 1` are, by their defining equations,
  -- the two maps whose bracket `lieBracket_standardContactFrame` computes.
  have h001 : ((0, 0, 1) : 𝕜 × 𝕜 × 𝕜) ∈ standardContactDistribution 𝕜 0 :=
    lieBracket_standardContactFrame (0 : 𝕜 × 𝕜 × 𝕜) ▸ hmem
  simp at h001

end Contact

end TauCeti
