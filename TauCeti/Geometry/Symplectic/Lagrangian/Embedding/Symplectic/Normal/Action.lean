/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Subbundle
public import TauCeti.Topology.VectorBundle.LinearAction
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage
import TauCeti.Geometry.Manifold.Diffeomorph.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.SubmoduleNorm

/-!
# The action of a symmetry group on the symplectic normal bundle

Let `σ` be a nondegenerate two-form on a finite-dimensional manifold `N`, and let `f : M → N` be a
smooth embedding with symplectic tangent images, so that `f` parametrizes a symplectic
submanifold, with symplectic normal bundle `TM^σ` (`TauCeti.SmoothEmbedding.symplecticNormalSpace`,
a subbundle of `f *ᵖ TN`). Let a group `Γ` act on `N` by smooth maps preserving `σ`, and on `M` so
that `f` is equivariant, `f (g • x) = g • f x`; for instance `Γ` may fix the submanifold pointwise
and act trivially on `M`. The differential of `g •` at `f x` carries tangent vectors of the
submanifold at `x` to tangent vectors at `g • x`, and preserves `σ`, so it carries the symplectic
complement at `x` into the symplectic complement at `g • x`
(`TauCeti.SmoothEmbedding.mfderiv_smul_mem_symplecticNormalSpace`).

For a Lie group `Γ` acting smoothly on `N`, these differentials form a linear action of `Γ` on the
symplectic normal bundle covering the action on `M`
(`TauCeti.SmoothEmbedding.symplecticNormalAction`, a `TauCeti.LinearBundleAction`): `g` acts on the
fibres by the differential of `g •`, and on the total space by `(g, v) ↦ g⁻¹ • v`, which is
continuous since it is the restriction of the tangent lift of the action on `N`
(`TangentBundle.instContMDiffSMul`). The action preserves the fibre form `Ω = σ|TM^σ`
(`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat_symplecticNormalAction`), and it is `C^m` on
`Γ × TM^σ` for the `C^m` vector bundle structure of `TM^σ`, when the embedding is `C^(m + 1)`
(`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalAction_symm`). These are the hypotheses on the
action in `CovariantDerivative.mpullback_minimalCouplingForm_inv_smul`, by which a connection on
`(TM^σ, Ω)` invariant under the action has an invariant minimal coupling form: the model for the
equivariant normal form of a symplectic action near an invariant symplectic submanifold, such as a
component of the fixed set of a compact group of symplectomorphisms.

For a compact Lie group `Γ` and a σ-compact `M`, the symplectic normal bundle carries a smooth
connection invariant under this action
(`TauCeti.SmoothEmbedding.exists_contMDiffCovariantDerivative_symplecticNormalAction`), the Haar
average of any smooth connection
(`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`).
The averaging theorem asks for normed fibres; the fibres of `TM^σ`, submodules of tangent spaces,
are given the model norm, whose topology is their subspace topology
(`Submodule.tangentSpaceNormedAddCommGroup`).

## Main definitions

* `TauCeti.SmoothEmbedding.symplecticNormalAction`: the action of `Γ` on the symplectic normal
  bundle by the differentials of the action on `N`.

## Main results

* `TauCeti.SmoothEmbedding.mfderiv_smul_mem_symplecticNormalSpace`: the differentials of the
  action preserve the symplectic normal spaces.
* `TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat_symplecticNormalAction`: the action preserves
  the fibre form of the symplectic normal bundle.
* `TauCeti.SmoothEmbedding.contMDiff_symplecticNormalAction_symm`: the action is `C^m` for the
  `C^m` vector bundle structure of `TM^σ`.
* `TauCeti.SmoothEmbedding.exists_contMDiffCovariantDerivative_symplecticNormalAction`: for a
  compact Lie group, `TM^σ` carries a smooth invariant connection.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic normal bundle).
* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 22 (equivariant normal forms near invariant submanifolds).
-/

public noncomputable section

open Bundle Manifold Module Function Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {n : ℕ∞ω} {σ : SmoothTwoForm J N}
  {Γ : Type*} [Group Γ] [MulAction Γ M] [MulAction Γ N]

/-- **Symmetries preserve symplectic normal spaces.** Let a group `Γ` act on `N` by smooth maps
preserving `σ`, and on `M` so that the embedding `f` is equivariant. Then the differential of
`g •` at `f x` maps the symplectic normal space at `x` into the symplectic normal space at
`g • x`. -/
theorem mfderiv_smul_mem_symplecticNormalSpace [ContMDiffConstSMul J ∞ Γ N]
    (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate)
    (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
    (hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y) (contMDiff_const_smul g) σ = σ)
    (hn : n ≠ 0) (g : Γ) {x : M} {w : TangentSpace J (f x)}
    (hw : w ∈ f.symplecticNormalSpace hσ x hn) :
    tangentSpaceCast J (g • f x) (f (g • x)) (mfderiv J J (fun y : N ↦ g • y) (f x) w) ∈
      f.symplecticNormalSpace hσ (g • x) hn := by
  rw [mem_symplecticNormalSpace_iff] at hw ⊢
  intro u
  -- `d(g⁻¹ •)` carries the tangent vector `df_(g • x) u` to a tangent vector `df_x t` at `x`.
  have hb := f.tangentRange_le_comap_mfderiv f hn hn (u := fun x ↦ g⁻¹ • x)
    (v := fun y : N ↦ g⁻¹ • y) (x := g • x)
    (Filter.EventuallyEq.of_eq (funext fun x ↦ (hf g⁻¹ x).symm))
    ((f.isImmersion.mem_tangentRange_iff (g • x) hn _).2 ⟨u, rfl⟩)
  rw [Submodule.mem_comap, inv_smul_smul] at hb
  obtain ⟨t, ht⟩ := (f.isImmersion.mem_tangentRange_iff x hn _).1 hb
  -- Pull the pairing back by `g⁻¹ •`, which preserves `σ`.
  have hinv := SmoothForm.eval₂_mpullback (fun y : N ↦ g⁻¹ • y) (contMDiff_const_smul g⁻¹) σ
    (f (g • x)) (mfderiv I J f (g • x) u)
    (tangentSpaceCast J (g • f x) (f (g • x)) (mfderiv J J (fun y : N ↦ g • y) (f x) w))
  rw [hσΓ] at hinv
  have hw' : mfderiv J J (fun y : N ↦ g⁻¹ • y) (f (g • x))
      (tangentSpaceCast J (g • f x) (f (g • x)) (mfderiv J J (fun y : N ↦ g • y) (f x) w)) =
        w := by
    rw [hf g x, tangentSpaceCast_self]
    exact ContMDiffConstSMul.mfderiv_inv_smul_mfderiv_smul (n := ∞) (by simp) g (f x) rfl w
  have hbase : g⁻¹ • f (g • x) = f x := by rw [hf, inv_smul_smul]
  rw [hinv]
  refine (SmoothForm.eval₂_congr_basePoint σ hbase _ _).trans ?_
  rw [hw']
  exact (congrArg (fun a : V ↦ SmoothBundleForm.eval₂ σ (f x) a w) ht.symm).trans (hw t)

/-! ### The fibre maps -/

section Equiv

variable [ContMDiffConstSMul J ∞ Γ N] (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate)
  (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
  (hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y) (contMDiff_const_smul g) σ = σ)
  (hn : n ≠ 0)

/-- The fibre map of `g` on the symplectic normal bundle, from the fibre over `g⁻¹ • y` to the fibre
over `y`: the differential of `g •` at `f (g⁻¹ • y)`, with inverse the differential of `g⁻¹ •` at
`f y`. -/
private def symplecticNormalEquiv (g : Γ) (y : M) :
    f.symplecticNormalSpace hσ (g⁻¹ • y) hn ≃L[ℝ] f.symplecticNormalSpace hσ y hn :=
  -- Moving `g⁻¹ • y` by `g` gives `y` back, on `M` and on `N`.
  have hfy : f y = g • f (g⁻¹ • y) := by rw [← hf, smul_inv_smul]
  .ofContinuousLinearMap
    ((((tangentSpaceCast J (g • f (g⁻¹ • y)) (f y)).toContinuousLinearMap.comp
        (mfderiv J J (fun z : N ↦ g • z) (f (g⁻¹ • y)))).comp
      (f.symplecticNormalSpace hσ (g⁻¹ • y) hn).subtypeL).codRestrict _ fun v ↦ by
        have h := f.mfderiv_smul_mem_symplecticNormalSpace hσ hf hσΓ hn g v.property
        rw [smul_inv_smul] at h
        exact h)
    ((((tangentSpaceCast J (g⁻¹ • f y) (f (g⁻¹ • y))).toContinuousLinearMap.comp
        (mfderiv J J (fun z : N ↦ g⁻¹ • z) (f y))).comp
      (f.symplecticNormalSpace hσ y hn).subtypeL).codRestrict _ fun w ↦
        f.mfderiv_smul_mem_symplecticNormalSpace hσ hf hσΓ hn g⁻¹ w.property)
    -- The two `tangentSpaceCast`s are `v ↦ v` on `V` by definition, whatever their base points,
    -- and Mathlib states no lemma for distinct base points; so the composites are the composites
    -- of the differentials, which undo each other, read by `exact`.
    (ContinuousLinearMap.ext fun w ↦ Subtype.ext <|
      ContMDiffConstSMul.mfderiv_smul_mfderiv_inv_smul (n := ∞) (by simp) g (f (g⁻¹ • y))
        hfy.symm (w : TangentSpace J (f y)))
    (ContinuousLinearMap.ext fun v ↦ Subtype.ext <|
      ContMDiffConstSMul.mfderiv_inv_smul_mfderiv_smul (n := ∞) (by simp) g (f (g⁻¹ • y))
        hfy.symm (v : TangentSpace J (f (g⁻¹ • y))))

private theorem coe_symplecticNormalEquiv_apply (g : Γ) (y : M)
    (v : f.symplecticNormalSpace hσ (g⁻¹ • y) hn) :
    ((f.symplecticNormalEquiv hσ hf hσΓ hn g y v : TangentSpace J (f y)) : V) =
      mfderiv J J (fun z : N ↦ g • z) (f (g⁻¹ • y)) v :=
  -- The fibre map is the differential followed by the identification of the tangent spaces at the
  -- equal points `g • f (g⁻¹ • y)` and `f y`.
  eq_of_heq (heq_tangentSpaceCast
    (show g • f (g⁻¹ • y) = f y by rw [← hf, smul_inv_smul]) _)

private theorem coe_symplecticNormalEquiv_symm_apply (g : Γ) (y : M)
    (w : f.symplecticNormalSpace hσ y hn) :
    (((f.symplecticNormalEquiv hσ hf hσΓ hn g y).symm w : TangentSpace J (f (g⁻¹ • y))) : V) =
      mfderiv J J (fun z : N ↦ g⁻¹ • z) (f y) w :=
  -- The inverse is the differential followed by the identification of the tangent spaces at the
  -- equal points `g⁻¹ • f y` and `f (g⁻¹ • y)`.
  eq_of_heq (heq_tangentSpaceCast (show g⁻¹ • f y = f (g⁻¹ • y) from (hf g⁻¹ y).symm) _)

/-- The fibre map of `1` moves every section to itself. -/
private theorem symplecticNormalEquiv_one (s : ∀ x, f.symplecticNormalSpace hσ x hn) (y : M) :
    f.symplecticNormalEquiv hσ hf hσΓ hn 1 y (s ((1 : Γ)⁻¹ • y)) = s y := Subtype.ext <| by
  have hs : ((s ((1 : Γ)⁻¹ • y) : TangentSpace J (f ((1 : Γ)⁻¹ • y))) : V) =
      (s y : TangentSpace J (f y)) := by rw [inv_one, one_smul]
  have h1 : (fun z : N ↦ (1 : Γ) • z) = _root_.id :=
    funext fun z ↦ (one_smul Γ z).trans (id_eq z).symm
  -- The fibre map of `1` is the differential of the identity.
  have hid : (mfderiv J J (fun z : N ↦ (1 : Γ) • z) (f ((1 : Γ)⁻¹ • y))
      (s ((1 : Γ)⁻¹ • y)) : V) = (s ((1 : Γ)⁻¹ • y) : TangentSpace J (f ((1 : Γ)⁻¹ • y))) := by
    rw [h1, mfderiv_id]
    -- `ContinuousLinearMap.id` maps the fibre at `f (1⁻¹ • y)` to the fibre at `1 • f (1⁻¹ • y)`;
    -- these fibres coincide only up to defeq, so `id_apply` closes the goal by `exact`, not `rw`.
    exact ContinuousLinearMap.id_apply (R₁ := ℝ)
      (s ((1 : Γ)⁻¹ • y) : TangentSpace J (f ((1 : Γ)⁻¹ • y)))
  exact (f.coe_symplecticNormalEquiv_apply hσ hf hσΓ hn 1 y _).trans (hid.trans hs)

/-- Moving a section by the fibre maps of `g * h` is moving it by those of `h` and then by those
of `g`. -/
private theorem symplecticNormalEquiv_mul (g h : Γ) (s : ∀ x, f.symplecticNormalSpace hσ x hn)
    (y : M) :
    f.symplecticNormalEquiv hσ hf hσΓ hn (g * h) y (s ((g * h)⁻¹ • y)) =
      f.symplecticNormalEquiv hσ hf hσΓ hn g y
        (f.symplecticNormalEquiv hσ hf hσΓ hn h (g⁻¹ • y) (s (h⁻¹ • g⁻¹ • y))) :=
    Subtype.ext <| by
  have hp : (g * h)⁻¹ • y = h⁻¹ • g⁻¹ • y := by rw [mul_inv_rev, mul_smul]
  have hcomp : (fun z : N ↦ (g * h) • z) = (fun z ↦ g • z) ∘ (fun z ↦ h • z) :=
    funext fun z ↦ mul_smul g h z
  -- The differential of `(g * h) •` is that of `h •` followed by that of `g •`.
  have hchain (p : M) (v : TangentSpace J (f p)) :
      (mfderiv J J (fun z : N ↦ (g * h) • z) (f p) v : V) =
        mfderiv J J (fun z : N ↦ g • z) (h • f p) (mfderiv J J (fun z : N ↦ h • z) (f p) v) := by
    rw [hcomp]
    exact mfderiv_comp_apply _
      (ContMDiffConstSMul.mdifferentiable_const_smul (n := ∞) (by simp) g _)
      (ContMDiffConstSMul.mdifferentiable_const_smul (n := ∞) (by simp) h _) v
  have key : ∀ p, p = h⁻¹ • g⁻¹ • y →
      (mfderiv J J (fun z : N ↦ (g * h) • z) (f p) (s p) : V) =
        mfderiv J J (fun z : N ↦ g • z) (f (g⁻¹ • y))
          (mfderiv J J (fun z : N ↦ h • z) (f (h⁻¹ • g⁻¹ • y)) (s (h⁻¹ • g⁻¹ • y))) := by
    rintro p rfl
    rw [hchain, (by rw [← hf, smul_inv_smul] : h • f (h⁻¹ • g⁻¹ • y) = f (g⁻¹ • y))]
  rw [f.coe_symplecticNormalEquiv_apply, f.coe_symplecticNormalEquiv_apply,
    f.coe_symplecticNormalEquiv_apply]
  exact key _ hp

end Equiv

/-! ### The action -/

section Action

variable {EΓ HΓ : Type*} [NormedAddCommGroup EΓ] [NormedSpace ℝ EΓ] [TopologicalSpace HΓ]
  (IΓ : ModelWithCorners ℝ EΓ HΓ) [TopologicalSpace Γ] [ChartedSpace HΓ Γ] [LieGroup IΓ ∞ Γ]
  [ContMDiffSMul IΓ J ∞ Γ N]

/-- The map `(g, v) ↦ g⁻¹ • v` on `Γ × TM^σ` is continuous: read in `TN`, it is the tangent lift of
the action, which is smooth. -/
private theorem continuous_symplecticNormalEquiv_symm (F : Type*) (f : SmoothEmbedding I J n M N)
    (hσ : σ.IsNondegenerate) (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
    (hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) σ = σ) (hn : n ≠ 0) :
    haveI : ContMDiffConstSMul J ∞ Γ N := ContMDiffSMul.contMDiffConstSMul IΓ
    Continuous fun q : Γ × TotalSpace F (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
      TotalSpace.mk' F (E := fun x ↦ f.symplecticNormalSpace hσ x hn) (q.1⁻¹ • q.2.proj)
        ((f.symplecticNormalEquiv hσ hf hσΓ hn q.1 q.2.proj).symm q.2.snd) := by
  have : ContMDiffConstSMul J ∞ Γ N := ContMDiffSMul.contMDiffConstSMul IΓ
  have hincl : IsEmbedding fun p : TotalSpace F (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
      (⟨p.proj, (p.snd : TangentSpace J (f p.proj))⟩ :
        TotalSpace V ((f : M → N) *ᵖ (TangentSpace J))) :=
    isEmbedding_totalSpace_subbundle V F _
  -- The tangent action `(g, v) ↦ g⁻¹ • v` on `TN`, at the image of a symplectic normal vector.
  have hT : Continuous fun q : Γ × TotalSpace F (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
      (⟨f (q.1⁻¹ • q.2.proj), mfderiv J J (fun z : N ↦ q.1⁻¹ • z) (f q.2.proj)
        (q.2.snd : TangentSpace J (f q.2.proj))⟩ : TangentBundle J N) := by
    refine ((contMDiff_smul (I := IΓ) (I' := J.tangent) (n := ∞)).continuous.comp
      (((contMDiff_inv IΓ ∞).continuous.comp continuous_fst).prodMk
        ((Pullback.continuous_lift V (TangentSpace J) f).comp
          (hincl.continuous.comp continuous_snd)))).congr fun q ↦
      (TangentBundle.smul_mk q.1⁻¹ (f q.2.proj) _).trans (by rw [hf]; rfl)
  -- Read in `f *ᵖ TN`, the map is `(g⁻¹ • y, d(g⁻¹ •) v)`: the inverse fibre map of
  -- `symplecticNormalEquiv` is the differential followed by a `tangentSpaceCast`, which is `v ↦ v`
  -- on `V` by definition (`coe_symplecticNormalEquiv_symm_apply`), so `hT` gives the components.
  refine hincl.continuous_iff.2 <|
    (inducing_pullbackTotalSpaceEmbedding V (TangentSpace J) f).continuous_iff.2 ?_
  exact (f.isEmbedding.continuous_iff.2
    ((FiberBundle.continuous_proj V (TangentSpace J)).comp hT)).prodMk hT

/-- **The action of a symmetry group on the symplectic normal bundle.** Let a Lie group `Γ` act
smoothly on `N` preserving `σ`, and on `M` so that the embedding `f` of a symplectic submanifold is
equivariant. Then `g` maps the symplectic normal space at `x` to the symplectic normal space at
`g • x` by the differential of `g •`, and these maps form a continuous linear action of `Γ` on the
symplectic normal bundle `TM^σ`, covering the action on `M`. The fibre map `Φ g y` from the fibre
over `g⁻¹ • y` to the fibre over `y` is the differential of `g •` at `f (g⁻¹ • y)`
(`TauCeti.SmoothEmbedding.coe_symplecticNormalAction_apply`). The model fibre `F` is arbitrary. -/
def symplecticNormalAction (F : Type*) (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate)
    (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
    (hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) σ = σ) (hn : n ≠ 0) :
    LinearBundleAction ℝ F (fun x ↦ f.symplecticNormalSpace hσ x hn) Γ :=
  haveI : ContMDiffConstSMul J ∞ Γ N := ContMDiffSMul.contMDiffConstSMul IΓ
  { toFun := f.symplecticNormalEquiv hσ hf hσΓ hn
    map_one' := f.symplecticNormalEquiv_one hσ hf hσΓ hn
    map_mul' := f.symplecticNormalEquiv_mul hσ hf hσΓ hn
    continuous_symm' := continuous_symplecticNormalEquiv_symm IΓ F f hσ hf hσΓ hn }

variable {IΓ} {F : Type*} {f : SmoothEmbedding I J n M N} {hσ : σ.IsNondegenerate}
  {hf : ∀ (g : Γ) x, f (g • x) = g • f x}
  {hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) σ = σ} {hn : n ≠ 0}

/-- The fibre map of `g` from the fibre over `g⁻¹ • y` to the fibre over `y` is the differential of
`g •` at `f (g⁻¹ • y)`. -/
@[simp]
theorem coe_symplecticNormalAction_apply (g : Γ) (y : M)
    (v : f.symplecticNormalSpace hσ (g⁻¹ • y) hn) :
    ((f.symplecticNormalAction IΓ F hσ hf hσΓ hn g y v : TangentSpace J (f y)) : V) =
      mfderiv J J (fun z : N ↦ g • z) (f (g⁻¹ • y)) v :=
  haveI : ContMDiffConstSMul J ∞ Γ N := ContMDiffSMul.contMDiffConstSMul IΓ
  f.coe_symplecticNormalEquiv_apply hσ hf hσΓ hn g y v

/-- The inverse of the fibre map of `g` from the fibre over `g⁻¹ • y` to the fibre over `y` is the
differential of `g⁻¹ •` at `f y`. -/
@[simp]
theorem coe_symplecticNormalAction_symm_apply (g : Γ) (y : M)
    (w : f.symplecticNormalSpace hσ y hn) :
    (((f.symplecticNormalAction IΓ F hσ hf hσΓ hn g y).symm w :
        TangentSpace J (f (g⁻¹ • y))) : V) =
      mfderiv J J (fun z : N ↦ g⁻¹ • z) (f y) w :=
  haveI : ContMDiffConstSMul J ∞ Γ N := ContMDiffSMul.contMDiffConstSMul IΓ
  f.coe_symplecticNormalEquiv_symm_apply hσ hf hσΓ hn g y w

/-- **The action on the symplectic normal bundle preserves its fibre form.** The fibre maps of the
action of `Γ` on `TM^σ` are linear symplectic maps for the restrictions of `σ` to the fibres. -/
theorem symplecticNormalSpaceFlat_symplecticNormalAction (g : Γ) (y : M)
    (u v : f.symplecticNormalSpace hσ (g⁻¹ • y) hn) :
    f.symplecticNormalSpaceFlat hσ y hn (f.symplecticNormalAction IΓ F hσ hf hσΓ hn g y u)
        (f.symplecticNormalAction IΓ F hσ hf hσΓ hn g y v) =
      f.symplecticNormalSpaceFlat hσ (g⁻¹ • y) hn u v := by
  have hinv := SmoothForm.eval₂_mpullback (fun z : N ↦ g • z)
    (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) σ (f (g⁻¹ • y)) u v
  rw [hσΓ] at hinv
  rw [symplecticNormalSpaceFlat_apply, symplecticNormalSpaceFlat_apply, hinv,
    coe_symplecticNormalAction_apply, coe_symplecticNormalAction_apply]
  exact SmoothForm.eval₂_congr_basePoint σ (by rw [← hf, smul_inv_smul]) _ _

end Action

section Smooth

variable {EΓ HΓ : Type*} [NormedAddCommGroup EΓ] [NormedSpace ℝ EΓ] [TopologicalSpace HΓ]
  {IΓ : ModelWithCorners ℝ EΓ HΓ} [TopologicalSpace Γ] [ChartedSpace HΓ Γ] [LieGroup IΓ ∞ Γ]
  [ContMDiffSMul IΓ J ∞ Γ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
  {r : ℕ} {m : ℕ∞ω}
  {f : SmoothEmbedding I J n M N} {hσ : σ.IsNondegenerate}
  (h : hσ.HasSymplecticTangentImages I f) (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
  (hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) σ = σ) (hn : n ≠ 0) (hm : m + 1 ≤ n)
  (hm' : m + 1 ≤ ∞) (hr : finrank ℝ V = finrank ℝ E + r)

include h hf hm hm' hr in
/-- **The action on the symplectic normal bundle is `C^m`.** For a `C^n` embedding of a
symplectic submanifold of codimension `r`, equivariant for a smooth action of a Lie group `Γ`
preserving `σ`, and for `m + 1 ≤ n`, the map `(g, v) ↦ g⁻¹ • v` on `Γ × TM^σ`, sending a
symplectic normal vector `v` over `y` to its image `d(g⁻¹ •) v` over `g⁻¹ • y`, is `C^m` for the
`C^m` vector bundle structure `TauCeti.SmoothEmbedding.symplecticNormalFiberBundle` of `TM^σ`. -/
theorem contMDiff_symplecticNormalAction_symm :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff (IΓ.prod (I.prod 𝓘(ℝ, Fin r → ℝ))) (I.prod 𝓘(ℝ, Fin r → ℝ)) m
      fun q : Γ × TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun x ↦ f.symplecticNormalSpace hσ x hn)
          (q.1⁻¹ • q.2.proj)
          ((f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn q.1 q.2.proj).symm q.2.snd) := by
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  have : ContMDiffConstSMul J ∞ Γ N := ContMDiffSMul.contMDiffConstSMul IΓ
  have hmn : m ≤ n := le_self_add.trans hm
  have hmt : m ≤ ∞ := le_self_add.trans hm'
  -- The tangent action `(g, v) ↦ g⁻¹ • v` on `TN`, at the image of a symplectic normal vector.
  have hT : ContMDiff (IΓ.prod (I.prod 𝓘(ℝ, Fin r → ℝ))) J.tangent m
      fun q : Γ × TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
        (⟨f (q.1⁻¹ • q.2.proj), mfderiv J J (fun z : N ↦ q.1⁻¹ • z) (f q.2.proj)
          (q.2.snd : TangentSpace J (f q.2.proj))⟩ : TangentBundle J N) := by
    refine (((contMDiff_smul (I := IΓ) (I' := J.tangent) (n := ∞)).of_le hmt).comp
      ((((contMDiff_inv IΓ ∞).of_le hmt).comp contMDiff_fst).prodMk
        ((f.contMDiff_symplecticNormalSpace_inclusion_tangentBundle h hn hm hm' hr).comp
          contMDiff_snd))).congr fun q ↦
      ((TangentBundle.smul_mk q.1⁻¹ (f q.2.proj) _).trans (by rw [hf])).symm
  -- Read in `f *ᵖ TN`, the map is `(g⁻¹ • y, d(g⁻¹ •) v)`: the inverse fibre maps of the action are
  -- differentials followed by a `tangentSpaceCast`, which is `v ↦ v` on `V` by definition
  -- (`coe_symplecticNormalAction_symm_apply`), so `hT` gives the components.
  refine (f.contMDiff_symplecticNormalSpace_mk_iff (IX := IΓ.prod (I.prod 𝓘(ℝ, Fin r → ℝ))) h hn
    hm hm' hr le_rfl
    (b := fun q : Γ × TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
      q.1⁻¹ • q.2.proj)
    (fun q ↦ ((f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn q.1 q.2.proj).symm
      q.2.snd).property)).2 ?_
  rw [Bundle.Pullback.contMDiff_iff f (f.contMDiff.of_le hmn)]
  refine ⟨(f.isSmoothEmbedding.of_le hmn).contMDiff_iff_comp.2 ?_, hT⟩
  exact (contMDiff_proj (TangentSpace J)).comp hT

end Smooth

section Connection

variable {EΓ HΓ : Type*} [NormedAddCommGroup EΓ] [NormedSpace ℝ EΓ] [TopologicalSpace HΓ]
  {IΓ : ModelWithCorners ℝ EΓ HΓ} [TopologicalSpace Γ] [ChartedSpace HΓ Γ] [LieGroup IΓ ∞ Γ]
  [ContMDiffSMul IΓ J ∞ Γ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]
  {r : ℕ}

/-- **Invariant connections on the symplectic normal bundle.** Let a compact Lie group `Γ` act
smoothly on `N` preserving `σ`, and on a σ-compact Hausdorff manifold `M` so that the smooth
embedding `f` of a symplectic submanifold of codimension `r` is equivariant. Then the symplectic
normal bundle `TM^σ` carries a smooth connection `∇` invariant under the action of `Γ` by the
differentials of the action on `N` (`TauCeti.SmoothEmbedding.symplecticNormalAction`): for every
`g` and every section `s` differentiable at `g⁻¹ • y`,
`∇ (g • s) y = Φ g y ∘ ∇ s (g⁻¹ • y) ∘ d(g⁻¹ •)_y`. -/
theorem exists_contMDiffCovariantDerivative_symplecticNormalAction [T2Space M]
    [SigmaCompactSpace M] [CompactSpace Γ] [T2Space Γ] {f : SmoothEmbedding I J ∞ M N}
    {hσ : σ.IsNondegenerate} (h : hσ.HasSymplecticTangentImages I f)
    (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
    (hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) σ = σ)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn (m := ∞) le_rfl le_rfl hr
    letI := f.symplecticNormalVectorBundle h hn (m := ∞) le_rfl le_rfl hr
    haveI := f.symplecticNormalContMDiffVectorBundle h hn (m := ∞) le_rfl le_rfl hr
    ∃ cov : CovariantDerivative I (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn,
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      ∀ (g : Γ) {s : Π x : M, f.symplecticNormalSpace hσ x hn} {y : M},
        MDifferentiableAt I (I.prod 𝓘(ℝ, Fin r → ℝ)) (fun x ↦ TotalSpace.mk' (Fin r → ℝ)
          (E := fun x ↦ f.symplecticNormalSpace hσ x hn) x (s x)) (g⁻¹ • y) →
        cov (fun z ↦ f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn g z (s (g⁻¹ • z))) y =
          (f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn g y :
              f.symplecticNormalSpace hσ (g⁻¹ • y) hn →L[ℝ] f.symplecticNormalSpace hσ y hn) ∘L
            cov s (g⁻¹ • y) ∘L mfderiv I I (fun z : M ↦ g⁻¹ • z) y := by
  let := f.symplecticNormalFiberBundle h hn (m := ∞) le_rfl le_rfl hr
  let := f.symplecticNormalVectorBundle h hn (m := ∞) le_rfl le_rfl hr
  have := f.symplecticNormalContMDiffVectorBundle h hn (m := ∞) le_rfl le_rfl hr
  -- Average over `Γ` with the model norm on the fibres, which induces their subspace topology, so
  -- that the fibre bundle structure of `TM^σ` is the one the averaging theorem asks for.
  let _ : ∀ x, NormedAddCommGroup (f.symplecticNormalSpace hσ x hn) := fun _ ↦
    Submodule.tangentSpaceNormedAddCommGroup _
  let _ : ∀ x, NormedSpace ℝ (f.symplecticNormalSpace hσ x hn) := fun _ ↦
    Submodule.tangentSpaceNormedSpace _
  exact LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section (IG := IΓ) _
    (f.contMDiff_symplecticNormalAction_symm h hf hσΓ hn le_rfl le_rfl hr)

end Connection

end TauCeti.SmoothEmbedding
