/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedDifferential
import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Symplectic neighbourhood germs with a prescribed ambient derivative

Let `θ` and `σ` be closed two-forms on manifolds `M` and `N`, with `M` boundaryless, let
`i : Q → M` be an embedded submanifold, compact or not, along which `θ` is nondegenerate, and let
`Ψ` be a partial diffeomorphism from `M` to `N`, defined near `i(Q)`, whose differential at every
point of `i(Q)` is a linear symplectic map: `σ(dΨ v, dΨ w) = θ(v, w)` for all tangent vectors `v`,
`w` of `M` at that point. Then `Ψ` can be corrected to a diffeomorphism of neighbourhoods pulling
`σ` back to `θ` without changing it to first order along `i(Q)`: there are open neighbourhoods `U₀`
of `i(Q)` and `U₁` of `Ψ(i(Q))` and a diffeomorphism `φ : U₀ → U₁` pulling `σ` back to `θ` which
agrees with `Ψ` at every point of `i(Q)` and has the same differential there
(`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq_of_eval₂_eq`).

The hypothesis says that `Ψ^* σ` and `θ` agree as bilinear forms on the full ambient tangent spaces
along `i(Q)`. The relative Moser theorem along a possibly noncompact submanifold
(`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_embedding_mpullback_eq_of_mpullback_eq`),
run on the source of `Ψ`, gives a partial diffeomorphism `Θ` of the source of `Ψ` which fixes
`i(Q)`, has the identity as differential along it, and pulls `Ψ^* σ` back to `θ` on its source.
The correction is `φ = Ψ ∘ Θ` (`PartialDiffeomorph.exists_eqOn_mpullback_apply_eq_of_opens`), a
diffeomorphism from its source onto its target, and the chain rule gives `dφ = dΨ ∘ dΘ = dΨ` along
`i(Q)`. When `Θ` is instead a diffeomorphism of an open subset of the source of `Ψ`, as in the
equivariant version, `Ψ ∘ Θ` is such a diffeomorphism of neighbourhoods too
(`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_comp_eq_of_mpullback_eq`).

The same correction works under weaker hypotheses, at the price of the first-order statement:
it suffices that `Ψ^* σ` and `θ` have the same pullback to `Q` and that the affine path
`θ + s (Ψ^* σ - θ)`, `s ∈ [0, 1]`, is nondegenerate at every point of `i(Q)`
(`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_eq_of_eval₂_mfderiv_eq`). Then `φ` still agrees
with `Ψ` along `i(Q)`, and it has the differential of `Ψ` at the points of `i(Q)` where `dΨ`
carries `σ` to `θ`. This is the form used for coisotropic submanifolds, along which a partial
diffeomorphism extending a given identification need not be symplectic to first order.

Together with the realization of a bundle isomorphism along `i(Q)` as the differential of a
partial diffeomorphism (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq`), this gives
symplectic neighbourhood germs with a prescribed ambient derivative
(`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq`). With `θ`, `σ` and `i` as above,
let `g : Q → N` be a smooth map inducing the topology of `Q`, and let
`A q : T_{i q} M → T_{g q} N` be linear isomorphisms, smooth in tangent coordinates, with
`A q ∘ d i_q = d g_q` and `σ(A q v, A q w) = θ(v, w)`. Then there is a
diffeomorphism `φ` between open neighbourhoods of `i(Q)` and `g(Q)` pulling `σ` back to `θ`, with
`φ (i q) = g q` and `d φ_{i q} = A q`. For a diffeomorphism `e : Q → Q'` and a second
embedded submanifold `j : Q' → N`, the case `g = j ∘ e` realizes a symplectic bundle isomorphism
`A : i^* TM → j^* TN` over `e`. No constant-rank hypothesis on the pullback of `θ` to `Q` is
needed. Conversely, the restriction and the differentials along `i(Q)` of any such `φ` are data of
this kind, so these conditions characterize them
(`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq_iff`).

## Main results

* `TauCeti.SmoothTwoForm.exists_diffeomorph_opens_eq_of_eval₂_mfderiv_eq`: a partial
  diffeomorphism pulling `σ` back to a form with the same pullback to an embedded
  submanifold `i(Q)` as `θ`, joined to `θ` by a path nondegenerate along `i(Q)`, agrees along
  `i(Q)` with a diffeomorphism of neighbourhoods pulling `σ` back to `θ`.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq_of_eval₂_eq`: a partial
  diffeomorphism whose differential carries `σ` to `θ` along an embedded submanifold
  `i(Q)` agrees to first order along `i(Q)` with a diffeomorphism of neighbourhoods pulling `σ`
  back to `θ`.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq`: a symplectic bundle isomorphism
  along an embedded submanifold is the differential of a diffeomorphism of neighbourhoods
  pulling one form back to the other.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq_iff`: the data realized by such
  diffeomorphisms are characterized.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 7.4 (the relative Moser theorem) and Theorem 8.4 (the Lagrangian
  neighbourhood theorem, whose proof rests on the neighbourhood-germ statement proved here).
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothTwoForm

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {K : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]

variable {E' H' Q : Type*} [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [IsManifold K ∞ N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]

/-- The Moser step: on the source `U` of `Ψ`, there is a partial diffeomorphism `Θ` of `U` which
fixes `f(Q)` and pulls `Ψ^* σ` back to `θ` on its source, provided `Ψ^* σ` and `θ` have the same
pullback to `Q` and their affine path is nondegenerate along `f(Q)`. Its differential is the
identity at every point of `f(Q)` where `Ψ^* σ` and `θ` agree on the full ambient tangent
space. -/
private theorem exists_partialDiffeomorph_source_mpullback_eq (f : SmoothEmbedding J I ∞ Q M)
    {θ : SmoothTwoForm I M} (hθ : θ.IsClosed) {σ : SmoothTwoForm K N} (hσ : σ.IsClosed)
    (Ψ : PartialDiffeomorph I K M N ∞) (hsrc : ∀ q, f q ∈ Ψ.source)
    (hpull : ∀ q (u w : TangentSpace J q),
      SmoothBundleForm.eval₂ σ (Ψ (f q)) (mfderiv I K Ψ (f q) (mfderiv J I f q u))
          (mfderiv I K Ψ (f q) (mfderiv J I f q w)) =
        SmoothBundleForm.eval₂ θ (f q) (mfderiv J I f q u) (mfderiv J I f q w))
    (hnd : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : TangentSpace I (f q),
      (∀ w, SmoothBundleForm.eval₂ θ (f q) v w + s * (SmoothBundleForm.eval₂ σ (Ψ (f q))
        (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) - SmoothBundleForm.eval₂ θ (f q) v w) =
          0) → v = 0)
    (hΨU : ContMDiff I K ∞ (Ψ ∘ (Subtype.val : (⟨Ψ.source, Ψ.open_source⟩ : Opens M) → M))) :
    ∃ Θ : PartialDiffeomorph I I (⟨Ψ.source, Ψ.open_source⟩ : Opens M)
        (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ∞,
      (∀ q, ⟨f q, hsrc q⟩ ∈ Θ.source ∧ Θ ⟨f q, hsrc q⟩ = ⟨f q, hsrc q⟩) ∧
      (∀ q, (∀ v w : TangentSpace I (f q), SmoothBundleForm.eval₂ σ (Ψ (f q))
          (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) = SmoothBundleForm.eval₂ θ (f q) v w) →
        mfderiv I I Θ ⟨f q, hsrc q⟩ = ContinuousLinearMap.id ℝ
          (TangentSpace I (⟨f q, hsrc q⟩ : (⟨Ψ.source, Ψ.open_source⟩ : Opens M)))) ∧
      ∀ z ∈ Θ.source, mpullback I I Θ (SmoothForm.mpullback _ hΨU σ).val z =
        (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal θ).val z := by
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  let fU : SmoothEmbedding J I ∞ Q U := f.codRestrict U hsrc
  have hfU : ⇑fU = fun q ↦ ⟨f q, hsrc q⟩ := funext fun q ↦ Subtype.ext (by simp [fU])
  set θU := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal θ
  set σU := SmoothForm.mpullback _ hΨU σ
  -- At `f q`, the forms `θU` and `σU = Ψ^* σ` on `U` evaluate as `θ` and as `σ` through `dΨ`.
  have hθU (q : Q) (v w : TangentSpace I (⟨f q, hsrc q⟩ : U)) :
      SmoothBundleForm.eval₂ θU ⟨f q, hsrc q⟩ v w = SmoothBundleForm.eval₂ θ (f q) v w :=
    eval₂_mpullback_subtype_val _ v w
  have hσU (q : Q) (v w : TangentSpace I (⟨f q, hsrc q⟩ : U)) :
      SmoothBundleForm.eval₂ σU ⟨f q, hsrc q⟩ v w = SmoothBundleForm.eval₂ σ (Ψ (f q))
        (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) :=
    eval₂_mpullback_comp_subtype_val hΨU σ _ v w
  -- Both forms pull back along `f` through `U`, where `Ψ^* σ` and `θ` agree.
  have hpullU : SmoothForm.mpullback fU fU.contMDiff σU =
      SmoothForm.mpullback fU fU.contMDiff θU := by
    have hΨf : ContMDiff J K ∞ (Ψ ∘ f) := by
      rw [← f.val_comp_codRestrict U hsrc, ← Function.comp_assoc]
      exact hΨU.comp fU.contMDiff
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ hΨf (by rw [Function.comp_assoc, f.val_comp_codRestrict]),
      SmoothForm.mpullback_congr _ f.contMDiff (f.val_comp_codRestrict U hsrc)]
    refine SmoothBundleForm.ext_eval₂ fun q u w ↦ ?_
    have hΨ : MDifferentiableAt I K Ψ (f q) :=
      (Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hsrc q))).mdifferentiableAt (by simp)
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      mfderiv_comp_apply q hΨ (f.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_comp_apply q hΨ (f.contMDiff.mdifferentiableAt (by simp))]
    exact hpull q u w
  -- The relative Moser theorem applies on `U`.
  obtain ⟨Θ, hΘf, hΘ, hΘ1⟩ :=
    exists_partialDiffeomorph_fix_embedding_mpullback_eq_of_mpullback_eq fU
      (hθ.mpullback _ _) (hσ.mpullback _ _) hpullU fun q s hs ↦ by
        rw [congrFun hfU q]
        refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
          (SmoothForm.isAlt_bilinFormAt _ _).isRefl).2 fun v hv ↦ hnd q s hs v fun w ↦ ?_
        -- Read `w` as a tangent vector of `U`, so that `hv` applies to it.
        let w' : TangentSpace I (⟨f q, hsrc q⟩ : U) := w
        have h := hv w'
        rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul,
          SmoothBundleForm.eval₂_sub, smul_eq_mul, hθU, hσU] at h
        exact h
  rw [hfU] at hΘf hΘ1
  refine ⟨Θ, fun q ↦ ⟨(hΘf q).1, (hΘf q).2.2⟩,
    fun q hq ↦ hΘ1 q (SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦ ?_), hΘ⟩
  rw [hσU, hθU]
  exact hq v w

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M] in
/-- **Correcting a partial diffeomorphism by a diffeomorphism of an open subset of its source.**
Let `Ψ` be a partial diffeomorphism from `M` to `N`, `W` an open subset of its source, and `Θ` a
diffeomorphism of `W` pulling `Ψ^* σ` back to `θ` at every point of an open subset `A` of `W`. Then
`Ψ ∘ Θ` restricts to a diffeomorphism `φ` from `A`, read as an open subset `U₀` of `M`, onto an
open subset `U₁` of `N`, pulling the restriction of `σ` back to the restriction of `θ`. At every
point of `U₀` fixed by `Θ`, `φ` agrees with `Ψ`, and it has the same differential as `Ψ` where
moreover `Θ` has identity differential. -/
theorem exists_diffeomorph_opens_comp_eq_of_mpullback_eq {θ : SmoothTwoForm I M}
    {σ : SmoothTwoForm K N} (Ψ : PartialDiffeomorph I K M N ∞) {W : Opens M}
    (hWΨ : (W : Set M) ⊆ Ψ.source) (hΨW : ContMDiff I K ∞ (Ψ ∘ (Subtype.val : W → M)))
    (Θ : W ≃ₘ⟮I, I⟯ W) {A : Opens W}
    (hAΘ : ∀ z ∈ A, (SmoothForm.mpullback Θ Θ.contMDiff (SmoothForm.mpullback _ hΨW σ)).val z =
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal θ).val z) :
    ∃ (U₀ : Opens M) (hU₀ : U₀ ≤ W) (U₁ : Opens N) (φ : U₀ ≃ₘ⟮I, K⟯ U₁),
      (∀ x : W, (x : M) ∈ U₀ ↔ x ∈ A) ∧
      Subtype.val ∘ ⇑φ = (Ψ ∘ Subtype.val) ∘ Θ ∘ Opens.inclusion hU₀ ∧
      (∀ (x : W) (h : (x : M) ∈ U₀), Θ x = x → (φ ⟨x, h⟩ : N) = Ψ x ∧
        (mfderiv I I Θ x = ContinuousLinearMap.id ℝ (TangentSpace I x) →
          ∀ v, mfderiv I K φ ⟨x, h⟩ v = mfderiv I K Ψ x v)) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → N) contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  let U₀ : Opens M := ⟨Subtype.val '' (A : Set W),
    W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ A.isOpen⟩
  have hU₀ : U₀ ≤ W := Subtype.coe_image_subset (W : Set M) _
  have hU₀A (x : W) : (x : M) ∈ U₀ ↔ x ∈ A :=
    ⟨fun ⟨y, hy, h⟩ ↦ Subtype.ext h ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hιval : Subtype.val ∘ Opens.inclusion hU₀ = Subtype.val := Set.val_comp_inclusion hU₀
  have hι : ContMDiff I I ∞ (Opens.inclusion hU₀) := contMDiff_inclusion hU₀
  have hιx (x : W) (h : (x : M) ∈ U₀) : Opens.inclusion hU₀ ⟨x, h⟩ = x :=
    Subtype.ext (congrFun hιval _)
  obtain ⟨U₁, φ, hφ⟩ := Ψ.exists_diffeomorph_opens_comp_eq Θ hU₀
    fun z ↦ hWΨ (Θ (Opens.inclusion hU₀ z)).property
  refine ⟨U₀, hU₀, U₁, φ, hU₀A, hφ, fun x h hx ↦ ⟨?_, fun hx1 v ↦ ?_⟩, ?_⟩
  · rw [← Function.comp_apply (f := Subtype.val), hφ, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, hιx x h, hx]
  · -- By the chain rule, `dφ = dΨ ∘ dΘ ∘ dι`, where `dΘ` and `dι` are identities at `x`.
    rw [← Manifold.mfderiv_subtype_val_comp_apply, hφ,
      mfderiv_comp_apply _ (hΨW.mdifferentiableAt (by simp))
        ((Θ.contMDiff.comp hι).mdifferentiableAt (by simp)),
      mfderiv_comp_apply _ (Θ.contMDiff.mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp)),
      Manifold.mfderiv_comp_subtype_val_apply, Manifold.mfderiv_inclusion_apply, hιx x h, hx1]
    -- The base point `Θ (ι ⟨x, _⟩)` is `x` only propositionally; `mfderiv_congr_point`
    -- compares the differentials of `Ψ` at the two points as maps of model spaces.
    have hpt : (((Θ ∘ Opens.inclusion hU₀) ⟨x, h⟩ : W) : M) = x := by
      rw [Function.comp_apply, hιx x h, hx]
    exact DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := K) (f := Ψ) hpt) v
  · -- On `U₀`, the pullback by `φ` is the pullback along `ι` of the pullback by `Θ` of `Ψ^* σ`.
    rw [SmoothForm.mpullback_mpullback_of_comp_eq φ.contMDiff contMDiff_subtypeVal
      (Θ.contMDiff.comp hι) hΨW hφ, ← SmoothForm.mpullback_mpullback _ _ hι Θ.contMDiff]
    refine Subtype.ext (funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [SmoothForm.mpullback_apply _ hι, hAΘ _ ((hU₀A _).1 z.property),
      SmoothForm.coe_mpullback_subtype_val_apply, SmoothForm.coe_mpullback_subtype_val_apply]
    simp only [Manifold.mfderiv_inclusion_apply]
    -- The base point `ι z` of `W` is `z` in `M`, by `hιval`.
    exact congrArg (fun x : M ↦ θ.val x v) (congrFun hιval z)

/-- **Correcting a partial diffeomorphism to pull `σ` back to `θ` near `f(Q)`.** Let `θ` and `σ`
be closed two-forms on `M` and `N`, with `M` boundaryless, Hausdorff and second countable, let
`f : Q → M` be an embedded submanifold, and let `Ψ` be a partial diffeomorphism from `M` to
`N` whose source contains `f(Q)`. Suppose that `Ψ^* σ` and `θ` have the same pullback to `Q`, and
that their affine path `θ + s (Ψ^* σ - θ)`, `s ∈ [0, 1]`, is nondegenerate at every point of
`f(Q)`. Then there are open neighbourhoods `U₀` of `f(Q)` and `U₁` of `Ψ(f(Q))` and a
diffeomorphism `φ : U₀ → U₁` pulling the restriction of `σ` back to the restriction of `θ`, which
agrees with `Ψ` at every point of `f(Q)`. At every point of `f(Q)` where the differential of `Ψ`
carries `σ` to `θ` on the full ambient tangent space, `φ` has the same differential as `Ψ`. -/
theorem exists_diffeomorph_opens_eq_of_eval₂_mfderiv_eq (f : SmoothEmbedding J I ∞ Q M)
    {θ : SmoothTwoForm I M} (hθ : θ.IsClosed) {σ : SmoothTwoForm K N} (hσ : σ.IsClosed)
    (Ψ : PartialDiffeomorph I K M N ∞) (hsrc : ∀ q, f q ∈ Ψ.source)
    (hpull : ∀ q (u w : TangentSpace J q),
      SmoothBundleForm.eval₂ σ (Ψ (f q)) (mfderiv I K Ψ (f q) (mfderiv J I f q u))
          (mfderiv I K Ψ (f q) (mfderiv J I f q w)) =
        SmoothBundleForm.eval₂ θ (f q) (mfderiv J I f q u) (mfderiv J I f q w))
    (hnd : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : TangentSpace I (f q),
      (∀ w, SmoothBundleForm.eval₂ θ (f q) v w + s * (SmoothBundleForm.eval₂ σ (Ψ (f q))
        (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) - SmoothBundleForm.eval₂ θ (f q) v w) =
          0) → v = 0) :
    ∃ (U₀ : Opens M) (U₁ : Opens N) (φ : U₀ ≃ₘ⟮I, K⟯ U₁),
      (∀ q, ∃ h : f q ∈ U₀, (φ ⟨f q, h⟩ : N) = Ψ (f q) ∧
        ((∀ v w : TangentSpace I (f q), SmoothBundleForm.eval₂ σ (Ψ (f q))
          (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) = SmoothBundleForm.eval₂ θ (f q) v w) →
          ∀ v, mfderiv I K φ ⟨f q, h⟩ v = mfderiv I K Ψ (f q) v)) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → N) contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have hΨU : ContMDiff I K ∞ (Ψ ∘ (Subtype.val : U → M)) :=
    Ψ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun z ↦ z.property
  obtain ⟨Θ, hΘf, hΘ1, hΘ⟩ :=
    exists_partialDiffeomorph_source_mpullback_eq f hθ hσ Ψ hsrc hpull hnd hΨU
  -- The points of `U` over `f(Q)` are the points `⟨f q, _⟩`, which `Θ` fixes.
  have hfU {y : U} (hy : y ∈ Subtype.val ⁻¹' range f) : ∃ q, y = ⟨f q, hsrc q⟩ := by
    obtain ⟨q, hq⟩ := hy
    exact ⟨q, Subtype.ext hq.symm⟩
  -- Correct `Ψ` to `φ = Ψ ∘ Θ`, with `Θ` read in `M`, and view it as a diffeomorphism from its
  -- source onto its target.
  obtain ⟨φ, hφs, hφΨ, hφ⟩ := Ψ.exists_eqOn_mpullback_apply_eq_of_opens (by simp)
    (K := range f) (by rintro _ ⟨q, rfl⟩; exact hsrc q) Θ
    (fun y hy ↦ by obtain ⟨q, rfl⟩ := hfU hy; exact (hΘf q).1)
    (fun y hy ↦ by obtain ⟨q, rfl⟩ := hfU hy; exact (hΘf q).2)
  have hφcomp : Subtype.val ∘ φ.toDiffeomorphSourceTarget = φ ∘ Subtype.val :=
    funext φ.toDiffeomorphSourceTarget_apply_coe
  refine ⟨⟨φ.source, φ.open_source⟩, ⟨φ.target, φ.open_target⟩, φ.toDiffeomorphSourceTarget,
    fun q ↦ ⟨hφs (mem_range_self q), (φ.toDiffeomorphSourceTarget_apply_coe _).trans
      (hφΨ (mem_range_self q)), fun heq v ↦ ?_⟩, ?_⟩
  · -- By the chain rule, `dφ = dΨ ∘ dΘ`, where `dΘ` is the identity at `f q`.
    rw [Manifold.mfderiv_apply_of_subtype_val_comp_eq (I' := K) hφcomp v]
    obtain ⟨y, -, hyq, -, hdφ⟩ := hφ (f q) (hφs (mem_range_self q))
    obtain rfl : y = ⟨f q, hsrc q⟩ := Subtype.ext hyq
    refine (hdφ v).trans ?_
    rw [hΘ1 q heq]
    -- The base point `Θ y` is `f q` only propositionally; `mfderiv_congr_point` compares the
    -- differentials of `Ψ` at the two points as maps of model spaces.
    have hpt : ((Θ ⟨f q, hsrc q⟩ : U) : M) = f q := congrArg Subtype.val (hΘf q).2
    exact DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := K) (f := Ψ) hpt) v
  · -- At each point of the source, `φ` pulls `σ` back as `Θ` pulls back `Ψ^* σ`, that is to `θ`.
    refine Subtype.ext (funext fun z ↦ ?_)
    rw [SmoothForm.coe_mpullback_subtype_val_apply, SmoothForm.coe_mpullback,
      SmoothForm.coe_mpullback, mpullback_toDiffeomorphSourceTarget_apply]
    obtain ⟨y, hy, hyz, hpb, -⟩ := hφ z z.property
    rw [hpb σ.val, ← hyz, ← SmoothForm.coe_mpullback _ hΨU, hΘ y hy,
      SmoothForm.coe_mpullback_subtype_val_apply]

/-- **Correcting a partial diffeomorphism to pull `σ` back to `θ` near `f(Q)`, keeping its
differential along `f(Q)`.** Let `θ` and `σ` be
closed two-forms on `M` and `N`, with `M` boundaryless, Hausdorff and second countable, let
`f : Q → M` be an embedded submanifold along which `θ` is nondegenerate, and let `Ψ` be a
partial diffeomorphism from `M` to `N` whose source contains `f(Q)` and whose differential at each
point of `f(Q)` carries `σ` to `θ` on the full ambient tangent space. Then there are open
neighbourhoods `U₀` of `f(Q)` and `U₁` of `Ψ(f(Q))` and a diffeomorphism `φ : U₀ → U₁` pulling the
restriction of `σ` back to the restriction of `θ`, which agrees with `Ψ` at every point of `f(Q)`
and has the same differential as `Ψ` there. -/
theorem exists_diffeomorph_opens_mfderiv_eq_of_eval₂_eq (f : SmoothEmbedding J I ∞ Q M)
    {θ : SmoothTwoForm I M} (hθ : θ.IsClosed) (hnd : ∀ q, (θ.bilinFormAt (f q)).Nondegenerate)
    {σ : SmoothTwoForm K N} (hσ : σ.IsClosed) (Ψ : PartialDiffeomorph I K M N ∞)
    (hsrc : ∀ q, f q ∈ Ψ.source)
    (heq : ∀ q (v w : TangentSpace I (f q)),
      SmoothBundleForm.eval₂ σ (Ψ (f q)) (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) =
        SmoothBundleForm.eval₂ θ (f q) v w) :
    ∃ (U₀ : Opens M) (U₁ : Opens N) (φ : U₀ ≃ₘ⟮I, K⟯ U₁),
      (∀ q, ∃ h : f q ∈ U₀, (φ ⟨f q, h⟩ : N) = Ψ (f q) ∧
        ∀ v, mfderiv I K φ ⟨f q, h⟩ v = mfderiv I K Ψ (f q) v) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → N) contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  -- Along `f(Q)` the path `θ + s (Ψ^* σ - θ)` is constantly `θ`.
  obtain ⟨U₀, U₁, φ, hφ, hpull⟩ := exists_diffeomorph_opens_eq_of_eval₂_mfderiv_eq f hθ hσ Ψ hsrc
    (fun q u w ↦ heq q _ _) fun q s _ v hv ↦ (hnd q).1 v fun w ↦ by
      simpa only [heq, sub_self, mul_zero, add_zero, SmoothForm.bilinFormAt_apply] using hv w
  exact ⟨U₀, U₁, φ, fun q ↦ (hφ q).imp fun _ h ↦ ⟨h.1, h.2 (heq q)⟩, hpull⟩

section PrescribedDerivative

variable [FiniteDimensional ℝ F] [K.Boundaryless] [T2Space N] [SecondCountableTopology N]

/-- **Symplectic neighbourhood germs with a prescribed ambient derivative.** Let `θ` and `σ` be
closed two-forms on finite-dimensional boundaryless manifolds `M` and `N`, Hausdorff and second
countable, let `i : Q → M` be an embedded submanifold along which `θ` is nondegenerate, and
let `g : Q → N` be a smooth map inducing the topology of `Q`. Let `A q : T_{i q} M → T_{g q} N` be
linear isomorphisms, smooth in tangent coordinates, which extend the differential of `g` along `i`,
`A q ∘ d i_q = d g_q`, and carry `σ` to `θ`. Then there are open neighbourhoods `U₀` of `i(Q)` and
`U₁` of `g(Q)` and a diffeomorphism `φ : U₀ → U₁` pulling `σ` back to `θ`, with `φ (i q) = g q`
and `d φ_{i q} = A q` for every `q`.

For a diffeomorphism `e : Q → Q'` onto a second embedded submanifold `j : Q' → N`, the
case `g = j ∘ e` is a symplectomorphism of neighbourhoods with `φ ∘ i = j ∘ e` realizing a
symplectic bundle isomorphism `A : i^* TM → j^* TN` over `e`. -/
theorem exists_diffeomorph_opens_mfderiv_eq (i : SmoothEmbedding J I ∞ Q M) {g : Q → N}
    (hg : ContMDiff J K ∞ g) (hgi : Topology.IsInducing g)
    {θ : SmoothTwoForm I M} (hθ : θ.IsClosed) (hnd : ∀ q, (θ.bilinFormAt (i q)).Nondegenerate)
    {σ : SmoothTwoForm K N} (hσ : σ.IsClosed)
    {A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA : ∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q)
    (hAinv : ∀ q, (A q).IsInvertible)
    (hAi : ∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q)
    (hAσ : ∀ q (v w : TangentSpace I (i q)),
      SmoothBundleForm.eval₂ σ (g q) (A q v) (A q w) = SmoothBundleForm.eval₂ θ (i q) v w) :
    ∃ (U₀ : Opens M) (U₁ : Opens N) (φ : U₀ ≃ₘ⟮I, K⟯ U₁),
      (∀ q, ∃ h : i q ∈ U₀, (φ ⟨i q, h⟩ : N) = g q ∧ ∀ v, mfderiv I K φ ⟨i q, h⟩ v = A q v) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → N) contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · -- For empty `Q`, the empty open sets will do.
    have : IsEmpty (⊥ : Opens M) := ⟨fun x ↦ Set.notMem_empty (x : M) <| by
      simpa only [← SetLike.mem_coe, Opens.coe_bot] using x.property⟩
    have : IsEmpty (⊥ : Opens N) := ⟨fun y ↦ Set.notMem_empty (y : N) <| by
      simpa only [← SetLike.mem_coe, Opens.coe_bot] using y.property⟩
    let φ : (⊥ : Opens M) ≃ₘ⟮I, K⟯ (⊥ : Opens N) :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun x ↦ isEmptyElim x
        contMDiff_invFun := fun y ↦ isEmptyElim y }
    exact ⟨⊥, ⊥, φ, fun q ↦ isEmptyElim q, Subtype.ext (funext fun x ↦ isEmptyElim x)⟩
  -- Realize `A` as the differential of a partial diffeomorphism `Ψ`, then correct `Ψ` by the
  -- relative Moser theorem without changing its differential along `i(Q)`.
  obtain ⟨Ψ, hsrc, -, -, hval, hd⟩ := i.exists_partialDiffeomorph_mfderiv_eq hg hgi hA hAinv hAi
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  obtain rfl : g = Ψ ∘ i := funext fun q ↦ (hval q).symm
  obtain rfl : A = fun q ↦ mfderiv I K Ψ (i q) := funext fun q ↦ (hd q).symm
  exact exists_diffeomorph_opens_mfderiv_eq_of_eval₂_eq i hθ hnd hσ Ψ
    (fun q ↦ hsrc (mem_range_self q)) hAσ

/-- **Symplectic neighbourhood germs with a prescribed ambient derivative, characterized.** Along an
embedded submanifold `i : Q → M` with `θ` nondegenerate along it, a map `g : Q → N` and
linear maps `A q : T_{i q} M → T_{g q} N` are the restriction and the differentials along `i(Q)`
of a diffeomorphism of open neighbourhoods pulling `σ` back to `θ` exactly when `g` is smooth and
induces the topology of `Q`, `A` is smooth in tangent coordinates, each `A q` is invertible,
`A q ∘ d i_q = d g_q`, and each `A q` carries `σ` to `θ`. -/
theorem exists_diffeomorph_opens_mfderiv_eq_iff (i : SmoothEmbedding J I ∞ Q M) {g : Q → N}
    {θ : SmoothTwoForm I M} (hθ : θ.IsClosed) (hnd : ∀ q, (θ.bilinFormAt (i q)).Nondegenerate)
    {σ : SmoothTwoForm K N} (hσ : σ.IsClosed)
    {A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)} :
    (∃ (U₀ : Opens M) (U₁ : Opens N) (φ : U₀ ≃ₘ⟮I, K⟯ U₁),
      (∀ q, ∃ h : i q ∈ U₀, (φ ⟨i q, h⟩ : N) = g q ∧ ∀ v, mfderiv I K φ ⟨i q, h⟩ v = A q v) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → N) contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ) ↔
      ContMDiff J K ∞ g ∧ Topology.IsInducing g ∧
        (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
        (∀ q, (A q).IsInvertible) ∧ (∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q) ∧
        ∀ q (v w : TangentSpace I (i q)),
          SmoothBundleForm.eval₂ σ (g q) (A q v) (A q w) = SmoothBundleForm.eval₂ θ (i q) v w := by
  refine ⟨fun ⟨U₀, U₁, φ, hφ, hpull⟩ ↦ ?_, fun ⟨hg, hgi, hA, hAinv, hAi, hAσ⟩ ↦
    exists_diffeomorph_opens_mfderiv_eq i hg hgi hθ hnd hσ hA hAinv hAi hAσ⟩
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨fun q ↦ isEmptyElim q, (Topology.IsEmbedding.of_subsingleton g).isInducing,
      fun q ↦ isEmptyElim q, fun q ↦ isEmptyElim q, fun q ↦ isEmptyElim q, fun q ↦ isEmptyElim q⟩
  -- Read `φ` as a partial diffeomorphism `Ψ` from `M` to `N`, whose restriction and differentials
  -- along `i(Q)` are `g` and `A`.
  obtain ⟨q₀⟩ := id hQ
  have hU₀ : Nonempty U₀ := ⟨⟨i q₀, (hφ q₀).1⟩⟩
  let Ψ := φ.toPartialDiffeomorph.liftOpens hU₀
  have hsrc : range i ⊆ Ψ.source := by
    rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.liftOpens_source]
    exact ⟨⟨i q, (hφ q).1⟩, by simp, rfl⟩
  have hval (q : Q) : Ψ (i q) = g q := by
    obtain ⟨h, hφq, -⟩ := hφ q
    rw [← hφq]
    simpa only [Diffeomorph.coe_toPartialDiffeomorph] using
      φ.toPartialDiffeomorph.liftOpens_apply_coe ⟨i q, h⟩
  have hd (q : Q) : mfderiv I K Ψ (i q) = A q := by
    obtain ⟨h, -, hdφ⟩ := hφ q
    ext v
    have hv := φ.toPartialDiffeomorph.mfderiv_liftOpens_apply_coe ⟨i q, h⟩ v
    rw [Diffeomorph.coe_toPartialDiffeomorph] at hv
    exact hv.trans (hdφ v)
  -- `Ψ` carries `σ` to `θ` on its source, in particular along `i(Q)`.
  have hAσ (q : Q) (v w : TangentSpace I (i q)) :
      SmoothBundleForm.eval₂ σ (g q) (A q v) (A q w) = SmoothBundleForm.eval₂ θ (i q) v w := by
    have hz : SmoothBundleForm.eval₂ σ (Ψ (i q)) (mfderiv I K Ψ (i q) v)
        (mfderiv I K Ψ (i q) w) = SmoothBundleForm.eval₂ θ (i q) v w :=
      (φ.isSymplecticMapOn_toPartialDiffeomorph_liftOpens hU₀ hpull).apply
        (hsrc ⟨q, rfl⟩) v w
    rwa [hd q, hval q] at hz
  obtain ⟨hg, hgi, hA, hAinv, hAi⟩ :=
    (i.exists_partialDiffeomorph_mfderiv_eq_iff (g := g) (A := A)).1 ⟨Ψ, hsrc, hval, hd⟩
  exact ⟨hg, hgi, hA, hAinv, hAi, hAσ⟩

end PrescribedDerivative

end TauCeti.SmoothTwoForm
