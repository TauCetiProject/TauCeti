/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct.FiberScaling
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Orbit
import TauCeti.Algebra.Group.Action.Pointwise.Set
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Relative.Homotopy
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

/-!
# Moser's argument along a noncompact orbit

Let a Lie group `G`, not necessarily compact, act smoothly on manifolds `Y` and `M₂` preserving
closed two-forms `θ` on `Y` and `σ₂` on `M₂`, and let `Ψ` be a partial diffeomorphism from `Y` to
`M₂` with invariant source, commuting with the action, whose differential at a point `y₀` carries
`σ₂` to `θ` on the full tangent space, with `θ` nondegenerate at `y₀`. When the orbit of `y₀` has
an equivariant fibre-scaling homotopy, `Ψ` can be corrected to an equivariant partial
diffeomorphism which agrees with `Ψ` to first order along the orbit of `y₀`, with the same value
and the same differential, and pulls `σ₂` back to `θ` on a whole invariant neighbourhood of that
orbit
(`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_eqOn_orbit_of_eval₂_eq`). The model
case is the associated bundle `Y = G ×_K Z` of a linear representation `Z` of a closed subgroup
`K`, with `y₀ = [1, 0]` and the fibre scaling `[g, z] ↦ [g, t • z]` of
`TauCeti.BalancedProduct.fiberScaling`.

Combined with the equivariant tubes `G ×_K Z ≅ G • ι(V)` of proper actions
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`), this shows
that two orbits of proper symplectic actions with the same stabilizer and the same linear
symplectic data have equivariantly symplectomorphic invariant neighbourhoods, by a map with
prescribed differential at `x₁`
(`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_apply_eq_of_properSMul`). This is the
comparison step of the local normal form of Marle and of Guillemin and Sternberg for proper actions
of noncompact groups, in the form of Bates and Lerman: the orbit `G • x₁ ≅ G ⧸ K` need not be
compact. For compact `G` the comparison is
`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq`, which averages a primitive
over the normalized Haar measure of `G` and cuts the Moser field off near the compact orbit. Here
neither averaging nor a cut-off is used.

* **An invariant primitive.** The homotopy `S : Y × [0, 1] → Y` is a retraction onto the orbit at
  time `0` and the identity at time `1`, fixes the orbit at all times, and commutes with the action.
  On an invariant open neighbourhood `W` of the orbit stable under `S`, its homotopy operator
  `β = h (S^* Δ)` (`TauCeti.homotopyOperator`) of the closed invariant form `Δ = Ψ^* σ₂ - θ` is a
  primitive of `Δ`, since `Δ` vanishes along the orbit, onto which `S` retracts. It vanishes along
  the orbit, where `S` is stationary in time, and it is invariant because `S` is equivariant
  (`TauCeti.exists_relative_primitive_of_homotopy`). Since `Δ` vanishes along the orbit as a full
  ambient tensor, `β` moreover has zero first jet there
  (`TauCeti.hasFDerivAt_inChartAt_homotopyOperator_mpullback_of_forall_apply_eq`).
* **The flow domain.** Moser's argument then runs on the domain of the uncut Moser flow
  (`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_opens`), which is open,
  contains the zeros of `β` and is invariant under every symmetry of the data. The neighbourhood
  `W` is chosen inside the region where the path `θ + s Δ`, `s ∈ [0, 1]`, is nondegenerate, as the
  saturation `G • W₀` of a small neighbourhood `W₀` of `y₀` (`IsOpen.smul_left`): this uses no
  uniform radius around the noncompact orbit. The time-one map fixes the orbit, and has identity
  differential along it, where `β` has zero first jet.

## Main results

* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_eqOn_orbit_of_eval₂_eq`: Moser's
  argument along an orbit admitting an equivariant fibre-scaling homotopy, fixing the orbit to
  first order.
* `TauCeti.SmoothTwoForm.exists_partialDiffeomorph_of_eval₂_eq_of_homotopy`: two equivariant
  charts of such a model with the same symplectic data at `y₀` give equivariantly
  symplectomorphic neighbourhoods of the two image orbits.
* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_apply_eq_of_properSMul`: orbits of
  proper symplectic actions with the same linear data have equivariantly symplectomorphic
  neighbourhoods, by a map with the prescribed differential.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, §2.
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §6.2 and Theorem 7.4.
-/

public section

noncomputable section

open Function Set Manifold Filter TopologicalSpace
open scoped ContDiff Manifold Pointwise Topology

namespace TauCeti.SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold J ∞ Y] [T2Space Y]
  [MulAction G Y] [ContMDiffSMul I J ∞ G Y]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [MulAction G M₂] [ContMDiffSMul I I₂ ∞ G M₂]

omit [FiniteDimensional ℝ EY] [J.Boundaryless] [T2Space Y] in
/-- **The forms on an invariant source are invariant.** Let `Ψ` be a partial diffeomorphism from
`Y` to `M₂`, commuting with the action on its invariant source. Each `g ∈ G` acts on the open
submanifold `Ψ.source` of `Y` by a diffeomorphism preserving the restriction of an invariant form
`θ` on `Y` and the pullback `Ψ^* σ₂` of an invariant form `σ₂` on `M₂`. -/
private theorem mpullback_smul_subtype_source {θ : SmoothTwoForm J Y}
    (hθG : ∀ g : G, mpullback J J (g • ·) θ.val = θ.val) {σ₂ : SmoothTwoForm I₂ M₂}
    (hσ₂G : ∀ g : G, mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val) (Ψ : PartialDiffeomorph J I₂ Y M₂ ∞)
    (hΨS : ContMDiff J I₂ ∞ (Ψ ∘ (Subtype.val : (⟨Ψ.source, Ψ.open_source⟩ : Opens Y) → Y)))
    (hΨG : ∀ (g : G), ∀ y ∈ Ψ.source, Ψ (g • y) = g • Ψ y) (g : G)
    (hg : ∀ y, y ∈ (⟨Ψ.source, Ψ.open_source⟩ : Opens Y) ↔
      Diffeomorph.smul I J ∞ g y ∈ (⟨Ψ.source, Ψ.open_source⟩ : Opens Y)) :
    mpullback J J ((Diffeomorph.smul I J ∞ g).subtype hg)
        (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal θ).val =
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal θ).val ∧
    mpullback J J ((Diffeomorph.smul I J ∞ g).subtype hg) (SmoothForm.mpullback _ hΨS σ₂).val =
      (SmoothForm.mpullback _ hΨS σ₂).val := by
  refine ⟨?_, ?_⟩
  · rw [SmoothForm.coe_mpullback, mpullback_subtype_mpullback_subtype_val _ (by simp) hg]
    exact congrArg _ (hθG g)
  · have hcomp : (Ψ ∘ Subtype.val) ∘ (Diffeomorph.smul I J ∞ g).subtype hg =
        (g • ·) ∘ (Ψ ∘ Subtype.val) :=
      funext fun x ↦ by simp [hΨG g x x.property]
    rw [SmoothForm.coe_mpullback, ← mpullback_comp
      (((Diffeomorph.smul I J ∞ g).subtype hg).mdifferentiable (by simp))
      (hΨS.mdifferentiable (by simp)), hcomp, mpullback_comp (hΨS.mdifferentiable (by simp))
      ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp)), hσ₂G g]

omit [FiniteDimensional ℝ EY] [J.Boundaryless] [T2Space Y] in
/-- **Reading a partial diffeomorphism of the source of `Ψ` in `Y`.** Let `Φ'` be a partial
diffeomorphism of the open submanifold `Ψ.source` of `Y` pulling `Ψ^* σ₂` back to `θ` on its
source. Read in `Y` (`PartialDiffeomorph.liftOpens`) and composed with `Ψ`, it is a partial
diffeomorphism from `Y` to `M₂` with source `Φ'.source`, equal to `Ψ ∘ Φ'` there, which pulls `σ₂`
back to `θ` on its source. -/
private theorem trans_liftOpens_spec {θ : SmoothTwoForm J Y} {σ₂ : SmoothTwoForm I₂ M₂}
    (Ψ : PartialDiffeomorph J I₂ Y M₂ ∞)
    (hΨS : ContMDiff J I₂ ∞ (Ψ ∘ (Subtype.val : (⟨Ψ.source, Ψ.open_source⟩ : Opens Y) → Y)))
    (Φ' : PartialDiffeomorph J J (⟨Ψ.source, Ψ.open_source⟩ : Opens Y)
      (⟨Ψ.source, Ψ.open_source⟩ : Opens Y) ∞) (x₀ : (⟨Ψ.source, Ψ.open_source⟩ : Opens Y))
    (hΦ'σ : ∀ x ∈ Φ'.source, mpullback J J Φ' (SmoothForm.mpullback _ hΨS σ₂).val x =
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal θ).val x) :
    (∀ y, y ∈ ((Φ'.liftOpens ⟨x₀⟩ ⟨x₀⟩).trans Ψ).source ↔ ∃ x ∈ Φ'.source, (x : Y) = y) ∧
      (∀ x ∈ Φ'.source, (Φ'.liftOpens ⟨x₀⟩ ⟨x₀⟩).trans Ψ x = Ψ (Φ' x)) ∧
      IsSymplecticMapOn θ σ₂ ((Φ'.liftOpens ⟨x₀⟩ ⟨x₀⟩).trans Ψ)
        ((Φ'.liftOpens ⟨x₀⟩ ⟨x₀⟩).trans Ψ).source := by
  set Λ := Φ'.liftOpens ⟨x₀⟩ ⟨x₀⟩
  have hΛs {y : Y} : y ∈ Λ.source ↔ ∃ x ∈ Φ'.source, (x : Y) = y := by
    rw [PartialDiffeomorph.liftOpens_source, mem_image]
  have hΛ (x : (⟨Ψ.source, Ψ.open_source⟩ : Opens Y)) : Λ x = Φ' x := Φ'.liftOpens_apply_coe _ _ x
  have hsrcΦ {y : Y} : y ∈ (Λ.trans Ψ).source ↔ y ∈ Λ.source := by
    rw [PartialDiffeomorph.trans_source]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    obtain ⟨x, -, rfl⟩ := hΛs.1 h
    rw [mem_preimage, hΛ]
    exact (Φ' x).property
  refine ⟨fun y ↦ hsrcΦ.trans hΛs, fun x _ ↦ by rw [PartialDiffeomorph.coe_trans,
    Function.comp_apply, hΛ], isSymplecticMapOn_iff.2 fun y hy v w ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hΛs.1 (hsrcΦ.1 hy)
  have hΨx : Λ x ∈ Ψ.source := by
    rw [hΛ]
    exact (Φ' x).property
  -- Restricted to `Ψ.source`, the pullback of `σ₂` along `Ψ` is `Ψ^* σ₂`.
  have hσΨ : mpullback J J (Subtype.val : (⟨Ψ.source, Ψ.open_source⟩ : Opens Y) → Y)
      (mpullback J I₂ Ψ σ₂.val) = (SmoothForm.mpullback _ hΨS σ₂).val := by
    funext z
    rw [SmoothForm.coe_mpullback, mpullback_comp_at
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
      (Ψ.mdifferentiableAt (by simp) z.property)]
  -- So `Ψ ∘ Λ` pulls `σ₂` back as `Φ'` pulls back `Ψ^* σ₂`, which is `θ`.
  have h : mpullback J I₂ (Λ.trans Ψ) σ₂.val x = θ.val x := by
    rw [PartialDiffeomorph.coe_trans, mpullback_comp_at
      (Λ.mdifferentiableAt (by simp) (hsrcΦ.1 hy)) (Ψ.mdifferentiableAt (by simp) hΨx),
      mpullback_liftOpens_apply_coe Φ' (by simp) _ _ _ hx, hσΨ, hΦ'σ x hx,
      SmoothForm.coe_mpullback_subtype_val_apply]
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, ← mpullback_apply_pair, h]

omit [FiniteDimensional ℝ EY] [J.Boundaryless] [IsManifold J ∞ Y] [T2Space Y]
  [IsManifold I₂ ∞ M₂] in
/-- **Reading a partial diffeomorphism of the source of `Ψ` in `Y`, to first order.** If a partial
diffeomorphism `Φ'` of the open submanifold `Ψ.source` of `Y` fixes a point `x` of its source with
identity differential, then `Ψ ∘ Φ'`, read in `Y`, has the differential of `Ψ` at `x`. -/
private theorem mfderiv_trans_liftOpens_eq (Ψ : PartialDiffeomorph J I₂ Y M₂ ∞)
    (Φ' : PartialDiffeomorph J J (⟨Ψ.source, Ψ.open_source⟩ : Opens Y)
      (⟨Ψ.source, Ψ.open_source⟩ : Opens Y) ∞) (x₀ : (⟨Ψ.source, Ψ.open_source⟩ : Opens Y))
    {x : (⟨Ψ.source, Ψ.open_source⟩ : Opens Y)} (hx : x ∈ Φ'.source) (hfix : Φ' x = x)
    (hd : mfderiv J J Φ' x = ContinuousLinearMap.id ℝ (TangentSpace J (x : Y))) :
    mfderiv J I₂ ((Φ'.liftOpens ⟨x₀⟩ ⟨x₀⟩).trans Ψ) x = mfderiv J I₂ Ψ x := by
  have hΛ : Φ'.liftOpens ⟨x₀⟩ ⟨x₀⟩ x = x := by
    rw [PartialDiffeomorph.liftOpens_apply_coe]
    exact congrArg Subtype.val hfix
  have hsrc : (x : Y) ∈ ((Φ'.liftOpens ⟨x₀⟩ ⟨x₀⟩).trans Ψ).source := by
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.liftOpens_source]
    exact ⟨⟨x, hx, rfl⟩, by rw [mem_preimage, hΛ]; exact x.property⟩
  rw [PartialDiffeomorph.mfderiv_trans _ _ (by simp) hsrc]
  ext v
  rw [ContinuousLinearMap.comp_apply, PartialDiffeomorph.mfderiv_liftOpens_apply_coe, hd, hΛ]
  rfl

include I in
/-- **Moser's argument along an orbit with an equivariant fibre-scaling homotopy.** Let a Lie group
`G`, not necessarily compact, act smoothly on manifolds `Y` and `M₂`, preserving closed two-forms
`θ` on `Y` and `σ₂` on `M₂`. Let `Ψ` be a partial diffeomorphism from `Y` to `M₂` with invariant
source, commuting with the action, whose differential at a point `y₀` of its source carries `σ₂` to
`θ` on the full tangent space, with `θ` nondegenerate at `y₀`. Suppose that the orbit of `y₀` has a
smooth equivariant fibre-scaling homotopy `S`: `S 1` is the identity, `S 0` maps `Y` into the orbit
of `y₀`, every `S t` fixes `y₀`, and arbitrarily small neighbourhoods of `y₀` are stable under
`S t` for `t ∈ [0, 1]`. Then there is a `G`-equivariant partial diffeomorphism `Φ` from `Y` to
`M₂` with invariant source, which contains the orbit of `y₀` and agrees with `Ψ` there to first
order, with the same differential, and which pulls `σ₂` back to `θ` on its whole source. -/
theorem exists_equivariant_partialDiffeomorph_eqOn_orbit_of_eval₂_eq
    {θ : SmoothTwoForm J Y} (hθ : θ.IsClosed) (hθG : ∀ g : G, mpullback J J (g • ·) θ.val = θ.val)
    {σ₂ : SmoothTwoForm I₂ M₂} (hσ₂ : σ₂.IsClosed)
    (hσ₂G : ∀ g : G, mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val)
    (Ψ : PartialDiffeomorph J I₂ Y M₂ ∞) (hsrc : ∀ (g : G), ∀ y ∈ Ψ.source, g • y ∈ Ψ.source)
    (hΨG : ∀ (g : G), ∀ y ∈ Ψ.source, Ψ (g • y) = g • Ψ y) {y₀ : Y} (hy₀ : y₀ ∈ Ψ.source)
    (hnd : (θ.bilinFormAt y₀).Nondegenerate)
    (heq : ∀ v w : TangentSpace J y₀,
      σ₂.eval₂ (Ψ y₀) (mfderiv J I₂ Ψ y₀ v) (mfderiv J I₂ Ψ y₀ w) = θ.eval₂ y₀ v w)
    (S : ℝ → Y → Y) (hS : ContMDiff (J.prod 𝓘(ℝ)) J ∞ fun p : Y × ℝ ↦ S p.2 p.1)
    (hS1 : ∀ y, S 1 y = y) (hS0 : ∀ y, ∃ g : G, S 0 y = g • y₀)
    (hSG : ∀ (t : ℝ) (g : G) (y : Y), S t (g • y) = g • S t y) (hSy₀ : ∀ t, S t y₀ = y₀)
    (hSnhds : ∀ U ∈ 𝓝 y₀, ∃ W₀ : Set Y, IsOpen W₀ ∧ y₀ ∈ W₀ ∧ W₀ ⊆ U ∧
      ∀ y ∈ W₀, ∀ t ∈ Icc (0 : ℝ) 1, S t y ∈ W₀) :
    ∃ Φ : PartialDiffeomorph J I₂ Y M₂ ∞,
      (∀ g : G, g • y₀ ∈ Φ.source ∧ Φ (g • y₀) = Ψ (g • y₀)) ∧
      (∀ g : G, mfderiv J I₂ Φ (g • y₀) = mfderiv J I₂ Ψ (g • y₀)) ∧
      (∀ g : G, ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y) ∧
      IsSymplecticMapOn θ σ₂ Φ Φ.source := by
  -- Work on the open submanifold `S₀` of `Y`, the source of `Ψ`, with the forms `θ` and `Ψ^* σ₂`.
  set S₀ : Opens Y := ⟨Ψ.source, Ψ.open_source⟩
  have hΨS : ContMDiff J I₂ ∞ (Ψ ∘ (Subtype.val : S₀ → Y)) :=
    Ψ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun z ↦ z.property
  set θS := SmoothForm.mpullback (Subtype.val : S₀ → Y) contMDiff_subtypeVal θ
  set σS := SmoothForm.mpullback _ hΨS σ₂
  have hθSc : θS.IsClosed := hθ.mpullback _ _
  have hσSc : σS.IsClosed := hσ₂.mpullback _ _
  -- Each `g ∈ G` acts on `S₀` by a diffeomorphism preserving both forms.
  have hS₀ (g : G) (y : Y) : y ∈ S₀ ↔ Diffeomorph.smul I J ∞ g y ∈ S₀ :=
    ⟨fun h ↦ hsrc g y h, fun h ↦ (by simpa using hsrc g⁻¹ _ h : y ∈ Ψ.source)⟩
  set gS : G → S₀ ≃ₘ⟮J, J⟯ S₀ := fun g ↦ (Diffeomorph.smul I J ∞ g).subtype (hS₀ g)
  have hgS (g : G) (x : S₀) : (gS g x : Y) = g • (x : Y) := Diffeomorph.subtype_apply_coe _ _ x
  have hθSG (g : G) : mpullback J J (gS g) θS.val = θS.val :=
    (mpullback_smul_subtype_source hθG hσ₂G Ψ hΨS hΨG g (hS₀ g)).1
  have hσSG (g : G) : mpullback J J (gS g) σS.val = σS.val :=
    (mpullback_smul_subtype_source hθG hσ₂G Ψ hΨS hΨG g (hS₀ g)).2
  have hθSG' (g : G) : SmoothForm.mpullback (gS g) (gS g).contMDiff θS = θS :=
    Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans (hθSG g))
  have hσSG' (g : G) : SmoothForm.mpullback (gS g) (gS g).contMDiff σS = σS :=
    Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans (hσSG g))
  have hgg (g : G) (x : S₀) : gS g⁻¹ (gS g x) = x := Subtype.ext (by rw [hgS, hgS, inv_smul_smul])
  -- The path `θ + s (Ψ^* σ₂ - θ)` is nondegenerate at `y₀`, where `Ψ^* σ₂ = θ`, and its
  -- nondegeneracy is invariant.
  set x₀ : S₀ := ⟨y₀, hy₀⟩
  have hσθ₀ : σS.val x₀ = θS.val x₀ :=
    SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦ by
      rw [eval₂_mpullback_comp_subtype_val hΨS σ₂ x₀ v w, eval₂_mpullback_subtype_val]
      exact heq v w
  have hnd₀ (s : ℝ) : ((θS + s • (σS - θS)).bilinFormAt x₀).Nondegenerate := by
    have h : (θS + s • (σS - θS)).bilinFormAt x₀ = θS.bilinFormAt x₀ := LinearMap.ext₂ fun v w ↦ by
      simp only [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
      simp [hσθ₀]
    rw [h]
    exact (nondegenerate_bilinFormAt_mpullback_subtype_val_iff x₀).2 hnd
  have hndG (g : G) (x : S₀) (s : ℝ) :
      ((θS + s • (σS - θS)).bilinFormAt (gS g x)).Nondegenerate ↔
        ((θS + s • (σS - θS)).bilinFormAt x).Nondegenerate :=
    nondegenerate_bilinFormAt_diffeomorph_iff (gS g)
      (by rw [map_add, map_smul, map_sub, hθSG', hσSG']) x
  -- A neighbourhood of `y₀` in `Y` on which the path is nondegenerate, and inside it a smaller
  -- one `W₀` stable under the homotopy.
  obtain ⟨NS, hNS, hx₀NS, hndNS⟩ := exists_isOpen_forall_nondegenerate (σ₀ := θS) (σ₁ := σS)
    (isCompact_singleton (x := x₀)) fun x hx s _ ↦ (mem_singleton_iff.1 hx) ▸ hnd₀ s
  obtain ⟨W₀, hW₀, hy₀W₀, hW₀N, hW₀S⟩ := hSnhds _
    ((S₀.isOpen.isOpenMap_subtypeVal NS hNS).mem_nhds ⟨x₀, hx₀NS (mem_singleton x₀), rfl⟩)
  -- Its saturation `W` is open, invariant, stable under the homotopy and inside the source of `Ψ`.
  have : ContinuousSMul G Y := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  set W : Set Y := (univ : Set G) • W₀
  have hWo : IsOpen W := hW₀.smul_left
  have hW (y : Y) : y ∈ W ↔ ∃ g : G, g • y ∈ W₀ := mem_univ_smul_iff
  have hWG (g : G) (y : Y) : g • y ∈ W ↔ y ∈ W := smul_mem_univ_smul_iff g
  have hWS (y : Y) (hy : y ∈ W) : y ∈ S₀ := by
    obtain ⟨g, hg⟩ := (hW y).1 hy
    obtain ⟨x, -, hx⟩ := hW₀N hg
    have h := hsrc g⁻¹ _ x.property
    rwa [hx, inv_smul_smul] at h
  have hWt (y : Y) (hy : y ∈ W) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S t y ∈ W := by
    obtain ⟨g, hg⟩ := (hW y).1 hy
    exact (hW _).2 ⟨g, by rw [← hSG]; exact hW₀S _ hg t ht⟩
  -- On the open subset `W'` of `S₀` corresponding to `W`, the path is nondegenerate. By the
  -- definition of `W'`, a point of `S₀` lies in `W'` exactly when the underlying point lies in `W`.
  set W' : Opens S₀ := ⟨Subtype.val ⁻¹' W, hWo.preimage continuous_subtypeVal⟩
  have hW' (x : S₀) : x ∈ W' ↔ (x : Y) ∈ W := Iff.rfl
  have hgW' (g : G) (x : S₀) : x ∈ W' ↔ gS g x ∈ W' := by
    rw [hW', hW', hgS, hWG]
  have hnd' (x : S₀) (hx : x ∈ W') (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ((θS + s • (σS - θS)).bilinFormAt x).Nondegenerate := by
    obtain ⟨g, hg⟩ := (hW _).1 hx
    obtain ⟨x', hx', hxx'⟩ := hW₀N hg
    have h : x' = gS g x := Subtype.ext (by rw [hxx', hgS])
    exact (hndG g x s).1 (h ▸ hndNS x' hx' s hs)
  -- The homotopy restricts to `W'`, where it gives an invariant primitive of `Ψ^* σ₂ - θ`. By its
  -- definition, the value of `SW` is `S t` of the underlying point of `Y`.
  let SW : W' × Icc (0 : ℝ) 1 → W' := fun p ↦
    ⟨⟨S p.2 p.1.val.val, hWS _ (hWt _ p.1.property _ p.2.property)⟩,
      hWt _ p.1.property _ p.2.property⟩
  have hSWv (p : W' × Icc (0 : ℝ) 1) : ((SW p : S₀) : Y) = S p.2 ((p.1 : S₀) : Y) := rfl
  have hSW : ContMDiff (J.prod (𝓡∂ 1)) J ∞ SW := by
    refine (ContMDiff.subtypeVal_comp_iff W' SW).1 ((ContMDiff.subtypeVal_comp_iff S₀ _).1 ?_)
    exact hS.comp (((contMDiff_subtypeVal.comp contMDiff_subtypeVal).comp contMDiff_fst).prodMk
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have hΔ₀ : (σS - θS).val x₀ = 0 := by simp [hσθ₀]
  have hΔG (g : G) : mpullback J J (gS g) (σS - θS).val = (σS - θS).val := by
    rw [AddSubgroupClass.coe_sub, map_sub, hσSG, hθSG]
  obtain ⟨β, hdβ, hβ0, hβjet, hβG⟩ := exists_relative_primitive_of_homotopy (Δ := σS - θS)
    (hσSc.sub hθSc) SW hSW (fun x ↦ Subtype.ext (Subtype.ext (hS1 _))) fun x ↦ by
      obtain ⟨g, hg⟩ := hS0 x.val.val
      have hx : (SW (x, 0) : S₀) = gS g x₀ := Subtype.ext (by rw [hgS]; exact hg)
      rw [hx, ← hΔG g⁻¹]
      exact mpullback_apply_eq_zero (by rw [hgg]; exact hΔ₀)
  -- The points of the orbit of `y₀`, as points of `W'`, are fixed by the homotopy.
  have hxg (g : G) : gS g x₀ ∈ W' := by
    rw [hW', hgS]
    exact (hWG g y₀).2 ((hW y₀).2 ⟨1, by rwa [one_smul]⟩)
  have hSxg (g : G) (t : Icc (0 : ℝ) 1) : SW (⟨gS g x₀, hxg g⟩, t) = ⟨gS g x₀, hxg g⟩ :=
    Subtype.ext (Subtype.ext (by rw [hSWv, hgS, hSG, hSy₀]))
  have hβxg (g : G) : β.val ⟨gS g x₀, hxg g⟩ = 0 := hβ0 _ (hSxg g)
  -- There `β` also has zero first jet, since `Ψ^* σ₂ - θ` vanishes along the orbit.
  have hβjetg (g : G) := hβjet ⟨gS g x₀, hxg g⟩ (hSxg g)
    (by rw [← hΔG g⁻¹]; exact mpullback_apply_eq_zero (by rw [hgg]; exact hΔ₀))
    (by rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _)
  -- Moser's argument on the domain of the flow, in `W'`.
  obtain ⟨Φ', -, -, hΦ'K, hΦ'σ, hΦ'1, hΦ'G⟩ :=
    exists_partialDiffeomorph_fix_mpullback_eq_of_opens W' hθSc (β := β) hdβ hnd'
  -- The required map is `Ψ ∘ Φ'`, with `Φ'` read as a partial diffeomorphism of `Y`.
  obtain ⟨hsrcΦ, hΦv, hΦσ⟩ := trans_liftOpens_spec Ψ hΨS Φ' x₀ hΦ'σ
  refine ⟨_, fun g ↦ ?_, fun g ↦ ?_, fun g y hy ↦ ?_, hΦσ⟩
  · -- `Φ'` fixes the orbit of `y₀`, a zero set of `β`.
    obtain ⟨hs, -, hfix⟩ := hΦ'K ⟨gS g x₀, hxg g⟩ (hβxg g)
    have hy : g • y₀ = (gS g x₀ : Y) := (hgS g x₀).symm
    refine ⟨(hsrcΦ _).2 ⟨_, hs, hy.symm⟩, ?_⟩
    rw [hy, hΦv _ hs, hfix]
  · -- `Φ'` fixes the orbit of `y₀` to first order, where `β` has zero first jet.
    obtain ⟨hs, -, hfix⟩ := hΦ'K ⟨gS g x₀, hxg g⟩ (hβxg g)
    rw [← hgS g x₀]
    exact mfderiv_trans_liftOpens_eq Ψ Φ' x₀ hs hfix
      (hΦ'1 ⟨gS g x₀, hxg g⟩ (hβxg g) (hβjetg g))
  · -- `Φ'` commutes with the action, since the data are invariant.
    obtain ⟨x, hx, rfl⟩ := (hsrcΦ y).1 hy
    have hcomm (z : W') (t : Icc (0 : ℝ) 1) :
        SW ((gS g).subtype (hgW' g) z, t) = (gS g).subtype (hgW' g) (SW (z, t)) :=
      Subtype.ext (Subtype.ext (by
        rw [Diffeomorph.subtype_apply_coe, hgS, hSWv, hSWv, Diffeomorph.subtype_apply_coe, hgS,
          hSG]))
    obtain ⟨hgx, hΦg⟩ := hΦ'G (gS g) (hgW' g) (hθSG g) (hσSG g)
      (hβG (gS g) (hgW' g) (hΔG g) hcomm) x hx
    have hgx' : g • (x : Y) = (gS g x : Y) := (hgS g x).symm
    refine ⟨(hsrcΦ _).2 ⟨_, hgx, hgx'.symm⟩, ?_⟩
    rw [hgx', hΦv _ hgx, hΦv _ hx, hΦg, hgS, hΨG g _ (Φ' x).property]

/-! ### Orbits of proper actions with the same linear data -/

section Proper

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G]
  [FiniteDimensional ℝ E₂] [I₂.Boundaryless]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [MulAction G M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [DistribMulAction K EZ] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [FiniteDimensional ℝ E₂]
  [I₂.Boundaryless] [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [T2Space M₁] in
include I in
/-- **Two equivariant charts with the same symplectic first-order data along an orbit.** Let a
Lie group `G`, not necessarily compact, act smoothly on `Y`, `M₁` and `M₂`, preserving closed
two-forms `σ₁` on `M₁` and `σ₂` on `M₂`. Let `Φ₁ : Y → M₁` and `Φ₂ : Y → M₂` be equivariant maps
which are partial diffeomorphisms with invariant sources containing `y₀`, with `Φ₁` smooth, whose
pullbacks of the forms agree at `y₀`, with `σ₁` nondegenerate at `Φ₁ y₀`. If the orbit of `y₀` has
an equivariant fibre-scaling homotopy, as in
`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_eqOn_orbit_of_eval₂_eq`, then the two
images of the orbit have equivariantly symplectomorphic invariant neighbourhoods, by a map sending
`Φ₁ y₀` to `Φ₂ y₀` with differential `dΦ₂ ∘ dΦ₁⁻¹` there. -/
theorem exists_partialDiffeomorph_of_eval₂_eq_of_homotopy {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (hσ₁ : σ₁.IsClosed) (hσ₂ : σ₂.IsClosed)
    (hG₁ : ∀ g : G, mpullback I₁ I₁ (g • ·) σ₁.val = σ₁.val)
    (hG₂ : ∀ g : G, mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val)
    (Φ₁ : PartialDiffeomorph J I₁ Y M₁ ∞) (Φ₂ : PartialDiffeomorph J I₂ Y M₂ ∞)
    (hΦ₁ : ContMDiff J I₁ ∞ Φ₁) (hΦ₁G : ∀ (g : G) (y : Y), Φ₁ (g • y) = g • Φ₁ y)
    (hΦ₂G : ∀ (g : G) (y : Y), Φ₂ (g • y) = g • Φ₂ y)
    (hs₁ : ∀ (g : G), ∀ y ∈ Φ₁.source, g • y ∈ Φ₁.source)
    (hs₂ : ∀ (g : G), ∀ y ∈ Φ₂.source, g • y ∈ Φ₂.source) {y₀ : Y} (h₁ : y₀ ∈ Φ₁.source)
    (h₂ : y₀ ∈ Φ₂.source) (hnd : (σ₁.bilinFormAt (Φ₁ y₀)).Nondegenerate)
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
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source ∧
      ∀ a : TangentSpace J y₀,
        mfderiv I₁ I₂ Φ (Φ₁ y₀) (mfderiv J I₁ Φ₁ y₀ a) = mfderiv J I₂ Φ₂ y₀ a := by
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := Y) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₁) (G := G) (M := M₁) (n := ∞)
  -- The pulled back form `θ = Φ₁^* σ₁` on `Y` is closed, invariant and nondegenerate at `y₀`.
  set θ := SmoothForm.mpullback Φ₁ hΦ₁ σ₁
  have hθG (g : G) : mpullback _ _ (g • ·) θ.val = θ.val :=
    SmoothForm.mpullback_smul_mpullback_of_map_smul hΦ₁ (hΦ₁G g) (hG₁ g)
  have hinv := Φ₁.isInvertible_mfderiv (by simp) h₁
  have hndθ : (θ.bilinFormAt y₀).Nondegenerate :=
    (nondegenerate_bilinFormAt_mpullback_iff hΦ₁ σ₁ ⟨hinv.injective, hinv.surjective⟩).2 hnd
  -- Moser's argument along the orbit of `y₀` corrects `Φ₂` to `Ψ` with `Ψ^* σ₂ = θ`.
  obtain ⟨Ψ, hΨ0, hΨd, hΨG, hΨσ⟩ := exists_equivariant_partialDiffeomorph_eqOn_orbit_of_eval₂_eq
    (I := I) (hσ₁.mpullback _ _) hθG hσ₂ hG₂ Φ₂ hs₂ (fun g y _ ↦ hΦ₂G g y) h₂ hndθ
    (fun v w ↦ by rw [SmoothForm.eval₂_mpullback]; exact heq v w) S hS hS1 hS0 hSG hSy₀ hSnhds
  have h0 := hΨ0 1
  rw [one_smul] at h0
  have hd0 := hΨd 1
  rw [one_smul] at hd0
  -- Glue `Ψ ∘ Φ₁⁻¹` on the invariant open set `Ψ.source ∩ Φ₁.source`.
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦd⟩ :=
    exists_equivariant_partialDiffeomorph_eval₂_eq_of_eval₂_eq_on (σ₁ := σ₁) (σ₂ := σ₂) Φ₁ Ψ
      (Ψ.open_source.inter Φ₁.open_source) inter_subset_right inter_subset_left
      (fun g y hy ↦ ⟨⟨(hΨG g y hy.1).1, hs₁ g y hy.2⟩, hΦ₁G g y, (hΨG g y hy.1).2⟩)
      (fun y hy a b ↦ (hΨσ.apply hy.1 a b).trans (SmoothForm.eval₂_mpullback _ _ _ _ _ _))
      (y₀ := y₀) ⟨h0.1, h₁⟩
  exact ⟨Φ, hx, hΦx.trans h0.2, hΦG, isSymplecticMapOn_iff.2 hΦσ,
    fun a ↦ (hΦd a).trans (DFunLike.congr_fun hd0 a)⟩

omit [FiniteDimensional ℝ EY] [J.Boundaryless] [IsManifold J ∞ Y] [T2Space Y]
  [ContMDiffSMul I J ∞ G Y] in
/-- **Orbits of proper actions with the same linear symplectic data have equivariantly
symplectomorphic neighbourhoods.** Let a Lie group `G`, not necessarily compact, act smoothly and
properly on boundaryless Hausdorff manifolds `M₁` and `M₂`, preserving closed two-forms `σ₁` and
`σ₂`. Let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same stabilizer `K`, compact by properness, with a Lie
group structure of dimension `dim 𝔤_{x₁}`, and let `σ₁` be nondegenerate at `x₁`. Let
`L : Z → T_{x₁} M₁` be a linear slice at `x₁`: an injective linear map from a smooth
representation `Z` of `K`, intertwining the action of `K` on `Z` with its tangent representation,
whose range is a complement of the orbit tangent space `𝔤 · x₁`. Let
`A : T_{x₁} M₁ ≃ T_{x₂} M₂` be a linear isomorphism which sends `ξ_{M₁}(x₁)` to `ξ_{M₂}(x₂)` for
every `ξ ∈ 𝔤`, intertwines the tangent representations of `K`, and pulls `σ₂` back to `σ₁`. Then
there is a `G`-equivariant partial diffeomorphism `Φ` from a `G`-invariant neighbourhood of `x₁`
into `M₂`, with `Φ x₁ = x₂` and differential `A` at `x₁`, which pulls `σ₂` back to `σ₁`.

For compact `G` this is `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq`,
proved by averaging over `G`. -/
theorem exists_equivariant_partialDiffeomorph_apply_eq_of_properSMul [ProperSMul G M₁]
    [ProperSMul G M₂] {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂} (hσ₁ : σ₁.IsClosed)
    (hσ₂ : σ₂.IsClosed) (hG₁ : ∀ g : G, mpullback I₁ I₁ (g • ·) σ₁.val = σ₁.val)
    (hG₂ : ∀ g : G, mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val)
    {x₁ : M₁} {x₂ : M₂} (hnd : (σ₁.bilinFormAt x₁).Nondegenerate)
    (hK₁ : (K : Set G) = MulAction.stabilizer G x₁) (hK₂ : (K : Set G) = MulAction.stabilizer G x₂)
    (hF : Module.finrank ℝ F =
      Module.finrank ℝ ((InfinitesimalAction.fundamental I G I₁ M₁).isotropy x₁))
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
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source ∧
      ∀ v : TangentSpace I₁ x₁, mfderiv I₁ I₂ Φ x₁ v = A v := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M₁ := ContMDiffSMul.continuousSMul (I := I) (I' := I₁) ∞
  have : IsClosed (K : Set G) :=
    hK₁ ▸ TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const)
  -- Tubes `G ×_K Z ≅ G • ι(V)` around both orbits, with the linear slices `L` and `A ∘ L`.
  obtain ⟨ι₁, V₁, Φ₁, hι₁, hι₁0, -, -, h0V₁, -, hΦ₁, hs₁, -, -, hd₁⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq hK₁ hF L hLinj hLc
      hL
  obtain ⟨ι₂, V₂, Φ₂, -, hι₂0, -, -, h0V₂, -, hΦ₂, hs₂, -, -, hd₂⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq hK₂
      (isotropy_fundamental_eq_of_apply_fundamental_eq (A := A.toContinuousLinearMap) A.injective
        hAG ▸ hF) _ (A.injective.comp hLinj)
      (isCompl_orbitTangent_range_comp hLc hAG)
      (comp_smul_eq_mfderiv_smul_comp (A := A.toContinuousLinearMap) hL hAK)
  -- Compare them on the balanced product `Y = G ×_K Z`, along the orbit of `y₀ = [1, 0]`.
  let _ := BalancedProduct.rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have : ContinuousSMul K EZ := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EZ)) ∞
  have := ContMDiffSMul.contMDiffConstSMul I
    (I' := 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))) (G := G)
    (M := BalancedProduct K K.RightTranslation EZ) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₁) (G := G) (M := M₁) (n := ∞)
  set y₀ : BalancedProduct K K.RightTranslation EZ :=
    BalancedProduct.mk K (K.toRightTranslation 1) 0 with hy₀
  have hx₁ : Φ₁ y₀ = x₁ := by rw [hΦ₁, BalancedProduct.liftRightTranslation_mk_one, hι₁0]
  have hx₂ : Φ₂ y₀ = x₂ := by rw [hΦ₂, BalancedProduct.liftRightTranslation_mk_one, hι₂0]
  have hsrcG (V : Set EZ) (g : G) (y : BalancedProduct K K.RightTranslation EZ)
      (hy : ∃ h, ∃ z ∈ V, y = BalancedProduct.mk K (K.toRightTranslation h) z) :
      ∃ h, ∃ z ∈ V, g • y = BalancedProduct.mk K (K.toRightTranslation h) z := by
    obtain ⟨g', z, hz, rfl⟩ := hy
    exact ⟨g * g', z, hz, BalancedProduct.smul_mk_toRightTranslation g g' z⟩
  have h₁ (g : G) : g • y₀ ∈ Φ₁.source := hs₁ ▸ ⟨g, 0, h0V₁, by simp [hy₀]⟩
  have h₂ (g : G) : g • y₀ ∈ Φ₂.source := hs₂ ▸ ⟨g, 0, h0V₂, by simp [hy₀]⟩
  -- On `dq (ξ, z)` the tubes have differentials `ξ_M(x₁) + L z` and `ξ_M(x₂) + A (L z)`.
  have hq := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have hdA (a : TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) y₀) :
      mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) I₂ Φ₂ y₀ a =
        A (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) I₁ Φ₁ y₀ a) := by
    obtain ⟨⟨ξ, z⟩, rfl⟩ := hq.surjective_mfderiv (by simp) (K.toRightTranslation 1, 0) a
    have h : InfinitesimalAction.fundamental I G I₂ M₂ ξ x₂ + A (L z) =
        A (InfinitesimalAction.fundamental I G I₁ M₁ ξ x₁ + L z) := by rw [map_add, hAG ξ]
    exact (hd₂ ξ z).trans (h.trans (congrArg A (hd₁ ξ z).symm))
  -- The tube `Φ₁` is smooth, as the lift of the smooth `ι₁` (`contMDiff_liftRightTranslation`).
  have hΦ₁s : ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) I₁ ∞ Φ₁ := by
    rw [hΦ₁]
    exact BalancedProduct.contMDiff_liftRightTranslation hι₁
  -- Moser's argument along the orbit of `y₀`, by fibre scaling, compares the two tubes.
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦd⟩ := exists_partialDiffeomorph_of_eval₂_eq_of_homotopy (I := I)
    hσ₁ hσ₂ hG₁ hG₂ Φ₁ Φ₂ hΦ₁s
    (fun g y ↦ by rw [hΦ₁]; exact BalancedProduct.liftRightTranslation_smul ι₁ g y)
    (fun g y ↦ by rw [hΦ₂]; exact BalancedProduct.liftRightTranslation_smul ι₂ g y)
    (fun g y hy ↦ by rw [hs₁] at hy ⊢; exact hsrcG V₁ g y hy)
    (fun g y hy ↦ by rw [hs₂] at hy ⊢; exact hsrcG V₂ g y hy)
    (by simpa using h₁ 1) (by simpa using h₂ 1) (hx₁ ▸ hnd)
    (fun a b ↦ by rw [hdA, hdA, hx₁, hx₂]; exact hA _ _)
    (fun t ↦ BalancedProduct.fiberScaling K t) BalancedProduct.contMDiff_fiberScaling_prod
    (fun y ↦ congrFun BalancedProduct.fiberScaling_one y)
    BalancedProduct.exists_fiberScaling_zero_eq_smul BalancedProduct.fiberScaling_smul
    (fun t ↦ BalancedProduct.fiberScaling_mk_zero t _)
    fun U hU ↦ BalancedProduct.exists_isOpen_subset_fiberScaling_mem hU
  rw [← hx₁]
  refine ⟨Φ, hx, by rw [hΦx, hx₂], hΦG, hΦσ, fun v ↦ ?_⟩
  -- Every tangent vector at `x₁` is `dΦ₁ a`, where `dΦ = dΦ₂ ∘ dΦ₁⁻¹` and `dΦ₂ = A ∘ dΦ₁`.
  obtain ⟨a, rfl⟩ := (Φ₁.isInvertible_mfderiv (by simp) (by simpa using h₁ 1)).surjective v
  exact (hΦd a).trans (hdA a)

end Proper

end TauCeti.SmoothTwoForm
