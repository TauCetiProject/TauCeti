/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Hyperbolic sets of diffeomorphisms and Anosov diffeomorphisms

Let `f` be a `C¹` diffeomorphism of a manifold `M` whose tangent spaces carry the norms of a
Riemannian metric, registered through `Bundle.RiemannianBundle`. A *hyperbolic splitting* of `f`
over a set `Λ` mapped into itself by `f` (`TauCeti.HyperbolicSplitting`) consists of constants
`C > 0` and `0 < λ < 1` and, at every `x ∈ Λ`, complementary subspaces `E^s_x` and `E^u_x` of
`T_xM` carried by `Df_x` onto `E^s_(fx)` and `E^u_(fx)`, such that `|D(fⁿ)_x v| ≤ Cλⁿ|v|` on
`E^s_x` and `|D(f⁻ⁿ)_x v| ≤ Cλⁿ|v|` on `E^u_x` for all `n ≥ 0`. The splitting is not required to
be continuous in `x`.

A compact set `Λ` with `f(Λ) = Λ` is a *hyperbolic set* of `f` (`TauCeti.IsHyperbolicSet`) when
the metric varies continuously (`IsContinuousRiemannianBundle`) and `f` has a hyperbolic splitting
over `Λ`, and `f` is *Anosov* (`TauCeti.IsAnosov`) when `M` is compact and is itself a hyperbolic
set.

Continuity of the metric is part of the definition: for a discontinuous metric the estimates
depend on the metric, and an irrational rotation of the torus would satisfy them. For continuous
metrics they do not depend on the metric, since any two are uniformly equivalent on a compact set.

## Main definitions

* `TauCeti.HyperbolicSplitting I f Λ`: a hyperbolic splitting of `f` over `Λ`, with its
  constants.
* `TauCeti.IsHyperbolicSet I f Λ`: the metric is continuous and `Λ` is a compact hyperbolic set
  of `f` with `f(Λ) = Λ`.
* `TauCeti.IsAnosov I f`: `M` is compact and is a hyperbolic set of `f`.

## Main results

* `TauCeti.IsHyperbolicSet.subset`: a closed subset `Λ'` of a hyperbolic set with `f(Λ') = Λ'`
  is hyperbolic. `TauCeti.HyperbolicSplitting.mono` restricts a splitting to such a subset with
  the same constants.
* `TauCeti.isHyperbolicSet_empty`: for a continuous metric, the empty set is a hyperbolic set of
  every diffeomorphism.
* `TauCeti.isHyperbolicSet_refl_iff`: if the model space is nontrivial and the metric
  continuous, a set is hyperbolic for the identity exactly when it is empty, and
  `TauCeti.not_isAnosov_refl`: the identity of a nonempty manifold of positive dimension is not
  Anosov.

## References

* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), Part I, §1.3.
* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A hyperbolic splitting of a `C¹` diffeomorphism `f` over a set `Λ` with `f(Λ) ⊆ Λ`: constants
`C > 0` and `0 < λ < 1` and, at every `x ∈ Λ`, complementary subspaces `E^s_x`, `E^u_x` of
`T_xM` with `Df_x(E^s_x) = E^s_(fx)` and `Df_x(E^u_x) = E^u_(fx)`, such that
`|D(fⁿ)_x v| ≤ Cλⁿ|v|` for `v ∈ E^s_x` and `|D(f⁻ⁿ)_x v| ≤ Cλⁿ|v|` for `v ∈ E^u_x`, for all
`n ≥ 0`. The norms are those of the Riemannian metric on the tangent bundle;
`TauCeti.IsHyperbolicSet` adds the continuity of the metric. The subspaces are indexed by the
points of `Λ` only. -/
@[ext]
structure HyperbolicSplitting (f : M ≃ₘ^1⟮I, I⟯ M) (Λ : Set M) where
  /-- The multiplicative constant `C` of the hyperbolicity estimates. -/
  C : ℝ
  /-- The contraction rate `λ` of the hyperbolicity estimates. -/
  rate : ℝ
  /-- The stable subspace `E^s_x` of `T_xM`. -/
  stable : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))
  /-- The unstable subspace `E^u_x` of `T_xM`. -/
  unstable : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))
  mapsTo : MapsTo f Λ Λ
  C_pos : 0 < C
  rate_pos : 0 < rate
  rate_lt_one : rate < 1
  isCompl : ∀ x : Λ, IsCompl (stable x) (unstable x)
  map_stable : ∀ x : Λ,
    (stable x).map (mfderiv I I f x).toLinearMap = stable ⟨f x, mapsTo x.property⟩
  map_unstable : ∀ x : Λ,
    (unstable x).map (mfderiv I I f x).toLinearMap = unstable ⟨f x, mapsTo x.property⟩
  norm_stable_le : ∀ x : Λ, ∀ n : ℕ, ∀ v ∈ stable x,
    ‖mfderiv I I (⇑f)^[n] x v‖ ≤ C * rate ^ n * ‖v‖
  norm_unstable_le : ∀ x : Λ, ∀ n : ℕ, ∀ v ∈ unstable x,
    ‖mfderiv I I (⇑f.symm)^[n] x v‖ ≤ C * rate ^ n * ‖v‖

/-- A compact set `Λ` with `f(Λ) = Λ` is a hyperbolic set of a `C¹` diffeomorphism `f`, for the
norms of the Riemannian metric on the tangent bundle, when this metric varies continuously and
`f` has a hyperbolic splitting over `Λ`. -/
def IsHyperbolicSet [IsManifold I 1 M] (f : M ≃ₘ^1⟮I, I⟯ M) (Λ : Set M) : Prop :=
  IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) ∧ IsCompact Λ ∧ ⇑f '' Λ = Λ ∧
    Nonempty (HyperbolicSplitting I f Λ)

/-- A `C¹` diffeomorphism `f` is Anosov when `M` is compact and is itself a hyperbolic set of
`f`. -/
def IsAnosov [IsManifold I 1 M] (f : M ≃ₘ^1⟮I, I⟯ M) : Prop :=
  CompactSpace M ∧ IsHyperbolicSet I f univ

variable {I}

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- A family of subspaces of the tangent spaces at the points of a set `Λ` takes equal values at
equal base points. -/
theorem tangentSubspace_congr {Λ : Set M} (P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    {x y : Λ} (h : (x : M) = y) : P x = P y := by
  obtain rfl : x = y := Subtype.ext h
  rfl

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ Λ' : Set M}

/-- The hyperbolicity bound `C λⁿ K` tends to zero as `n → ∞`. -/
theorem tendsto_C_mul_rate_pow_mul (S : HyperbolicSplitting I f Λ) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ S.C * S.rate ^ n * K) atTop (𝓝 0) := by
  simpa only [mul_zero, zero_mul] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one S.rate_pos.le S.rate_lt_one).const_mul S.C).mul_const K

/-- For `K ≥ 0`, the hyperbolicity bound `C λⁿ K` is at most `C K`. -/
theorem C_mul_rate_pow_mul_le (S : HyperbolicSplitting I f Λ) (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    S.C * S.rate ^ n * K ≤ S.C * K :=
  mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right S.C_pos.le (pow_le_one₀ S.rate_pos.le S.rate_lt_one.le)) hK

/-- For `K ≥ 0`, the hyperbolicity bound `C λⁿ K` is monotone in the constant and the rate. -/
theorem C_mul_rate_pow_mul_le_of_le (S : HyperbolicSplitting I f Λ) {C r : ℝ} (hC : S.C ≤ C)
    (hr : S.rate ≤ r) (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    S.C * S.rate ^ n * K ≤ C * r ^ n * K :=
  mul_le_mul_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ S.rate_pos.le hr n)
    (pow_nonneg S.rate_pos.le n) (S.C_pos.le.trans hC)) hK

/-- The restriction of a hyperbolic splitting over `Λ` to a subset `Λ'` mapped into itself by
`f`, with the same subspaces and constants. -/
@[expose, simps]
def mono (S : HyperbolicSplitting I f Λ) (h : Λ' ⊆ Λ) (hf : MapsTo f Λ' Λ') :
    HyperbolicSplitting I f Λ' where
  C := S.C
  rate := S.rate
  stable x := S.stable (inclusion h x)
  unstable x := S.unstable (inclusion h x)
  mapsTo := hf
  C_pos := S.C_pos
  rate_pos := S.rate_pos
  rate_lt_one := S.rate_lt_one
  isCompl x := S.isCompl (inclusion h x)
  map_stable x := S.map_stable (inclusion h x)
  map_unstable x := S.map_unstable (inclusion h x)
  norm_stable_le x := S.norm_stable_le (inclusion h x)
  norm_unstable_le x := S.norm_unstable_le (inclusion h x)

/-- Stable subspaces of a hyperbolic splitting at equal base points agree. -/
theorem stable_congr (S : HyperbolicSplitting I f Λ) {x y : Λ} (h : (x : M) = y) :
    S.stable x = S.stable y :=
  tangentSubspace_congr S.stable h

/-- Unstable subspaces of a hyperbolic splitting at equal base points agree. -/
theorem unstable_congr (S : HyperbolicSplitting I f Λ) {x y : Λ} (h : (x : M) = y) :
    S.unstable x = S.unstable y :=
  tangentSubspace_congr S.unstable h

variable (I f) in
/-- The trivial hyperbolic splitting over the empty set, with zero subspaces, `C = 1` and
`λ = 1 / 2`. -/
def empty : HyperbolicSplitting I f ∅ where
  C := 1
  rate := 1 / 2
  stable _ := ⊥
  unstable _ := ⊥
  mapsTo := mapsTo_empty _ _
  C_pos := one_pos
  rate_pos := by norm_num
  rate_lt_one := by norm_num
  isCompl x := x.property.elim
  map_stable x := x.property.elim
  map_unstable x := x.property.elim
  norm_stable_le x := x.property.elim
  norm_unstable_le x := x.property.elim

end HyperbolicSplitting

variable [IsManifold I 1 M] {f : M ≃ₘ^1⟮I, I⟯ M} {Λ Λ' : Set M}

theorem isHyperbolicSet_iff : IsHyperbolicSet I f Λ ↔
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) ∧ IsCompact Λ ∧
      ⇑f '' Λ = Λ ∧ Nonempty (HyperbolicSplitting I f Λ) :=
  Iff.rfl

/-- A compact set `Λ` with `f(Λ) = Λ` carrying a hyperbolic splitting of `f` is a hyperbolic set
of `f`, for a continuous Riemannian metric. -/
theorem IsHyperbolicSet.mk [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hcompact : IsCompact Λ) (himage : ⇑f '' Λ = Λ) (S : HyperbolicSplitting I f Λ) :
    IsHyperbolicSet I f Λ :=
  ⟨inferInstance, hcompact, himage, ⟨S⟩⟩

theorem IsHyperbolicSet.isContinuousRiemannianBundle (h : IsHyperbolicSet I f Λ) :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  h.1

theorem IsHyperbolicSet.isCompact (h : IsHyperbolicSet I f Λ) : IsCompact Λ :=
  h.2.1

theorem IsHyperbolicSet.image_eq (h : IsHyperbolicSet I f Λ) : ⇑f '' Λ = Λ :=
  h.2.2.1

/-- A hyperbolic set is mapped into itself by `f⁻¹`. -/
theorem IsHyperbolicSet.mapsTo_symm (h : IsHyperbolicSet I f Λ) : MapsTo f.symm Λ Λ :=
  (f.image_eq_preimage_symm Λ ▸ h.image_eq).ge

theorem IsHyperbolicSet.nonempty_hyperbolicSplitting (h : IsHyperbolicSet I f Λ) :
    Nonempty (HyperbolicSplitting I f Λ) :=
  h.2.2.2

/-- A closed subset `Λ'` of a hyperbolic set with `f(Λ') = Λ'` is hyperbolic. See
`TauCeti.HyperbolicSplitting.mono` for the restriction of a splitting, which keeps its
constants. -/
theorem IsHyperbolicSet.subset (h : IsHyperbolicSet I f Λ) (hcl : IsClosed Λ') (hsub : Λ' ⊆ Λ)
    (himage : ⇑f '' Λ' = Λ') : IsHyperbolicSet I f Λ' :=
  have := h.isContinuousRiemannianBundle
  .mk (h.isCompact.of_isClosed_subset hcl hsub) himage
    (h.nonempty_hyperbolicSplitting.some.mono hsub (mapsTo_iff_image_subset.2 himage.subset))

theorem isAnosov_iff : IsAnosov I f ↔ CompactSpace M ∧ IsHyperbolicSet I f univ :=
  Iff.rfl

/-- A `C¹` diffeomorphism of a compact manifold for which the whole manifold is a hyperbolic set
is Anosov. -/
theorem IsAnosov.mk [CompactSpace M] (h : IsHyperbolicSet I f univ) : IsAnosov I f :=
  ⟨inferInstance, h⟩

theorem IsAnosov.compactSpace (h : IsAnosov I f) : CompactSpace M :=
  h.1

theorem IsAnosov.isHyperbolicSet (h : IsAnosov I f) : IsHyperbolicSet I f univ :=
  h.2

theorem IsAnosov.isContinuousRiemannianBundle (h : IsAnosov I f) :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  h.isHyperbolicSet.isContinuousRiemannianBundle

variable (I f) in
/-- For a continuous Riemannian metric, the empty set is a hyperbolic set of every `C¹`
diffeomorphism. -/
@[simp]
theorem isHyperbolicSet_empty [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    IsHyperbolicSet I f ∅ :=
  .mk isCompact_empty (image_empty _) (HyperbolicSplitting.empty I f)

/-- If the model space is nontrivial and the metric continuous, a set is hyperbolic for the
identity exactly when it is empty. -/
@[simp]
theorem isHyperbolicSet_refl_iff [Nontrivial E]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    IsHyperbolicSet I (Diffeomorph.refl I M 1) Λ ↔ Λ = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isHyperbolicSet_empty I _⟩
  -- `D(idⁿ)` is the identity, so the estimates force `E^s_x = E^u_x = 0`, which cannot be
  -- complementary in a nonzero tangent space.
  obtain ⟨S⟩ := h.nonempty_hyperbolicSplitting
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  have hzero : ∀ p : Submodule ℝ (TangentSpace I x),
      (∀ n : ℕ, ∀ v ∈ p,
        ‖mfderiv I I (⇑(Diffeomorph.refl I M 1))^[n] x v‖ ≤ S.C * S.rate ^ n * ‖v‖) → p = ⊥ := by
    intro p hp
    refine (Submodule.eq_bot_iff p).2 fun v hv ↦ norm_eq_zero.1 ?_
    refine le_antisymm (ge_of_tendsto' (S.tendsto_C_mul_rate_pow_mul ‖v‖) fun n ↦ ?_)
      (norm_nonneg v)
    have hid : (⇑(Diffeomorph.refl I M 1))^[n] = id := by rw [Diffeomorph.coe_refl, iterate_id]
    have := hp n v hv
    rwa [hid, mfderiv_id, ContinuousLinearMap.id_apply] at this
  have hs := hzero (S.stable ⟨x, hx⟩) fun n ↦ S.norm_stable_le ⟨x, hx⟩ n
  have hu := hzero (S.unstable ⟨x, hx⟩) fun n v hv ↦ by
    have := S.norm_unstable_le ⟨x, hx⟩ n v hv
    rwa [Diffeomorph.symm_refl] at this
  have hcompl := S.isCompl ⟨x, hx⟩
  have htop := hcompl.sup_eq_top
  rw [hs, hu, bot_sup_eq] at htop
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  exact bot_ne_top htop

/-- The identity of a nonempty manifold modelled on a nontrivial space is not Anosov. -/
theorem not_isAnosov_refl [Nontrivial E] [Nonempty M] : ¬ IsAnosov I (Diffeomorph.refl I M 1) :=
  fun h ↦
    have := h.isContinuousRiemannianBundle
    univ_nonempty.ne_empty (isHyperbolicSet_refl_iff.1 h.isHyperbolicSet)

end TauCeti
