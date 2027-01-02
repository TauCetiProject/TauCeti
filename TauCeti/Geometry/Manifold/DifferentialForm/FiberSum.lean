/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Summing differential forms over the fibres of a local diffeomorphism

Let `p : M → M'` be a local diffeomorphism. A form `φ` on `M` can be summed over the fibres of `p`:
the value of the sum at `y` is

`(p_! φ)_y (v₁, …, v_k) = ∑_{p x = y} φ_x ((dp_x)⁻¹ v₁, …, (dp_x)⁻¹ v_k)`.

For a finite covering this is the transfer of forms, and in general it is integration over fibres of
dimension zero. It is defined as soon as finitely many points of each fibre lie in the support of
`φ` (`TauCeti.RoughForm.fiberSum`).

* **It is smooth** if `φ` is smooth and the support of `φ` meets the preimage of each compact set in
  a compact set (`TauCeti.RoughForm.isSmoothForm_fiberSum`): near a point of `M'` the sum is a fixed
  finite sum of pullbacks of `φ` along local inverses of `p`.
* **Projection formula.** For a function `w` on `M`, the fibre sum of `w p^* η` is the product of
  `η` with the fibre sum of `w` (`TauCeti.RoughForm.fiberSum_smul_mpullback`).
* **Base change.** In a commuting square `p ∘ g' = g ∘ q` in which `g'` carries each fibre of `q`
  bijectively onto a fibre of `p`, one has `g^* (p_! φ) = q_! (g'^* φ)`
  (`TauCeti.RoughForm.mpullback_fiberSum`).

A general smooth form on `M` need not have properly supported fibres. Multiplying by a fixed weight
`w` that does gives a linear map `φ ↦ p_! (w φ)` on all smooth forms, `TauCeti.SmoothForm.fiberSum`.
If the sums of `w` over the fibres are `1`, it is a left inverse of pullback along `p`
(`TauCeti.SmoothForm.fiberSum_mpullback`).

The corresponding statement for functions with values in a fixed space is
`IsLocalDiffeomorph.contMDiffAt_finsum_mem_preimage_singleton`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Section 6 (integration along
  the fibre and the projection formula).
-/

public section

noncomputable section

open Bundle Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {p : M → M'}

namespace RoughForm

variable (I I') in
/-- The value at `x` of a form on `M`, carried to the tangent space at `p x` by the inverse of the
derivative of `p`. -/
private def pushValue (p : M → M') (φ : RoughForm I M F k) (x : M) : E' [⋀^Fin k]→L[ℝ] F :=
  (φ x).compContinuousLinearMap (mfderiv I I' p x).inverse

variable (I I') in
/-- The sum of a form `φ` over the fibres of a map `p` with invertible derivatives: its value at
`y` is the sum over the points `x` with `p x = y` of the values `φ x`, carried to the tangent space
at `y` by the inverse of the derivative of `p` at `x`. The sum is over all points of the fibre if
finitely many of its points lie in the support of `φ`, and is zero otherwise. -/
def fiberSum (p : M → M') (φ : RoughForm I M F k) : RoughForm I' M' F k := fun y ↦
  ∑ᶠ x ∈ p ⁻¹' {y}, pushValue I I' p φ x

private theorem pushValue_eq (φ : RoughForm I M F k) (x : M) :
    pushValue I I' p φ x =
      ContinuousAlternatingMap.compContinuousLinearMapₗ (mfderiv I I' p x).inverse (φ x) :=
  (rfl)

/-- The value of `pushValue` on vectors `v i` is the value of the form on their images under the
inverse of the derivative. -/
private theorem pushValue_apply (φ : RoughForm I M F k) (x : M) (v : Fin k → E') :
    pushValue I I' p φ x v = φ x fun i ↦ (mfderiv I I' p x).inverse (v i) :=
  (rfl)

private theorem pushValue_add (φ ψ : RoughForm I M F k) (x : M) :
    pushValue I I' p (φ + ψ) x = pushValue I I' p φ x + pushValue I I' p ψ x := by
  rw [pushValue_eq, pushValue_eq, pushValue_eq, Pi.add_apply]
  exact map_add _ _ _

private theorem pushValue_smul (c : ℝ) (φ : RoughForm I M F k) (x : M) :
    pushValue I I' p (c • φ) x = c • pushValue I I' p φ x := by
  rw [pushValue_eq, pushValue_eq, Pi.smul_apply]
  exact map_smul _ _ _

private theorem support_pushValue_subset (φ : RoughForm I M F k) :
    support (pushValue I I' p φ) ⊆ support (M := E [⋀^Fin k]→L[ℝ] F) φ := by
  intro x hx h
  refine hx ?_
  have h' : φ x = 0 := h
  rw [pushValue_eq, h']
  exact map_zero _

/-- The value of a fibre sum on tangent vectors, when finitely many points of the fibre lie in the
support of the form. -/
theorem fiberSum_apply {φ : RoughForm I M F k} {y : M'}
    (hφ : (p ⁻¹' {y} ∩ support (M := E [⋀^Fin k]→L[ℝ] F) φ).Finite)
    (v : Fin k → TangentSpace I' y) :
    fiberSum I I' p φ y v =
      ∑ᶠ x ∈ p ⁻¹' {y}, φ x fun i ↦ (mfderiv I I' p x).inverse (v i) :=
  ((FunLike.evalAddMonoidHom (F := E' [⋀^Fin k]→L[ℝ] F) v).map_finsum_mem'
    (hφ.subset (inter_subset_inter_right _ (support_pushValue_subset φ)))).trans
      (finsum_mem_congr rfl fun x _ ↦ pushValue_apply (I' := I') φ x v)

/-- Fibre sums are additive on forms with finitely many points of the fibre in their support. -/
theorem fiberSum_add {φ ψ : RoughForm I M F k} {y : M'}
    (hφ : (p ⁻¹' {y} ∩ support (M := E [⋀^Fin k]→L[ℝ] F) φ).Finite)
    (hψ : (p ⁻¹' {y} ∩ support (M := E [⋀^Fin k]→L[ℝ] F) ψ).Finite) :
    fiberSum I I' p (φ + ψ) y = fiberSum I I' p φ y + fiberSum I I' p ψ y := by
  simp only [fiberSum, pushValue_add]
  exact finsum_mem_add_distrib'
    (hφ.subset (inter_subset_inter_right _ (support_pushValue_subset φ)))
    (hψ.subset (inter_subset_inter_right _ (support_pushValue_subset ψ)))

/-- Fibre sums commute with multiplication by a real constant. -/
theorem fiberSum_const_smul (c : ℝ) (φ : RoughForm I M F k) :
    fiberSum I I' p (c • φ) = c • fiberSum I I' p φ := by
  funext y
  have h : c • ∑ᶠ x : p ⁻¹' {y}, pushValue I I' p φ x =
      ∑ᶠ x : p ⁻¹' {y}, pushValue I I' p (c • φ) x := by
    simp only [pushValue_smul]
    exact smul_finsum _ _
  rw [finsum_set_coe_eq_finsum_mem (f := pushValue I I' p φ),
    finsum_set_coe_eq_finsum_mem (f := pushValue I I' p (c • φ))] at h
  exact h.symm

/-- **Projection formula for fibre sums.** The fibre sum of the product of a function `w` with a
pullback `p^* η` is the product of `η` with the fibre sum of `w`. -/
theorem fiberSum_smul_mpullback {y : M'} (hp : ∀ x, p x = y → (mfderiv I I' p x).IsInvertible)
    (w : M → ℝ) (η : RoughForm I' M' F k) :
    fiberSum I I' p (fun x ↦ w x • mpullback I I' p η x) y =
      (∑ᶠ x ∈ p ⁻¹' {y}, w x) • η y := by
  have h (x : M) (hx : x ∈ p ⁻¹' {y}) :
      pushValue I I' p (fun x ↦ w x • mpullback I I' p η x) x =
        w x • (η y : E' [⋀^Fin k]→L[ℝ] F) := by
    obtain rfl := hx
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [pushValue_apply, smul_apply, mpullback_apply]
    refine (congrArg (fun u ↦ w x • η (p x) u) (funext fun i ↦ ?_)).trans
      (smul_apply (η (p x) : E' [⋀^Fin k]→L[ℝ] F) (w x) v).symm
    exact (hp x rfl).self_apply_inverse (v i)
  have hsmul (a : E' [⋀^Fin k]→L[ℝ] F) :
      ∑ᶠ x ∈ p ⁻¹' {y}, w x • a = (∑ᶠ x ∈ p ⁻¹' {y}, w x) • a := by
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem, finsum_smul]
  exact (finsum_mem_congr rfl h).trans (hsmul (η y))

section BaseChange

variable {E₁ H₁ N E₁' H₁' N' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [TopologicalSpace N] [ChartedSpace H₁ N] {J : ModelWithCorners ℝ E₁ H₁}
  [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [TopologicalSpace H₁']
  [TopologicalSpace N'] [ChartedSpace H₁' N'] {J' : ModelWithCorners ℝ E₁' H₁'}
  {q : N → N'} {g : N' → M'} {g' : N → M}

/-- **Base change for fibre sums.** In a commuting square `p ∘ g' = g ∘ q` of differentiable maps
in which `p` and `q` have invertible derivatives and `g'` carries each fibre of `q` bijectively onto
a fibre of `p`, summing over the fibres of `p` and pulling back along `g` is pulling back along `g'`
and summing over the fibres of `q`. -/
theorem mpullback_fiberSum {φ : RoughForm I M F k}
    (hφ : ∀ y, (p ⁻¹' {y} ∩ support (M := E [⋀^Fin k]→L[ℝ] F) φ).Finite)
    (hp : ∀ x, (mfderiv I I' p x).IsInvertible) (hq : ∀ x, (mfderiv J J' q x).IsInvertible)
    (hpd : MDifferentiable I I' p) (hqd : MDifferentiable J J' q)
    (hg : MDifferentiable J' I' g) (hg' : MDifferentiable J I g') (hcomm : p ∘ g' = g ∘ q)
    (hbij : ∀ y, BijOn g' (q ⁻¹' {y}) (p ⁻¹' {g y})) :
    mpullback J' I' g (fiberSum I I' p φ) = fiberSum J J' q (mpullback J I g' φ) := by
  funext y
  have hfin : (q ⁻¹' {y} ∩ support (M := E₁ [⋀^Fin k]→L[ℝ] F) (mpullback J I g' φ)).Finite := by
    have hmaps : MapsTo g' (q ⁻¹' {y} ∩ support (M := E₁ [⋀^Fin k]→L[ℝ] F) (mpullback J I g' φ))
        (p ⁻¹' {g y} ∩ support (M := E [⋀^Fin k]→L[ℝ] F) φ) := by
      refine fun x hx ↦ ⟨(hbij y).mapsTo hx.1, fun h ↦ hx.2 ?_⟩
      have h' : φ (g' x) = 0 := h
      exact ContinuousAlternatingMap.ext fun v ↦ (mpullback_apply g' φ x v).trans
        (by rw [h', zero_apply]; exact (zero_apply (F := E₁ [⋀^Fin k]→L[ℝ] F) v).symm)
    exact Finite.of_injOn hmaps ((hbij y).injOn.mono inter_subset_left) (hφ (g y))
  ext v
  rw [fiberSum_apply hfin, mpullback_apply, fiberSum_apply (hφ (g y))]
  refine (finsum_mem_eq_of_bijOn g' (hbij y) ?_).symm
  rintro x rfl
  rw [mpullback_apply]
  refine congrArg (φ (g' x)) (funext fun i ↦ ?_)
  -- The derivatives of the two sides of the commuting square agree at `x`.
  have hc : HasMFDerivAt J I' (p ∘ g') x ((mfderiv J' I' g (q x)).comp (mfderiv J J' q x)) :=
    hcomm ▸ (hg (q x)).hasMFDerivAt.comp x (hqd x).hasMFDerivAt
  have h := DFunLike.congr_fun (hasMFDerivAt_unique
    ((hpd (g' x)).hasMFDerivAt.comp x (hg' x).hasMFDerivAt) hc) ((mfderiv J J' q x).inverse (v i))
  refine Eq.symm (((hp (g' x)).inverse_apply_eq).2 (Eq.symm (h.trans ?_)))
  exact congrArg (mfderiv J' I' g (q x)) ((hq x).self_apply_inverse (v i))

end BaseChange

section Smooth

variable [IsManifold I 1 M] [IsManifold I' 1 M']
  [T2Space M] [T2Space M'] [WeaklyLocallyCompactSpace M'] {m n : ℕ∞ω}

/-- **Fibre sums of smooth forms are smooth.** Let `p` be a `C^n` local diffeomorphism of
Hausdorff manifolds with weakly locally compact base, and let `φ` be a `C^m` form, `m + 1 ≤ n`,
whose support meets the preimage of each compact set in a compact set. Then the fibre sum of `φ`
is `C^m`. -/
theorem isSmoothForm_fiberSum (hp : IsLocalDiffeomorph I I' n p) (hmn : m + 1 ≤ n)
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I m φ)
    (hφp : ∀ ⦃K : Set M'⦄, IsCompact K →
      IsCompact (p ⁻¹' K ∩ tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ)) :
    IsSmoothForm I' m (fiberSum I I' p φ) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hmn
  rw [isSmoothForm_def]
  intro y₀
  -- Near `y₀`, the fibre sum is a fixed finite sum of values of `φ` along local inverses of `p`.
  obtain ⟨S, hS, hev⟩ := hp.isLocalHomeomorph.eventually_finsum_mem_preimage_singleton_eq_sum
    (f := pushValue I I' p φ)
    (fun K hK ↦ (hφp hK).of_isClosed_subset ((hK.isClosed.preimage hp.contMDiff.continuous).inter
      (isClosed_tsupport _)) (inter_subset_inter_right _
        (closure_mono (support_pushValue_subset φ))))
    (σ := fun a ↦ (hp a).localInverse) (fun a ↦ (hp a).continuousAt_localInverse)
    (fun a ↦ (hp a).localInverse_left_inv (hp a).localInverse_mem_target)
    (fun a ↦ (hp a).localInverse_eventuallyEq_right) y₀
  -- Each of these values is the pullback of `φ` along the local inverse.
  have hval : ∀ a ∈ S, ∀ᶠ y in 𝓝 y₀, pushValue I I' p φ ((hp a).localInverse y) =
      mpullback I' I (hp a).localInverse φ y := by
    intro a ha
    rw [← hS a ha]
    filter_upwards [(hp a).localInverse_open_source.mem_nhds (hp a).localInverse_mem_source]
      with y hy
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    refine (pushValue_apply φ _ v).trans (Eq.trans
      (congrArg (φ ((hp a).localInverse y)) (funext fun i ↦ ?_)) (mpullback_apply _ φ y v).symm)
    exact ((hp _).isInvertible_mfderiv hn).inverse_apply_eq.2
      ((hp a).mfderiv_apply_mfderiv_localInverse_apply hn hy (v i)).symm
  have hsum : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y
        (∑ a ∈ S, mpullback I' I (hp a).localInverse φ y)) y₀ := by
    refine ContMDiffAt.sum_section fun a ha ↦ ?_
    rw [← hS a ha]
    exact (hφ.contMDiff _).mpullback_form (hp a).contMDiffAt_localInverse hmn
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hev, (Filter.eventually_all_finset S).2 hval] with y hy hy'
  exact congrArg (TotalSpace.mk' _ y) (hy.trans (Finset.sum_congr rfl hy'))

end Smooth

end RoughForm

namespace SmoothForm

variable [IsManifold I 1 M] [IsManifold I' 1 M']

omit [IsManifold I' 1 M'] in
private theorem finite_preimage_inter_support (hp : IsLocalDiffeomorph I I' ∞ p)
    {w : C^∞⟮I, M; ℝ⟯}
    (hw : ∀ ⦃K : Set M'⦄, IsCompact K → IsCompact (p ⁻¹' K ∩ tsupport w))
    (φ : SmoothForm I M F k) (y : M') :
    (p ⁻¹' {y} ∩ support (M := E [⋀^Fin k]→L[ℝ] F) fun x ↦ w x • φ.val x).Finite :=
  (hp.isLocalHomeomorph.isLocallyInjective.finite_preimage_singleton_inter
    (hw isCompact_singleton)).subset fun x hx ↦
      ⟨hx.1, subset_tsupport _ fun h ↦ hx.2 (smul_eq_zero_of_left h (φ.val x))⟩

variable [T2Space M] [T2Space M'] [WeaklyLocallyCompactSpace M']

/-- **The weighted fibre sum of smooth forms.** For a smooth local diffeomorphism `p : M → M'` and
a smooth function `w` on `M` whose support meets the preimage of each compact set in a compact set,
the linear map sending a smooth form `φ` on `M` to the fibre sum of `w φ`, a smooth form on `M'`. -/
def fiberSum (p : M → M') (hp : IsLocalDiffeomorph I I' ∞ p) (w : C^∞⟮I, M; ℝ⟯)
    (hw : ∀ ⦃K : Set M'⦄, IsCompact K → IsCompact (p ⁻¹' K ∩ tsupport w)) :
    SmoothForm I M F k →ₗ[ℝ] SmoothForm I' M' F k where
  toFun φ := ⟨RoughForm.fiberSum I I' p fun x ↦ w x • φ.val x,
    (RoughForm.isSmoothForm_fiberSum hp le_rfl (φ.isSmoothForm.fun_smul w.contMDiff) fun _ hK ↦
      (hw hK).of_isClosed_subset ((hK.isClosed.preimage hp.contMDiff.continuous).inter
        (isClosed_tsupport _)) (inter_subset_inter_right _
          (tsupport_smul_subset_left _ _))).mem_smoothBundleForms⟩
  map_add' φ ψ := Subtype.ext <| funext fun y ↦
    (congrArg (RoughForm.fiberSum I I' p · y)
      (funext fun x ↦ smul_add (w x) (φ.val x) (ψ.val x))).trans
      (RoughForm.fiberSum_add (finite_preimage_inter_support hp hw φ y)
        (finite_preimage_inter_support hp hw ψ y))
  map_smul' c φ := Subtype.ext <|
    (congrArg (RoughForm.fiberSum I I' p) (funext fun x ↦ smul_comm (w x) c (φ.val x))).trans
      (RoughForm.fiberSum_const_smul c _)

variable {hp : IsLocalDiffeomorph I I' ∞ p} {w : C^∞⟮I, M; ℝ⟯}
  {hw : ∀ ⦃K : Set M'⦄, IsCompact K → IsCompact (p ⁻¹' K ∩ tsupport w)}

/-- The rough form underlying a weighted fibre sum. -/
theorem coe_fiberSum (φ : SmoothForm I M F k) :
    (fiberSum p hp w hw φ).val = RoughForm.fiberSum I I' p fun x ↦ w x • φ.val x :=
  (rfl)

/-- The value of a weighted fibre sum on tangent vectors. -/
theorem fiberSum_apply (φ : SmoothForm I M F k) (y : M') (v : Fin k → TangentSpace I' y) :
    (fiberSum p hp w hw φ).val y v =
      ∑ᶠ x ∈ p ⁻¹' {y}, w x • φ.val x fun i ↦ (mfderiv I I' p x).inverse (v i) :=
  RoughForm.fiberSum_apply (finite_preimage_inter_support hp hw φ y) v

/-- **Projection formula.** If the sum of the weight over each fibre is `1`, then the weighted fibre
sum is a left inverse of pullback along `p`. -/
theorem fiberSum_mpullback (h : ∀ y, ∑ᶠ x ∈ p ⁻¹' {y}, w x = 1) (η : SmoothForm I' M' F k) :
    fiberSum p hp w hw (mpullback p hp.contMDiff η) = η := by
  refine Subtype.ext (funext fun y ↦ ?_)
  rw [coe_fiberSum, coe_mpullback]
  refine (RoughForm.fiberSum_smul_mpullback
    (fun x _ ↦ (hp x).isInvertible_mfderiv (by simp)) w η.val).trans ?_
  rw [h, one_smul]

section BaseChange

variable {E₁ H₁ N E₁' H₁' N' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [TopologicalSpace N] [ChartedSpace H₁ N] {J : ModelWithCorners ℝ E₁ H₁} [IsManifold J 1 N]
  [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [TopologicalSpace H₁']
  [TopologicalSpace N'] [ChartedSpace H₁' N'] {J' : ModelWithCorners ℝ E₁' H₁'} [IsManifold J' 1 N']
  [T2Space N] [T2Space N'] [WeaklyLocallyCompactSpace N']
  {q : N → N'} {hq : IsLocalDiffeomorph J J' ∞ q} {w' : C^∞⟮J, N; ℝ⟯}
  {hw' : ∀ ⦃K : Set N'⦄, IsCompact K → IsCompact (q ⁻¹' K ∩ tsupport w')}
  {g : N' → M'} {g' : N → M}

/-- **Base change for weighted fibre sums.** In a commuting square `p ∘ g' = g ∘ q` of smooth maps
in which `p` and `q` are local diffeomorphisms and `g'` carries each fibre of `q` bijectively onto a
fibre of `p`, summing over the fibres of `p` and pulling back along `g` is pulling back along `g'`
and summing over the fibres of `q`, for the pulled back weight. -/
theorem mpullback_fiberSum (hg : ContMDiff J' I' ∞ g) (hg' : ContMDiff J I ∞ g')
    (hcomm : p ∘ g' = g ∘ q) (hbij : ∀ y, BijOn g' (q ⁻¹' {y}) (p ⁻¹' {g y}))
    (hww' : ∀ x, w' x = w (g' x)) (φ : SmoothForm I M F k) :
    mpullback g hg (fiberSum p hp w hw φ) = fiberSum q hq w' hw' (mpullback g' hg' φ) := by
  refine Subtype.ext ?_
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  rw [coe_mpullback, coe_fiberSum, coe_fiberSum, coe_mpullback,
    RoughForm.mpullback_fiberSum (finite_preimage_inter_support hp hw φ)
      (fun x ↦ (hp x).isInvertible_mfderiv h0) (fun x ↦ (hq x).isInvertible_mfderiv h0)
      (hp.contMDiff.mdifferentiable h0) (hq.contMDiff.mdifferentiable h0)
      (hg.mdifferentiable h0) (hg'.mdifferentiable h0) hcomm hbij]
  congr 1
  funext x
  exact ContinuousAlternatingMap.ext fun v ↦ by
    rw [TauCeti.mpullback_apply, hww', smul_apply, smul_apply, TauCeti.mpullback_apply]

end BaseChange

end SmoothForm

end TauCeti
