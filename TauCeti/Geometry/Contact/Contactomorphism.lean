/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Pullback
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Contact.Transition
public import TauCeti.Geometry.Manifold.Distribution.Coorientation.Pullback
public import TauCeti.Geometry.Manifold.Distribution.Coorientation.Quotient.Pullback
import TauCeti.Geometry.Contact.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Contactomorphisms

Let `α` be a one-form on `M`, `β` a one-form on `N`, and `e : M ≃ N` a diffeomorphism. There are
three successively stronger ways in which `e` can respect the contact data, distinguished in
Geiges' book:

* `e` is a **contactomorphism** (`Diffeomorph.IsContactomorphism`) when it carries the hyperplane
  field `ker α` onto `ker β`, that is, when `e^* β` and `α` have the same kernels. Only the
  hyperplane fields enter, not the forms.
* `e` **preserves the coorientation** (`Diffeomorph.PreservesCoorientation`) when `e^* β` is a
  positive multiple of `α` at every point. The coorientation of `ker α` given by `α` is then
  carried to the coorientation of `ker β` given by `β`.
* `e` is a **strict contactomorphism** (`Diffeomorph.IsStrictContactomorphism`) when
  `e^* β = α`.

Each notion is closed under identities, composition and inverses, and each implies the previous
one. When `α` vanishes nowhere the first two are expressed by a smooth multiplier: `e` is a
contactomorphism exactly when `e^* β = f α` for a unique nowhere vanishing smooth function `f`
(`Diffeomorph.isContactomorphism_iff_existsUnique_fun_smul`), and it preserves the coorientation
exactly when moreover `f > 0` (`Diffeomorph.preservesCoorientation_iff_exists_fun_smul`). On a
connected manifold the multiplier has constant sign, so a contactomorphism preserves either the
coorientation given by `β` or the opposite one given by `-β`
(`Diffeomorph.IsContactomorphism.preservesCoorientation_or_neg`). For nowhere vanishing forms
with kernels `D` and `D'` and `D = e^* D'`, preserving the coorientation is the same as pulling
the coorientation of `D'` given by `β` back to the coorientation of `D` given by `α`, in the sense
of the coorientations of hyperplane fields
(`Diffeomorph.preservesCoorientation_iff_pullbackCoorientation_eq`). Equivalently, when `D` and
`D'` are smooth, it pulls the orientation of the quotient line `TN ⧸ D'` defined by `β` back to the
orientation of `TM ⧸ D` defined by `α`
(`Diffeomorph.preservesCoorientation_iff_pullbackQuotientOrientation_eq`); for contact forms these
are the orientations of the contact lines. A contactomorphism preserves
and reflects contactness (`Diffeomorph.IsContactomorphism.isContactForm_iff`), and a strict
contactomorphism carries the Reeb vector field of `α` to that of `β`
(`Diffeomorph.IsStrictContactomorphism.mfderiv_reebVectorField`). The same holds pointwise for a
partial diffeomorphism pulling `β` back to `α` on its source
(`PartialDiffeomorph.mfderiv_reebVectorField_of_mpullback_eq`).

The differential of a map pulling `β` back to a multiple of `α` is conformally symplectic for the
Levi forms: if a partial diffeomorphism `φ` pulls `β` back to `h α` for a pointwise multiplier `h`,
then at each point where `α` is contact, `dβ(dφ v, dφ w) = h dα(v, w)` for `v, w ∈ ker α`
(`PartialDiffeomorph.mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul`). The multiplier is smooth
there, and `d(h α) = dh ∧ α + h dα` restricts to `h dα` on `ker α`.

The three notions are distinct. On the standard contact space `V × V × ℝ` with the form
`α = dz - ⟪p, dq⟫`, the linear map `(q, p, z) ↦ (q, c p, c z)` for a nonzero real `c` pulls `α`
back to `c α`. It is a contactomorphism for every `c ≠ 0`, it preserves the coorientation exactly
when `c > 0`, and it is strict exactly when `c = 1`
(`TauCeti.isContactomorphism_innerProductContactForm_of_coe_eq`,
`TauCeti.preservesCoorientation_innerProductContactForm_iff_of_coe_eq`,
`TauCeti.isStrictContactomorphism_innerProductContactForm_iff_of_coe_eq`).

## Main definitions

* `Diffeomorph.IsContactomorphism e α β`: `e` carries `ker α` onto `ker β`.
* `Diffeomorph.PreservesCoorientation e α β`: `e^* β` is a positive multiple of `α` at every
  point.
* `Diffeomorph.IsStrictContactomorphism e α β`: `e^* β = α`.

## Main results

* `Diffeomorph.isContactomorphism_iff`,
  `Diffeomorph.isContactomorphism_iff_map_kerDistribution`: pointwise descriptions of
  contactomorphisms by the differential.
* `Diffeomorph.isContactomorphism_iff_existsUnique_fun_smul`,
  `Diffeomorph.preservesCoorientation_iff_exists_fun_smul`: descriptions by smooth multipliers.
* `Diffeomorph.IsContactomorphism.preservesCoorientation_or_neg`: on a connected manifold, a
  contactomorphism preserves or reverses the coorientation.
* `Diffeomorph.preservesCoorientation_iff_pullbackCoorientation_eq`,
  `Diffeomorph.preservesCoorientation_iff_pullbackQuotientOrientation_eq`: preserving the
  coorientation is pulling back the coorientation of the hyperplane field, or the orientation of
  its quotient line.
* `PartialDiffeomorph.mfderiv_reebVectorField_of_mpullback_eq`: a partial diffeomorphism pulling
  `β` back to `α` carries the Reeb vector field of `α` to that of `β`.
* `PartialDiffeomorph.mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul`: a partial diffeomorphism
  pulling `β` back to a multiple of `α` is conformally symplectic for the Levi forms.
* `TauCeti.exists_isContactomorphism_not_preservesCoorientation`,
  `TauCeti.exists_preservesCoorientation_not_isStrictContactomorphism`: the three notions differ.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Sections 1.1 and 2.1.
-/

public section

noncomputable section

open scoped ContDiff Manifold InnerProductSpace

open TauCeti

variable {E H M F H' N G H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ G H''} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]

namespace Diffeomorph

variable (e : M ≃ₘ⟮I, J⟯ N) (α : SmoothForm I M ℝ 1) (β : SmoothForm J N ℝ 1)

/-- A diffeomorphism `e : M ≃ N` is a **contactomorphism** from `ker α` to `ker β` when the
pulled-back form `e^* β` has the same kernel hyperplanes as `α`. Equivalently, the differential of
`e` carries each hyperplane `ker α_x` onto `ker β_(e x)`
(`Diffeomorph.isContactomorphism_iff_map_kerDistribution`). Only the hyperplane fields enter, not
the forms or their coorientations. -/
def IsContactomorphism : Prop :=
  (SmoothForm.mpullback e e.contMDiff β).kerDistribution = α.kerDistribution

/-- A diffeomorphism `e : M ≃ N` **preserves the coorientation** from `α` to `β` when at every
point the pulled-back covector `(e^* β)_x` is a positive multiple of `α_x`. For nowhere vanishing
forms this says that `e` is a contactomorphism carrying the coorientation of `ker α` given by `α`
to the coorientation of `ker β` given by `β`. -/
def PreservesCoorientation : Prop :=
  ∀ x, ∃ c : ℝ, 0 < c ∧ (SmoothForm.mpullback e e.contMDiff β).val x = c • α.val x

/-- A diffeomorphism `e : M ≃ N` is a **strict contactomorphism** from `α` to `β` when it pulls
`β` back to `α`. -/
def IsStrictContactomorphism : Prop :=
  SmoothForm.mpullback e e.contMDiff β = α

variable {e α β}

/-- A contactomorphism is a diffeomorphism under which `e^* β` and `α` have the same kernels. -/
theorem isContactomorphism_def :
    e.IsContactomorphism α β ↔
      (SmoothForm.mpullback e e.contMDiff β).kerDistribution = α.kerDistribution :=
  Iff.rfl

/-- A diffeomorphism preserves the coorientation when `e^* β` is a positive multiple of `α` at
every point. -/
theorem preservesCoorientation_def :
    e.PreservesCoorientation α β ↔
      ∀ x, ∃ c : ℝ, 0 < c ∧ (SmoothForm.mpullback e e.contMDiff β).val x = c • α.val x :=
  Iff.rfl

/-- A strict contactomorphism is a diffeomorphism pulling `β` back to `α`. -/
theorem isStrictContactomorphism_def :
    e.IsStrictContactomorphism α β ↔ SmoothForm.mpullback e e.contMDiff β = α :=
  Iff.rfl

/-! ### Contactomorphisms -/

/-- A diffeomorphism is a contactomorphism exactly when its differential at each point carries a
tangent vector into the hyperplane of `β` precisely when the vector lies in the hyperplane of
`α`. -/
theorem isContactomorphism_iff :
    e.IsContactomorphism α β ↔ ∀ x (v : TangentSpace I x),
      mfderiv I J e x v ∈ β.kerDistribution (e x) ↔ v ∈ α.kerDistribution x := by
  simp only [IsContactomorphism, funext_iff, SmoothForm.kerDistribution_mpullback,
    Submodule.ext_iff, Submodule.mem_comap, ContinuousLinearMap.coe_coe]

/-- A diffeomorphism is a contactomorphism exactly when its differential at each point maps the
hyperplane of `α` onto the hyperplane of `β`. -/
theorem isContactomorphism_iff_map_kerDistribution :
    e.IsContactomorphism α β ↔ ∀ x,
      (α.kerDistribution x).map (mfderiv I J e x : TangentSpace I x →ₗ[ℝ] TangentSpace J (e x)) =
        β.kerDistribution (e x) := by
  have hbij (x : M) := (e.isInvertible_mfderiv (by simp) (x := x)).bijective
  simp only [IsContactomorphism, funext_iff, SmoothForm.kerDistribution_mpullback]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact Submodule.map_comap_eq_of_surjective (hbij x).2 _
  · rw [← h]
    exact Submodule.comap_map_eq_of_injective (hbij x).1 _

/-- The differential of a contactomorphism maps the hyperplane of `α` onto the hyperplane of
`β`. -/
theorem IsContactomorphism.map_kerDistribution (h : e.IsContactomorphism α β) (x : M) :
    (α.kerDistribution x).map (mfderiv I J e x : TangentSpace I x →ₗ[ℝ] TangentSpace J (e x)) =
      β.kerDistribution (e x) :=
  isContactomorphism_iff_map_kerDistribution.mp h x

variable (α) in
/-- The identity is a contactomorphism. -/
@[simp]
theorem isContactomorphism_refl : (Diffeomorph.refl I M ∞).IsContactomorphism α α := by
  simp [IsContactomorphism]

/-- The composite of two contactomorphisms is a contactomorphism. -/
theorem IsContactomorphism.trans {γ : SmoothForm K P ℝ 1} {e' : N ≃ₘ⟮J, K⟯ P}
    (h : e.IsContactomorphism α β) (h' : e'.IsContactomorphism β γ) :
    (e.trans e').IsContactomorphism α γ := by
  rw [IsContactomorphism, SmoothForm.mpullback_trans, ← h]
  funext x
  rw [SmoothForm.kerDistribution_mpullback, h', ← SmoothForm.kerDistribution_mpullback]

/-- The inverse of a contactomorphism is a contactomorphism. -/
theorem IsContactomorphism.symm (h : e.IsContactomorphism α β) :
    e.symm.IsContactomorphism β α := by
  rw [IsContactomorphism]
  conv_rhs => rw [← SmoothForm.mpullback_symm_mpullback e β]
  funext y
  rw [SmoothForm.kerDistribution_mpullback, SmoothForm.kerDistribution_mpullback, h]

/-- Being a contactomorphism depends only on the hyperplane field of the target form, not on its
coorientation. -/
@[simp]
theorem isContactomorphism_neg_right :
    e.IsContactomorphism α (-β) ↔ e.IsContactomorphism α β := by
  simp only [IsContactomorphism, map_neg, SmoothForm.kerDistribution_neg]

/-- Being a contactomorphism is unchanged by rescaling the target form by a nonzero constant. -/
@[simp]
theorem isContactomorphism_smul_right {c : ℝ} (hc : c ≠ 0) :
    e.IsContactomorphism α (c • β) ↔ e.IsContactomorphism α β := by
  simp only [IsContactomorphism, map_smul, SmoothForm.kerDistribution_smul hc]

/-- For a nowhere vanishing form `α`: a diffeomorphism is a contactomorphism exactly when it pulls
`β` back to `f α` for a unique nowhere vanishing smooth function `f`. -/
theorem isContactomorphism_iff_existsUnique_fun_smul (hα : ∀ x, α.val x ≠ 0) :
    e.IsContactomorphism α β ↔
      ∃! f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ x, f x ≠ 0) ∧
        ∀ x, (SmoothForm.mpullback e e.contMDiff β).val x = f x • α.val x :=
  SmoothForm.kerDistribution_eq_iff_existsUnique_fun_smul hα

/-- A contactomorphism preserves and reflects contactness. -/
theorem IsContactomorphism.isContactForm_iff (h : e.IsContactomorphism α β) :
    α.IsContactForm ↔ β.IsContactForm := by
  rw [← e.isContactForm_mpullback_iff β]
  exact ⟨fun hα ↦ hα.isContactForm_of_kerDistribution_eq h,
    fun hβ ↦ hβ.isContactForm_of_kerDistribution_eq (Eq.symm h)⟩

/-! ### Coorientation-preserving contactomorphisms -/

/-- A diffeomorphism preserving the coorientation is a contactomorphism. -/
theorem PreservesCoorientation.isContactomorphism (h : e.PreservesCoorientation α β) :
    e.IsContactomorphism α β := by
  funext x
  obtain ⟨c, hc, hx⟩ := h x
  ext v
  simp only [SmoothForm.mem_kerDistribution, hx, _root_.smul_apply, smul_eq_mul,
    mul_eq_zero, hc.ne', false_or]

/-- The composite of two coorientation-preserving diffeomorphisms preserves the coorientation. -/
theorem PreservesCoorientation.trans {γ : SmoothForm K P ℝ 1} {e' : N ≃ₘ⟮J, K⟯ P}
    (h : e.PreservesCoorientation α β) (h' : e'.PreservesCoorientation β γ) :
    (e.trans e').PreservesCoorientation α γ := by
  intro x
  obtain ⟨c, hc, hx⟩ := h x
  obtain ⟨c', hc', hx'⟩ := h' (e x)
  refine ⟨c' * c, mul_pos hc' hc, ?_⟩
  rw [SmoothForm.mpullback_trans, (SmoothForm.mpullback_apply_eq_smul_iff e _ _ c' x).mpr hx', hx,
    smul_smul]

/-- The inverse of a coorientation-preserving diffeomorphism preserves the coorientation. -/
theorem PreservesCoorientation.symm (h : e.PreservesCoorientation α β) :
    e.symm.PreservesCoorientation β α := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨c, hc, hx⟩ := h x
  -- Both sides pull back along `e` to `α`, and pullback at `x` is injective.
  refine ⟨c⁻¹, inv_pos.mpr hc, (SmoothForm.mpullback_apply_eq_smul_iff e _ _ _ x).mp ?_⟩
  rw [SmoothForm.mpullback_mpullback_symm, hx, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- For a nowhere vanishing form `α`: a diffeomorphism preserves the coorientation exactly when
it pulls `β` back to `f α` for a positive smooth function `f`. -/
theorem preservesCoorientation_iff_exists_fun_smul (hα : ∀ x, α.val x ≠ 0) :
    e.PreservesCoorientation α β ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
        ∀ x, (SmoothForm.mpullback e e.contMDiff β).val x = f x • α.val x := by
  refine ⟨fun h ↦ ?_, fun ⟨f, _, hf, hmul⟩ x ↦ ⟨f x, hf x, hmul x⟩⟩
  obtain ⟨f, ⟨hf, -, hmul⟩, -⟩ :=
    (isContactomorphism_iff_existsUnique_fun_smul hα).mp h.isContactomorphism
  refine ⟨f, hf, fun x ↦ ?_, hmul⟩
  obtain ⟨c, hc, hx⟩ := h x
  have hcf : c = f x := smul_left_injective ℝ (hα x) (hx.symm.trans (hmul x))
  exact hcf ▸ hc

/-- **Preserving the coorientation is pulling the coorientation back.** Let `α` and `β` vanish
nowhere, with kernels `D` and `D'`, and let the diffeomorphism `e` satisfy `D = e^* D'`. Then `e`
preserves the coorientation from `α` to `β` exactly when it pulls the coorientation of `D'` given
by `β` back to the coorientation of `D` given by `α`
(`IsLocalDiffeomorph.pullbackCoorientation`, `TauCeti.SmoothForm.coorientation`). -/
theorem preservesCoorientation_iff_pullbackCoorientation_eq
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace J y)}
    (hD : ∀ x, (D' (e x)).comap (mfderiv I J e x).toLinearMap = D x)
    (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x)
    (hβ : ∀ y, β.val y ≠ 0 ∧ RoughForm.ker β.val y = D' y) :
    e.PreservesCoorientation α β ↔
      e.isLocalDiffeomorph.pullbackCoorientation hD (β.coorientation hβ) = α.coorientation hα := by
  have hβ' := SmoothForm.mpullback_val_ne_zero_and_ker_eq e.isLocalDiffeomorph hD hβ
  rw [← SmoothForm.coorientation_mpullback e.isLocalDiffeomorph hD hβ, funext_iff]
  refine forall_congr' fun x ↦
    ⟨fun ⟨c, hc, h⟩ ↦ (SmoothForm.coorientation_eq_iff_pos hα hβ' h).2 hc, fun h ↦ ?_⟩
  -- Two nonzero covectors on the same ray differ by a positive factor.
  rw [SmoothForm.coorientation_eq_coorientation_iff] at h
  obtain ⟨c, hc, hcv⟩ := h.exists_pos_right (SmoothForm.degreeOneEquiv_ne_zero (hβ' x).1)
    (SmoothForm.degreeOneEquiv_ne_zero (hα x).1)
  exact ⟨c, hc, SmoothForm.degreeOneEquiv_eq_smul_iff.1 hcv⟩

/-- **Preserving the coorientation is pulling the orientation of the quotient line back.** Let
`α` and `β` vanish nowhere, with kernels the smooth hyperplane fields `D` and `D'`, and let the
diffeomorphism `e` satisfy `D = e^* D'`. Then `e` preserves the coorientation from `α` to `β`
exactly when it pulls the orientation of the quotient line `TN ⧸ D'` defined by `β` back to the
orientation of `TM ⧸ D` defined by `α` (`IsLocalDiffeomorph.pullbackQuotientOrientation`,
`TauCeti.SmoothForm.quotientOrientation`). For contact forms these are the orientations of the
contact lines. -/
theorem preservesCoorientation_iff_pullbackQuotientOrientation_eq [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {k k' : ℕ}
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace J y)}
    (hDs : IsContMDiffDistribution I ∞ k D) (hk : k + 1 = Module.finrank ℝ E)
    (hDs' : IsContMDiffDistribution J ∞ k' D') (hk' : k' + 1 = Module.finrank ℝ F)
    (hD : ∀ x, (D' (e x)).comap (mfderiv I J e x).toLinearMap = D x)
    (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x)
    (hβ : ∀ y, β.val y ≠ 0 ∧ RoughForm.ker β.val y = D' y) :
    e.PreservesCoorientation α β ↔
      e.isLocalDiffeomorph.pullbackQuotientOrientation (by simp) hD
          (β.quotientOrientation hDs' hk' hβ) =
        α.quotientOrientation hDs hk hα := by
  rw [preservesCoorientation_iff_pullbackCoorientation_eq hD hα hβ, funext_iff, funext_iff]
  refine forall_congr' fun x ↦ ?_
  -- Both sides are compared through the bijection of quotient-line orientations with
  -- coorientations.
  rw [← (hDs.orientationQuotientEquivAnnihilator hk x).injective.eq_iff,
    hDs.orientationQuotientEquivAnnihilator_pullbackQuotientOrientation hk hDs' hk',
    SmoothForm.orientationQuotientEquivAnnihilator_quotientOrientation]
  simp only [SmoothForm.orientationQuotientEquivAnnihilator_quotientOrientation]

/-- On a connected manifold, a contactomorphism from a nowhere vanishing form either preserves
the coorientation given by `β` or the opposite coorientation given by `-β`: its multiplier is a
continuous nowhere vanishing function, so it has constant sign. -/
theorem IsContactomorphism.preservesCoorientation_or_neg [PreconnectedSpace M]
    (h : e.IsContactomorphism α β) (hα : ∀ x, α.val x ≠ 0) :
    e.PreservesCoorientation α β ∨ e.PreservesCoorientation α (-β) := by
  obtain ⟨f, ⟨hf, hf₀, hmul⟩, -⟩ := (isContactomorphism_iff_existsUnique_fun_smul hα).mp h
  by_cases hpos : ∀ x, 0 < f x
  · exact .inl fun x ↦ ⟨f x, hpos x, hmul x⟩
  · right
    obtain ⟨y, hy⟩ := not_forall.mp hpos
    have hneg (x : M) : f x < 0 := by
      by_contra hx
      obtain ⟨z, hz⟩ := intermediate_value_univ y x hf.continuous ⟨not_lt.mp hy, not_lt.mp hx⟩
      exact hf₀ z hz
    intro x
    refine ⟨-f x, neg_pos.mpr (hneg x), ?_⟩
    rw [map_neg, SmoothForm.neg_toRoughForm, Pi.neg_apply, hmul, neg_smul]

/-! ### Strict contactomorphisms -/

/-- A strict contactomorphism preserves the coorientation. -/
theorem IsStrictContactomorphism.preservesCoorientation (h : e.IsStrictContactomorphism α β) :
    e.PreservesCoorientation α β :=
  fun x ↦ ⟨1, one_pos, by rw [h, one_smul]⟩

/-- A strict contactomorphism is a contactomorphism. -/
theorem IsStrictContactomorphism.isContactomorphism (h : e.IsStrictContactomorphism α β) :
    e.IsContactomorphism α β :=
  h.preservesCoorientation.isContactomorphism

variable (α) in
/-- The identity is a strict contactomorphism. -/
@[simp]
theorem isStrictContactomorphism_refl :
    (Diffeomorph.refl I M ∞).IsStrictContactomorphism α α := by
  simp [IsStrictContactomorphism]

variable (α) in
/-- The identity preserves the coorientation. -/
@[simp]
theorem preservesCoorientation_refl : (Diffeomorph.refl I M ∞).PreservesCoorientation α α :=
  (isStrictContactomorphism_refl α).preservesCoorientation

/-- The composite of two strict contactomorphisms is a strict contactomorphism. -/
theorem IsStrictContactomorphism.trans {γ : SmoothForm K P ℝ 1} {e' : N ≃ₘ⟮J, K⟯ P}
    (h : e.IsStrictContactomorphism α β) (h' : e'.IsStrictContactomorphism β γ) :
    (e.trans e').IsStrictContactomorphism α γ := by
  rw [IsStrictContactomorphism, SmoothForm.mpullback_trans, h', h]

/-- The inverse of a strict contactomorphism is a strict contactomorphism. -/
theorem IsStrictContactomorphism.symm (h : e.IsStrictContactomorphism α β) :
    e.symm.IsStrictContactomorphism β α :=
  SmoothForm.mpullback_symm_eq_of_mpullback_eq h

/-- The differential of a strict contactomorphism carries the Reeb vector field of `α` to the Reeb
vector field of `β`. -/
theorem IsStrictContactomorphism.mfderiv_reebVectorField [FiniteDimensional ℝ E]
    (h : e.IsStrictContactomorphism α β) (hβ : β.IsContactForm) (x : M) :
    mfderiv I J e x (α.reebVectorField x) = β.reebVectorField (e x) := by
  subst h
  exact hβ.mfderiv_reebVectorField_mpullback e e.contMDiff
    (fun _ ↦ (e.isInvertible_mfderiv (by simp)).bijective) x

end Diffeomorph

namespace PartialDiffeomorph

/-! ### Reeb fields under strict pullbacks -/

/-- **Strict pullbacks carry Reeb vectors to Reeb vectors.** Let `φ` be a partial diffeomorphism
from `M` to `N` which pulls `β` back to `α` on its source, and let `β` be a contact form at `φ x`
for a point `x` of the source. Then the differential of `φ` at `x` carries the Reeb vector
`R_α(x)` to `R_β(φ x)`. -/
theorem mfderiv_reebVectorField_of_mpullback_eq [FiniteDimensional ℝ F]
    {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1} (φ : PartialDiffeomorph I J M N ∞)
    (hφ : ∀ y ∈ φ.source, TauCeti.mpullback I J φ β.val y = α.val y) {x : M}
    (hx : x ∈ φ.source) (hβ : IsContactFormAt β.val (φ x)) :
    mfderiv I J φ x (α.reebVectorField x) = β.reebVectorField (φ x) :=
  SmoothForm.mfderiv_reebVectorField_of_mpullback_eventuallyEq
    ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx)).of_le (by simp))
    (φ.isInvertible_mfderiv (by simp) hx).bijective
    (Filter.eventually_of_mem (φ.open_source.mem_nhds hx) hφ) hβ

/-! ### Levi forms under conformal pullbacks -/

variable [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}

/-- **The Levi data of a conformal pullback.** Let `φ` be a partial diffeomorphism from `M` to `N`
which pulls `β` back to a multiple of `α` at every point of its source, and let `α` be contact at
a point `x` of the source, where `φ^* β = h α`. Then `dβ(dφ v, dφ w) = h dα(v, w)` for `v` and `w`
in `ker α_x`: the differential of `φ` at `x` is conformally symplectic for the Levi forms, with
the factor `h`. -/
theorem mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul (φ : PartialDiffeomorph I J M N ∞)
    (hφ : ∀ y ∈ φ.source, ∃ h : ℝ, TauCeti.mpullback I J φ β.val y = h • α.val y) {x : M}
    (hx : x ∈ φ.source) (hαx : IsContactFormAt α.val x) {h : ℝ}
    (hh : TauCeti.mpullback I J φ β.val x = h • α.val x) {v w : TangentSpace I x}
    (hv : v ∈ RoughForm.ker α.val x) (hw : w ∈ RoughForm.ker α.val x) :
    mextDeriv β.val (φ x) ![mfderiv I J φ x v, mfderiv I J φ x w] =
      h * mextDeriv α.val x ![v, w] := by
  -- Work on the open set `W` of points of the source of `φ` at which `α` is contact.
  let W : TopologicalSpace.Opens M := ⟨φ.source ∩ {y | IsContactFormAt α.val y},
    φ.open_source.inter (SmoothForm.isOpen_setOf_isContactFormAt α)⟩
  have hφW : ContMDiff I J ∞ (φ ∘ (Subtype.val : W → M)) :=
    φ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun z ↦ z.property.1
  set αW := SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal α
  set βW := SmoothForm.mpullback _ hφW β
  have hαW (z : W) : αW.val z = α.val z := SmoothForm.coe_mpullback_subtype_val_apply α z
  have hβW (z : W) : βW.val z = TauCeti.mpullback I J φ β.val z :=
    SmoothForm.coe_mpullback_comp_subtypeVal_apply hφW β z
  -- On `W`, `φ^* β` is a smooth multiple `f α` of the nowhere-vanishing form `α`.
  obtain ⟨f, ⟨hf, hfβ⟩, -⟩ := SmoothForm.existsUnique_fun_smul_of_ker_le (α := αW) (β := βW)
    (fun z ↦ by rw [hαW]; exact z.property.2.ne_zero) fun z u hu ↦ by
      obtain ⟨c, hc⟩ := hφ z z.property.1
      have hu' : α.val z ![u] = 0 := by rw [← hαW]; exact RoughForm.mem_ker.1 hu
      -- The values of `βW` and of `c α` at `z` act on the same model space.
      exact RoughForm.mem_ker.2 (by rw [hβW, hc]; exact (congrArg (c * ·) hu').trans (mul_zero c))
  let z₀ : W := ⟨x, hx, hαx⟩
  have hfz₀ : f z₀ = h := by
    have hfh := (hfβ z₀).symm.trans (hβW z₀)
    rw [hαW, hh] at hfh
    exact smul_left_injective ℝ hαx.ne_zero hfh
  -- By the Leibniz rule, `d(f α) = f dα` on `ker α_x`.
  have hLeibniz (a b : TangentSpace I z₀) (ha : αW.val z₀ ![a] = 0) (hb : αW.val z₀ ![b] = 0) :
      mextDeriv βW.val z₀ ![a, b] = h * mextDeriv αW.val z₀ ![a, b] := by
    have hd := mextDeriv_fun_smul_apply ((hf z₀).mdifferentiableAt (by simp))
      (αW.mdifferentiableAt z₀) a b
    rwa [ha, hb, mul_zero, mul_zero, sub_zero, zero_add, hfz₀, ← funext hfβ] at hd
  have hd := hLeibniz v w (by rw [hαW]; exact RoughForm.mem_ker.1 hv)
    (by rw [hαW]; exact RoughForm.mem_ker.1 hw)
  -- Read both exterior derivatives in `M` and `N`.
  have hdαW (a b : TangentSpace I z₀) :
      mextDeriv αW.val z₀ ![a, b] = mextDeriv α.val z₀ ![a, b] := by
    rw [SmoothForm.mextDeriv_mpullback_apply_two, Manifold.mfderiv_subtype_val_apply,
      Manifold.mfderiv_subtype_val_apply]
  -- The base points `z₀` of `W` and `x` of `M` agree, and so do their tangent spaces.
  exact (SmoothForm.mextDeriv_mpullback_comp_subtypeVal_apply_two hφW β z₀ v w).symm.trans
    (hd.trans (congrArg (h * ·) (hdαW v w)))

end PartialDiffeomorph

/-! ### The standard contact form -/

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A diffeomorphism `(q, p, z) ↦ (q, c p, c z)` of the standard contact space pulls the standard
contact form back to `c` times itself. -/
theorem mpullback_innerProductContactForm_of_coe_eq {c : ℝ}
    {e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ)} (he : ⇑e = fun x ↦ (x.1, c • x.2)) :
    SmoothForm.mpullback e e.contMDiff (innerProductContactForm V) =
      c • innerProductContactForm V := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, he, mpullback_innerProductContactForm_smul]

/-- A diffeomorphism `(q, p, z) ↦ (q, c p, c z)` of the standard contact space pulls the standard
contact form back to `c` times itself, pointwise. -/
theorem mpullback_innerProductContactForm_apply_of_coe_eq {c : ℝ}
    {e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ)} (he : ⇑e = fun x ↦ (x.1, c • x.2)) (x : V × V × ℝ) :
    (SmoothForm.mpullback e e.contMDiff (innerProductContactForm V)).val x =
      c • (innerProductContactForm V).val x := by
  rw [mpullback_innerProductContactForm_of_coe_eq he, SmoothForm.smul_toRoughForm, Pi.smul_apply]

/-- A diffeomorphism `(q, p, z) ↦ (q, c p, c z)` of the standard contact space is a
contactomorphism. -/
theorem isContactomorphism_innerProductContactForm_of_coe_eq {c : ℝ}
    {e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ)} (he : ⇑e = fun x ↦ (x.1, c • x.2)) :
    e.IsContactomorphism (innerProductContactForm V) (innerProductContactForm V) := by
  rw [Diffeomorph.IsContactomorphism, mpullback_innerProductContactForm_of_coe_eq he]
  refine SmoothForm.kerDistribution_smul fun hc ↦ ?_
  -- For `c = 0` the map is not surjective.
  obtain ⟨x, hx⟩ := e.surjective (0, 0, 1)
  simp [he, hc, Prod.ext_iff] at hx

/-- A diffeomorphism `(q, p, z) ↦ (q, c p, c z)` of the standard contact space preserves the
coorientation exactly when `c > 0`. -/
theorem preservesCoorientation_innerProductContactForm_iff_of_coe_eq {c : ℝ}
    {e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ)} (he : ⇑e = fun x ↦ (x.1, c • x.2)) :
    e.PreservesCoorientation (innerProductContactForm V) (innerProductContactForm V) ↔ 0 < c := by
  refine ⟨fun h ↦ ?_, fun hc x ↦ ⟨c, hc, mpullback_innerProductContactForm_apply_of_coe_eq he x⟩⟩
  obtain ⟨d, hd, h₀⟩ := h 0
  rw [mpullback_innerProductContactForm_apply_of_coe_eq he] at h₀
  have hcd : c = d :=
    smul_left_injective ℝ ((isContactForm_innerProductContactForm V).apply_ne_zero 0) h₀
  exact hcd ▸ hd

/-- A diffeomorphism `(q, p, z) ↦ (q, c p, c z)` of the standard contact space is a strict
contactomorphism exactly when `c = 1`. -/
theorem isStrictContactomorphism_innerProductContactForm_iff_of_coe_eq {c : ℝ}
    {e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ)} (he : ⇑e = fun x ↦ (x.1, c • x.2)) :
    e.IsStrictContactomorphism (innerProductContactForm V) (innerProductContactForm V) ↔
      c = 1 := by
  rw [Diffeomorph.IsStrictContactomorphism, mpullback_innerProductContactForm_of_coe_eq he]
  refine ⟨fun h ↦ ?_, fun hc ↦ by rw [hc, one_smul]⟩
  have h₀ := congrArg (fun β : SmoothForm 𝓘(ℝ, V × V × ℝ) (V × V × ℝ) ℝ 1 ↦ β.val 0) h
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply] at h₀
  exact smul_left_injective ℝ ((isContactForm_innerProductContactForm V).apply_ne_zero 0)
    (h₀.trans (one_smul ℝ _).symm)

/-- For every `c ≠ 0` the map `(q, p, z) ↦ (q, c p, c z)` is a diffeomorphism. -/
private theorem exists_diffeomorph_coe_eq {c : ℝ} (hc : c ≠ 0) :
    ∃ e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ), ⇑e = fun x ↦ (x.1, c • x.2) :=
  ⟨((ContinuousLinearEquiv.refl ℝ V).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))).toDiffeomorph, by
      funext x
      simp [Units.smul_def]⟩

/-- Not every contactomorphism preserves the coorientation: `(q, p, z) ↦ (q, -p, -z)` reverses
the coorientation of the standard contact structure. -/
theorem exists_isContactomorphism_not_preservesCoorientation :
    ∃ e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ),
      e.IsContactomorphism (innerProductContactForm V) (innerProductContactForm V) ∧
        ¬ e.PreservesCoorientation (innerProductContactForm V) (innerProductContactForm V) := by
  obtain ⟨e, he⟩ := exists_diffeomorph_coe_eq (V := V) (c := -1) (by norm_num)
  refine ⟨e, isContactomorphism_innerProductContactForm_of_coe_eq he, ?_⟩
  rw [preservesCoorientation_innerProductContactForm_iff_of_coe_eq he]
  norm_num

/-- Not every coorientation-preserving contactomorphism is strict: `(q, p, z) ↦ (q, 2 p, 2 z)`
pulls the standard contact form `α` back to `2 α`. -/
theorem exists_preservesCoorientation_not_isStrictContactomorphism :
    ∃ e : (V × V × ℝ) ≃ₘ[ℝ] (V × V × ℝ),
      e.PreservesCoorientation (innerProductContactForm V) (innerProductContactForm V) ∧
        ¬ e.IsStrictContactomorphism (innerProductContactForm V) (innerProductContactForm V) := by
  obtain ⟨e, he⟩ := exists_diffeomorph_coe_eq (V := V) (c := 2) (by norm_num)
  refine ⟨e, (preservesCoorientation_innerProductContactForm_iff_of_coe_eq he).mpr (by norm_num),
    ?_⟩
  rw [isStrictContactomorphism_innerProductContactForm_iff_of_coe_eq he]
  norm_num

end TauCeti
