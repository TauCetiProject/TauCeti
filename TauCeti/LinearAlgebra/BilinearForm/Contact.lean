/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Restrict
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Contact covectors

A covector `a` on a vector space `V` is **contact** for a bilinear form `B` when `a ≠ 0` and `B`
restricts to a nondegenerate form on the hyperplane `ker a`
(`Module.Dual.IsContact`). This is the pointwise linear algebra of a contact form on a manifold:
a one-form `α` is contact exactly when, at every point `x`, the covector `α_x` is contact for the
bilinear form `dα_x`.

The condition only depends on `B` through its values on `ker a × ker a`
(`Module.Dual.isContact_congr`), and is unchanged when `a` or `B` is multiplied by a nonzero
scalar. Together these give the pointwise form of the rescaling law for contact forms: since
`d(f α) = df ∧ α + f dα`, and `df ∧ α` vanishes on `ker α × ker α`, the forms `α` and `f α` are
contact together whenever `f` vanishes nowhere.

For an alternating `B`, the hyperplane `ker a` carries a nondegenerate alternating form, so it has
even dimension and `V` has odd dimension (`Module.Dual.IsContact.odd_finrank`). A subspace of
`ker a` on which `B` vanishes has at most half the dimension of `ker a`, so `2 dim W + 1 ≤ dim V`
(`Module.Dual.IsContact.two_mul_finrank_add_one_le`). This is the dimension bound for isotropic and
Legendrian submanifolds of a contact manifold.

Contact covectors arise on hyperplanes transverse to a vector. If `B` is nondegenerate and
alternating, `L : U → V` is injective and `z` is a vector outside the range of `L` which together
with it spans `V`, then `u ↦ B z (L u)` is contact for the restriction `B (L ·) (L ·)` of `B` to
`U` (`Module.Dual.isContact_comp_compl₁₂`). This is the pointwise reason why the primitive
`ι_Z ω` of a symplectic form restricts to a contact form on a hypersurface transverse to `Z`.

The **symplectization form** `((s, v), (t, w)) ↦ s * a w - t * a v + B v w` on `K × V`
(`Module.Dual.symplectizationForm`) is nondegenerate exactly when `a` is contact for `B`
(`Module.Dual.isContact_iff_nondegenerate_symplectizationForm`). This is the pointwise linear
algebra of the symplectization: up to the factor `eᵗ`, it is the value of `d(eᵗ α)` at a point
`(t, x)` of `ℝ × M`, with `a = α_x` and `B = dα_x`.

For an alternating `B` and a contact covector `a`, the bilinear form `B + a ⊗ a`,
`(v, w) ↦ B v w + a v * a w`, is left-separating
(`Module.Dual.IsContact.separatingLeft_add_smulRight`), so in finite dimension `v ↦ B v + a(v) a`
is an isomorphism onto the dual. This is the pointwise contact flat map `X ↦ ι_X dα + α(X) α` of a
contact form. In odd finite dimension the converse holds, so contactness is exactly the
left-separation of `B + a ⊗ a` (`Module.Dual.isContact_iff_separatingLeft_add_smulRight`). The
preimage of `a` itself is characterized by the Reeb equations: `B r + a(r) a = a` exactly when
`a r = 1` and `B r = 0` (`Module.Dual.IsContact.add_smulRight_apply_eq_self_iff`).

A contact covector `a` on a finite-dimensional space has a **Reeb vector** `r = a.reebVector B`
(`Module.Dual.reebVector`): the unique vector with `a r = 1` which is `B`-orthogonal to `ker a`.
For alternating `B` it spans the kernel of `B`, and `V = ker a ⊕ K r`. Replacing `a` by `c a` and
`B` by a form agreeing with `c B` up to a term `l ∧ a` changes `r` into `c⁻¹ r` plus an explicit
correction in `ker a` (`Module.Dual.IsContact.reebVector_smul_eq_inv_smul_add_iff`). This is the
pointwise form of the Reeb vector field of a contact form and of its rescaling law.

## Main declarations

* `Module.Dual.IsContact`: `a ≠ 0` and `B` is nondegenerate on `ker a`.
* `Module.Dual.isContact_iff_of_isRefl`: for a reflexive `B`, the elementwise criterion: the only
  vector of `ker a` which is `B`-orthogonal to all of `ker a` is zero.
* `Module.Dual.isContact_congr`, `Module.Dual.isContact_smul_iff`,
  `Module.Dual.isContact_smul_bilinForm_iff`: invariance under changes of `B` off `ker a` and
  under nonzero rescaling of `a` and of `B`.
* `Module.Dual.IsContact.even_finrank_ker`, `Module.Dual.IsContact.odd_finrank`: the dimension
  count.
* `Module.Dual.IsContact.two_mul_finrank_add_one_le`: the dimension bound for subspaces of `ker a`
  on which `B` vanishes.
* `Module.Dual.isContact_comp_compl₁₂`: the covector `B z` restricted to a hyperplane transverse to
  `z` is contact for the restriction of a nondegenerate alternating `B`.
* `Module.Dual.isContact_comp_linearEquiv_compl₁₂_iff`,
  `Module.Dual.IsContact.reebVector_comp_linearEquiv_compl₁₂`: contactness and the Reeb vector
  are transported by linear equivalences.
* `Module.Dual.IsContact.apply_reebVector_comp_compl₁₂`: a surjective linear map carries the Reeb
  vector of a pulled-back pair to that of the original pair.
* `Module.Dual.symplectizationForm`,
  `Module.Dual.isContact_iff_nondegenerate_symplectizationForm`: the symplectization form, which
  is nondegenerate exactly for contact covectors.
* `Module.Dual.IsContact.separatingLeft_add_smulRight`: `B + a ⊗ a` is left-separating.
* `Module.Dual.isContact_iff_separatingLeft_add_smulRight`: in odd finite dimension, `a` is contact
  exactly when `B + a ⊗ a` is left-separating.
* `Module.Dual.IsContact.add_smulRight_apply_eq_self_iff`: the preimage of `a` under
  `v ↦ B v + a(v) a`.
* `Module.Dual.reebVector`, `Module.Dual.IsContact.eq_reebVector_iff`: the Reeb vector and its
  characterization; `Module.Dual.IsContact.eq_reebVector` is the uniqueness half, in every
  dimension.
* `Module.Dual.IsContact.ker_eq_span_reebVector`,
  `Module.Dual.IsContact.isCompl_ker_span_reebVector`: the Reeb line is the kernel of `B` and is
  complementary to `ker a`.
* `Module.Dual.IsContact.reebVector_smul_eq_inv_smul_add_iff`: the rescaling law.
* `Module.Dual.isContact_fst_compl₁₂_snd_iff`, `Module.Dual.reebVector_fst_compl₁₂_snd`: on
  `K × F`, the first projection is contact for `τ` on the second components exactly when `τ` is
  nondegenerate, with Reeb vector `(1, 0)`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Section 1.1.
-/

public section

open Module

namespace Module.Dual

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {a : Module.Dual K V} {B B' : LinearMap.BilinForm K V}

/-- A covector `a` is **contact** for a bilinear form `B` when it is nonzero and `B` restricts to a
nondegenerate bilinear form on the hyperplane `ker a`. For a one-form `α` on a manifold, the
covector `α_x` being contact for `dα_x` at every point `x` is the contact condition. -/
def IsContact (a : Module.Dual K V) (B : LinearMap.BilinForm K V) : Prop :=
  a ≠ 0 ∧ (B.restrict (LinearMap.ker a)).Nondegenerate

theorem isContact_def :
    a.IsContact B ↔ a ≠ 0 ∧ (B.restrict (LinearMap.ker a)).Nondegenerate :=
  Iff.rfl

/-- A contact covector is nonzero. -/
theorem IsContact.ne_zero (h : a.IsContact B) : a ≠ 0 :=
  h.1

/-- A contact covector's bilinear form is nondegenerate on its kernel. -/
theorem IsContact.nondegenerate_restrict (h : a.IsContact B) :
    (B.restrict (LinearMap.ker a)).Nondegenerate :=
  h.2

/-- For a reflexive bilinear form, and in particular for an alternating one, a covector `a` is
contact exactly when it is nonzero and no nonzero vector of `ker a` is `B`-orthogonal to all of
`ker a`. -/
theorem isContact_iff_of_isRefl (hB : B.IsRefl) :
    a.IsContact B ↔
      a ≠ 0 ∧ ∀ v, a v = 0 → (∀ w, a w = 0 → B v w = 0) → v = 0 := by
  have hrefl : (B.restrict (LinearMap.ker a)).IsRefl := fun v w h ↦ hB v w h
  rw [isContact_def, LinearMap.BilinForm.Nondegenerate,
    LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl]
  refine and_congr_right fun _ ↦ ⟨fun h v hv hvw ↦ ?_, fun h v hv ↦ ?_⟩
  · have := h ⟨v, hv⟩ fun w ↦ hvw w w.property
    simpa using congrArg Subtype.val this
  · exact Subtype.ext <| h v v.property fun w hw ↦ hv ⟨w, hw⟩

/-- Whether `a` is contact for `B` only depends on the values of `B` on `ker a × ker a`. -/
theorem isContact_congr (h : ∀ v w, a v = 0 → a w = 0 → B v w = B' v w) :
    a.IsContact B ↔ a.IsContact B' := by
  have hrestrict : B.restrict (LinearMap.ker a) = B'.restrict (LinearMap.ker a) := by
    ext v w
    exact h v w v.property w.property
  rw [isContact_def, isContact_def, hrestrict]

/-- A nonzero multiple of a covector is contact for `B` exactly when the covector is. -/
@[simp]
theorem isContact_smul_iff {c : K} (hc : c ≠ 0) : (c • a).IsContact B ↔ a.IsContact B := by
  rw [isContact_def, isContact_def, LinearMap.ker_smul _ _ hc, smul_ne_zero_iff_right hc]

/-- A covector is contact for a nonzero multiple of `B` exactly when it is contact for `B`. -/
@[simp]
theorem isContact_smul_bilinForm_iff {c : K} (hc : c ≠ 0) :
    a.IsContact (c • B) ↔ a.IsContact B := by
  rw [isContact_def, isContact_def, LinearMap.BilinForm.restrict_smul,
    TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hc)]

/-- For an alternating `B`, the kernel of a contact covector has even dimension. -/
theorem IsContact.even_finrank_ker [FiniteDimensional K V] (hB : B.IsAlt) (h : a.IsContact B) :
    Even (finrank K (LinearMap.ker a)) :=
  LinearMap.BilinForm.IsAlt.even_finrank (B := B.restrict (LinearMap.ker a))
    (fun v ↦ hB v) h.nondegenerate_restrict

/-- A finite-dimensional space carrying a covector which is contact for an alternating bilinear
form has odd dimension. -/
theorem IsContact.odd_finrank [FiniteDimensional K V] (hB : B.IsAlt) (h : a.IsContact B) :
    Odd (finrank K V) := by
  rw [← finrank_ker_add_one_of_ne_zero h.ne_zero]
  exact (h.even_finrank_ker hB).add_one

/-- **Isotropic subspaces of a contact hyperplane.** If `a` is contact for `B`, then a subspace `W`
of `ker a` on which `B` vanishes identically satisfies `2 dim W + 1 ≤ dim V`. No symmetry
assumption on `B` is needed. -/
theorem IsContact.two_mul_finrank_add_one_le [FiniteDimensional K V] (h : a.IsContact B)
    {W : Submodule K V} (hWa : W ≤ LinearMap.ker a) (hWB : ∀ v ∈ W, ∀ w ∈ W, B v w = 0) :
    2 * finrank K W + 1 ≤ finrank K V := by
  -- `W`, read inside `ker a`, is contained in its orthogonal for the nondegenerate restriction.
  have hle : W.comap (LinearMap.ker a).subtype ≤
      (B.restrict (LinearMap.ker a)).orthogonal (W.comap (LinearMap.ker a).subtype) :=
    fun v hv ↦ LinearMap.BilinForm.mem_orthogonal_iff.2 fun w hw ↦ hWB w hw v hv
  have hW := LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal
    h.nondegenerate_restrict hle
  rw [(Submodule.comapSubtypeEquivOfLe hWa).finrank_eq] at hW
  have hker := finrank_ker_add_one_of_ne_zero h.ne_zero
  omega

/-! ### Hyperplanes transverse to a vector -/

/-- **Transverse hyperplanes of a nondegenerate alternating form carry contact covectors.** Let
`B` be a nondegenerate alternating form on `V`, let `L : U → V` be injective, and let `z` be a
vector outside the range of `L` which together with it spans `V`, so that `L` identifies `U` with
a hyperplane transverse to `z`. Then the covector `u ↦ B z (L u)` on `U` is contact for the
restricted form `B (L ·) (L ·)`.

This is the linear algebra behind hypersurfaces of contact type: when `ι_Z ω = α` for a vector
field `Z` transverse to a hypersurface, the restriction of `α` to the hypersurface is a contact
form. -/
theorem isContact_comp_compl₁₂ {U : Type*} [AddCommGroup U] [Module K U] (hB : B.IsAlt)
    (hB' : B.SeparatingLeft) {L : U →ₗ[K] V} (hL : Function.Injective L) {z : V}
    (hz : z ∉ LinearMap.range L) (hLz : LinearMap.range L ⊔ K ∙ z = ⊤) :
    IsContact ((B z).comp L) (B.compl₁₂ L L) := by
  have hdecomp (v : V) : ∃ u : U, ∃ c : K, L u + c • z = v := by
    obtain ⟨_, ⟨u, rfl⟩, _, hw, h⟩ := Submodule.mem_sup.1 (hLz ▸ Submodule.mem_top : v ∈ _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨u, c, h⟩
  have hzL (u : U) : B (L u) z = -B z (L u) := (hB.neg_eq z (L u)).symm
  -- The covector does not vanish: otherwise `B z` would vanish on `range L` and on `z`.
  have hne : (B z).comp L ≠ 0 := by
    intro h
    refine hz (hB' z (fun v ↦ ?_) ▸ Submodule.zero_mem _)
    obtain ⟨u, c, rfl⟩ := hdecomp v
    simpa [hB z] using LinearMap.congr_fun h u
  refine (isContact_iff_of_isRefl (B := B.compl₁₂ L L)
    fun x y hxy ↦ hB.isRefl (L x) (L y) hxy).2 ⟨hne, ?_⟩
  intro u hu huw
  simp only [LinearMap.comp_apply, LinearMap.compl₁₂_apply] at hu huw
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, B z (L u₁) ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  -- `B (L u)` vanishes on `ker (B z)`, so it is the multiple `c • B z`.
  set c := B (L u) (L u₁) / B z (L u₁)
  have hc : L u - c • z = 0 := by
    refine hB' _ fun v ↦ ?_
    obtain ⟨w, d, rfl⟩ := hdecomp v
    have hw := huw (w - (B z (L w) / B z (L u₁)) • u₁) (by
      simp [div_mul_cancel₀ _ hu₁])
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      map_add, hzL, hu, hB z] at hw ⊢
    rw [sub_eq_zero] at hw
    rw [hw]
    simp only [c]
    field_simp
    ring
  -- Hence `L u` is a multiple of `z`, which lies outside `range L` unless the multiple is zero.
  have hc0 : c = 0 := by
    by_contra hc0
    refine hz ⟨c⁻¹ • u, ?_⟩
    rw [map_smul, sub_eq_zero.1 hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [hc0, zero_smul, sub_zero] at hc
  exact hL (hc.trans (map_zero L).symm)

/-! ### Transport along linear equivalences -/

/-- **Contactness is invariant under linear equivalences.** For a linear equivalence
`e : V ≃ V'`, the pullback `a' ∘ e` is contact for the pullback `B' ∘ (e × e)` exactly when `a'`
is contact for `B'`. -/
@[simp]
theorem isContact_comp_linearEquiv_compl₁₂_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') {a' : Module.Dual K V'} {B' : LinearMap.BilinForm K V'} :
    IsContact (a' ∘ₗ (e : V →ₗ[K] V')) (B'.compl₁₂ (e : V →ₗ[K] V') e) ↔ a'.IsContact B' := by
  have hker : (LinearMap.ker (a' ∘ₗ (e : V →ₗ[K] V'))).map (e : V →ₗ[K] V') =
      LinearMap.ker a' := by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective e.surjective]
  -- The kernels correspond under `e`, and so do the restricted forms.
  set e₀ := e.ofSubmodules _ _ hker
  have hrestrict : LinearMap.BilinForm.restrict (B'.compl₁₂ (e : V →ₗ[K] V') e)
      (LinearMap.ker (a' ∘ₗ (e : V →ₗ[K] V'))) =
      LinearMap.BilinForm.congr e₀.symm (B'.restrict (LinearMap.ker a')) := by
    ext v w
    simp [e₀, LinearMap.BilinForm.congr_apply]
  rw [isContact_def, isContact_def, hrestrict, LinearMap.BilinForm.nondegenerate_congr_iff]
  refine and_congr_left fun _ ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h, LinearMap.zero_comp]⟩
  ext v
  simpa using LinearMap.congr_fun h (e.symm v)

/-- On `K × F`, the first projection is contact for the pullback of a bilinear form `τ` along the
second projection exactly when `τ` is nondegenerate: the kernel of the first projection is
`{0} × F`, on which the pulled-back form is `τ`. -/
theorem isContact_fst_compl₁₂_snd_iff {F : Type*} [AddCommGroup F] [Module K F]
    {τ : LinearMap.BilinForm K F} :
    IsContact (LinearMap.fst K K F) (τ.compl₁₂ (LinearMap.snd K K F) (LinearMap.snd K K F)) ↔
      τ.Nondegenerate := by
  -- The kernel `{0} × F` of the first projection is a copy of `F`.
  let e : F ≃ₗ[K] LinearMap.ker (LinearMap.fst K K F) :=
    { toFun := fun w ↦ ⟨(0, w), rfl⟩
      invFun := fun v ↦ (v : K × F).2
      map_add' := fun _ _ ↦ Subtype.ext (by simp [-LinearMap.ker_fst])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [-LinearMap.ker_fst])
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ Subtype.ext (Prod.ext (LinearMap.mem_ker.1 v.property).symm rfl) }
  have hrestrict : LinearMap.BilinForm.restrict
      (τ.compl₁₂ (LinearMap.snd K K F) (LinearMap.snd K K F))
      (LinearMap.ker (LinearMap.fst K K F)) = LinearMap.BilinForm.congr e τ := by
    ext v w
    simp [LinearMap.BilinForm.congr_apply, e, -LinearMap.ker_fst]
  have hne : LinearMap.fst K K F ≠ 0 := fun h ↦ by
    simpa using LinearMap.congr_fun h (1, 0)
  rw [isContact_def, hrestrict, LinearMap.BilinForm.nondegenerate_congr_iff]
  exact and_iff_right hne

/-! ### The symplectization form -/

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {a : Module.Dual K V} {B : LinearMap.BilinForm K V}

/-- The **symplectization form** of a covector `a` and a bilinear form `B` on `V`: the bilinear
form `((s, v), (t, w)) ↦ s * a w - t * a v + B v w` on `K × V`. Up to the positive factor `eᵗ`, it
is the value of `d(eᵗ α)` at a point `(t, x)` of `ℝ × M`, for a one-form `α` on a manifold `M`,
with `a = α_x` and `B = dα_x`. -/
def symplectizationForm (a : Module.Dual K V) (B : LinearMap.BilinForm K V) :
    LinearMap.BilinForm K (K × V) :=
  LinearMap.mk₂ K (fun x y ↦ x.1 * a y.2 - y.1 * a x.2 + B x.2 y.2)
    (fun x x' y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y y' ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

@[simp]
theorem symplectizationForm_apply (x y : K × V) :
    a.symplectizationForm B x y = x.1 * a y.2 - y.1 * a x.2 + B x.2 y.2 :=
  (rfl)

/-- The symplectization form of an alternating form is alternating. -/
theorem isAlt_symplectizationForm (hB : B.IsAlt) : (a.symplectizationForm B).IsAlt := fun x ↦ by
  simp [hB x.2]

/-- Swapping the arguments of the symplectization form of `a` and `B` gives the symplectization
form of `-a` and of the swapped form `B.flip`. -/
theorem flip_symplectizationForm :
    LinearMap.flip (a.symplectizationForm B) = (-a).symplectizationForm (LinearMap.flip B) := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  simp only [LinearMap.flip_apply, symplectizationForm_apply, LinearMap.neg_apply]
  ring

end CommRing

/-- The symplectization form of `a` and `B` is left-separating exactly when `a` is nonzero and the
restriction of `B` to `ker a` is left-separating. -/
theorem separatingLeft_symplectizationForm_iff :
    (a.symplectizationForm B).SeparatingLeft ↔
      a ≠ 0 ∧ (B.restrict (LinearMap.ker a)).SeparatingLeft := by
  constructor
  · intro h
    -- If `a = 0`, then `(1, 0)` is orthogonal to everything.
    have ha : a ≠ 0 := fun ha ↦ one_ne_zero <| congrArg Prod.fst <|
      h ((1 : K), (0 : V)) fun y ↦ by simp [ha]
    refine ⟨ha, fun v hv ↦ ?_⟩
    -- `B v` vanishes on `ker a`, so it is a multiple `c • a`, and `(-c, v)` is orthogonal to
    -- everything.
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (Module.Dual.mem_span_singleton_of_ker_le_ker fun w hw ↦ LinearMap.mem_ker.2 <| by
        simpa using hv ⟨w, hw⟩)
    have h0 := h (-c, v) fun y ↦ by
      simp only [symplectizationForm_apply, LinearMap.mem_ker.1 v.property, ← hc,
          LinearMap.smul_apply,
        smul_eq_mul]
      ring
    exact Subtype.ext (congrArg Prod.snd h0)
  · rintro ⟨ha, hr⟩ x hx
    obtain ⟨u, hu⟩ : ∃ u, a u ≠ 0 := by
      by_contra! h'
      exact ha (LinearMap.ext h')
    -- Testing against `(1, 0)` shows `a x.2 = 0`.
    have hx₂ : a x.2 = 0 := by simpa using hx ((1 : K), (0 : V))
    -- Testing against `(0, w)` for `w ∈ ker a` shows `x.2 = 0`.
    have hx₂' : x.2 = 0 := congrArg Subtype.val <| hr ⟨x.2, hx₂⟩ fun w ↦ by
      simpa [LinearMap.mem_ker.1 w.property] using hx ((0 : K), (w : V))
    -- Testing against `(0, u)` shows `x.1 = 0`.
    have hx₁ : x.1 = 0 := by
      have := hx ((0 : K), u)
      simp only [symplectizationForm_apply, hx₂', map_zero, mul_zero, sub_zero,
        LinearMap.zero_apply, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hu
    exact Prod.ext hx₁ hx₂'

/-- **Symplectization of a contact covector.** The symplectization form
`((s, v), (t, w)) ↦ s * a w - t * a v + B v w` on `K × V` is nondegenerate exactly when `a` is
contact for `B`. This is the pointwise reason why `d(eᵗ α)` is a symplectic form on `ℝ × M`
exactly when `α` is a contact form on `M`. -/
theorem isContact_iff_nondegenerate_symplectizationForm :
    a.IsContact B ↔ (a.symplectizationForm B).Nondegenerate := by
  -- Right separation is left separation of the swapped form, which is again a symplectization.
  have hright : (a.symplectizationForm B).SeparatingRight ↔
      a ≠ 0 ∧ (B.restrict (LinearMap.ker a)).SeparatingRight := by
    rw [← LinearMap.flip_separatingLeft, flip_symplectizationForm,
      separatingLeft_symplectizationForm_iff, LinearMap.ker_neg, neg_ne_zero,
      ← LinearMap.flip_separatingLeft (B := B.restrict _)]
    simp only [← LinearMap.BilinForm.flip_eq_linearMap_flip, LinearMap.BilinForm.flip_restrict]
  rw [isContact_def]
  exact ⟨fun ⟨ha, hl, hr⟩ ↦ ⟨separatingLeft_symplectizationForm_iff.2 ⟨ha, hl⟩, hright.2 ⟨ha, hr⟩⟩,
    fun ⟨hl, hr⟩ ↦ ⟨(separatingLeft_symplectizationForm_iff.1 hl).1,
      (separatingLeft_symplectizationForm_iff.1 hl).2, (hright.1 hr).2⟩⟩

/-! ### The contact flat map -/

/-- For an alternating `B` and a contact covector `a`, the bilinear form `B + a ⊗ a`,
`(v, w) ↦ B v w + a v * a w`, is left-separating. This is the linear algebra behind the
contact flat map `v ↦ ι_v dα + α(v) α` of a contact form, which is invertible in finite
dimension. -/
theorem IsContact.separatingLeft_add_smulRight (hB : B.IsAlt) (h : a.IsContact B) :
    (B + a.smulRight a).SeparatingLeft := by
  intro v hv
  have hvv : a v = 0 := by
    simpa [hB v] using hv v
  refine Subtype.ext_iff.1 (h.nondegenerate_restrict.1 ⟨v, hvv⟩ fun w ↦ ?_)
  simpa [w.property] using hv w

/-- **The converse in odd dimension.** On a space of odd finite dimension, if `B` is
alternating and `B + a ⊗ a` is left-separating, then `a` is contact for `B`. The dimension
hypothesis is needed: on a symplectic plane, `a = 0` is not contact although `B + a ⊗ a = B` is
left-separating. -/
theorem isContact_of_separatingLeft_add_smulRight (hB : B.IsAlt) (hodd : Odd (finrank K V))
    (h : (B + a.smulRight a).SeparatingLeft) : a.IsContact B := by
  have : FiniteDimensional K V := finite_of_finrank_pos hodd.pos
  have hBv (v w : V) : (B + a.smulRight a) v w = B v w + a v * a w := by simp
  -- An alternating form on an odd-dimensional space is degenerate: pick `k ≠ 0` in its kernel.
  obtain ⟨k, hkB, hk⟩ : ∃ k, (∀ w, B k w = 0) ∧ k ≠ 0 := by
    by_contra! hcon
    exact Nat.not_even_iff_odd.2 hodd (LinearMap.BilinForm.IsAlt.even_finrank hB
      ((LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB.isRefl).2 hcon))
  -- Since `B + a ⊗ a` is left-separating, `a k ≠ 0`.
  have hak : a k ≠ 0 := fun hak ↦ hk (h k fun w ↦ by rw [hBv, hkB, hak, zero_mul, add_zero])
  refine (isContact_iff_of_isRefl hB.isRefl).2 ⟨fun ha ↦ hak (by simp [ha]), fun v hv hvw ↦ ?_⟩
  refine h v fun w ↦ ?_
  -- Split `w` along `ker a ⊕ K k`; `B v k = -B k v = 0`.
  have hw : a (w - (a w / a k) • k) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hak, sub_self]
  have hvk : B v k = 0 := by rw [← hB.neg_eq, hkB, neg_zero]
  have hsplit : B v w = B v (w - (a w / a k) • k) + (a w / a k) * B v k := by
    rw [map_sub, map_smul, smul_eq_mul, sub_add_cancel]
  rw [hBv, hv, zero_mul, add_zero, hsplit, hvw _ hw, hvk, mul_zero, add_zero]

/-- On a space of odd finite dimension, for an alternating `B`, the covector `a` is
contact for `B` exactly when `B + a ⊗ a` is left-separating. -/
theorem isContact_iff_separatingLeft_add_smulRight (hB : B.IsAlt) (hodd : Odd (finrank K V)) :
    a.IsContact B ↔ (B + a.smulRight a).SeparatingLeft :=
  ⟨fun h ↦ h.separatingLeft_add_smulRight hB, isContact_of_separatingLeft_add_smulRight hB hodd⟩

/-- For an alternating `B` and a contact covector `a`, a vector `r` solves `B r + a(r) a = a`
exactly when `a r = 1` and `r` is `B`-orthogonal to everything: these are the Reeb equations. -/
theorem IsContact.add_smulRight_apply_eq_self_iff (hB : B.IsAlt) (h : a.IsContact B) {r : V} :
    (B + a.smulRight a) r = a ↔ a r = 1 ∧ B r = 0 := by
  refine ⟨fun hr ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by ext w; simp [h₁, h₂]⟩
  have hr' (w : V) : B r w + a r * a w = a w := by
    simpa using LinearMap.congr_fun hr w
  -- Evaluating at `r` itself gives `a r * a r = a r`, so `a r` is `0` or `1`.
  have hrr : a r * a r = a r := by
    simpa [hB r] using hr' r
  have h₁ : a r = 1 := by
    by_cases h₀ : a r = 0
    · -- If `a r = 0`, then `r ∈ ker a` is `B`-orthogonal to `ker a`, so `r = 0` and `a = 0`.
      have hr₀ : r = 0 := Subtype.ext_iff.1 <| h.nondegenerate_restrict.1 ⟨r, h₀⟩ fun w ↦ by
        simpa [h₀, w.property] using hr' w
      exact absurd (LinearMap.ext fun w ↦ by simpa [hr₀] using (hr' w).symm) h.ne_zero
    · exact (mul_eq_left₀ h₀).1 hrr
  exact ⟨h₁, LinearMap.ext fun w ↦ by simpa [h₁] using hr' w⟩

/-! ### The Reeb vector -/

open Classical in
/-- The **Reeb vector** of a covector `a` for a bilinear form `B`: a vector `r` with `a r = 1` which
is `B`-orthogonal to the hyperplane `ker a`, that is `B r w = 0` whenever `a w = 0`. When `a` is
contact for `B` on a finite-dimensional space, there is exactly one such vector
(`Module.Dual.IsContact.eq_reebVector_iff`). If there is none, `a.reebVector B` is `0`. -/
noncomputable def reebVector (a : Module.Dual K V) (B : LinearMap.BilinForm K V) : V :=
  if h : ∃ r, a r = 1 ∧ ∀ w, a w = 0 → B r w = 0 then h.choose else 0

/-- The Reeb vector only depends on `B` through its values on `V × ker a`. -/
theorem reebVector_congr (h : ∀ v w, a w = 0 → B v w = B' v w) :
    a.reebVector B = a.reebVector B' := by
  have hp : (fun r ↦ a r = 1 ∧ ∀ w, a w = 0 → B r w = 0) =
      fun r ↦ a r = 1 ∧ ∀ w, a w = 0 → B' r w = 0 := by
    ext r
    exact and_congr_right fun _ ↦ forall_congr' fun w ↦ imp_congr_right fun hw ↦ by rw [h r w hw]
  unfold reebVector
  rw [hp]

/-- The Reeb vector does not change when `B` is multiplied by a nonzero scalar. -/
@[simp]
theorem reebVector_smul_bilinForm {c : K} (hc : c ≠ 0) :
    a.reebVector (c • B) = a.reebVector B := by
  have hp : (fun r ↦ a r = 1 ∧ ∀ w, a w = 0 → (c • B) r w = 0) =
      fun r ↦ a r = 1 ∧ ∀ w, a w = 0 → B r w = 0 := by
    ext r
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  unfold reebVector
  rw [hp]

/-- The zero covector has no Reeb vector, since it takes no vector to `1`, so its Reeb vector is
the junk value `0`. -/
@[simp]
theorem reebVector_zero : (0 : Module.Dual K V).reebVector B = 0 := by
  classical
  rw [reebVector, dite_eq_right_iff]
  rintro ⟨r, hr, -⟩
  simp at hr

/-- Two vectors on which a contact covector takes the value `1`, both `B`-orthogonal to its
kernel, are equal. -/
private theorem IsContact.eq_of_apply_eq_one (h : a.IsContact B) {r r' : V} (hr : a r = 1)
    (hrB : ∀ w, a w = 0 → B r w = 0) (hr' : a r' = 1) (hrB' : ∀ w, a w = 0 → B r' w = 0) :
    r = r' := by
  have hmem : r - r' ∈ LinearMap.ker a := by
    rw [LinearMap.mem_ker, map_sub, hr, hr', sub_self]
  have := h.nondegenerate_restrict.1 ⟨r - r', hmem⟩ fun w ↦ by
    simp [hrB w w.property, hrB' w w.property]
  exact sub_eq_zero.1 (congrArg Subtype.val this)

open Classical in
/-- If a vector takes the value `1` under `a` and is `B`-orthogonal to `ker a`, the Reeb vector is
such a vector. -/
theorem reebVector_spec_of_exists (hex : ∃ r, a r = 1 ∧ ∀ w, a w = 0 → B r w = 0) :
    a (a.reebVector B) = 1 ∧ ∀ w, a w = 0 → B (a.reebVector B) w = 0 := by
  rw [reebVector, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- **Recognizing the Reeb vector, in every dimension.** If `a` is contact for `B`, a vector `r`
with `a r = 1` which is `B`-orthogonal to `ker a` is the Reeb vector. In finite dimension such a
vector exists, and this is one direction of `Module.Dual.IsContact.eq_reebVector_iff`. -/
theorem IsContact.eq_reebVector (h : a.IsContact B) {r : V} (hr : a r = 1)
    (hrB : ∀ w, a w = 0 → B r w = 0) : r = a.reebVector B :=
  have hspec := reebVector_spec_of_exists ⟨r, hr, hrB⟩
  h.eq_of_apply_eq_one hr hrB hspec.1 hspec.2

open Classical in
/-- If no vector takes the value `1` under `a` while being `B`-orthogonal to `ker a`, the Reeb
vector is the junk value `0`. -/
theorem reebVector_eq_zero_of_not_exists
    (hex : ¬∃ r, a r = 1 ∧ ∀ w, a w = 0 → B r w = 0) : a.reebVector B = 0 := by
  rw [reebVector, dite_eq_right_iff]
  exact fun h ↦ (hex h).elim

/-- On `K × F`, the Reeb vector of the first projection for the pullback of a bilinear form `τ`
along the second projection is `(1, 0)`, as soon as `τ` is left-separating. -/
theorem reebVector_fst_compl₁₂_snd {F : Type*} [AddCommGroup F] [Module K F]
    {τ : LinearMap.BilinForm K F} (hτ : τ.SeparatingLeft) :
    reebVector (LinearMap.fst K K F) (τ.compl₁₂ (LinearMap.snd K K F) (LinearMap.snd K K F)) =
      (1, 0) := by
  obtain ⟨h1, h2⟩ := reebVector_spec_of_exists
    (a := LinearMap.fst K K F) (B := τ.compl₁₂ (LinearMap.snd K K F) (LinearMap.snd K K F))
    ⟨(1, 0), rfl, fun w _ ↦ by simp⟩
  refine Prod.ext h1 (hτ _ fun w ↦ ?_)
  simpa using h2 (0, w) rfl

/-- Rescaling a contact covector by a nonzero scalar `c` divides its Reeb vector by `c`. This holds
in every dimension: without a Reeb vector, both sides are the junk value `0`. -/
theorem IsContact.reebVector_smul (h : a.IsContact B) {c : K} (hc : c ≠ 0) :
    (c • a).reebVector B = c⁻¹ • a.reebVector B := by
  have hker : ∀ w, (c • a) w = 0 ↔ a w = 0 := fun w ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  by_cases hex : ∃ r, a r = 1 ∧ ∀ w, a w = 0 → B r w = 0
  · obtain ⟨h1, h2⟩ := reebVector_spec_of_exists hex
    have h1' : (c • a) (c⁻¹ • a.reebVector B) = 1 := by
      rw [LinearMap.smul_apply, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one,
        mul_inv_cancel₀ hc]
    have h2' : ∀ w, (c • a) w = 0 → B (c⁻¹ • a.reebVector B) w = 0 := fun w hw ↦ by
      rw [map_smul, LinearMap.smul_apply, h2 w ((hker w).1 hw), smul_zero]
    exact (((isContact_smul_iff hc).2 h).eq_reebVector h1' h2').symm
  · have hex' : ¬∃ r, (c • a) r = 1 ∧ ∀ w, (c • a) w = 0 → B r w = 0 := by
      rintro ⟨r, hr1, hr2⟩
      have har : a r = c⁻¹ := by
        rw [LinearMap.smul_apply, smul_eq_mul] at hr1
        exact eq_inv_of_mul_eq_one_right hr1
      exact hex ⟨c • r, by rw [map_smul, har, smul_eq_mul, mul_inv_cancel₀ hc],
        fun w hw ↦ by rw [map_smul, LinearMap.smul_apply, hr2 w ((hker w).2 hw), smul_zero]⟩
    rw [reebVector_eq_zero_of_not_exists hex', reebVector_eq_zero_of_not_exists hex, smul_zero]

/-- **Surjective linear maps carry Reeb vectors to Reeb vectors.** If `a'` is contact for `B'` and
`L` is surjective, then `L` sends the Reeb vector of the pullback `a' ∘ L` for `B' ∘ (L × L)` to the
Reeb vector of `a'` for `B'`. This holds in every dimension: without a Reeb vector, both sides are
the junk value `0`. The pullback need not be contact: then, if `a'` has a Reeb vector, several
vectors can satisfy the defining conditions of the pullback, but they all have the same image under
`L`. -/
theorem IsContact.apply_reebVector_comp_compl₁₂ {V' : Type*} [AddCommGroup V']
    [Module K V'] {a' : Module.Dual K V'} {B' : LinearMap.BilinForm K V'} (h : a'.IsContact B')
    {L : V →ₗ[K] V'} (hL : Function.Surjective L) :
    L (reebVector (a' ∘ₗ L) (B'.compl₁₂ L L)) = a'.reebVector B' := by
  by_cases hex : ∃ r, (a' ∘ₗ L) r = 1 ∧ ∀ w, (a' ∘ₗ L) w = 0 → B'.compl₁₂ L L r w = 0
  · obtain ⟨h1, h2⟩ := reebVector_spec_of_exists hex
    refine h.eq_reebVector h1 fun w hw ↦ ?_
    obtain ⟨u, rfl⟩ := hL w
    exact h2 u hw
  · rw [reebVector_eq_zero_of_not_exists hex, map_zero, reebVector_eq_zero_of_not_exists]
    rintro ⟨r, hr, hrB⟩
    obtain ⟨u, rfl⟩ := hL r
    exact hex ⟨u, hr, fun w hw ↦ hrB (L w) hw⟩

/-- **The Reeb vector is transported by linear equivalences.** If `a'` is contact for `B'`,
then the Reeb vector of the pullback `a' ∘ e` for `B' ∘ (e × e)` is `e⁻¹` of the Reeb vector of
`a'` for `B'`. -/
theorem IsContact.reebVector_comp_linearEquiv_compl₁₂ {V' : Type*} [AddCommGroup V']
    [Module K V'] {a' : Module.Dual K V'} {B' : LinearMap.BilinForm K V'} (h : a'.IsContact B')
    (e : V ≃ₗ[K] V') :
    reebVector (a' ∘ₗ (e : V →ₗ[K] V')) (B'.compl₁₂ (e : V →ₗ[K] V') e) =
      e.symm (a'.reebVector B') :=
  e.eq_symm_apply.2 (h.apply_reebVector_comp_compl₁₂ e.surjective)

variable [FiniteDimensional K V]

/-- A contact covector has a vector on which it takes the value `1` and which is `B`-orthogonal
to its kernel. -/
private theorem IsContact.exists_apply_eq_one (h : a.IsContact B) :
    ∃ r, a r = 1 ∧ ∀ w, a w = 0 → B r w = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! hv
    exact h.ne_zero (LinearMap.ext hv)
  set v₀ := (a v)⁻¹ • v
  have hv₀ : a v₀ = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  -- Represent `B v₀` on `ker a` by a vector `u` of `ker a`, using nondegeneracy there.
  set u := ((B.restrict (LinearMap.ker a)).toDual h.nondegenerate_restrict).symm
    ((B v₀).domRestrict (LinearMap.ker a))
  have hu : ∀ w : LinearMap.ker a, B u w = B v₀ w := fun w ↦
    LinearMap.BilinForm.apply_toDual_symm_apply (B := B.restrict (LinearMap.ker a)) _ w
  refine ⟨v₀ - u, ?_, fun w hw ↦ ?_⟩
  · rw [map_sub, hv₀, LinearMap.mem_ker.1 u.property, sub_zero]
  · rw [map_sub, LinearMap.sub_apply, ← hu ⟨w, hw⟩, sub_self]

/-- **Characterization of the Reeb vector.** For a contact covector `a`, the Reeb vector is the
unique vector `r` with `a r = 1` which is `B`-orthogonal to `ker a`. -/
theorem IsContact.eq_reebVector_iff (h : a.IsContact B) {r : V} :
    r = a.reebVector B ↔ a r = 1 ∧ ∀ w, a w = 0 → B r w = 0 :=
  ⟨fun hr ↦ hr ▸ reebVector_spec_of_exists h.exists_apply_eq_one,
    fun hr ↦ h.eq_reebVector hr.1 hr.2⟩

/-- A contact covector takes the value `1` on its Reeb vector. -/
@[simp]
theorem IsContact.apply_reebVector (h : a.IsContact B) : a (a.reebVector B) = 1 :=
  (h.eq_reebVector_iff.1 rfl).1

/-- Subtracting `a v` times the Reeb vector from `v` gives a vector of `ker a`: this is the
component of `v` in `ker a` for the splitting `V = ker a ⊕ K r`. -/
theorem IsContact.apply_sub_smul_reebVector (h : a.IsContact B) (v : V) :
    a (v - a v • a.reebVector B) = 0 := by
  rw [map_sub, map_smul, h.apply_reebVector, smul_eq_mul, mul_one, sub_self]

/-- The Reeb vector is `B`-orthogonal to the kernel of the contact covector. -/
theorem IsContact.apply_reebVector_of_apply_eq_zero (h : a.IsContact B) {w : V} (hw : a w = 0) :
    B (a.reebVector B) w = 0 :=
  (h.eq_reebVector_iff.1 rfl).2 w hw

/-- The Reeb vector of a contact covector is nonzero. -/
theorem IsContact.reebVector_ne_zero (h : a.IsContact B) : a.reebVector B ≠ 0 := fun h0 ↦ by
  simpa [h0] using h.apply_reebVector

/-- The Reeb vector of a contact covector does not lie in its kernel. -/
theorem IsContact.reebVector_notMem_ker (h : a.IsContact B) :
    a.reebVector B ∉ LinearMap.ker a := by
  simp [LinearMap.mem_ker, h.apply_reebVector]

/-- The kernel of a contact covector and the line spanned by its Reeb vector are complementary:
`V = ker a ⊕ K r`. -/
theorem IsContact.isCompl_ker_span_reebVector (h : a.IsContact B) :
    IsCompl (LinearMap.ker a) (K ∙ a.reebVector B) := by
  refine isCompl_ker_of_disjoint_of_ne_bot ?_ (by simpa using h.reebVector_ne_zero)
  rw [Submodule.disjoint_def]
  rintro v hv hvr
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hvr
  rw [LinearMap.mem_ker, map_smul, h.apply_reebVector, smul_eq_mul, mul_one] at hv
  rw [hv, zero_smul]

/-- **Rescaling law for the Reeb vector**, pointwise. Let `a` be contact for `B`, let `c` be a
scalar, and let `B'` be a bilinear form with `B' v w = c B v w - l w a v` for `w ∈ ker a`. This is
the situation of the contact form `f α`, where `c = f x`, `l = df_x` and `B' = d(f α)_x`. Then the
Reeb vector of `c a` for `B'` is `c⁻¹ r + y`, where `r` is the Reeb vector of `a` for `B` and `y` is
the unique vector of `ker a` with `B y w = l w / c ^ 2` for all `w ∈ ker a`. For `c = 0` both sides
say `y = 0`, by the junk values `0⁻¹ = 0`, `l w / 0 = 0` and the Reeb vector of the zero covector
being `0`. -/
theorem IsContact.reebVector_smul_eq_inv_smul_add_iff (h : a.IsContact B) {c : K}
    {l : Module.Dual K V} (hB' : ∀ v w, a w = 0 → B' v w = c * B v w - l w * a v) (y : V) :
    (c • a).reebVector B' = c⁻¹ • a.reebVector B + y ↔
      a y = 0 ∧ ∀ w, a w = 0 → B y w = l w / c ^ 2 := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, reebVector_zero, inv_zero, zero_smul, zero_add, eq_comm]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    refine ⟨fun hy ↦ ?_, fun ⟨hy, hB0⟩ ↦ ?_⟩
    · subst hy
      simp
    · have := h.nondegenerate_restrict.1 ⟨y, LinearMap.mem_ker.2 hy⟩ fun w ↦ by
        simpa using hB0 w w.property
      exact congrArg Subtype.val this
  have h' : (c • a).IsContact B' := by
    rw [isContact_smul_iff hc, isContact_congr (B' := c • B) fun v w hv hw ↦ by
      rw [hB' v w hw, hv, mul_zero, sub_zero, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul]]
    exact (isContact_smul_bilinForm_iff hc).2 h
  have hker : ∀ w, (c • a) w = 0 ↔ a w = 0 := fun w ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]
  have hval : (c • a) (c⁻¹ • a.reebVector B + y) = 1 + c * a y := by
    rw [LinearMap.smul_apply, map_add, map_smul, h.apply_reebVector, smul_eq_mul, smul_eq_mul,
      mul_add, mul_one, mul_inv_cancel₀ hc]
  rw [eq_comm, h'.eq_reebVector_iff, hval, add_eq_left, mul_eq_zero, or_iff_right hc]
  refine and_congr_right fun hy ↦ forall_congr' fun w ↦ ?_
  rw [hker]
  refine imp_congr_right fun hw ↦ ?_
  simp only [hB' _ w hw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hy,
    h.apply_reebVector, h.apply_reebVector_of_apply_eq_zero hw, smul_eq_mul, mul_zero, mul_one]
  have key : c⁻¹ * (0 - l w) + (c * B y w - 0) = (B y w * c ^ 2 - l w) / c := by
    field_simp
    ring
  rw [key, div_eq_zero_iff, or_iff_left hc, sub_eq_zero, eq_div_iff (pow_ne_zero 2 hc)]

section IsAlt

variable (hB : B.IsAlt)
include hB

/-- For an alternating `B`, the Reeb vector of a contact covector lies in the kernel of `B`:
`B r w = 0` for every `w`, not only for `w ∈ ker a`. -/
@[simp]
theorem IsContact.apply_reebVector_left (h : a.IsContact B) (w : V) :
    B (a.reebVector B) w = 0 := by
  have := h.apply_reebVector_of_apply_eq_zero (h.apply_sub_smul_reebVector w)
  rwa [map_sub, map_smul, hB, smul_zero, sub_zero] at this

/-- For an alternating `B`, every vector is `B`-orthogonal to the Reeb vector from the left. -/
@[simp]
theorem IsContact.apply_reebVector_right (h : a.IsContact B) (w : V) :
    B w (a.reebVector B) = 0 := by
  rw [← LinearMap.BilinForm.IsAlt.neg_eq hB, h.apply_reebVector_left hB, neg_zero]

/-- For an alternating `B`, a contact covector's form `B` only sees the components in `ker a`
along the Reeb vector: `B (v - a v • r) (w - a w • r) = B v w`. -/
theorem IsContact.apply_sub_smul_reebVector_apply (h : a.IsContact B) (v w : V) :
    B (v - a v • a.reebVector B) (w - a w • a.reebVector B) = B v w := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    h.apply_reebVector_left hB, h.apply_reebVector_right hB, smul_zero, sub_zero]

/-- For an alternating `B`, the Reeb vector of a contact covector lies in the kernel of `B`. -/
theorem IsContact.reebVector_mem_ker (h : a.IsContact B) : a.reebVector B ∈ LinearMap.ker B :=
  LinearMap.mem_ker.2 <| LinearMap.ext fun w ↦ by
    rw [h.apply_reebVector_left hB, LinearMap.zero_apply]

/-- For an alternating `B`, the Reeb vector of a contact covector is the unique vector `r` with
`a r = 1` and `B r = 0`. -/
theorem IsContact.eq_reebVector_iff_of_isAlt (h : a.IsContact B) {r : V} :
    r = a.reebVector B ↔ a r = 1 ∧ B r = 0 := by
  refine ⟨fun hr ↦ hr ▸ ⟨h.apply_reebVector, LinearMap.mem_ker.1 (h.reebVector_mem_ker hB)⟩,
    fun hr ↦ h.eq_reebVector_iff.2 ⟨hr.1, fun w _ ↦ by rw [hr.2, LinearMap.zero_apply]⟩⟩

/-- For an alternating `B`, the kernel of `B` is the line spanned by the Reeb vector of a contact
covector. -/
theorem IsContact.ker_eq_span_reebVector (h : a.IsContact B) :
    LinearMap.ker B = K ∙ a.reebVector B := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨a v, ?_⟩, ?_⟩
  · have := h.nondegenerate_restrict.1 ⟨_, LinearMap.mem_ker.2 (h.apply_sub_smul_reebVector v)⟩
      fun w ↦ by simp [hv, h.apply_reebVector_left hB]
    exact (sub_eq_zero.1 (congrArg Subtype.val this)).symm
  · rintro ⟨t, rfl⟩
    rw [map_smul, LinearMap.mem_ker.1 (h.reebVector_mem_ker hB), smul_zero]

end IsAlt

end Module.Dual
