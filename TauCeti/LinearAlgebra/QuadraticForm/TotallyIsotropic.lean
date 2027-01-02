/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Totally isotropic submodules

A submodule `W` of `M` is *totally isotropic* for a quadratic map `Q` when `Q` vanishes on every
vector of `W`, that is, when the restriction of `Q` to `W` is zero.

## Main definitions

* `QuadraticMap.IsTotallyIsotropic`: a submodule on which a quadratic map vanishes.

## Main results

* `QuadraticMap.isTotallyIsotropic_iff_restrict_eq_zero`: total isotropy is the vanishing of the
  restricted form.
* `QuadraticMap.isTotallyIsotropic_comp_iff`, `QuadraticMap.Isometry.isTotallyIsotropic_map_iff`,
  and `QuadraticMap.IsTotallyIsotropic.map_isometryEquiv`: total isotropy under linear maps and
  quadratic isometries.
* `QuadraticMap.isTotallyIsotropic_smul_iff`,
  `QuadraticMap.Equivalent.exists_isTotallyIsotropic_finrank_eq_iff` and
  `QuadraticMap.Equivalent.exists_isTotallyIsotropic_finrank_eq_iff_of_smul`: total isotropy is
  preserved by scaling with a unit, and the ranks of totally isotropic submodules by isometry and
  by similarity.
* `QuadraticMap.maximal_isTotallyIsotropic_bot_iff`: the zero submodule is maximal totally
  isotropic exactly when the form is anisotropic.
* `QuadraticMap.isTotallyIsotropic_span_iff`: a span is totally isotropic exactly when the form
  vanishes on its generators and the polar form vanishes on pairs of them.
* `QuadraticMap.IsTotallyIsotropic.sup_span_singleton`: adding an isotropic vector orthogonal to a
  totally isotropic submodule keeps it totally isotropic.
* `QuadraticMap.IsTotallyIsotropic.eq_zero_of_polar_eq_zero`: for a form with trivial radical and
  `W ⊔ W' = ⊤` with `W'` totally isotropic, a vector of `W'` which is polar-orthogonal to `W`
  vanishes.
* `QuadraticMap.IsTotallyIsotropic.isCompl_of_codisjoint`: for a form with trivial radical, two
  totally isotropic subspaces spanning the space are complementary.
* `QuadraticMap.IsTotallyIsotropic.finrank_eq_of_codisjoint`: two totally isotropic subspaces
  spanning a quadratic space with trivial radical have the same `finrank` (the dimension when
  finite, and `0` for both otherwise).
* `QuadraticMap.IsTotallyIsotropic.le_orthogonal_polarBilin`,
  `QuadraticMap.IsTotallyIsotropic.two_mul_finrank_le_finrank`,
  `QuadraticMap.IsTotallyIsotropic.orthogonal_polarBilin_eq_self_iff`: a totally isotropic subspace
  lies in its polar orthogonal complement, has at most half the ambient dimension when `Q` has
  trivial radical, and then equals its polar orthogonal complement precisely at half the ambient
  dimension.
* `QuadraticMap.IsTotallyIsotropic.singular_induction`: when a quadratic form over a field
  vanishes on a plane, induction over the nonzero singular vectors along orthogonal linearly
  independent pairs.

The only nondegeneracy hypothesis these results need is `Q.radical = ⊥`. Both `Q.Nondegenerate`
and the nondegeneracy of `Q.polarBilin` imply it.

The Witt-index comparison for maximal totally isotropic subspaces (Lam I.4.4) is in
`TauCeti.LinearAlgebra.QuadraticForm.Witt.TotallyIsotropic`.
-/

public section

namespace QuadraticMap

section Semiring

variable {R M M' N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] {Q : QuadraticMap R M N}
  {W W' : Submodule R M}

/-- A submodule `W` is *totally isotropic* for a quadratic map `Q` when `Q` vanishes on every
vector of `W`. -/
def IsTotallyIsotropic (Q : QuadraticMap R M N) (W : Submodule R M) : Prop :=
  ∀ v ∈ W, Q v = 0

/-- Unfolds `QuadraticMap.IsTotallyIsotropic`. -/
theorem isTotallyIsotropic_iff : Q.IsTotallyIsotropic W ↔ ∀ v ∈ W, Q v = 0 := Iff.rfl

/-- A quadratic map vanishes on each vector of a totally isotropic submodule. -/
theorem IsTotallyIsotropic.apply_eq_zero (hW : Q.IsTotallyIsotropic W) {v : M} (hv : v ∈ W) :
    Q v = 0 :=
  hW v hv

/-- A submodule is totally isotropic exactly when the restriction of the form to it is zero. -/
theorem isTotallyIsotropic_iff_restrict_eq_zero : Q.IsTotallyIsotropic W ↔ Q.restrict W = 0 :=
  ⟨fun h ↦ QuadraticMap.ext fun v ↦ h v v.property, fun h v hv ↦ by
    simpa using congr($h ⟨v, hv⟩)⟩

/-- A submodule is totally isotropic for `Q.comp f` exactly when its image under `f` is totally
isotropic for `Q`. -/
theorem isTotallyIsotropic_comp_iff {f : M' →ₗ[R] M} {T : Submodule R M'} :
    (Q.comp f).IsTotallyIsotropic T ↔ Q.IsTotallyIsotropic (T.map f) := by
  simp only [isTotallyIsotropic_iff, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, comp_apply]

/-- Under a quadratic isometry, the image of a submodule is totally isotropic if and only if the
submodule is totally isotropic. -/
@[simp]
theorem Isometry.isTotallyIsotropic_map_iff {Q₁ : QuadraticMap R M' N}
    (f : Q₁ →qᵢ Q) {T : Submodule R M'} :
    Q.IsTotallyIsotropic (T.map f.toLinearMap) ↔ Q₁.IsTotallyIsotropic T := by
  have hcomp : Q.comp f.toLinearMap = Q₁ := QuadraticMap.ext f.map_app
  rw [← isTotallyIsotropic_comp_iff, hcomp]

/-- The image of a totally isotropic submodule under an isometric equivalence `e : Q ≃ Q'` is
totally isotropic for `Q'`. -/
theorem IsTotallyIsotropic.map_isometryEquiv {Q' : QuadraticMap R M' N}
    (hW : Q.IsTotallyIsotropic W) (e : Q.IsometryEquiv Q') :
    Q'.IsTotallyIsotropic (W.map e.toLinearEquiv.toLinearMap) :=
  e.toIsometry.isTotallyIsotropic_map_iff.mpr hW

/-- The preimage of a totally isotropic submodule under a linear map `f` is totally isotropic
for `Q.comp f`. -/
theorem IsTotallyIsotropic.comap (hW : Q.IsTotallyIsotropic W) (f : M' →ₗ[R] M) :
    (Q.comp f).IsTotallyIsotropic (W.comap f) :=
  fun _ hv ↦ hW _ hv

/-- A submodule of `U` is totally isotropic for the restriction of `Q` to `U` exactly when it is
totally isotropic for `Q` as a submodule of `M`. -/
theorem isTotallyIsotropic_restrict_iff {U : Submodule R M} {T : Submodule R U} :
    (Q.restrict U).IsTotallyIsotropic T ↔ Q.IsTotallyIsotropic (T.map U.subtype) :=
  isTotallyIsotropic_comp_iff (Q := Q) (f := U.subtype)

/-- The vectors of `U` lying in a totally isotropic submodule `W` form a totally isotropic
submodule for the restriction of `Q` to `U`. -/
theorem IsTotallyIsotropic.restrict (hW : Q.IsTotallyIsotropic W) (U : Submodule R M) :
    (Q.restrict U).IsTotallyIsotropic (W.comap U.subtype) :=
  hW.comap U.subtype

/-- The zero submodule is totally isotropic. -/
@[simp]
theorem isTotallyIsotropic_bot : Q.IsTotallyIsotropic ⊥ := fun v hv ↦ by
  rw [(Submodule.mem_bot R).mp hv, map_zero]

/-- Scaling a quadratic map by a unit does not change its totally isotropic submodules. -/
@[simp]
theorem isTotallyIsotropic_smul_iff {a : R} (ha : IsUnit a) :
    (a • Q).IsTotallyIsotropic W ↔ Q.IsTotallyIsotropic W := by
  simp only [isTotallyIsotropic_iff, smul_apply, ha.smul_eq_zero]

/-- A submodule of a totally isotropic submodule is totally isotropic. -/
theorem IsTotallyIsotropic.mono (hW : Q.IsTotallyIsotropic W) (h : W' ≤ W) :
    Q.IsTotallyIsotropic W' :=
  fun v hv ↦ hW v (h hv)

/-- A line is totally isotropic exactly when its spanning vector is isotropic. -/
@[simp]
theorem isTotallyIsotropic_span_singleton_iff {v : M} :
    Q.IsTotallyIsotropic (R ∙ v) ↔ Q v = 0 := by
  refine ⟨fun h ↦ h v (Submodule.mem_span_singleton_self v), fun h u hu ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [QuadraticMap.map_smul, h, smul_zero]

/-- The zero subspace is a maximal totally isotropic subspace exactly when the form is
anisotropic. -/
theorem maximal_isTotallyIsotropic_bot_iff :
    Maximal Q.IsTotallyIsotropic ⊥ ↔ Q.Anisotropic := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ⟨isTotallyIsotropic_bot, fun U hU _ v hv ↦ ?_⟩⟩
  · have hle := h.2 (isTotallyIsotropic_span_singleton_iff.mpr hv) bot_le
    rwa [le_bot_iff, Submodule.span_singleton_eq_bot] at hle
  · rw [Submodule.mem_bot]
    exact h v (hU v hv)

/-- Isometric quadratic maps have totally isotropic submodules of the same ranks. -/
theorem Equivalent.exists_isTotallyIsotropic_finrank_eq_iff {Q' : QuadraticMap R M' N}
    (h : Q.Equivalent Q') (k : ℕ) :
    (∃ W : Submodule R M, Q.IsTotallyIsotropic W ∧ Module.finrank R W = k) ↔
      ∃ W : Submodule R M', Q'.IsTotallyIsotropic W ∧ Module.finrank R W = k := by
  obtain ⟨e⟩ := h
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨W.map e.toLinearEquiv.toLinearMap, hW.map_isometryEquiv e,
      e.toLinearEquiv.finrank_map_eq W⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨W.map e.symm.toLinearEquiv.toLinearMap, hW.map_isometryEquiv e.symm,
      e.symm.toLinearEquiv.finrank_map_eq W⟩

/-- Similar quadratic maps have totally isotropic submodules of the same ranks: if `c • Q` is
isometric to `Q'` for a unit `c`, then `Q` and `Q'` have totally isotropic submodules of the same
ranks. -/
theorem Equivalent.exists_isTotallyIsotropic_finrank_eq_iff_of_smul {Q' : QuadraticMap R M' N}
    {c : Rˣ} (h : ((c : R) • Q).Equivalent Q') (k : ℕ) :
    (∃ W : Submodule R M, Q.IsTotallyIsotropic W ∧ Module.finrank R W = k) ↔
      ∃ W : Submodule R M', Q'.IsTotallyIsotropic W ∧ Module.finrank R W = k := by
  simpa only [isTotallyIsotropic_smul_iff c.isUnit] using
    h.exists_isTotallyIsotropic_finrank_eq_iff k

end Semiring

section Group

variable {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {Q : QuadraticMap R M N} {W : Submodule R M}

/-- The polar form vanishes on pairs of vectors of a totally isotropic submodule. -/
theorem IsTotallyIsotropic.polar_eq_zero (hW : Q.IsTotallyIsotropic W) {v w : M} (hv : v ∈ W)
    (hw : w ∈ W) : polar Q v w = 0 := by
  rw [polar, hW _ (W.add_mem hv hw), hW v hv, hW w hw, sub_zero, sub_zero]

/-- A totally isotropic submodule stays totally isotropic when an isotropic vector orthogonal to it
for the polar form is added. -/
theorem IsTotallyIsotropic.sup_span_singleton (hW : Q.IsTotallyIsotropic W) {x : M}
    (hx : ∀ w ∈ W, polar Q w x = 0) (hx0 : Q x = 0) : Q.IsTotallyIsotropic (W ⊔ R ∙ x) := by
  refine isTotallyIsotropic_iff.mpr fun v hv ↦ ?_
  obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  -- Over a semiring the polar form is not available as a bilinear map, but a companion is.
  obtain ⟨B, hB⟩ := Q.exists_companion
  have hBx : B w x = 0 := by simpa [polar, hB, hW.apply_eq_zero hw, hx0] using hx w hw
  rw [hB, hW.apply_eq_zero hw, QuadraticMap.map_smul, hx0, map_smul, hBx, smul_zero, smul_zero,
    add_zero, add_zero]

end Group

section Ring

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {Q : QuadraticMap R M N} {W W' : Submodule R M}

/-- **Total isotropy of a span.** The span of a set `s` is totally isotropic for `Q` exactly when
`Q` vanishes on `s` and the polar form of `Q` vanishes on pairs of vectors of `s`. -/
theorem isTotallyIsotropic_span_iff {s : Set M} :
    Q.IsTotallyIsotropic (Submodule.span R s) ↔
      (∀ v ∈ s, Q v = 0) ∧ ∀ v ∈ s, ∀ w ∈ s, polar Q v w = 0 := by
  refine ⟨fun h ↦ ⟨fun v hv ↦ h v (Submodule.subset_span hv), fun v hv w hw ↦
    h.polar_eq_zero (Submodule.subset_span hv) (Submodule.subset_span hw)⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  -- The polar form vanishes on `span R s × span R s`.
  have hspan : Submodule.span R s ≤ (Submodule.span R s).orthogonalBilin (polarBilin Q) :=
    Submodule.span_le.mpr fun y hy ↦ Submodule.mem_orthogonalBilin_span.mpr fun x hx ↦ h₁ x hx y hy
  intro x hx
  induction hx using Submodule.span_induction with
  | mem v hv => exact h₀ v hv
  | zero => exact map_zero Q
  | add x y hx hy hQx hQy =>
    have h : polar Q x y = 0 := hspan hy x hx
    rwa [polar, hQx, hQy, sub_zero, sub_zero] at h
  | smul a x _ hQx => rw [QuadraticMap.map_smul, hQx, smul_zero]

/-- For `Q` with trivial radical, if `W ⊔ W' = ⊤` with `W'` totally isotropic, a vector of `W'`
which is polar-orthogonal to `W` vanishes: it is then polar-orthogonal to all of `M = W + W'`,
hence lies in the radical. -/
theorem IsTotallyIsotropic.eq_zero_of_polar_eq_zero (hW' : Q.IsTotallyIsotropic W')
    (hQ : Q.radical = ⊥) (hWW' : Codisjoint W W') {y : M} (hy : y ∈ W')
    (hyW : ∀ x ∈ W, polar Q x y = 0) : y = 0 := by
  have hpolar (z : M) : polar Q y z = 0 := by
    obtain ⟨x, hx, z', hz', rfl⟩ := Submodule.mem_sup.mp (hWW'.eq_top ▸
      Submodule.mem_top : z ∈ W ⊔ W')
    rw [polar_add_right, hW'.polar_eq_zero hy hz', polar_comm, hyW x hx, add_zero]
  have hrad : y ∈ Q.radical := ⟨hW'.apply_eq_zero hy, LinearMap.ext hpolar⟩
  simpa [hQ] using hrad

/-- Two totally isotropic subspaces spanning a space on which `Q` has trivial radical are
complementary. -/
theorem IsTotallyIsotropic.isCompl_of_codisjoint (hW : Q.IsTotallyIsotropic W)
    (hW' : Q.IsTotallyIsotropic W') (hQ : Q.radical = ⊥) (hWW' : Codisjoint W W') :
    IsCompl W W' :=
  ⟨Submodule.disjoint_def.2 fun _ hxW hxW' ↦
    hW'.eq_zero_of_polar_eq_zero hQ hWW' hxW' fun _ ha ↦ hW.polar_eq_zero ha hxW, hWW'⟩

/-- For `Q` with trivial radical and `W ⊔ W' = ⊤` with `W'` totally isotropic, the polar pairing
of `W'` with `W` is injective in the `W'` variable. -/
theorem IsTotallyIsotropic.polarBilin_compl₁₂_flip_injective (hW' : Q.IsTotallyIsotropic W')
    (hQ : Q.radical = ⊥) (hWW' : Codisjoint W W') :
    Function.Injective ((polarBilin Q).compl₁₂ W.subtype W'.subtype).flip := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => Subtype.ext ?_
  refine hW'.eq_zero_of_polar_eq_zero hQ hWW' y.property fun x hx => ?_
  simpa using LinearMap.congr_fun hy ⟨x, hx⟩

/-- A submodule on which `Q` vanishes is polar-orthogonal to itself. -/
theorem IsTotallyIsotropic.le_orthogonal_polarBilin {Q : QuadraticForm R M}
    (hW : Q.IsTotallyIsotropic W) :
    W ≤ LinearMap.BilinForm.orthogonal Q.polarBilin W :=
  fun _ hx _ hy ↦ hW.polar_eq_zero hy hx

end Ring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {W W' : Submodule K V}

/-- If `W` is finite-dimensional and `W ⊔ W' = ⊤` with `W'` totally isotropic for `Q` with trivial
radical, then `W'` is finite-dimensional: the polar pairing embeds `W'` into the dual of `W`. -/
theorem IsTotallyIsotropic.finiteDimensional_of_codisjoint (hW' : Q.IsTotallyIsotropic W')
    (hQ : Q.radical = ⊥) (hWW' : Codisjoint W W') [FiniteDimensional K W] :
    FiniteDimensional K W' :=
  Module.Finite.of_injective _ (hW'.polarBilin_compl₁₂_flip_injective hQ hWW')

/-- If `W` is finite-dimensional and `W ⊔ W' = ⊤` with `W'` totally isotropic for `Q` with trivial
radical, then `W'` has dimension at most that of `W`: the polar pairing embeds `W'` into the dual
of `W`. -/
theorem IsTotallyIsotropic.finrank_le_of_codisjoint (hW' : Q.IsTotallyIsotropic W')
    (hQ : Q.radical = ⊥) (hWW' : Codisjoint W W') [FiniteDimensional K W] :
    Module.finrank K W' ≤ Module.finrank K W := by
  simpa [Subspace.dual_finrank_eq] using
    LinearMap.finrank_le_finrank_of_injective (hW'.polarBilin_compl₁₂_flip_injective hQ hWW')

/-- Two totally isotropic subspaces spanning a quadratic space with trivial radical have the same
`Module.finrank`: the polar pairing embeds each into the dual of the other.  This is the equality
of their dimensions when they are finite-dimensional, and otherwise both `finrank`s are `0`. -/
theorem IsTotallyIsotropic.finrank_eq_of_codisjoint (hW : Q.IsTotallyIsotropic W)
    (hW' : Q.IsTotallyIsotropic W') (hQ : Q.radical = ⊥) (hWW' : Codisjoint W W') :
    Module.finrank K W' = Module.finrank K W := by
  by_cases hfW : FiniteDimensional K W
  · have := hW'.finiteDimensional_of_codisjoint hQ hWW'
    exact le_antisymm (hW'.finrank_le_of_codisjoint hQ hWW')
      (hW.finrank_le_of_codisjoint hQ hWW'.symm)
  · by_cases hfW' : FiniteDimensional K W'
    · exact absurd (hW.finiteDimensional_of_codisjoint hQ hWW'.symm) hfW
    · rw [Module.finrank_of_not_finite hfW, Module.finrank_of_not_finite hfW']

/-- For `Q` with trivial radical, a `Q`-totally-isotropic subspace `W` meets the kernel of the
polar form trivially (a vector there lies in the radical), so `W` and its polar orthogonal
complement have complementary dimensions. -/
private theorem IsTotallyIsotropic.finrank_add_finrank_orthogonal_polarBilin
    [FiniteDimensional K V] (hW : Q.IsTotallyIsotropic W) (hQ : Q.radical = ⊥) :
    Module.finrank K W + Module.finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin W) =
      Module.finrank K V := by
  have hker : W ⊓ LinearMap.ker Q.polarBilin = ⊥ :=
    eq_bot_iff.mpr fun v hv ↦ hQ ▸ ⟨hW v hv.1, hv.2⟩
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Q.polarBilin) W
  rwa [hker, finrank_bot, add_zero] at h

/-- In a finite-dimensional quadratic space with trivial radical, a `Q`-totally-isotropic subspace
has at most half the ambient dimension. -/
theorem IsTotallyIsotropic.two_mul_finrank_le_finrank [FiniteDimensional K V]
    (hW : Q.IsTotallyIsotropic W) (hQ : Q.radical = ⊥) :
    2 * Module.finrank K W ≤ Module.finrank K V := by
  have hdim := hW.finrank_add_finrank_orthogonal_polarBilin hQ
  have hmono := Submodule.finrank_mono hW.le_orthogonal_polarBilin
  omega

/-- In a finite-dimensional quadratic space with trivial radical, a `Q`-totally-isotropic subspace
equals its own polar orthogonal complement if and only if its dimension is half the ambient
dimension. -/
theorem IsTotallyIsotropic.orthogonal_polarBilin_eq_self_iff [FiniteDimensional K V]
    (hW : Q.IsTotallyIsotropic W) (hQ : Q.radical = ⊥) :
    LinearMap.BilinForm.orthogonal Q.polarBilin W = W ↔
      2 * Module.finrank K W = Module.finrank K V := by
  have hdim := hW.finrank_add_finrank_orthogonal_polarBilin hQ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hdim
    omega
  · exact (Submodule.eq_of_le_of_finrank_eq hW.le_orthogonal_polarBilin (by omega)).symm

/-- **Induction along orthogonal singular vectors.** Let `Q` vanish on a plane `⟨e, e'⟩`. A
property of vectors that holds for `e`, and that passes from a singular vector to every singular
vector orthogonal to it and linearly independent of it, holds for all nonzero singular vectors.

In other words, joining orthogonal linearly independent singular vectors makes the nonzero
singular vectors into a connected graph. A nonzero singular `u` orthogonal to `e` is joined to
`e` directly or, if it is a multiple of `e`, through `e'`; if `polar Q e u ≠ 0`, the vector
`e' - (polar Q e' u / polar Q e u) • e` of the plane is orthogonal to both `e` and `u`. -/
theorem IsTotallyIsotropic.singular_induction (hW : Q.IsTotallyIsotropic W)
    {e e' : V} (he : e ∈ W) (he' : e' ∈ W) (hee' : LinearIndependent K ![e, e']) {P : V → Prop}
    (base : P e)
    (step : ∀ {x y : V}, Q x = 0 → Q y = 0 → polar Q x y = 0 → LinearIndependent K ![x, y] →
      P x → P y)
    {u : V} (hu : Q u = 0) (hu₀ : u ≠ 0) : P u := by
  have hQe := hW.apply_eq_zero he
  have he₀ : e ≠ 0 := hee'.ne_zero 0
  by_cases heu : polar Q e u = 0
  · by_cases hli : LinearIndependent K ![e, u]
    · exact step hQe hu heu hli base
    -- Here `u = c • e` with `c ≠ 0`; pass through `e'`.
    obtain ⟨c, rfl⟩ : ∃ c : K, c • e = u := by
      simpa [LinearIndependent.pair_iff' he₀] using hli
    have hc : c ≠ 0 := by rintro rfl; simp at hu₀
    refine step (hW.apply_eq_zero he') hu
      (by rw [polar_smul_right, hW.polar_eq_zero he' he, smul_zero]) ?_
      (step hQe (hW.apply_eq_zero he') (hW.polar_eq_zero he he') hee' base)
    rw [← LinearIndependent.pair_symm_iff]
    simpa using (LinearIndependent.pair_smul_smul_iff (x := e) (y := e')
      (isUnit_iff_ne_zero.mpr hc) isUnit_one).mpr hee'
  -- Here `polar Q e u ≠ 0`; the vector `x = e' - (polar Q e' u / polar Q e u) • e` of the plane
  -- is orthogonal to both `e` and `u`, and serves as a stepping stone.
  set x := -(polar Q e' u / polar Q e u) • e + e' with hx
  have hxW : x ∈ W := W.add_mem (W.smul_mem _ he) he'
  have hex : LinearIndependent K ![e, x] := by
    rw [hx, LinearIndependent.pair_add_smul_right_iff]
    exact hee'
  have hxu : polar Q x u = 0 := by
    simp [hx, polar_add_left, polar_smul_left, div_mul_cancel₀ _ heu]
  refine step (hW.apply_eq_zero hxW) hu hxu
    ((LinearIndependent.pair_iff' (x := x) (hex.ne_zero 1)).mpr fun c hcu => ?_)
    (step hQe (hW.apply_eq_zero hxW) (hW.polar_eq_zero he hxW) hex base)
  -- A multiple of `x` is orthogonal to `e`, whereas `u` is not.
  exact heu (by rw [← hcu, polar_smul_right, hW.polar_eq_zero he hxW, smul_zero])

end Field

end QuadraticMap
