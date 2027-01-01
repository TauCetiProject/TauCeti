/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# The inner product space of a positive definite sesquilinear form

Over `𝕜 = ℝ` or `ℂ`, a sesquilinear form `P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜` is **positive definite**
(`LinearMap.IsPosDef`) if it is hermitian (`LinearMap.IsSymm`) with `0 < re P(x, x)` for `x ≠ 0`.
The type synonym `LinearMap.PairingSpace P` of `W` is then an inner product space with inner
product `P` (`LinearMap.PairingSpace.inner_def`), through `LinearMap.IsSymm.innerProductCore`, and
a linear map preserving `P` is a linear isometry of it
(`LinearMap.PairingSpace.linearIsometry`).

For `Θ`, `Ξ`, `Ξ'` in `W`, the **line pairing** `P(Ξ, Θ) P(Θ, Ξ') / P(Θ, Θ)`
(`LinearMap.linePairing`) is the pairing of the orthogonal projections of `Ξ` and `Ξ'` to the line
of `Θ` (`LinearMap.PairingSpace.inner_starProjection`). This lets results on projections to a line
in inner product spaces apply to a pairing such as that of algebraic modular forms, which is a
sesquilinear form on a space without a chosen norm.

## Main definitions

* `LinearMap.IsPosDef`: hermitian positive definite sesquilinear forms.
* `LinearMap.PairingSpace`: the inner product space of a positive definite form.
* `LinearMap.PairingSpace.linearIsometry`: the linear isometry of a map preserving the form.
* `LinearMap.linePairing`: the pairing through the line of a vector.

## Main results

* `LinearMap.IsPosDef.comp_compl₂`, `LinearMap.IsPosDef.smul`: pullbacks along injective
  linear maps and positive multiples of positive definite forms are positive definite.
* `LinearMap.PairingSpace.inner_def`: the inner product is `P`.
* `LinearMap.PairingSpace.inner_starProjection`: the pairing of the projections to the line of `Θ`
  is the line pairing.
* `Matrix.PosDef.isPosDef_toLinearMap₂'Aux`: the sesquilinear form of a positive definite matrix is
  positive definite.
* `LinearMap.IsPosDef.isCompl_orthogonalBilin`: a finite-dimensional subspace is complemented by its
  orthogonal complement.
* `LinearMap.IsPosDef.mem_sup_orthogonalBilin`: a criterion for a vector to be the sum of a vector
  of a possibly infinite-dimensional subspace `U` and one orthogonal to `U`.

## Attribution

The formula `⟨pr Ξ, pr Ξ'⟩ = ⟨Ξ, φ⟩⟨φ, Ξ'⟩/‖φ‖²` is the step `h_norm` of the private lemma
`New.Data.norm_inv_ratio_le_four_factor` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), where the forms
carry an inner product; here it is stated for any positive definite hermitian form.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace LinearMap

variable {𝕜 W : Type*} [RCLike 𝕜] [AddCommMonoid W] [Module 𝕜 W]

/-- The pairing `P(Ξ, Θ) P(Θ, Ξ') / P(Θ, Θ)` of `Ξ` and `Ξ'` through the line of `Θ`. -/
def linePairing (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) (Θ Ξ Ξ' : W) : 𝕜 :=
  P Ξ Θ * P Θ Ξ' / P Θ Θ

theorem linePairing_def (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) (Θ Ξ Ξ' : W) :
    linePairing P Θ Ξ Ξ' = P Ξ Θ * P Θ Ξ' / P Θ Θ :=
  (rfl)

/-- A sesquilinear form is **positive definite** if it is hermitian and `0 < re P(v, v)` for
`v ≠ 0`, the hypotheses of `LinearMap.IsSymm.innerProductCore`. -/
class IsPosDef (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) : Prop where
  isSymm : P.IsSymm
  re_apply_self_pos (v : W) : v ≠ 0 → 0 < RCLike.re (P v v)

/-- A continuous hermitian (`hB`) form `B` with `0 < re (B x x)` for `x ≠ 0` (`hpos`) is positive
definite as a sesquilinear form. -/
theorem _root_.ContinuousLinearMap.isPosDef_toLinearMap₁₂ {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [Module 𝕜 X] (B : X →L⋆[𝕜] X →L[𝕜] 𝕜)
    (hB : ∀ x y, starRingEnd 𝕜 (B x y) = B y x) (hpos : ∀ x, x ≠ 0 → 0 < RCLike.re (B x x)) :
    B.toLinearMap₁₂.IsPosDef :=
  ⟨LinearMap.isSymm_def.2 hB, hpos⟩

/-- The inner product of an inner product space is positive definite as a sesquilinear form. -/
instance isPosDef_innerₛₗ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    (innerₛₗ 𝕜 (E := E)).IsPosDef :=
  ⟨⟨fun x y ↦ inner_conj_symm y x⟩, fun v hv ↦ by
    simpa using pow_pos (norm_pos_iff.2 hv) 2⟩

open scoped ComplexOrder Matrix in
/-- The sesquilinear form `(x, y) ↦ star x ⬝ᵥ M *ᵥ y` of a positive definite matrix `M` is positive
definite. -/
theorem _root_.Matrix.PosDef.isPosDef_toLinearMap₂'Aux {n : Type*} [Fintype n] {M : Matrix n n 𝕜}
    (hM : M.PosDef) :
    (Matrix.toLinearMap₂'Aux (starRingEnd 𝕜) (RingHom.id 𝕜) M).IsPosDef where
  isSymm := ⟨fun x y ↦ by
    rw [Matrix.toLinearMap₂'Aux_star_apply, Matrix.toLinearMap₂'Aux_star_apply, starRingEnd_apply,
      Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hM.isHermitian.eq,
      Matrix.dotProduct_mulVec]⟩
  re_apply_self_pos v hv := by
    rw [Matrix.toLinearMap₂'Aux_star_apply]
    exact hM.re_dotProduct_pos hv

open scoped ComplexOrder in
/-- The diagonal values of a positive definite form are positive off the origin, in the order on `𝕜`
for which the positive elements are the positive reals. -/
theorem IsPosDef.apply_self_pos {P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} [hP : P.IsPosDef] {v : W}
    (hv : v ≠ 0) : 0 < P v v :=
  RCLike.pos_iff.2 ⟨hP.re_apply_self_pos v hv, RCLike.conj_eq_iff_im.1 (hP.isSymm.eq v v)⟩

/-- A positive definite form does not vanish on the diagonal off the origin. -/
theorem IsPosDef.apply_self_ne_zero {P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} [P.IsPosDef] {v : W}
    (hv : v ≠ 0) : P v v ≠ 0 := by
  open scoped ComplexOrder in exact (IsPosDef.apply_self_pos hv).ne'

/-- A positive definite form on a nonzero space is nonzero. -/
theorem IsPosDef.ne_zero [Nontrivial W] (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) [P.IsPosDef] : P ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  exact fun h ↦ apply_self_ne_zero (P := P) hv (by simp [h])

/-- The pullback `(x, y) ↦ P (f x) (f y)` of a positive definite form along an injective linear map
is positive definite. -/
theorem IsPosDef.comp_compl₂ {X : Type*} [AddCommMonoid X] [Module 𝕜 X]
    (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) [hP : P.IsPosDef] {f : X →ₗ[𝕜] W} (hf : Function.Injective f) :
    ((P.comp f).compl₂ f).IsPosDef where
  isSymm := hP.isSymm.comp_compl₂ f
  re_apply_self_pos x hx := by
    simpa using hP.re_apply_self_pos (f x) ((map_ne_zero_iff f hf).2 hx)

open scoped ComplexOrder in
/-- A positive multiple of a positive definite form is positive definite. -/
theorem IsPosDef.smul (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) [hP : P.IsPosDef] {c : 𝕜} (hc : 0 < c) :
    (c • P).IsPosDef where
  isSymm := ⟨fun x y ↦ by
    simp [← hP.isSymm.eq x y, RCLike.conj_eq_iff_im.2 (RCLike.pos_iff.1 hc).2]⟩
  re_apply_self_pos x hx := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    exact (RCLike.pos_iff.1 (mul_pos hc (IsPosDef.apply_self_pos hx))).1

variable (P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜)

/-- The type synonym of `W` carrying the inner product `P`. -/
def PairingSpace (_P : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) : Type _ := W

namespace PairingSpace

instance : AddCommMonoid (PairingSpace P) := inferInstanceAs (AddCommMonoid W)

instance : Module 𝕜 (PairingSpace P) := inferInstanceAs (Module 𝕜 W)

instance : AddCommGroup (PairingSpace P) := Module.addCommMonoidToAddCommGroup 𝕜

/-- The identity from `W` to the pairing space, as a linear equivalence. -/
def equiv : W ≃ₗ[𝕜] PairingSpace P := LinearEquiv.refl 𝕜 W

variable [P.IsPosDef]

/-- The form `P` on the pairing space. -/
private def form : PairingSpace P →ₗ⋆[𝕜] PairingSpace P →ₗ[𝕜] 𝕜 := P

/-- The inner product space core of a positive definite form
(`LinearMap.IsSymm.innerProductCore`). -/
@[instance_reducible]
def core : InnerProductSpace.Core 𝕜 (PairingSpace P) :=
  IsSymm.innerProductCore (h := form P) (IsPosDef.isSymm (P := P))
    (IsPosDef.re_apply_self_pos (P := P))

instance : NormedAddCommGroup (PairingSpace P) :=
  @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ (core P)

instance : InnerProductSpace 𝕜 (PairingSpace P) := InnerProductSpace.ofCore (core P).toCore

/-- The inner product of the pairing space is `P`. -/
@[simp]
theorem inner_def (x y : W) : ⟪equiv P x, equiv P y⟫_𝕜 = P x y :=
  IsSymm.innerProductCore_inner (h := form P) _ _ x y

/-- The pairing of the projections to the line of `Θ` is the line pairing. -/
theorem inner_starProjection (Θ Ξ Ξ' : W) :
    ⟪(𝕜 ∙ equiv P Θ).starProjection (equiv P Ξ), (𝕜 ∙ equiv P Θ).starProjection (equiv P Ξ')⟫_𝕜 =
      linePairing P Θ Ξ Ξ' := by
  rw [linePairing_def, ← inner_def, ← inner_def, ← inner_def]
  by_cases h : equiv P Θ = 0
  · simp [h]
  rw [TauCeti.inner_mul_inner_eq_inner_self_mul_inner_starProjection,
    mul_div_cancel_left₀ _ (inner_self_ne_zero.2 h)]

/-- A linear map of `W` preserving `P` is a linear isometry of the pairing space. -/
def linearIsometry (f : W →ₗ[𝕜] W) (hf : ∀ x y, P (f x) (f y) = P x y) :
    PairingSpace P →ₗᵢ[𝕜] PairingSpace P :=
  ((equiv P).conj f).isometryOfInner fun x y ↦ by
    have h := hf ((equiv P).symm x) ((equiv P).symm y)
    rw [← inner_def, ← inner_def] at h
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply] using h

/-- The linear isometry of `f` acts as `f`. -/
@[simp]
theorem linearIsometry_apply (f : W →ₗ[𝕜] W) (hf : ∀ x y, P (f x) (f y) = P x y) (x : W) :
    linearIsometry P f hf (equiv P x) = equiv P (f x) := by
  rw [linearIsometry, LinearMap.coe_isometryOfInner, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]

end PairingSpace

namespace IsPosDef

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V] (P : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜) [P.IsPosDef]

/-- A subspace meets its orthogonal complement for a positive definite form trivially. -/
theorem disjoint_orthogonalBilin (U : Submodule 𝕜 V) :
    Disjoint U (U.orthogonalBilin P) := by
  refine Submodule.disjoint_def.2 fun x hx hx' ↦ by_contra fun h0 ↦ ?_
  have h := re_apply_self_pos (P := P) x h0
  rw [Submodule.mem_orthogonalBilin.1 hx' x hx, map_zero] at h
  exact h.false

/-- A finite-dimensional subspace is complemented by its orthogonal complement for a positive
definite form. -/
theorem isCompl_orthogonalBilin (X : Submodule 𝕜 V) [FiniteDimensional 𝕜 X] :
    IsCompl X (X.orthogonalBilin P) := by
  refine ⟨disjoint_orthogonalBilin P X, codisjoint_iff.2 (eq_top_iff.2 fun v _ ↦ ?_)⟩
  let e := PairingSpace.equiv P
  obtain ⟨y, hy, z, hz, h⟩ :=
    (X.map e.toLinearMap).exists_add_mem_mem_orthogonal (e v)
  obtain ⟨x, hx, rfl⟩ := hy
  refine Submodule.mem_sup.2 ⟨x, hx, e.symm z, Submodule.mem_orthogonalBilin.2 fun n hn ↦ ?_, ?_⟩
  · rw [← PairingSpace.inner_def, e.apply_symm_apply]
    exact (Submodule.mem_orthogonal _ _).1 hz _ (Submodule.mem_map_of_mem hn)
  · rw [← e.symm_apply_apply v, h, map_add]
    simp

variable {P}

/-- Let `F` be a finite-dimensional subspace containing `v`. Suppose that each vector of `U` lies in
a subspace `X ≤ U` such that every vector of `F` has an orthogonal projection to `X`, and this
projection lies in `F`. Then `v` is the sum of a vector of `U` and a vector orthogonal to `U`. Here
`U` may be infinite-dimensional and need not have a closed complement. -/
theorem mem_sup_orthogonalBilin {U F : Submodule 𝕜 V} [FiniteDimensional 𝕜 F]
    {v : V} (hv : v ∈ F)
    (h : ∀ u ∈ U, ∃ X ≤ U, u ∈ X ∧ ∀ f ∈ F, ∃ x ∈ X ⊓ F, f - x ∈ X.orthogonalBilin P) :
    v ∈ U ⊔ U.orthogonalBilin P := by
  obtain ⟨p, hp, w, hw, rfl⟩ := Submodule.mem_sup.1 <|
    (isCompl_orthogonalBilin P (U ⊓ F)).sup_eq_top ▸ Submodule.mem_top (x := v)
  have hwF : w ∈ F := (Submodule.add_mem_iff_right _ hp.2).1 hv
  refine Submodule.add_mem_sup hp.1 (Submodule.mem_orthogonalBilin.2 fun u hu ↦ ?_)
  obtain ⟨X, hXU, huX, hX⟩ := h u hu
  obtain ⟨x, hx, hwx⟩ := hX w hwF
  -- The projection `x` of `w` to `X` lies in `U ⊓ F`, so it is orthogonal to `w` and vanishes.
  have h0 : x = 0 := Submodule.disjoint_def.1 (disjoint_orthogonalBilin P (X ⊓ F)) x hx <|
    Submodule.mem_orthogonalBilin.2 fun n hn ↦ by
      rw [← sub_sub_cancel w x, map_sub,
        Submodule.mem_orthogonalBilin.1 hw n ⟨hXU hn.1, hn.2⟩,
        Submodule.mem_orthogonalBilin.1 hwx n hn.1, sub_zero]
  simpa [h0] using Submodule.mem_orthogonalBilin.1 hwx u huX

end IsPosDef

end LinearMap
