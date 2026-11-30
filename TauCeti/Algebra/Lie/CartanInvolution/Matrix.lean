/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
public import TauCeti.Algebra.Lie.Matrix.NegConjTranspose
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Spectral
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Analysis.InnerProductSpace.Spectral.Relative
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SkewAdjoint
import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Cartan involutions of matrix Lie algebras

Let `𝕜` be `ℝ` or `ℂ` and let `𝔤₀` be a real Lie subalgebra of `𝔤𝔩_n(𝕜)` closed under conjugate
transpose. Then `θ X = -Xᴴ` is an involutive automorphism of `𝔤₀`: it is a **reductive Cartan
involution** unconditionally (`LieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose`),
and a (semisimple) Cartan involution exactly when the centre of `𝔤₀` is trivial; in particular
when `𝔤₀` is semisimple (Knapp, Prop. 6.28).

The proof uses the real inner product `⟪X, Y⟫ = Re tr(X Yᴴ)` on matrices (`TauCeti.reTraceForm`):
for `X ∈ 𝔤₀` the adjoint of `ad X` for this inner product is `ad Xᴴ`, so the orthogonal complement
of any ideal `I` of `𝔤₀` is again an ideal complementing `I`, every abelian ideal lies in the
centre, and the orthogonal ideal to the centre has trivial radical and coincides with `[𝔤₀, 𝔤₀]`.
Likewise `-B(X, θ Y) = tr(ad X ∘ ad Yᴴ)` and `-B(X, θ X) = tr(ad X ∘ (ad X)*)`, which is
nonnegative and vanishes only when `ad X = 0`, that is, when `X` is central.

On each simple ideal `I` of a semisimple such `𝔤₀`, the inner product `B_θ(X, Y) = -B(X, θ Y)` is a
positive multiple of `Re tr(X Yᴴ)`. Both forms are positive definite, and `ad Z` has adjoint `ad Zᴴ`
for both, so the endomorphism `A` with `B_θ(A X, Y) = Re tr(X Yᴴ)` is self-adjoint and commutes with
every `ad Z`. Its eigenspaces are then ideals, and since `A` preserves `I = ⁅I, 𝔤₀⁆`, the ideal `I`
lies in one of them.

The applications to `𝔰𝔬(p, q)`, `𝔰𝔲(p, q)` and `𝔰𝔭(2n, ℝ)` are in
`TauCeti.Algebra.Lie.Orthogonal.Cartan`, `TauCeti.Algebra.Lie.IndefiniteUnitary.Cartan` and
`TauCeti.Algebra.Lie.Symplectic.Cartan`.

## Main results

* `TauCeti.reTraceForm_lie_apply`: `⟪[X, Y], Z⟫ = ⟪Y, [Xᴴ, Z]⟫`.
* `LieSubalgebra.reTraceForm`: the restriction of `⟪X, Y⟫` to a real Lie subalgebra, a
  positive-definite symmetric form (`LieSubalgebra.posDef_reTraceForm`) for which `ad X` has
  adjoint `ad Xᴴ` (`LieSubalgebra.isAdjointPair_reTraceForm_ad`).
* `LieSubalgebra.mem_fixedSubalgebra_restrictNegConjTranspose_iff`,
  `LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff`: for `θ X = -Xᴴ`, `𝔨` is the
  skew-Hermitian and `𝔭` the Hermitian elements of `𝔤₀`.
* `LieSubalgebra.killingForm_restrictNegConjTranspose`: `B(X, θ Y) = -tr(ad X ∘ ad Yᴴ)`.
* `LieSubalgebra.isCartanInvolution_restrictNegConjTranspose_iff`: `X ↦ -Xᴴ` is a Cartan
  involution of a real Lie subalgebra closed under conjugate transpose exactly when its centre is
  trivial.
* `LieSubalgebra.isCartanInvolution_restrictNegConjTranspose`: it is a Cartan involution of a real
  Lie subalgebra with trivial radical (for instance a semisimple one) closed under conjugate
  transpose.
* `LieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose`: `X ↦ -Xᴴ` is a reductive
  Cartan involution of any real Lie subalgebra of `𝔤𝔩_n(𝕜)` closed under conjugate transpose,
  making `L` reductive (`LieSubalgebra.hasCentralRadical_of_conjTranspose_mem`), with orthogonal
  decomposition `L = Z(L) ⊕ [L, L]`
  (`LieSubalgebra.isCompl_center_derivedSeries_of_conjTranspose_mem`,
  `LieSubalgebra.reTraceForm_center_derivedSeries_eq_zero`), semisimple derived ideal
  (`LieSubalgebra.isSemisimple_derivedSeries_of_conjTranspose_mem`), and diagonalizable `ad X`
  for Hermitian `X ∈ L` (`LieSubalgebra.iSup_eigenspace_ad_eq_top_of_isSelfAdjoint`).
* `LieSubalgebra.exists_twistedKillingForm_eq_mul_reTraceForm`: on a minimal nonzero ideal of
  such a Lie subalgebra, `B_θ(X, Y) = c Re tr(X Yᴴ)` for some `c > 0`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §2, Proposition 6.28,
  and Chapter VII, §2.
-/

public section

open LieAlgebra Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The adjoint of `ad X` for `Re tr(X Yᴴ)` is `ad Xᴴ`: `⟪[X, Y], Z⟫ = ⟪Y, [Xᴴ, Z]⟫`. -/
theorem reTraceForm_lie_apply (X Y Z : Matrix n n 𝕜) :
    reTraceForm 𝕜 n n ⁅X, Y⁆ Z = reTraceForm 𝕜 n n Y ⁅Xᴴ, Z⁆ := by
  simp only [reTraceForm_eq_frobenius_real_inner, frobenius_real_inner_eq_re_inner (𝕜 := 𝕜),
    frobenius_inner_lie_left]

end TauCeti

namespace LieSubalgebra

open TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  (L : LieSubalgebra ℝ (Matrix n n 𝕜)) (hL : ∀ X ∈ L, Xᴴ ∈ L)

/-- The real inner product `⟪X, Y⟫ = Re tr(X Yᴴ)` (`TauCeti.reTraceForm`) restricted to a real
Lie subalgebra `L` of `𝔤𝔩_n(𝕜)`. -/
noncomputable def reTraceForm : LinearMap.BilinForm ℝ L :=
  (TauCeti.reTraceForm 𝕜 n n).compl₁₂ L.incl.toLinearMap L.incl.toLinearMap

@[simp]
theorem reTraceForm_apply (x y : L) :
    L.reTraceForm x y = TauCeti.reTraceForm 𝕜 n n (x : Matrix n n 𝕜) y := by
  simp [reTraceForm]

/-- `Re tr(X Yᴴ)` is symmetric on a real Lie subalgebra of `𝔤𝔩_n(𝕜)`. -/
theorem isSymm_reTraceForm : L.reTraceForm.IsSymm :=
  (TauCeti.isSymm_reTraceForm 𝕜 n n).compl₁₂ L.incl.toLinearMap

/-- `Re tr(X Yᴴ)` is positive definite on a real Lie subalgebra of `𝔤𝔩_n(𝕜)`. -/
theorem posDef_reTraceForm : L.reTraceForm.toQuadraticMap.PosDef :=
  LinearMap.BilinForm.posDef_toQuadraticMap_compl₁₂ _ (TauCeti.posDef_reTraceForm 𝕜 n n)
    L.incl.toLinearMap Subtype.val_injective

/-- For `x` in `L` with `xᴴ` in `L`, the adjoint of `ad x` for `Re tr(X Yᴴ)` on `L` is `ad xᴴ`. -/
theorem isAdjointPair_reTraceForm_ad (x : L) (hx : (x : Matrix n n 𝕜)ᴴ ∈ L) :
    LinearMap.IsAdjointPair L.reTraceForm L.reTraceForm (ad ℝ L x) (ad ℝ L ⟨_, hx⟩) :=
  fun y z ↦ by
    simp only [ad_apply, reTraceForm_apply, LieSubalgebra.coe_bracket]
    exact reTraceForm_lie_apply _ _ _

/-- The fixed subalgebra `𝔨` of `θ X = -Xᴴ` consists of the skew-Hermitian elements. -/
theorem mem_fixedSubalgebra_restrictNegConjTranspose_iff {X : L} :
    X ∈ (L.restrictNegConjTranspose hL).toLieHom.fixedSubalgebra ↔
      (X : Matrix n n 𝕜)ᴴ = -(X : Matrix n n 𝕜) := by
  simp [LieHom.mem_fixedSubalgebra, Subtype.ext_iff, neg_eq_iff_eq_neg]

/-- The `-1`-eigenspace `𝔭` of `θ X = -Xᴴ` consists of the Hermitian elements. -/
theorem mem_cartanP_restrictNegConjTranspose_iff {X : L} :
    X ∈ (L.restrictNegConjTranspose hL).cartanP ↔ (X : Matrix n n 𝕜)ᴴ = (X : Matrix n n 𝕜) := by
  simp [LieEquiv.mem_cartanP, Subtype.ext_iff]

/-- The Killing form twisted by `θ X = -Xᴴ` is minus the trace pairing of `ad X` and `ad Yᴴ`:
`B(X, θ Y) = -tr(ad X ∘ ad Yᴴ)`. -/
theorem killingForm_restrictNegConjTranspose (x y : L) :
    killingForm ℝ L x (L.restrictNegConjTranspose hL y) =
      -LinearMap.trace ℝ L (ad ℝ L x * ad ℝ L ⟨(y : Matrix n n 𝕜)ᴴ, hL _ y.property⟩) := by
  have hθ : L.restrictNegConjTranspose hL y = -⟨(y : Matrix n n 𝕜)ᴴ, hL _ y.property⟩ :=
    Subtype.ext (by simp)
  rw [hθ, map_neg, killingForm_apply_apply, ← Module.End.mul_eq_comp]

/-- For a real Lie subalgebra `L` closed under conjugate transpose, `B(X, -Xᴴ) < 0` for every
noncentral `X` in `L`. -/
private theorem killingForm_restrictNegConjTranspose_neg (x : L) (hx : x ∉ center ℝ L) :
    killingForm ℝ L x (L.restrictNegConjTranspose hL x) < 0 := by
  have hne : ad ℝ L x ≠ 0 := fun h ↦ hx (TauCeti.LieAlgebra.ad_eq_zero_iff.mp h)
  rw [killingForm_restrictNegConjTranspose, neg_lt_zero]
  have hadj := L.isAdjointPair_reTraceForm_ad x (hL _ x.property)
  exact (LinearMap.BilinForm.trace_mul_nonneg_of_isAdjointPair _ L.isSymm_reTraceForm
    L.posDef_reTraceForm hadj).lt_of_ne'
    ((LinearMap.BilinForm.trace_mul_eq_zero_iff_of_isAdjointPair _ L.isSymm_reTraceForm
      L.posDef_reTraceForm hadj).not.mpr hne)

/-- **Knapp, Prop. 6.28.** For a real Lie subalgebra `L` of `𝔤𝔩_n(𝕜)` closed under conjugate
transpose, `X ↦ -Xᴴ` is a Cartan involution of `L` exactly when the centre of `L` is trivial. -/
theorem isCartanInvolution_restrictNegConjTranspose_iff :
    (L.restrictNegConjTranspose hL).IsCartanInvolution ↔ center ℝ L = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ LieEquiv.isCartanInvolution_iff.mpr
    ⟨L.restrictNegConjTranspose_involutive hL, fun x hx ↦
      killingForm_restrictNegConjTranspose_neg L hL x (by rwa [h, LieSubmodule.mem_bot])⟩⟩
  have := h.isSemisimple
  exact center_eq_bot ℝ L

/-- **Knapp, Prop. 6.28.** For a real Lie subalgebra `L` of `𝔤𝔩_n(𝕜)` with trivial radical (for
instance a semisimple one) closed under conjugate transpose, `X ↦ -Xᴴ` is a Cartan involution. -/
theorem isCartanInvolution_restrictNegConjTranspose [HasTrivialRadical ℝ L] :
    (L.restrictNegConjTranspose hL).IsCartanInvolution :=
  (L.isCartanInvolution_restrictNegConjTranspose_iff hL).mpr (center_eq_bot ℝ L)

end LieSubalgebra

/-! ### The twisted Killing form on a simple ideal -/

namespace LieSubalgebra

open TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  (L : LieSubalgebra ℝ (Matrix n n 𝕜)) (hL : ∀ X ∈ L, Xᴴ ∈ L)

variable [HasTrivialRadical ℝ L]

/-- The endomorphism `A` of `L` with `B_θ(A x, y) = Re tr(x yᴴ)`. -/
private noncomputable def traceFormRatio : Module.End ℝ L :=
  L.reTraceForm.symmCompOfNondegenerate
    (L.restrictNegConjTranspose hL).twistedKillingForm
    (L.isCartanInvolution_restrictNegConjTranspose hL).nondegenerate_twistedKillingForm

private theorem twistedKillingForm_traceFormRatio (x y : L) :
    (L.restrictNegConjTranspose hL).twistedKillingForm (traceFormRatio L hL x) y =
      TauCeti.reTraceForm 𝕜 n n x y := by
  rw [traceFormRatio, LinearMap.BilinForm.comp_symmCompOfNondegenerate_apply,
    reTraceForm_apply]

/-- `A` commutes with every `ad z`. -/
private theorem traceFormRatio_lie (z x : L) :
    traceFormRatio L hL ⁅z, x⁆ = ⁅z, traceFormRatio L hL x⁆ := by
  refine sub_eq_zero.1
    ((L.isCartanInvolution_restrictNegConjTranspose hL).nondegenerate_twistedKillingForm.1 _
      fun y ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, twistedKillingForm_traceFormRatio,
    (L.restrictNegConjTranspose hL).twistedKillingForm_lie_apply
      (L.restrictNegConjTranspose_involutive hL),
    LieSubalgebra.coe_bracket, reTraceForm_lie_apply, NegMemClass.coe_neg,
    coe_restrictNegConjTranspose_apply, neg_neg, sub_self]

/-- `A` is self-adjoint for `B_θ`. -/
private theorem isSelfAdjoint_traceFormRatio :
    (L.restrictNegConjTranspose hL).twistedKillingForm.IsSelfAdjoint (traceFormRatio L hL) :=
  fun x y ↦ by
    rw [twistedKillingForm_traceFormRatio,
      (L.isCartanInvolution_restrictNegConjTranspose hL).isSymm_twistedKillingForm.eq x,
      twistedKillingForm_traceFormRatio,
      (TauCeti.isSymm_reTraceForm 𝕜 n n).eq]

/-- `A` as a morphism of Lie modules, since it commutes with every `ad z`. -/
private noncomputable def traceFormRatioHom : L →ₗ⁅ℝ,L⁆ L :=
  { traceFormRatio L hL with map_lie' := traceFormRatio_lie L hL _ _ }

private theorem traceFormRatioHom_apply (x : L) :
    traceFormRatioHom L hL x = traceFormRatio L hL x :=
  rfl

/-- **`B_θ` is a positive multiple of `Re tr(X Yᴴ)` on each simple ideal.** For a real Lie
subalgebra `L` of `𝔤𝔩_n(𝕜)` with trivial radical, closed under conjugate transpose, and a minimal
nonzero ideal `I` of `L`, there is `c > 0` with
`B_θ(X, Y) = c Re tr(X Yᴴ)` for `X ∈ I` and every `Y`, where `θ X = -Xᴴ`. -/
theorem exists_twistedKillingForm_eq_mul_reTraceForm {I : LieIdeal ℝ L} (hI : IsAtom I) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ I, ∀ y : L,
      (L.restrictNegConjTranspose hL).twistedKillingForm x y =
        c * TauCeti.reTraceForm 𝕜 n n x y := by
  have hθ := L.isCartanInvolution_restrictNegConjTranspose hL
  set A := traceFormRatio L hL
  -- `⁅L, I⁆ = I`, since `L` has trivial centre; so `A I ⊆ I`, as `A ⁅x, y⁆ = ⁅x, A y⁆`.
  have hA (x : L) (hx : x ∈ I) : A x ∈ I :=
    map_le_of_top_lie_eq (top_lie_eq_self_of_isAtom (center_eq_bot ℝ L) hI)
      (traceFormRatioHom L hL) (LieSubmodule.mem_map_of_mem hx)
  -- `A` is diagonalizable, so `I` is the sum of its intersections with the eigenspaces of `A`;
  -- these are ideals, so one of them is `I`.
  have htop : ⨆ μ : ℝ, A.eigenspace μ = ⊤ :=
    LinearMap.IsSelfAdjoint.iSup_eigenspace_eq_top hθ.posDef_twistedKillingForm
      (isSelfAdjoint_traceFormRatio L hL)
  have hsum : I.toSubmodule = ⨆ μ : ℝ, I.toSubmodule ⊓ A.eigenspace μ := by
    rw [← Submodule.inf_iSup_genEigenspace hA, htop, inf_top_eq]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, I.toSubmodule ⊓ A.eigenspace μ ≠ ⊥ := by
    by_contra! h
    exact hI.1 ((LieSubmodule.toSubmodule_eq_bot _).1 (hsum.trans (iSup_eq_bot.2 h)))
  -- The eigenspace of `A` for `μ` is the kernel of the Lie module morphism `A - μ`.
  set E := (traceFormRatioHom L hL - μ • 1).ker
  have hE : E.toSubmodule = A.eigenspace μ := by
    ext x
    simp [E, A, sub_eq_zero, traceFormRatioHom_apply]
  have hIμ : I ≤ E := by
    refine inf_eq_left.1 ((hI.le_iff.1 inf_le_left).resolve_left fun h ↦ hμ ?_)
    have h' := congrArg LieSubmodule.toSubmodule h
    rwa [LieSubmodule.inf_toSubmodule, LieSubmodule.bot_toSubmodule, hE] at h'
  have hAx (x : L) (hx : x ∈ I) (y : L) :
      TauCeti.reTraceForm 𝕜 n n x y =
        μ * (L.restrictNegConjTranspose hL).twistedKillingForm x y := by
    have : A x = μ • x := Module.End.mem_eigenspace_iff.1 (hE ▸ hIμ hx)
    rw [← twistedKillingForm_traceFormRatio L hL, this, LinearMap.map_smul₂, smul_eq_mul]
  -- `μ > 0`: both forms are positive definite.
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h ↦ hI.1 ((LieSubmodule.toSubmodule_eq_bot _).1 h))
  have hP : 0 < TauCeti.reTraceForm 𝕜 n n x x :=
    TauCeti.posDef_reTraceForm 𝕜 n n (x : Matrix n n 𝕜) (by simpa using hx0)
  have hB : 0 < (L.restrictNegConjTranspose hL).twistedKillingForm x x :=
    hθ.posDef_twistedKillingForm x hx0
  have hμ0 : 0 < μ := pos_of_mul_pos_left (hAx x hx x ▸ hP) hB.le
  refine ⟨μ⁻¹, inv_pos.2 hμ0, fun x hx y ↦ ?_⟩
  rw [hAx x hx y, inv_mul_cancel_left₀ hμ0.ne']

end LieSubalgebra

/-! ### Reductive Cartan involutions of conjugate-transpose-stable matrix Lie subalgebras -/

namespace LieSubalgebra

open TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  (L : LieSubalgebra ℝ (Matrix n n 𝕜))

/-- The `reTraceForm`-orthogonal complement of an ideal of a conjugate-transpose-stable matrix
Lie subalgebra is again an ideal. -/
private noncomputable def reTraceFormOrthogonal (hL : ∀ X ∈ L, Xᴴ ∈ L) (I : LieIdeal ℝ L) :
    LieIdeal ℝ L where
  toSubmodule := L.reTraceForm.orthogonal I.toSubmodule
  lie_mem := fun {x y} hy ↦ by
    change ∀ z ∈ I, L.reTraceForm z y = 0 at hy
    change ∀ z ∈ I, L.reTraceForm z ⁅x, y⁆ = 0
    intro z hz
    have hx : (x : Matrix n n 𝕜)ᴴ ∈ L := hL _ x.property
    have hy' := hy ⁅⟨(x : Matrix n n 𝕜)ᴴ, hx⟩, z⁆ (I.lie_mem hz)
    simp only [reTraceForm_apply, LieSubalgebra.coe_bracket] at hy' ⊢
    rw [(TauCeti.isSymm_reTraceForm 𝕜 n n).eq, TauCeti.reTraceForm_lie_apply,
      (TauCeti.isSymm_reTraceForm 𝕜 n n).eq]
    exact hy'

private theorem isCompl_reTraceFormOrthogonal (hL : ∀ X ∈ L, Xᴴ ∈ L) (I : LieIdeal ℝ L) :
    IsCompl I (reTraceFormOrthogonal L hL I) := by
  have hrestrict : (L.reTraceForm.restrict I.toSubmodule).Nondegenerate := by
    rw [LinearMap.BilinForm.restrict_eq_compl₁₂]
    exact LinearMap.BilinForm.nondegenerate_of_anisotropic _
      (L.reTraceForm.anisotropic_toQuadraticMap_compl₁₂ L.posDef_reTraceForm.anisotropic
        I.toSubmodule.subtype I.toSubmodule.injective_subtype)
  rw [← LieSubmodule.isCompl_toSubmodule]
  exact L.reTraceForm.isCompl_orthogonal_of_restrict_nondegenerate L.isSymm_reTraceForm.isRefl
    hrestrict

/-- Every abelian ideal of a conjugate-transpose-stable real matrix Lie subalgebra lies in its
centre. -/
private theorem le_center_of_isLieAbelian (hL : ∀ X ∈ L, Xᴴ ∈ L) (I : LieIdeal ℝ L)
    [IsLieAbelian I] : I ≤ center ℝ L := by
  set J := reTraceFormOrthogonal L hL I
  have hcompl := isCompl_reTraceFormOrthogonal L hL I
  intro x hx
  refine (LieModule.mem_maxTrivSubmodule ℝ L L x).mpr fun y ↦ ?_
  have hy : y ∈ (I ⊔ J : LieIdeal ℝ L) := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩ := Submodule.mem_sup.1 hy
  have h1 : ⁅y₁, x⁆ = 0 := LieIdeal.lie_eq_zero_of_mem hy₁ hx
  have h2 : ⁅y₂, x⁆ = 0 := by
    refine Submodule.disjoint_def.mp (LieSubmodule.disjoint_toSubmodule.mpr hcompl.disjoint) _ ?_ ?_
    · exact I.lie_mem hx
    · rw [← lie_skew]
      exact neg_mem (J.lie_mem hy₂)
  calc
    ⁅y, x⁆ = ⁅y₁ + y₂, x⁆ := by rw [← hy_eq]
    _ = ⁅y₁, x⁆ + ⁅y₂, x⁆ := add_lie y₁ y₂ x
    _ = 0 := by rw [h1, h2, add_zero]

/-- The orthogonal ideal to the centre has trivial solvable radical. -/
private theorem hasTrivialRadical_reTraceFormOrthogonal_center (hL : ∀ X ∈ L, Xᴴ ∈ L) :
    HasTrivialRadical ℝ (reTraceFormOrthogonal L hL (center ℝ L)) := by
  set S := reTraceFormOrthogonal L hL (center ℝ L)
  have hcompl : IsCompl (center ℝ L) S := isCompl_reTraceFormOrthogonal L hL (center ℝ L)
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro A hA_abel
  let A' : LieIdeal ℝ L :=
    { toSubmodule := A.toSubmodule.map S.incl.toLinearMap
      lie_mem := fun {x y} hy ↦ by
        obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hy
        have hx : x ∈ (center ℝ L ⊔ S : LieIdeal ℝ L) := by rw [hcompl.sup_eq_top]; trivial
        obtain ⟨z, hz, s, hs, hx_eq⟩ := Submodule.mem_sup.1 hx
        refine Submodule.mem_map.2 ⟨⁅⟨s, hs⟩, a⁆, A.lie_mem ha, ?_⟩
        have hz_zero : ⁅z, S.incl a⁆ = 0 := by
          rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L z).1 hz _, neg_zero]
        apply Subtype.ext
        rw [← hx_eq, add_lie]
        change (S.incl ⁅(⟨s, hs⟩ : S), a⁆ : Matrix n n 𝕜) = (⁅z, S.incl a⁆ + ⁅s, S.incl a⁆ : L)
        rw [hz_zero, zero_add]
        rfl }
  have hA'_abel : IsLieAbelian A' :=
    ⟨fun ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ ↦ Subtype.ext <| by
      have hab : ⁅a, b⁆ = 0 := LieIdeal.lie_eq_zero_of_mem ha hb
      exact congrArg (S.incl : S → L) hab⟩
  have hA'_le : A' ≤ center ℝ L := le_center_of_isLieAbelian L hL A'
  refine le_antisymm (fun a ha ↦ ?_) bot_le
  have ha_bot : (a : L) ∈ (center ℝ L ⊓ S : LieIdeal ℝ L) :=
    ⟨hA'_le (Submodule.mem_map.2 ⟨a, ha, rfl⟩), a.property⟩
  rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at ha_bot
  exact Subtype.ext ha_bot

/-- The orthogonal ideal to the centre coincides with `[L, L]`. -/
private theorem derivedSeries_one_eq_reTraceFormOrthogonal_center (hL : ∀ X ∈ L, Xᴴ ∈ L) :
    derivedSeries ℝ L 1 = reTraceFormOrthogonal L hL (center ℝ L) := by
  set S := reTraceFormOrthogonal L hL (center ℝ L)
  have hcompl : IsCompl (center ℝ L) S := isCompl_reTraceFormOrthogonal L hL (center ℝ L)
  have _ : HasTrivialRadical ℝ S := hasTrivialRadical_reTraceFormOrthogonal_center L hL
  have _ : FiniteDimensional ℝ S := inferInstance
  have _ : IsKilling ℝ S := inferInstance
  have hperf : derivedSeries ℝ S 1 = ⊤ := TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ S
  apply le_antisymm
  · rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_le_iff]
    intro x _ y _
    have hx : x ∈ (center ℝ L ⊔ S : LieIdeal ℝ L) := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨z, hz, s, hs, rfl⟩ := Submodule.mem_sup.1 hx
    have hz_zero : ⁅z, y⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L z).1 hz y, neg_zero]
    rw [add_lie, hz_zero, zero_add, ← lie_skew]
    exact neg_mem (S.lie_mem hs)
  · intro s hs
    have hs_top : (⟨s, hs⟩ : S) ∈ derivedSeries ℝ S 1 := by rw [hperf]; trivial
    exact LieHom.map_mem_derivedSeries S.incl 1 hs_top

/-- **Knapp, Ch. VII §2.** For any real Lie subalgebra `L` of `𝔤𝔩_n(𝕜)` closed under conjugate
transpose, `X ↦ -Xᴴ` is a reductive Cartan involution. -/
theorem isReductiveCartanInvolution_restrictNegConjTranspose (hL : ∀ X ∈ L, Xᴴ ∈ L) :
    (L.restrictNegConjTranspose hL).IsReductiveCartanInvolution := by
  rw [LieEquiv.isReductiveCartanInvolution_iff]
  refine ⟨L.restrictNegConjTranspose_involutive hL, ?_⟩
  have htrivS := hasTrivialRadical_reTraceFormOrthogonal_center L hL
  have hSD := derivedSeries_one_eq_reTraceFormOrthogonal_center L hL
  let eSD : reTraceFormOrthogonal L hL (center ℝ L) ≃ₗ⁅ℝ⁆ derivedSeries ℝ L 1 :=
    { toFun x := ⟨x.val, by rw [hSD]; exact x.property⟩
      invFun x := ⟨x.val, by rw [← hSD]; exact x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := fun {_ _} ↦ Subtype.ext rfl }
  have _ : HasTrivialRadical ℝ (derivedSeries ℝ L 1) :=
    LieAlgebra.hasTrivialRadical_of_equiv eSD
  let f : derivedSeries ℝ L 1 →ₗ⁅ℝ⁆ Matrix n n 𝕜 := L.incl.comp (derivedSeries ℝ L 1).incl
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg id h))
  let e : derivedSeries ℝ L 1 ≃ₗ⁅ℝ⁆ f.range := LieEquiv.ofInjective f hf
  have hD : ∀ X ∈ f.range, Xᴴ ∈ f.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨-(L.restrictNegConjTranspose hL).derivedSeriesCongr 1 x, ?_⟩
    change -(((L.restrictNegConjTranspose hL).derivedSeriesCongr 1 x : L) : Matrix n n 𝕜) =
      ((x : L) : Matrix n n 𝕜)ᴴ
    rw [LieEquiv.coe_derivedSeriesCongr, coe_restrictNegConjTranspose_apply, neg_neg]
  have _ : HasTrivialRadical ℝ f.range := LieAlgebra.hasTrivialRadical_of_equiv e
  have hcart := f.range.isCartanInvolution_restrictNegConjTranspose hD
  refine (LieEquiv.isCartanInvolution_iff_of_intertwine e
    (θ := (L.restrictNegConjTranspose hL).derivedSeriesCongr 1)
    (θ' := f.range.restrictNegConjTranspose hD) fun x ↦ ?_).mp hcart
  apply Subtype.ext
  change ((f.range.restrictNegConjTranspose hD (e x) : f.range) : Matrix n n 𝕜) =
    f ((L.restrictNegConjTranspose hL).derivedSeriesCongr 1 x)
  simp [e, f, LieEquiv.coe_derivedSeriesCongr]

/-- A real Lie subalgebra of `𝔤𝔩_n(𝕜)` closed under conjugate transpose is reductive
(`HasCentralRadical ℝ L`). -/
theorem hasCentralRadical_of_conjTranspose_mem (hL : ∀ X ∈ L, Xᴴ ∈ L) :
    HasCentralRadical ℝ L :=
  (L.isReductiveCartanInvolution_restrictNegConjTranspose hL).hasCentralRadical

/-- A real Lie subalgebra of `𝔤𝔩_n(𝕜)` closed under conjugate transpose splits as
`L = Z(L) ⊕ [L, L]`. -/
theorem isCompl_center_derivedSeries_of_conjTranspose_mem (hL : ∀ X ∈ L, Xᴴ ∈ L) :
    IsCompl (center ℝ L) (derivedSeries ℝ L 1) :=
  (L.isReductiveCartanInvolution_restrictNegConjTranspose hL).isCompl_center_derivedSeries

/-- The derived ideal of a real Lie subalgebra of `𝔤𝔩_n(𝕜)` closed under conjugate transpose is
semisimple. -/
theorem isSemisimple_derivedSeries_of_conjTranspose_mem (hL : ∀ X ∈ L, Xᴴ ∈ L) :
    IsSemisimple ℝ (derivedSeries ℝ L 1) :=
  (L.isReductiveCartanInvolution_restrictNegConjTranspose hL).isSemisimple_derivedSeries

/-- In a real Lie subalgebra of `𝔤𝔩_n(𝕜)` closed under conjugate transpose, the centre and the
derived ideal are orthogonal for `TauCeti.reTraceForm`. -/
theorem reTraceForm_center_derivedSeries_eq_zero (hL : ∀ X ∈ L, Xᴴ ∈ L) {x y : L}
    (hx : x ∈ center ℝ L) (hy : y ∈ derivedSeries ℝ L 1) :
    TauCeti.reTraceForm 𝕜 n n x y = 0 := by
  rw [derivedSeries_one_eq_reTraceFormOrthogonal_center L hL] at hy
  exact hy x hx

/-- For a Hermitian matrix `X` in a conjugate-transpose-stable real Lie subalgebra `L` of
`𝔤𝔩_n(𝕜)`, `ad X` is diagonalizable over `ℝ`. -/
theorem iSup_eigenspace_ad_eq_top_of_isSelfAdjoint (hL : ∀ X ∈ L, Xᴴ ∈ L) {X : L}
    (hX : (X : Matrix n n 𝕜)ᴴ = (X : Matrix n n 𝕜)) :
    ⨆ μ : ℝ, Module.End.eigenspace (ad ℝ L X) μ = ⊤ := by
  have hθX : L.restrictNegConjTranspose hL X + X ∈ center ℝ L := by
    have h0 : L.restrictNegConjTranspose hL X + X = 0 := Subtype.ext (by simp [hX])
    rw [h0]
    exact zero_mem _
  exact (L.isReductiveCartanInvolution_restrictNegConjTranspose hL).iSup_eigenspace_ad_eq_top hθX

/-- For a Hermitian matrix `X` in a conjugate-transpose-stable real Lie subalgebra `L` of
`𝔤𝔩_n(𝕜)`, `ad X` is a semisimple endomorphism. -/
theorem isSemisimple_ad_of_isSelfAdjoint (hL : ∀ X ∈ L, Xᴴ ∈ L) {X : L}
    (hX : (X : Matrix n n 𝕜)ᴴ = (X : Matrix n n 𝕜)) :
    (ad ℝ L X).IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top
    (L.iSup_eigenspace_ad_eq_top_of_isSelfAdjoint hL hX)

end LieSubalgebra
