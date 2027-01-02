/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import Mathlib.Algebra.Lie.Killing
import TauCeti.Geometry.Lie.Adjoint.LieMap
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule

/-!
# Reductive Cartan data

A **reductive Cartan datum** (`TauCeti.Lie.ReductiveCartanDatum I G`) of a real Lie group `G` is a
Cartan involution datum (`TauCeti.Lie.CartanInvolution`), with involution `θ`, together with a
symmetric bilinear form `B` on the Lie algebra `𝔤` of `G`, invariant under `Ad g` for every `g : G`
and under `dθ`, which is negative definite on `𝔨 = ker (dθ - 1)` and positive definite on
`𝔭 = ker (dθ + 1)`.

Such a datum satisfies the axioms (i)–(iv) of a reductive Lie group in Knapp's book: reductivity of
`𝔤` and the decomposition `K × 𝔭 ≃ G` follow from the global matrix-cover model contained in the
Cartan involution datum (`TauCeti.Lie.CartanInvolution.isCompl_center_derivedSeries`,
`TauCeti.Lie.CartanInvolution.cartanHomeomorph`). Axiom (iv) asks for a diffeomorphism, which is
`TauCeti.Lie.CartanInvolution.cartanDiffeomorph`, for a smooth structure on `K` whose inclusion in
`G` is a smooth embedding, such as that of the closed-subgroup theorem. The converse is not claimed,
since the model is additional data which is not part of Knapp's definition. His axiom (v), that
every `Ad g` is inner on `𝔤 ⊗ ℂ`, is not required.

Nondegeneracy of `B` (`TauCeti.Lie.ReductiveCartanDatum.nondegenerate_form`) and orthogonality of
`𝔨` and `𝔭`
(`TauCeti.Lie.ReductiveCartanDatum.form_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP`) follow from
these conditions. The form `B_θ` is an instance of `LieEquiv.twistedForm`.

## Main definitions

* `TauCeti.Lie.ReductiveCartanDatum`: a Cartan involution datum with a compatible form `B`.
* `TauCeti.Lie.ReductiveCartanDatum.ofKillingForm`: the datum given by the Killing form, if the Lie
  algebra is semisimple.
* `TauCeti.Lie.ReductiveCartanDatum.orthogonalProjectionOnto`: the orthogonal projection of `𝔤` onto
  a subspace of `𝔭`, for the form `B`.
* `TauCeti.Lie.ReductiveCartanDatum.innerForm`: the form `B_θ (X, Y) = -B (X, dθ Y)`.

## Main results

* `TauCeti.Lie.ReductiveCartanDatum.isSymm_innerForm` and
  `TauCeti.Lie.ReductiveCartanDatum.posDef_innerForm`: `B_θ` is an inner product.
* `TauCeti.Lie.ReductiveCartanDatum.innerForm_Ad_of_mem_fixedSubgroup`: `B_θ` is invariant under
  `Ad k` for `k` in the fixed subgroup of `θ`.
* `TauCeti.Lie.ReductiveCartanDatum.orthogonal_fixedSubalgebra_eq_cartanP`: `𝔭` is the orthogonal
  complement of `𝔨` for `B`.
* `TauCeti.Lie.ReductiveCartanDatum.posDef_form_restrict`: `B` is an inner product on every subspace
  of `𝔭`.
* `TauCeti.Lie.ReductiveCartanDatum.form_cartanPProjection` and
  `TauCeti.Lie.ReductiveCartanDatum.form_orthogonalProjectionOnto`: the projections of `𝔤` onto `𝔭`
  and onto a subspace of `𝔭` do not change the values of `B` against vectors of these subspaces.
* `TauCeti.Lie.ReductiveCartanDatum.lieInvariant_form`: `B` is invariant under `ad`.
* `TauCeti.Lie.ReductiveCartanDatum.ad_mem_selfAdjointSubmodule_innerForm` and
  `TauCeti.Lie.ReductiveCartanDatum.ad_mem_skewAdjointSubmodule_innerForm`: `ad X` is symmetric for
  `B_θ` when `X ∈ 𝔭`, and skew when `X ∈ 𝔨`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VII, Section 2.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **A reductive Cartan datum** of a real Lie group `G`: a Cartan involution datum with a symmetric
bilinear form on the Lie algebra, invariant under `Ad` and `dθ`, negative definite on
`𝔨 = ker (dθ - 1)` and positive definite on `𝔭 = ker (dθ + 1)`. -/
structure ReductiveCartanDatum (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] extends CartanInvolution I G where
  /-- The compatible bilinear form `B` on the Lie algebra. -/
  form : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)
  /-- `B` is symmetric. -/
  isSymm_form : form.IsSymm
  /-- `B` is invariant under the adjoint action of `G`. -/
  form_Ad (g : G) (X Y : LeftInvariantDerivation I G) :
    form (Ad (I := I) g X) (Ad (I := I) g Y) = form X Y
  /-- `B` is invariant under `dθ`. -/
  form_differential (X Y : LeftInvariantDerivation I G) :
    form (toCartanInvolution.differential X) (toCartanInvolution.differential Y) = form X Y
  /-- `B` is negative definite on `𝔨`. -/
  form_apply_self_neg_of_mem_fixedSubalgebra {X : LeftInvariantDerivation I G}
    (hX : X ∈ toCartanInvolution.differential.toLieHom.fixedSubalgebra) (h0 : X ≠ 0) :
    form X X < 0
  /-- `B` is positive definite on `𝔭`. -/
  form_apply_self_pos_of_mem_cartanP {X : LeftInvariantDerivation I G}
    (hX : X ∈ toCartanInvolution.differential.cartanP) (h0 : X ≠ 0) : 0 < form X X

-- High priority, so that `simp` tries these before the formulas for the form of a particular datum,
-- such as `ReductiveCartanDatum.form_ofTraceForm_apply`. The second is used before simplifying
-- subterms, since for a particular datum `simp` rewrites the `toCartanInvolution` in `dθ`.
attribute [simp high] ReductiveCartanDatum.form_Ad
attribute [simp↓ high] ReductiveCartanDatum.form_differential

namespace ReductiveCartanDatum

variable {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (D : ReductiveCartanDatum I G)

/-- A reductive Cartan datum is determined by its Cartan involution datum and its form. -/
@[ext]
theorem ext {D D' : ReductiveCartanDatum I G}
    (h : D.toCartanInvolution = D'.toCartanInvolution) (hB : D.form = D'.form) : D = D' := by
  cases D
  cases D'
  cases h
  cases hB
  rfl

/-- **The Killing form as a compatible form**: a Cartan involution datum of a Lie group with
semisimple Lie algebra, together with the Killing form, is a reductive Cartan datum. It is an
abbreviation so that the spaces attached to it, such as `G ⧸ K`, are those of `D`. -/
abbrev ofKillingForm [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)]
    (D : CartanInvolution I G) : ReductiveCartanDatum I G where
  toCartanInvolution := D
  form := killingForm ℝ (LeftInvariantDerivation I G)
  isSymm_form := ⟨LieModule.traceForm_comm ℝ _ _⟩
  form_Ad g := LieAlgebra.killingForm_of_equiv_apply (Ad (I := I) g)
  form_differential := LieAlgebra.killingForm_of_equiv_apply D.differential
  form_apply_self_neg_of_mem_fixedSubalgebra :=
    D.isCartanInvolution_differential.killingForm_apply_self_neg_of_mem_fixedSubalgebra
  form_apply_self_pos_of_mem_cartanP :=
    D.isCartanInvolution_differential.killingForm_apply_self_pos_of_mem_cartanP

/-- Forgetting the Killing form gives the Cartan involution datum. -/
@[simp]
theorem toCartanInvolution_ofKillingForm
    [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)] (D : CartanInvolution I G) :
    (ofKillingForm D).toCartanInvolution = D :=
  (rfl)

/-- The form of `ofKillingForm` is the Killing form. -/
@[simp]
theorem form_ofKillingForm [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)]
    (D : CartanInvolution I G) :
    (ofKillingForm D).form = killingForm ℝ (LeftInvariantDerivation I G) :=
  (rfl)

/-- `𝔨` and `𝔭` are orthogonal for `B`. -/
theorem form_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP {X Y : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.toLieHom.fixedSubalgebra) (hY : Y ∈ D.differential.cartanP) :
    D.form X Y = 0 :=
  LieEquiv.bilinForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP
    (two_ne_zero.isUnit.isSMulRegular ℝ) D.form_differential hX hY

/-- **`𝔭` is the orthogonal complement of `𝔨` for `B`.** -/
theorem orthogonal_fixedSubalgebra_eq_cartanP :
    D.form.orthogonal D.differential.toLieHom.fixedSubalgebra.toSubmodule =
      D.differential.cartanP :=
  D.differential.orthogonal_fixedSubalgebra_eq_cartanP two_ne_zero.isUnit D.involutive_differential
    D.form_differential fun X hX h ↦ by_contra fun h0 ↦
      (D.form_apply_self_neg_of_mem_fixedSubalgebra hX h0).ne (h X hX)

/-- `B` is positive definite on every subspace of `𝔭`, for instance on a maximal abelian one. -/
theorem posDef_form_restrict {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
    (h𝔞 : 𝔞 ≤ D.differential.cartanP) : (D.form.restrict 𝔞).toQuadraticMap.PosDef :=
  (LinearMap.BilinForm.posDef_toQuadraticMap_iff _).2 fun X hX ↦
    D.form_apply_self_pos_of_mem_cartanP (h𝔞 X.property) (Submodule.coe_eq_zero.not.2 hX)

/-! ### Projections onto `𝔭` and its subspaces -/

/-- The projection `π X` of `X` onto `𝔭` along `𝔨` satisfies `B (π X, Y) = B (X, Y)` for `Y` in
`𝔭`. -/
theorem form_cartanPProjection (X : LeftInvariantDerivation I G) {Y : LeftInvariantDerivation I G}
    (hY : Y ∈ D.differential.cartanP) :
    D.form (D.differential.cartanPProjection two_ne_zero.isUnit D.involutive_differential X) Y =
      D.form X Y :=
  LieEquiv.bilinForm_cartanPProjection _ _ D.form_differential X hY

section OrthogonalProjection

variable {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} (h𝔞 : 𝔞 ≤ D.differential.cartanP)

include h𝔞 in
/-- A subspace `𝔞` of `𝔭` is complementary to its orthogonal for `B`, since `B` is positive definite
on `𝔞`. -/
theorem isCompl_orthogonal_form : IsCompl 𝔞 (D.form.orthogonal 𝔞) :=
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate D.isSymm_form.isRefl
    (LinearMap.BilinForm.nondegenerate_of_anisotropic _ (D.posDef_form_restrict h𝔞).anisotropic)

/-- The orthogonal projection of `𝔤` onto a subspace `𝔞` of `𝔭`, for the form `B` of a reductive
Cartan datum. It exists because `B` is positive definite on `𝔭`. -/
def orthogonalProjectionOnto : LeftInvariantDerivation I G →ₗ[ℝ] 𝔞 :=
  𝔞.projectionOnto (D.form.orthogonal 𝔞) (D.isCompl_orthogonal_form h𝔞)

/-- `TauCeti.Lie.ReductiveCartanDatum.orthogonalProjectionOnto` is `Submodule.projectionOnto` for
the decomposition of `𝔤` into `𝔞` and its orthogonal. -/
theorem orthogonalProjectionOnto_def :
    D.orthogonalProjectionOnto h𝔞 =
      𝔞.projectionOnto (D.form.orthogonal 𝔞) (D.isCompl_orthogonal_form h𝔞) :=
  (rfl)

/-- The orthogonal projection onto `𝔞` is the identity on `𝔞`. -/
@[simp]
theorem orthogonalProjectionOnto_apply_coe (X : 𝔞) : D.orthogonalProjectionOnto h𝔞 X = X := by
  rw [orthogonalProjectionOnto_def, Submodule.projectionOnto_apply_left]

/-- The orthogonal projection onto `𝔞` changes a vector by an element orthogonal to `𝔞`. -/
theorem sub_orthogonalProjectionOnto_mem_orthogonal (X : LeftInvariantDerivation I G) :
    X - D.orthogonalProjectionOnto h𝔞 X ∈ D.form.orthogonal 𝔞 := by
  rw [orthogonalProjectionOnto_def, ← Submodule.projection_apply]
  exact Submodule.sub_projection_mem _ X

/-- The orthogonal projection onto `𝔞` vanishes exactly on the vectors orthogonal to `𝔞`. -/
@[simp]
theorem orthogonalProjectionOnto_apply_eq_zero_iff {X : LeftInvariantDerivation I G} :
    D.orthogonalProjectionOnto h𝔞 X = 0 ↔ X ∈ D.form.orthogonal 𝔞 := by
  rw [orthogonalProjectionOnto_def, Submodule.projectionOnto_apply_eq_zero_iff]

/-- The orthogonal projection `r X` of `X` onto `𝔞` satisfies `B (r X, Y) = B (X, Y)` for `Y` in
`𝔞`. -/
@[simp]
theorem form_orthogonalProjectionOnto (X : LeftInvariantDerivation I G) (Y : 𝔞) :
    D.form (D.orthogonalProjectionOnto h𝔞 X) Y = D.form X Y := by
  rw [orthogonalProjectionOnto_def, ← Submodule.projection_apply]
  exact D.form.flip.apply_projection_of_le_orthogonalBilin (D.isCompl_orthogonal_form h𝔞)
    (fun _ hm n hn ↦ D.isSymm_form.isRefl _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 hm n hn))
    Y.property X

end OrthogonalProjection

/-! ### Invariance under the adjoint actions -/

/-- `B` is an invariant form of the adjoint representation of `G`. -/
theorem isInvariantForm_form [T2Space G] :
    Representation.IsInvariantForm
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation D.form :=
  Representation.isInvariantForm_iff.2 fun g X Y ↦ by
    simpa only [ContRepresentation.toRepresentation_apply,
      continuousAdjointRepresentation_apply] using D.form_Ad g X Y

/-- `B` is invariant under `ad`: `B (⁅X, Y⁆, Z) = -B (Y, ⁅X, Z⁆)`. -/
theorem lieInvariant_form : D.form.lieInvariant (LeftInvariantDerivation I G) :=
  have := I.t2Space_of_lieGroup (G := G) ∞
  lieInvariant_of_isInvariantForm D.isInvariantForm_form

/-! ### The inner product `B_θ` -/

/-- The form `B_θ (X, Y) = -B (X, dθ Y)` of a reductive Cartan datum. It is an inner product, by
`TauCeti.Lie.ReductiveCartanDatum.isSymm_innerForm` and
`TauCeti.Lie.ReductiveCartanDatum.posDef_innerForm`. -/
def innerForm : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) :=
  D.differential.twistedForm D.form

/-- `B_θ` is the twisted form `LieEquiv.twistedForm` of `B` by `dθ`. -/
theorem innerForm_eq_twistedForm : D.innerForm = D.differential.twistedForm D.form :=
  (rfl)

@[simp]
theorem innerForm_apply (X Y : LeftInvariantDerivation I G) :
    D.innerForm X Y = -D.form X (D.differential Y) :=
  LieEquiv.twistedForm_apply X Y

/-- `B_θ` is invariant under `Ad k` for `k` in the fixed subgroup `K` of `θ`, which need not be
connected. -/
theorem innerForm_Ad_of_mem_fixedSubgroup {k : G} (hk : k ∈ D.fixedSubgroup)
    (X Y : LeftInvariantDerivation I G) :
    D.innerForm (Ad (I := I) k X) (Ad (I := I) k Y) = D.innerForm X Y :=
  LieEquiv.twistedForm_map_map_of_commute (D.form_Ad k) (fun Z ↦ by
    rw [ContinuousMulEquiv.lieEquiv_Ad, D.mem_fixedSubgroup.1 hk]) X Y

-- High priority, so that `simp` tries this before unfolding `B_θ` with `innerForm_apply`, and
-- before simplifying subterms, as for `ReductiveCartanDatum.form_differential`.
/-- `B_θ` is invariant under `dθ`. -/
@[simp↓ high]
theorem innerForm_differential (X Y : LeftInvariantDerivation I G) :
    D.innerForm (D.differential X) (D.differential Y) = D.innerForm X Y :=
  LieEquiv.twistedForm_map_map D.form_differential X Y

/-- `B_θ` is symmetric. -/
theorem isSymm_innerForm : D.innerForm.IsSymm :=
  LieEquiv.isSymm_twistedForm D.involutive_differential D.isSymm_form D.form_differential

/-- **`B_θ` is positive definite.** -/
theorem posDef_innerForm : D.innerForm.toQuadraticMap.PosDef :=
  LieEquiv.posDef_twistedForm D.involutive_differential D.form_differential
    (fun _ ↦ D.form_apply_self_neg_of_mem_fixedSubalgebra)
    fun _ ↦ D.form_apply_self_pos_of_mem_cartanP

/-- `B_θ` is nondegenerate. -/
theorem nondegenerate_innerForm : D.innerForm.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_of_anisotropic _ D.posDef_innerForm.anisotropic

/-- **`B` is nondegenerate.** -/
theorem nondegenerate_form : D.form.Nondegenerate :=
  LieEquiv.nondegenerate_of_anisotropic_twistedForm D.posDef_innerForm.anisotropic

/-- The adjoint of `ad X` for `B_θ` is `ad (-dθ X)`: `B_θ (⁅X, Y⁆, Z) = B_θ (Y, ⁅-dθ X, Z⁆)`. -/
theorem innerForm_lie_apply (X Y Z : LeftInvariantDerivation I G) :
    D.innerForm ⁅X, Y⁆ Z = D.innerForm Y ⁅-D.differential X, Z⁆ :=
  LieEquiv.twistedForm_lie_apply D.involutive_differential D.lieInvariant_form X Y Z

/-- For `X ∈ 𝔭`, `ad X` is symmetric for `B_θ`. -/
theorem ad_mem_selfAdjointSubmodule_innerForm {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.cartanP) :
    LieAlgebra.ad ℝ _ X ∈ D.innerForm.selfAdjointSubmodule :=
  LieEquiv.ad_mem_selfAdjointSubmodule_twistedForm D.lieInvariant_form hX

/-- For `X ∈ 𝔨`, `ad X` is skew for `B_θ`. -/
theorem ad_mem_skewAdjointSubmodule_innerForm {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.toLieHom.fixedSubalgebra) :
    LieAlgebra.ad ℝ _ X ∈ D.innerForm.skewAdjointSubmodule :=
  LieEquiv.ad_mem_skewAdjointSubmodule_twistedForm D.lieInvariant_form hX

end ReductiveCartanDatum

end TauCeti.Lie
