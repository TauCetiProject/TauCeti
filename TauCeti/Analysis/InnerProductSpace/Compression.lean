/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.Normed.Operator.Spectrum
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Compressions of operators

For bounded operators `A : E → E` and `X : F → E` between Hilbert spaces, the *compression* of
`A` along `X` is the operator `X† A X` on `F`, `ContinuousLinearMap.compression A X`. When `X` is
an isometry it is `A` cut down to the subspace `range X`, read in the coordinates of `F`. This
file records its basic algebra: it is additive and homogeneous in `A`, commutes with adjoints,
preserves symmetry, and compressing in two steps is compressing along the composite. Compressing
to the orthogonal complement of an eigenvector creates no new eigenvalues
(`ContinuousLinearMap.hasEigenvalue_of_hasEigenvalue_compression_orthogonal_span_singleton`), and
compressing an operator that commutes with linear isometries eventually shifting a dense set into a
subspace does not decrease its norm
(`Submodule.norm_le_norm_orthogonalProjectionOnto_comp_comp_subtypeL`). Furthermore, an operator in
the commutant of a star-preserving family `π` whose vectors `π a (X ξ)` span a dense subspace is
uniquely determined by the compressions `(T ∘L π a).compression X`
(`TauCeti.eq_of_commute_of_compression_comp_eq`).

Sandwiched compositions obey `‖P† ∘ T ∘ Q‖ ≤ ‖P‖ * ‖T‖ * ‖Q‖`
(`ContinuousLinearMap.norm_adjoint_comp_comp_le`), so compression along a linear isometry is
contractive in the operator norm. If the ambient operator
is at distance strictly less than one from the identity, its compression along a linear isometry,
in particular to a complete subspace, is invertible, with an explicit bound on the inverse norm.

For an algebraic endomorphism `U` and a subspace `Z` with an orthogonal projection,
`Submodule.orthogonalCompression Z U` is the restriction of `U` followed by projection onto `Z`.

Sandwiched compositions obey `‖P† ∘ T ∘ Q‖ ≤ ‖P‖ * ‖T‖ * ‖Q‖`
(`ContinuousLinearMap.norm_adjoint_comp_comp_le`). Orthogonal compression on a complemented
subspace does not increase the operator norm (`Submodule.norm_orthogonalCompression_le`).

Compressions model operators on a trial subspace in the Rayleigh–Ritz procedure, and compress
representations to invariant subspaces.
-/

public section

noncomputable section

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

namespace ContinuousLinearMap

variable (A : E →L[𝕜] E) (X : F →L[𝕜] E)

/-- The *compression* `X† A X` of an operator `A` on `E` along an operator `X : F →L[𝕜] E`. When
`X` is an isometry, it is `A` cut down to the trial subspace `range X`, in the coordinates of
`F`. -/
def compression : F →L[𝕜] F :=
  adjoint X ∘L A ∘L X

theorem compression_def : A.compression X = adjoint X ∘L A ∘L X :=
  (rfl)

/-- Differentiating a curve of operators commutes with compression along a fixed map. -/
theorem _root_.HasDerivAt.compression {A : 𝕜 → E →L[𝕜] E} {A' : E →L[𝕜] E} {t : 𝕜}
    (hA : HasDerivAt A A' t) (X : F →L[𝕜] E) :
    HasDerivAt (fun s ↦ (A s).compression X) (A'.compression X) t := by
  have hd := (hasDerivAt_const t (adjoint X)).clm_comp
    (hA.clm_comp (hasDerivAt_const t X))
  simpa only [zero_comp, zero_add, comp_zero, add_zero, ← compression_def] using hd

@[simp]
theorem compression_apply (x : F) : A.compression X x = adjoint X (A (X x)) :=
  (rfl)

/-- Compression sends the zero operator to zero. -/
@[simp]
theorem compression_zero : (0 : E →L[𝕜] E).compression X = 0 := by
  ext x
  simp

/-- Compression preserves addition in the operator argument. -/
@[simp]
theorem compression_add (B : E →L[𝕜] E) :
    (A + B).compression X = A.compression X + B.compression X := by
  ext x
  simp

/-- Compression preserves subtraction in the operator argument. -/
@[simp]
theorem compression_sub (B : E →L[𝕜] E) :
    (A - B).compression X = A.compression X - B.compression X := by
  ext x
  simp

/-- Compression preserves negation in the operator argument. -/
@[simp]
theorem compression_neg : (-A).compression X = -A.compression X := by
  simpa only [compression_zero, zero_sub] using compression_sub (0 : E →L[𝕜] E) X A

/-- Compression preserves scalar multiplication in the operator argument. -/
@[simp]
theorem compression_smul (c : 𝕜) : (c • A).compression X = c • A.compression X := by
  ext x
  simp

/-- The matrix coefficients of the compression are those of `A` on the images under `X`. -/
theorem inner_compression_apply (x y : F) :
    ⟪x, A.compression X y⟫_𝕜 = ⟪X x, A (X y)⟫_𝕜 :=
  adjoint_inner_right X x (A (X y))

/-- The left-oriented matrix coefficients of a compression. -/
theorem compression_apply_inner (x y : F) :
    ⟪A.compression X x, y⟫_𝕜 = ⟪A (X x), X y⟫_𝕜 := by
  rw [← inner_conj_symm, A.inner_compression_apply X, inner_conj_symm]

@[simp]
theorem compression_id : A.compression (ContinuousLinearMap.id 𝕜 E) = A := by
  ext x
  simp [compression_def, adjoint_id]

/-- The adjoint of a linear isometry cancels it on the left of a composite: `V† (V Y) = Y`. -/
@[simp]
theorem _root_.LinearIsometry.adjoint_comp_self_comp (V : F →ₗᵢ[𝕜] E) {G : Type*}
    [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G] (Y : G →L[𝕜] F) :
    adjoint V.toContinuousLinearMap ∘L (V.toContinuousLinearMap ∘L Y) = Y := by
  rw [← comp_assoc, LinearIsometry.adjoint_comp_self, one_def, id_comp]

/-- Compressing the identity along a linear isometry gives the identity, since `V† V = 1`. -/
@[simp]
theorem compression_one (V : F →ₗᵢ[𝕜] E) :
    (1 : E →L[𝕜] E).compression V.toContinuousLinearMap = 1 := by
  rw [compression_def, one_def, id_comp, LinearIsometry.adjoint_comp_self]

/-- Operator-norm bound `‖P† ∘ T ∘ Q‖ ≤ ‖P‖ * ‖T‖ * ‖Q‖`. -/
theorem norm_adjoint_comp_comp_le {G H : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    (P : E →L[𝕜] F) (T : H →L[𝕜] F) (Q : G →L[𝕜] H) :
    ‖adjoint P ∘L T ∘L Q‖ ≤ ‖P‖ * ‖T‖ * ‖Q‖ := by
  calc ‖adjoint P ∘L T ∘L Q‖ ≤ ‖adjoint P‖ * (‖T‖ * ‖Q‖) := (opNorm_comp_le _ _).trans <|
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖P‖ * ‖T‖ * ‖Q‖ := by rw [adjoint.norm_map]; ring

/-- Compressing along a bounded operator costs at most the square of its norm. -/
theorem norm_compression_le : ‖A.compression X‖ ≤ ‖X‖ ^ 2 * ‖A‖ := by
  rw [compression_def]
  exact (norm_adjoint_comp_comp_le X A X).trans_eq (by ring)

/-- Compressing along a linear isometry does not increase the operator norm. -/
theorem norm_compression_toContinuousLinearMap_le (V : F →ₗᵢ[𝕜] E) :
    ‖A.compression V.toContinuousLinearMap‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖V.toContinuousLinearMap‖ ^ 2 * ‖A‖ := A.norm_compression_le _
    _ ≤ 1 ^ 2 * ‖A‖ := by gcongr; exact V.norm_toContinuousLinearMap_le
    _ = ‖A‖ := by rw [one_pow, one_mul]

/-- Compression along a linear isometry does not increase the distance to the identity. -/
theorem norm_compression_toContinuousLinearMap_sub_one_le (V : F →ₗᵢ[𝕜] E) :
    ‖A.compression V.toContinuousLinearMap - 1‖ ≤ ‖A - 1‖ := by
  rw [← compression_one V, ← compression_sub]
  exact (A - 1).norm_compression_toContinuousLinearMap_le V

/-- The compression along a linear isometry of an operator at distance less than one from the
identity is invertible. -/
theorem _root_.LinearIsometry.isInvertible_compression_of_norm_sub_one_lt_one
    (V : F →ₗᵢ[𝕜] E) {A : E →L[𝕜] E} (hA : ‖A - 1‖ < 1) :
    (A.compression V.toContinuousLinearMap).IsInvertible := by
  have h := (A.norm_compression_toContinuousLinearMap_sub_one_le V).trans_lt hA
  rw [norm_sub_rev] at h
  simpa only [sub_sub_cancel, ← isInvertible_iff_isUnit] using isUnit_one_sub_of_norm_lt_one h

/-- The Neumann bound for the inverse of the compression along a linear isometry of an operator
close to the identity. -/
theorem _root_.LinearIsometry.norm_inverse_compression_le_of_norm_sub_one_lt_one
    (V : F →ₗᵢ[𝕜] E) {A : E →L[𝕜] E} (hA : ‖A - 1‖ < 1) :
    ‖(A.compression V.toContinuousLinearMap).inverse‖ ≤ (1 - ‖A - 1‖)⁻¹ := by
  have h := norm_inverse_one_sub_le (A := 1 - A.compression V.toContinuousLinearMap)
    ((norm_sub_rev _ _).trans_le (A.norm_compression_toContinuousLinearMap_sub_one_le V)) hA
  rwa [sub_sub_cancel] at h

/-- Compressing in two steps is compressing along the composite. -/
theorem compression_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [CompleteSpace G] (Y : G →L[𝕜] F) :
    A.compression (X ∘L Y) = (A.compression X).compression Y := by
  simp only [compression_def, adjoint_comp, comp_assoc]

/-- The adjoint of the compression is the compression of the adjoint. -/
@[simp]
theorem adjoint_compression : adjoint (A.compression X) = (adjoint A).compression X := by
  simp only [compression_def, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- The star of the compression is the compression of the star. -/
@[simp]
theorem star_compression : star (A.compression X) = (star A).compression X := by
  simp only [star_eq_adjoint, adjoint_compression]

/-- The compression of a symmetric operator is symmetric. -/
theorem isSymmetric_compression {A : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric) :
    (A.compression X : F →ₗ[𝕜] F).IsSymmetric :=
  isSelfAdjoint_iff_isSymmetric.1 <| (isSelfAdjoint_iff_isSymmetric.2 hA).adjoint_conj X

/-- If the image lies in the subspace, compression along its inclusion preserves that image. -/
theorem coe_compression_subtypeL_apply (p : Submodule 𝕜 E) [CompleteSpace p] (x : p)
    (hx : A x ∈ p) : (A.compression p.subtypeL x : E) = A x := by
  simp only [compression_apply, Submodule.adjoint_subtypeL]
  exact p.starProjection_eq_self_iff.mpr hx

/-- Compression respects composition when the right factor preserves the trial subspace. -/
theorem compression_comp_of_invariant (B : E →L[𝕜] E) (p : Submodule 𝕜 E)
    [CompleteSpace p] (hA : ∀ x ∈ p, A x ∈ p) :
    (B.comp A).compression p.subtypeL =
      (B.compression p.subtypeL).comp (A.compression p.subtypeL) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [compression_apply, comp_apply, Submodule.adjoint_subtypeL]
  have h := p.starProjection_eq_self_iff.mpr (hA x x.prop)
  exact congrArg (fun z : E ↦ p.orthogonalProjectionOnto (B z)) h.symm

/-- If `u` is an eigenvector of `A`, with eigenvalue `λ`, then `A` is block upper triangular along
`E = 𝕜 u ⊕ u^⊥`, so every eigenvalue of the compression of `A` to `u^⊥` is an eigenvalue of `A`.
An eigenvector `k ∈ u^⊥` of the compression, with eigenvalue `μ`, gives the eigenvector `u` of `A`
if `μ = λ`, and the eigenvector `k + ⟪u, A k⟫ / (‖u‖² (μ - λ)) • u` of `A` otherwise. -/
theorem hasEigenvalue_of_hasEigenvalue_compression_orthogonal_span_singleton {A : E →L[𝕜] E}
    {u : E} {lam μ : 𝕜} (hu : u ≠ 0) (hAu : A u = lam • u)
    (hμ : Module.End.HasEigenvalue
      (A.compression (𝕜 ∙ u)ᗮ.subtypeL : Module.End 𝕜 (𝕜 ∙ u)ᗮ) μ) :
    Module.End.HasEigenvalue (A : Module.End 𝕜 E) μ := by
  set K := (𝕜 ∙ u)ᗮ
  obtain ⟨k, hk, hk0⟩ := hμ.exists_hasEigenvector
  have hQk : K.orthogonalProjectionOnto (A k) = μ • k := by
    rw [← Module.End.mem_eigenspace_iff.mp hk]
    simp [K, Submodule.adjoint_subtypeL]
  -- Splitting `A k` along `𝕜 u ⊕ K`.
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((𝕜 ∙ u).starProjection_apply_mem (A k))
  have hAk : A k = b • u + μ • (k : E) := by
    conv_lhs => rw [← (𝕜 ∙ u).starProjection_add_starProjection_orthogonal (A k)]
    rw [← hb, Submodule.starProjection_apply, hQk, Submodule.coe_smul]
  by_cases hμl : μ = lam
  · subst hμl
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAu, hu⟩
  -- Otherwise `k + b / (μ - λ) • u` is an eigenvector of `A` with eigenvalue `μ`.
  have hne : μ - lam ≠ 0 := sub_ne_zero.mpr hμl
  set z : E := (k : E) + (b / (μ - lam)) • u
  have hAz : A z = μ • z := by
    simp only [z, map_add, map_smul, hAk, hAu, smul_add, smul_smul]
    have : b + b / (μ - lam) * lam = μ * (b / (μ - lam)) := by
      field_simp
      ring
    rw [← this, add_smul]
    abel
  have hz0 : z ≠ 0 := by
    intro hz
    apply hk0
    have := congrArg K.orthogonalProjectionOnto hz
    rwa [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
      add_zero, map_zero] at this
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAz, hz0⟩

end ContinuousLinearMap

namespace Submodule

section Norm

open ContinuousLinearMap

variable (S : Submodule 𝕜 E) [CompleteSpace S]

/-- Compressing the identity to a complete subspace gives its identity operator. -/
@[simp]
theorem compression_one_subtypeL : (1 : E →L[𝕜] E).compression S.subtypeL = 1 := by
  simpa only [S.subtypeₗᵢ_toContinuousLinearMap] using compression_one S.subtypeₗᵢ

/-- Compressing to a complete subspace does not increase the operator norm. -/
theorem norm_compression_subtypeL_le (A : E →L[𝕜] E) :
    ‖A.compression S.subtypeL‖ ≤ ‖A‖ := by
  simpa only [S.subtypeₗᵢ_toContinuousLinearMap] using
    A.norm_compression_toContinuousLinearMap_le S.subtypeₗᵢ

/-- The operator-norm distance to the identity does not increase under compression to a subspace. -/
theorem norm_compression_subtypeL_sub_one_le (A : E →L[𝕜] E) :
    ‖A.compression S.subtypeL - 1‖ ≤ ‖A - 1‖ := by
  simpa only [S.subtypeₗᵢ_toContinuousLinearMap] using
    A.norm_compression_toContinuousLinearMap_sub_one_le S.subtypeₗᵢ

/-- The compression of an operator at distance less than one from the identity is invertible. -/
theorem isInvertible_compression_subtypeL_of_norm_sub_one_lt_one
    {A : E →L[𝕜] E} (hA : ‖A - 1‖ < 1) : (A.compression S.subtypeL).IsInvertible := by
  simpa only [S.subtypeₗᵢ_toContinuousLinearMap] using
    S.subtypeₗᵢ.isInvertible_compression_of_norm_sub_one_lt_one hA

/-- The Neumann bound for the inverse of a compression close to the identity. -/
theorem norm_inverse_compression_subtypeL_le_of_norm_sub_one_lt_one
    {A : E →L[𝕜] E} (hA : ‖A - 1‖ < 1) :
    ‖(A.compression S.subtypeL).inverse‖ ≤ (1 - ‖A - 1‖)⁻¹ := by
  simpa only [S.subtypeₗᵢ_toContinuousLinearMap] using
    S.subtypeₗᵢ.norm_inverse_compression_le_of_norm_sub_one_lt_one hA

end Norm

/-- Restricting an operator to a subspace and projecting its values onto that subspace
does not increase its operator norm. -/
theorem norm_orthogonalCompression_le {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (Z : Submodule 𝕜 V) [Z.HasOrthogonalProjection] (A : V →L[𝕜] V) :
    ‖Z.orthogonalProjectionOnto ∘L A ∘L Z.subtypeL‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  change ‖Z.orthogonalProjectionOnto (A (z : V))‖ ≤ ‖A‖ * ‖z‖
  calc
    _ ≤ ‖Z.orthogonalProjectionOnto‖ * ‖A (z : V)‖ := Z.orthogonalProjectionOnto.le_opNorm _
    _ ≤ ‖A (z : V)‖ := mul_le_of_le_one_left (norm_nonneg _) Z.orthogonalProjectionOnto_norm_le
    _ ≤ ‖A‖ * ‖z‖ := A.le_opNorm (z : V)

/-- Compression of an ambient operator to `Z` by orthogonal projection. -/
def orthogonalCompression {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (Z : Submodule 𝕜 E) [Z.HasOrthogonalProjection]
    (U : Module.End 𝕜 E) : Module.End 𝕜 Z :=
  Z.orthogonalProjectionOnto.toLinearMap ∘ₗ U ∘ₗ Z.subtype

/-- A compression evaluates by projecting the ambient image. -/
@[simp]
theorem orthogonalCompression_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (Z : Submodule 𝕜 E) [Z.HasOrthogonalProjection]
    (U : Module.End 𝕜 E) (z : Z) :
    orthogonalCompression Z U z = Z.orthogonalProjectionOnto (U z) := by
  simp [orthogonalCompression]

/-- The matrix coefficients of algebraic compression are the ambient matrix coefficients
on vectors of the subspace. -/
theorem inner_orthogonalCompression_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (Z : Submodule 𝕜 E)
    [Z.HasOrthogonalProjection] (U : Module.End 𝕜 E) (x y : Z) :
    ⟪x, Z.orthogonalCompression U y⟫_𝕜 = ⟪(x : E), U y⟫_𝕜 := by
  simpa only [orthogonalCompression_apply, Submodule.coe_inner] using
    Z.inner_orthogonalProjectionOnto_eq_of_mem_left x (U y)

section OrthogonalCompression

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (Z : Submodule 𝕜 V)

section

variable [Z.HasOrthogonalProjection]

/-- Orthogonal compression is restriction to the subspace followed by the orthogonal projection. -/
theorem orthogonalCompression_def (U : Module.End 𝕜 V) :
    Z.orthogonalCompression U = Z.orthogonalProjectionOnto.toLinearMap ∘ₗ U ∘ₗ Z.subtype :=
  (rfl)

/-- Orthogonal compression preserves the zero endomorphism. -/
@[simp]
theorem orthogonalCompression_zero : Z.orthogonalCompression (0 : Module.End 𝕜 V) = 0 := by
  ext z
  simp

/-- Orthogonal compression preserves addition of endomorphisms. -/
@[simp]
theorem orthogonalCompression_add (U W : Module.End 𝕜 V) :
    Z.orthogonalCompression (U + W) = Z.orthogonalCompression U + Z.orthogonalCompression W := by
  ext z
  simp

/-- Orthogonal compression preserves subtraction of endomorphisms. -/
@[simp]
theorem orthogonalCompression_sub (U W : Module.End 𝕜 V) :
    Z.orthogonalCompression (U - W) = Z.orthogonalCompression U - Z.orthogonalCompression W := by
  ext z
  simp

/-- Orthogonal compression preserves scalar multiplication of an endomorphism. -/
@[simp]
theorem orthogonalCompression_smul (c : 𝕜) (U : Module.End 𝕜 V) :
    Z.orthogonalCompression (c • U) = c • Z.orthogonalCompression U := by
  ext z
  simp

/-- Orthogonal compression of the ambient identity is the identity on the subspace. -/
@[simp]
theorem orthogonalCompression_id :
    Z.orthogonalCompression (LinearMap.id : Module.End 𝕜 V) = LinearMap.id := by
  ext z
  simp [orthogonalProjectionOnto_mem_subspace_eq_self]

end

/-- On a complete subspace of a Hilbert space, orthogonal compression of a continuous operator
agrees with compression along the subspace inclusion. -/
theorem orthogonalCompression_eq_compression [CompleteSpace V] [CompleteSpace Z]
    (U : V →L[𝕜] V) :
    Z.orthogonalCompression U.toLinearMap = (U.compression Z.subtypeL).toLinearMap := by
  ext z
  simp [adjoint_subtypeL]

end OrthogonalCompression

/-- If a family of linear isometries `U` commutes with `M : X →L[𝕜] X` and eventually along a
non-trivial filter `l` shifts every vector of a dense set `s` into `H`, then compressing `M` to `H`
does not decrease its operator norm: `‖M‖ ≤ ‖H.orthogonalProjectionOnto ∘L M ∘L H.subtypeL‖`. -/
theorem norm_le_norm_orthogonalProjectionOnto_comp_comp_subtypeL
    {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (H : Submodule 𝕜 X) [H.HasOrthogonalProjection] (M : X →L[𝕜] X)
    {l : Filter ι} [l.NeBot] (U : ι → X →ₗᵢ[𝕜] X) {s : Set X} (hs : Dense s)
    (hshift : ∀ g ∈ s, ∀ᶠ i in l, U i g ∈ H) (hcomm : ∀ i g, M (U i g) = U i (M g)) :
    ‖M‖ ≤ ‖H.orthogonalProjectionOnto ∘L M ∘L H.subtypeL‖ := by
  set T := H.orthogonalProjectionOnto ∘L M ∘L H.subtypeL
  have hbound : ∀ p : X × X, ‖⟪p.1, M p.2⟫_𝕜‖ ≤ ‖T‖ * ‖p.1‖ * ‖p.2‖ :=
    (hs.prod hs).induction (fun ⟨f, g⟩ ⟨hf, hg⟩ ↦ by
      obtain ⟨i, hfi, hgi⟩ := ((hshift f hf).and (hshift g hg)).exists
      have hinner : ⟪f, M g⟫_𝕜 = ⟪(⟨U i f, hfi⟩ : ↥H), T ⟨U i g, hgi⟩⟫_𝕜 := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          H.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.coe_mk, H.subtypeL_apply,
          hcomm i g, (U i).inner_map_map]
      calc ‖⟪f, M g⟫_𝕜‖ ≤ ‖(⟨U i f, hfi⟩ : ↥H)‖ * (‖T‖ * ‖(⟨U i g, hgi⟩ : ↥H)‖) := by
            rw [hinner]; exact (norm_inner_le_norm _ _).trans (by gcongr; exact T.le_opNorm _)
        _ = ‖T‖ * ‖f‖ * ‖g‖ := by
            rw [← Submodule.norm_coe, ← Submodule.norm_coe, Submodule.coe_mk, Submodule.coe_mk,
              (U i).norm_map, (U i).norm_map]; ring)
      (isClosed_le (by fun_prop) (by fun_prop))
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg T) fun x y hx hy ↦ ?_
  calc RCLike.re ⟪M x, y⟫_𝕜 ≤ ‖⟪M x, y⟫_𝕜‖ := RCLike.re_le_norm _
    _ = ‖⟪y, M x⟫_𝕜‖ := norm_inner_symm _ _
    _ ≤ ‖T‖ := by simpa only [hx, hy, mul_one] using hbound (y, x)

end Submodule

namespace TauCeti

/-- If a star-preserving family `π` of operators on `E` and an operator `X : F →L[𝕜] E` have dense
linear span `{π a (X ξ)}`, then any operator `T` commuting with every `π a` is uniquely determined
by the compressions `a ↦ (T ∘L π a).compression X`. -/
theorem eq_of_commute_of_compression_comp_eq {A G : Type*} [Star A]
    [FunLike G A (E →L[𝕜] E)] [StarHomClass G A (E →L[𝕜] E)] (π : G) (X : F →L[𝕜] E)
    (hmin :
      (Submodule.span 𝕜 {x : E | ∃ (a : A) (ξ : F), x = π a (X ξ)}).topologicalClosure = ⊤)
    {T₁ T₂ : E →L[𝕜] E} (hcomm₁ : ∀ a, Commute T₁ (π a)) (hcomm₂ : ∀ a, Commute T₂ (π a))
    (heq : ∀ a, (T₁ ∘L π a).compression X = (T₂ ∘L π a).compression X) : T₁ = T₂ := by
  have hdense : Dense (Submodule.span 𝕜 {x : E | ∃ (a : A) (ξ : F), x = π a (X ξ)} : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 hmin
  have hX (ξ : F) : T₁.adjoint (X ξ) = T₂.adjoint (X ξ) := by
    refine hdense.eq_of_inner_left_of_span ?_
    rintro _ ⟨a, η, rfl⟩
    simp only [ContinuousLinearMap.adjoint_inner_left]
    simpa only [ContinuousLinearMap.inner_compression_apply,
      ContinuousLinearMap.comp_apply] using congrArg (inner 𝕜 ξ) (DFunLike.congr_fun (heq a) η)
  have hadj_comm (T : E →L[𝕜] E) (hT : ∀ a, Commute T (π a)) (a : A) :
      Commute T.adjoint (π a) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, commute_star_comm, ← map_star]
    exact hT (star a)
  have hadj : T₁.adjoint = T₂.adjoint := by
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨a, ξ, rfl⟩
    rw [(hadj_comm T₁ hcomm₁ a).apply_apply, (hadj_comm T₂ hcomm₂ a).apply_apply, hX ξ]
  exact ContinuousLinearMap.adjoint.injective hadj

end TauCeti
