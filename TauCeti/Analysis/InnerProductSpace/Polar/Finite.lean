/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Gram.Factor
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# The canonical finite-dimensional polar factor

Every linear map `A` between finite-dimensional real or complex inner product spaces factors as
`A = U |A|`, where `|A|` is its positive modulus and `U` is a partial isometry. The canonical
factor `A.polarFactor` extends the isometric rule `|A| x ↦ A x` by zero on `ker A`. It has the
same kernel and range as `A`, and is the unique factor through the modulus that vanishes on
`ker A`. This normalization distinguishes it from unitary extensions of the polar factor.

The construction uses `ContinuousLinearMap.factorThru` and the finite-dimensional modulus;
it applies to rectangular maps, including maps with nontrivial kernel. Its initial space is
`(ker A)ᗮ` and its final space is `range A`.

Scaling `A` by `z` multiplies `U` by the phase `z / ‖z‖`; in particular positive real multiples
of `A` have the same polar factor and `-A` has polar factor `-U`. Since `U` is a partial isometry
with range `range A`, its singular values are `1`, repeated `rank A` times, followed by zeros.

The adjoint of the polar factor inverts it on the modulus, `U† A = |A|`, and conjugates the two
moduli into each other, `|A†| = A U† = U |A| U†`. Consequently the canonical polar factor of `A†`
is `U†`, and `A = |A†| U` is the left polar decomposition. When the source has dimension at most
that of the target, `U` agrees on `(ker A)ᗮ` with a linear isometry, and between spaces of the
same dimension with a linear isometric equivalence. It is itself a linear isometric equivalence
exactly when `A` is bijective.

The modulus and the polar factor are natural for isometries: `|W A| = |A|` and the polar factor of
`W A` is `W U` for an isometric embedding `W`; on the other side `|A K†| = K |A| K†` and the polar
factor of `A K†` is `U K†` for the adjoint `K†` of an isometric embedding `K`; and conjugating `A`
by a linear isometric equivalence conjugates `|A|` and `U`. A positive endomorphism is its own
modulus, so an injective one has the identity as polar factor. When an endomorphism `A` commutes
with `|A|`, for example when `A` is normal, its polar factor commutes with both `|A|` and `A`.

Functions of the modulus compose with the polar factor: for a real function `f` with `f 0 = 0`,
the map `Y = U f(|A|)` has source Gram operator `Y† Y = f²(|A|)`
(`LinearMap.adjoint_comp_self_polarFactor_comp_cfc`), because the projection `U† U` onto
`(ker A)ᗮ` fixes `f(|A|)`. Hence its modulus is `|f|(|A|)`
(`LinearMap.operatorAbs_polarFactor_comp_cfc`), and its polar factor is again `U` when `f` is
positive at the nonzero eigenvalues of `|A|` (`LinearMap.polarFactor_polarFactor_comp_cfc`).
For any real function `f` that does not vanish at the nonzero eigenvalues of `|A|`, the kernel of
`U f(|A|)` is the kernel of `A` (`LinearMap.ker_polarFactor_comp_cfc`).

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Theorem 7.3.1.
* J. B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990, §VI.3.
-/

public section

noncomputable section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The canonical polar partial isometry of a finite-dimensional linear map. It sends
`|A| x` to `A x` and vanishes on `ker A`. -/
def polarFactor (A : E →ₗ[𝕜] F) : E →ₗ[𝕜] F :=
  letI := FiniteDimensional.completeSpace 𝕜 E
  letI := FiniteDimensional.completeSpace 𝕜 F
  (A.toContinuousLinearMap.factorThru A.operatorAbs.toContinuousLinearMap).toLinearMap

/-- The polar factor as a bounded operator is the canonical factor through the modulus. -/
theorem toContinuousLinearMap_polarFactor (A : E →ₗ[𝕜] F) :
    let := FiniteDimensional.completeSpace 𝕜 E
    let := FiniteDimensional.completeSpace 𝕜 F
    A.polarFactor.toContinuousLinearMap =
      A.toContinuousLinearMap.factorThru A.operatorAbs.toContinuousLinearMap := by
  intros
  apply ContinuousLinearMap.coe_inj.mp
  simp [polarFactor]

/-- The polar factor carries the modulus of a vector to its image under the original map. -/
@[simp]
theorem polarFactor_operatorAbs_apply (A : E →ₗ[𝕜] F) (x : E) :
    A.polarFactor (A.operatorAbs x) = A x := by
  let := FiniteDimensional.completeSpace 𝕜 E
  let := FiniteDimensional.completeSpace 𝕜 F
  rw [← coe_toContinuousLinearMap A.polarFactor, A.toContinuousLinearMap_polarFactor]
  exact ContinuousLinearMap.factorThru_apply_apply
    (T := A.toContinuousLinearMap) (A := A.operatorAbs.toContinuousLinearMap)
    ⟨1, fun x ↦ by simp⟩ x

/-- **Finite-dimensional polar decomposition:** `A = U |A|` for its canonical polar factor. -/
@[simp]
theorem polarFactor_comp_operatorAbs (A : E →ₗ[𝕜] F) :
    A.polarFactor ∘ₗ A.operatorAbs = A :=
  LinearMap.ext (A.polarFactor_operatorAbs_apply)

/-- The polar factor vanishes on the kernel of the original map. -/
@[simp]
theorem polarFactor_apply_of_mem_ker (A : E →ₗ[𝕜] F) {x : E} (hx : x ∈ A.ker) :
    A.polarFactor x = 0 := by
  let := FiniteDimensional.completeSpace 𝕜 E
  let := FiniteDimensional.completeSpace 𝕜 F
  rw [← coe_toContinuousLinearMap A.polarFactor, A.toContinuousLinearMap_polarFactor]
  apply ContinuousLinearMap.factorThru_apply_of_mem_orthogonal
    (T := A.toContinuousLinearMap) (A := A.operatorAbs.toContinuousLinearMap)
  simpa using hx

/-- The canonical polar factor preserves norms on the initial space `(ker A)ᗮ`. -/
theorem norm_polarFactor_apply (A : E →ₗ[𝕜] F) {x : E} (hx : x ∈ A.kerᗮ) :
    ‖A.polarFactor x‖ = ‖x‖ := by
  rw [← A.range_operatorAbs] at hx
  obtain ⟨y, rfl⟩ := hx
  simp

/-- The canonical polar factor has exactly the same kernel as the original map. -/
@[simp]
theorem ker_polarFactor (A : E →ₗ[𝕜] F) : A.polarFactor.ker = A.ker := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := A.ker.exists_add_mem_mem_orthogonal x
    have hv₀ : A.polarFactor v = 0 := by
      simpa [LinearMap.mem_ker, A.polarFactor_apply_of_mem_ker hu] using hx
    have hvnorm := A.norm_polarFactor_apply hv
    rw [hv₀, norm_zero] at hvnorm
    simpa [norm_eq_zero.mp hvnorm.symm] using hu
  · intro x hx
    exact A.polarFactor_apply_of_mem_ker hx

/-- The canonical polar factor is a partial isometry. -/
@[simp]
theorem isPartialIsometry_polarFactor (A : E →ₗ[𝕜] F) : A.polarFactor.IsPartialIsometry := by
  rw [isPartialIsometry_iff_norm_map, A.ker_polarFactor]
  exact fun _ hx ↦ A.norm_polarFactor_apply hx

/-- The canonical polar factor has exactly the same range as the original map. -/
@[simp]
theorem range_polarFactor (A : E →ₗ[𝕜] F) : A.polarFactor.range = A.range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := A.ker.exists_add_mem_mem_orthogonal x
    rw [← A.range_operatorAbs] at hv
    obtain ⟨y, rfl⟩ := hv
    simp only [map_add, A.polarFactor_apply_of_mem_ker hu,
      A.polarFactor_operatorAbs_apply, zero_add]
    exact ⟨y, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨A.operatorAbs x, A.polarFactor_operatorAbs_apply x⟩

/-- The singular values of the canonical polar factor are `1`, repeated `rank A` times, followed
by zeros. -/
theorem singularValues_polarFactor (A : E →ₗ[𝕜] F) (i : ℕ) :
    A.polarFactor.singularValues i = if i < Module.finrank 𝕜 A.range then 1 else 0 := by
  rw [A.isPartialIsometry_polarFactor.singularValues_eq, A.range_polarFactor]

/-- Factoring a map through its modulus is equivalent to agreeing with its polar factor
on the orthogonal complement of its kernel. -/
theorem comp_operatorAbs_eq_iff_eqOn_polarFactor (A : E →ₗ[𝕜] F) (D : E →ₗ[𝕜] F) :
    D ∘ₗ A.operatorAbs = A ↔ Set.EqOn D A.polarFactor A.kerᗮ := by
  rw [← A.range_operatorAbs]
  constructor
  · rintro h _ ⟨x, rfl⟩
    rw [A.polarFactor_operatorAbs_apply, ← comp_apply, h]
  · intro h
    ext x
    exact (h (mem_range_self _ x)).trans (A.polarFactor_operatorAbs_apply x)

/-- Extending a map from the kernel into the orthogonal complement of the range by zero
gives a map fixed by the normal-part projection of the polar factor. -/
theorem normalPart_polarFactor_subtype_comp (A : E →ₗ[𝕜] F)
    (T : A.ker →ₗ[𝕜] (LinearMap.range A)ᗮ) :
    let B : E →ₗ[𝕜] F := (LinearMap.range A)ᗮ.subtype ∘ₗ T ∘ₗ
      A.ker.orthogonalProjectionOnto.toLinearMap
    A.polarFactor.normalPart B = B := by
  simp only [LinearMap.normalPart_def, A.range_polarFactor, A.ker_polarFactor]
  ext x
  simp only [comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply]
  rw [← A.ker.coe_orthogonalProjectionOnto_apply x,
    A.ker.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (LinearMap.range A)ᗮ.starProjection_mem_subspace_eq_self _

/-- The factorization through the modulus and vanishing on `ker A` characterize the canonical
polar factor, without assuming that the competing factor is a partial isometry. -/
theorem eq_polarFactor (A : E →ₗ[𝕜] F) {V : E →ₗ[𝕜] F}
    (hV : V ∘ₗ A.operatorAbs = A) (hV₀ : ∀ x ∈ A.ker, V x = 0) : V = A.polarFactor := by
  let := FiniteDimensional.completeSpace 𝕜 E
  let := FiniteDimensional.completeSpace 𝕜 F
  apply toContinuousLinearMap.injective
  rw [A.toContinuousLinearMap_polarFactor]
  apply ContinuousLinearMap.eq_factorThru
  · apply ContinuousLinearMap.coe_inj.mp
    simpa using hV
  · simpa using hV₀

/-- A map is the canonical polar factor exactly when it factors the original map through its
modulus and vanishes on its kernel. -/
theorem eq_polarFactor_iff (A : E →ₗ[𝕜] F) {V : E →ₗ[𝕜] F} :
    V = A.polarFactor ↔ V ∘ₗ A.operatorAbs = A ∧ ∀ x ∈ A.ker, V x = 0 := by
  constructor
  · rintro rfl
    exact ⟨A.polarFactor_comp_operatorAbs, fun _ hx ↦ A.polarFactor_apply_of_mem_ker hx⟩
  · rintro ⟨hV, hV₀⟩
    exact A.eq_polarFactor hV hV₀

/-- The canonical polar factor of the zero map is zero. -/
@[simp]
theorem polarFactor_zero : (0 : E →ₗ[𝕜] F).polarFactor = 0 := by
  ext x
  exact (0 : E →ₗ[𝕜] F).polarFactor_apply_of_mem_ker (by simp)

/-- The canonical polar factor of an injective positive endomorphism is the identity. -/
theorem IsPositive.polarFactor_eq_id {S : E →ₗ[𝕜] E} (hS : S.IsPositive)
    (hS₀ : Function.Injective S) : S.polarFactor = LinearMap.id := by
  refine (S.eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [hS.operatorAbs_eq, id_comp]
  · exact hS₀ (hx.trans S.map_zero.symm)

/-- Scaling a map by `z` scales its canonical polar factor by the phase `z / ‖z‖`, which is `0`
when `z = 0`. -/
@[simp]
theorem polarFactor_smul (z : 𝕜) (A : E →ₗ[𝕜] F) :
    (z • A).polarFactor = (z / ‖z‖ : 𝕜) • A.polarFactor := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  refine ((z • A).eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [operatorAbs_smul, smul_comp, comp_smul, polarFactor_comp_operatorAbs, smul_smul,
      div_mul_cancel₀ _ (by simpa using hz)]
  · have hx' : x ∈ A.ker := by simpa [hz] using hx
    simp [A.polarFactor_apply_of_mem_ker hx']

/-- A positive real multiple of a map has the same canonical polar factor. -/
theorem polarFactor_ofReal_smul {c : ℝ} (hc : 0 < c) (A : E →ₗ[𝕜] F) :
    ((c : 𝕜) • A).polarFactor = A.polarFactor := by
  simp [abs_of_pos hc, hc.ne']

/-- If every singular value of `A` is at most `r`, then `r⁻¹ A` has the same canonical polar
factor as `A`. -/
theorem polarFactor_ofReal_inv_smul {r : ℝ} {A : E →ₗ[𝕜] F}
    (hr : ∀ i, A.singularValues i ≤ r) :
    (((r⁻¹ : ℝ) : 𝕜) • A).polarFactor = A.polarFactor := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (A.singularValues_eq_zero_iff.not.2 hA)
  exact A.polarFactor_ofReal_smul (inv_pos.2 (((A.singularValues_nonneg i).lt_of_ne' hi).trans_le
    (hr i)))

/-- The canonical polar factor of `-A` is the negative of that of `A`. -/
@[simp]
theorem polarFactor_neg (A : E →ₗ[𝕜] F) : (-A).polarFactor = -A.polarFactor := by
  simpa using polarFactor_smul (-1 : 𝕜) A

/-! ### The adjoint of the polar factor -/

/-- The adjoint of the canonical polar factor carries the image of a vector back to its
modulus: `U† (A x) = |A| x`. -/
@[simp]
theorem adjoint_polarFactor_apply_apply (A : E →ₗ[𝕜] F) (x : E) :
    A.polarFactor.adjoint (A x) = A.operatorAbs x := by
  let := FiniteDimensional.completeSpace 𝕜 E
  let := FiniteDimensional.completeSpace 𝕜 F
  have h := ContinuousLinearMap.adjoint_factorThru_comp
    (T := A.toContinuousLinearMap) (A := A.operatorAbs.toContinuousLinearMap) (by simp)
  rw [← A.toContinuousLinearMap_polarFactor] at h
  simpa [adjoint_eq_toCLM_adjoint] using congr($h x)

/-- The adjoint of the canonical polar factor carries the original map back to its modulus:
`U† A = |A|`. -/
@[simp]
theorem adjoint_polarFactor_comp (A : E →ₗ[𝕜] F) :
    A.polarFactor.adjoint ∘ₗ A = A.operatorAbs :=
  LinearMap.ext A.adjoint_polarFactor_apply_apply

/-- The adjoint of the polar decomposition: `A† = |A| U†`. -/
@[simp]
theorem operatorAbs_comp_adjoint_polarFactor (A : E →ₗ[𝕜] F) :
    A.operatorAbs ∘ₗ A.polarFactor.adjoint = A.adjoint := by
  conv_rhs => rw [← A.polarFactor_comp_operatorAbs]
  rw [adjoint_comp, A.isPositive_operatorAbs.adjoint_eq]

/-- The adjoint of the polar decomposition, applied to a vector: `|A| (U† y) = A† y`. -/
@[simp]
theorem operatorAbs_apply_adjoint_polarFactor_apply (A : E →ₗ[𝕜] F) (y : F) :
    A.operatorAbs (A.polarFactor.adjoint y) = A.adjoint y :=
  LinearMap.congr_fun A.operatorAbs_comp_adjoint_polarFactor y

/-- The modulus of the adjoint is the original map composed with the adjoint of its canonical
polar factor: `|A†| = A U†`, equivalently `|A†| = U |A| U†`. -/
theorem operatorAbs_adjoint (A : E →ₗ[𝕜] F) :
    A.adjoint.operatorAbs = A ∘ₗ A.polarFactor.adjoint := by
  symm
  refine IsPositive.eq_operatorAbs ?_ ?_
  · have h : A ∘ₗ A.polarFactor.adjoint =
        A.polarFactor ∘ₗ A.operatorAbs ∘ₗ A.polarFactor.adjoint := by
      rw [← comp_assoc, polarFactor_comp_operatorAbs]
    rw [h]
    exact A.isPositive_operatorAbs.conj_adjoint A.polarFactor
  · rw [adjoint_adjoint, comp_assoc, ← comp_assoc A.polarFactor.adjoint,
      adjoint_polarFactor_comp, operatorAbs_comp_adjoint_polarFactor]

/-- The canonical polar factor of the adjoint is the adjoint of the canonical polar factor. -/
@[simp]
theorem polarFactor_adjoint (A : E →ₗ[𝕜] F) : A.adjoint.polarFactor = A.polarFactor.adjoint := by
  symm
  refine A.adjoint.eq_polarFactor ?_ fun y hy ↦ ?_
  · rw [operatorAbs_adjoint, ← comp_assoc, adjoint_polarFactor_comp,
      operatorAbs_comp_adjoint_polarFactor]
  · -- `ker U† = (range U)ᗮ = (range A)ᗮ = ker A†`.
    have hy' : y ∈ A.polarFactor.adjoint.ker := by
      rwa [← orthogonal_range, range_polarFactor, orthogonal_range]
    exact mem_ker.mp hy'

/-- The polar decomposition of the adjoint, in terms of the adjoint of the polar factor:
`A† = U† |A†|`. -/
@[simp]
theorem adjoint_polarFactor_comp_operatorAbs_adjoint (A : E →ₗ[𝕜] F) :
    A.polarFactor.adjoint ∘ₗ A.adjoint.operatorAbs = A.adjoint := by
  rw [← polarFactor_adjoint, polarFactor_comp_operatorAbs]

/-- The polar decomposition of the adjoint, applied to a vector: `U† (|A†| y) = A† y`. -/
@[simp]
theorem adjoint_polarFactor_apply_operatorAbs_adjoint_apply (A : E →ₗ[𝕜] F) (y : F) :
    A.polarFactor.adjoint (A.adjoint.operatorAbs y) = A.adjoint y :=
  LinearMap.congr_fun A.adjoint_polarFactor_comp_operatorAbs_adjoint y

/-- The adjoint of the canonical polar factor has the same kernel as the adjoint. -/
@[simp]
theorem ker_adjoint_polarFactor (A : E →ₗ[𝕜] F) : A.polarFactor.adjoint.ker = A.adjoint.ker := by
  rw [← polarFactor_adjoint, ker_polarFactor]

/-- The adjoint of the canonical polar factor has the same range as the adjoint. -/
@[simp]
theorem range_adjoint_polarFactor (A : E →ₗ[𝕜] F) :
    A.polarFactor.adjoint.range = A.adjoint.range := by
  rw [← polarFactor_adjoint, range_polarFactor]

/-- **Left polar decomposition:** `A = |A†| U` for the canonical polar factor `U` of `A`. -/
@[simp]
theorem operatorAbs_adjoint_comp_polarFactor (A : E →ₗ[𝕜] F) :
    A.adjoint.operatorAbs ∘ₗ A.polarFactor = A := by
  have h := congrArg adjoint A.adjoint.polarFactor_comp_operatorAbs
  rwa [polarFactor_adjoint, adjoint_comp, adjoint_adjoint, adjoint_adjoint,
    A.adjoint.isPositive_operatorAbs.adjoint_eq] at h

/-- The left polar decomposition, applied to a vector: `|A†| (U x) = A x`. -/
@[simp]
theorem operatorAbs_adjoint_apply_polarFactor_apply (A : E →ₗ[𝕜] F) (x : E) :
    A.adjoint.operatorAbs (A.polarFactor x) = A x :=
  LinearMap.congr_fun A.operatorAbs_adjoint_comp_polarFactor x

/-! ### Commutation with the modulus -/

/-- If an endomorphism commutes with its modulus, for example a normal one
(`LinearMap.commute_operatorAbs`), then so does its canonical polar factor. -/
theorem commute_polarFactor_operatorAbs_of_commute {A : E →ₗ[𝕜] E}
    (h : Commute A A.operatorAbs) : Commute A.polarFactor A.operatorAbs := by
  -- Check `U |A| = |A| U` separately on `ker A`, where both sides vanish, and on
  -- `(ker A)ᗮ = range |A|`, where both sides send `|A| y` to `A |A| y = |A| A y`.
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := A.ker.exists_add_mem_mem_orthogonal x
  rw [← A.range_operatorAbs] at hv
  obtain ⟨y, rfl⟩ := hv
  have hu' : A.operatorAbs u = 0 := by rwa [← mem_ker, ker_operatorAbs]
  simp only [mul_apply_eq_comp, map_add, hu', A.polarFactor_apply_of_mem_ker hu, map_zero,
    zero_add, polarFactor_operatorAbs_apply]
  exact LinearMap.congr_fun h.eq y

/-- If an endomorphism commutes with its modulus, for example a normal one
(`LinearMap.commute_operatorAbs`), then it commutes with its canonical polar factor. -/
theorem commute_polarFactor_of_commute {A : E →ₗ[𝕜] E} (h : Commute A A.operatorAbs) :
    Commute A.polarFactor A := by
  have hA : A.polarFactor * A.operatorAbs = A := A.polarFactor_comp_operatorAbs
  simpa only [hA] using (Commute.refl A.polarFactor).mul_right
    (commute_polarFactor_operatorAbs_of_commute h)

/-! ### Isometric changes of coordinates -/

section Isometry

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- Composing with an isometric embedding on the left does not change the modulus:
`|W A| = |A|`. -/
@[simp]
theorem operatorAbs_linearIsometry_comp (W : F →ₗᵢ[𝕜] G) (A : E →ₗ[𝕜] F) :
    (W.toLinearMap ∘ₗ A).operatorAbs = A.operatorAbs := by
  refine (IsPositive.eq_operatorAbs A.isPositive_operatorAbs ?_).symm
  rw [operatorAbs_sq, adjoint_comp, comp_assoc, ← comp_assoc A, LinearIsometry.adjoint_comp_self',
    id_comp]

/-- Composing with the adjoint `K†` of an isometric embedding `K` on the right conjugates the
modulus: `|A K†| = K |A| K†`. -/
theorem operatorAbs_comp_adjoint_linearIsometry (A : F →ₗ[𝕜] G) (K : F →ₗᵢ[𝕜] E) :
    (A ∘ₗ adjoint K.toLinearMap).operatorAbs =
      K.toLinearMap ∘ₗ A.operatorAbs ∘ₗ adjoint K.toLinearMap := by
  refine (IsPositive.eq_operatorAbs (A.isPositive_operatorAbs.conj_adjoint K.toLinearMap) ?_).symm
  ext x
  have hA := LinearMap.congr_fun A.operatorAbs_sq (adjoint K.toLinearMap x)
  simp only [comp_apply] at hA
  simp [hA]

/-- Composing with a linear isometric equivalence on the right conjugates the modulus:
`|A e| = e⁻¹ |A| e`. -/
theorem operatorAbs_comp_linearIsometryEquiv (A : F →ₗ[𝕜] G) (e : E ≃ₗᵢ[𝕜] F) :
    (A ∘ₗ e.toLinearMap).operatorAbs = e.symm.toLinearMap ∘ₗ A.operatorAbs ∘ₗ e.toLinearMap := by
  have he : adjoint e.symm.toLinearIsometry.toLinearMap = e.toLinearMap :=
    e.symm.adjoint_toLinearMap_eq_symm
  rw [← he]
  exact A.operatorAbs_comp_adjoint_linearIsometry e.symm.toLinearIsometry

/-- Composing with an isometric embedding on the left composes the canonical polar factor:
the polar factor of `W A` is `W U`. -/
@[simp]
theorem polarFactor_linearIsometry_comp (W : F →ₗᵢ[𝕜] G) (A : E →ₗ[𝕜] F) :
    (W.toLinearMap ∘ₗ A).polarFactor = W.toLinearMap ∘ₗ A.polarFactor := by
  refine ((W.toLinearMap ∘ₗ A).eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [operatorAbs_linearIsometry_comp, comp_assoc, polarFactor_comp_operatorAbs]
  · have hx' : A x = 0 := W.injective (by simpa using hx)
    simp [A.polarFactor_apply_of_mem_ker hx']

/-- A linear isometry is its own canonical polar factor. -/
@[simp]
theorem polarFactor_linearIsometry (W : F →ₗᵢ[𝕜] G) :
    W.toLinearMap.polarFactor = W.toLinearMap := by
  have h := polarFactor_linearIsometry_comp W LinearMap.id
  rwa [comp_id, isPositive_id.polarFactor_eq_id Function.injective_id, comp_id] at h

/-- A linear isometric equivalence is its own canonical polar factor. -/
@[simp]
theorem polarFactor_linearIsometryEquiv (e : F ≃ₗᵢ[𝕜] G) :
    (e : F →ₗ[𝕜] G).polarFactor = e :=
  polarFactor_linearIsometry e.toLinearIsometry

/-- Composing with the adjoint `K†` of an isometric embedding `K` on the right composes the
canonical polar factor: the polar factor of `A K†` is `U K†`. -/
@[simp]
theorem polarFactor_comp_adjoint_linearIsometry (A : F →ₗ[𝕜] G) (K : F →ₗᵢ[𝕜] E) :
    (A ∘ₗ adjoint K.toLinearMap).polarFactor = A.polarFactor ∘ₗ adjoint K.toLinearMap := by
  refine ((A ∘ₗ adjoint K.toLinearMap).eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · ext x
    simp [operatorAbs_comp_adjoint_linearIsometry]
  · exact A.polarFactor_apply_of_mem_ker hx

/-- Composing with a linear isometric equivalence on the right composes the canonical polar
factor: the polar factor of `A e` is `U e`. -/
@[simp]
theorem polarFactor_comp_linearIsometryEquiv (A : F →ₗ[𝕜] G) (e : E ≃ₗᵢ[𝕜] F) :
    (A ∘ₗ e.toLinearMap).polarFactor = A.polarFactor ∘ₗ e.toLinearMap := by
  have he : adjoint e.symm.toLinearIsometry.toLinearMap = e.toLinearMap :=
    e.symm.adjoint_toLinearMap_eq_symm
  rw [← he]
  exact A.polarFactor_comp_adjoint_linearIsometry e.symm.toLinearIsometry

/-- The modulus is natural under conjugation by a linear isometric equivalence. -/
theorem operatorAbs_conj (e : E ≃ₗᵢ[𝕜] F) (T : E →ₗ[𝕜] E) :
    (e.toLinearEquiv.conj T).operatorAbs = e.toLinearEquiv.conj T.operatorAbs := by
  have h := operatorAbs_comp_linearIsometryEquiv (e.toLinearIsometry.toLinearMap ∘ₗ T) e.symm
  -- `operatorAbs_linearIsometry_comp` reaches `e` through `e.toLinearIsometry.toLinearMap`, while
  -- `conj` uses the coercion of `e.toLinearEquiv`. Both are by definition the underlying linear
  -- map of `e`, and Mathlib states no lemma relating these two projections, so `rfl` aligns them.
  rw [operatorAbs_linearIsometry_comp, LinearIsometryEquiv.symm_symm,
    show e.toLinearIsometry.toLinearMap = e.toLinearEquiv from rfl] at h
  rw [LinearEquiv.conj_apply, LinearEquiv.conj_apply, ← LinearIsometryEquiv.toLinearEquiv_symm,
    h, comp_assoc]

/-- The canonical polar factor is natural under conjugation by a linear isometric equivalence. -/
theorem polarFactor_conj (e : E ≃ₗᵢ[𝕜] F) (T : E →ₗ[𝕜] E) :
    (e.toLinearEquiv.conj T).polarFactor = e.toLinearEquiv.conj T.polarFactor := by
  have h := polarFactor_comp_linearIsometryEquiv (e.toLinearIsometry.toLinearMap ∘ₗ T) e.symm
  -- As in `operatorAbs_conj`, `rfl` identifies the two definitionally equal projections of `e`.
  rw [polarFactor_linearIsometry_comp,
    show e.toLinearIsometry.toLinearMap = e.toLinearEquiv from rfl] at h
  rw [LinearEquiv.conj_apply, LinearEquiv.conj_apply, ← LinearIsometryEquiv.toLinearEquiv_symm,
    h, comp_assoc]

end Isometry

/-! ### Unitary extensions -/

/-- **Unitary extension of the polar factor.** Between spaces of the same dimension, the canonical
polar factor agrees on its initial space `(ker A)ᗮ` with a linear isometric equivalence. -/
theorem exists_linearIsometryEquiv_eqOn_polarFactor (A : E →ₗ[𝕜] F)
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 F) :
    ∃ U : E ≃ₗᵢ[𝕜] F, Set.EqOn U A.polarFactor A.kerᗮ := by
  let e : F ≃ₗᵢ[𝕜] E := (stdOrthonormalBasis 𝕜 F).equiv (stdOrthonormalBasis 𝕜 E) (finCongr h.symm)
  let L : A.kerᗮ →ₗᵢ[𝕜] E :=
    { toLinearMap := e.toLinearMap ∘ₗ A.polarFactor ∘ₗ A.kerᗮ.subtype
      norm_map' := fun x ↦ by simp [A.norm_polarFactor_apply x.property] }
  refine ⟨(L.extend.toLinearIsometryEquiv rfl).trans e.symm, fun x hx ↦ ?_⟩
  have hL : L.extend x = e (A.polarFactor x) := L.extend_apply ⟨x, hx⟩
  simp [hL]

/-- **Invertible polar unitary.** Between spaces of the same dimension, the canonical polar
factor of an injective map is a linear isometric equivalence. -/
theorem exists_linearIsometryEquiv_eq_polarFactor {A : E →ₗ[𝕜] F} (hA : Function.Injective A)
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 F) :
    ∃ U : E ≃ₗᵢ[𝕜] F, (U : E →ₗ[𝕜] F) = A.polarFactor := by
  obtain ⟨U, hU⟩ := A.exists_linearIsometryEquiv_eqOn_polarFactor h
  exact ⟨U, LinearMap.ext fun x ↦ hU (by simp [ker_eq_bot.mpr hA])⟩

/-- The canonical polar factor is a linear isometric equivalence exactly when the map is
bijective. -/
theorem exists_linearIsometryEquiv_eq_polarFactor_iff {A : E →ₗ[𝕜] F} :
    (∃ U : E ≃ₗᵢ[𝕜] F, (U : E →ₗ[𝕜] F) = A.polarFactor) ↔ Function.Bijective A := by
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨?_, ?_⟩, fun hA ↦ ?_⟩
  · rw [← ker_eq_bot, ← A.ker_polarFactor, ← hU]
    exact ker_eq_bot.mpr U.injective
  · rw [← range_eq_top, ← A.range_polarFactor, ← hU]
    exact range_eq_top.mpr U.surjective
  · exact A.exists_linearIsometryEquiv_eq_polarFactor hA.1
      (LinearEquiv.ofBijective A hA).finrank_eq

/-- **Isometric extension of the polar factor.** If the source has dimension at most that of
the target, the canonical polar factor agrees on its initial space `(ker A)ᗮ` with a linear
isometry. -/
theorem exists_linearIsometry_eqOn_polarFactor (A : E →ₗ[𝕜] F)
    (h : Module.finrank 𝕜 E ≤ Module.finrank 𝕜 F) :
    ∃ W : E →ₗᵢ[𝕜] F, Set.EqOn W A.polarFactor A.kerᗮ := by
  -- Counting dimensions gives an isometry `j` from `ker A` into `(range A)ᗮ`.
  have hdim : Module.finrank 𝕜 A.ker ≤ Fintype.card (Fin (Module.finrank 𝕜 (range A)ᗮ)) := by
    have h₁ := A.finrank_range_add_finrank_ker
    have h₂ := (range A).finrank_add_finrank_orthogonal
    rw [Fintype.card_fin]
    omega
  obtain ⟨j₀⟩ := EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 hdim
  let j : A.ker →ₗᵢ[𝕜] (range A)ᗮ :=
    (stdOrthonormalBasis 𝕜 (range A)ᗮ).repr.symm.toLinearIsometry.comp j₀
  -- The extension is the polar factor on `(ker A)ᗮ` and `j` on `ker A`; the two pieces have
  -- orthogonal ranges `range A` and `(range A)ᗮ`.
  let W₀ : E →ₗ[𝕜] F := A.polarFactor +
    (range A)ᗮ.subtype ∘ₗ j.toLinearMap ∘ₗ A.ker.orthogonalProjectionOnto.toLinearMap
  have hW₀ {u v : E} (hu : u ∈ A.ker) (hv : v ∈ A.kerᗮ) :
      W₀ (u + v) = A.polarFactor v + (j ⟨u, hu⟩ : F) := by
    have hP : A.ker.orthogonalProjectionOnto (u + v) = ⟨u, hu⟩ := by
      rw [map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv, add_zero]
      exact A.ker.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩
    simp [W₀, hP, A.polarFactor_apply_of_mem_ker hu]
  refine ⟨{ toLinearMap := W₀, norm_map' := fun x ↦ ?_ }, fun x hx ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := A.ker.exists_add_mem_mem_orthogonal x
    have hUv : A.polarFactor v ∈ range A := A.range_polarFactor ▸ mem_range_self _ v
    rw [hW₀ hu hv, ← mul_self_inj (norm_nonneg _) (norm_nonneg _),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (Submodule.inner_right_of_mem_orthogonal hUv (j ⟨u, hu⟩).property),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (Submodule.inner_right_of_mem_orthogonal hu hv)]
    have hj : ‖(j ⟨u, hu⟩ : F)‖ = ‖u‖ := j.norm_map _
    simp [A.norm_polarFactor_apply hv, hj, add_comm]
  · have h0 : (⟨0, A.ker.zero_mem⟩ : A.ker) = 0 := by simp
    simpa [h0] using hW₀ A.ker.zero_mem hx

/-! ### The polar factor and functions of the modulus -/

section FunctionOfModulus

open Module.End

variable (X : E →ₗ[𝕜] F) {f : ℝ → ℝ}

/-- The projection `U† U` onto `(ker X)ᗮ` fixes every function `f(|X|)` of the modulus with
`f 0 = 0`, whose range lies in `(ker X)ᗮ`. -/
theorem adjoint_polarFactor_comp_polarFactor_comp_cfc (hf : f 0 = 0) :
    X.polarFactor.adjoint ∘ₗ X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f =
      X.isSymmetric_operatorAbs.cfc f := by
  rw [X.isSymmetric_operatorAbs.cfc_eq_comp_cfc_div hf, ← comp_assoc _ X.operatorAbs X.polarFactor,
    polarFactor_comp_operatorAbs, ← comp_assoc, adjoint_polarFactor_comp]

/-- The source Gram operator of `U f(|X|)` is `f²(|X|)` when `f 0 = 0`. -/
theorem adjoint_comp_self_polarFactor_comp_cfc (hf : f 0 = 0) :
    (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f).adjoint ∘ₗ
        (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) =
      X.isSymmetric_operatorAbs.cfc (f ^ 2) := by
  rw [adjoint_comp, (X.isSymmetric_operatorAbs.isSymmetric_cfc f).adjoint_eq, comp_assoc,
    X.adjoint_polarFactor_comp_polarFactor_comp_cfc hf, ← mul_eq_comp, ← IsSymmetric.cfc_mul,
    sq]

/-- The modulus of `U f(|X|)` is `|f|(|X|)` when `f 0 = 0`. -/
theorem operatorAbs_polarFactor_comp_cfc (hf : f 0 = 0) :
    (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f).operatorAbs =
      X.isSymmetric_operatorAbs.cfc (fun t ↦ |f t|) := by
  refine (IsPositive.eq_operatorAbs
    (X.isSymmetric_operatorAbs.isPositive_cfc_iff.mpr fun _ _ ↦ abs_nonneg _) ?_).symm
  rw [X.adjoint_comp_self_polarFactor_comp_cfc hf, ← mul_eq_comp, ← IsSymmetric.cfc_mul]
  congr 1
  funext t
  simp [sq]

/-- If `f` does not vanish at any nonzero eigenvalue of `|X|`, then `U f(|X|)` has the same kernel
as `X`. The value `f 0` is arbitrary, because `U` vanishes on `ker X`. -/
theorem ker_polarFactor_comp_cfc
    (hne : ∀ μ : ℝ, HasEigenvalue X.operatorAbs (μ : 𝕜) → μ ≠ 0 → f μ ≠ 0) :
    ker (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) = ker X := by
  -- `ker U = ker |X|`, so `U f(|X|) x = 0` exactly when `f(|X|) (|X| x) = 0`.
  have hcomm : X.operatorAbs ∘ₗ X.isSymmetric_operatorAbs.cfc f =
      X.isSymmetric_operatorAbs.cfc f ∘ₗ X.operatorAbs :=
    (X.isSymmetric_operatorAbs.commute_cfc (Commute.refl _) f).eq
  -- `|X| = g(|X|) f(|X|) |X|` for `g t = (f t)⁻¹`, so `f(|X|)` is injective on the range of `|X|`.
  have hmod : X.isSymmetric_operatorAbs.cfc (fun t ↦ (f t)⁻¹) ∘ₗ
      X.isSymmetric_operatorAbs.cfc f ∘ₗ X.operatorAbs = X.operatorAbs := by
    have h := X.isSymmetric_operatorAbs.cfc_congr (f := (fun t ↦ (f t)⁻¹) * (f * fun t ↦ t))
      (g := fun t ↦ t) fun μ hμ ↦ ?_
    · rwa [IsSymmetric.cfc_mul, IsSymmetric.cfc_mul, IsSymmetric.cfc_id'] at h
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp
    · exact inv_mul_cancel_left₀ (hne μ hμ hμ0) μ
  rw [ker_comp, ker_polarFactor, ← ker_operatorAbs, ← ker_comp, hcomm]
  refine le_antisymm (fun x hx ↦ ?_) (ker_le_ker_comp _ _)
  rw [mem_ker] at hx ⊢
  rw [← hmod, comp_apply, hx, map_zero]

/-- If `f 0 = 0` and `f` is positive at every nonzero eigenvalue of `|X|`, then `U f(|X|)` has
the same canonical polar factor `U` as `X`. -/
theorem polarFactor_polarFactor_comp_cfc (hf : f 0 = 0)
    (hpos : ∀ μ : ℝ, HasEigenvalue X.operatorAbs (μ : 𝕜) → μ ≠ 0 → 0 < f μ) :
    (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f).polarFactor = X.polarFactor := by
  have habs : X.isSymmetric_operatorAbs.cfc (fun t ↦ |f t|) =
      X.isSymmetric_operatorAbs.cfc f := by
    refine X.isSymmetric_operatorAbs.cfc_congr fun μ hμ ↦ ?_
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp [hf]
    · exact abs_of_pos (hpos μ hμ hμ0)
  refine (eq_polarFactor _ ?_ fun x hx ↦ ?_).symm
  · rw [X.operatorAbs_polarFactor_comp_cfc hf, habs]
  · rw [X.ker_polarFactor_comp_cfc fun μ hμ hμ0 ↦ (hpos μ hμ hμ0).ne'] at hx
    exact X.polarFactor_apply_of_mem_ker hx

end FunctionOfModulus

end LinearMap
