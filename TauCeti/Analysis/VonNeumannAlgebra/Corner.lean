/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Compression
public import TauCeti.Analysis.InnerProductSpace.Projection.ExtendByZero
public import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.CentralSupport
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Corners and induced von Neumann algebras

Let `M` be a concrete von Neumann algebra on a Hilbert space `H` and `U ≤ H` a closed subspace
with orthogonal projection `p = U.starProjection`.

* If `p ∈ M`, the **corner** `M.corner U hU`, the algebra `pMp` acting on `U = pH` with identity
  `p`, is the von Neumann algebra on `U` of the compressions
  `U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL` of the elements `x ∈ M`. Equivalently, an
  operator `S` on `U` lies in it exactly when its extension by zero `U.extendByZero S` lies in `M`
  (`VonNeumannAlgebra.mem_corner_iff`).
* If `p ∈ M.commutant`, every element of `M` leaves `U` invariant, and restriction to `U` is a
  unital star homomorphism `M.inducedHom U hU`. Its range is the **induced** von Neumann algebra
  `M.induced U hU`, the algebra `Mp` acting on `U`.

The two constructions are commutants of each other:

* `VonNeumannAlgebra.commutant_corner`: `(pMp)' = M'p` on `U`;
* `VonNeumannAlgebra.commutant_induced`: `(Mp)' = pM'p` on `U` for `p ∈ M'`.

Restriction to `U` multiplies norms by the central support `z` of `p` in `M'`, in the sense that
`‖x|_U‖ = ‖x z‖` (`VonNeumannAlgebra.norm_inducedHom_apply`), so it is faithful on `M` exactly when
`z = 1` (`VonNeumannAlgebra.inducedHom_injective_iff`). Consequently corners and induced algebras
of a factor at nonzero subspaces are factors (`VonNeumannAlgebra.IsFactor.corner`,
`VonNeumannAlgebra.IsFactor.induced`).

These are the basic tools for comparing projections: they reduce statements about a projection of
`M` to statements about the von Neumann algebra it cuts out.

## Implementation notes

The identity `(Mp)' = pM'p`, and the fact that the corner is a von Neumann algebra, are elementary:
an operator `S` on `U` commutes with the restrictions of all `y ∈ M'` exactly when
`U.extendByZero S` commutes with every `y ∈ M'`, that is, lies in `M'' = M`
(`VonNeumannAlgebra.centralizer_image_commutant_eq_preimage_extendByZero`).

That the induced algebra is weakly closed is the substantial step. By the central-support kernel
theorem, restriction to `U` is injective on the C⋆-algebra `Mz`, hence isometric, so every element
of `Mp` of norm at most `1` is the restriction of an element of `M` of norm at most `1`. The unit
ball of `M` is weak operator compact and restriction to `U` is weak operator continuous, so the unit
ball of `Mp` is weak operator compact, and `Mp` is a von Neumann algebra by the compact-ball
criterion `StarSubalgebra.double_commutant_iff_isCompact_image_ofCLM_inter_closedBall`.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  Proposition 5.5.6.
* J. Dixmier, *Von Neumann Algebras*, Part I, Chapter 2, Section 1, Proposition 1.
-/

public section

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {U : Submodule ℂ H} [CompleteSpace U]

/-- The extensions by zero of the operators on `U` commuting with the compressions of all elements
of `M.commutant` are exactly the elements of `M`, when `U.starProjection ∈ M`. -/
theorem centralizer_image_commutant_eq_preimage_extendByZero (hU : U.starProjection ∈ M) :
    Set.centralizer
        ((fun y : H →L[ℂ] H ↦ U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) ''
          (M.commutant : Set (H →L[ℂ] H))) =
      U.extendByZero ⁻¹' (M : Set (H →L[ℂ] H)) := by
  ext S
  simp only [Set.mem_centralizer_iff, Set.forall_mem_image, Set.mem_preimage, SetLike.mem_coe]
  conv_rhs => rw [← M.commutant_commutant, mem_commutant_iff]
  refine forall₂_congr fun y hy ↦ ?_
  have hpy : Commute U.starProjection y := mem_commutant_iff.1 hy _ hU
  rw [← commute_iff_eq, ← commute_iff_eq]
  exact Commute.symm_iff.trans ((U.commute_extendByZero_iff_of_commute hpy S).symm.trans
    Commute.symm_iff)

/-! ### The corner `pMp` -/

/-- The **corner** `pMp` of a von Neumann algebra `M` at the projection `p = U.starProjection ∈ M`,
acting on `U`: the von Neumann algebra of the operators `S` on `U` whose extension by zero lies in
`M`, equivalently of the compressions `U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL` of the
elements `x ∈ M` (`VonNeumannAlgebra.mem_corner_iff_exists`). -/
def corner (M : VonNeumannAlgebra H) (U : Submodule ℂ H) [CompleteSpace U]
    (hU : U.starProjection ∈ M) : VonNeumannAlgebra U where
  toStarSubalgebra :=
    { M.toStarSubalgebra.toNonUnitalStarSubalgebra.comap U.extendByZero with
      one_mem' := by simpa using hU
      algebraMap_mem' := fun c ↦ by
        simpa [Algebra.algebraMap_eq_smul_one] using M.smul_mem hU c }
  centralizer_centralizer' := by
    have h := centralizer_image_commutant_eq_preimage_extendByZero hU
    -- The carrier is the preimage of `M` under `U.extendByZero`, up to unfolding `SetLike.coe`.
    exact (congrArg (fun S ↦ S.centralizer.centralizer) h.symm).trans
      ((Set.centralizer_centralizer_centralizer _).trans h)

/-- An operator on `U` lies in the corner `M.corner U hU` exactly when its extension by zero lies
in `M`. -/
@[simp]
theorem mem_corner_iff (hU : U.starProjection ∈ M) {S : U →L[ℂ] U} :
    S ∈ M.corner U hU ↔ U.extendByZero S ∈ M :=
  Iff.rfl

/-- The underlying set of the corner is the preimage of `M` under extension by zero. -/
theorem coe_corner (hU : U.starProjection ∈ M) :
    (M.corner U hU : Set (U →L[ℂ] U)) = U.extendByZero ⁻¹' (M : Set (H →L[ℂ] H)) :=
  (rfl)

/-- The compression to `U` of an element of `M` lies in the corner. -/
theorem orthogonalProjectionOnto_comp_comp_subtypeL_mem_corner (hU : U.starProjection ∈ M)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL ∈ M.corner U hU := by
  rw [mem_corner_iff, ← U.starProjection_mul_mul_starProjection_eq_extendByZero]
  exact mul_mem (mul_mem hU hx) hU

/-- The corner consists of the compressions to `U` of the elements of `M`. -/
theorem mem_corner_iff_exists (hU : U.starProjection ∈ M) {S : U →L[ℂ] U} :
    S ∈ M.corner U hU ↔ ∃ x ∈ M, U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL = S :=
  ⟨fun hS ↦ ⟨U.extendByZero S, hS, U.orthogonalProjectionOnto_comp_extendByZero_comp_subtypeL S⟩,
    fun ⟨_, hx, hxS⟩ ↦ hxS ▸ orthogonalProjectionOnto_comp_comp_subtypeL_mem_corner hU hx⟩

/-- The corner is the image of `M` under compression to `U`. -/
theorem coe_corner_eq_image (hU : U.starProjection ∈ M) :
    (M.corner U hU : Set (U →L[ℂ] U)) =
      (fun x : H →L[ℂ] H ↦ U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL) ''
        (M : Set (H →L[ℂ] H)) :=
  Set.ext fun _ ↦ mem_corner_iff_exists hU

/-- The corner is the commutant of the compressions to `U` of the elements of `M.commutant`. -/
theorem coe_corner_eq_centralizer (hU : U.starProjection ∈ M) :
    (M.corner U hU : Set (U →L[ℂ] U)) =
      Set.centralizer
        ((fun y : H →L[ℂ] H ↦ U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) ''
          (M.commutant : Set (H →L[ℂ] H))) :=
  (centralizer_image_commutant_eq_preimage_extendByZero hU).symm

/-! ### The induced algebra `Mp` -/

section Induced

/-- If `U.starProjection ∈ M.commutant`, every element of `M` leaves `U` invariant. -/
private theorem mapsTo_range_subtypeₗᵢ (hU : U.starProjection ∈ M.commutant) {x : H →L[ℂ] H}
    (hx : x ∈ M) : Set.MapsTo x (Set.range U.subtypeₗᵢ) (Set.range U.subtypeₗᵢ) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨_, Submodule.apply_mem_of_commute_starProjection
    (mem_commutant_iff.1 hU _ hx).symm u.property⟩, rfl⟩

variable (M) (U)

/-- Restriction of the elements of `M` to a subspace `U` whose projection lies in `M.commutant`,
as a unital star algebra homomorphism `M → B(U)`: the compression of the inclusion of `M` along
the inclusion of `U`. -/
def inducedHom (hU : U.starProjection ∈ M.commutant) :
    M.toStarSubalgebra →⋆ₐ[ℂ] (U →L[ℂ] U) :=
  M.toStarSubalgebra.subtype.compression U.subtypeₗᵢ fun x ↦ mapsTo_range_subtypeₗᵢ hU x.property

variable {M} {U}

/-- The restriction of `x ∈ M` to `U` is its compression `U.orthogonalProjectionOnto ∘L x ∘L
U.subtypeL`. -/
@[simp]
theorem inducedHom_apply (hU : U.starProjection ∈ M.commutant) (x : M.toStarSubalgebra) :
    M.inducedHom U hU x = U.orthogonalProjectionOnto ∘L (x : H →L[ℂ] H) ∘L U.subtypeL := by
  rw [inducedHom, StarAlgHom.compression_apply, ContinuousLinearMap.compression_def,
    Submodule.subtypeₗᵢ_toContinuousLinearMap, U.adjoint_subtypeL, StarSubalgebra.subtype_apply]

/-- The restriction of `x ∈ M` to `U` agrees with `x` on `U`. -/
theorem coe_inducedHom_apply_apply (hU : U.starProjection ∈ M.commutant) (x : M.toStarSubalgebra)
    (u : U) : (M.inducedHom U hU x u : H) = (x : H →L[ℂ] H) u :=
  StarAlgHom.apply_compression_apply M.toStarSubalgebra.subtype U.subtypeₗᵢ _ x u

/-- The extension by zero of the restriction of `x ∈ M` to `U` is `x * U.starProjection`. -/
theorem extendByZero_inducedHom_apply (hU : U.starProjection ∈ M.commutant)
    (x : M.toStarSubalgebra) :
    U.extendByZero (M.inducedHom U hU x) = (x : H →L[ℂ] H) * U.starProjection := by
  rw [inducedHom_apply]
  exact U.extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_mul_starProjection_of_commute
    (mem_commutant_iff.1 hU _ x.property).symm

/-- An element of `M` restricts to zero on `U` exactly when it vanishes on `U`. -/
theorem inducedHom_apply_eq_zero_iff (hU : U.starProjection ∈ M.commutant)
    (x : M.toStarSubalgebra) :
    M.inducedHom U hU x = 0 ↔ (x : H →L[ℂ] H) * U.starProjection = 0 := by
  rw [← extendByZero_inducedHom_apply, map_eq_zero_iff _ U.extendByZero_injective]

/-- Multiplying `x ∈ M` by the central support `z` of `U.starProjection` in `M.commutant` does not
change its restriction to `U`. -/
theorem inducedHom_mul_centralSupport (hU : U.starProjection ∈ M.commutant)
    (x : M.toStarSubalgebra) :
    M.inducedHom U hU (x * ⟨M.commutant.centralSupport U.starProjection, by
      simpa using M.commutant.centralSupport_mem_commutant U.starProjection⟩) =
      M.inducedHom U hU x := by
  refine U.extendByZero_injective ?_
  simp only [extendByZero_inducedHom_apply, MulMemClass.coe_mul, mul_assoc,
    centralSupport_mul_self]

/-- **Restriction to `U` is isometric on `Mz`.** The restriction to `U` of `x ∈ M` has the norm of
`x * z`, where `z` is the central support of `U.starProjection` in `M.commutant`. -/
theorem norm_inducedHom_apply (hU : U.starProjection ∈ M.commutant) (x : M.toStarSubalgebra) :
    ‖M.inducedHom U hU x‖ = ‖(x : H →L[ℂ] H) * M.commutant.centralSupport U.starProjection‖ := by
  set z := M.commutant.centralSupport U.starProjection with hz_def
  have hzM : z ∈ M := by simpa using M.commutant.centralSupport_mem_commutant U.starProjection
  have hzc : z ∈ M.commutant := M.commutant.centralSupport_mem _
  have hzz : z * z = z := (M.commutant.isStarProjection_centralSupport _).isIdempotentElem.eq
  have hzsa : star z = z := (M.commutant.isStarProjection_centralSupport _).isSelfAdjoint.star_eq
  -- The closed nonunital star subalgebra `Mz = {y ∈ M | y z = y}` of the C⋆-algebra `M`.
  let B : NonUnitalStarSubalgebra ℂ M.toStarSubalgebra :=
    { carrier := {y | (y : H →L[ℂ] H) * z = y}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, AddMemClass.coe_add, add_mul] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp
      mul_mem' := fun {a b} _ hb ↦ by
        simp only [Set.mem_ofPred_eq, MulMemClass.coe_mul, mul_assoc] at hb ⊢
        rw [hb]
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, SetLike.val_smul, smul_mul_assoc] at ha ⊢
        rw [ha]
      star_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, StarMemClass.coe_star] at ha ⊢
        calc star (a : H →L[ℂ] H) * z = z * star (a : H →L[ℂ] H) :=
              mem_commutant_iff.1 hzc _ (star_mem a.property)
          _ = star ((a : H →L[ℂ] H) * z) := by rw [star_mul, hzsa]
          _ = star (a : H →L[ℂ] H) := by rw [ha] }
  have : IsClosed (B : Set M.toStarSubalgebra) :=
    isClosed_eq (by fun_prop) continuous_subtypeVal
  let ψ : B →⋆ₙₐ[ℂ] (U →L[ℂ] U) :=
    (M.inducedHom U hU).toNonUnitalStarAlgHom.comp
      (NonUnitalStarSubalgebraClass.subtype B)
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun y hy ↦ ?_
    have hyp : ((y : M.toStarSubalgebra) : H →L[ℂ] H) * U.starProjection = 0 :=
      (inducedHom_apply_eq_zero_iff hU _).1 hy
    have hyM : ((y : M.toStarSubalgebra) : H →L[ℂ] H) ∈ M.commutant.commutant := by
      simp
    rw [commutant_mul_eq_zero_iff_mul_centralSupport_eq_zero hU hyM, ← hz_def, y.property] at hyp
    exact Subtype.ext (Subtype.ext hyp)
  have hxz : x * ⟨z, hzM⟩ ∈ B := by
    -- Membership in the local structure `B` is, by definition, its defining equation.
    change (x : H →L[ℂ] H) * z * z = x * z
    rw [mul_assoc, hzz]
  calc ‖M.inducedHom U hU x‖ = ‖ψ ⟨x * ⟨z, hzM⟩, hxz⟩‖ :=
        congrArg norm (inducedHom_mul_centralSupport hU x).symm
    _ = ‖(⟨x * ⟨z, hzM⟩, hxz⟩ : B)‖ := NonUnitalStarAlgHom.norm_map ψ hψ _
    _ = ‖(x : H →L[ℂ] H) * z‖ := by
        rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm, MulMemClass.coe_mul]

/-- The range of the restriction map consists of the compressions to `U` of the elements of `M`. -/
theorem mem_range_inducedHom_iff (hU : U.starProjection ∈ M.commutant) {S : U →L[ℂ] U} :
    S ∈ (M.inducedHom U hU).range ↔ ∃ x ∈ M, U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL = S :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.property, (inducedHom_apply hU x).symm.trans hx⟩,
    fun ⟨x, hx, hxS⟩ ↦ ⟨⟨x, hx⟩, (inducedHom_apply hU ⟨x, hx⟩).trans hxS⟩⟩

/-- Restriction to `U` is injective on `M` exactly when the central support of `U.starProjection`
in `M.commutant` is `1`. -/
theorem inducedHom_injective_iff (hU : U.starProjection ∈ M.commutant) :
    Function.Injective (M.inducedHom U hU) ↔
      M.commutant.centralSupport U.starProjection = 1 := by
  refine ⟨fun h ↦ ?_, fun hz ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_⟩
  · have hzM : M.commutant.centralSupport U.starProjection ∈ M := by
      simpa using M.commutant.centralSupport_mem_commutant U.starProjection
    have := congrArg Subtype.val (h ((one_mul (⟨_, hzM⟩ : M.toStarSubalgebra)).symm ▸
      inducedHom_mul_centralSupport hU 1))
    simpa using this
  · have h := norm_inducedHom_apply hU x
    rw [hx, hz, mul_one] at h
    exact Subtype.ext (norm_eq_zero.1 (h.symm.trans (norm_zero (E := U →L[ℂ] U))))

variable (M) (U)

/-- The **induced** von Neumann algebra `Mp` on `U`, for `p = U.starProjection ∈ M.commutant`: the
restrictions to `U` of the elements of `M`, the range of `VonNeumannAlgebra.inducedHom`. -/
def induced (hU : U.starProjection ∈ M.commutant) : VonNeumannAlgebra U where
  toStarSubalgebra := (M.inducedHom U hU).range
  centralizer_centralizer' := by
    refine ((M.inducedHom U hU).range.double_commutant_iff_isCompact_image_ofCLM_inter_closedBall
      one_pos).2 ?_
    -- Restriction to `U`, in the weak operator topologies.
    let Φ : (H →WOT[ℂ] H) → (U →WOT[ℂ] U) := fun T ↦
      (ContinuousLinearMapWOT.ofCLM U.orthogonalProjectionOnto).comp
        (T.comp (ContinuousLinearMapWOT.ofCLM U.subtypeL))
    have hΦ : Continuous Φ := (ContinuousLinearMapWOT.continuous_postcomp _).comp
      (ContinuousLinearMapWOT.continuous_precomp _)
    -- The unit ball of the range is the image of the unit ball of `M`.
    have hball : (((M.inducedHom U hU).range : StarSubalgebra ℂ (U →L[ℂ] U)) :
        Set (U →L[ℂ] U)) ∩ Metric.closedBall 0 1 =
        (fun x ↦ U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL) ''
          ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1) := by
      have hzM : M.commutant.centralSupport U.starProjection ∈ M := by
        simpa using M.commutant.centralSupport_mem_commutant U.starProjection
      ext S
      simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_range_inducedHom_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hS⟩
        refine ⟨x * M.commutant.centralSupport U.starProjection, ⟨mul_mem hx hzM, ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff, ← norm_inducedHom_apply hU ⟨x, hx⟩, inducedHom_apply]
          exact (mem_closedBall_zero_iff (E := U →L[ℂ] U)).1 hS
        · rw [← inducedHom_apply hU ⟨_, mul_mem hx hzM⟩, ← inducedHom_apply hU ⟨x, hx⟩]
          exact inducedHom_mul_centralSupport hU ⟨x, hx⟩
      · rintro ⟨x, ⟨hx, hx1⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, (mem_closedBall_zero_iff (E := U →L[ℂ] U)).2 ?_⟩
        calc ‖U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL‖
            ≤ ‖U.orthogonalProjectionOnto‖ * (‖x‖ * ‖U.subtypeL‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ 1 * (1 * 1) := by
              gcongr
              · exact U.orthogonalProjectionOnto_norm_le
              · exact mem_closedBall_zero_iff.1 hx1
              · exact Submodule.norm_subtypeL_le U
          _ = 1 := by norm_num
    have hΦ_ofCLM (x : H →L[ℂ] H) : Φ (ContinuousLinearMapWOT.ofCLM x) =
        ContinuousLinearMapWOT.ofCLM (U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL) :=
      ContinuousLinearMapWOT.ext fun u ↦ by simp [Φ]
    have h := (M.isCompact_image_ofCLM_inter_closedBall 0 1).image hΦ
    rwa [Set.image_image, funext hΦ_ofCLM, ← Set.image_image (g := ContinuousLinearMapWOT.ofCLM),
      ← hball] at h

variable {M} {U}

/-- The induced algebra consists of the compressions to `U` of the elements of `M`. -/
@[simp]
theorem mem_induced_iff (hU : U.starProjection ∈ M.commutant) {S : U →L[ℂ] U} :
    S ∈ M.induced U hU ↔ ∃ x ∈ M, U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL = S :=
  mem_range_inducedHom_iff hU

/-- The induced algebra is the image of `M` under compression to `U`. -/
theorem coe_induced (hU : U.starProjection ∈ M.commutant) :
    (M.induced U hU : Set (U →L[ℂ] U)) =
      (fun x : H →L[ℂ] H ↦ U.orthogonalProjectionOnto ∘L x ∘L U.subtypeL) ''
        (M : Set (H →L[ℂ] H)) :=
  Set.ext fun _ ↦ mem_induced_iff hU

/-- The restriction of an element of `M` to `U` lies in the induced algebra. -/
theorem inducedHom_apply_mem_induced (hU : U.starProjection ∈ M.commutant)
    (x : M.toStarSubalgebra) : M.inducedHom U hU x ∈ M.induced U hU :=
  ⟨x, rfl⟩

end Induced

/-! ### The commutation theorems -/

/-- **The commutant of an induced algebra is a corner** (Kadison–Ringrose, Proposition 5.5.6): for
`p = U.starProjection ∈ M.commutant`, `(Mp)' = pM'p` on `U`. -/
theorem commutant_induced (hU : U.starProjection ∈ M.commutant) :
    (M.induced U hU).commutant = M.commutant.corner U hU := by
  refine SetLike.coe_injective ?_
  rw [coe_commutant, coe_induced, coe_corner,
    ← centralizer_image_commutant_eq_preimage_extendByZero hU, commutant_commutant]

/-- **The commutant of a corner is induced** (Kadison–Ringrose, Proposition 5.5.6): for
`p = U.starProjection ∈ M`, `(pMp)' = M'p` on `U`. -/
theorem commutant_corner (hU : U.starProjection ∈ M) :
    (M.corner U hU).commutant =
      M.commutant.induced U (M.commutant_commutant.symm ▸ hU) := by
  refine SetLike.coe_injective ?_
  rw [coe_commutant, coe_corner_eq_centralizer,
    ← coe_induced (M := M.commutant) (M.commutant_commutant.symm ▸ hU), centralizer_centralizer]

/-! ### Factors -/

/-- The induced algebra of a factor at a nonzero subspace whose projection lies in the commutant is
a factor. -/
theorem IsFactor.induced (hM : M.IsFactor) (hU : U.starProjection ∈ M.commutant) (hU0 : U ≠ ⊥) :
    (M.induced U hU).IsFactor := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU0
  have hp : U.starProjection ≠ 0 := fun h ↦ by
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    have hpu := U.starProjection_eq_self_iff.2 u.property
    rw [h] at hpu
    exact hu (Subtype.ext (by simpa using hpu.symm))
  have hinj := (inducedHom_injective_iff hU).2 (hM.commutant.centralSupport_eq_one hp)
  refine (isFactor_def _).2 ⟨_root_.one_ne_zero, fun S hS hS' ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (mem_induced_iff hU).1 hS
  rw [← inducedHom_apply hU ⟨x, hx⟩] at hS'
  have hxc : x ∈ M.commutant := mem_commutant_iff.2 fun y hy ↦ by
    have h := mem_commutant_iff.1 hS' _ (inducedHom_apply_mem_induced hU ⟨y, hy⟩)
    rw [← map_mul, ← map_mul] at h
    exact congrArg Subtype.val (hinj h)
  obtain ⟨c, rfl⟩ := hM.exists_eq_smul_one hx hxc
  refine ⟨c, ?_⟩
  ext u
  simp

/-- **Corners of factors are factors**: the corner `pMp` of a factor at a nonzero projection
`p ∈ M` is a factor. -/
theorem IsFactor.corner (hM : M.IsFactor) (hU : U.starProjection ∈ M) (hU0 : U ≠ ⊥) :
    (M.corner U hU).IsFactor := by
  rw [← isFactor_commutant_iff, commutant_corner]
  exact hM.commutant.induced _ hU0

end VonNeumannAlgebra
