/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Genus
public import TauCeti.FieldTheory.Kummer.Dihedral
import TauCeti.GroupTheory.Subgroup.CyclicExtension
import TauCeti.GroupTheory.Subgroup.InvertingInvolution

/-!
# The dihedral symmetry of an elliptic cyclic cover

Let `W` be an elliptic curve over a field `F`, let `R` be a rational point and `n` an integer, and
put `S = n • R`, assumed distinct from `-S`, `R` and `-R`. Let `f` be the normalized cover
function, with divisor `(S) - (-S) - n(R) + n(-R)` (`WeierstrassCurve.Affine.coverFunction`), and
let `L = F(W)(y)` with `y ^ m = f`. This is the function field of the cyclic cover `Y ^ m = f` of
the curve, of degree `m` over `F(W)` (`WeierstrassCurve.Affine.finrank_eq_of_pow_eq_coverFunction`).
The cover carries two kinds of automorphisms.

* For an `m`-th root of unity `ζ` of `F`, the *rotation* `u_ζ(P, Y) = (P, ζ Y)` is the
  `F(W)`-automorphism of `L` with `y ↦ ζ y` (`WeierstrassCurve.Affine.coverRotation`). Distinct
  roots of unity give distinct rotations, and when `F` contains a primitive `m`-th root of unity
  the rotations are all the automorphisms of `L` over `F(W)`.
* Pullback by negation of the curve takes `f` to `f⁻¹`
  (`WeierstrassCurve.Affine.fieldPullback_negIsogeny_coverFunction`). So the *reflection*
  `w(P, Y) = (-P, Y⁻¹)` is an `F`-automorphism of `L`: it acts on `F(W)` as negation and sends
  `y` to `y⁻¹` (`WeierstrassCurve.Affine.coverReflection`).

They satisfy `w² = 1` and `w u_ζ w = u_{ζ⁻¹}`, the dihedral relations. So, read as
`F`-automorphisms, the rotations form a group `U` normalized by `w`
(`WeierstrassCurve.Affine.coverRotationGroup`), and together with `w` they generate the dihedral
group `U ⊔ ⟨w⟩` of the rotations `u_ζ` and the reflections `w u_ζ`
(`WeierstrassCurve.Affine.coverDihedralGroup`). The reflection is defined
over `F`, while a rotation needs `ζ ∈ F`. So when the curve is defined over a smaller field `k`
not containing the `m`-th roots of unity, its cover has rotations only over `F = k(μ_m)`. Twisting
the cover by the cocycle that sends a Galois element `g` to `w` or `1`, according as `g` inverts or
fixes the roots of unity, makes the rotations rational over the real subfield `k(ζ + ζ⁻¹)`. This
is the reflection twist.

## Main definitions

* `WeierstrassCurve.Affine.coverRotation`: the rotations `u_ζ`, as a homomorphism from the `m`-th
  roots of unity of `F` to `Aut_{F(W)}(L)`.
* `WeierstrassCurve.Affine.coverReflection`: the reflection `w`.
* `WeierstrassCurve.Affine.coverRotationGroup` and `WeierstrassCurve.Affine.coverDihedralGroup`:
  the rotation group and the dihedral group, as groups of `F`-automorphisms.

## Main results

* `WeierstrassCurve.Affine.coverRotation_injective` and
  `WeierstrassCurve.Affine.coverRotation_surjective`: the rotations form a group isomorphic to the
  `m`-th roots of unity of `F`, and every automorphism over `F(W)` is a rotation if `F` contains a
  primitive `m`-th root of unity.
* `WeierstrassCurve.Affine.coverReflection_mul_self`: `w * w = 1`.
* `WeierstrassCurve.Affine.coverReflection_mul_coverRotation_mul_coverReflection`:
  `w * u_ζ * w = u_{ζ⁻¹}`.
* `WeierstrassCurve.Affine.natCard_coverRotationGroup` and
  `WeierstrassCurve.Affine.mem_coverDihedralGroup`: the rotation group has order `m` when `F`
  contains a primitive `m`-th root of unity, and the dihedral group consists of the rotations
  and the reflections `w u_ζ`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 3.1.
* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  §3.2, for the reflection twist.
-/

public section

open TauCeti

open scoped IntermediateField

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type*} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)

section Rotation

omit [Algebra F L] [IsScalarTower F W.FunctionField L]

include hy hS hR hnegR in
/-- The degree of the cover is nonzero, as an instance argument. -/
private theorem neZero_of_pow_eq_coverFunction : NeZero m :=
  ⟨ne_zero_of_pow_eq_coverFunction hy hS hR hnegR⟩

/-- **The rotations of the cyclic cover.** For an `m`-th root of unity `ζ` of `F`, the rotation
`u_ζ` is the `F(W)`-automorphism of the function field of the cover `y ^ m = f` with `y ↦ ζ y`. -/
noncomputable def coverRotation : rootsOfUnity m F →* (L ≃ₐ[W.FunctionField] L) :=
  haveI := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  (kummerRotation hy hgen (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR)).comp
    (restrictRootsOfUnity (algebraMap F W.FunctionField) m)

/-- The rotation by `ζ` multiplies the generator by `ζ`. -/
@[simp]
theorem coverRotation_apply_gen (ζ : rootsOfUnity m F) :
    coverRotation hgen hy hS hR hnegR ζ y = algebraMap F W.FunctionField ((ζ : Fˣ) : F) • y := by
  simp [coverRotation]

/-- An automorphism of the function field of the cover over `F(W)` is the rotation by `ζ` exactly
when it multiplies the generator by `ζ`. -/
theorem eq_coverRotation_iff (τ : L ≃ₐ[W.FunctionField] L) (ζ : rootsOfUnity m F) :
    τ = coverRotation hgen hy hS hR hnegR ζ ↔
      τ y = algebraMap F W.FunctionField ((ζ : Fˣ) : F) • y := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  exact eq_kummerRotation_iff hy hgen _ τ _

/-- **Distinct roots of unity give distinct rotations.** -/
theorem coverRotation_injective : Function.Injective (coverRotation hgen hy hS hR hnegR) := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  refine (kummerRotation_injective hy hgen _).comp fun ζ η h ↦ ?_
  ext
  have := congr(((($h : W.FunctionFieldˣ)) : W.FunctionField))
  simp only [restrictRootsOfUnity_coe_apply] at this
  exact (algebraMap F W.FunctionField).injective this

/-- **The rotations are all the automorphisms over `F(W)`** when `F` contains a primitive `m`-th
root of unity. With `WeierstrassCurve.Affine.coverRotation_injective`, the automorphism group of
the cover over `F(W)` is then isomorphic to the `m`-th roots of unity of `F`. -/
theorem coverRotation_surjective {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    Function.Surjective (coverRotation hgen hy hS hR hnegR) := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  have hζ' := hζ.map_of_injective (algebraMap F W.FunctionField).injective
  intro τ
  obtain ⟨η, rfl⟩ := kummerRotation_surjective hy hgen
    (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) hζ' τ
  -- Every `m`-th root of unity of `F(W)` is a power of the image of `ζ`, hence comes from `F`.
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one (ξ := ((η : W.FunctionFieldˣ) : W.FunctionField))
    (by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 η.property, Units.val_one])
  refine ⟨rootsOfUnity.mkOfPowEq (ζ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
    one_pow]), ((eq_coverRotation_iff hgen hy hS hR hnegR _ _).2 ?_).symm⟩
  rw [kummerRotation_apply_gen, ← hi]
  simp

end Rotation

section Reflection

/-- **The reflection of the cyclic cover.** The reflection `w(P, Y) = (-P, Y⁻¹)` is the
`F`-automorphism of the function field of the cover `y ^ m = f` that acts on `F(W)` as negation of
the curve and sends `y` to `y⁻¹`. -/
noncomputable def coverReflection : L ≃ₐ[F] L :=
  haveI := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  kummerReflection hy hgen (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR)
    W.negFunctionFieldEquiv (W.negFunctionFieldEquiv_coverFunction n R)

/-- The reflection acts on the function field of the curve as negation. -/
@[simp]
theorem coverReflection_algebraMap (g : W.FunctionField) :
    coverReflection hgen hy hS hR hnegR (algebraMap W.FunctionField L g) =
      algebraMap W.FunctionField L (W.negFunctionFieldEquiv g) := by
  simp [coverReflection]

/-- The reflection inverts the generator. -/
@[simp]
theorem coverReflection_apply_gen : coverReflection hgen hy hS hR hnegR y = y⁻¹ := by
  simp [coverReflection]

/-- An `F`-automorphism of the function field of the cover is the reflection exactly when it acts
on `F(W)` as negation and inverts the generator. -/
theorem eq_coverReflection_iff (τ : L ≃ₐ[F] L) :
    τ = coverReflection hgen hy hS hR hnegR ↔
      (∀ g : W.FunctionField, τ (algebraMap W.FunctionField L g) =
        algebraMap W.FunctionField L (W.negFunctionFieldEquiv g)) ∧ τ y = y⁻¹ := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  exact eq_kummerReflection_iff hy hgen _ _ _ τ

/-- For `m ≠ 0` given as an instance, the reflection is the reflection of the Kummer extension
`L / F(W)` along negation of the curve. -/
theorem coverReflection_eq_kummerReflection [NeZero m] :
    coverReflection hgen hy hS hR hnegR =
      kummerReflection hy hgen (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR)
        W.negFunctionFieldEquiv (W.negFunctionFieldEquiv_coverFunction n R) :=
  (eq_kummerReflection_iff hy hgen _ _ _ _).2
    ⟨coverReflection_algebraMap hgen hy hS hR hnegR, coverReflection_apply_gen ..⟩

/-- **The reflection is an involution**: `w * w = 1`. -/
theorem coverReflection_mul_self :
    coverReflection hgen hy hS hR hnegR * coverReflection hgen hy hS hR hnegR = 1 := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  exact kummerReflection_mul_self hy hgen _ _ _ W.negFunctionFieldEquiv_apply_apply

/-- The group generated by the reflection is finite. -/
instance finite_zpowers_coverReflection :
    Finite (Subgroup.zpowers (coverReflection hgen hy hS hR hnegR)) :=
  finite_zpowers.2 <| isOfFinOrder_iff_pow_eq_one.2
    ⟨2, two_pos, (sq _).trans (coverReflection_mul_self hgen hy hS hR hnegR)⟩

/-- **The dihedral relation** `w * u_ζ * w = u_{ζ⁻¹}`: the reflection conjugates each rotation to
its inverse. -/
theorem coverReflection_mul_coverRotation_mul_coverReflection (ζ : rootsOfUnity m F) :
    coverReflection hgen hy hS hR hnegR * (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F *
        coverReflection hgen hy hS hR hnegR =
      (coverRotation hgen hy hS hR hnegR ζ⁻¹).restrictScalars F := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  simp only [coverReflection, coverRotation, MonoidHom.comp_apply,
    map_inv (restrictRootsOfUnity (algebraMap F W.FunctionField) m)]
  refine kummerReflection_mul_kummerRotation_mul_kummerReflection hy hgen _ _ _
    W.negFunctionFieldEquiv_apply_apply _ ?_
  rw [restrictRootsOfUnity_coe_apply]
  exact AlgEquiv.commutes _ _

end Reflection

section Groups

/-- **The rotation group of the cyclic cover**: the rotations `u_ζ`, for `ζ` an `m`-th root of
unity of `F`, as a group of `F`-automorphisms of the function field of the cover. -/
noncomputable def coverRotationGroup : Subgroup (L ≃ₐ[F] L) :=
  ((AlgEquiv.restrictScalarsHom F).comp (coverRotation hgen hy hS hR hnegR)).range

/-- An automorphism belongs to the rotation group exactly when it is a rotation `u_ζ`. -/
theorem mem_coverRotationGroup {σ : L ≃ₐ[F] L} :
    σ ∈ coverRotationGroup hgen hy hS hR hnegR ↔
      ∃ ζ, (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F = σ := by
  simp [coverRotationGroup]

/-- The rotations belong to the rotation group. -/
@[simp]
theorem restrictScalars_coverRotation_mem_coverRotationGroup (ζ : rootsOfUnity m F) :
    (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F ∈
      coverRotationGroup hgen hy hS hR hnegR :=
  (mem_coverRotationGroup hgen hy hS hR hnegR).2 ⟨ζ, rfl⟩

/-- The rotation group of the cyclic cover is finite. -/
instance finite_coverRotationGroup : Finite (coverRotationGroup hgen hy hS hR hnegR) := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  -- The rotation group is the range of a homomorphism from the finite group of roots of unity.
  rw [coverRotationGroup, ← SetLike.coe_sort_coe, MonoidHom.coe_range]
  exact (Set.finite_range _).to_subtype

/-- The rotation group has order `m` when `F` contains a primitive `m`-th root of unity. -/
theorem natCard_coverRotationGroup {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    Nat.card (coverRotationGroup hgen hy hS hR hnegR) = m := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  have hinj : Function.Injective
      ((AlgEquiv.restrictScalarsHom F).comp (coverRotation hgen hy hS hR hnegR)) :=
    fun _ _ h ↦ coverRotation_injective hgen hy hS hR hnegR
      (AlgEquiv.restrictScalarsHom_injective F h)
  rw [coverRotationGroup, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv,
    hζ.card_rootsOfUnity]

/-- **The reflection inverts the rotation group**: `w σ w⁻¹ = σ⁻¹` for every rotation `σ`. -/
theorem coverReflection_mul_mul_inv_of_mem_coverRotationGroup {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ coverRotationGroup hgen hy hS hR hnegR) :
    coverReflection hgen hy hS hR hnegR * σ * (coverReflection hgen hy hS hR hnegR)⁻¹ = σ⁻¹ := by
  obtain ⟨ζ, rfl⟩ := (mem_coverRotationGroup hgen hy hS hR hnegR).1 hσ
  rw [inv_eq_of_mul_eq_one_right (coverReflection_mul_self hgen hy hS hR hnegR),
    coverReflection_mul_coverRotation_mul_coverReflection, ← AlgEquiv.restrictScalarsHom_apply,
    ← AlgEquiv.restrictScalarsHom_apply, map_inv, map_inv]

/-- **The reflection normalizes the rotation group**: it conjugates `u_ζ` to `u_{ζ⁻¹}`. -/
theorem coverReflection_mem_normalizer_coverRotationGroup :
    coverReflection hgen hy hS hR hnegR ∈
      Subgroup.normalizer (coverRotationGroup hgen hy hS hR hnegR : Set (L ≃ₐ[F] L)) :=
  Subgroup.mem_normalizer_of_conj_eq_inv fun _ ↦
    coverReflection_mul_mul_inv_of_mem_coverRotationGroup hgen hy hS hR hnegR

/-- **The dihedral group of the cyclic cover**: the group of `F`-automorphisms of the function
field of the cover generated by the rotations `u_ζ` and the reflection `w`. Its elements are the
rotations and the reflections `w u_ζ` (`WeierstrassCurve.Affine.mem_coverDihedralGroup`). -/
noncomputable def coverDihedralGroup : Subgroup (L ≃ₐ[F] L) :=
  coverRotationGroup hgen hy hS hR hnegR ⊔ Subgroup.zpowers (coverReflection hgen hy hS hR hnegR)

/-- The dihedral group is generated by the rotation group and the reflection. -/
theorem coverDihedralGroup_eq_sup :
    coverDihedralGroup hgen hy hS hR hnegR =
      coverRotationGroup hgen hy hS hR hnegR ⊔
        Subgroup.zpowers (coverReflection hgen hy hS hR hnegR) :=
  (rfl)

/-- An automorphism belongs to the dihedral group exactly when it or its composite with the
reflection is a rotation. -/
theorem mem_coverDihedralGroup_iff_mem_or_coverReflection_mul_mem {σ : L ≃ₐ[F] L} :
    σ ∈ coverDihedralGroup hgen hy hS hR hnegR ↔ σ ∈ coverRotationGroup hgen hy hS hR hnegR ∨
      coverReflection hgen hy hS hR hnegR * σ ∈ coverRotationGroup hgen hy hS hR hnegR :=
  Subgroup.mem_sup_zpowers_iff_of_sq_mem _
    (coverReflection_mem_normalizer_coverRotationGroup hgen hy hS hR hnegR)
    (by rw [sq, coverReflection_mul_self]; exact one_mem _)

/-- **The elements of the dihedral group** are the rotations `u_ζ` and the reflections `w u_ζ`. -/
theorem mem_coverDihedralGroup {σ : L ≃ₐ[F] L} :
    σ ∈ coverDihedralGroup hgen hy hS hR hnegR ↔
      ∃ ζ, σ = (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F ∨
        σ = coverReflection hgen hy hS hR hnegR *
          (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F := by
  have hw := coverReflection_mul_self hgen hy hS hR hnegR
  -- `w σ = u_ζ` exactly when `σ = w u_ζ`.
  have hiff (ζ : rootsOfUnity m F) :
      (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F =
          coverReflection hgen hy hS hR hnegR * σ ↔
        σ = coverReflection hgen hy hS hR hnegR *
          (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F := by
    constructor <;> intro h <;> rw [h, ← mul_assoc, hw, one_mul]
  simp only [mem_coverDihedralGroup_iff_mem_or_coverReflection_mul_mem, mem_coverRotationGroup,
    hiff, ← exists_or, eq_comm (b := σ)]

/-- The rotation group is contained in the dihedral group. -/
theorem coverRotationGroup_le_coverDihedralGroup :
    coverRotationGroup hgen hy hS hR hnegR ≤ coverDihedralGroup hgen hy hS hR hnegR :=
  le_sup_left

/-- The reflection belongs to the dihedral group. -/
@[simp]
theorem coverReflection_mem_coverDihedralGroup :
    coverReflection hgen hy hS hR hnegR ∈ coverDihedralGroup hgen hy hS hR hnegR :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

/-- The rotations `u_ζ` belong to the dihedral group. -/
@[simp]
theorem restrictScalars_coverRotation_mem_coverDihedralGroup (ζ : rootsOfUnity m F) :
    (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F ∈
      coverDihedralGroup hgen hy hS hR hnegR :=
  coverRotationGroup_le_coverDihedralGroup hgen hy hS hR hnegR
    (restrictScalars_coverRotation_mem_coverRotationGroup hgen hy hS hR hnegR ζ)

/-- The reflections `w u_ζ` belong to the dihedral group. -/
@[simp]
theorem coverReflection_mul_restrictScalars_coverRotation_mem_coverDihedralGroup
    (ζ : rootsOfUnity m F) :
    coverReflection hgen hy hS hR hnegR * (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F ∈
      coverDihedralGroup hgen hy hS hR hnegR :=
  mul_mem (coverReflection_mem_coverDihedralGroup hgen hy hS hR hnegR)
    (restrictScalars_coverRotation_mem_coverDihedralGroup hgen hy hS hR hnegR ζ)

/-- The dihedral group of the cyclic cover is finite. -/
instance finite_coverDihedralGroup : Finite (coverDihedralGroup hgen hy hS hR hnegR) :=
  Subgroup.finite_sup_zpowers _ two_pos
    (coverReflection_mem_normalizer_coverRotationGroup hgen hy hS hR hnegR)
    (by rw [sq, coverReflection_mul_self]; exact one_mem _)

/-- **The reflections of the cyclic cover are involutions**: `(w u_ζ) ^ 2 = 1`. -/
theorem coverReflection_mul_restrictScalars_coverRotation_sq (ζ : rootsOfUnity m F) :
    (coverReflection hgen hy hS hR hnegR *
      (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F) ^ 2 = 1 := by
  rw [TauCeti.mul_sq_eq_sq_of_conj_eq_inv
    (coverReflection_mul_mul_inv_of_mem_coverRotationGroup hgen hy hS hR hnegR
      (restrictScalars_coverRotation_mem_coverRotationGroup hgen hy hS hR hnegR ζ)), sq,
    coverReflection_mul_self]

end Groups

end WeierstrassCurve.Affine
