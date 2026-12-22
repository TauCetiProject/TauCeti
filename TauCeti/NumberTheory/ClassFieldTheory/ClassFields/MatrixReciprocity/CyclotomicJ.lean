/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.RootsOfUnity
public import TauCeti.NumberTheory.ComplexMultiplication.RingClassField.CMPoint
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.CyclotomicJ
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RootsOfUnity

/-!
# Multiplication-matrix reciprocity at `τ_D` on `ℚ(ζ_N)(j)`

Let `K ⊆ ℂ` be an imaginary quadratic field of discriminant `D`, with CM point
`τ_D = TauCeti.BinaryQuadraticForm.cmPoint D`, and let `ι : K_(N) → ℂ` be a `K`-embedding of the
ray class field of conductor `N`. The reciprocity law at `τ_D` says that the automorphism `σ_M` of
`K_(N)` over the Hilbert class field `H_K` induced by a multiplication matrix `M`
(`TauCeti.ClassFieldTheory.periodMatrixArtinHom`) acts on the values at `τ_D` of the functions
`F` of the field `F_N` of level-`N` modular functions as `F ↦ F^M`. This file proves the law on
the subfield `ℚ(ζ_N)(j)` of `F_N`, the functions fixed by `SL(2, ℤ/Nℤ)`. For such `F`:

* every finite value `F(τ_D)` lies in `ι(K_(N))`
  (`TauCeti.ClassFieldTheory.mem_fieldRange_of_apply_cmPoint_eq_of_forall_eq`);
* `F^M` has a pole at `τ_D` exactly when `F` has
  (`TauCeti.ClassFieldTheory.unop_modularFunctionFieldGLAction_apply_cmPoint_eq_infty_iff`);
* if `F(τ_D) = ι(y)`, then `F^M(τ_D) = ι(σ_M y)`
  (`TauCeti.ClassFieldTheory.unop_modularFunctionFieldGLAction_apply_cmPoint_eq`).

Both sides are explicit on the generators. The constants `ζ ∈ ℚ(ζ_N)` are sent to
`ζ ^ det M` by `M` acting on `F_N` and by `σ_M`
(`TauCeti.ClassFieldTheory.periodMatrixArtinHom_apply_of_pow_eq_one`). The function `j` is fixed by
`M`, and its value `j(τ_D)` lies in `H_K = K(j(τ_D))`
(`TauCeti.ClassFieldTheory.adjoin_j_cmPoint_eq_hilbertClassField_fieldRange`), which `σ_M` fixes.
Writing `F` as a quotient of coprime polynomials in `j` reduces the law to these two cases
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_of_forall_eq`). The statements hold
for every endomorphism of `K_(N)` that fixes `H_K` and raises the `N`-th roots of unity to the power
`det M`, hence for the multiplication matrices with respect to any ring isomorphism
`e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b`; see
`TauCeti.ClassFieldTheory.unop_modularFunctionFieldGLAction_apply_cmPoint_eq_of_forall_pow_eq_one`.

The law on the rest of `F_N`, which is generated over `ℚ(ζ_N)(j)` by the Fricke functions
(`TauCeti.modularFunctionField_closure_eq_top`), needs the arithmetic of the division values and is
not proved here.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.
-/

public noncomputable section

open scoped IntermediateField
open CongruenceSubgroup MulOpposite NumberField Module OnePoint QuadraticAlgebra
open Subgroup.CompactifiedQuotient TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields
open TauCeti.RiemannSurface
open Matrix.GeneralLinearGroup (det)
open scoped MatrixGroups

namespace TauCeti.ClassFieldTheory

section Cyclotomic

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N : ℕ} [NeZero N]

/-- The cyclotomic field `ℚ(ζ_N) ⊆ ℂ` lies in the image of every complex embedding of the ray
class field `K_(N)` of a totally complex field, which contains the `N`-th roots of unity. -/
private theorem exists_ringHom_comp_eq_subtype (ι : rayClassField (Modulus.spanNat K N) →+* ℂ) :
    ∃ κ : Subfield.closure {z : ℂ | z ^ N = 1} →+* rayClassField (Modulus.spanNat K N),
      ι.comp κ = (Subfield.closure {z : ℂ | z ^ N = 1}).subtype := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N (SeparableClosure K))
    (Polynomial.degree_cyclotomic_pos N _ (NeZero.pos N)).ne'
  rw [Polynomial.isRoot_cyclotomic_iff_charZero (NeZero.pos N)] at hζ
  let ζ' : rayClassField (Modulus.spanNat K N) :=
    ⟨ζ, mem_rayClassField_spanNat_of_pow_eq_one hζ.pow_eq_one⟩
  have hιζ : IsPrimitiveRoot (ι ζ') N :=
    (hζ.of_map_of_injective (f := (rayClassField (Modulus.spanNat K N)).val)
      Subtype.val_injective).map_of_injective ι.injective
  have hk : Subfield.closure {z : ℂ | z ^ N = 1} ≤ ι.fieldRange := by
    refine Subfield.closure_le.mpr fun z hz ↦ ?_
    obtain ⟨i, -, rfl⟩ := hιζ.eq_pow_of_pow_eq_one hz
    exact ⟨ζ' ^ i, map_pow ι ζ' i⟩
  refine ⟨(ι.rangeRestrictFieldEquiv.symm : ι.fieldRange →+* _).comp (Subfield.inclusion hk), ?_⟩
  ext c
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    RingHom.rangeRestrictFieldEquiv_apply_symm_apply, Subfield.subtype_apply]
  -- `Subfield.inclusion` keeps the underlying element; Mathlib has no `coe_inclusion` for it.
  rfl

omit [IsTotallyComplex K] in
/-- An automorphism of `K_(N)` raising the `N`-th roots of unity to the power `d` restricts,
through a complex embedding, to the cyclotomic conjugation `ζ_N ↦ ζ_N^d` on `ℚ(ζ_N)`. -/
private theorem comp_comp_eq_subtype_comp_cyclotomicConjugate
    {ι : rayClassField (Modulus.spanNat K N) →+* ℂ}
    {κ : Subfield.closure {z : ℂ | z ^ N = 1} →+* rayClassField (Modulus.spanNat K N)}
    (hκ : ι.comp κ = (Subfield.closure {z : ℂ | z ^ N = 1}).subtype)
    {σ : rayClassField (Modulus.spanNat K N) →+* rayClassField (Modulus.spanNat K N)}
    {d : (ZMod N)ˣ} (hσ : ∀ ζ, ζ ^ N = 1 → σ ζ = ζ ^ (d : ZMod N).val) :
    (ι.comp σ).comp κ = (Subfield.closure {z : ℂ | z ^ N = 1}).subtype.comp
      d.cyclotomicConjugate := by
  have hκc (c) : ι (κ c) = c := DFunLike.congr_fun hκ c
  -- Both sides agree on the roots of unity, which generate `ℚ(ζ_N)`.
  have hle : Subfield.closure {z : ℂ | z ^ N = 1} ≤
      (((ι.comp σ).comp κ).eqLocusField ((Subfield.closure {z : ℂ | z ^ N = 1}).subtype.comp
        d.cyclotomicConjugate)).map (Subfield.closure {z : ℂ | z ^ N = 1}).subtype := by
    refine Subfield.closure_le.mpr fun z hz ↦ ?_
    have hzk : z ∈ Subfield.closure {z : ℂ | z ^ N = 1} := Subfield.subset_closure hz
    have hz' : (κ ⟨z, hzk⟩) ^ N = 1 :=
      ι.injective (by rw [map_pow, hκc, map_one]; exact hz)
    refine ⟨⟨z, hzk⟩, RingHom.mem_eqLocusField.mpr ?_, rfl⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, hσ _ hz', map_pow, hκc, RingHom.comp_apply,
      Subfield.subtype_apply, d.coe_cyclotomicConjugate_of_pow_eq_one hz]
  ext c
  obtain ⟨c', hc', hcc'⟩ := hle c.property
  rwa [← Subtype.ext hcc']

end Cyclotomic

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsTotallyComplex K] (hK : finrank ℚ K = 2)
  {N : ℕ} [NeZero N]
include hK

/-- Every `K`-embedding of `K_(N)` into `ℂ` sends some element of `H_K` to `j(τ_D)`, since
`H_K = K(j(τ_D))`. -/
private theorem exists_apply_inclusion_eq_j_cmPoint
    (ι : rayClassField (Modulus.spanNat K N) →ₐ[K] ℂ) :
    ∃ h : hilbertClassField K,
      ι (IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h) =
        ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) := by
  have hmem := IntermediateField.mem_adjoin_simple_self K
    (ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))
  rw [adjoin_j_cmPoint_eq_hilbertClassField_fieldRange hK
    (ι.comp (IntermediateField.inclusion (hilbertClassField_le_rayClassField _)))] at hmem
  obtain ⟨h, hh⟩ := hmem
  exact ⟨h, hh⟩

/-- **The values of `ℚ(ζ_N)(j)` at `τ_D` lie in `K_(N)`.** For an imaginary quadratic field
`K ⊆ ℂ` of discriminant `D` and a `K`-embedding `ι : K_(N) → ℂ`, every finite value at `τ_D` of an
element of `F_N` fixed by `SL(2, ℤ/Nℤ)` lies in `ι(K_(N))`. -/
theorem mem_fieldRange_of_apply_cmPoint_eq_of_forall_eq
    (ι : rayClassField (Modulus.spanNat K N) →ₐ[K] ℂ) {F : modularFunctionField N}
    (hF : ∀ g : SL(2, ZMod N), unop (modularFunctionFieldActionZMod N g) F = F) {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) = z) :
    z ∈ ι.fieldRange := by
  obtain ⟨κ, hκ⟩ := exists_ringHom_comp_eq_subtype ι.toRingHom
  obtain ⟨h, hh⟩ := exists_apply_inclusion_eq_j_cmPoint hK ι
  exact mem_of_apply_ofQuotient_eq_of_forall_eq (E := ι.toRingHom.fieldRange)
    (fun c hc ↦ ⟨κ ⟨c, hc⟩, DFunLike.congr_fun hκ ⟨c, hc⟩⟩) ⟨_, hh⟩ hF hz

/-- A ring endomorphism `σ` of `K_(N)` fixing `H_K` and acting on the `N`-th roots of unity as
`ζ ↦ ζ ^ det γ` supplies, with a `K`-embedding `ι`, the data of
`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_of_forall_eq` for `ι` and `ι ∘ σ`. -/
private theorem exists_data (ι : rayClassField (Modulus.spanNat K N) →ₐ[K] ℂ)
    {σ : rayClassField (Modulus.spanNat K N) →+* rayClassField (Modulus.spanNat K N)}
    (hfix : ∀ h : hilbertClassField K,
      σ (IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h) =
        IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h)
    {γ : GL (Fin 2) (ZMod N)} (hσ : ∀ ζ, ζ ^ N = 1 → σ ζ = ζ ^ (det γ : ZMod N).val) :
    ∃ (κ : Subfield.closure {z : ℂ | z ^ N = 1} →+* rayClassField (Modulus.spanNat K N))
      (y₀ : rayClassField (Modulus.spanNat K N)),
      ι.toRingHom.comp κ = (Subfield.closure {z : ℂ | z ^ N = 1}).subtype ∧
      (ι.toRingHom.comp σ).comp κ =
        (Subfield.closure {z : ℂ | z ^ N = 1}).subtype.comp (det γ).cyclotomicConjugate ∧
      ι y₀ = ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∧
      ι (σ y₀) = ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) := by
  obtain ⟨κ, hκ⟩ := exists_ringHom_comp_eq_subtype ι.toRingHom
  obtain ⟨h, hh⟩ := exists_apply_inclusion_eq_j_cmPoint hK ι
  refine ⟨κ, _, hκ, comp_comp_eq_subtype_comp_cyclotomicConjugate hκ hσ, hh, ?_⟩
  rw [hfix, hh]

/-- **Poles of `F^γ` at `τ_D` for `F ∈ ℚ(ζ_N)(j)`.** For an imaginary quadratic field `K ⊆ ℂ` of
discriminant `D`, if some ring endomorphism of `K_(N)` fixing `H_K` raises the `N`-th roots of
unity to the power `det γ`, then for every element `F` of `F_N` fixed by `SL(2, ℤ/Nℤ)`, `F^γ` has a
pole at `τ_D` exactly when `F` has. -/
theorem unop_modularFunctionFieldGLAction_apply_cmPoint_eq_infty_iff_of_forall_pow_eq_one
    {σ : rayClassField (Modulus.spanNat K N) →+* rayClassField (Modulus.spanNat K N)}
    (hfix : ∀ h : hilbertClassField K,
      σ (IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h) =
        IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h)
    {γ : GL (Fin 2) (ZMod N)} (hσ : ∀ ζ, ζ ^ N = 1 → σ ζ = ζ ^ (det γ : ZMod N).val)
    {F : modularFunctionField N}
    (hF : ∀ g : SL(2, ZMod N), unop (modularFunctionFieldActionZMod N g) F = F) :
    (unop (modularFunctionFieldGLAction N γ) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) = ∞ ↔
      (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) =
          ∞ := by
  -- Any complex embedding of `K_(N)` over `K` witnesses the comparison.
  have : Module.IsTorsionFree K (SeparableClosure K) := DivisionSemiring.to_moduleIsTorsionFree
  let ι : rayClassField (Modulus.spanNat K N) →ₐ[K] ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := K) (S := SeparableClosure K)).comp
      (rayClassField (Modulus.spanNat K N)).val
  obtain ⟨κ, y₀, hκ, hκ', hy₀, hy₀'⟩ := exists_data hK ι hfix hσ
  exact unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_infty_iff_of_forall_eq hκ hκ' hy₀
    hy₀' hF

/-- **Reciprocity at `τ_D` on `ℚ(ζ_N)(j)`.** Let `K ⊆ ℂ` be an imaginary quadratic field of
discriminant `D`, `ι : K_(N) → ℂ` a `K`-embedding, and `σ` a ring endomorphism of `K_(N)` fixing
`H_K` and raising the `N`-th roots of unity to the power `det γ`. If an element `F` of `F_N` fixed
by `SL(2, ℤ/Nℤ)` takes the value `ι(y)` at `τ_D`, then `F^γ` takes the value `ι(σ y)` there. -/
theorem unop_modularFunctionFieldGLAction_apply_cmPoint_eq_of_forall_pow_eq_one
    (ι : rayClassField (Modulus.spanNat K N) →ₐ[K] ℂ)
    {σ : rayClassField (Modulus.spanNat K N) →+* rayClassField (Modulus.spanNat K N)}
    (hfix : ∀ h : hilbertClassField K,
      σ (IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h) =
        IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h)
    {γ : GL (Fin 2) (ZMod N)} (hσ : ∀ ζ, ζ ^ N = 1 → σ ζ = ζ ^ (det γ : ZMod N).val)
    {F : modularFunctionField N}
    (hF : ∀ g : SL(2, ZMod N), unop (modularFunctionFieldActionZMod N g) F = F)
    {y : rayClassField (Modulus.spanNat K N)}
    (hy : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) =
        ι y) :
    (unop (modularFunctionFieldGLAction N γ) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) =
      ι (σ y) := by
  obtain ⟨κ, y₀, hκ, hκ', hy₀, hy₀'⟩ := exists_data hK ι hfix hσ
  exact unop_modularFunctionFieldGLAction_apply_ofQuotient_of_forall_eq hκ hκ' hy₀ hy₀' hF hy

section PeriodMatrix

-- The scalar tower names the `SMul` instance of the algebra explicitly: for `K` a subfield of `ℂ`,
-- synthesizing it otherwise exceeds the default instance search budget.
variable [inst : Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
  [@IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N)) _ inst.toSMul _]
  {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b) (M : periodMatrixGroup (a : ZMod N) (b : ZMod N))
include e

omit hK [IsTotallyComplex K] in
/-- The multiplication-matrix action fixes `H_K`, embedded in `K_(N)` by inclusion. -/
private theorem periodMatrixArtinHom_inclusion (h : hilbertClassField K) :
    periodMatrixArtinHom e N M
        (IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h) =
      IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h := by
  -- The algebra structure is a `K`-embedding of `H_K`, which is normal over `K`, so it has the
  -- same image as the inclusion.
  obtain ⟨h', hh'⟩ : (h : SeparableClosure K) ∈ ((rayClassField (Modulus.spanNat K N)).val.comp
      (IsScalarTower.toAlgHom K (hilbertClassField K)
        (rayClassField (Modulus.spanNat K N)))).fieldRange := by
    rw [AlgHom.fieldRange_of_normal]
    exact h.property
  have hinc : IntermediateField.inclusion (hilbertClassField_le_rayClassField _) h =
      algebraMap (hilbertClassField K) (rayClassField (Modulus.spanNat K N)) h' :=
    Subtype.ext hh'.symm
  rw [hinc, AlgEquiv.commutes]

/-- **Poles of `F^M` at `τ_D` for `F ∈ ℚ(ζ_N)(j)`.** For an imaginary quadratic field `K ⊆ ℂ` of
discriminant `D` and a level-`N` multiplication matrix `M`, `F^M` has a pole at `τ_D` exactly
when `F` has, for every element `F` of `F_N` fixed by `SL(2, ℤ/Nℤ)`. -/
theorem unop_modularFunctionFieldGLAction_apply_cmPoint_eq_infty_iff
    {F : modularFunctionField N}
    (hF : ∀ g : SL(2, ZMod N), unop (modularFunctionFieldActionZMod N g) F = F) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) = ∞ ↔
      (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) =
          ∞ :=
  unop_modularFunctionFieldGLAction_apply_cmPoint_eq_infty_iff_of_forall_pow_eq_one hK
    (σ := (periodMatrixArtinHom e N M : rayClassField (Modulus.spanNat K N) →+*
      rayClassField (Modulus.spanNat K N))) (periodMatrixArtinHom_inclusion e M)
    (fun _ hζ ↦ by
      rw [RingHom.coe_coe, periodMatrixArtinHom_apply_of_pow_eq_one e N M hζ,
        Matrix.GeneralLinearGroup.val_det_apply])
    hF

/-- **Multiplication-matrix reciprocity at `τ_D` on `ℚ(ζ_N)(j)`.** Let `K ⊆ ℂ` be an imaginary
quadratic field of discriminant `D`, `ι : K_(N) → ℂ` a `K`-embedding and `M` a level-`N`
multiplication matrix, acting on `K_(N)` over `H_K` as `σ_M = periodMatrixArtinHom e N M`. If an
element `F` of `F_N` fixed by `SL(2, ℤ/Nℤ)` takes the value `ι(y)` at `τ_D`, then `F^M` takes the
value `ι(σ_M y)` there. -/
theorem unop_modularFunctionFieldGLAction_apply_cmPoint_eq
    (ι : rayClassField (Modulus.spanNat K N) →ₐ[K] ℂ) {F : modularFunctionField N}
    (hF : ∀ g : SL(2, ZMod N), unop (modularFunctionFieldActionZMod N g) F = F)
    {y : rayClassField (Modulus.spanNat K N)}
    (hy : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) =
        ι y) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) =
      ι (periodMatrixArtinHom e N M y) :=
  unop_modularFunctionFieldGLAction_apply_cmPoint_eq_of_forall_pow_eq_one hK ι
    (σ := (periodMatrixArtinHom e N M : rayClassField (Modulus.spanNat K N) →+*
      rayClassField (Modulus.spanNat K N))) (periodMatrixArtinHom_inclusion e M)
    (fun _ hζ ↦ by
      rw [RingHom.coe_coe, periodMatrixArtinHom_apply_of_pow_eq_one e N M hζ,
        Matrix.GeneralLinearGroup.val_det_apply])
    hF hy

end PeriodMatrix

end TauCeti.ClassFieldTheory
