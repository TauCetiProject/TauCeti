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
ray class field of conductor `N`. Write `τ_D² + B τ_D + C = 0` and take the multiplication
matrices with respect to the ring isomorphism `e : 𝓞 K ≃+* QuadraticAlgebra ℤ (-C) (-B)` adapted
to `τ_D` (`TauCeti.BinaryQuadraticForm.cmPointRingEquiv`, which sends the integer `τ_D` to `ω`), so
that `M = !![t - B s, -C s; s, t]`. The reciprocity law at `τ_D` says that the automorphism `σ_M`
of `K_(N)` over the Hilbert class field `H_K` induced by such a multiplication matrix `M`
(`TauCeti.ClassFieldTheory.periodMatrixArtinHom e N M`) acts on the values at `τ_D` of the
functions `F` of the field `F_N` of level-`N` modular functions as `F ↦ F^M`. This file proves the
law on the subfield `ℚ(ζ_N)(j)` of `F_N`, the functions fixed by `SL(2, ℤ/Nℤ)`. For such `F`:

* every finite value `F(τ_D)` lies in `ι(K_(N))`
  (`TauCeti.ClassFieldTheory.mem_fieldRange_of_forall_eq_of_apply_cmPoint_eq`);
* `F^M` has a pole at `τ_D` exactly when `F` has
  (`TauCeti.ClassFieldTheory.unop_modularFunctionFieldGLAction_apply_cmPoint_eq_infty_iff`);
* if `F(τ_D) = ι(y)`, then `F^M(τ_D) = ι(σ_M y)`
  (`TauCeti.ClassFieldTheory.unop_modularFunctionFieldGLAction_apply_cmPoint_eq`).

Both sides are explicit on the generators. The constants `ζ ∈ ℚ(ζ_N)` are sent to
`ζ ^ det M` by `M` acting on `F_N` and by `σ_M`
(`TauCeti.ClassFieldTheory.periodMatrixArtinHom_apply_of_pow_eq_one`). The function `j` is fixed by
`M`, and its value `j(τ_D)` lies in `H_K = K(j(τ_D))`
(`TauCeti.ClassFieldTheory.adjoin_j_cmPoint_eq_hilbertClassField_fieldRange`), which `σ_M` fixes
(`TauCeti.ClassFieldTheory.algEquiv_apply_inclusion_hilbertClassField`).
Writing `F` as a quotient of coprime polynomials in `j` reduces the law to these two cases
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_eq`). The statements hold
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
theorem mem_fieldRange_of_forall_eq_of_apply_cmPoint_eq
    (ι : rayClassField (Modulus.spanNat K N) →ₐ[K] ℂ) {F : modularFunctionField N}
    (hF : ∀ g : SL(2, ZMod N), unop (modularFunctionFieldActionZMod N g) F = F) {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) = z) :
    z ∈ ι.fieldRange := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_rayClassField_spanNat K N
  obtain ⟨κ, hκ⟩ := hζ.exists_ringHom_comp_eq_subtype ι.toRingHom
  obtain ⟨h, hh⟩ := exists_apply_inclusion_eq_j_cmPoint hK ι
  exact mem_of_forall_eq_of_apply_ofQuotient_eq (E := ι.toRingHom.fieldRange)
    (fun c hc ↦ ⟨κ ⟨c, hc⟩, DFunLike.congr_fun hκ ⟨c, hc⟩⟩) ⟨_, hh⟩ hF hz

/-- A ring endomorphism `σ` of `K_(N)` fixing `H_K` and acting on the `N`-th roots of unity as
`ζ ↦ ζ ^ det γ` supplies, with a `K`-embedding `ι`, the data of
`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_eq` for `ι` and `ι ∘ σ`. -/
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
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_rayClassField_spanNat K N
  obtain ⟨κ, hκ⟩ := hζ.exists_ringHom_comp_eq_subtype ι.toRingHom
  obtain ⟨h, hh⟩ := exists_apply_inclusion_eq_j_cmPoint hK ι
  refine ⟨κ, _, hκ, (det γ).comp_comp_eq_subtype_comp_cyclotomicConjugate hκ hσ, hh, ?_⟩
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
  exact unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_eq hκ hκ' hy₀ hy₀' hF hy

section PeriodMatrix

-- The scalar tower names the `SMul` instance of the algebra explicitly: for `K` a subfield of `ℂ`,
-- synthesizing it otherwise exceeds the default instance search budget.
variable [inst : Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
  [@IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N)) _ inst.toSMul _]
  {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b) (M : periodMatrixGroup (a : ZMod N) (b : ZMod N))
include e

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
      rayClassField (Modulus.spanNat K N)))
    (algEquiv_apply_inclusion_hilbertClassField _ (periodMatrixArtinHom e N M))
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
      rayClassField (Modulus.spanNat K N)))
    (algEquiv_apply_inclusion_hilbertClassField _ (periodMatrixArtinHom e N M))
    (fun _ hζ ↦ by
      rw [RingHom.coe_coe, periodMatrixArtinHom_apply_of_pow_eq_one e N M hζ,
        Matrix.GeneralLinearGroup.val_det_apply])
    hF hy

end PeriodMatrix

end TauCeti.ClassFieldTheory
