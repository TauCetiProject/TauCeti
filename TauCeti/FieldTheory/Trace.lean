/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.RestrictScalars
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.IntermediateField.Adjoin.BaseChange
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Trace lemmas for field extensions

This file collects reusable trace facts for field extensions.

## Main results

* `TauCeti.Algebra.trace_eq_finrank_mul_normalizedTrace`: in a finite field extension of
  characteristic zero, the trace is the degree times the normalized trace.

* `NumberField.trace_eq_zero_of_sq_ratCast`: the number-field
  specialization saying that `x² ∈ ℚ`, `x ∉ ℚ` implies `Tr x = 0`.
* `TauCeti.Algebra.trace_eq_zero_of_sq_algebraMap_of_not_mem_range`: the corresponding
  trace-vanishing statement for any field extension.
* `TauCeti.Algebra.discr_one_elem_eq_trace_sq_sub_four_mul_norm`: in a quadratic algebra, the
  trace-form discriminant of `{1, x}` is `tr(x)² - 4 N(x)`.
* `Module.Basis.discr_eq_trace_sq_sub_four_mul_norm`: the same formula for a basis `1, α`
  indexed by `Fin 2`.
* `TauCeti.Algebra.discr_one_elem_eq_of_sq_algebraMap`: in a quadratic extension, the
  trace-form discriminant of the square-root basis `{1, x}` is `4a` when `x² = a` and
  `x ∉ F`.
* `TauCeti.Algebra.exists_trace_mul_ne_zero`: in a finite separable extension, a nonzero `x`
  has some `y` with `Tr (x * y) ≠ 0`.
* `TauCeti.trace_adjoin_simple_of_minpoly_mem_lifts`: field trace commutes with the descent of a
  simple extension when the minimal polynomial lifts to the smaller field.
* `TauCeti.coe_trace_adjoin_simple_eq_of_coeff_minpoly_mem`: the same descent for intermediate
  fields `k ≤ F` of an ambient field, comparing the traces of `F⟮x⟯ / F` and `k⟮x⟯ / k`.
* `TauCeti.Algebra.normalizedTrace_eq_of_equiv_equiv`: normalized trace equivariance for commuting
  field isomorphisms.
* `IntermediateField.normalizedTrace_algEquiv_apply_of_map_le`: equivariance for automorphisms
  preserving the target intermediate field.
* `TauCeti.Algebra.normalizedTrace_normalizedTrace_of_le`: for intermediate fields `E ≤ F` of an
  algebraic extension, the normalized trace to `E` factors through the normalized trace to `F`.
* `TauCeti.Algebra.normalizedTrace_eq_self_of_mem`: the normalized trace to an intermediate field
  `E` is the identity on `E`.
* `TauCeti.Algebra.normalizedTrace_apply_eq_of_fix_intermediateField`: an automorphism fixing the
  target intermediate field preserves its normalized trace.
* `IntermediateField.normalizedTraceKer`: the trace-zero submodule in an intermediate field.
* `IntermediateField.normalizedTraceKerSub`: the endomorphism `σ - 1` of an invariant trace kernel.
* `IntermediateField.exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_injective`: injectivity
  of `σ - 1` on a finite-dimensional trace kernel implies surjectivity.
* `IntermediateField.exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_finiteDimensional_cover`:
  the same conclusion under a finite-dimensional invariant cover.

## Provenance

The trace and discriminant results used in quadratic basis computations were migrated from
[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance), the
formalization of L. Alpöge's disproof of the uniform-constant Erdős unit-distance
conjecture, where these trace facts supported square-root basis computations over number fields.
-/

public section

open Module Polynomial

namespace TauCeti.Algebra

open _root_.Algebra

variable {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
  [Algebra K L] [Algebra K' L'] [CharZero K] [CharZero K']
  [Algebra.IsIntegral K L] [Algebra.IsIntegral K' L']

/-- The normalized trace is compatible with a pair of commuting field isomorphisms. -/
theorem normalizedTrace_eq_of_equiv_equiv (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp f = (g : L →+* L').comp (algebraMap K L)) (x : L) :
    normalizedTrace K' L' (g x) = f (normalizedTrace K L x) := by
  rw [normalizedTrace_minpoly, normalizedTrace_minpoly, ← minpoly.map_eq_of_equiv_equiv hcomp,
    Polynomial.natDegree_map_eq_of_injective f.injective, Polynomial.nextCoeff_map_eq]
  simp [smul_eq_mul]

end TauCeti.Algebra

namespace IntermediateField

open Algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Algebra.IsAlgebraic K L]

/-- The normalized trace to an algebraic intermediate field commutes with any automorphism
mapping that field into itself, since its induced endomorphism is bijective. -/
theorem normalizedTrace_algEquiv_apply_of_map_le (E : IntermediateField K L) (σ : L ≃ₐ[K] L)
    (hE : E.map σ.toAlgHom ≤ E) (x : L) :
    (normalizedTrace E L (σ x) : L) = σ (normalizedTrace E L x : L) := by
  have hmem (y : E) : (σ.toAlgHom.comp E.val) y ∈ E.toSubalgebra :=
    hE ((IntermediateField.map_mem_map E σ.toAlgHom).mpr y.property)
  let g : E →ₐ[K] E := (σ.toAlgHom.comp E.val).codRestrict E.toSubalgebra hmem
  let f : E ≃ₐ[K] E := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  have hf (y : E) : (f y : L) = σ (y : L) := by
    rw [AlgEquiv.ofBijective_apply]
    have hg : (g y : L) = (σ.toAlgHom.comp E.val) y :=
      AlgHom.coe_codRestrict _ _ hmem y
    rw [hg, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, IntermediateField.coe_val]
  have hcomp : (algebraMap E L).comp f.toRingEquiv =
      (σ.toRingEquiv : L →+* L).comp (algebraMap E L) := by
    ext y
    simp only [RingHom.comp_apply, IntermediateField.algebraMap_apply, RingHom.coe_coe,
      AlgEquiv.coe_toRingEquiv, hf]
  have h := TauCeti.Algebra.normalizedTrace_eq_of_equiv_equiv f.toRingEquiv σ.toRingEquiv hcomp x
  simpa only [AlgEquiv.coe_toRingEquiv, hf] using congrArg (fun y : E ↦ (y : L)) h

end IntermediateField

namespace TauCeti

namespace Algebra

/-- The trace in a finite extension of characteristic-zero fields is its degree times
its normalized trace. -/
theorem trace_eq_finrank_mul_normalizedTrace (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [CharZero K] (x : L) :
    Algebra.trace K L x = (finrank K L : K) * Algebra.normalizedTrace K L x := by
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne'), one_mul]

/-- In a field extension, an element outside the base field whose square lies in the
base field has trace zero (in an infinite-dimensional extension, every trace is zero). -/
theorem trace_eq_zero_of_sq_algebraMap_of_not_mem_range {F L : Type*} [Field F] [Field L]
    [Algebra F L] {x : L} {r : F}
    (hx2 : x ^ 2 = algebraMap F L r) (hx : x ∉ (algebraMap F L).range) :
    Algebra.trace F L x = 0 := by
  by_cases hfd : FiniteDimensional F L
  swap
  · rw [Algebra.trace_eq_zero_of_not_exists_basis F ?_, LinearMap.zero_apply]
    · rintro ⟨s, ⟨b⟩⟩
      exact hfd (Module.Finite.of_basis b)
  have haeval : aeval x (X ^ 2 - C r : F[X]) = 0 := by simp [hx2]
  have hdvd : minpoly F x ∣ (X ^ 2 - C r) := minpoly.dvd F x haeval
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hne : (X ^ 2 - C r : F[X]) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) r
  have hdeg2 : (minpoly F x).natDegree = 2 := by
    have hle : (minpoly F x).natDegree ≤ 2 := by
      have := Polynomial.natDegree_le_of_dvd hdvd hne
      simpa [Polynomial.natDegree_X_pow_sub_C] using this
    have hge : 2 ≤ (minpoly F x).natDegree := by
      by_contra h
      rw [not_le] at h
      interval_cases hh : (minpoly F x).natDegree
      · exact (minpoly.natDegree_pos hint).ne' hh
      · exact hx (minpoly.natDegree_eq_one_iff.mp hh)
    omega
  have heq : minpoly F x = X ^ 2 - C r :=
    minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq two_ne_zero hx2 hdeg2
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, heq]
  have hnc : (X ^ 2 - C r : F[X]).nextCoeff = 0 := by
    rw [Polynomial.nextCoeff_of_natDegree_pos
      (by rw [Polynomial.natDegree_X_pow_sub_C]; norm_num)]
    simp [Polynomial.coeff_X_pow]
  rw [hnc]; simp

section IsQuadraticExtension

variable {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S]
  [Algebra.IsQuadraticExtension R S]

/-- In a quadratic algebra `S / R`, the trace-form discriminant of the pair `{1, x}` is the
discriminant `tr(x)² - 4 N(x)` of the characteristic polynomial `X² - tr(x) X + N(x)` of `x`.
No hypothesis on `x` is needed: for `x ∈ R` both sides vanish. -/
theorem discr_one_elem_eq_trace_sq_sub_four_mul_norm (x : S) :
    Algebra.discr R ![1, x] = Algebra.trace R S x ^ 2 - 4 * Algebra.norm R x := by
  have hx2 : x * x = Algebra.trace R S x • x - algebraMap R S (Algebra.norm R x) := by
    rw [← pow_two, Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm R]
  have h1 : Algebra.trace R S 1 = 2 := by
    rw [← map_one (algebraMap R S), Algebra.trace_algebraMap,
      Algebra.IsQuadraticExtension.finrank_eq_two R S, two_nsmul, one_add_one_eq_two]
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, one_mul, hx2, map_sub, map_smul, smul_eq_mul, h1]
  rw [← mul_one (algebraMap R S (Algebra.norm R x)), ← Algebra.smul_def, map_smul, h1,
    smul_eq_mul]
  ring

end IsQuadraticExtension

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- For a quadratic extension `L / F` and an element `x ∉ F` whose square is `a ∈ F`, the
trace-form discriminant of the square-root basis `{1, x}` equals `4 a`. -/
theorem discr_one_elem_eq_of_sq_algebraMap {x : L} {a : F} (hfin : finrank F L = 2)
    (hx2 : x ^ 2 = algebraMap F L a) (hx : x ∉ (algebraMap F L).range) :
    Algebra.discr F ![1, x] = 4 * a := by
  have : Algebra.IsQuadraticExtension F L := ⟨hfin⟩
  have htr0 : Algebra.trace F L x = 0 :=
    trace_eq_zero_of_sq_algebraMap_of_not_mem_range hx2 hx
  have hnorm : algebraMap F L (Algebra.norm F x) = algebraMap F L (-a) := by
    have := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm F x
    rw [htr0, zero_smul, zero_sub, hx2] at this
    rw [map_neg, this, neg_neg]
  rw [discr_one_elem_eq_trace_sq_sub_four_mul_norm, htr0,
    (algebraMap F L).injective hnorm]
  ring

/-- In a finite separable extension `L / F`, a nonzero `x` has some `y` with `Tr (x * y) ≠ 0`,
by nondegeneracy of the trace form (`traceForm_nondegenerate`). This generalizes Mathlib's
`FiniteField.trace_to_zmod_nondegenerate` from `ZMod (ringChar L)` to any base field. -/
theorem exists_trace_mul_ne_zero [FiniteDimensional F L] [Algebra.IsSeparable F L] {x : L}
    (hx : x ≠ 0) : ∃ y, Algebra.trace F L (x * y) ≠ 0 := by
  by_contra! h
  exact hx ((traceForm_nondegenerate F L).1 x fun y ↦ by simpa using h y)

/-- For intermediate fields `E ≤ F` of an algebraic extension `Ω / k` in characteristic zero, the
normalized trace from `Ω` to `E` factors through the normalized trace from `Ω` to `F`. -/
theorem normalizedTrace_normalizedTrace_of_le {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CharZero k] [Algebra.IsIntegral k Ω] {E F : IntermediateField k Ω} (h : E ≤ F) (x : Ω) :
    Algebra.normalizedTrace E Ω (Algebra.normalizedTrace F Ω x) =
      Algebra.normalizedTrace E Ω x := by
  let _ : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral E F := Algebra.IsIntegral.tower_bot Ω
  rw [← Algebra.normalizedTrace_trans_apply E F Ω x,
    ← Algebra.normalizedTrace_algebraMap_apply E F Ω, IntermediateField.algebraMap_apply]

/-- The normalized trace from an algebraic extension `Ω / k` in characteristic zero to an
intermediate field `E` is the identity on `E`. -/
theorem normalizedTrace_eq_self_of_mem {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CharZero k] [Algebra.IsIntegral k Ω] {E : IntermediateField k Ω} {x : Ω} (hx : x ∈ E) :
    (Algebra.normalizedTrace E Ω x : Ω) = x := by
  lift x to E using hx
  rw [← IntermediateField.algebraMap_apply E x, Algebra.normalizedTrace_algebraMap_apply_eq_self,
    IntermediateField.algebraMap_apply]

/-- An automorphism fixing the target intermediate field preserves its normalized trace. -/
theorem normalizedTrace_apply_eq_of_fix_intermediateField {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero K] [Algebra.IsAlgebraic K L] (E : IntermediateField K L)
    (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a) (x : L) :
    _root_.Algebra.normalizedTrace E L (σ x) = _root_.Algebra.normalizedTrace E L x := by
  let σ' : L →ₐ[E] L := { toRingHom := σ.toRingHom, commutes' := hfix }
  exact _root_.Algebra.normalizedTrace_map E L σ' x

end Algebra

section SimpleBaseChange

open _root_.IntermediateField
open scoped IntermediateField TensorProduct

variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

/-- Field trace commutes with the finite-stage descent of a primitive element. -/
theorem trace_adjoin_simple_of_minpoly_mem_lifts {x : E}
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) (b : k⟮x⟯) :
    Algebra.trace F E (b : E) = algebraMap k F (Algebra.trace k k⟮x⟯ b) := by
  by_cases hx : IsIntegral F x
  · let e : F ⊗[k] k⟮x⟯ ≃ₐ[F] E := adjoinSimpleBaseChangeEquiv hx hgen h
    calc
      _ = Algebra.trace F E (e ((1 : F) ⊗ₜ[k] b)) := by
        simp [e, adjoinSimpleBaseChangeEquiv_tmul]
      _ = Algebra.trace F (F ⊗[k] k⟮x⟯) ((1 : F) ⊗ₜ[k] b) :=
        Algebra.trace_eq_of_algEquiv (A := F) (B := F ⊗[k] k⟮x⟯) (C := E) e _
      _ = _ := TauCeti.Algebra.trace_baseChange_tmul b
  · have hxk : ¬ IsIntegral k x := fun h ↦ hx h.tower_top
    have hnF : ¬ Module.Finite F E := fun _ ↦ hx (IsIntegral.of_finite F x)
    have hnk : ¬ Module.Finite k k⟮x⟯ := fun _ ↦
      hxk (by simpa using (IsIntegral.of_finite k (AdjoinSimple.gen k x)).map k⟮x⟯.val)
    rw [TauCeti.Algebra.trace_eq_zero_of_not_finite hnF,
      TauCeti.Algebra.trace_eq_zero_of_not_finite hnk]
    simp

/-- **Trace descent inside an ambient field.** Let `k ≤ F` be intermediate fields of `Ω`. If the
minimal polynomial of `x` over `F` has its coefficients in `k`, then the trace of `F⟮x⟯` over `F`
restricts on `k⟮x⟯` to the trace of `k⟮x⟯` over `k`. -/
theorem coe_trace_adjoin_simple_eq_of_coeff_minpoly_mem {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {k F : IntermediateField K Ω} (hkF : k ≤ F) {x : Ω}
    (h : ∀ n, ((minpoly F x).coeff n : Ω) ∈ k) (y : k⟮x⟯) :
    ((Algebra.trace F F⟮x⟯
        ⟨y, IntermediateField.restrictScalars_adjoin_le_of_le hkF {x} y.property⟩ : F) : Ω) =
      (Algebra.trace k k⟮x⟯ y : Ω) := by
  have hy : (y : Ω) ∈ F⟮x⟯ := IntermediateField.restrictScalars_adjoin_le_of_le hkF {x} y.property
  set B := F⟮x⟯
  let : Algebra k F := (inclusion hkF).toAlgebra
  let : Algebra k B := ((algebraMap F B).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k B Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hlift : minpoly F (AdjoinSimple.gen F x) ∈ lifts (algebraMap k F) := by
    rw [minpoly_gen, lifts_iff_coeff_lifts]
    exact fun n ↦ ⟨⟨_, h n⟩, rfl⟩
  -- Transport `k⟮gen⟯ ⊆ F⟮x⟯` to `k⟮x⟯ ⊆ Ω` along the inclusion `F⟮x⟯ → Ω`.
  have hmap : (k⟮AdjoinSimple.gen F x⟯).map (IsScalarTower.toAlgHom k B Ω) = k⟮x⟯ := by
    rw [adjoin_map, Set.image_singleton, IsScalarTower.toAlgHom_apply,
      AdjoinSimple.algebraMap_gen]
  let e : k⟮AdjoinSimple.gen F x⟯ ≃ₐ[k] k⟮x⟯ :=
    (equivMap _ (IsScalarTower.toAlgHom k B Ω)).trans (equivOfEq hmap)
  have hb : (⟨y, hy⟩ : B) ∈ k⟮AdjoinSimple.gen F x⟯ := by
    have hy' : (y : Ω) ∈ (k⟮AdjoinSimple.gen F x⟯).map (IsScalarTower.toAlgHom k B Ω) := by
      rw [hmap]
      exact y.property
    obtain ⟨w, hw, hwy⟩ := (mem_map _).1 hy'
    rwa [show w = (⟨y, hy⟩ : B) from Subtype.ext hwy] at hw
  have key := trace_adjoin_simple_of_minpoly_mem_lifts (adjoin_adjoinSimple_gen_eq_top x) hlift
    ⟨_, hb⟩
  have htr := Algebra.trace_eq_of_algEquiv e ⟨_, hb⟩
  -- `e` acts on underlying elements of `Ω` as the identity.
  rw [show e ⟨_, hb⟩ = y from Subtype.ext rfl] at htr
  rw [htr]
  exact congrArg Subtype.val key

end SimpleBaseChange

end TauCeti

namespace IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Algebra.IsAlgebraic K L]

/-- The subspace of an intermediate field on which the normalized trace to another
intermediate field vanishes. -/
noncomputable def normalizedTraceKer (E F : IntermediateField K L) :
    Submodule K L := F.toSubmodule ⊓ ((Algebra.normalizedTrace E L).restrictScalars K).ker

/-- Membership means lying in the intermediate field with normalized trace zero. -/
@[simp]
theorem mem_normalizedTraceKer (E F : IntermediateField K L) {x : L} :
    x ∈ E.normalizedTraceKer F ↔ x ∈ F ∧ Algebra.normalizedTrace E L x = 0 := by
  simp [normalizedTraceKer, Submodule.mem_inf, LinearMap.mem_ker]

/-- The difference of an automorphism and the identity on the invariant trace-zero subspace. -/
noncomputable def normalizedTraceKerSub (E F : IntermediateField K L)
    (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a) (hF : ∀ x ∈ F, σ x ∈ F) :
    E.normalizedTraceKer F →ₗ[K] E.normalizedTraceKer F :=
  ((σ.toLinearMap - LinearMap.id).comp
    (E.normalizedTraceKer F).subtype).codRestrict
    (E.normalizedTraceKer F) fun x ↦ by
      have hx := (mem_normalizedTraceKer E F).mp x.property
      simp only [mem_normalizedTraceKer, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Submodule.subtype_apply, AlgEquiv.toLinearMap_apply]
      refine ⟨F.sub_mem (hF x hx.1) hx.1, ?_⟩
      rw [map_sub, TauCeti.Algebra.normalizedTrace_apply_eq_of_fix_intermediateField E σ hfix,
        sub_self]

/-- On underlying field elements the kernel endomorphism is the automorphism minus identity. -/
@[simp]
theorem coe_normalizedTraceKerSub_apply (E F : IntermediateField K L)
    (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a) (hF : ∀ x ∈ F, σ x ∈ F)
    (x : E.normalizedTraceKer F) :
    (E.normalizedTraceKerSub F σ hfix hF x : L) = σ (x : L) - x := by
  rfl

/-- An injective difference on underlying vectors is injective on the normalized trace kernel. -/
theorem normalizedTraceKerSub_injective (E F : IntermediateField K L)
    (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a) (hF : ∀ x ∈ F, σ x ∈ F)
    (hinj : ∀ x ∈ F, Algebra.normalizedTrace E L x = 0 → σ x - x = 0 → x = 0) :
    Function.Injective (E.normalizedTraceKerSub F σ hfix hF) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hm := (mem_normalizedTraceKer E F).mp x.property
  have hzero := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  apply Subtype.ext
  exact hinj x hm.1 hm.2 (by simpa only [coe_normalizedTraceKerSub_apply,
    Submodule.coe_zero] using hzero)

/-- An injective difference on the trace kernel of a finite-dimensional invariant subfield
is surjective on the same kernel. -/
theorem exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_injective
    (E F : IntermediateField K L) [FiniteDimensional K F] (σ : L ≃ₐ[K] L)
    (hfix : ∀ a : E, σ (a : L) = a) (hF : ∀ x ∈ F, σ x ∈ F)
    (hinj : ∀ x ∈ F, Algebra.normalizedTrace E L x = 0 → σ x - x = 0 → x = 0)
    {x : L} (hx : x ∈ F) (h0 : Algebra.normalizedTrace E L x = 0) :
    ∃ y ∈ F, Algebra.normalizedTrace E L y = 0 ∧ σ y - y = x := by
  have hle : E.normalizedTraceKer F ≤ F.toSubmodule := inf_le_left
  -- The coercions of F and F.toSubmodule to types give the same subtype of L.
  have : FiniteDimensional K F.toSubmodule := ‹FiniteDimensional K F›
  have : FiniteDimensional K (E.normalizedTraceKer F) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp
    (E.normalizedTraceKerSub_injective F σ hfix hF hinj)
    ⟨x, (E.mem_normalizedTraceKer F).mpr ⟨hx, h0⟩⟩
  have hm := (E.mem_normalizedTraceKer F).mp y.property
  exact ⟨y, hm.1, hm.2, by
    simpa only [IntermediateField.coe_normalizedTraceKerSub_apply] using congrArg Subtype.val hy⟩

/-- An injective difference on the trace kernel of a union of invariant finite-dimensional
subfields is surjective on the kernel of that union. -/
theorem exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_finiteDimensional_cover {ι : Sort*}
    (E F : IntermediateField K L) (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a)
    (A : ι → IntermediateField K L) [∀ n, FiniteDimensional K (A n)]
    (hAF : ∀ n, A n ≤ F) (hcover : ∀ x ∈ F, ∃ n, x ∈ A n)
    (hA : ∀ n x, x ∈ A n → σ x ∈ A n)
    (hinj : ∀ x ∈ F, Algebra.normalizedTrace E L x = 0 → σ x - x = 0 → x = 0)
    {x : L} (hx : x ∈ F) (h0 : Algebra.normalizedTrace E L x = 0) :
    ∃ y ∈ F, Algebra.normalizedTrace E L y = 0 ∧ σ y - y = x := by
  obtain ⟨m, hm⟩ := hcover x hx
  obtain ⟨y, hy, hy0, he⟩ := E.exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_injective (A m)
    σ hfix (hA m) (fun z hz ↦ hinj z (hAF m hz)) hm h0
  exact ⟨y, hAF m hy, hy0, he⟩

end IntermediateField

namespace Module.Basis

/-- The discriminant of a basis `1, α` of an `R`-algebra `S`, indexed by `Fin 2`, is
`tr(α)² - 4 N(α)`. The basis makes `S` a quadratic algebra over `R`, so this is
`TauCeti.Algebra.discr_one_elem_eq_trace_sq_sub_four_mul_norm` read in the basis. -/
theorem discr_eq_trace_sq_sub_four_mul_norm {R S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] (b : Basis (Fin 2) R S) (hb : b 0 = 1) :
    Algebra.discr R b = Algebra.trace R S (b 1) ^ 2 - 4 * Algebra.norm R (b 1) := by
  have := Algebra.IsQuadraticExtension.of_basis b
  have hb' : ⇑b = ![1, b 1] := by
    ext i
    fin_cases i <;> simp [hb]
  rw [congrArg (Algebra.discr R) hb', TauCeti.Algebra.discr_one_elem_eq_trace_sq_sub_four_mul_norm]

end Module.Basis

namespace NumberField

/-- In a number field, an irrational element whose square is rational has trace zero. -/
theorem trace_eq_zero_of_sq_ratCast {K : Type*} [Field K] [NumberField K]
    {x : K} {r : ℚ} (hx2 : x ^ 2 = algebraMap ℚ K r) (hx : x ∉ (algebraMap ℚ K).range) :
    Algebra.trace ℚ K x = 0 :=
  TauCeti.Algebra.trace_eq_zero_of_sq_algebraMap_of_not_mem_range hx2 hx

end NumberField
