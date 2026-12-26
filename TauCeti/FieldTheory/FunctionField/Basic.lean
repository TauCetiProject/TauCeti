/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.FunctionField
public import TauCeti.FieldTheory.IntermediateField.FieldRange
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Finiteness.Small

/-!
# Algebraic function fields of one variable

This file defines an algebraic function field intrinsically: no rational parameter is chosen.
It proves that every transcendental element is a valid parameter and generates a function field
of its own, compares the intrinsic notion with Mathlib's chosen-parameter `FunctionField`, and
characterizes it by finite generation and transcendence degree one. The notion is invariant under
`k`-algebra isomorphisms (`TauCeti.IsFunctionField.of_algEquiv`), and a function field over
`k : Type u` is `u`-small (`TauCeti.IsFunctionField.small`), so it has a copy in the universe of
`k`.

It then records how the notion behaves along a change of the field on either side: a finite
extension of `F` is again a function field over `k`, an algebraic descent `F / E` preserves
transcendence degree one and makes `E` a function field over `k`, and an intermediate field `k'`
of `F / k` is a legitimate base for `F` exactly when `k' / k` is algebraic
(`TauCeti.isFunctionField_base_iff_isAlgebraic`).

The definition and the independence-of-parameter result follow Stichtenoth, *Algebraic Function
Fields and Codes*, second edition, Definition 1.1.1 and Remark 1.1.2.
-/

public section

noncomputable section

open IntermediateField

namespace TauCeti

universe u v w

variable (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]

/-- A field `F` is an algebraic function field of one variable over `k` if it is finite over
`k(x)` for some element `x` transcendental over `k`.

Unlike Mathlib's `FunctionField`, this proposition does not depend on a chosen embedding of the
rational function field. It is intentionally an explicit proposition rather than a typeclass. -/
def IsFunctionField : Prop :=
  ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F

variable {k F}

namespace IsFunctionField

/-- A field finite over `k(x)` for a transcendental `x` is an algebraic function field. -/
theorem of_finiteDimensional_adjoin {x : F} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ F] : IsFunctionField k F :=
  ⟨x, hx, ‹_›⟩

/-- An algebraic function field contains an element transcendental over its base field. -/
theorem exists_transcendental (hF : IsFunctionField k F) : ∃ x : F, Transcendental k x :=
  hF.imp fun _ hx ↦ hx.1

/-- Every transcendental element of an algebraic function field is a rational parameter: the
field is finite over the intermediate field it generates. -/
theorem finiteDimensional_adjoin (hF : IsFunctionField k F) {y : F}
    (hy : Transcendental k y) : FiniteDimensional k⟮y⟯ F := by
  -- This proof adapts Mathlib's `FunctionField.finiteDimensional_of_adjoin_transcendental` to
  -- the intrinsic predicate defined here.
  obtain ⟨x, hx, hfinite⟩ := hF
  let Fyx := restrictScalars k k⟮y⟯⟮x⟯
  let Fxy := restrictScalars k k⟮x⟯⟮y⟯
  let : Algebra k⟮y⟯ Fyx := k⟮y⟯⟮x⟯.algebra
  let : Module k⟮y⟯ Fyx := Algebra.toModule
  let : SMul k⟮y⟯ Fyx := Algebra.toSMul
  let : Algebra k⟮x⟯ Fxy := k⟮x⟯⟮y⟯.algebra
  let : Module k⟮x⟯ Fxy := Algebra.toModule
  let : SMul k⟮x⟯ Fxy := Algebra.toSMul
  let : FiniteDimensional k⟮x⟯ F := hfinite
  have : Algebra.IsAlgebraic k⟮x⟯ F := Algebra.IsAlgebraic.of_finite k⟮x⟯ F
  have hx_over_y : IsAlgebraic k⟮y⟯ x :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton hx hy
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y)))
  have : FiniteDimensional k⟮y⟯ Fyx :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hx_over_y)
  have : FiniteDimensional Fyx F := by
    unfold Fyx
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮x⟯ Fxy F := isScalarTower_mid' k⟮x⟯⟮y⟯
    exact FiniteDimensional.right k⟮x⟯ Fxy F
  have : IsScalarTower k⟮y⟯ Fyx F := isScalarTower_mid' k⟮y⟯⟮x⟯
  exact FiniteDimensional.trans k⟮y⟯ Fyx F

/-- **A function field is finite over every intermediate field containing a transcendental
element**: if `x ∈ E` is transcendental over `k`, then `F` is finite over `k(x) ⊆ E`, hence over
`E`. -/
theorem finiteDimensional_of_transcendental_mem (hF : IsFunctionField k F)
    {E : IntermediateField k F} {x : F} (hx : Transcendental k x) (hxE : x ∈ E) :
    FiniteDimensional E F := by
  have := hF.finiteDimensional_adjoin hx
  let _ : Algebra k⟮x⟯ E := (inclusion (adjoin_simple_le_iff.mpr hxE)).toRingHom.toAlgebra
  have : IsScalarTower k⟮x⟯ E F := .of_algebraMap_eq fun _ ↦ rfl
  exact FiniteDimensional.right k⟮x⟯ E F

/-- An algebraic function field is finitely generated as a field extension. -/
theorem essFiniteType (hF : IsFunctionField k F) : Algebra.EssFiniteType k F := by
  obtain ⟨x, -, hfinite⟩ := hF
  let : FiniteDimensional k⟮x⟯ F := hfinite
  let : Algebra.EssFiniteType k k⟮x⟯ :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton x))
  exact Algebra.EssFiniteType.comp k k⟮x⟯ F

end IsFunctionField

namespace IsFunctionField

/-- An algebraic function field has transcendence degree one. -/
theorem trdeg_eq_one (hF : IsFunctionField k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨x, hx, hfinite⟩ := hF
  let : FiniteDimensional k⟮x⟯ F := hfinite
  rw [← trdeg_add_eq k k⟮x⟯ (A := F),
    trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic k⟮x⟯ F), add_zero,
    hx.trdeg_adjoin_eq_one]

end IsFunctionField

/-- The rational function field is an algebraic function field over its coefficient field. -/
theorem IsFunctionField.ratFunc (k : Type u) [Field k] : IsFunctionField k (RatFunc k) := by
  refine ⟨RatFunc.X, RatFunc.transcendental_X, ?_⟩
  rw [RatFunc.adjoin_X]
  exact Module.Finite.top_left (RatFunc k) (RatFunc k)

/-- The field `k(α)` generated by an element `α` transcendental over `k` is an algebraic function
field over `k`: it is the rational function field in `α`, presented inside an ambient field. -/
theorem _root_.Transcendental.isFunctionField_adjoin {E : Type*} [Field E] [Algebra k E] {α : E}
    (hα : Transcendental k α) : IsFunctionField k k⟮α⟯ := by
  refine ⟨AdjoinSimple.gen k α, ?_, ?_⟩
  · rwa [← transcendental_algebraMap_iff (algebraMap k⟮α⟯ E).injective,
      AdjoinSimple.algebraMap_gen]
  · rw [IntermediateField.adjoin_adjoinSimple_gen_eq_top]
    exact Module.Finite.top_left _ _

/-- With a chosen embedding of the rational function field, the intrinsic predicate agrees with
Mathlib's `FunctionField`. -/
theorem isFunctionField_iff_functionField [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] : IsFunctionField k F ↔ FunctionField k F := by
  let y : F := algebraMap (RatFunc k) F RatFunc.X
  have hy : Transcendental k y :=
    (transcendental_algebraMap_iff (R := k)
      (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X
  constructor
  · intro hF
    let : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin hy
    let f := IsScalarTower.toAlgHom k (RatFunc k) F
    have hrange : f.fieldRange = k⟮y⟯ := by
      rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map]
      simp only [Set.image_singleton, f, IsScalarTower.coe_toAlgHom', y]
    let : FiniteDimensional f.fieldRange F := hrange.symm ▸ inferInstance
    exact f.finiteDimensional_of_fieldRange (fun z ↦ by
      simp only [f, IsScalarTower.coe_toAlgHom'])
  · intro hF
    let : FunctionField k F := hF
    exact ⟨y, hy, FunctionField.FiniteDimensional.adjoin_algebraMap_X⟩

/-- For a finitely generated field extension, being an algebraic function field is equivalent to
having transcendence degree one. -/
theorem isFunctionField_iff_trdeg_eq_one [Algebra.EssFiniteType k F] :
    IsFunctionField k F ↔ Algebra.trdeg k F = 1 := by
  refine ⟨IsFunctionField.trdeg_eq_one, fun htr ↦ ?_⟩
  let : Algebra.Transcendental k F := trdeg_ne_zero_iff.mp (htr ▸ one_ne_zero)
  obtain ⟨x, hx⟩ := Algebra.Transcendental.transcendental (R := k) (A := F)
  have htower := trdeg_add_eq k k⟮x⟯ (A := F)
  rw [hx.trdeg_adjoin_eq_one, htr] at htower
  have hzero : Algebra.trdeg k⟮x⟯ F = 0 := by
    rcases Cardinal.add_eq_left_iff.mp htower with h | h
    · exfalso
      have : Cardinal.aleph0 ≤ (1 : Cardinal) := (le_max_left _ _).trans h
      exact Cardinal.one_lt_aleph0.2 this
    · exact h
  let : Algebra.EssFiniteType k⟮x⟯ F := Algebra.EssFiniteType.of_comp k k⟮x⟯ F
  let : Algebra.IsAlgebraic k⟮x⟯ F := trdeg_eq_zero_iff.mp hzero
  exact ⟨x, hx, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

/-- Being an algebraic function field is invariant under a `k`-algebra isomorphism, which may
change the universe of the field. -/
theorem IsFunctionField.of_algEquiv {F₁ : Type w} [Field F₁] [Algebra k F₁]
    (hF : IsFunctionField k F) (e : F ≃ₐ[k] F₁) : IsFunctionField k F₁ := by
  have : Algebra.EssFiniteType k F₁ := (Algebra.EssFiniteType.iff_of_algEquiv e).1 hF.essFiniteType
  rw [isFunctionField_iff_trdeg_eq_one]
  apply Cardinal.lift_injective.{v}
  rw [← e.lift_trdeg_eq, hF.trdeg_eq_one, Cardinal.lift_one, Cardinal.lift_one]

/-- An algebraic function field over `k : Type u` is `u`-small, being finite over a copy of the
rational function field over `k`. So it can be replaced by its copy `Shrink.{u} F` in the
universe of `k`. -/
theorem IsFunctionField.small (hF : IsFunctionField k F) : Small.{u} F := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have := hF.finiteDimensional_adjoin hx
  have : Small.{u} k⟮x⟯ := small_of_surjective (RatFunc.algEquivOfTranscendental x hx).surjective
  exact Module.Finite.small k⟮x⟯ F

/-- A finitely generated field extension `F / k` with a transcendental element is an algebraic
function field as soon as it maps into a nontrivial `k`-algebra of transcendence degree at most
one. The map is automatically injective, since `F` is a field. -/
theorem IsFunctionField.of_algHom_of_trdeg_le_one [Algebra.EssFiniteType k F] {A : Type*}
    [CommRing A] [Nontrivial A] [Algebra k A] (f : F →ₐ[k] A) (hA : Algebra.trdeg k A ≤ 1)
    {x : F} (hx : Transcendental k x) : IsFunctionField k F := by
  rw [isFunctionField_iff_trdeg_eq_one]
  have hle := (Cardinal.lift_le.mpr hA).trans' (lift_trdeg_le_of_injective f f.toRingHom.injective)
  rw [Cardinal.lift_one, Cardinal.lift_le_one_iff] at hle
  exact le_antisymm hle (Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr
      (Algebra.transcendental_def.mpr ⟨_, hx⟩)))

/-- An algebraic extension of an algebraic function field still has transcendence degree one over
the base field, whether or not it is again finitely generated. -/
theorem IsFunctionField.trdeg_eq_one_of_isAlgebraic {E : Type*} [Field E] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] [Algebra.IsAlgebraic F E] (hF : IsFunctionField k F) :
    Algebra.trdeg k E = 1 := by
  apply Cardinal.lift_injective
  rw [← lift_trdeg_add_eq k F E,
    trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic F E), Cardinal.lift_zero,
    add_zero, hF.trdeg_eq_one, Cardinal.lift_one]
  simp

/-- **A finitely generated field containing a transcendental `x` and algebraic over `L(x)`
is a function field over `L`.** If `x` is transcendental over `L` and every element of a finite
set `T ∋ x` is algebraic over `L⟮x⟯`, then `L(T)` is an algebraic function field over `L`. -/
theorem _root_.Transcendental.isFunctionField_adjoin_of_forall_isAlgebraic {L E : Type*} [Field L]
    [Field E] [Algebra L E] {x : E} (hx : Transcendental L x) {T : Set E} (hT : T.Finite)
    (hxT : x ∈ T) (halg : ∀ y ∈ T, IsAlgebraic L⟮x⟯ y) :
    TauCeti.IsFunctionField L (adjoin L T) := by
  have : Algebra.EssFiniteType L (adjoin L T) := essFiniteType_iff.mpr (fg_adjoin_of_finite hT)
  -- `L(T)` lies in the relative algebraic closure `A` of `L⟮x⟯` in `E`, of transcendence degree
  -- one over `L`; `x` gives the lower bound.
  let A := algebraicClosure L⟮x⟯ E
  have hle : adjoin L T ≤ A.restrictScalars L :=
    adjoin_le_iff.mpr fun y hy ↦ mem_algebraicClosure_iff.mpr (halg y hy)
  -- The inclusion `L(T) ⊆ A`; the two are intermediate fields over different base fields, so
  -- `IntermediateField.inclusion` does not apply.
  let ι : adjoin L T →ₐ[L] A :=
    { toFun z := ⟨z, hle z.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  have hA : Algebra.trdeg L A = 1 :=
    hx.isFunctionField_adjoin.trdeg_eq_one_of_isAlgebraic
  have hx' : Transcendental L (⟨x, subset_adjoin L T hxT⟩ : adjoin L T) :=
    (transcendental_algebraMap_iff (algebraMap (adjoin L T) E).injective).mp hx
  exact .of_algHom_of_trdeg_le_one ι hA.le hx'

/-- A finite extension of an algebraic function field is an algebraic function field over the
same base field. No separability hypothesis is needed. -/
theorem IsFunctionField.finite_extension {E : Type*} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [FiniteDimensional F E] (hF : IsFunctionField k F) :
    IsFunctionField k E := by
  let : Algebra.EssFiniteType k F := hF.essFiniteType
  let : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k F E
  rw [isFunctionField_iff_trdeg_eq_one]
  exact hF.trdeg_eq_one_of_isAlgebraic

/-- If `F / k` is a function field and `F` is algebraic over an embedded commutative
`k`-algebra `E`, then `E / k` has transcendence degree one. The algebra `E` need not be a field. -/
theorem IsFunctionField.trdeg_eq_one_of_isAlgebraic_top {E : Type w} [CommRing E] [Algebra k E]
    [Algebra E F] [IsScalarTower k E F] [FaithfulSMul E F] [Algebra.IsAlgebraic E F]
    (hF : IsFunctionField k F) : Algebra.trdeg k E = 1 := by
  have : Nontrivial E := (algebraMap E F).domain_nontrivial
  apply Cardinal.lift_injective.{v, w}
  have h := lift_trdeg_add_eq k E F
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic E F),
    Cardinal.lift_zero, add_zero, hF.trdeg_eq_one, Cardinal.lift_one] at h
  simpa using h

/-- If `F / k` is a function field and `F / E` is algebraic, then `E / k` is a function field.
A transcendental element of `E` is a rational parameter for both `F` and `E`. -/
theorem IsFunctionField.of_isAlgebraic_top {E : Type w} [Field E] [Algebra k E]
    [Algebra E F] [IsScalarTower k E F] [Algebra.IsAlgebraic E F]
    (hF : IsFunctionField k F) : IsFunctionField k E := by
  have htr : Algebra.trdeg k E = 1 := hF.trdeg_eq_one_of_isAlgebraic_top
  have htrans : Algebra.Transcendental k E := trdeg_ne_zero_iff.mp (htr ▸ one_ne_zero)
  obtain ⟨x, hx⟩ := htrans.transcendental
  have hxF : Transcendental k (algebraMap E F x) :=
    (transcendental_algebraMap_iff (algebraMap E F).injective).2 hx
  let f : k⟮x⟯ →ₐ[k] F := (IsScalarTower.toAlgHom k E F).comp (k⟮x⟯).val
  have hrange : f.fieldRange = k⟮algebraMap E F x⟯ :=
    SetLike.coe_injective (IntermediateField.range_algebraMap_adjoin_simple x)
  have hfinite : FiniteDimensional f.fieldRange F := by
    rw [hrange]
    exact hF.finiteDimensional_adjoin hxF
  have hfiniteF : FiniteDimensional k⟮x⟯ F := by
    let : FiniteDimensional f.fieldRange F := hfinite
    exact f.finiteDimensional_of_fieldRange (fun z ↦ by
      simpa only [f, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        IntermediateField.coe_val, IntermediateField.algebraMap_apply] using
        (IsScalarTower.algebraMap_apply k⟮x⟯ E F z))
  let : FiniteDimensional k⟮x⟯ F := hfiniteF
  exact ⟨x, hx, FiniteDimensional.left k⟮x⟯ E F⟩

/-- **An algebraic function field is algebraic over every algebraic function field below it**: if
`E / k` and `F / k` are algebraic function fields and `F` is an `E`-algebra compatibly with `k`,
then `F / E` is algebraic, since both have transcendence degree one over `k`. So every
`k`-embedding of algebraic function fields is an algebraic extension. -/
theorem IsFunctionField.isAlgebraic_of_isFunctionField {E : Type w} [Field E] [Algebra k E]
    [Algebra E F] [IsScalarTower k E F] (hE : IsFunctionField k E) (hF : IsFunctionField k F) :
    Algebra.IsAlgebraic E F := by
  rw [← trdeg_eq_zero_iff]
  have h := lift_trdeg_add_eq k E F
  rw [hE.trdeg_eq_one, hF.trdeg_eq_one, Cardinal.lift_one, Cardinal.lift_one] at h
  have hz : Cardinal.lift.{w} (Algebra.trdeg E F) ≤ 0 :=
    (Cardinal.add_le_add_iff_of_lt_aleph0 Cardinal.one_lt_aleph0).mp <| by
      rw [zero_add, add_comm, h]
  simpa using hz

/-! ### Change of base field -/

section BaseChange

variable {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F]

/-- An intermediate field `k'` between `k` and an algebraic function field `F / k` over which `F`
is again an algebraic function field is algebraic over `k`. -/
theorem IsFunctionField.isAlgebraic_base (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F) : Algebra.IsAlgebraic k k' :=
  isAlgebraic_of_trdeg_eq_one hF.trdeg_eq_one hF'.trdeg_eq_one

/-- Enlarging the base field of an algebraic function field by an algebraic extension inside it
leaves an algebraic function field (Stichtenoth, Corollary 1.1.16 and Definition 3.1.1): the new
base contributes no transcendence. -/
theorem IsFunctionField.of_isAlgebraic (hF : IsFunctionField k F) [Algebra.IsAlgebraic k k'] :
    IsFunctionField k' F := by
  have : Algebra.EssFiniteType k F := hF.essFiniteType
  have : Algebra.EssFiniteType k' F := Algebra.EssFiniteType.of_comp k k' F
  rw [isFunctionField_iff_trdeg_eq_one]
  rw [trdeg_eq_of_isAlgebraic_base (R := k)]
  exact hF.trdeg_eq_one

/-- Shrinking the base field of an algebraic function field along a finite extension leaves an
algebraic function field: if `F` is a function field over `k'` and `k'` is finite over `k`, then
`F` is a function field over `k`.  This is the converse of
`TauCeti.IsFunctionField.of_isAlgebraic` for the finite extensions that
`TauCeti.IsFunctionField.finiteDimensional_base` produces. -/
theorem IsFunctionField.of_finiteDimensional (hF' : IsFunctionField k' F)
    [FiniteDimensional k k'] : IsFunctionField k F := by
  have : Algebra.EssFiniteType k' F := hF'.essFiniteType
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k k' F
  rw [isFunctionField_iff_trdeg_eq_one]
  let : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  rw [← trdeg_eq_of_isAlgebraic_base (S := k')]
  exact hF'.trdeg_eq_one

/-- An intermediate field of an algebraic function field `F / k` is a legitimate base field for
`F` exactly when it is algebraic over `k`. -/
theorem isFunctionField_base_iff_isAlgebraic (hF : IsFunctionField k F) :
    IsFunctionField k' F ↔ Algebra.IsAlgebraic k k' :=
  ⟨hF.isAlgebraic_base, fun h ↦ have := h; hF.of_isAlgebraic⟩

end BaseChange

/-! ### Extensions of function fields -/

section Extension

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k' F'] [Algebra F F']
variable [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [Algebra.IsAlgebraic F F']

/-- **The base field of an extension of function fields is algebraic over the base field below**
(Stichtenoth, Definition 3.1.1 and the remark following it): in the tower of an extension
`F' / k'` of `F / k` with `F' / F` algebraic, the algebraicity of `k' / k` is not an assumption
but a theorem. -/
theorem IsFunctionField.isAlgebraic_baseExtension (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') : Algebra.IsAlgebraic k k' :=
  isAlgebraic_of_trdeg_eq_one (hF.trdeg_eq_one_of_isAlgebraic (E := F')) hF'.trdeg_eq_one

end Extension

end TauCeti
