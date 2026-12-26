/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.BasePointFree
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Conorm
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import Mathlib.RingTheory.Finiteness.Small

/-!
# Very ample divisors

A divisor `D` of a function field `F / k` is *very ample* when its complete linear system separates
points and tangent directions: an effective divisor `E` of degree at most two always imposes
`deg E` independent conditions on `L(D)`, that is `ℓ(D - E) = ℓ(D) - deg E`. Geometrically this is
the numerical criterion for the sections of `D` to embed the curve of `F` in projective space.

Over a field `k` that is not algebraically closed, the divisors `E` must be allowed to have
coefficients in a finite extension `k'` of `k`. A double cover of a conic without rational points,
for example, may have no divisor of degree two over `k` with two independent sections, although its
canonical map identifies the two points of each fibre, and these pairs are divisors of degree two
over quadratic extensions of `k`. So `TauCeti.Divisor.IsVeryAmple` tests the conorm of `D` in every
finite constant field extension `F' = F · k'`.

The definition is meant for a perfect field `k`, exact in `F`, where `ℓ(Con D) = ℓ(D)`. Over an
imperfect field `ℓ` can grow with the constants, and since `E = 0` is among the divisors tested, the
condition then fails for reasons unrelated to separating points.

## Main definitions

* `TauCeti.Divisor.IsVeryAmple`: every effective divisor of degree at most two over a finite
  constant field extension imposes independent conditions on the sections of `D`.

## Main results

* `TauCeti.Divisor.isVeryAmple_of_two_mul_genus_add_one_le`: a divisor of degree at least `2g + 1`
  is very ample.
* `TauCeti.Divisor.IsVeryAmple.isBasePointFree`: a very ample divisor is base-point-free.
* `TauCeti.Divisor.isVeryAmple_iff_of_linearlyEquivalent`: very ampleness depends only on the
  divisor class.
* `TauCeti.Divisor.isVeryAmple_iff_forall_dim_sub_ofPoint_sub_ofPoint`: over an algebraically closed
  field, `D` is very ample exactly when `ℓ(D - P - Q) = ℓ(D) - 2` for all places `P` and `Q`.
* `TauCeti.Divisor.IsVeryAmple.adjoin_div_riemannRochSpace_eq_top`: the ratios of sections of a very
  ample divisor generate `F`, so the map to projective space they define is birational onto its
  image.
* `TauCeti.Divisor.isVeryAmple_iff_three_le_degree_of_genus_eq_one` and
  `TauCeti.Divisor.isVeryAmple_iff_degree_pos_of_genus_eq_zero`: in genus one the very ample
  divisors are those of degree at least three, and in genus zero those of positive degree. So the
  bound `2g + 1` is sharp in both cases.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition IV.3.1 and
  Corollary IV.3.2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.5.17 and Theorem 3.6.3.
-/

public section

namespace TauCeti

open AlgebraicGeometry

universe u v u' v'

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- A divisor `D` of `F / k` is **very ample** when every effective divisor `E` of degree at most
two imposes `deg E` independent conditions on its sections, `ℓ(Con D - E) + deg E = ℓ(D)`, where `E`
ranges over the divisors of every finite constant field extension `F' = F · k'` with exact constant
field `k'`. Divisors `E` of `F / k` alone would not suffice.

This is the notion of a very ample divisor when `k` is perfect and exact in `F`; over an
algebraically closed field it is Hartshorne's criterion
(`isVeryAmple_iff_forall_dim_sub_ofPoint_sub_ofPoint`). The extensions are taken in the universes of
`k` and `F`; the condition then holds for finite extensions in every universe
(`IsVeryAmple.dim_conorm_sub_add_degree`). -/
def IsVeryAmple (D : Divisor k F) : Prop :=
  ∀ (k' : Type u) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
    [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [FiniteDimensional F F'],
    constantCompositum F k' F' = ⊤ → IsIntegrallyClosedIn k' F' →
      ∀ E : Divisor k' F', 0 ≤ E → degree E ≤ 2 →
        (dim (conorm k' F' D - E) : ℤ) + degree E = dim D

variable {D D' : Divisor k F}

/-- The defining property of a very ample divisor, as an `Iff` for rewriting. -/
theorem isVeryAmple_iff :
    IsVeryAmple D ↔
      ∀ (k' : Type u) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
        [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
        [FiniteDimensional k k'] [FiniteDimensional F F'],
        constantCompositum F k' F' = ⊤ → IsIntegrallyClosedIn k' F' →
          ∀ E : Divisor k' F', 0 ≤ E → degree E ≤ 2 →
            (dim (conorm k' F' D - E) : ℤ) + degree E = dim D :=
  Iff.rfl

/-- The condition defining very ampleness, for finite extensions `k' / k` in any universe. -/
theorem IsVeryAmple.dim_conorm_sub_add_degree {k' : Type u'} {F' : Type v'} [Field k'] [Field F']
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F']
    [IsScalarTower k F F'] [FiniteDimensional k k'] [FiniteDimensional F F'] (hD : IsVeryAmple D)
    (h : constantCompositum F k' F' = ⊤) (hex' : IsIntegrallyClosedIn k' F') {E : Divisor k' F'}
    (hE : 0 ≤ E) (hdeg : degree E ≤ 2) :
    (dim (conorm k' F' D - E) : ℤ) + degree E = dim D := by
  -- Copy `k'` to a field `L` in the universe of `k`, and `F'` to a field `M` in that of `F`.
  obtain ⟨L, ⟨eL⟩⟩ := (Module.Finite.small.{u} k k').equiv_small
  obtain ⟨M, ⟨eM⟩⟩ := (Module.Finite.small.{v} F F').equiv_small
  let : Field L := eL.symm.field
  let : Field M := eM.symm.field
  let σ : k' ≃+* L := eL.symm.ringEquiv.symm
  let τ : F' ≃+* M := eM.symm.ringEquiv.symm
  let : Algebra k L := (σ.toRingHom.comp (algebraMap k k')).toAlgebra
  let : Algebra k M := (τ.toRingHom.comp (algebraMap k F')).toAlgebra
  let : Algebra F M := (τ.toRingHom.comp (algebraMap F F')).toAlgebra
  let : Algebra L M := (τ.toRingHom.comp ((algebraMap k' F').comp σ.symm.toRingHom)).toAlgebra
  have hστ (c : k') : τ (algebraMap k' F' c) = algebraMap L M (σ c) := by
    simp [RingHom.algebraMap_toAlgebra]
  let σk : k' ≃ₐ[k] L := AlgEquiv.ofCommutes σ fun _ ↦ rfl
  let τF : F' ≃ₐ[F] M := AlgEquiv.ofCommutes τ fun _ ↦ rfl
  have : IsScalarTower k L M := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply k k' F']
  have : IsScalarTower k F M := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply k F F']
  have : FiniteDimensional k L := σk.toLinearEquiv.finiteDimensional
  have : FiniteDimensional F M := τF.toLinearEquiv.finiteDimensional
  have hLM : constantCompositum F L M = ⊤ := by
    have hle : constantCompositum F k' F' ≤ (constantCompositum F L M).comap τF.toAlgHom :=
      (constantCompositum_le_iff F k' F').mpr fun c ↦ by
        have hc := algebraMap_mem_constantCompositum F L M (σ c)
        rwa [← hστ] at hc
    refine eq_top_iff.mpr fun y _ ↦ ?_
    simpa using hle (h ▸ IntermediateField.mem_top : τF.symm y ∈ constantCompositum F k' F')
  have hE' : 0 ≤ Finsupp.domCongr (Place.equivOfRingEquiv σ τ hστ) E :=
    WeilDivisor.le_iff.mpr fun Q ↦ by
      simpa [WeilDivisor.coeff] using WeilDivisor.coeff_nonneg hE _
  have key := hD L M hLM (hex'.of_ringEquiv σ τ hστ) _ hE'
    (by rwa [degree_domCongr_equivOfRingEquiv])
  rwa [← domCongr_equivOfRingEquiv_conorm k' F' σ τ hστ (fun _ ↦ rfl) D, ← map_sub,
    dim_domCongr_equivOfRingEquiv, degree_domCongr_equivOfRingEquiv] at key

/-- An effective divisor `E` of degree at most two imposes `deg E` independent conditions on the
sections of a very ample divisor `D`: `ℓ(D - E) + deg E = ℓ(D)`. -/
theorem IsVeryAmple.dim_sub_add_degree (hD : IsVeryAmple D) (hex : IsIntegrallyClosedIn k F)
    {E : Divisor k F} (hE : 0 ≤ E) (hdeg : degree E ≤ 2) :
    (dim (D - E) : ℤ) + degree E = dim D := by
  simpa using hD k F (eq_top_iff.mpr fun x _ ↦ (constantCompositum F k F).algebraMap_mem x)
    hex E hE hdeg

/-- **Very ampleness is a property of the divisor class**: it passes to linearly equivalent
divisors. -/
theorem IsVeryAmple.of_linearlyEquivalent (hF : IsFunctionField k F)
    (h : (Place.orderSystem hF).LinearlyEquivalent D D') (hD : IsVeryAmple D) :
    IsVeryAmple D' := by
  intro k' F' _ _ _ _ _ _ _ _ _ _ hcomp hex' E hE hdeg
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hE' : (Place.orderSystem hF').LinearlyEquivalent (conorm k' F' D - E)
      (conorm k' F' D' - E) := by
    simpa only [sub_eq_add_neg] using (linearlyEquivalent_conorm k' F' hF hF' h).add (.refl _ (-E))
  rw [← dim_eq_of_linearlyEquivalent hF h, ← dim_eq_of_linearlyEquivalent hF' hE']
  exact hD k' F' hcomp hex' E hE hdeg

/-- Linearly equivalent divisors are very ample together. -/
theorem isVeryAmple_iff_of_linearlyEquivalent (hF : IsFunctionField k F)
    (h : (Place.orderSystem hF).LinearlyEquivalent D D') : IsVeryAmple D ↔ IsVeryAmple D' :=
  ⟨.of_linearlyEquivalent hF h, .of_linearlyEquivalent hF h.symm⟩

/-- **A divisor of degree at least `2g + 1` is very ample** (Hartshorne, Corollary IV.3.2(b), for an
algebraically closed field), over a perfect exact constant field. -/
theorem isVeryAmple_of_two_mul_genus_add_one_le [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hD : 2 * (genus k F : ℤ) + 1 ≤ degree D) :
    IsVeryAmple D := by
  intro k' F' _ _ _ _ _ _ _ _ _ _ hcomp hex' E _ hdeg
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hg : genus k' F' = genus k F := genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp
  have hdegD := degree_conorm_of_constantCompositum_eq_top hF hex hcomp D
  -- Riemann–Roch without correction term holds for `D` and for `Con D - E`.
  have hdim := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := D) (by omega)
  have hdim' := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF' hex'
    (D := conorm k' F' D - E) (by rw [degree_sub]; omega)
  rw [degree_sub] at hdim'
  omega

/-! ### Linear systems coming from a subfield -/

/-- **A linear system coming from a subfield vanishes on whole fibres.** Let `F / K` be finite, and
suppose that every function in `L(D)` comes from `K`. If a place `P` of `F` is not a base point of
`|D|`, then a section of `D` that vanishes at `P`, relative to `D`, vanishes on the whole fibre
`Con(P ∩ K)` through `P`: `L(D - P) = L(D - Con(P ∩ K))`. -/
theorem riemannRochSpace_sub_ofPoint_eq_of_forall_mem_fieldRange {K : Type*} [Field K] [Algebra k K]
    [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F] (hF : IsFunctionField k F)
    (hK : ∀ f ∈ riemannRochSpace D, f ∈ (algebraMap K F).fieldRange) {P : Place k F}
    (hP : dim (D - WeilDivisor.ofPoint P) < dim D) :
    riemannRochSpace (D - WeilDivisor.ofPoint P) =
      riemannRochSpace (D - conorm k F (WeilDivisor.ofPoint (P.restrict k K))) := by
  refine le_antisymm (fun f hf ↦ ?_)
    (riemannRochSpace_mono (sub_le_sub_left (ofPoint_le_conorm_ofPoint_restrict k F P) D))
  rcases eq_or_ne f 0 with rfl | hf0
  · exact zero_mem _
  obtain ⟨s, hs, hs0, hsP⟩ := (dim_sub_ofPoint_lt_iff hF P).mp hP
  have hfD := riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg P)) hf
  -- The ratio `f / s` comes from a function `c` of `K`, which vanishes at `P ∩ K`.
  obtain ⟨c, hc⟩ := div_mem (hK f hfD) (hK s hs)
  have hord (Q : Place k F) : Q.ord f = Place.ramificationIdx K Q * (Q.restrict k K).ord c +
      Q.ord s := by
    rw [← Place.ord_algebraMap_restrict k K Q, hc, Q.ord_div hf0 hs0, sub_add_cancel]
  rw [mem_riemannRochSpace_iff_neg_le_ord hf0] at hf hfD ⊢
  have hcP : 0 < (P.restrict k K).ord c := by
    have h := hf P
    rw [hord P, hsP, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at h
    exact pos_of_mul_pos_right (by omega) (Int.natCast_nonneg (Place.ramificationIdx K P))
  intro Q
  rw [WeilDivisor.coeff_sub, coeff_conorm]
  rcases eq_or_ne (Q.restrict k K) (P.restrict k K) with hQ | hQ
  · -- At a place `Q` over `P ∩ K` the ratio `f / s` has order at least `e(Q)`.
    rw [hord Q, hQ, WeilDivisor.coeff_ofPoint_self, mul_one]
    have hsQ := (mem_riemannRochSpace_iff_neg_le_ord hs0).mp hs Q
    nlinarith [Int.natCast_nonneg (Place.ramificationIdx K Q)]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, sub_zero]
    exact hfD Q

/-- If the sections of `D` lie in an intermediate field `K` of `F / k`, then the sections of `Con D`
over a finite separable constant field extension `F' = F · k'` lie in `K · k'`. -/
private theorem mem_constantCompositum_of_mem_riemannRochSpace_conorm {K : IntermediateField k F}
    {k' : Type u'} {F' : Type v'} [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
    [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable k k'] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤)
    (hK : ∀ f ∈ riemannRochSpace D, f ∈ K) {f : F'}
    (hf : f ∈ riemannRochSpace (conorm k' F' D)) : f ∈ constantCompositum K k' F' := by
  rw [riemannRochSpace_conorm_eq_span hex h hF] at hf
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact (constantCompositum K k' F').algebraMap_mem ⟨g, hK g hg⟩
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul c _ _ hx =>
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_constantCompositum K k' F' c) hx

/-- If the sections of `D` lie in a proper subfield `K` over which `F` is finite, and the places
of `F` over a place `q` of `K` become rational over `k'`, then `D` is not very ample: over `k'` the
fibre over `q` contains two points that `D` does not separate. -/
private theorem not_isVeryAmple_of_two_le_finrank {K : IntermediateField k F}
    [FiniteDimensional K F] {k' : Type u'} {F' : Type v'} [Field k'] [Field F'] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [Normal k k'] [Algebra.IsSeparable k k'] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤)
    (hK : ∀ f ∈ riemannRochSpace D, f ∈ K) (hn : 2 ≤ Module.finrank K F) {q : Place k K}
    (hq : ∀ P : Place k F, P.restrict k K = q → Nonempty (P.ResidueField →ₐ[k] k')) :
    ¬ IsVeryAmple D := by
  intro hD
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have hex' : IsIntegrallyClosedIn k' F' := hex.of_constantCompositum_eq_top h
  have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) h
  -- `K' = K · k'` satisfies `[F' : K'] = [F : K]`, and the sections of `Con D` lie in `K'`.
  let K' := constantCompositum K k' F'
  let : Algebra k' K' := constantCompositumAlgebra K k' F'
  have : IsScalarTower k' K' F' := isScalarTower_constantCompositum K k' F'
  have : IsScalarTower k k' K' := isScalarTower_base_constantCompositum k K k' F'
  have hn' : Module.finrank K' F' = Module.finrank K F :=
    finrank_over_constantCompositum_eq_finrank_of_constantCompositum_eq_top (E := K) hex h
  have : FiniteDimensional K' F' := Module.finite_of_finrank_pos (by omega)
  have hK' : IsFunctionField k' K' := hF'.of_isAlgebraic_top
  have hsec : ∀ f ∈ riemannRochSpace (conorm k' F' D), f ∈ (algebraMap K' F').fieldRange :=
    fun f hf ↦ ⟨⟨f, mem_constantCompositum_of_mem_riemannRochSpace_conorm hF hex h hK hf⟩, rfl⟩
  -- The fibre of `F' / K'` over a place `p` above `q` has degree at least two and consists of
  -- rational places, so it contains a divisor `P₁ + P₂`.
  have : FiniteDimensional K K' := finiteDimensional_of_constantCompositum_eq_top (k := k)
    ((constantCompositum_eq_top_iff K k' F' K').mpr rfl)
  obtain ⟨p, rfl : p.restrict k K = q⟩ := Place.restrict_surjective hK' q
  have hsupp (P : Place k' F') (hP : P ∈ (conorm k' F' (WeilDivisor.ofPoint p)).support) :
      P.restrict k' K' = p := by
    rwa [mem_support_conorm_iff, WeilDivisor.support_ofPoint, Finset.mem_singleton] at hP
  have hrat (P : Place k' F') (hP : P ∈ (conorm k' F' (WeilDivisor.ofPoint p)).support) :
      P.degree = 1 := by
    obtain ⟨φ⟩ := hq (P.restrict k F) (by
      rw [Place.restrict_restrict, ← hsupp P hP, Place.restrict_restrict])
    exact Place.degree_eq_one_of_constantCompositum_eq_top hF hex h P φ
  obtain ⟨P₁, hP₁, P₂, hP₂, hle⟩ := exists_ofPoint_add_ofPoint_le
    (conorm_nonneg k' F' (WeilDivisor.ofPoint_nonneg p)) (by
      rw [degree_conorm_of_finrank_eq_one k' F' hK' (Module.finrank_self k'), hn', degree_ofPoint]
      have := p.one_le_degree_of_isFunctionField hK'
      exact_mod_cast Nat.mul_le_mul hn this) hrat
  -- Very ampleness makes `P₁` and `P₁ + P₂` impose one and two conditions on `L(Con D)`, but a
  -- section vanishing at `P₁` vanishes on the whole fibre.
  have hP₁0 := WeilDivisor.ofPoint_nonneg P₁
  have h₀ := hD.dim_conorm_sub_add_degree h hex' le_rfl (by simp)
  have h₁ := hD.dim_conorm_sub_add_degree h hex' hP₁0 (by simp [hrat P₁ hP₁])
  have h₂ := hD.dim_conorm_sub_add_degree h hex' (add_nonneg hP₁0 (WeilDivisor.ofPoint_nonneg P₂))
    (by simp [hrat P₁ hP₁, hrat P₂ hP₂])
  simp only [sub_zero, degree_zero, degree_add, degree_ofPoint, hrat P₁ hP₁,
    hrat P₂ hP₂] at h₀ h₁ h₂
  have heq := riemannRochSpace_sub_ofPoint_eq_of_forall_mem_fieldRange hF' hsec (P := P₁) (by omega)
  rw [hsupp P₁ hP₁] at heq
  have hdim := dim_mono hF' (sub_le_sub_left hle (conorm k' F' D))
  rw [dim_def, ← heq, ← dim_def] at hdim
  omega

/-! ### Consequences of very ampleness over a perfect field -/

section PerfectField

variable [PerfectField k]

/-- **A very ample divisor is base-point-free**, over a perfect exact constant field: removing a
place of any degree lowers `ℓ`. -/
theorem IsVeryAmple.isBasePointFree (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hD : IsVeryAmple D) : IsBasePointFree D := by
  rw [isBasePointFree_iff]
  -- After a finite extension of constants, a place `P'` of degree one lies over `P`, and
  -- `L(Con (D - P))` lies in `L(Con D - P')`.
  intro P
  have := P.isSeparable_residueField_of_perfectField hF
  obtain ⟨F', k', _, _, hcomp, hrat⟩ :=
    Place.exists_constantCompositum_eq_top_and_forall_degree_eq_one hF hex P
  have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  obtain ⟨P', rfl : P'.restrict k F = P⟩ := Place.restrict_surjective hF' P
  have h := hD.dim_conorm_sub_add_degree hcomp (hex.of_constantCompositum_eq_top hcomp)
    (WeilDivisor.ofPoint_nonneg P') (by simp [hrat P' rfl])
  rw [degree_ofPoint, hrat P' rfl] at h
  have hle := dim_mono hF' (sub_le_sub_left (ofPoint_le_conorm_ofPoint_restrict (k := k)
    (F := F) k' F' P') (conorm k' F' D))
  rw [← map_sub, dim_conorm hex hcomp hF] at hle
  omega

/-- A very ample divisor over a perfect exact constant field has at least two linearly independent
sections. -/
theorem IsVeryAmple.two_le_dim (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hD : IsVeryAmple D) : 2 ≤ dim D := by
  -- Test very ampleness on twice a place of degree one of a finite extension of constants.
  obtain ⟨P⟩ := Place.nonempty hF
  have := P.isSeparable_residueField_of_perfectField hF
  obtain ⟨F', k', _, _, hcomp, hrat⟩ :=
    Place.exists_constantCompositum_eq_top_and_forall_degree_eq_one hF hex P
  have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  obtain ⟨P', rfl : P'.restrict k F = P⟩ :=
    Place.restrict_surjective (hF.of_constantCompositum_eq_top hcomp) P
  have hP' := WeilDivisor.ofPoint_nonneg P'
  have h := hD.dim_conorm_sub_add_degree hcomp (hex.of_constantCompositum_eq_top hcomp)
    (add_nonneg hP' hP') (by simp [hrat P' rfl])
  simp only [degree_add, degree_ofPoint, hrat P' rfl] at h
  omega

/-- **The sections of a very ample divisor generate the function field**, over a perfect exact
constant field. -/
theorem IsVeryAmple.adjoin_riemannRochSpace_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hD : IsVeryAmple D) :
    IntermediateField.adjoin k (riemannRochSpace D : Set F) = ⊤ := by
  set K := IntermediateField.adjoin k (riemannRochSpace D : Set F)
  have hK : ∀ f ∈ riemannRochSpace D, f ∈ K := fun _ hf ↦ IntermediateField.subset_adjoin k _ hf
  obtain ⟨x, hxD, hx⟩ := exists_mem_riemannRochSpace_transcendental hF hex (hD.two_le_dim hF hex)
  have := IsFunctionField.finiteDimensional_of_transcendental_mem hF hx (hK x hxD)
  have hpos : 0 < Module.finrank K F := Module.finrank_pos
  by_contra htop
  have hne : Module.finrank K F ≠ 1 := mt IntermediateField.finrank_eq_one_iff_eq_top.mp htop
  -- Split the residue fields of the places over some place `q` of `K` by a finite extension.
  obtain ⟨q⟩ := Place.nonempty (hF.of_isAlgebraic_top : IsFunctionField k K)
  have hfin := Place.finite_setOf_restrict_eq (k' := k) (F' := F) k K q
  obtain ⟨F', k', _, _, _, h, hemb, -⟩ :=
    Place.exists_constantCompositum_eq_top_nonempty_algHom hF hF hfin.toFinset ∅
      (fun R _ ↦ R.isSeparable_residueField_of_perfectField hF) (by simp)
  exact not_isVeryAmple_of_two_le_finrank hF hex h hK (by omega)
    (fun P hP ↦ hemb P (hfin.mem_toFinset.mpr hP)) hD

/-- **The ratios of sections of a very ample divisor generate the function field**, over a perfect
exact constant field: for every nonzero `h : F`, the quotients `f / h` with `f ∈ L(D)` generate `F`
over `k`. For `h ∈ L(D)` these are the rational functions of the map given by `|D|`, so this map is
birational onto its image. -/
theorem IsVeryAmple.adjoin_div_riemannRochSpace_eq_top (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hD : IsVeryAmple D) {h : F} (hh : h ≠ 0) :
    IntermediateField.adjoin k ((· / h) '' (riemannRochSpace D : Set F)) = ⊤ := by
  rw [← Units.val_mk0 hh, image_div_riemannRochSpace hF]
  exact (hD.of_linearlyEquivalent hF
    ((linearlyEquivalent_iff hF).mpr ⟨(Units.mk0 h hh)⁻¹, by simp⟩)).adjoin_riemannRochSpace_eq_top
      hF hex

/-! ### Very ample divisors in low genus -/

/-- **In positive genus a very ample divisor has degree at least three**, over a perfect exact
constant field. In genus two, for instance, a canonical divisor has degree two, so it is not
very ample, although it is base-point-free (`isBasePointFree_of_isRiemannRochDivisor`). -/
theorem IsVeryAmple.three_le_degree_of_genus_pos (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 0 < genus k F) (hD : IsVeryAmple D) :
    3 ≤ degree D := by
  have hdim := hD.two_le_dim hF hex
  -- An effective divisor `E` equivalent to `D` of degree at most two would give
  -- `ℓ(E) = ℓ(0) + deg E = deg E + 1`, which fails in positive genus.
  obtain ⟨E, hE, hDE⟩ := (riemannRochSpace_ne_bot_iff hF).mp
    ((one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
  have hdeg : degree E = degree D := (degree_eq_of_linearlyEquivalent hF hDE).symm
  rw [dim_eq_of_linearlyEquivalent hF hDE] at hdim
  by_contra! hlt
  have h := (hD.of_linearlyEquivalent hF hDE).dim_sub_add_degree hex hE (by omega)
  rw [sub_self, dim_zero_of_isIntegrallyClosedIn hF hex] at h
  have := dim_le_degree_of_genus_pos hF hex hg (A := E) (by omega)
  omega

/-- **In genus one a divisor is very ample exactly when its degree is at least three**, over a
perfect exact constant field: three times a rational point embeds an elliptic curve as a plane
cubic, while twice a rational point defines a map of degree two to the projective line. -/
theorem isVeryAmple_iff_three_le_degree_of_genus_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) : IsVeryAmple D ↔ 3 ≤ degree D :=
  ⟨fun hD ↦ hD.three_le_degree_of_genus_pos hF hex (by omega),
    fun h ↦ isVeryAmple_of_two_mul_genus_add_one_le hF hex (by omega)⟩

/-- **In genus zero a divisor is very ample exactly when its degree is positive**, over a perfect
exact constant field. The curve need not have a rational point: the anticanonical divisor of a
pointless conic is very ample. -/
theorem isVeryAmple_iff_degree_pos_of_genus_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0) : IsVeryAmple D ↔ 0 < degree D := by
  refine ⟨fun hD ↦ ?_, fun h ↦ isVeryAmple_of_two_mul_genus_add_one_le hF hex (by omega)⟩
  have hdim := hD.two_le_dim hF hex
  have h := dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF
    ((one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
  rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex] at h
  omega

end PerfectField

/-! ### Algebraically closed constant fields -/

/-- **Very ampleness over an algebraically closed field** (Hartshorne, Proposition IV.3.1(b)): `D`
is very ample exactly when `ℓ(D - P - Q) = ℓ(D) - 2` for all places `P` and `Q`, including `P = Q`.
The places `P ≠ Q` express that the sections of `D` separate points, and `P = Q` that they separate
tangent directions. -/
theorem isVeryAmple_iff_forall_dim_sub_ofPoint_sub_ofPoint [IsAlgClosed k]
    (hF : IsFunctionField k F) :
    IsVeryAmple D ↔ ∀ P Q : Place k F,
      dim (D - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) + 2 = dim D := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hone (P : Place k F) : degree (WeilDivisor.ofPoint P) = 1 := by
    simp [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
  refine ⟨fun hD P Q ↦ ?_, fun H k' F' _ _ _ _ _ _ _ _ _ _ hcomp _ E hE hdeg ↦ ?_⟩
  · have h := hD.dim_sub_add_degree hex (add_nonneg (WeilDivisor.ofPoint_nonneg P)
      (WeilDivisor.ofPoint_nonneg Q)) (by simp only [degree_add, hone]; omega)
    rw [degree_add, hone, hone, ← sub_sub] at h
    omega
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hcon (P' : Place k' F') := conorm_ofPoint_restrict_of_degree_eq_one hF hcomp
    ((P'.restrict k F).degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
  have hrat (P' : Place k' F') : P'.degree = 1 := by
    have := degree_conorm_of_constantCompositum_eq_top hF hex hcomp
      (WeilDivisor.ofPoint (P'.restrict k F))
    rw [hcon, hone, degree_ofPoint] at this
    exact_mod_cast this
  have hdegE := degree_nonneg hE
  -- `E` is `0`, a place or a sum of two places, and each of them is a conorm.
  rcases (by omega : degree E = 0 ∨ degree E = 1 ∨ degree E = 2) with h | h | h
  · rw [(degree_eq_zero_iff hF' hE).mp h, sub_zero, degree_zero, add_zero, dim_conorm hex hcomp hF]
  · obtain ⟨P', -, rfl⟩ := exists_eq_ofPoint_of_degree_eq_one hF' hE h
    rw [h, ← hcon, ← map_sub, dim_conorm hex hcomp hF]
    -- Each of the two places removed in `H` lowers `ℓ` by at most one.
    set P := P'.restrict k F
    have h₁ := dim_le_dim_add_degree_sub hF (sub_le_self D (WeilDivisor.ofPoint_nonneg P))
    have h₂ := dim_le_dim_add_degree_sub hF
      (sub_le_self (D - WeilDivisor.ofPoint P) (WeilDivisor.ofPoint_nonneg P))
    simp only [degree_sub, hone] at h₁ h₂
    have := H P P
    omega
  · obtain ⟨P', -, Q', -, hle⟩ := exists_ofPoint_add_ofPoint_le hE h.ge fun P' _ ↦ hrat P'
    obtain rfl := eq_of_le_of_degree_eq hF' hle (by simp [hrat, h])
    rw [h, ← hcon P', ← hcon Q', ← map_add, ← map_sub, dim_conorm hex hcomp hF, ← sub_sub]
    exact_mod_cast H _ _

end Divisor

end TauCeti
