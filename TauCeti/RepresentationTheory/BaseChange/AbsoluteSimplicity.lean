/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Splitting
public import TauCeti.RepresentationTheory.BaseChange.Semisimple
-- Non-public: the one-dimensionality criterion `finrank_eq_one_iff'`, used only
-- inside proofs.
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Absolute simplicity of Schurian simple modules under scalar extension

A simple module whose endomorphism ring is one-dimensional over the ground field
is *absolutely simple*: it stays simple after every scalar extension. This file
proves that statement for representations of a monoid over a perfect field: if
`ρ` is a finite-dimensional representation of a monoid `G` over a perfect field
`k`, the module `ρ.asModule` over the monoid algebra `k[G]` is simple, and its
endomorphism ring has dimension one over `k`, then for every field extension
`L` of `k` the base-changed module `(baseChange L ρ).asModule` is a simple
module over `L[G]`
(`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`).

The proof separates into a general module-theoretic step and the scalar
extension inputs. The general step: a semisimple module over a ring `A` whose
endomorphism ring has dimension one over a field `K` acting compatibly is
simple. Indeed, a one-dimensional endomorphism ring has no idempotents other
than `0` and `1` (`eq_zero_or_eq_one_of_mul_self_of_finrank_end_eq_one`), since
every endomorphism is then a scalar multiple of the identity and a scalar
idempotent in a field is `0` or `1`; and a semisimple module with no
nontrivial idempotent endomorphisms is simple
(`isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end`), since the
projection onto a complemented submodule along a complement would be such an
idempotent. The scalar extension inputs are that semisimplicity of a
representation over a perfect field is preserved by base change
(`Representation.isSemisimpleRepresentation_baseChange`) and that the
one-dimensionality of the endomorphism ring is preserved by base change
(`Representation.finrank_end_asModule_baseChange`, composed with the
one-dimensionality hypothesis).

The perfectness hypothesis cannot be dropped from this route: over an
imperfect field, scalar extension of a semisimple representation need not be
semisimple (see `TauCeti.RepresentationTheory.BaseChange.Semisimple`).

## Main results

* `eq_zero_or_eq_one_of_mul_self_of_finrank_end_eq_one`: a one-dimensional
  endomorphism ring has no idempotents other than `0` and `1`.
* `isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one`: a semisimple
  module with a one-dimensional endomorphism ring is simple.
* `Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`:
  a Schurian simple representation over a perfect field stays simple under
  scalar extension to any field extension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), Chapter 9: splitting fields and scalar extension of
  simple modules.
-/

public section

open scoped MonoidAlgebra TensorProduct

section EndIdempotents

variable {K A W : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup W] [Module A W]
  [Module K W] [IsScalarTower K A W]

private theorem smul_smul_end (a b : K) (f : Module.End A W) : a • (b • f) = (a * b) • f := by
  ext x
  simp only [LinearMap.smul_apply, smul_smul]

private theorem smul_one_mul_end (a : K) (f : Module.End A W) :
    (a • (1 : Module.End A W)) * f = a • f := by
  ext x
  simp [LinearMap.smul_apply]

/-- **A one-dimensional endomorphism ring has no nontrivial idempotents.** Let
`W` be a module over a ring `A`, also a module over a field `K` with a
compatible scalar action, and suppose the endomorphism ring of `W` over `A` has
dimension one over `K`. Then every idempotent endomorphism of `W` is `0` or
`1`: every endomorphism is a scalar multiple of the identity (any two
one-dimensional spaces of endomorphisms being spanned by a single element, and
the identity being a nonzero multiple of it), and a scalar idempotent in a
field is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_mul_self_of_finrank_end_eq_one [Nontrivial W]
    (h : Module.finrank K (Module.End A W) = 1) (e : Module.End A W) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  obtain ⟨v, _hv0, hv⟩ := (finrank_eq_one_iff').mp h
  obtain ⟨c₀, hc₀⟩ := hv 1
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    simp only [zero_smul] at hc₀
    exact one_ne_zero hc₀.symm
  obtain ⟨c, hc⟩ := hv e
  have hdeq : e = (c * c₀⁻¹) • (1 : Module.End A W) := by
    rw [← hc, ← hc₀, smul_smul_end, mul_assoc, inv_mul_cancel₀ hc₀0, mul_one]
  have hinj : ∀ d d' : K, d • (1 : Module.End A W) = d' • (1 : Module.End A W) →
      d = d' := by
    intro d d' hdd'
    by_contra hne
    obtain ⟨x, y, hxy⟩ := exists_pair_ne W
    have h1 : (d - d') • (1 : Module.End A W) = 0 := by
      rw [sub_smul, hdd', sub_self]
    have h2 : (d - d') • (x - y) = 0 := by
      have h3 := LinearMap.ext_iff.mp h1 (x - y)
      simpa [LinearMap.smul_apply] using h3
    have h4 : d - d' = 0 := by
      rcases smul_eq_zero.mp h2 with h0 | h0
      · exact h0
      · exact absurd h0 (sub_ne_zero.mpr hxy)
    exact hne (eq_of_sub_eq_zero h4)
  have hdd : (c * c₀⁻¹) * (c * c₀⁻¹) = c * c₀⁻¹ := by
    apply hinj
    calc ((c * c₀⁻¹) * (c * c₀⁻¹)) • (1 : Module.End A W)
        = (c * c₀⁻¹) • ((c * c₀⁻¹) • (1 : Module.End A W)) := (smul_smul_end _ _ _).symm
      _ = (c * c₀⁻¹) • e := by rw [hdeq]
      _ = ((c * c₀⁻¹) • (1 : Module.End A W)) * e :=
        (smul_one_mul_end _ _).symm
      _ = e * e := by rw [hdeq]
      _ = e := he
      _ = (c * c₀⁻¹) • (1 : Module.End A W) := hdeq
  have h01 : c * c₀⁻¹ = 0 ∨ c * c₀⁻¹ = 1 := by
    have hz : (c * c₀⁻¹) * (c * c₀⁻¹ - 1) = 0 := by
      rw [mul_sub, mul_one]; exact sub_eq_zero.mpr hdd
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (eq_of_sub_eq_zero h1)
  rcases h01 with h0 | h1
  · left; rw [hdeq, h0, zero_smul]
  · right; rw [hdeq, h1, one_smul]

end EndIdempotents

section SemisimpleSimple

variable {K A W : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup W] [Module A W]
  [Module K W] [IsScalarTower K A W]

/-- **A semisimple module with no nontrivial idempotent endomorphisms is
simple.** If `W` is a semisimple module over a ring `A` and every idempotent
endomorphism of `W` is `0` or `1`, then `W` is simple: a submodule that is
neither zero nor everything has a complement by semisimplicity, and the
projection onto it along that complement is an idempotent endomorphism that is
neither `0` (its range is the submodule) nor `1` (it vanishes on the
complement). -/
theorem isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end
    [IsSemisimpleModule A W] [Nontrivial W]
    (h : ∀ e : Module.End A W, e * e = e → e = 0 ∨ e = 1) : IsSimpleModule A W := by
  rw [isSimpleModule_iff]
  refine IsSimpleOrder.mk' fun p ↦ ?_
  by_cases hp0 : p = ⊥
  · exact Or.inr hp0
  left
  by_contra hpT
  obtain ⟨q, hq⟩ := exists_isCompl p
  have hq0 : q ≠ ⊥ := by
    intro hq0
    apply hpT
    have hsup := hq.sup_eq_top
    rw [hq0, sup_bot_eq] at hsup
    exact hsup
  have _hqT : q ≠ ⊤ := by
    intro hqT
    apply hp0
    have hinf := hq.inf_eq_bot
    rw [hqT, inf_top_eq] at hinf
    exact hinf
  set e := Submodule.projection p q hq with _he_def
  have heidem : e * e = e := by
    ext x
    have hmem : e x ∈ p := by
      rw [← Submodule.range_projection hq]; exact ⟨x, rfl⟩
    have h2 := Submodule.projection_apply_left hq ⟨e x, hmem⟩
    change e (e x) = e x
    exact h2
  have he0 : e ≠ 0 := by
    intro he0
    apply hp0
    have hr : e.range = p := Submodule.range_projection hq
    rw [he0] at hr
    simpa using hr.symm
  have he1 : e ≠ 1 := by
    intro he1
    apply hq0
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h2 : e x = 0 := Submodule.projection_apply_right hq ⟨x, hx⟩
    rw [he1] at h2
    simpa using h2
  rcases h e heidem with h0 | h1
  · exact he0 h0
  · exact he1 h1

/-- **A semisimple module with a one-dimensional endomorphism ring is simple.**
Let `W` be a semisimple module over a ring `A`, also a module over a field `K`
with a compatible scalar action, and suppose the endomorphism ring of `W` over
`A` has dimension one over `K`. Then `W` is a simple `A`-module: by
`eq_zero_or_eq_one_of_mul_self_of_finrank_end_eq_one` the endomorphism ring has
no idempotents other than `0` and `1`, and
`isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end` concludes. -/
theorem isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one
    [IsSemisimpleModule A W] [Nontrivial W]
    (h : Module.finrank K (Module.End A W) = 1) : IsSimpleModule A W :=
  isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end fun e he ↦
    eq_zero_or_eq_one_of_mul_self_of_finrank_end_eq_one h e he

end SemisimpleSimple

namespace Representation

variable {k L G V : Type*} [Field k] [PerfectField k] [Field L] [Algebra k L] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Absolute simplicity of a Schurian simple representation.** Let `ρ` be a
finite-dimensional representation of a monoid `G` over a perfect field `k`,
simple as a module over the monoid algebra `k[G]`, and suppose its
endomorphism ring over `k[G]` has dimension one over `k`. Then for every field
extension `L` of `k`, the base-changed representation `L ⊗[k] ρ` is simple as
a module over `L[G]`: semisimplicity is preserved by base change over a
perfect field (`Representation.isSemisimpleRepresentation_baseChange`), the
one-dimensionality of the endomorphism ring is preserved by base change
(`Representation.finrank_end_asModule_baseChange`, composed with the
hypothesis), the base change
is nontrivial since its dimension over `L` equals the dimension of `ρ` over
`k`, and a semisimple module with a one-dimensional endomorphism ring is
simple (`isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one`). -/
theorem isSimpleModule_asModule_baseChange_of_finrank_end_eq_one
    (ρ : Representation k G V) [IsSimpleModule k[G] ρ.asModule]
    (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    IsSimpleModule L[G] (baseChange L ρ).asModule := by
  have hss : IsSemisimpleModule L[G] (baseChange L ρ).asModule := by
    have hρ : ρ.IsSemisimpleRepresentation :=
      (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr inferInstance
    exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (isSemisimpleRepresentation_baseChange L ρ)
  have hfin : Module.finrank L (Module.End L[G] (baseChange L ρ).asModule) = 1 :=
    (finrank_end_asModule_baseChange ρ).trans h
  have hnontriv : Nontrivial (baseChange L ρ).asModule := by
    have hV : Nontrivial V := IsSimpleModule.nontrivial k[G] ρ.asModule
    have := hV
    have hpos : 0 < Module.finrank L (baseChange L ρ).asModule := by
      have e1 : Module.finrank L (baseChange L ρ).asModule
          = Module.finrank k V := Module.finrank_baseChange
      rw [e1]; exact Module.finrank_pos
    exact Module.nontrivial_of_finrank_pos hpos
  have := hss
  have := hnontriv
  exact isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one (K := L) (A := L[G]) hfin

end Representation
