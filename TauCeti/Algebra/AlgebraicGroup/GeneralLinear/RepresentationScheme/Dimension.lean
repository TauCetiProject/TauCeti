/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Dimension
import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.BaseChange
import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Dimension
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.NormalSubgroup.FinitePower
import TauCeti.RepresentationTheory.BaseChange.FiniteIndex
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# The dimension of the scheme of representations in `GLₙ` of a finite extension of the tame group

Let `Γ` be a group with a finite normal subgroup `N` and elements `σ` and `τ`, such that `N`, `σ`
and `τ` generate `Γ` and `σ * τ * σ⁻¹` and `τ ^ q` agree modulo `N`, for some `q ≠ 1`. Thus `Γ ⧸ N`
is a quotient of the tame group `⟨τ, F | F * τ * F⁻¹ = τ ^ q⟩`. This file proves that the
representations of `Γ` in `GLₙ` form a scheme of dimension at most `n ^ 2` over each field in which
the order of `N` is invertible, and gives the same bound for the fibers over a commutative ring.

Let `k` be an algebraically closed field in which `#N` is invertible, and `I` the subgroup generated
by `N` and `τ`. By `TauCeti.RepresentationScheme.ringKrullDim_representationAlgebra_le` it is
sufficient to prove that a representation `ρ` of `I` over an extension of `k` is conjugate to a
representation over `k`, if it is conjugate by some `g` to its composition with conjugation by `σ`.
For `m = #Aut(N) * #N` the relation `σ * τ ^ m * σ⁻¹ = (τ ^ m) ^ q` holds in `Γ`
(`Subgroup.conj_pow_quotientPowExponent`), so `ρ (τ ^ m)` is conjugate to its `q`-th power. Thus its
eigenvalues, and then those of `ρ τ`, are in `k`, and the restriction of `ρ` to the powers of `τ` is
defined over `k`. Their index in `I` divides `#N`, so `ρ` is defined over `k`
(`Matrix.GeneralLinearGroup.exists_monoidHom_conj_map_of_mul_mul_inv_eq_pow`).

The proof does not stratify by the restriction of the representation to `N`.

## Main declarations

* `TauCeti.GeneralLinear.ringKrullDim_representationAlgebra_le`: the bound over a field.
* `TauCeti.GeneralLinear.ringKrullDim_tensorProduct_representationAlgebra_le`: the bound for the
  base change to a field of the scheme over a commutative ring, for instance for geometric fibers.
* `TauCeti.GeneralLinear.ringKrullDim_fiber_representationAlgebra_le`: the bound for the fibers over
  the primes of a commutative ring.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4 and the proof of Theorem VIII.1.3.
* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*, Theorem 4.1.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace GeneralLinear

open RepresentationScheme _root_.Subgroup

universe u v

variable {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal] {σ τ : Γ} {q : ℕ}
  (hq : q ≠ 1) (h : σ * τ * σ⁻¹ / τ ^ q ∈ N) (hgen : N ⊔ closure {σ, τ} = ⊤)
  {S : Type*} [Finite S] [DecidableEq S] {s : S → Γ} (hs : closure (Set.range s) = ⊤) (n : ℕ)

include hq h hgen hs

/-- The upper bound for the dimension over an algebraically closed field. -/
private theorem ringKrullDim_le_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    (hN : (Nat.card N : k) ≠ 0) :
    ringKrullDim (RepresentationAlgebra k (coordinateHopfAlgebra k n) s) ≤ (n ^ 2 : ℕ) := by
  rw [← ringKrullDim_coordinateHopfAlgebra k n]
  have : Finite N := Nat.finite_of_card_ne_zero fun h ↦ hN (by rw [h, Nat.cast_zero])
  let I := N ⊔ zpowers τ
  let t : I := ⟨τ, mem_sup_right (mem_zpowers τ)⟩
  have : Group.FG I := inferInstanceAs (Group.FG (N ⊔ zpowers τ : Subgroup Γ))
  have : NeZero ((zpowers t).index : k) := by
    have hI := relIndex_sup_dvd_card (H := zpowers τ) (le_normalizer_of_normal (H := N))
    rw [sup_comm] at hI
    refine ⟨ne_zero_of_dvd_ne_zero hN (Nat.cast_dvd_cast ?_)⟩
    rwa [zpowers_eq_subgroupOf, ← relIndex]
  let φ : I →* I := ((MulAut.conj σ).toMonoidHom.comp I.subtype).codRestrict I
    fun i ↦ N.sup_zpowers_le_comap_conj (le_normalizer_of_normal (mem_top σ)) h i.property
  have hφ (i : I) : (φ i : Γ) = σ * i * σ⁻¹ := by simp [φ]
  refine RepresentationScheme.ringKrullDim_representationAlgebra_le hs I.subtype φ σ
    (fun i ↦ (hφ i).symm) ?_ fun E _ _ _ y ρ hρ ↦ ?_
  · rw [eq_top_iff, ← hgen]
    exact sup_le (fun x hx ↦ subset_closure (.inr ⟨⟨x, mem_sup_left hx⟩, rfl⟩))
      (closure_mono (Set.pair_subset (.inl rfl) (.inr ⟨t, rfl⟩)))
  · have hm : φ (t ^ N.quotientPowExponent) = (t ^ N.quotientPowExponent) ^ q :=
      Subtype.ext (by simpa [hφ, t] using N.conj_pow_quotientPowExponent h)
    obtain ⟨ρ₀, P, hP⟩ :=
      Matrix.GeneralLinearGroup.exists_monoidHom_conj_map_of_mul_mul_inv_eq_pow (k := k)
        ((pointsMulEquiv n).toMonoidHom.comp ρ) (τ := t) N.quotientPowExponent_pos.ne' hq
        (g := pointsMulEquiv n y) <| by
        simpa only [map_mul, map_inv, map_pow, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass] using congrArg (pointsMulEquiv n)
          ((hρ (t ^ N.quotientPowExponent)).trans (congrArg ρ hm))
    refine ⟨(pointsMulEquiv n).symm.toMonoidHom.comp ρ₀, (pointsMulEquiv n).symm P, fun i ↦
      (pointsMulEquiv n).injective ?_⟩
    simpa [pointsMulEquiv_mapValue] using hP i

omit [N.Normal] hq h hgen in
/-- For a field `K` over `R`, the representation scheme over `R` has a base change to `K` of
dimension at most that of the representation scheme over `K`. -/
private theorem ringKrullDim_tensorProduct_le (R : Type u) [CommRing R] (K : Type v) [Field K]
    [Algebra R K] :
    ringKrullDim (K ⊗[R] RepresentationAlgebra R (coordinateHopfAlgebra R n) s) ≤
      ringKrullDim (RepresentationAlgebra K (coordinateHopfAlgebra K n) s) := by
  cases nonempty_fintype S
  rw [ringKrullDim_eq_of_ringEquiv (baseChangeEquiv K hs).toRingEquiv]
  let e := coordinateHopfAlgebraBaseChangeBialgEquiv R K n
  let ψ : coordinateHopfAlgebra K n →ₐc[K] K ⊗[R] coordinateHopfAlgebra R n := e.symm.toBialgHom
  exact ringKrullDim_le_of_surjective (map hs s (MonoidHom.id _) ψ).toRingHom
    (map_surjective hs hs Function.surjective_id e.symm.surjective)

/-- **The dimension of the scheme of representations in `GLₙ` over a field.** Let `Γ` be generated
by a normal subgroup `N` and elements `σ` and `τ`, such that `σ * τ * σ⁻¹` and `τ ^ q` agree modulo
`N`, for some `q ≠ 1`. Let `k` be a field in which the order of `N` is not zero; in particular `N`
is finite. Then the scheme of representations of `Γ` in `GLₙ` over `k` has dimension at most
`n ^ 2`. -/
theorem ringKrullDim_representationAlgebra_le (k : Type u) [Field k] (hN : (Nat.card N : k) ≠ 0) :
    ringKrullDim (RepresentationAlgebra k (coordinateHopfAlgebra k n) s) ≤ (n ^ 2 : ℕ) := by
  let K := AlgebraicClosure k
  rw [← ringKrullDim_tensorProduct_field_of_finiteType (k := k) K]
  refine (ringKrullDim_tensorProduct_le hs n k K).trans
    (ringKrullDim_le_of_isAlgClosed hq h hgen hs n K ?_)
  rwa [← map_natCast (algebraMap k K), Ne, map_eq_zero]

/-- **The dimension of the base change to a field of the scheme of representations in `GLₙ`**, for
the groups of `ringKrullDim_representationAlgebra_le`: it is at most `n ^ 2` for each field `K` over
`R` in which the order of `N` is not zero. If `K` is algebraically closed, this is a geometric
fiber. -/
theorem ringKrullDim_tensorProduct_representationAlgebra_le (R : Type u) [CommRing R] (K : Type v)
    [Field K] [Algebra R K] (hN : (Nat.card N : K) ≠ 0) :
    ringKrullDim (K ⊗[R] RepresentationAlgebra R (coordinateHopfAlgebra R n) s) ≤ (n ^ 2 : ℕ) :=
  (ringKrullDim_tensorProduct_le hs n R K).trans
    (ringKrullDim_representationAlgebra_le hq h hgen hs n K hN)

/-- **The dimension of the fibers of the scheme of representations in `GLₙ`**, for the groups of
`ringKrullDim_representationAlgebra_le`: it is at most `n ^ 2` at each prime ideal whose residue
characteristic does not divide the order of `N`. -/
theorem ringKrullDim_fiber_representationAlgebra_le {R : Type u} [CommRing R] (p : Ideal R)
    [p.IsPrime] (hN : (Nat.card N : p.ResidueField) ≠ 0) :
    ringKrullDim (p.Fiber (RepresentationAlgebra R (coordinateHopfAlgebra R n) s)) ≤
      (n ^ 2 : ℕ) :=
  ringKrullDim_tensorProduct_representationAlgebra_le hq h hgen hs n R p.ResidueField hN

end GeneralLinear

end TauCeti
