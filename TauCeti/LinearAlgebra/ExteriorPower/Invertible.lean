/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.RingTheory.PicardGroup.RankOne
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# The top exterior power of a finite projective module is invertible

Let `M` be a finite flat module over a commutative ring `R`. Exterior powers commute with base
change (`exteriorPower.baseChangeEquiv`), so at a prime `𝔭` the rank of `⋀[R]^n M` is the
binomial coefficient `(rank_𝔭 M).choose n`. If `M` is moreover projective, so is every
`⋀[R]^n M` (`exteriorPower.instProjective`), so `⋀[R]^n M` vanishes when `n` exceeds the rank
of `M` at every prime.

If `M` is finite projective of constant rank `d`, its top exterior power `⋀[R]^d M`, the
determinant of `M`, is therefore an invertible module. This is the determinant used for norms
of invertible modules along finite projective algebras.

## Main results

* `exteriorPower.rankAtStalk_eq_choose`: the rank of `⋀[R]^n M` at a prime.
* `exteriorPower.finrank_eq_choose`: over a domain, `Module.finrank` of `⋀[R]^n M`, for every
  module `M`.
* `exteriorPower.subsingleton_of_rankAtStalk_lt`: the exterior powers of a finite projective
  module above its rank at every prime vanish; `exteriorPower.subsingleton_of_finrank_lt` is the
  case of a domain.
* `exteriorPower.subsingleton_of_invertible_of_one_lt`: the exterior powers above the first of an
  invertible module vanish. For the exterior square this is an instance,
  `exteriorPower.subsingleton_two_of_invertible`.
* `exteriorPower.invertible_of_rankAtStalk_eq`: the top exterior power of a finite projective
  module of constant rank is invertible; `exteriorPower.invertible_of_finrank_eq` is the case of a
  domain.
* `exteriorPower.span_image_ιMulti_eq_top_iff_of_rankAtStalk_eq`: the wedges of `d` vectors from a
  set span the top exterior power of a finite projective module of constant rank `d` exactly when
  the set spans the module.
* `exteriorPower.invertible_of_invertible_of_rankAtStalk_eq`: the same holds for an invertible
  module over a finite projective algebra of constant rank.

## References

* O. Goldman, *Determinants in projective modules*, Nagoya Math. J. 18 (1961), 27–36.
-/

public section

open Module TensorProduct

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The rank of the `n`th exterior power of a finite flat module at a prime `𝔭` is the binomial
coefficient `(rank_𝔭 M).choose n`. -/
theorem rankAtStalk_eq_choose [Module.Finite R M] [Module.Flat R M] (n : ℕ)
    (p : PrimeSpectrum R) :
    rankAtStalk (⋀[R]^n M) p = (rankAtStalk M p).choose n := by
  let A := Localization.AtPrime p.asIdeal
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  rw [rankAtStalk_eq_finrank_tensorProduct, rankAtStalk_eq_finrank_tensorProduct,
    (baseChangeEquiv R M A n).finrank_eq, finrank_eq]

variable (M) in
/-- Over a domain, `Module.finrank` of the `n`th exterior power of a module `M` is
`(finrank R M).choose n`. Here `finrank` is `0` when the rank is infinite. For a finite free module
over any nontrivial ring this is
`exteriorPower.finrank_eq`. -/
@[simp]
theorem finrank_eq_choose [IsDomain R] (n : ℕ) :
    finrank R (⋀[R]^n M) = (finrank R M).choose n := by
  classical
  let K := FractionRing R
  obtain ⟨I, b⟩ := Module.Free.exists_basis K (K ⊗[R] M)
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  -- both ranks are dimensions over the fraction field, where a basis computes them
  have hbc : finrank R (⋀[R]^n M) = finrank K (⋀[K]^n (K ⊗[R] M)) := by
    rw [← (isBaseChange R (⋀[R]^n M) K).finrank_eq, (baseChangeEquiv R M K n).finrank_eq]
  rw [hbc, ← (isBaseChange R M K).finrank_eq, finrank_eq_nat_card_basis b,
    finrank_eq_nat_card_basis (b.exteriorPower n), Set.powersetCard.card]

/-- The exterior powers of a finite projective module vanish in degrees above its rank at every
prime. -/
theorem subsingleton_of_rankAtStalk_lt [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (hn : ∀ p, rankAtStalk (R := R) M p < n) : Subsingleton (⋀[R]^n M) :=
  rankAtStalk_eq_zero_iff_subsingleton.mp <| funext fun p ↦ by
    rw [rankAtStalk_eq_choose, Nat.choose_eq_zero_of_lt (hn p), Pi.zero_apply]

/-- Over a domain, the exterior powers of a finite projective module above its rank vanish. -/
theorem subsingleton_of_finrank_lt [IsDomain R] [Module.Finite R M] [Module.Projective R M]
    {n : ℕ} (hn : finrank R M < n) : Subsingleton (⋀[R]^n M) :=
  subsingleton_of_rankAtStalk_lt fun p ↦ by
    rwa [rankAtStalk_eq, p.asIdeal.finrank_fiber_eq_finrank]

/-- The exterior powers of an invertible module vanish in degrees above one. -/
theorem subsingleton_of_invertible_of_one_lt [Module.Invertible R M] {n : ℕ} (hn : 1 < n) :
    Subsingleton (⋀[R]^n M) :=
  subsingleton_of_rankAtStalk_lt fun p ↦ by simpa [Module.Invertible.rankAtStalk_eq_one] using hn

/-- The exterior square of an invertible module vanishes. -/
instance subsingleton_two_of_invertible [Module.Invertible R M] : Subsingleton (⋀[R]^2 M) :=
  subsingleton_of_invertible_of_one_lt one_lt_two

/-- The top exterior power `⋀[R]^d M` of a finite projective module `M` of constant rank `d` is an
invertible module. -/
theorem invertible_of_rankAtStalk_eq [Module.Finite R M] [Module.Projective R M] {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := R) M p = d) : Module.Invertible R (⋀[R]^d M) :=
  .of_rankAtStalk_eq_one fun p ↦ by rw [rankAtStalk_eq_choose, hd, Nat.choose_self]

/-- Over a domain, the top exterior power `⋀[R]^d M` of a finite projective module `M` of rank `d`
is an invertible module. -/
theorem invertible_of_finrank_eq [IsDomain R] [Module.Finite R M] [Module.Projective R M] {d : ℕ}
    (hd : finrank R M = d) : Module.Invertible R (⋀[R]^d M) :=
  invertible_of_rankAtStalk_eq fun p ↦ by
    rw [rankAtStalk_eq, p.asIdeal.finrank_fiber_eq_finrank, hd]

/-- **Wedges that generate the top exterior power.** Let `M` be a finite projective module of
constant rank `d`. The wedges `v₁ ∧ ⋯ ∧ v_d` of vectors from a set `s` span `⋀ᵈ M` exactly when `s`
spans `M`. -/
theorem span_image_ιMulti_eq_top_iff_of_rankAtStalk_eq [Module.Finite R M]
    [Module.Projective R M] {d : ℕ} (hd : ∀ p, rankAtStalk (R := R) M p = d) {s : Set M} :
    Submodule.span R (ιMulti R d '' {v | Set.range v ⊆ s}) = ⊤ ↔ Submodule.span R s = ⊤ := by
  refine ⟨fun h ↦ ?_, ιMulti_span_of_span R d M⟩
  rw [← (Submodule.span R s).range_subtype, LinearMap.range_eq_top,
    LinearMap.surjective_iff_forall_surjective_lTensor_residueField]
  intro p
  let K := p.asIdeal.ResidueField
  have hK : finrank K (K ⊗[R] M) = d := by rw [← hd p, rankAtStalk_eq]
  let W := Submodule.span K (TensorProduct.mk R K M 1 '' s)
  suffices hW : W = ⊤ by
    rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.range_eq_top]
    refine top_le_iff.1 (hW.symm.trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨1 ⊗ₜ ⟨x, Submodule.subset_span hx⟩, by simp⟩
  by_contra hW
  -- Otherwise the wedges of vectors from `s` vanish in `⋀ᵈ (K ⊗ M)`, a line spanned by them.
  have hwedge (v : Fin d → M) (hv : Set.range v ⊆ s) : (1 : K) ⊗ₜ[R] ιMulti R d v = 0 := by
    rw [← baseChangeEquiv_symm_ιMulti_one_tmul, LinearEquiv.map_eq_zero_iff]
    by_contra hne
    refine hW (top_le_iff.1 ?_)
    rw [← ((ιMulti_ne_zero_iff _).1 hne).span_eq_top_of_card_eq_finrank' (by simp [hK])]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨v k, hv ⟨k, rfl⟩, rfl⟩
  have h0 : TensorProduct.mk R K (⋀[R]^d M) 1 = 0 :=
    LinearMap.ext_on h fun _ ⟨v, hv, hx⟩ ↦ hx ▸ hwedge v hv
  have h1 : finrank K (K ⊗[R] ⋀[R]^d M) = 1 := by
    rw [← rankAtStalk_eq, rankAtStalk_eq_choose, hd, Nat.choose_self]
  have : Subsingleton (K ⊗[R] ⋀[R]^d M) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      simpa [TensorProduct.smul_tmul'] using congrArg (a • ·) (LinearMap.congr_fun h0 x)
    | add x y hx hy => rw [hx, hy, add_zero]
  simp [finrank_zero_of_subsingleton] at h1

/-- Let `S` be a finite projective `R`-algebra of constant rank `d`. The top exterior power
`⋀[R]^d M` of an invertible `S`-module `M`, viewed as an `R`-module, is an invertible `R`-module. -/
theorem invertible_of_invertible_of_rankAtStalk_eq {S : Type*} [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Projective R S] [Module S M] [IsScalarTower R S M]
    [Module.Invertible S M] {d : ℕ} (hd : ∀ p, rankAtStalk (R := R) S p = d) :
    Module.Invertible R (⋀[R]^d M) :=
  have : Module.Finite R M := .trans S M
  have : Module.Projective R M := .trans R S M
  invertible_of_rankAtStalk_eq fun p ↦ by
    rw [Module.Invertible.rankAtStalk_eq_rankAtStalk_algebra (S := S), hd]

end exteriorPower
