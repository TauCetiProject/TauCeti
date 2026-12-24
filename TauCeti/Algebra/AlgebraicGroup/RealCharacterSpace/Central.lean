/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.LogNorm
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation

/-!
# Extending the positive part from a central subgroup

Let `Z` be a central closed diagonalizable subgroup of an affine group `G` over a field `k`, and
let `K` be a normed field over `k` and over `ℝ`. The points `z ∈ Z(K)` have a positive part
`exp (log z)`. Suppose that only characters of finite order of `G` are trivial on `Z`, as is the
case for the centre of a reductive group in characteristic zero. This file extends
`z ↦ exp (log z)` to a continuous homomorphism `G(K) → Z(K)`, which commutes with every
endomorphism of `G` that preserves `Z`.

The point is that a positive power of every character of `Z` extends to `G`. Together with the
hypothesis this makes `a_Z → a_G` an isomorphism, and the extension is the composite of the
logarithm of `G`, the inverse of this isomorphism and the exponential of `Z`.

## Main declarations

* `TauCeti.RealCharacterSpace.exists_continuous_monoidHom_mapDomain_eq_expPoint_logNorm`: the
  extension of the positive part from a central subgroup.

## References

* A. Borel, *Automorphic L-functions*, §§8–10.
-/

public section

open Set WithConv
open TauCeti.PointTopology

namespace TauCeti.RealCharacterSpace

variable {k H C : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing C] [HopfAlgebra k C]
  (K : Type*) [NormedField K] [NormedAlgebra ℝ K] [Algebra k K]

/-- Some positive power of each character of a central closed diagonalizable subgroup extends to
the ambient group. This is `BialgHom.exists_groupLike_map_eq_single_pow`, transported along the
isomorphism of `C` with the group algebra of its characters. -/
private theorem exists_mapGroupLike_eq_pow {f : H →ₐc[k] C} (hf : Function.Surjective f)
    (hcentral : (HopfIdeal.kerOfSurjective f hf).IsCentral)
    (hC : Submodule.span k (range (GroupLike.val (R := k) (A := C))) = ⊤) (ψ : GroupLike k C) :
    ∃ n, 0 < n ∧ ∃ χ : GroupLike k H, f.mapGroupLike χ = ψ ^ n := by
  let e := GroupLike.evaluationBialgEquiv k C hC
  let π : H →ₐc[k] MonoidAlgebra k (GroupLike k C) := (BialgHom.ofClass e.symm).comp f
  have hπf (h : H) : π h = e.symm (f h) := BialgHom.comp_apply _ _ _
  have hπ : Function.Surjective π := e.symm.surjective.comp hf
  have hker : HopfIdeal.kerOfSurjective π hπ = HopfIdeal.kerOfSurjective f hf := by
    ext h
    simp [hπf]
  obtain ⟨n, hn, χ, hχ⟩ := π.exists_groupLike_map_eq_single_pow hπ (hker ▸ hcentral) ψ
  refine ⟨n, hn, χ, GroupLike.val_injective ?_⟩
  rw [BialgHom.val_mapGroupLike, ← e.apply_symm_apply (f χ), ← hπf, hχ]
  simp [e]

/-- **The positive part of a central subgroup extends to the ambient group.** Let the surjection
`f : H → C` cut out a central closed subgroup `Z` of `G = Spec H` with `C` spanned by its
characters, and suppose that only characters of finite order of `G` are trivial on `Z`. There is a
continuous homomorphism `G(K) → Z(K)` whose restriction to `Z(K)` is `z ↦ exp (log z)`. It
commutes with every endomorphism `φ` of `G` that restricts to an endomorphism `φ'` of `Z`. -/
theorem exists_continuous_monoidHom_mapDomain_eq_expPoint_logNorm (f : H →ₐc[k] C)
    (hf : Function.Surjective f) (hcentral : (HopfIdeal.kerOfSurjective f hf).IsCentral)
    (hC : Submodule.span k (range (GroupLike.val (R := k) (A := C))) = ⊤)
    (hker : ∀ χ : GroupLike k H, f.mapGroupLike χ = 1 → IsOfFinOrder χ) :
    ∃ e : WithConv (H →ₐ[k] K) →* WithConv (C →ₐ[k] K), Continuous e ∧
      (∀ (φ : H →ₐc[k] H) (φ' : C →ₐc[k] C), φ'.comp f = f.comp φ →
        ∀ x, e (φ.mapDomain x) = φ'.mapDomain (e x)) ∧
      ∀ z, e (f.mapDomain z) = expPoint K hC (logNorm k C K z) := by
  have hpow := exists_mapGroupLike_eq_pow hf hcentral hC
  let r := LinearEquiv.ofBijective (map f) (map_bijective_of_forall_exists_pow hpow hker)
  have hr (a : RealCharacterSpace k C) : r a = map f a := LinearEquiv.ofBijective_apply _ _
  refine ⟨(expPoint K hC).comp (r.symm.toLinearMap.toAddMonoidHom.toMultiplicative.comp
    (logNorm k H K)), ?_, fun φ φ' hφ x ↦ ?_, fun z ↦ ?_⟩
  · refine (continuous_withConv_iff_groupLike hC).2 fun ψ ↦ ?_
    obtain ⟨n, hn, χ, hχ⟩ := hpow ψ
    -- The coordinate of the extension at `ψ` is a root of the absolute value of `χ`.
    have hψ (a : RealCharacterSpace k H) : r.symm a ψ = a χ / n := by
      obtain ⟨b, rfl⟩ := r.surjective a
      rw [r.symm_apply_apply, hr, map_apply, hχ, apply_pow,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne')]
    have hval (x : WithConv (H →ₐ[k] K)) : (expPoint K hC (.ofAdd
        (r.symm (logNorm k H K x).toAdd))).ofConv ψ =
          algebraMap ℝ K (Real.exp (Real.log ‖x.ofConv χ‖ / n)) := by
      rw [expPoint_apply, toAdd_ofAdd, hψ, logNorm_apply]
    refine (continuous_congr hval).2 ((continuous_algebraMap ℝ K).comp ?_)
    refine Real.continuous_exp.comp (Continuous.div_const ?_ _)
    exact (continuous_eval_ofConv (χ : H)).norm.log fun x ↦
      norm_ne_zero_iff.2 (GroupLike.val_characterValue χ x ▸ Units.ne_zero _)
  · have hrφ (a : RealCharacterSpace k H) : r.symm (map φ a) = map φ' (r.symm a) := by
      obtain ⟨b, rfl⟩ := r.surjective a
      rw [r.symm_apply_eq, r.symm_apply_apply, hr, hr, ← LinearMap.comp_apply,
        ← LinearMap.comp_apply, ← map_comp, ← map_comp, hφ]
    simp only [MonoidHom.comp_apply, logNorm_mapDomain, mapDomain_expPoint hC hC]
    exact congr(expPoint K hC (.ofAdd $(hrφ (logNorm k H K x).toAdd)))
  · simp only [MonoidHom.comp_apply, logNorm_mapDomain]
    exact congr(expPoint K hC (.ofAdd $(r.symm_apply_apply (logNorm k C K z).toAdd)))

end TauCeti.RealCharacterSpace
