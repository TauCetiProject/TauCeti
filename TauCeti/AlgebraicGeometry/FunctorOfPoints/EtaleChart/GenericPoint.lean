/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.ProjectiveCone
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart
public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.RingTheory.NoetherNormalization.GenericPoint
public import TauCeti.RingTheory.Smooth.GeometricallyReduced
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# A generic chart of a projectively embedded functor with an atlas

Let `X` be a presheaf on the affine site of an infinite field `k` with an atlas of dimension `d`
and a map `i : X ⟶ ℙ^N`, and let `z₀` be a `k`-point of `X`.

## Main statements

* `EtaleChart.isReduced_R`, `EtaleChart.isNoetherianRing_R`: the algebra of an étale chart is
  reduced and Noetherian.
* `exists_generic_chart`: some étale chart `c` of `X` carries homogeneous coordinates `w` of `i`
  with `∑ j, Λ 0 j • w j = 1` for linear forms `Λ`, and embeds by `κ` into a field in which
  `κ ∘ w` has the Noether normalization `Λ`, while the coordinates of `i z₀` lie on the cone of
  `κ ∘ w`. In the proof `κ` is the map to the residue field at a minimal prime `q` of the algebra
  of a chart `c₀` whose locus contains `z₀`, with `q` inside the kernel of the point `z₀`, and `c`
  is a principal localization of `c₀`. The statement records only that `i z₀` lies on the cone;
  `z₀` need not lie in the locus of `c`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/PointClass/LinearIndependence.lean`: declaration
  `New.Variety.exists_generic_chart`, whose algebra is
  `TauCeti.exists_isNoetherNormalization_generic`.
-/

public section

open CategoryTheory Opposite TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [Field k]

namespace EtaleChart

variable {F : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ} (c : EtaleChart F d)

/-- The algebra of an étale chart is reduced: it is smooth over a polynomial ring. -/
theorem isReduced_R : IsReduced c.R := by
  let := (MvPolynomial.aeval (R := k) c.coord).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) k) c.R := RingHom.etale_algebraMap.1 c.etale_aeval
  exact isReduced_of_smooth (MvPolynomial (Fin d) k) c.R

/-- The algebra of an étale chart is Noetherian: it is of finite type over a polynomial ring. -/
theorem isNoetherianRing_R : IsNoetherianRing c.R := by
  let := (MvPolynomial.aeval (R := k) c.coord).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) k) c.R := RingHom.etale_algebraMap.1 c.etale_aeval
  exact Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin d) k) c.R

end EtaleChart

/-- **Generic charts.** Let `X` have an atlas of dimension `d` over an infinite field `k`, with a
map `i : X ⟶ ℙ^N`, and let `z₀` be a `k`-point of `X`. There are an étale chart `c` of `X`, an
injective map `κ` from its algebra to a field, homogeneous coordinates `w` of `i` at the point of
`c`, linear forms `Λ` with `∑ j, Λ 0 j • w j = 1` that are a Noether normalization of `κ ∘ w`, and
coordinates `v` of `i z₀` on the cone of `κ ∘ w`. The point `z₀` itself need not lie in the locus
of `c`. -/
theorem exists_generic_chart [Infinite k] {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d N : ℕ}
    (hX : HasAtlas X d) (i : X ⟶ unopUnop _ ⋙ projSpace.{u} k (Fin (N + 1)))
    (z₀ : X.obj (op (op (.of k k)))) :
    ∃ (c : EtaleChart X d) (K : Type u) (_ : Field K) (_ : Algebra k K) (κ : c.R →ₐ[k] K)
      (w : Fin (N + 1) → c.R) (hw : Ideal.span (Set.range w) = ⊤) (n : ℕ)
      (Λ : Fin (n + 1) → Fin (N + 1) → k) (v : Fin (N + 1) → k)
      (hv : Ideal.span (Set.range v) = ⊤),
      Function.Injective κ ∧ i.app _ c.pt = projSpace.mk w hw ∧ ∑ j, Λ 0 j • w j = 1 ∧
      IsNoetherNormalization.{u} k Λ (κ ∘ w) ∧
      i.app _ z₀ = projSpace.mk (A := _root_.CommAlgCat.of k k) v hv ∧ LiesOnCone k (κ ∘ w) v := by
  obtain ⟨S, -, hcov⟩ := hX.exists_finite_charts
  obtain ⟨c₀, -, hz₀⟩ := hcov (.of k k) (Field.toIsField k) z₀
  obtain ⟨ζ, rfl⟩ := c₀.mem_locus_obj_iff.1 hz₀
  have := c₀.isReduced_R
  have := c₀.isNoetherianRing_R
  induction h₀ : i.app _ c₀.pt using projSpace.inductionOn with
  | h w₀ hw₀ => ?_
  replace hw₀ : Ideal.span (Set.range (w₀ : Fin (N + 1) → c₀.R)) = ⊤ := hw₀
  -- `ζ ∘ w₀` is unimodular in `k`, so some `w₀ j` is outside `ker ζ`.
  have hv : Ideal.span (Set.range (ζ.hom ∘ w₀)) = ⊤ := span_range_comp_eq_top ζ hw₀
  obtain ⟨j₀, hj₀⟩ := exists_isUnit_of_span_eq_top (K := k) hv
  -- A minimal prime `q` below `ker ζ`: a component of the algebra of `c₀` through `z₀`.
  have := RingHom.ker_isPrime ζ.hom.toRingHom
  obtain ⟨q, hq, hqζ⟩ :=
    Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker ζ.hom.toRingHom) bot_le
  have := hq.1.1
  obtain ⟨β, κ, n, Λ, w, hκ, -, ⟨u, hu⟩, hΛ₀, hΛ, hcone⟩ :=
    exists_isNoetherNormalization_generic (k := k) (minimalPrimes.finite_of_isNoetherianRing _) q
      hq ⟨j₀, fun h ↦ hj₀.ne_zero (RingHom.mem_ker.1 (hqζ h))⟩
  let ι₀ := _root_.CommAlgCat.principalLocalizationMap c₀.R β
  have hι₀ (j : Fin (N + 1)) : ι₀.hom (w₀ j) = u * w j :=
    (_root_.CommAlgCat.principalLocalizationMap_hom_apply c₀.R β (w₀ j)).trans (hu j)
  have hwa : Ideal.span (Set.range (algebraMap c₀.R (Localization.Away β) ∘ w₀)) = ⊤ := by
    rw [Set.range_comp, ← Ideal.map_span]
    exact (congrArg (Ideal.map (algebraMap c₀.R (Localization.Away β))) hw₀).trans (Ideal.map_top _)
  have hw : Ideal.span (Set.range w) = ⊤ := by
    refine eq_top_iff.2 (hwa.symm.le.trans (Ideal.span_le.2 ?_))
    rintro _ ⟨j, rfl⟩
    rw [Function.comp_apply, hu j]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  refine ⟨c₀.away β _ (c₀.etale_aeval_away β), q.ResidueField, inferInstance, inferInstance, κ, w,
    hw, n, Λ, ζ.hom ∘ w₀, hv, hκ, ?_, hΛ₀, hΛ, ?_, ?_⟩
  · -- the point of the restricted chart has coordinates `w₀`, which are `u • w`
    refine (NatTrans.naturality_apply i _ c₀.pt).trans
      ((congrArg _ h₀).trans ((projSpace.map_mk _ w₀ _).trans ?_))
    refine (projSpace.mk_eq_mk_iff_exists_units
      (A := _root_.CommAlgCat.of k (Localization.Away β))).2 ⟨u⁻¹, funext fun j ↦ ?_⟩
    -- the map of the restricted chart is `ι₀`, up to the `unopUnop` of its double opposite
    change (↑u⁻¹ : Localization.Away β) * ι₀.hom (w₀ j) = w j
    rw [hι₀ j, Units.inv_mul_cancel_left]
  · exact app_map_eq_mk i ζ hw₀ h₀ hv
  · -- `ζ` kills the kernel `q` of the residue map
    refine hcone.of_ker (φ := IsScalarTower.toAlgHom k c₀.R q.ResidueField) ζ.hom fun r hr ↦ ?_
    have hrq : r ∈ q := by
      rw [← Ideal.ker_algebraMap_residueField q, RingHom.mem_ker]
      exact hr
    exact RingHom.mem_ker.1 (hqζ hrq)

end TauCeti.FunctorOfPoints
