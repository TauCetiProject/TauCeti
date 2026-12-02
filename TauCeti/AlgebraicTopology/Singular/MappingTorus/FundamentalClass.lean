/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Cap

/-!
# The Wang connecting morphism on the fundamental class of a mapping torus

Let `F` be a closed connected oriented `(n + 1)`-manifold with fundamental class `[F]`, and
`φ : F ≃ₜ F` a homeomorphism preserving it, `φ_*[F] = [F]`. The mapping torus `T_φ` is then a
closed orientable `(n + 2)`-manifold. Its fundamental class is taken here, as in
`TauCeti.AlgebraicTopology.Singular.MappingTorus.IntersectionForm`, from a closed oriented
`(n + 2)`-manifold `N` homeomorphic to it by `g : N ≃ₜ T_φ`, as `[T_φ] = g_*[N]_ℤ`; for a
diffeomorphism `φ` of a smooth manifold, `N` can be the smooth mapping torus
(`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`).

**The connecting morphism.** The Wang connecting morphism `δ : Hₙ₊₂(T_φ; ℤ) ⟶ Hₙ₊₁(F; ℤ)`
(`TauCeti.MappingTorus.wangδ`) intersects a cycle with a fibre. It carries the fundamental class
of the mapping torus to a fundamental class of the fibre,

`δ [T_φ] = [F]`  or  `δ [T_φ] = -[F]`

(`TauCeti.MappingTorus.wangδ_map_intFundamentalClass_eq_or_eq_neg`), the sign depending on the
orientations. Since `φ` fixes `[F]`, the exactness of the Wang sequence makes `δ` onto
`Hₙ₊₁(F; ℤ)` (`TauCeti.MappingTorus.epi_wangδ_of_mapFundamentalClass_eq`). The mapping torus is
connected, so `N` is, and every class of `Hₙ₊₂(T_φ; ℤ)` is a multiple `c [T_φ]`; every class of
`Hₙ₊₁(F; ℤ)` is a multiple `d [F]`, and `[F]` has infinite order. Writing `δ [T_φ] = d [F]` and
`[F] = δ (c [T_φ]) = c d [F]` gives `c d = 1`, so `d = ±1`.

**The base class is dual to the fibre.** By the cap product formula for `δ`
(`TauCeti.MappingTorus.exists_singularCupPairing_baseClass_apply`), the cup product with the base
class `[dt] ∈ H¹(T_φ; ℤ)` (`TauCeti.MappingTorus.baseClass`) evaluates on `[T_φ]` through `δ`.
Hence there is a sign `ε = ±1` with

`⟨v ⌣ [dt], [T_φ]⟩ = ε ⟨v, i_*[F]⟩`

for every class `v ∈ Hⁿ⁺¹(T_φ; ℤ)`, where `i : F → T_φ` is the fibre inclusion
(`TauCeti.MappingTorus.exists_forall_singularCupPairing_baseClass_eq_evalFundamentalClass`). Up to
sign, the cup product with `[dt]` followed by evaluation on the fundamental class of the mapping
torus is evaluation on the fibre class: this is the sense in which the base class is Poincaré dual
to the fibre class. The fundamental class `±[T_φ]` thus serves as the class `y` of
`TauCeti.MappingTorus.exists_singularCupPairing_baseClass_eq_evalFundamentalClass`. No hypothesis
on the action of `φ` on `Hₙ(F; ℤ)` is needed.

## Main results

* `TauCeti.MappingTorus.wangδ_map_intFundamentalClass_eq_or_eq_neg`: `δ [T_φ] = ±[F]`.
* `TauCeti.MappingTorus.exists_forall_singularCupPairing_baseClass_eq_evalFundamentalClass`:
  `⟨v ⌣ [dt], [T_φ]⟩ = ε ⟨v, i_*[F]⟩` for a sign `ε = ±1` and every `v ∈ Hⁿ⁺¹(T_φ; ℤ)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Example 2.48 (the Wang sequence of a mapping torus), and Section 3.3 (fundamental
  classes and the cap product).
* J. Milnor, *Infinite cyclic coverings*, Conference on the Topology of Manifolds (1968),
  Section 1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module

namespace TauCeti.MappingTorus

variable {F E : Type} [TopologicalSpace F] [T2Space F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E F] [CompactSpace F] [ConnectedSpace F]
  {n : ℕ} (o : HomologicalOrientation F E (n + 1)) (hn : finrank ℝ E = n + 1) {φ : F ≃ₜ F}
  {N E' : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' N]
  (o' : HomologicalOrientation N E' (n + 2)) (hn' : finrank ℝ E' = n + 2) (g : N ≃ₜ MappingTorus φ)

/-- **The Wang connecting morphism on the fundamental class.** Let `φ` be a homeomorphism of a
closed connected oriented `(n + 1)`-manifold `F` preserving its fundamental class, and let
`[T_φ] = g_*[N]_ℤ` be the fundamental class of the mapping torus carried by a homeomorphism
`g : N ≃ₜ T_φ` from a closed oriented `(n + 2)`-manifold. Then the Wang connecting morphism
`δ : Hₙ₊₂(T_φ; ℤ) ⟶ Hₙ₊₁(F; ℤ)` sends `[T_φ]` to `[F]` or to `-[F]`, the fundamental class of `F`
being read with chain coefficients `ℤ`. -/
theorem wangδ_map_intFundamentalClass_eq_or_eq_neg
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn) :
    (wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨g, g.continuous⟩)).hom (o'.intFundamentalClass hn')) =
        (uliftIntHomologyIso (TopCat.of F) (n + 1)).hom.hom (o.fundamentalClass hn) ∨
      (wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨g, g.continuous⟩)).hom (o'.intFundamentalClass hn')) =
        -(uliftIntHomologyIso (TopCat.of F) (n + 1)).hom.hom (o.fundamentalClass hn) := by
  -- `N` is connected, being homeomorphic to the mapping torus of a connected manifold.
  have := ChartedSpace.locallyPathConnectedSpace E F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace N := g.symm.surjective.connectedSpace g.symm.continuous
  set G : TopCat.of N ⟶ TopCat.of (MappingTorus φ) := TopCat.ofHom ⟨g, g.continuous⟩
  have : IsIso G := (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of (MappingTorus φ))
    g).isIso_hom
  set δ := wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)
  set Gs := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map G
  set y := Gs.hom (o'.intFundamentalClass hn')
  set f := (uliftIntHomologyIso (TopCat.of F) (n + 1)).hom.hom (o.fundamentalClass hn)
  set u := (uliftIntHomologyIso (TopCat.of N) (n + 2)).hom.hom (o'.fundamentalClass hn')
  -- With chain coefficients `ℤ`, `c ↦ c • [F]` and `c ↦ c • [N]` are isomorphisms from `ℤ`.
  let eF := (o.fundamentalClassEquiv hn).trans
    (uliftIntHomologyIso (TopCat.of F) (n + 1)).toLinearEquiv
  have heF (c : ℤ) : eF c = c • f := by
    simp only [eF, f, LinearEquiv.trans_apply, HomologicalOrientation.fundamentalClassEquiv_apply,
      Iso.toLinearEquiv_apply, map_zsmul]
  let eN := (o'.fundamentalClassEquiv hn').trans
    (uliftIntHomologyIso (TopCat.of N) (n + 2)).toLinearEquiv
  have heN (c : ℤ) : eN c = c • u := by
    simp only [eN, u, LinearEquiv.trans_apply, HomologicalOrientation.fundamentalClassEquiv_apply,
      Iso.toLinearEquiv_apply, map_zsmul]
  have hy : y = Gs.hom u := congrArg Gs.hom (by
    rw [HomologicalOrientation.intFundamentalClass_def, ← uliftIntHomologyIso_hom]; rfl)
  -- `f = δ z` for some `z`, and `z = c • [T_φ]`, since `g_*` is an isomorphism.
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective δ).1
    (epi_wangδ_of_mapFundamentalClass_eq o hn hφ) f
  obtain ⟨zN, rfl⟩ := (ConcreteCategory.bijective_of_isIso Gs).2 z
  obtain ⟨c, rfl⟩ := eN.surjective zN
  -- `δ [T_φ] = d • f`, so `f = (c * d) • f` and `c * d = 1`.
  obtain ⟨d, hd⟩ := eF.surjective (δ.hom y)
  rw [heF] at hd
  have hz' : eF (c * d) = eF 1 := by
    rw [heF, heF, one_smul, mul_smul, hd, hy, ← hz, heN]
    exact ((congrArg δ.hom (map_zsmul Gs.hom c u)).trans (map_zsmul δ.hom c _)).symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm d c).trans (eF.injective hz')) with
    rfl | rfl
  · exact Or.inl (hd.symm.trans (one_smul ℤ _))
  · exact Or.inr (hd.symm.trans (neg_one_zsmul _))

/-- **The base class is Poincaré dual to the fibre class.** Let `φ` be a homeomorphism of a closed
connected oriented `(n + 1)`-manifold `F` preserving its fundamental class, and let
`[T_φ] = g_*[N]_ℤ` be the fundamental class of the mapping torus carried by a homeomorphism
`g : N ≃ₜ T_φ` from a closed oriented `(n + 2)`-manifold. Then there is a sign `ε = ±1` with
`⟨v ⌣ [dt], [T_φ]⟩ = ε ⟨v, i_*[F]⟩` for every `v ∈ Hⁿ⁺¹(T_φ; ℤ)`, where `[dt]` is the base class
and the fibre class `i_*[F]` is read through the chains with coefficients in `ULift ℤ` on which it
is built. -/
theorem exists_forall_singularCupPairing_baseClass_eq_evalFundamentalClass
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ v : (TopCat.of (MappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) (n + 1),
        (TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := n + 1) (q := 1) (n := n + 2) rfl
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
              (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom ⟨g, g.continuous⟩)).hom
              (o'.intFundamentalClass hn'))
            v (baseClass φ) =
          ε * o.evalFundamentalClass hn (𝟙_ (ModuleCat.{0} ℤ)) (incl φ)
            ((TopCat.of (MappingTorus φ)).singularCohomologyChainCoefficientMap ℤ
              (𝟙_ (ModuleCat.{0} ℤ)) uliftIntIso.hom (n + 1) v) := by
  obtain ⟨s, hs, h⟩ := exists_singularCupPairing_baseClass_apply
  -- `δ [T_φ] = d • [F]` with `d = ±1`
  obtain ⟨d, hd₁, hd⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      (wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨g, g.continuous⟩)).hom (o'.intFundamentalClass hn')) =
        d • (uliftIntHomologyIso (TopCat.of F) (n + 1)).hom.hom (o.fundamentalClass hn) := by
    rcases wangδ_map_intFundamentalClass_eq_or_eq_neg o hn o' hn' g hφ with h | h
    exacts [⟨1, Or.inl rfl, h.trans (one_smul ℤ _).symm⟩,
      ⟨-1, Or.inr rfl, h.trans (neg_one_zsmul _).symm⟩]
  refine ⟨s * (-1) ^ (n + 1) * d, ?_, fun v ↦ ?_⟩
  · rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ (n + 1) with h | h <;>
      rcases hd₁ with rfl | rfl <;> simp [h]
  -- `⟨i^* v, δ [T_φ]⟩ = d ⟨i^* v, [F]⟩ = d ⟨v, i_*[F]⟩`
  have e : ((TopCat.of F).singularKronecker ℤ (n + 1)
      (TopCat.singularCohomologyMap (TopCat.ofHom (incl φ)) (n + 1) v)).hom
        ((wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom ⟨g, g.continuous⟩)).hom (o'.intFundamentalClass hn'))) =
      d * o.evalFundamentalClass hn (𝟙_ (ModuleCat.{0} ℤ)) (incl φ)
        ((TopCat.of (MappingTorus φ)).singularCohomologyChainCoefficientMap ℤ
          (𝟙_ (ModuleCat.{0} ℤ)) uliftIntIso.hom (n + 1) v) := by
    rw [hd]
    exact (map_zsmul _ d _).trans (congrArg (d • ·)
      (o.evalFundamentalClass_singularCohomologyChainCoefficientMap hn _ (incl φ) v).symm)
  refine (h φ (n + 1) _ v).trans ?_
  -- the pairing of `TauCeti.MappingTorus.exists_singularCupPairing_baseClass_apply` scales through
  -- the linear structure `ModuleCat.instLinear`, which gives the same Kronecker map
  refine (congrArg (fun f ↦ s * (-1) ^ (n + 1) * ModuleCat.Hom.hom f
    ((wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)).hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨g, g.continuous⟩)).hom (o'.intFundamentalClass hn'))))
    (TopCat.singularKronecker_instLinear _ _ _ _)).trans ?_
  refine (congrArg (s * (-1) ^ (n + 1) * ·) e).trans ?_
  ring

end TauCeti.MappingTorus
