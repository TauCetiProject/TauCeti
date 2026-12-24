/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Structure
public import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift

/-!
# Exponent bounds for translations lifting to a theta structure

Let `G` be a group scheme over a ring `R`, `L` a line bundle on `G`, and `X : H → Γ(L.obj, ⊤)` a
theta structure indexed by a finite abelian group `H`, with `R`-points `z s` of `G` and subgroup
`Lg` of `H`. Suppose that every global function on `G` comes from `R` and that the coordinates
`X s` span `Γ(L.obj, ⊤)`.

Applying `TauCeti.AlgebraicGeometry.commute_pow_of_isSectionLift_leftTranslation` to `w = z s` for
every `s ∈ H` shows that for any `k : ℕ` annihilating `H` (in particular `AddMonoid.exponent H` or
`Nat.card H`), the `k`-th power `Ψ ^ k` of an `R`-linear lift `Ψ` of `t_y` intertwines the theta
shifts `U s` whenever `y` commutes with every `z s`. By rigidity
(`IsThetaStructure.exists_pullback_iso_of_intertwines`), the translation `t_{y ^ k}` preserves the
theta coordinates up to a unit (`IsThetaStructure.exists_pullback_iso_leftTranslation_pow`).
Consequently `t_{y ^ k}` leaves the projective map `L.projectiveMap X` invariant
(`IsThetaStructure.leftTranslation_pow_comp_projectiveMap`), and whenever `L.projectiveMap X` is a
monomorphism (for example, an immersion), `y ^ k = 1`
(`IsThetaStructure.pow_eq_one_of_isSectionLift_leftTranslation`,
`IsThetaStructure.pow_exponent_eq_one_of_isSectionLift_leftTranslation`,
`IsThetaStructure.pow_card_eq_one_of_isSectionLift_leftTranslation`). Over a local ring, this kills
every `R`-point in the pairing kernel `K([L])` commuting with `z` by any `k` annihilating `H`, and
in particular by `AddMonoid.exponent H` and `Nat.card H`.

## Main results

* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_pullback_iso_leftTranslation_pow`: if `k`
  annihilates `H`, every global function on `G` comes from `R`, the coordinates `X s` span
  `Γ(L.obj, ⊤)`, and `t_y` lifts to `L` for a point `y` commuting with `z`, then `t_{y ^ k}`
  matches the theta coordinates up to a unit.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.comp_projectiveMap_eq_of_pullback_iso`: an
  endomorphism of `G` that preserves the coordinates `X s` up to a unit, through an isomorphism
  `f^* L ≅ L`, leaves the projective map of `X` invariant.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.leftTranslation_pow_comp_projectiveMap`: under the
  same hypotheses, `t_{y ^ k}` leaves the projective map of `X` invariant.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.pow_eq_one_of_isSectionLift_leftTranslation`,
  `TauCeti.AlgebraicGeometry.IsThetaStructure.pow_exponent_eq_one_of_isSectionLift_leftTranslation`,
  `TauCeti.AlgebraicGeometry.IsThetaStructure.pow_card_eq_one_of_isSectionLift_leftTranslation`:
  when every global function on `G` comes from `R`, the coordinates `X s` span `Γ(L.obj, ⊤)`, and
  the projective map of `X` is a monomorphism, every point commuting with `z` whose translation
  lifts to `L` is killed by any `k` annihilating `H`, and in particular by `AddMonoid.exponent H`
  and `Nat.card H`.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.pow_eq_one_of_mem_pairingKernel`,
  `TauCeti.AlgebraicGeometry.IsThetaStructure.pow_exponent_eq_one_of_mem_pairingKernel`,
  `TauCeti.AlgebraicGeometry.IsThetaStructure.pow_card_eq_one_of_mem_pairingKernel`: over a local
  ring `R`, under the same global-function, spanning, and monomorphism hypotheses, every `R`-point
  in the pairing kernel `K([L])` commuting with `z` is killed by any `k` annihilating `H`, and in
  particular by `AddMonoid.exponent H` and `Nat.card H`.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966),
  287–354, §§1–2.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Shimura/ThetaGroup.lean`, declaration
  `New.Variety.IsThetaStructure.card_nsmul_eq_zero_of_isTranslationLift`, generalized to arbitrary
  annihilating exponents `k` (including `AddMonoid.exponent H`), to noncommutative group schemes
  for points commuting with `z`, and to Tau Ceti's `InvertibleSheaf.projectiveMap`.
-/

public section

open CategoryTheory MonoidalCategory Submodule

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace InvertibleSheaf

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} {L : InvertibleSheaf G.left}
  {I : Type u} {X : I → Γ(L.obj, ⊤)}

/-- **Projective-map invariance under pull-back isomorphisms.** Let `f` be an endomorphism of `G`
with an isomorphism `f^* L ≅ L` carrying each pulled-back coordinate `f^* X s` to `a • X s`, for
some `a : R` whose image in the global functions of `G` is a unit. Then precomposing the
projective map defined by `X` with `f` leaves it unchanged. -/
theorem comp_projectiveMap_eq_of_pullback_iso (hX : ⨆ s, L.obj.nonvanishingLocus (X s) = ⊤)
    (f : G ⟶ G) (e : (Scheme.Modules.pullback f.left).obj L.obj ≅ L.obj) {a : R}
    (ha : IsUnit (Scheme.Modules.baseRingToGlobalSections R G.left a))
    (he : ∀ s, e.hom.app ⊤ (f.left.pullbackSectionsLE L.obj ⊤ ⊤ f.left.preimage_top.ge (X s)) =
      a • X s) :
    f.left ≫ L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left) hX =
      L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left) hX := by
  have hfR : f.left.appTop.hom.comp (Scheme.Modules.baseRingToGlobalSections R G.left) =
      Scheme.Modules.baseRingToGlobalSections R G.left :=
    RingHom.ext fun r ↦ f.left.appTop_baseRingToGlobalSections r
  -- the isomorphism `f^* L ≅ L` followed by division by the unit `a`
  let e' : (Scheme.Modules.pullback f.left).obj L.obj ≅ L.obj :=
    e ≪≫ asIso (L.obj.globalSectionsSmul ↑ha.unit⁻¹)
  have he' (s : I) :
      e'.hom.app ⊤ (f.left.pullbackSectionsLE L.obj ⊤ ⊤ f.left.preimage_top.ge (X s)) = X s := by
    simp only [e', Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      asIso_hom, Scheme.Modules.globalSectionsSmul_app_top_apply]
    rw [he s, Scheme.Modules.base_smul_globalSections, smul_smul, ha.val_inv_mul, one_smul]
  rw [L.comp_projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left) hX f.left, hfR]
  exact InvertibleSheaf.projectiveMap_eq_of_iso _ _ _ _ _ e' he'

end InvertibleSheaf

namespace IsThetaStructure

section Invariance

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} [GrpObj G]
  {H : Type*} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)}
  {L : InvertibleSheaf G.left} {X : H → Γ(L.obj, ⊤)} {c : H → AddChar H R}

/-- **Coordinate invariance for powers of lifting translations.** Let `X` be a theta structure on
`L` over `G` whose coordinates span `Γ(L.obj, ⊤)`, and assume every global function on `G` comes
from `R`. If an `R`-point `y` commutes with every `z s` and its translation has an `R`-linear lift
to `L`, then for any `k : ℕ` annihilating `H`, the translation by `y ^ k` matches the coordinates
`X s` up to a unit global function. -/
theorem exists_pullback_iso_leftTranslation_pow (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    {Ψ : Module.End R Γ(L.obj, ⊤)}
    (hΨ : (leftTranslation y).hom.left.IsSectionLift L.obj L.obj Ψ)
    {k : ℕ} (hk : ∀ s : H, k • s = 0) :
    ∃ (e : (Scheme.Modules.pullback (leftTranslation (y ^ k)).hom.left).obj L.obj ≅ L.obj)
      (a : R), IsUnit (Scheme.Modules.baseRingToGlobalSections R G.left a) ∧ ∀ s : H,
        e.hom.app ⊤ ((leftTranslation (y ^ k)).hom.left.pullbackSectionsLE L.obj ⊤ ⊤
          (leftTranslation (y ^ k)).hom.left.preimage_top.ge (X s)) = a • X s := by
  choose U hU U_coord using h.theta_law 1
  have hU_trans (s : H) :
      (leftTranslation (z (.ofAdd s))).hom.left.IsSectionLift L.obj L.obj (U s) := by
    have hs := hU s
    simpa only [Units.val_one, zpow_one, Category.id_comp] using hs
  have hU_coord (s t : H) : U s (X t) = c s t • X (s + t) := by
    simpa using U_coord s t
  have hΨk : (leftTranslation (y ^ k)).hom.left.IsSectionLift L.obj L.obj ⇑(Ψ ^ k) := by
    simpa only [FunLike.coe_pow_eq_iterate] using hΨ.leftTranslation_iterate k
  refine h.exists_pullback_iso_of_intertwines h_span h.apply_eq_apply_zero
    h.iSup_nonvanishingLocus_eq_top hΨk hU_coord fun s ↦ ?_
  have hzk : z (.ofAdd s) ^ k = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, hk s, ofAdd_zero, map_one]
  have hcomm := commute_pow_of_isSectionLift_leftTranslation hR (hyz s) hzk hΨ (hU_trans s)
  have h0 : U s (X 0) = X s := by
    rw [hU_coord, add_zero, AddChar.map_zero_eq_one, one_smul]
  calc
    (Ψ ^ k) (X s) = (Ψ ^ k) (U s (X 0)) := by rw [h0]
    _ = U s ((Ψ ^ k) (X 0)) := LinearMap.congr_fun hcomm.eq (X 0)

end Invariance

section ProjectiveMap

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} [GrpObj G]
  {H : Type u} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)}
  {L : InvertibleSheaf G.left} {X : H → Γ(L.obj, ⊤)} {c : H → AddChar H R}

/-- **Projective-map invariance for powers of lifting translations.** Under the hypotheses of
`exists_pullback_iso_leftTranslation_pow`, precomposing the projective map defined by `X` with the
translation by `y ^ k` leaves the projective map unchanged. -/
theorem leftTranslation_pow_comp_projectiveMap (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    {Ψ : Module.End R Γ(L.obj, ⊤)}
    (hΨ : (leftTranslation y).hom.left.IsSectionLift L.obj L.obj Ψ)
    {k : ℕ} (hk : ∀ s : H, k • s = 0) :
    (leftTranslation (y ^ k)).hom.left ≫
        L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
          h.iSup_nonvanishingLocus_eq_top =
      L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
        h.iSup_nonvanishingLocus_eq_top := by
  obtain ⟨e, a, ha, he⟩ := h.exists_pullback_iso_leftTranslation_pow h_span hR hyz hΨ hk
  exact L.comp_projectiveMap_eq_of_pullback_iso _ (leftTranslation (y ^ k)).hom e ha he

/-- **Exponent bound for lifting translations.** If every global function on `G` comes from `R`,
the coordinates `X s` span `Γ(L.obj, ⊤)`, and the projective map of `X` is a monomorphism (for
instance, an immersion), then every `R`-point `y` commuting with `z` whose translation lifts to `L`
satisfies `y ^ k = 1` for every `k : ℕ` annihilating `H`. -/
theorem pow_eq_one_of_isSectionLift_leftTranslation (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    {Ψ : Module.End R Γ(L.obj, ⊤)}
    (hΨ : (leftTranslation y).hom.left.IsSectionLift L.obj L.obj Ψ)
    {k : ℕ} (hk : ∀ s : H, k • s = 0) :
    y ^ k = 1 := by
  have hmap := h.leftTranslation_pow_comp_projectiveMap h_span hR hyz hΨ hk
  exact leftTranslation_hom_eq_id_iff.mp <| Over.OverMorphism.ext
    ((cancel_mono _).1 (by simpa only [Over.id_left, Category.id_comp] using hmap))

/-- If every global function on `G` comes from `R`, then `AddMonoid.exponent H` kills every
`R`-point `y` commuting with `z` whose translation lifts to `L`, where `L` carries a theta
structure `X` whose coordinates span `Γ(L.obj, ⊤)` and whose projective map is a monomorphism. -/
theorem pow_exponent_eq_one_of_isSectionLift_leftTranslation (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    {Ψ : Module.End R Γ(L.obj, ⊤)}
    (hΨ : (leftTranslation y).hom.left.IsSectionLift L.obj L.obj Ψ) :
    y ^ AddMonoid.exponent H = 1 :=
  h.pow_eq_one_of_isSectionLift_leftTranslation h_span hR hyz hΨ fun s ↦
    AddMonoid.exponent_nsmul_eq_zero s

/-- If every global function on `G` comes from `R`, then `Nat.card H` kills every `R`-point `y`
commuting with `z` whose translation lifts to `L`, where `L` carries a theta structure `X` whose
coordinates span `Γ(L.obj, ⊤)` and whose projective map is a monomorphism. -/
theorem pow_card_eq_one_of_isSectionLift_leftTranslation (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    {Ψ : Module.End R Γ(L.obj, ⊤)}
    (hΨ : (leftTranslation y).hom.left.IsSectionLift L.obj L.obj Ψ) :
    y ^ Nat.card H = 1 :=
  h.pow_eq_one_of_isSectionLift_leftTranslation h_span hR hyz hΨ fun _ ↦ card_nsmul_eq_zero'

/-- **Exponent bound for the pairing kernel over a local ring.** Over a local ring `R`, if every
global function on `G` comes from `R`, the coordinates `X s` span `Γ(L.obj, ⊤)`, and the projective
map of `X` is a monomorphism, then every `R`-point `y` in the pairing kernel `K([L])` commuting
with `z` satisfies `y ^ k = 1` for every `k : ℕ` annihilating `H`. -/
theorem pow_eq_one_of_mem_pairingKernel [IsLocalRing R]
    (h : IsThetaStructure Lg z L X c) (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    (hy : y ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R)))))
    {k : ℕ} (hk : ∀ s : H, k • s = 0) :
    y ^ k = 1 := by
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_isSectionLift_leftTranslation_iff_of_isLocalRing.mpr hy
  exact h.pow_eq_one_of_isSectionLift_leftTranslation h_span hR hyz hΨ hk

/-- Over a local ring `R`, if every global function on `G` comes from `R`, the coordinates `X s`
span `Γ(L.obj, ⊤)`, and the projective map of `X` is a monomorphism, then every `R`-point `y` in
the pairing kernel `K([L])` commuting with `z` is killed by `AddMonoid.exponent H`. -/
theorem pow_exponent_eq_one_of_mem_pairingKernel [IsLocalRing R]
    (h : IsThetaStructure Lg z L X c) (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    (hy : y ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R))))) :
    y ^ AddMonoid.exponent H = 1 :=
  h.pow_eq_one_of_mem_pairingKernel h_span hR hyz hy AddMonoid.exponent_nsmul_eq_zero

/-- Over a local ring `R`, if every global function on `G` comes from `R`, the coordinates `X s`
span `Γ(L.obj, ⊤)`, and the projective map of `X` is a monomorphism, then every `R`-point `y` in
the pairing kernel `K([L])` commuting with `z` is killed by `Nat.card H`. -/
theorem pow_card_eq_one_of_mem_pairingKernel [IsLocalRing R]
    (h : IsThetaStructure Lg z L X c) (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    (hy : y ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R))))) :
    y ^ Nat.card H = 1 :=
  h.pow_eq_one_of_mem_pairingKernel h_span hR hyz hy fun _ ↦ card_nsmul_eq_zero'

end ProjectiveMap

end IsThetaStructure

end TauCeti.AlgebraicGeometry
