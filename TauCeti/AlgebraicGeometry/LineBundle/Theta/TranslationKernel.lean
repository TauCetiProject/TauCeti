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

If `y` and `w` are commuting `R`-points of `G` with `w ^ k = 1`, and `Ψ`, `Φ` are `R`-linear lifts
of the translations `t_y` and `t_w` to `L`, then `Ψ` and `Φ` commute up to a scalar `a : R`, while
`Φ ^ k` lifts the identity and therefore acts by a unit of `Γ(G, ⊤)` lifted from `R`; this forces
`a ^ k` to act trivially on the image of `Ψ`, whence `Ψ ^ k` commutes with `Φ`
(`TauCeti.AlgebraicGeometry.commute_pow_of_isSectionLift_leftTranslation`).

Applying this to `w = z s` for every `s ∈ H` shows that for any `k : ℕ` annihilating `H` (in
particular `AddMonoid.exponent H` or `Nat.card H`), the lift `Ψ ^ k` of `t_{y ^ k}` intertwines
the theta shifts `U s`, so by rigidity (`IsThetaStructure.exists_pullback_iso_of_intertwines`) the
translation `t_{y ^ k}` preserves the theta coordinates up to a unit
(`IsThetaStructure.exists_pullback_iso_leftTranslation_pow`). Consequently `t_{y ^ k}` leaves the
projective map `L.projectiveMap X` invariant
(`IsThetaStructure.leftTranslation_pow_comp_projectiveMap`), and whenever `L.projectiveMap X` is a
monomorphism (for example, an immersion), `y ^ k = 1`
(`IsThetaStructure.pow_eq_one_of_isSectionLift_leftTranslation`,
`IsThetaStructure.card_pow_eq_one_of_isSectionLift_leftTranslation`). Over a local ring, this bounds
the exponent of the pairing kernel `K([L])` by `AddMonoid.exponent H` and `Nat.card H`.

## Main results

* `TauCeti.AlgebraicGeometry.commute_pow_of_isSectionLift_leftTranslation`: for commuting points
  `y` and `w` with `w ^ k = 1`, the `k`-th power of a lift of `t_y` commutes with any lift of
  `t_w`.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_pullback_iso_leftTranslation_pow`: if `k`
  annihilates `H` and `t_y` lifts to `L`, then `t_{y ^ k}` matches the theta coordinates up to a
  unit.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.leftTranslation_pow_comp_projectiveMap`: under the
  same hypotheses, `t_{y ^ k}` leaves the projective map of `X` invariant.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.pow_eq_one_of_isSectionLift_leftTranslation`,
  `TauCeti.AlgebraicGeometry.IsThetaStructure.exponent_pow_eq_one_of_isSectionLift_leftTranslation`,
  `TauCeti.AlgebraicGeometry.IsThetaStructure.card_pow_eq_one_of_isSectionLift_leftTranslation`:
  when the projective map of `X` is a monomorphism, every point whose translation lifts to `L` is
  killed by any `k` annihilating `H`, and in particular by `AddMonoid.exponent H` and `Nat.card H`.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966),
  287–354, §§1–2.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Shimura/ThetaGroup.lean`, declarations
  `New.Variety.IsTranslationLift.commute_pow_of_nsmul_eq_zero` and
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

section Commutation

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} [GrpObj G]
  {L : InvertibleSheaf G.left}

private theorem apply_pow_eq_smul_of_commute_smul {M : Type*} [AddCommMonoid M] [Module R M]
    {Ψ Φ : Module.End R M} {a : R} (h : ∀ v, Ψ (Φ v) = a • Φ (Ψ v)) (m : ℕ) (v : M) :
    Ψ ((Φ ^ m) v) = a ^ m • (Φ ^ m) (Ψ v) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, h, ih, map_smul, smul_smul, pow_succ, mul_comm,
      mul_apply_eq_comp]

private theorem pow_apply_eq_smul_of_commute_smul {M : Type*} [AddCommMonoid M] [Module R M]
    {Ψ Φ : Module.End R M} {a : R} (h : ∀ v, Ψ (Φ v) = a • Φ (Ψ v)) (m : ℕ) (v : M) :
    (Ψ ^ m) (Φ v) = a ^ m • Φ ((Ψ ^ m) v) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ, mul_comm,
      mul_apply_eq_comp]

/-- **Commutation of powers of translation lifts.** Let `y` and `w` be commuting `R`-points of a
group scheme `G` over `Spec R` with `w ^ k = 1`, and assume every global function on `G` comes from
`R`. If `Ψ` and `Φ` are `R`-linear lifts of the left translations by `y` and `w` to a line bundle
`L` on `G`, then `Ψ ^ k` commutes with `Φ`. -/
theorem commute_pow_of_isSectionLift_leftTranslation
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    {y w : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hcomm : y * w = w * y) {k : ℕ} (hk : w ^ k = 1)
    {Ψ Φ : Module.End R Γ(L.obj, ⊤)}
    (hΨ : (leftTranslation y).hom.left.IsSectionLift L.obj L.obj Ψ)
    (hΦ : (leftTranslation w).hom.left.IsSectionLift L.obj L.obj Φ) :
    Commute (Ψ ^ k) Φ := by
  -- `Ψ ∘ Φ` and `Φ ∘ Ψ` lift the same translation `t_{w * y} = t_{y * w}`, so they differ by `a`.
  have h1 : (leftTranslation (w * y)).hom.left.IsSectionLift L.obj L.obj (Ψ ∘ Φ) :=
    hΦ.leftTranslation_mul hΨ
  have h2 : (leftTranslation (w * y)).hom.left.IsSectionLift L.obj L.obj (Φ ∘ Ψ) := by
    rw [← hcomm]
    exact hΨ.leftTranslation_mul hΦ
  obtain ⟨a, ha⟩ := h2.exists_eq_base_smul hR h1
  -- `Φ ^ k` lifts `t_{w ^ k} = id`, so it acts by a unit global function, lifted to `b, b' : R`.
  have hΦk : (leftTranslation (1 : 𝟙_ (Over (Spec (.of R))) ⟶ G)).hom.left.IsSectionLift
      L.obj L.obj ⇑(Φ ^ k) := by
    have h := hΦ.leftTranslation_iterate k
    rw [hk] at h
    simpa only [FunLike.coe_pow_eq_iterate] using h
  obtain ⟨u, hu⟩ := Scheme.Hom.IsSectionLift.leftTranslation_one.exists_units_eq_smul hΦk
  obtain ⟨b, hb⟩ := hR (u : Γ(G.left, ⊤))
  obtain ⟨b', hb'⟩ := hR ((u⁻¹ : Γ(G.left, ⊤)ˣ) : Γ(G.left, ⊤))
  have hbb' (v : Γ(L.obj, ⊤)) : b' • b • v = v := by
    rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections, hb, hb',
      smul_smul, Units.inv_mul, one_smul]
  have hΦkb (v : Γ(L.obj, ⊤)) : (Φ ^ k) v = b • v := by
    rw [hu v, ← hb, Scheme.Modules.base_smul_globalSections]; rfl
  -- Commuting `Ψ` past `Φ ^ k = b • id` shows that `a ^ k` acts trivially on the image of `Ψ`.
  have h_fix (v : Γ(L.obj, ⊤)) : a ^ k • Ψ v = Ψ v := by
    have h := apply_pow_eq_smul_of_commute_smul ha k v
    rw [hΦkb, hΦkb, map_smul, smul_comm (a ^ k) b] at h
    have h' := congrArg (b' • ·) h
    simpa only [hbb'] using h'.symm
  cases k with
  | zero => simp [Commute, SemiconjBy]
  | succ m =>
    ext v
    simp only [mul_apply_eq_comp]
    rw [pow_apply_eq_smul_of_commute_smul ha (m + 1), ← map_smul, pow_succ' Ψ m, mul_apply_eq_comp,
      h_fix]

end Commutation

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
  let u : Γ(G.left, ⊤)ˣ := ha.unit
  let f : G.left ⟶ G.left := (leftTranslation (y ^ k)).hom.left
  let g : G.left ⟶ G.left := 𝟙 G.left
  have hfR : f.appTop.hom.comp (Scheme.Modules.baseRingToGlobalSections R G.left) =
      g.appTop.hom.comp (Scheme.Modules.baseRingToGlobalSections R G.left) := by
    ext r
    simp only [g, RingHom.comp_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      show f ≫ G.left ↘ Spec (.of R) = G.left ↘ Spec (.of R) from
        Over.w (leftTranslation (y ^ k)).hom]
    simp
  let e' : (Scheme.Modules.pullback f).obj L.obj ≅
      (Scheme.Modules.pullback g).obj L.obj :=
    e ≪≫ (asIso (L.obj.globalSectionsSmul u)).symm ≪≫
      ((Scheme.Modules.pullbackId G.left).app L.obj).symm
  have hcomp := L.comp_projectiveMap_eq_of_iso X (Scheme.Modules.baseRingToGlobalSections R G.left)
    h.iSup_nonvanishingLocus_eq_top hfR e' fun s ↦ by
    have hsmul : ((asIso (L.obj.globalSectionsSmul u)).symm.hom.app ⊤) (a • X s) = X s := by
      apply (ConcreteCategory.bijective_of_isIso
        ((asIso (L.obj.globalSectionsSmul u)).hom.app ⊤)).1
      change ((asIso (L.obj.globalSectionsSmul u)).inv ≫
        (asIso (L.obj.globalSectionsSmul u)).hom).app ⊤ (a • X s) = _
      rw [Iso.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, asIso_hom,
        Scheme.Modules.globalSectionsSmul_app_top_apply]
      exact Scheme.Modules.base_smul_globalSections (R := R) (X := G.left) (M := L.obj) a (X s)
    have hid : (((Scheme.Modules.pullbackId G.left).app L.obj).symm.hom.app ⊤) (X s) =
        g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge (X s) := by
      apply (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullbackId G.left).app L.obj).hom.app ⊤)).1
      change (((Scheme.Modules.pullbackId G.left).app L.obj).inv ≫
        ((Scheme.Modules.pullbackId G.left).app L.obj).hom).app ⊤ (X s) = _
      rw [Iso.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
        Scheme.Hom.pullbackSectionsLE_top]
      exact (Scheme.Hom.pullbackSections_id L.obj ⊤ (X s)).symm
    change (((Scheme.Modules.pullbackId G.left).app L.obj).symm.hom.app ⊤)
      (((asIso (L.obj.globalSectionsSmul u)).symm.hom.app ⊤)
        (e.hom.app ⊤ (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (X s)))) = _
    rw [he s, hsmul, hid]
  simpa only [f, g, Category.id_comp] using hcomp

/-- **Exponent bound for lifting translations.** If the projective map of a theta structure `X`
is a monomorphism (for instance, an immersion), every `R`-point `y` commuting with `z` whose
translation lifts to `L` satisfies `y ^ k = 1` for every `k : ℕ` annihilating `H`. -/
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
  have htr : (leftTranslation (y ^ k)).hom = 𝟙 G :=
    Over.OverMorphism.ext
      ((cancel_mono _).1 (by simpa only [Over.id_left, Category.id_comp] using hmap))
  have h1 := congrArg ((1 : 𝟙_ (Over (Spec (.of R))) ⟶ G) ≫ ·) htr
  simpa [leftTranslation_hom, MonObj.comp_mulLeft, Category.comp_id] using h1

/-- The exponent of `H` kills every `R`-point `y` commuting with `z` whose translation lifts to
a theta structure whose projective map is a monomorphism. -/
theorem exponent_pow_eq_one_of_isSectionLift_leftTranslation (h : IsThetaStructure Lg z L X c)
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

/-- The order of `H` kills every `R`-point `y` commuting with `z` whose translation lifts to a
theta structure whose projective map is a monomorphism. -/
theorem card_pow_eq_one_of_isSectionLift_leftTranslation (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G} (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    {Ψ : Module.End R Γ(L.obj, ⊤)}
    (hΨ : (leftTranslation y).hom.left.IsSectionLift L.obj L.obj Ψ) :
    y ^ Nat.card H = 1 :=
  h.pow_eq_one_of_isSectionLift_leftTranslation h_span hR hyz hΨ fun s ↦ by
    have : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card

/-- Over a local ring `R`, for a commutative group scheme `G` and a theta structure `X` whose
projective map is a monomorphism, every `R`-point in the pairing kernel `K([L])` is killed by
`AddMonoid.exponent H`. -/
theorem exponent_pow_eq_one_of_mem_pairingKernel [IsLocalRing R] [IsCommMonObj G]
    (h : IsThetaStructure Lg z L X c) (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G}
    (hy : y ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R))))) :
    y ^ AddMonoid.exponent H = 1 := by
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_isSectionLift_leftTranslation_iff_of_isLocalRing.mpr hy
  exact h.exponent_pow_eq_one_of_isSectionLift_leftTranslation h_span hR (fun _ ↦ mul_comm _ _) hΨ

/-- Over a local ring `R`, for a commutative group scheme `G` and a theta structure `X` whose
projective map is a monomorphism, every `R`-point in the pairing kernel `K([L])` is killed by
`Nat.card H`. -/
theorem card_pow_eq_one_of_mem_pairingKernel [IsLocalRing R] [IsCommMonObj G]
    (h : IsThetaStructure Lg z L X c) (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R G.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R G.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ G}
    (hy : y ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R))))) :
    y ^ Nat.card H = 1 := by
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_isSectionLift_leftTranslation_iff_of_isLocalRing.mpr hy
  exact h.card_pow_eq_one_of_isSectionLift_leftTranslation h_span hR (fun _ ↦ mul_comm _ _) hΨ

end ProjectiveMap

end IsThetaStructure

end TauCeti.AlgebraicGeometry
