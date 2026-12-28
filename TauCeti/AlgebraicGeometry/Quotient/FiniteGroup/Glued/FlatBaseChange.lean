/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import TauCeti.RingTheory.Invariant.BaseChange

/-!
# Quotients by finite groups commute with flat base change

Let a finite group `G` act on a scheme `X` which is covered by invariant affine opens, and let
`π : X ⟶ S` be a `G`-invariant morphism. For a flat morphism `S' ⟶ S`, the quotient of
`X' = X ×_S S'` by `G` is the base change `X/G ×_S S'`
(`TauCeti.InvariantQuotient.isPullback_map_of_flat`). No freeness of the action is assumed.

The proof has two steps. First, a `G`-invariant affine morphism `p : X ⟶ Y` identifies `Y` with
`X/G` as soon as `Y` is covered by affine opens `W` for which `Γ(Y, W)` is the ring of invariants
of `Γ(X, p⁻¹(W))` (`TauCeti.InvariantQuotient.isIso_desc_of_forall_exists`). Second, on affine opens
the morphism `X' ⟶ X/G ×_S S'` satisfies this criterion, since invariants commute with flat base
change of rings (`TauCeti.Algebra.IsInvariant.of_isPushout`).

For actions with trivial inertia groups the quotient commutes with every base change
(`TauCeti.InvariantQuotient.isPullback_map_of_forall_inertia_eq_bot`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé V, Proposition 1.9.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u v

namespace TauCeti.InvariantQuotient

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G] {σ : G →* Aut X}

/-- **Recognition of the quotient by a finite group.** Let `p : X ⟶ Y` be an affine `G`-invariant
morphism. If every point of `Y` has an affine open neighbourhood `W` such that pullback identifies
the sections over `W` with the `G`-invariant sections over `p⁻¹(W)`, then `p` induces an isomorphism
`X/G ≅ Y`. -/
theorem isIso_desc_of_forall_exists {Y : Scheme.{u}} (p : X ⟶ Y) [IsAffineHom p]
    (hp : ∀ g, (σ g).asIso.hom ≫ p = p)
    (h : ∀ y : Y, ∃ W : Y.Opens, y ∈ W ∧ IsAffineOpen W ∧ Function.Injective (p.app W) ∧
      letI := Scheme.sectionsMulSemiringAction σ (.preimage hp W)
      ∀ a : Γ(X, p ⁻¹ᵁ W), (∀ g : G, g • a = a) → a ∈ Set.range (p.app W)) :
    IsIso (desc σ p hp) := by
  choose W hyW hW hinj hinv using h
  have hσ : HasInvariantAffineCover σ := hasInvariantAffineCover_of_isAffineHom p hp
  let 𝒰 : Y.OpenCover := .mkOfCovers Y (fun y ↦ Spec Γ(Y, W y)) (fun y ↦ (hW y).fromSpec)
    (fun y ↦ ⟨y, (hW y).range_fromSpec.ge (hyW y)⟩) inferInstance
  refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒰
    fun (y : Y) ↦ ?_
  let U : InvariantAffineOpens σ := ⟨p ⁻¹ᵁ W y, (hW y).preimage p, .preimage hp (W y)⟩
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let φ : Γ(Y, W y) →+* FixedPoints.subring Γ(X, U.val) G :=
    (p.app (W y)).hom.codRestrict _ fun s g ↦ Scheme.smul_app_apply hp (W y) g s
  have hφ : Function.Bijective φ :=
    ⟨fun a b hab ↦ hinj y congr(($hab).val), fun a ↦
      have ⟨s, hs⟩ := hinv y a.val a.property
      ⟨s, Subtype.ext hs⟩⟩
  have : IsIso (CommRingCat.ofHom φ) := (ConcreteCategory.isIso_iff_bijective _).mpr hφ
  -- On the chart of `p⁻¹(W)`, the descent of `p` is the spectrum of the bijection `φ`.
  have hw : chartι σ U ≫ desc σ p hp = Spec.map (CommRingCat.ofHom φ) ≫ (hW y).fromSpec := by
    apply AffineInvariantQuotient.hom_ext_of_finite (A := Γ(X, U.val)) (G := G)
    rw [chartι_desc, AffineInvariantQuotient.projection_descOfFinite,
      AffineInvariantQuotient.projection_def, ← Spec.map_comp_assoc,
      ← IsAffineOpen.SpecMap_appLE_fromSpec p (hW y) U.property.1 le_rfl, ← Scheme.Hom.app_eq_appLE]
    -- the composite of `φ` with the inclusion of the invariants is `p.app (W y)` by definition
    rfl
  have hsq : IsPullback (chartι σ U) (Spec.map (CommRingCat.ofHom φ)) (desc σ p hp)
      (hW y).fromSpec := by
    refine (IsOpenImmersion.isPullback _ _ _ _ hw ?_).flip
    ext z
    obtain ⟨x, rfl⟩ := (projection σ hσ).surjective z
    rw [IsAffineOpen.opensRange_fromSpec, SetLike.mem_coe, SetLike.mem_coe,
      ← Scheme.Hom.mem_preimage (projection σ hσ), ← Scheme.Hom.mem_preimage (projection σ hσ),
      projection_preimage_opensRange_chartι, ← Scheme.Hom.comp_preimage, projection_desc]
  have : IsIso (pullback.snd (desc σ p hp) (hW y).fromSpec) := by
    rw [← hsq.isoPullback_inv_snd]
    infer_instance
  exact this

section BaseChange

variable (hσ : HasInvariantAffineCover σ) {X' Y : Scheme.{u}} {f : X' ⟶ X} {q : X' ⟶ Y}
  {i : Y ⟶ quotient σ}

/-- A flat morphism `i : Y ⟶ X/G` is given, on an affine open `W` of `Y` over the chart of an
invariant affine open `U` of `X`, by a flat ring homomorphism `Γ(X, U)ᴳ → Γ(Y, W)`. -/
private theorem exists_flat_specMap_comp_chartι [Flat i] (U : InvariantAffineOpens σ) {W : Y.Opens}
    (hW : IsAffineOpen W) (hWU : W ≤ i ⁻¹ᵁ (chartι σ U).opensRange) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    ∃ ψ : CommRingCat.of (FixedPoints.subring Γ(X, U.val) G) ⟶ Γ(Y, W),
      ψ.hom.Flat ∧ Spec.map ψ ≫ chartι σ U = hW.fromSpec ≫ i := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  have h : Set.range (hW.fromSpec ≫ i) ⊆ Set.range (chartι σ U) := by
    rintro _ ⟨x, rfl⟩
    exact hWU (hW.range_fromSpec.le ⟨x, rfl⟩)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift (chartι σ U) (hW.fromSpec ≫ i) h)
  have hψ : Spec.map ψ ≫ chartι σ U = hW.fromSpec ≫ i := by
    rw [hψ]
    exact IsOpenImmersion.lift_fac _ _ h
  -- `Spec ψ` is the base change of `hW.fromSpec ≫ i` along the monomorphism `chartι σ U`.
  have hsq : IsPullback (Spec.map ψ) (𝟙 _) (chartι σ U) (hW.fromSpec ≫ i) :=
    .of_vert_isIso_mono ⟨by rw [hψ, Category.id_comp]⟩
  exact ⟨ψ, Flat.SpecMap_iff.mp (MorphismProperty.of_isPullback hsq.flip inferInstance), hψ⟩

/-- Let `q : X' ⟶ Y` be the base change of `X ⟶ X/G` along `i`. For an affine open `W` of `Y` over
the chart of an invariant affine open `U` of `X`, the sections over `q⁻¹(W)` are the pushout of
those over `U` and `W`. -/
private theorem isPushout_app [IsAffineHom q] (hq : IsPullback f q (projection σ hσ) i)
    (U : InvariantAffineOpens σ) {W : Y.Opens} (hW : IsAffineOpen W)
    (hUW : q ⁻¹ᵁ W ≤ f ⁻¹ᵁ U.val) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    ∀ ψ : CommRingCat.of (FixedPoints.subring Γ(X, U.val) G) ⟶ Γ(Y, W),
      Spec.map ψ ≫ chartι σ U = hW.fromSpec ≫ i →
      IsPushout ψ (CommRingCat.ofHom (algebraMap (FixedPoints.subring Γ(X, U.val) G) Γ(X, U.val)))
        (q.app W) (f.appLE U.val (q ⁻¹ᵁ W) hUW) := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  intro ψ hψ
  have hC : IsAffineOpen (q ⁻¹ᵁ W) := hW.preimage q
  have hsq : IsPullback hC.fromSpec (Spec.map (q.app W)) q hW.fromSpec := by
    refine (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
    · rw [Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec]
    · rw [hC.opensRange_fromSpec, hW.opensRange_fromSpec]
  have hpb : IsPullback (Spec.map (f.appLE U.val (q ⁻¹ᵁ W) hUW)) (Spec.map (q.app W))
      (AffineInvariantQuotient.projection Γ(X, U.val) G) (Spec.map ψ) := by
    refine .of_right (h₁₂ := U.property.1.fromSpec) (h₂₂ := chartι σ U) ?_ ?_
      (isPullback_projection_fromSpec hσ U).flip
    · rw [IsAffineOpen.SpecMap_appLE_fromSpec, hψ]
      exact hsq.paste_horiz hq
    · rw [← cancel_mono (chartι σ U), Category.assoc, Category.assoc, hψ, ← fromSpec_projection hσ,
        IsAffineOpen.SpecMap_appLE_fromSpec_assoc f U.property.1 hC hUW, hq.w, reassoc_of% hsq.w]
  rw [AffineInvariantQuotient.projection_def] at hpb
  exact (IsPullback.of_map_of_faithful Scheme.Spec (f := (f.appLE U.val (q ⁻¹ᵁ W) hUW).op)
    (g := (q.app W).op) (h := (CommRingCat.ofHom (algebraMap _ Γ(X, U.val))).op)
    (i := ψ.op) hpb).unop

/-- The base change `q : X' ⟶ Y` of the projection `X ⟶ X/G` along a flat morphism `Y ⟶ X/G`
identifies `Y` with `X'/G`. -/
private theorem isIso_desc_of_isPullback_projection {σ' : G →* Aut X'} [Flat i]
    (hq : IsPullback f q (projection σ hσ) i)
    (hf : ∀ a : G, (σ' a).asIso.hom ≫ f = f ≫ (σ a).asIso.hom)
    (hqσ : ∀ a : G, (σ' a).asIso.hom ≫ q = q) : IsIso (desc σ' q hqσ) := by
  have : IsAffineHom q := MorphismProperty.of_isPullback hq inferInstance
  refine isIso_desc_of_forall_exists q hqσ fun y ↦ ?_
  obtain ⟨U, z, hz⟩ := chartι_jointly_surjective (i y)
  obtain ⟨W, hW, hyW, hWU⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ i ⁻¹ᵁ (chartι σ U).opensRange from ⟨z, hz⟩)
  have hUW : q ⁻¹ᵁ W ≤ f ⁻¹ᵁ U.val := by
    rw [← projection_preimage_opensRange_chartι hσ U, ← Scheme.Hom.comp_preimage, hq.w,
      Scheme.Hom.comp_preimage]
    exact q.preimage_mono hWU
  refine ⟨W, hyW, hW, ?_⟩
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let := Scheme.sectionsMulSemiringAction σ' (.preimage hqσ W)
  let R := FixedPoints.subring Γ(X, U.val) G
  obtain ⟨ψ, hψf, hψ⟩ := exists_flat_specMap_comp_chartι U hW hWU
  have hpo := isPushout_app hσ hq U hW hUW ψ hψ
  let := ψ.hom.toAlgebra
  let := (f.appLE U.val (q ⁻¹ᵁ W) hUW).hom.toAlgebra
  let := (q.app W).hom.toAlgebra
  let := (ψ ≫ q.app W).hom.toAlgebra
  have : Module.Flat R Γ(Y, W) := hψf
  have : IsScalarTower R Γ(Y, W) Γ(X', q ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have : IsScalarTower R Γ(X, U.val) Γ(X', q ⁻¹ᵁ W) := .of_algebraMap_eq' congr($(hpo.w).hom)
  have : Algebra.IsPushout R Γ(Y, W) Γ(X, U.val) Γ(X', q ⁻¹ᵁ W) :=
    CommRingCat.isPushout_iff_isPushout.mp hpo
  have : SMulCommClass G Γ(Y, W) Γ(X', q ⁻¹ᵁ W) := ⟨fun a s c ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congr($(Scheme.smul_app_apply hqσ W a s) * _)⟩
  -- The algebra maps to `Γ(X', q⁻¹(W))` are `q.app W` and `f.appLE U (q⁻¹(W))` by definition.
  exact ⟨Algebra.IsPushout.algebraMap_injective_of_flat R Γ(X, U.val) Subtype.val_injective,
    (TauCeti.Algebra.IsInvariant.of_isPushout R Γ(X, U.val)
      (Scheme.appLE_smul hf U.property.2 (.preimage hqσ W) hUW)).isInvariant⟩

/-- **Quotients by finite groups commute with flat base change.** Let `π : X ⟶ S` be a `G`-invariant
morphism, and let `X'` be the base change of `X` along a flat morphism `g : S' ⟶ S`, with an action
of `G` over `S'` for which `f : X' ⟶ X` is equivariant. Then `X'/G` is the base change of `X/G`
along `g`.

Flatness cannot be dropped: for `C₂` acting on `Spec ℤ[x]` by `x ↦ -x`, the ring of invariants of
`𝔽₂[x]` is `𝔽₂[x]`, while that of `ℤ[x]` reduces modulo `2` to `𝔽₂[x²]`. -/
theorem isPullback_map_of_flat {S S' : Scheme.{u}} {σ' : G →* Aut X'} {π' : X' ⟶ S'} {π : X ⟶ S}
    {g : S' ⟶ S} [Flat g] (sq : IsPullback f π' π g)
    (hf : ∀ a : G, (σ' a).asIso.hom ≫ f = f ≫ (σ a).asIso.hom)
    (hπ' : ∀ a : G, (σ' a).asIso.hom ≫ π' = π') (hπ : ∀ a : G, (σ a).asIso.hom ≫ π = π) :
    IsPullback (map σ' hσ f hf) (desc σ' π' hπ') (desc σ π hπ) g := by
  have hσ' : HasInvariantAffineCover σ' := hσ.of_isPullback sq hf hπ'
  have w : map σ' hσ f hf ≫ desc σ π hπ = desc σ' π' hπ' ≫ g :=
    hom_ext hσ' (by simp [sq.w])
  -- The base change `q` of the projection of `X` along the flat morphism `X/G ×_S S' ⟶ X/G`.
  let q : X' ⟶ pullback (desc σ π hπ) g :=
    pullback.lift (f ≫ projection σ hσ) π' (by simp [sq.w])
  have hq : IsPullback f q (projection σ hσ) (pullback.fst (desc σ π hπ) g) :=
    .of_bot (by simpa [q] using sq) (by simp [q]) (IsPullback.of_hasPullback _ g)
  have hqσ (a : G) : (σ' a).asIso.hom ≫ q = q := by
    ext <;> simp [q, reassoc_of% hf a, hπ' a]
  have := isIso_desc_of_isPullback_projection hσ hq hf hqσ
  refine .of_iso_pullback ⟨w⟩ (asIso (desc σ' q hqσ)) ?_ ?_ <;>
    exact hom_ext hσ' (by simp [q])

end BaseChange

end TauCeti.InvariantQuotient
