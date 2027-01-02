/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.FreeLocus
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Descent.Morphism
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints

/-!
# Base change of the quotient by a finite group

Let a finite group `G` act on a scheme `X` which is covered by invariant affine opens, with quotient
`q : X ⟶ X/G` (`TauCeti.InvariantQuotient.projection`). The formation of `X/G` commutes with base
change along a morphism `i : O ⟶ X/G` which is flat, and along every `i` such that the order of `G`
is invertible on `O`: in both cases the base change `X ×_{X/G} O ⟶ O` is again a categorical
quotient by `G` (`TauCeti.InvariantQuotient.isCategoricalQuotient_of_isPullback_projection`). In
particular `q` is a categorical quotient over every open subscheme of `X/G`.

The charts `Spec Γ(X, U)ᴳ` of `X/G`, for `U` an invariant affine open of `X`, form a basis of the
topology of `X/G` (`TauCeti.InvariantQuotient.isBasis_opensRange_chartι`). Over an affine open
`Spec S` of `O` which maps to such a chart, with `A = Γ(X, U)`, the base change is
`Spec (S ⊗ A) ⟶ Spec S`. Here `S` is the ring of invariants of `S ⊗ A`, because invariants commute
with flat base change, and with every base change to a ring in which the order of `G` is invertible
(`TauCeti.RingTheory.Invariant.BaseChange`). The affine case is
`TauCeti.AffineInvariantQuotient.existsUnique_specAlgebraMap_tensorProduct_comp_eq`.

There is a third case, with no condition on the order of `G`
(`TauCeti.InvariantQuotient.existsUnique_comp_eq_of_isPullback_projection_of_forall_mem_inertia`):
`q` is flat, and there is a function `s` on `X/G`, a nonzerodivisor on `O`, such that the inertia
groups of the points of `X` with `s ≠ 0` act trivially.

For an arbitrary base change, the quotient still has the right underlying space: if `X ⟶ Y` is
integral and surjective, and its fibres over algebraically closed fields are the orbits of `G`, then
`X/G ⟶ Y` is a universal homeomorphism
(`TauCeti.InvariantQuotient.isUniversalHomeomorphism_desc`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé V, §1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
  TauCeti.AlgebraicGeometry

universe u v

namespace TauCeti.InvariantQuotient

open TauCeti.SchemeInertia

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G] {σ : G →* Aut X}

/-- The charts of the quotient, attached to the invariant affine opens of `X`, form a basis of its
topology. -/
theorem isBasis_opensRange_chartι (hσ : HasInvariantAffineCover σ) :
    Opens.IsBasis (Set.range fun U : InvariantAffineOpens σ ↦ (chartι σ U).opensRange) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W y} hy ↦ ?_
  obtain ⟨x, rfl⟩ := (projection σ hσ).surjective y
  obtain ⟨U, hU⟩ := hasInvariantAffineCover_iff.mp hσ x
  have hW : (projection σ hσ ⁻¹ᵁ W).IsInvariant σ :=
    .preimage_of_comp_eq (asIso_hom_projection hσ) W
  obtain ⟨r, hxr, hr⟩ := exists_basicOpen_le U hW hU hy
  have h : projection σ hσ ⁻¹ᵁ (chartι σ (U.basicOpen r)).opensRange =
      X.basicOpen (r : Γ(X, U.val)) :=
    (projection_preimage_opensRange_chartι hσ _).trans (U.coe_basicOpen r)
  refine ⟨_, ⟨U.basicOpen r, rfl⟩, h.ge hxr, fun z hz ↦ ?_⟩
  obtain ⟨x', rfl⟩ := (projection σ hσ).surjective z
  exact hr (h.le hz)

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

/-- The case of an affine scheme `Spec S` over `O` which maps to the chart `Spec Γ(X, U)ᴳ`. The
assertion follows from the corresponding one for the affine invariant quotient of `Γ(X, U)`. -/
private theorem existsUnique_pullback_snd_comp_eq (hσ : HasInvariantAffineCover σ)
    {X' O Z : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ O} {i : O ⟶ quotient σ}
    (hp : IsPullback p q (projection σ hσ) i)
    {σ' : G → (X' ⟶ X')} (hσ' : ∀ g, σ' g ≫ p = p ≫ (σ g).asIso.hom) (hσ'q : ∀ g, σ' g ≫ q = q)
    (h : X' ⟶ Z) (hh : ∀ g, σ' g ≫ h = h) (U : InvariantAffineOpens σ) {S : CommRingCat.{u}}
    (l : Spec S ⟶ O) (j : Spec S ⟶ (chartDiagram σ).obj U) (hj : j ≫ chartι σ U = l ≫ i)
    (hS : letI := Scheme.sectionsMulSemiringAction σ U.property.2
      letI : Algebra (FixedPoints.subring Γ(X, U.val) G) S := (Spec.preimage j).hom.toAlgebra
      ∀ f : Spec (.of (S ⊗[FixedPoints.subring Γ(X, U.val) G] Γ(X, U.val))) ⟶ Z,
        (∀ g, AffineInvariantQuotient.specComap _ G g ≫ f = f) →
          ∃! φ : Spec S ⟶ Z, Spec.algebraMap S _ ≫ φ = f) :
    ∃! φ : Spec S ⟶ Z, pullback.snd q l ≫ φ = pullback.fst q l ≫ h := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let A := Γ(X, U.val)
  let R := FixedPoints.subring A G
  let c := U.property.1.fromSpec
  let ψ : CommRingCat.of R ⟶ S := Spec.preimage j
  have hψ : Spec.map ψ = j := Spec.map_preimage j
  let : Algebra R S := ψ.hom.toAlgebra
  let r := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom)
  let π := Spec.algebraMap S (S ⊗[R] A)
  -- the base change of `Spec A ⟶ Spec R` to `Spec S`
  have hr : IsPullback r π (AffineInvariantQuotient.projection A G) j := by
    rw [← hψ, AffineInvariantQuotient.projection_def]
    exact (CommRingCat.isPushout_tensorProduct R S A).op.map Scheme.Spec
  have hrc : IsPullback (r ≫ c) π (projection σ hσ) (l ≫ i) :=
    hj ▸ hr.paste_horiz (isPullback_projection_fromSpec hσ U).flip
  let c' : Spec (.of (S ⊗[R] A)) ⟶ X' := hp.lift (r ≫ c) (π ≫ l)
    (by rw [hrc.w, Category.assoc])
  have hc'p : c' ≫ p = r ≫ c := hp.lift_fst _ _ _
  have hc'q : c' ≫ q = π ≫ l := hp.lift_snd _ _ _
  have hsq : IsPullback c' π q l := .of_right (by rwa [hc'p]) hc'q hp
  have key (φ : Spec S ⟶ Z) :
      pullback.snd q l ≫ φ = pullback.fst q l ≫ h ↔ π ≫ φ = c' ≫ h := by
    rw [← cancel_epi hsq.isoPullback.hom, hsq.isoPullback_hom_snd_assoc,
      hsq.isoPullback_hom_fst_assoc]
  simp only [key]
  refine hS (c' ≫ h) fun g ↦ ?_
  have : AffineInvariantQuotient.specComap (S ⊗[R] A) G g ≫ c' = c' ≫ σ' g⁻¹ := by
    refine hp.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hc'p, hσ', reassoc_of% hc'p,
        ← specComap_fromSpec U.property.1 U.property.2,
        AffineInvariantQuotient.specComap_comp_specMap_includeRight_assoc]
    · rw [Category.assoc, Category.assoc, hσ'q, hc'q,
        AffineInvariantQuotient.specComap_specAlgebraMap_assoc]
  rw [reassoc_of% this, hh]

/-- The reduction of the universal property of the base change along `i : O ⟶ X/G` to the affine
opens `W` of `O` which map to a chart `Spec Γ(X, U)ᴳ`. -/
private theorem existsUnique_comp_eq_of_forall_affine (hσ : HasInvariantAffineCover σ)
    {X' O Z : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ O} {i : O ⟶ quotient σ}
    (hp : IsPullback p q (projection σ hσ) i)
    {σ' : G → (X' ⟶ X')} (hσ' : ∀ g, σ' g ≫ p = p ≫ (σ g).asIso.hom) (hσ'q : ∀ g, σ' g ≫ q = q)
    (h : X' ⟶ Z) (hh : ∀ g, σ' g ≫ h = h)
    (hS : ∀ (U : InvariantAffineOpens σ) (W : O.affineOpens) (j : Spec Γ(O, W) ⟶ _),
      j ≫ chartι σ U = W.property.fromSpec ≫ i →
      letI := Scheme.sectionsMulSemiringAction σ U.property.2
      letI : Algebra (FixedPoints.subring Γ(X, U.val) G) Γ(O, W) := (Spec.preimage j).hom.toAlgebra
      ∀ f : Spec (.of (Γ(O, W) ⊗[FixedPoints.subring Γ(X, U.val) G] Γ(X, U.val))) ⟶ Z,
        (∀ g, AffineInvariantQuotient.specComap _ G g ≫ f = f) →
          ∃! φ : Spec Γ(O, W) ⟶ Z, Spec.algebraMap Γ(O, W) _ ≫ φ = f) :
    ∃! φ : O ⟶ Z, q ≫ φ = h := by
  let K := {k : InvariantAffineOpens σ × O.affineOpens //
    k.2.val ≤ i ⁻¹ᵁ (chartι σ k.1).opensRange}
  have (k : K) : IsOpenImmersion k.val.2.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec k.val.2.property
  refine q.existsUnique_comp_eq_of_isBasis h (fun k : K ↦ k.val.2.property.fromSpec)
    (Opens.isBasis_iff_nbhd.mpr fun {W y} hy ↦ ?_) fun ⟨⟨U, W⟩, hUW⟩ ↦ ?_
  · obtain ⟨x, hx⟩ := (projection σ hσ).surjective (i y)
    obtain ⟨U, hU⟩ := hasInvariantAffineCover_iff.mp hσ x
    have hy' : y ∈ i ⁻¹ᵁ (chartι σ U).opensRange := by
      rw [Scheme.Hom.mem_preimage, ← hx, ← Scheme.Hom.mem_preimage,
        projection_preimage_opensRange_chartι]
      exact hU
    obtain ⟨W', hW', hyW', hle⟩ :=
      Opens.isBasis_iff_nbhd.mp O.isBasis_affineOpens (show y ∈ W ⊓ _ from ⟨hy, hy'⟩)
    exact ⟨_, ⟨⟨(U, ⟨W', hW'⟩), hle.trans inf_le_right⟩, rfl⟩,
      (IsAffineOpen.opensRange_fromSpec hW').ge hyW',
      (IsAffineOpen.opensRange_fromSpec hW').trans_le (hle.trans inf_le_left)⟩
  · let j : Spec Γ(O, W.val) ⟶ (chartDiagram σ).obj U :=
      IsOpenImmersion.lift (chartι σ U) (W.property.fromSpec ≫ i) (by
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, W.property.range_fromSpec]
        exact Set.image_subset_iff.mpr hUW)
    have hj : j ≫ chartι σ U = W.property.fromSpec ≫ i := IsOpenImmersion.lift_fac _ _ _
    exact existsUnique_pullback_snd_comp_eq hσ hp hσ' hσ'q h hh U _ j hj (hS U W j hj)

/-- **Base change of the quotient by a finite group.** Let `q : X' ⟶ O` be the base change of the
projection `X ⟶ X/G` along `i : O ⟶ X/G`, and let `σ' g : X' ⟶ X'` be the morphism over `O` which
lifts the action of `g` on `X`. Suppose that `i` is flat, for instance an open immersion, or that
the order of `G` is invertible on `O`. Then `q` is again a categorical quotient: every morphism
`h : X' ⟶ Z` invariant under all `σ' g` factors uniquely through `q`. -/
theorem existsUnique_comp_eq_of_isPullback_projection (hσ : HasInvariantAffineCover σ)
    {X' O Z : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ O} {i : O ⟶ quotient σ}
    (hi : Flat i ∨ Scheme.IsInvertibleOn (Nat.card G) O)
    (hp : IsPullback p q (projection σ hσ) i)
    {σ' : G → (X' ⟶ X')} (hσ' : ∀ g, σ' g ≫ p = p ≫ (σ g).asIso.hom) (hσ'q : ∀ g, σ' g ≫ q = q)
    (h : X' ⟶ Z) (hh : ∀ g, σ' g ≫ h = h) : ∃! φ : O ⟶ Z, q ≫ φ = h := by
  refine existsUnique_comp_eq_of_forall_affine hσ hp hσ' hσ'q h hh fun U W j hj ↦ ?_
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let : Algebra (FixedPoints.subring Γ(X, U.val) G) Γ(O, W) := (Spec.preimage j).hom.toAlgebra
  refine AffineInvariantQuotient.existsUnique_specAlgebraMap_tensorProduct_comp_eq
    (hi.imp (fun (_ : Flat i) ↦ ?_) fun hi ↦ hi.isUnit _ _ W.val)
  have : MorphismProperty.HasOfPostcompProperty @Flat (.monomorphisms Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
  have := IsAffineOpen.isOpenImmersion_fromSpec W.property
  refine RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp ?_)
  rw [Spec.map_preimage]
  exact MorphismProperty.of_postcomp @Flat j (chartι σ U) (W' := .monomorphisms _)
    (inferInstanceAs (Mono (chartι σ U))) (by rw [hj]; infer_instance)

/-- **Base change of the quotient by a finite group, away from the points with inertia.** Let
`q : X' ⟶ O` be the base change of the projection `X ⟶ X/G` along `i : O ⟶ X/G`, and let
`σ' g : X' ⟶ X'` be the morphism over `O` which lifts the action of `g` on `X`. Suppose that
`X ⟶ X/G` is flat, and let `s` be a function on `X/G` such that at the points of `X` over which `s`
does not vanish, the inertia group acts trivially on all of `X`. If the pullback of `s` to `O` is a
nonzerodivisor on every affine open of `O`, then `q` is again a categorical quotient: every morphism
`h : X' ⟶ Z` invariant under all `σ' g` factors uniquely through `q`. -/
theorem existsUnique_comp_eq_of_isPullback_projection_of_forall_mem_inertia
    (hσ : HasInvariantAffineCover σ) [Flat (projection σ hσ)] {s : Γ(quotient σ, ⊤)}
    (hs : ∀ x, projection σ hσ x ∈ (quotient σ).basicOpen s → ∀ g ∈ inertia σ x, σ g = 1)
    {X' O Z : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ O} {i : O ⟶ quotient σ}
    (hi : ∀ W : O.affineOpens, IsSMulRegular Γ(O, W)
      (O.presheaf.map (homOfLE (le_top : W.val ≤ ⊤)).op (i.appTop s)))
    (hp : IsPullback p q (projection σ hσ) i)
    {σ' : G → (X' ⟶ X')} (hσ' : ∀ g, σ' g ≫ p = p ≫ (σ g).asIso.hom) (hσ'q : ∀ g, σ' g ≫ q = q)
    (h : X' ⟶ Z) (hh : ∀ g, σ' g ≫ h = h) : ∃! φ : O ⟶ Z, q ≫ φ = h := by
  refine existsUnique_comp_eq_of_forall_affine hσ hp hσ' hσ'q h hh fun U W j hj ↦ ?_
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let R := FixedPoints.subring Γ(X, U.val) G
  let : Algebra R Γ(O, W) := (Spec.preimage j).hom.toAlgebra
  have : Flat (AffineInvariantQuotient.projection Γ(X, U.val) G) :=
    MorphismProperty.of_isPullback (isPullback_projection_fromSpec hσ U).flip ‹_›
  have : Module.Flat R Γ(X, U.val) := by
    rw [AffineInvariantQuotient.projection_def] at this
    exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp this)
  -- the function `s` on the chart of `U`
  let r : R := (Scheme.ΓSpecIso (.of R)).hom ((chartι σ U).appTop s)
  open AffineInvariantQuotient in
  refine existsUnique_specAlgebraMap_tensorProduct_comp_eq_of_forall_mem_inertia_smul_eq (r := r)
    (fun Q _ hQ g hg a ↦ ?_) ?_
  · let P : Spec Γ(X, U.val) := ⟨Q, ‹_›⟩
    have hP : AffineInvariantQuotient.projection Γ(X, U.val) G P ∈
        chartι σ U ⁻¹ᵁ (quotient σ).basicOpen s := by
      rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine', projection_def]
      -- by definition, `Spec.map` sends `P` to the inverse image of `Q`, and the basic open subset
      -- of `r` consists of the prime ideals not containing `r`
      exact hQ
    -- an element of `Q.inertia G` is in the inertia group of the point of `X` given by `Q`
    have h1 : σ g = 1 := by
      refine hs (U.property.1.fromSpec P) ?_ g ((inertia_fromSpec U P).ge hg)
      rwa [← Scheme.Hom.comp_apply, fromSpec_projection, Scheme.Hom.comp_apply]
    conv_rhs => rw [← one_smul G a]
    rw [Scheme.sectionsMulSemiringAction_smul_def, Scheme.sectionsMulSemiringAction_smul_def]
    exact congr($(Scheme.Hom.congr_appLE _ (by rw [map_inv, map_inv, h1, map_one]) _ _ _ _).hom a)
  · -- the image of `s` in `Γ(O, W)` is computed through the chart
    have h2 : (chartι σ U).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom ≫ Spec.preimage j =
        i.appTop ≫ O.presheaf.map (homOfLE (le_top : W.val ≤ ⊤)).op := by
      rw [← Scheme.ΓSpecIso_naturality, Spec.map_preimage, ← Scheme.Hom.comp_appTop_assoc, hj,
        ← Iso.eq_comp_inv, Scheme.Hom.comp_appTop, Category.assoc,
        ← W.property.fromSpec_appLE_self W.property.fromSpec_preimage_self.ge,
        Scheme.Hom.map_appLE]
      -- the inverse image of `⊤` is `⊤` by definition
      exact congrArg _ (Scheme.Hom.appLE_eq_app _).symm
    refine Set.mem_of_eq_of_mem congr($(h2).hom s) (mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ ?_)
    exact hi W (by simpa [mul_comm] using hx)

/-- The base change `q : X' ⟶ O` of the projection `X ⟶ X/G` along a morphism `i : O ⟶ X/G` which
is flat, or for which the order of `G` is invertible on `O`, is a categorical quotient by the action
`σ'` of `G` on `X'` which lifts `σ`. -/
theorem isCategoricalQuotient_of_isPullback_projection (hσ : HasInvariantAffineCover σ)
    {X' O : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ O} {i : O ⟶ quotient σ}
    (hi : Flat i ∨ Scheme.IsInvertibleOn (Nat.card G) O)
    (hp : IsPullback p q (projection σ hσ) i) {σ' : G →* Aut X'}
    (hσ' : ∀ g, (σ' g).asIso.hom ≫ p = p ≫ (σ g).asIso.hom)
    (hσ'q : ∀ g, (σ' g).asIso.hom ≫ q = q) : CategoryTheory.IsCategoricalQuotient σ' q :=
  .of_existsUnique_comp_eq hσ'q fun _ h hh ↦
    existsUnique_comp_eq_of_isPullback_projection hσ hi hp hσ' hσ'q h hh

/-! ### Arbitrary base change -/

/-- Let `q : X ⟶ Y` be an integral surjective morphism, invariant under the action of a finite group
`G` on `X`, such that two points of `X` with values in an algebraically closed field and with the
same image in `Y` are in the same orbit of `G`. Then `X/G ⟶ Y` is a universal homeomorphism. -/
theorem isUniversalHomeomorphism_desc {Y : Scheme.{u}} (q : X ⟶ Y)
    (hq : ∀ g, (σ g).asIso.hom ≫ q = q) [IsIntegralHom q] [Surjective q]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x₁ x₂ : Spec (.of K) ⟶ X), x₁ ≫ q = x₂ ≫ q →
      ∃ g, x₁ ≫ (σ g).asIso.hom = x₂) : IsUniversalHomeomorphism (desc σ q hq) := by
  have hσ : HasInvariantAffineCover σ := hasInvariantAffineCover_of_isAffineHom q hq
  have hc : projection σ hσ ≫ desc σ q hq = q := projection_desc hσ q hq
  have : UniversallyClosed (projection σ hσ ≫ desc σ q hq) := by rw [hc]; infer_instance
  have : Surjective (projection σ hσ ≫ desc σ q hq) := by rwa [hc]
  refine (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective _).mpr
    ⟨.of_comp_surjective (projection σ hσ) _, ?_, .of_comp (projection σ hσ) _⟩
  have hinj := (tfae_universallyInjective (desc σ q hq)).out 1 2
  refine hinj.mpr fun K _ y₁ y₂ hy ↦ ?_
  -- it suffices to compare `y₁` and `y₂` over an algebraic closure, where they lift to `X`
  let t := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  obtain ⟨x₁, hx₁⟩ := (projection σ hσ).exists_comp_eq_of_isIntegralHom (t ≫ y₁)
  obtain ⟨x₂, hx₂⟩ := (projection σ hσ).exists_comp_eq_of_isIntegralHom (t ≫ y₂)
  obtain ⟨g, rfl⟩ := h _ x₁ x₂ (by
    rw [← hc, reassoc_of% hx₁, reassoc_of% hx₂]
    exact congrArg (t ≫ ·) hy)
  rw [← cancel_epi t, ← hx₁, ← hx₂, Category.assoc, asIso_hom_projection]

end TauCeti.InvariantQuotient
