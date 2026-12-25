/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Inertia
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Fppf
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.RingTheory.Invariant.Etale

/-!
# The free locus of a finite group acting on a scheme

Let a finite group `G` act on a scheme `X` by automorphisms, `σ : G →* Aut X`, such that the
invariant affine opens of `X` cover it. The *free locus* of the action is the set of points of `X`
with trivial inertia group (`TauCeti.SchemeInertia.inertia`), the points at which no `g ≠ 1` fixes
a geometric point. This file shows that the free locus is an invariant open of `X`, and that the
action is free on it in the scheme-theoretic sense of
`TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Fppf`: every point of the free locus lies in
an invariant affine open `U` such that, for every `g ≠ 1`, the displacements `g • a - a` of
sections `a` over `U` generate the unit ideal. In particular, if every point of `X` has trivial
inertia, the quotient projection `X ⟶ X/G` is a finite étale `G`-torsor.

The proof is affine. On an invariant affine open `V` with sections `A = Γ(X, V)`, the inertia
group of the point given by a prime `𝔭` of `A` is `Ideal.inertia G 𝔭`. If it is trivial, prime
avoidance and the norm give an invariant `r ∉ 𝔭` lying in every displacement ideal
`(g • a - a)_a` with `g ≠ 1` (`Ideal.exists_mem_fixedPoints_notMem_forall_mem_span_smul_sub`),
and the invariant basic open `X.basicOpen r ⊆ V` is the required neighbourhood: there `r` becomes
a unit. This is the argument by which an invariant affine neighbourhood of a free orbit is
shrunk to one avoiding the fixed points.

For a group of prime order `p`, such as a cyclic group `C_p = ⟨σ⟩` acting on a scheme, every
inertia group is trivial or everything, so the free locus is the complement of the
scheme-theoretic fixed locus of any `g ≠ 1`, the equalizer of `σ g` and the identity
(`TauCeti.InvariantQuotient.freeLocus_eq_compl_range_equalizer_ι`). When `X` is separated this
fixed locus is a closed subscheme, by Mathlib's instance
`AlgebraicGeometry.IsClosedImmersion (Limits.equalizer.ι f g)`.

## Main definitions

* `TauCeti.InvariantQuotient.freeLocus σ`: the points of `X` with trivial inertia group.
* `TauCeti.InvariantQuotient.freeLocusOpens σ hσ`: the free locus as an open of `X`, when the
  invariant affine opens cover `X`.

## Main results

* `TauCeti.InvariantQuotient.inertia_fromSpec`: on an invariant affine open, inertia groups of
  points are the inertia groups `Ideal.inertia G 𝔭` of the corresponding primes of the sections.
* `TauCeti.InvariantQuotient.exists_span_smul_sub_eq_top_of_mem_freeLocus`: every point of the
  free locus lies in an invariant affine open on which the action is free.
* `TauCeti.InvariantQuotient.isOpen_freeLocus`,
  `TauCeti.InvariantQuotient.isInvariant_freeLocusOpens`: the free locus is an invariant open.
* `TauCeti.InvariantQuotient.etale_projection_of_forall_inertia_eq_bot`,
  `TauCeti.InvariantQuotient.isFinite_projection_of_forall_inertia_eq_bot`,
  `TauCeti.InvariantQuotient.isPullback_projection_of_forall_inertia_eq_bot`: if every point has
  trivial inertia, the quotient projection is a finite étale `G`-torsor.
* `TauCeti.InvariantQuotient.isPullback_map_of_forall_inertia_eq_bot`: if every point has trivial
  inertia, the quotient commutes with every base change.
* `TauCeti.InvariantQuotient.freeLocus_eq_compl_range_equalizer_ι`: for `G` of prime order and
  `g ≠ 1`, the free locus is the complement of the fixed locus of `g`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé V, §2: the
  quotient by a finite group is étale at the points with trivial inertia group.
* T. Feng, *Smith theory and cyclic base change functoriality*, Forum Math. Pi **12** (2024),
  e1, §3.2 and Lemma 3.6: the action of `C_p` on the complement of its fixed locus is free.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.SchemeInertia

namespace TauCeti.InvariantQuotient

universe u v

variable {X : Scheme.{u}} {G : Type v} [Group G] {σ : G →* Aut X}

variable (σ) in
/-- The **free locus** of an action of `G` on `X`: the points with trivial inertia group, at which
no `g ≠ 1` fixes a geometric point. -/
def freeLocus : Set X :=
  {x | inertia σ x = ⊥}

/-- A point lies in the free locus exactly when its inertia group is trivial. -/
@[simp]
theorem mem_freeLocus_iff {x : X} : x ∈ freeLocus σ ↔ inertia σ x = ⊥ :=
  Iff.rfl

/-- The free locus is invariant: a point lies in it exactly when its image under `σ g` does. -/
theorem apply_mem_freeLocus_iff (g : G) {x : X} :
    (σ g).asIso.hom x ∈ freeLocus σ ↔ x ∈ freeLocus σ := by
  rw [mem_freeLocus_iff, mem_freeLocus_iff, inertia_apply_eq_map_conj]
  exact Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective

/-- On the chart `Spec Γ(X, U)` of an invariant affine open `U`, the inertia group of the point of
`X` given by a prime `𝔭` of the sections is Mathlib's inertia group `Ideal.inertia G 𝔭`, of the
elements acting trivially on `Γ(X, U) ⧸ 𝔭`. -/
theorem inertia_fromSpec (U : InvariantAffineOpens σ) (P : Spec Γ(X, U.val)) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    inertia σ (U.property.1.fromSpec P) = P.asIdeal.inertia G := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  rw [inertia_apply_of_mono σ (AffineInvariantQuotient.specAction Γ(X, U.val) G) _
    (specAction_fromSpec U.property.1 U.property.2), inertia_specAction]

/-- Every point of an invariant affine open on which the action is free, in the sense that the
displacements `g • a - a` of sections generate the unit ideal for every `g ≠ 1`, has trivial
inertia. -/
theorem mem_freeLocus_of_span_smul_sub_eq_top (U : InvariantAffineOpens σ)
    (hU : letI := Scheme.sectionsMulSemiringAction σ U.property.2
      ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.val) ↦ g • a - a) = ⊤)
    {x : X} (hx : x ∈ U.val) : x ∈ freeLocus σ := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  obtain ⟨P, rfl⟩ := U.property.1.range_fromSpec.ge hx
  rw [mem_freeLocus_iff, inertia_fromSpec, Subgroup.eq_bot_iff_forall]
  refine fun g hg ↦ of_not_not fun hg1 ↦ P.isPrime.ne_top ?_
  -- An element of the inertia group moves every section within `𝔭`.
  rw [eq_top_iff, ← hU g hg1, Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  exact Ideal.mem_inertia.mp hg a

/-- **The free locus of an action of prime order is the complement of the fixed locus.** If `G`
has prime order and `g ≠ 1`, a point has trivial inertia exactly when it lies outside the
scheme-theoretic fixed locus of `g`, the equalizer of `σ g` and the identity. -/
theorem freeLocus_eq_compl_range_equalizer_ι [Fact (Nat.card G).Prime] {g : G} (hg : g ≠ 1) :
    freeLocus σ = (Set.range (equalizer.ι (σ g).asIso.hom (𝟙 X)))ᶜ := by
  rw [range_equalizer_ι]
  ext x
  refine ⟨fun hx hgx ↦ hg (Subgroup.mem_bot.mp (mem_freeLocus_iff.mp hx ▸ hgx)), fun hx ↦ ?_⟩
  exact (inertia σ x).eq_bot_or_eq_top_of_prime_card.resolve_right
    fun htop ↦ hx (htop ▸ Subgroup.mem_top g : g ∈ inertia σ x)

variable [Finite G]

/-- **Free invariant affine neighbourhoods of the free locus.** If the invariant affine opens cover
`X`, every point with trivial inertia lies in an invariant affine open `U` on which the action is
free: for every `g ≠ 1`, the displacements `g • a - a` of sections over `U` generate the unit
ideal. -/
theorem exists_span_smul_sub_eq_top_of_mem_freeLocus (hσ : HasInvariantAffineCover σ) {x : X}
    (hx : x ∈ freeLocus σ) :
    ∃ U : InvariantAffineOpens σ, x ∈ U.val ∧
      letI := Scheme.sectionsMulSemiringAction σ U.property.2
      ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.val) ↦ g • a - a) = ⊤ := by
  obtain ⟨V, hxV⟩ := hasInvariantAffineCover_iff.mp hσ x
  let := Scheme.sectionsMulSemiringAction σ V.property.2
  obtain ⟨P, rfl⟩ := V.property.1.range_fromSpec.ge hxV
  rw [mem_freeLocus_iff, inertia_fromSpec] at hx
  have : P.asIdeal.IsPrime := PrimeSpectrum.isPrime P
  obtain ⟨r, hrP, hrJ⟩ := Ideal.exists_mem_fixedPoints_notMem_forall_mem_span_smul_sub P.asIdeal hx
  have hW : (X.basicOpen (r : Γ(X, V.val))).IsInvariant σ := V.property.2.basicOpen _ r.property
  refine ⟨⟨X.basicOpen (r : Γ(X, V.val)), V.property.1.basicOpen _, hW⟩, ?_, ?_⟩
  · rw [← Scheme.Hom.mem_preimage, IsAffineOpen.fromSpec_preimage_basicOpen]
    exact (PrimeSpectrum.mem_basicOpen _ _).mpr hrP
  · -- Restriction to `X.basicOpen r` is equivariant and makes `r` a unit.
    let := Scheme.sectionsMulSemiringAction σ hW
    exact fun g hg ↦ Ideal.span_smul_sub_eq_top_of_isUnit_map
      (X.presheaf.map (homOfLE (X.basicOpen_le (r : Γ(X, V.val)))).op).hom
      (Scheme.presheaf_map_smul V.property.2 hW _) (hrJ g hg)
      (X.toRingedSpace.isUnit_res_basicOpen _)

/-- If the invariant affine opens cover `X`, the free locus is open. -/
theorem isOpen_freeLocus (hσ : HasInvariantAffineCover σ) : IsOpen (freeLocus σ) :=
  isOpen_iff_forall_mem_open.mpr fun _ hx ↦
    have ⟨U, hxU, hU⟩ := exists_span_smul_sub_eq_top_of_mem_freeLocus hσ hx
    ⟨U.val, fun _ hy ↦ mem_freeLocus_of_span_smul_sub_eq_top U hU hy, U.val.isOpen, hxU⟩

variable (σ) in
/-- The free locus as an open of `X`, when the invariant affine opens cover `X`. -/
def freeLocusOpens (hσ : HasInvariantAffineCover σ) : X.Opens :=
  ⟨freeLocus σ, isOpen_freeLocus hσ⟩

/-- The points of `freeLocusOpens σ hσ` are those of the free locus. -/
@[simp]
theorem coe_freeLocusOpens (hσ : HasInvariantAffineCover σ) :
    (freeLocusOpens σ hσ : Set X) = freeLocus σ :=
  (rfl)

/-- A point lies in `freeLocusOpens σ hσ` exactly when its inertia group is trivial. -/
@[simp]
theorem mem_freeLocusOpens_iff (hσ : HasInvariantAffineCover σ) {x : X} :
    x ∈ freeLocusOpens σ hσ ↔ inertia σ x = ⊥ :=
  Iff.rfl

/-- The free locus is an invariant open. -/
theorem isInvariant_freeLocusOpens (hσ : HasInvariantAffineCover σ) :
    (freeLocusOpens σ hσ).IsInvariant σ :=
  Scheme.Opens.isInvariant_iff.mpr fun g ↦
    SetLike.coe_injective (Set.ext fun _ ↦ apply_mem_freeLocus_iff g)

/-! ### Actions with trivial inertia -/

section TrivialInertia

variable (hσ : HasInvariantAffineCover σ) (h : ∀ x : X, inertia σ x = ⊥)
include h

/-- If every point has trivial inertia, the quotient projection `X ⟶ X/G` is étale. -/
theorem etale_projection_of_forall_inertia_eq_bot : Etale (projection σ hσ) :=
  etale_projection_of_free hσ fun x ↦ exists_span_smul_sub_eq_top_of_mem_freeLocus hσ (h x)

/-- If every point has trivial inertia, the quotient projection `X ⟶ X/G` is finite. -/
theorem isFinite_projection_of_forall_inertia_eq_bot : IsFinite (projection σ hσ) :=
  isFinite_projection_of_free hσ fun x ↦ exists_span_smul_sub_eq_top_of_mem_freeLocus hσ (h x)

/-- **Actions with trivial inertia are torsors.** If every point has trivial inertia, the identity
and the automorphism `σ g` on the component of `g` exhibit `∐_g X` as the kernel pair
`X ×_{X/G} X` of the quotient projection. -/
theorem isPullback_projection_of_forall_inertia_eq_bot :
    IsPullback (Sigma.desc fun _ : G ↦ 𝟙 X) (Sigma.desc fun g : G ↦ (σ g).asIso.hom)
      (projection σ hσ) (projection σ hσ) :=
  isPullback_projection_of_free hσ fun x ↦ exists_span_smul_sub_eq_top_of_mem_freeLocus hσ (h x)

/-- **Quotients by actions with trivial inertia commute with base change.** Let `G` act on `X` with
trivial inertia, let `π : X ⟶ S` be a `G`-invariant morphism, and let `X'` be the base change of
`X` along `g : S' ⟶ S`, with an action of `G` over `S'` for which `f : X' ⟶ X` is equivariant.
Then `X'/G` is the base change of `X/G` along `g`.

Trivial inertia cannot be dropped: for `C₂` acting on `Spec ℤ[x]` by `x ↦ -x`, the ring of
invariants of `𝔽₂[x]` is `𝔽₂[x]`, while that of `ℤ[x]` reduces modulo `2` to `𝔽₂[x²]`. -/
theorem isPullback_map_of_forall_inertia_eq_bot {X' S S' : Scheme.{u}} {σ' : G →* Aut X'}
    {f : X' ⟶ X} {π' : X' ⟶ S'} {π : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback f π' π g)
    (hf : ∀ a : G, (σ' a).asIso.hom ≫ f = f ≫ (σ a).asIso.hom)
    (hπ' : ∀ a : G, (σ' a).asIso.hom ≫ π' = π') (hπ : ∀ a : G, (σ a).asIso.hom ≫ π = π) :
    IsPullback (map σ' hσ f hf) (desc σ' π' hπ') (desc σ π hπ) g := by
  have hσ' : HasInvariantAffineCover σ' := hσ.of_isPullback sq hf hπ'
  have := etale_projection_of_forall_inertia_eq_bot hσ h
  have w : map σ' hσ f hf ≫ desc σ π hπ = desc σ' π' hπ' ≫ g :=
    hom_ext hσ' (by simp [sq.w])
  -- The base change `q` of the projection of `X` is an effective epimorphism from `X'`.
  let q : X' ⟶ pullback (desc σ π hπ) g :=
    pullback.lift (f ≫ projection σ hσ) π' (by simp [sq.w])
  have hq : IsPullback f q (projection σ hσ) (pullback.fst (desc σ π hπ) g) :=
    .of_bot (by simpa [q] using sq) (by simp [q]) (IsPullback.of_hasPullback _ g)
  have : Etale q := MorphismProperty.of_isPullback (P := @Etale) hq ‹_›
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) hq inferInstance
  -- Morphisms to `X'` with the same composite with `q` differ locally by elements of `G`.
  have key {T : Scheme.{u}} (a b : T ⟶ X') (hab : a ≫ q = b ≫ q) :
      a ≫ projection σ' hσ' = b ≫ projection σ' hσ' := by
    have h₁ : (a ≫ f) ≫ projection σ hσ = (b ≫ f) ≫ projection σ hσ := by
      simpa [q] using hab =≫ pullback.fst _ _
    have h₂ : a ≫ π' = b ≫ π' := by simpa [q] using hab =≫ pullback.snd _ _
    obtain ⟨k, hk₁, hk₂⟩ :=
      (isPullback_projection_of_forall_inertia_eq_bot hσ h).exists_lift _ _ h₁
    refine Scheme.Cover.hom_ext ((sigmaOpenCover fun _ : G ↦ X).pullback₁ k) _ _ fun (i : G) ↦ ?_
    let c := pullback.fst k (Sigma.ι (fun _ : G ↦ X) i)
    have hc₁ : c ≫ a ≫ f = pullback.snd k (Sigma.ι (fun _ : G ↦ X) i) := by
      rw [← hk₁, pullback.condition_assoc]; simp
    have hc₂ : c ≫ b ≫ f = pullback.snd k (Sigma.ι (fun _ : G ↦ X) i) ≫ (σ i).asIso.hom := by
      rw [← hk₂, pullback.condition_assoc]; simp
    have hc : c ≫ b = c ≫ a ≫ (σ' i).asIso.hom :=
      sq.hom_ext (by rw [Category.assoc, hc₂, ← hc₁]; simp [hf])
        (by simp only [Category.assoc, hπ', h₂])
    -- `c` is by definition the morphism of index `i` of the pulled back cover
    exact (show c ≫ a ≫ _ = c ≫ b ≫ _ by simp [reassoc_of% hc])
  let e : pullback (desc σ π hπ) g ⟶ quotient σ' :=
    EffectiveEpi.desc q (projection σ' hσ') key
  have he : q ≫ e = projection σ' hσ' := EffectiveEpi.fac _ _ key
  refine .of_iso_pullback ⟨w⟩ ⟨pullback.lift _ _ w, e, ?_, ?_⟩ (by simp) (by simp)
  · refine hom_ext hσ' ?_
    rw [← Category.assoc, show projection σ' hσ' ≫ pullback.lift _ _ w = q by
      ext <;> simp [q], he, Category.comp_id]
  · rw [← cancel_epi q, reassoc_of% he]
    ext <;> simp [q]

end TrivialInertia

end TauCeti.InvariantQuotient
