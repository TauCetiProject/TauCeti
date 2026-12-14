/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.Algebra.Module.Submodule.Superfluous

import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Projective covers

A **projective cover** of a module `M` is a surjection `f : P →ₗ[R] M` from a projective module
whose kernel is superfluous in `P` (`TauCeti.IsSuperfluous`). Mathlib has projective objects but no
projective covers; this file supplies the predicate and the two facts everything downstream rests
on.

Both rest on the minimality packaged in `TauCeti.IsSuperfluous.surjective_of_surjective_comp`: over
a covering module that is an additive group, a map into the source of a cover whose composite with
the cover is onto is itself onto, the kernel of a cover being too small for the image of such a map
to miss it. This is the sense in which the superfluous-kernel condition makes a cover *minimal*,
and read backwards it is `TauCeti.isProjectiveCover_iff_forall_surjective`: over an additive group
the covers of `M` are exactly the essential epimorphisms onto `M` from a projective module. Both
directions need differences, so neither is available for a covering module that is only a monoid.

The first fact is that a projective cover receives every projective presentation: if `Q` is
projective and `g : Q →ₗ[R] M` is surjective, then `g` factors as `f ∘ₗ h` with `h : Q →ₗ[R] P`
**surjective** (`TauCeti.IsProjectiveCover.exists_surjective`); taking for `Q` the finite free
module on a generating family, this reads off that a cover of a finitely generated module is itself
finitely generated (`TauCeti.IsProjectiveCover.finite`). The second is that a projective cover is
unique: any two projective covers of `M` differ by a linear equivalence commuting with the covering
maps (`TauCeti.IsProjectiveCover.exists_linearEquiv`). Uniqueness is what makes "the"
projective cover a well-defined object, and hence what makes the Cartan matrix `Cᵢⱼ = [Pᵢ : Sⱼ]` of
a finite-dimensional algebra well defined.

*Existence* of projective covers is a separate matter: over a semiperfect ring every *finitely
generated* module has one, while existence for arbitrary modules is a strictly stronger condition
on the ring, met for instance by a semiprimary ring — a finite-dimensional algebra among them.
Nothing here proves or assumes it; every statement below is conditional on a cover being given, and
`TauCeti/Algebra/Module/ProjectiveCover/Existence.lean` supplies covers over a semiprimary ring.

## Main definitions

* `TauCeti.IsProjectiveCover`: `f : P →ₗ[R] M` is surjective, `P` is projective, and `ker f` is
  superfluous.

## Main results

* `TauCeti.isProjectiveCover_id`: a projective module is its own projective cover.
* `TauCeti.IsProjectiveCover.comp_linearEquiv`: precomposing a projective cover with a linear
  equivalence gives a projective cover.
* `TauCeti.isProjectiveCover_iff_forall_surjective`: a surjection from a projective module that is
  an additive group is a projective cover exactly when it is an essential epimorphism.
* `TauCeti.IsProjectiveCover.exists_surjective`: every surjection onto `M` from a projective module
  factors through a projective cover by a surjection.
* `TauCeti.IsProjectiveCover.finite`: a projective cover of a finitely generated module is finitely
  generated.
* `TauCeti.IsProjectiveCover.bijective_of_comp_eq` and
  `TauCeti.IsProjectiveCover.exists_linearEquiv`: **uniqueness**, first as bijectivity of any
  comparison map between two covers and then as the existence of an isomorphism over `M`.
* `TauCeti.IsProjectiveCover.bijective_of_projective`: a projective cover of a projective module is
  an isomorphism.
* `TauCeti.IsProjectiveCover.nonempty_linearEquiv_ker`: uniqueness read on the kernels — the syzygy
  cut out by a projective cover of `M` is independent of the cover.
* `TauCeti.IsProjectiveCover.comp`: composing a projective cover with a surjection that itself
  has superfluous kernel again gives a projective cover.
* `TauCeti.IsProjectiveCover.of_comp` shows that the surjective first factor of a composite
  projective cover is a projective cover.
* `TauCeti.IsProjectiveCover.exists_isProjectiveCover_comp_subtype`: if `M` has a projective
  cover, every surjection onto `M` from a projective module restricts to a projective cover on a
  submodule of its source.
* `TauCeti.le_ker_of_ne_top_of_isSuperfluous_ker` places every proper submodule of the source in the
  superfluous kernel of a map to a simple module, including for projective covers
  (`TauCeti.IsProjectiveCover.le_ker_of_ne_top`).
* `TauCeti.IsProjectiveCover.exists_surjective_from_submodule_iff_exists_ne_zero` detects a simple
  subquotient by the existence of a nonzero map from its projective cover to the ambient module.
* `TauCeti.IsProjectiveCover.ker_le_jacobson`: the kernel of a projective cover lies in the radical
  of the covering module.
* `TauCeti.isProjectiveCover_mkQ_iff`: the concrete family of covers, `P ↠ P ⧸ N` is a projective
  cover of a projective `P` exactly when `N` is superfluous; over a coatomic submodule lattice
  `TauCeti.isProjectiveCover_mkQ_iff_le_jacobson` reads this off the radical, so that `R ↠ R ⧸ I`
  is a projective cover exactly when `I ≤ Ring.jacobson R`. For a nilpotent ideal `I`,
  `TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent` covers the top `P ⧸ I • P` by `P`.
* `TauCeti.IsProjectiveCover.exists_comp_eq`: every map from a covering module into a semisimple
  module factors through the cover, and `TauCeti.IsProjectiveCover.homEquivOfIsSemisimpleModule`:
  precomposition with a projective cover `f : P →ₗ[R] M` is an isomorphism
  `Hom_R(M, T) ≃ₗ[k] Hom_R(P, T)` for every semisimple `T`.

## References

Uniqueness, proved here, is what makes "the" projective cover of a module a well-defined object;
that a cover exists at all is a condition on the ring, established for a semiprimary ring — a
finite-dimensional algebra among them — in
`TauCeti/Algebra/Module/ProjectiveCover/Existence.lean`. The dual notion, an injective envelope,
is an essential monomorphism into an injective module; nothing here is used for it.

See I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
Algebras, Vol. 1*, Section I.5.
-/

public section

namespace TauCeti

universe u v w w'

section Semiring

variable {R : Type u} {M : Type v} {P : Type w}
  [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]

/-- A **projective cover** of `M`: a surjection from a projective module whose kernel is
superfluous. The superfluous kernel is the minimality of the cover: when `P` is an additive group
it says exactly that no proper submodule of `P` still surjects onto `M`, equivalently that every
map into `P` whose composite with `f` is onto is onto already
(`TauCeti.isProjectiveCover_iff_forall_surjective`). -/
structure IsProjectiveCover (f : P →ₗ[R] M) : Prop where
  /-- The covering module is projective. -/
  projective : Module.Projective R P
  /-- The covering map is onto. -/
  surjective : Function.Surjective f
  /-- Minimality: the kernel is superfluous, so the cover cannot be shrunk. -/
  isSuperfluous_ker : IsSuperfluous (LinearMap.ker f)

/-- A projective module is its own projective cover, along the identity. -/
theorem isProjectiveCover_id [Module.Projective R M] :
    IsProjectiveCover (LinearMap.id : M →ₗ[R] M) where
  projective := ‹_›
  surjective := Function.surjective_id
  isSuperfluous_ker := by
    rw [LinearMap.ker_id]
    exact isSuperfluous_bot

/-- Precomposing a projective cover with a linear equivalence gives a projective cover. -/
theorem IsProjectiveCover.comp_linearEquiv {Q : Type w'} [AddCommMonoid Q] [Module R Q]
    {f : P →ₗ[R] M} (hf : IsProjectiveCover f) (e : Q ≃ₗ[R] P) :
    IsProjectiveCover (f ∘ₗ e.toLinearMap) where
  projective := by
    have := hf.projective
    exact Module.Projective.of_equiv e.symm
  surjective := hf.surjective.comp e.surjective
  isSuperfluous_ker := by
    rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, isSuperfluous_map_equiv_iff]
    exact hf.isSuperfluous_ker

/-- The surjective first factor of a composite projective cover is a projective cover. -/
theorem IsProjectiveCover.of_comp {N : Type*} [AddCommMonoid N] [Module R N]
    {f : P →ₗ[R] M} {g : M →ₗ[R] N} (h : IsProjectiveCover (g ∘ₗ f))
    (hf : Function.Surjective f) : IsProjectiveCover f where
  projective := h.projective
  surjective := hf
  isSuperfluous_ker := h.isSuperfluous_ker.mono (LinearMap.ker_le_ker_comp f g)

end Semiring

section AddCommGroup

variable {R : Type u} {M : Type v} {P : Type w} {Q : Type w'}
  [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  [AddCommMonoid Q] [Module R Q]

/-- **Projective covers are the essential epimorphisms from a projective module.** A surjection
`f : P →ₗ[R] M` from a projective module is a projective cover exactly when every map into `P`
whose composite with `f` is onto is itself onto. -/
theorem isProjectiveCover_iff_forall_surjective [Module.Projective R P] {f : P →ₗ[R] M}
    (hf : Function.Surjective f) :
    IsProjectiveCover f ↔
      ∀ {P' : Type w} [AddCommMonoid P'] [Module R P'] (h : P' →ₗ[R] P),
        Function.Surjective (f ∘ₗ h) → Function.Surjective h := by
  rw [← isSuperfluous_ker_iff_forall_surjective hf]
  exact ⟨fun hcov => hcov.isSuperfluous_ker, fun hker => ⟨‹_›, hf, hker⟩⟩

/-- **A projective cover receives every projective presentation.** A surjection onto `M` from a
projective module factors through a projective cover of `M`, by a surjection. -/
theorem IsProjectiveCover.exists_surjective [Module.Projective R Q] {f : P →ₗ[R] M}
    (hf : IsProjectiveCover f) {g : Q →ₗ[R] M} (hg : Function.Surjective g) :
    ∃ h : Q →ₗ[R] P, f ∘ₗ h = g ∧ Function.Surjective h := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f g hf.surjective
  exact ⟨h, hh, hf.isSuperfluous_ker.surjective_of_surjective_comp (by rw [hh]; exact hg)⟩

/-- **A projective cover of a finitely generated module is finitely generated.** If `M` is finitely
generated, then so is the source of any projective cover of `M`. This holds over a semiring when
the covering and covered modules are additive groups; no finiteness hypothesis beyond
`Module.Finite R M` is needed. -/
theorem IsProjectiveCover.finite [Module.Finite R M] {f : P →ₗ[R] M}
    (hf : IsProjectiveCover f) : Module.Finite R P := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  obtain ⟨h, -, hsurj⟩ := hf.exists_surjective (Q := Fin n → R) hg
  exact Module.Finite.of_surjective h hsurj

/-- **Uniqueness of the projective cover, in comparison-map form.** A map between the sources of
two projective covers of `M` that commutes with the covering maps is automatically an
isomorphism. -/
theorem IsProjectiveCover.bijective_of_comp_eq {P' : Type*} [AddCommGroup P'] [Module R P']
    {f : P →ₗ[R] M} {f' : P' →ₗ[R] M} (hf : IsProjectiveCover f) (hf' : IsProjectiveCover f')
    {h : P →ₗ[R] P'} (hcomp : f' ∘ₗ h = f) : Function.Bijective h := by
  -- Surjectivity is minimality of the target cover.
  have hsurj : Function.Surjective h :=
    hf'.isSuperfluous_ker.surjective_of_surjective_comp (by rw [hcomp]; exact hf.surjective)
  refine ⟨?_, hsurj⟩
  -- For injectivity, split `h` using projectivity of the target.
  have hkerle : LinearMap.ker h ≤ LinearMap.ker f := hcomp ▸ LinearMap.ker_le_ker_comp h f'
  have hproj : Module.Projective R P' := hf'.projective
  obtain ⟨σ, hσ⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hsplit : Function.LeftInverse h σ := fun y => by simpa using LinearMap.congr_fun hσ y
  -- `ker h ≤ ker f` is superfluous, so the same minimality that gave surjectivity of `h` makes the
  -- splitting itself onto, and a splitting that is onto is a two-sided inverse.
  have hσsurj : Function.Surjective σ :=
    (hf.isSuperfluous_ker.mono hkerle).surjective_of_surjective_comp (f := h)
      (by rw [hσ]; exact Function.surjective_id)
  exact (hsplit.rightInverse_of_surjective hσsurj).injective

/-- **A projective cover of a projective module is an isomorphism.** -/
theorem IsProjectiveCover.bijective_of_projective [Module.Projective R M] {f : P →ₗ[R] M}
    (hf : IsProjectiveCover f) : Function.Bijective f :=
  hf.bijective_of_comp_eq isProjectiveCover_id (LinearMap.id_comp f)

/-- **Uniqueness of the projective cover.** Two projective covers of the same module are related by
a linear equivalence commuting with the covering maps; in particular the covering module of a
projective cover is well defined up to isomorphism. -/
theorem IsProjectiveCover.exists_linearEquiv {P' : Type*} [AddCommGroup P'] [Module R P']
    {f : P →ₗ[R] M} {f' : P' →ₗ[R] M} (hf : IsProjectiveCover f) (hf' : IsProjectiveCover f') :
    ∃ e : P ≃ₗ[R] P', f' ∘ₗ (e : P →ₗ[R] P') = f := by
  have hproj : Module.Projective R P := hf.projective
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f' f hf'.surjective
  refine ⟨LinearEquiv.ofBijective h (hf.bijective_of_comp_eq hf' hh), ?_⟩
  ext p
  simpa using LinearMap.congr_fun hh p

/-- **The kernel of a projective cover is well defined.** The equivalence of covering modules of
`TauCeti.IsProjectiveCover.exists_linearEquiv` carries the kernel of one cover onto the kernel of
the other, so the syzygy that a projective cover of `M` cuts out does not depend on the cover. -/
theorem IsProjectiveCover.nonempty_linearEquiv_ker {P' : Type*} [AddCommGroup P'] [Module R P']
    {f : P →ₗ[R] M} {f' : P' →ₗ[R] M} (hf : IsProjectiveCover f) (hf' : IsProjectiveCover f') :
    Nonempty (LinearMap.ker f ≃ₗ[R] LinearMap.ker f') := by
  obtain ⟨e, hcomp⟩ := hf.exists_linearEquiv hf'
  have hmap : (LinearMap.ker f).map (e : P →ₗ[R] P') = LinearMap.ker f' := by
    rw [← hcomp, LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective e.surjective]
  exact ⟨e.ofSubmodules (LinearMap.ker f) (LinearMap.ker f') hmap⟩

/-- Composing a projective cover with a surjection whose kernel is superfluous again gives a
projective cover. -/
theorem IsProjectiveCover.comp {N : Type*} [AddCommMonoid N] [Module R N] {f : P →ₗ[R] M}
    (hf : IsProjectiveCover f) {g : M →ₗ[R] N} (hg : Function.Surjective g)
    (hgker : IsSuperfluous (LinearMap.ker g)) : IsProjectiveCover (g ∘ₗ f) where
  projective := hf.projective
  surjective := hg.comp hf.surjective
  isSuperfluous_ker := by
    -- The composite kernel is the preimage of `ker g`, and preimages of superfluous submodules
    -- along a surjection with superfluous kernel are superfluous.
    rw [LinearMap.ker_comp]
    exact hgker.comap hf.surjective hf.isSuperfluous_ker

/-- **A projective cover sits inside every surjection from a projective module.** If `f : P → M`
is a projective cover and `g : Q' → M` a surjection from a projective module, then `g` restricted
to a submodule `Q₀` of `Q'` is a projective cover of `M`. This moves a cover into the universe of
`Q'`. -/
theorem IsProjectiveCover.exists_isProjectiveCover_comp_subtype {Q' : Type*} [AddCommGroup Q']
    [Module R Q'] [Module.Projective R Q'] {f : P →ₗ[R] M} (hf : IsProjectiveCover f)
    {g : Q' →ₗ[R] M} (hg : Function.Surjective g) :
    ∃ Q₀ : Submodule R Q', IsProjectiveCover (g ∘ₗ Q₀.subtype) := by
  obtain ⟨h, hh, hsurj⟩ := hf.exists_surjective hg
  have := hf.projective
  -- A section `s` of `h` embeds `P` into `Q'`, and `g ∘ s = f`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property h LinearMap.id hsurj
  have hinj : Function.Injective s :=
    Function.LeftInverse.injective fun x ↦ LinearMap.congr_fun hs x
  let e : P ≃ₗ[R] LinearMap.range s := LinearEquiv.ofInjective s hinj
  have hge : g ∘ₗ (LinearMap.range s).subtype = f ∘ₗ e.symm.toLinearMap := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : h (s x) = x := LinearMap.congr_fun hs x
    simp [e, ← hh, hx]
  refine ⟨LinearMap.range s, ?_⟩
  rw [hge]
  exact hf.comp_linearEquiv e.symm

end AddCommGroup

section Ring

variable {R : Type u} {M : Type v} {P : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

/-- Every proper submodule of the source of a map to a simple module lies in the kernel
if the kernel is superfluous. -/
theorem le_ker_of_ne_top_of_isSuperfluous_ker {S : Type*} [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] {p : P →ₗ[R] S} (hker : IsSuperfluous (LinearMap.ker p))
    {U : Submodule R P} (hU : U ≠ ⊤) : U ≤ LinearMap.ker p := by
  rcases IsSimpleOrder.eq_bot_or_eq_top (U.map p) with h | h
  · exact LinearMap.le_ker_iff_map.2 h
  · refine absurd (hker.eq_top_of_sup_eq_top ?_) hU
    rw [sup_comm, ← Submodule.comap_map_eq, h, Submodule.comap_top]

/-- Every proper submodule of the source of a projective cover of a simple module lies in the
kernel. -/
theorem IsProjectiveCover.le_ker_of_ne_top {S : Type*} [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] {p : P →ₗ[R] S} (hp : IsProjectiveCover p) {U : Submodule R P}
    (hU : U ≠ ⊤) : U ≤ LinearMap.ker p :=
  le_ker_of_ne_top_of_isSuperfluous_ker hp.isSuperfluous_ker hU

/-- Given a projective cover of a simple module `S`, a submodule of `X` surjects onto `S`
exactly when there is a nonzero map from the covering module to `X`. The equivalence holds for
arbitrary `X`, with no finite-length assumption. -/
theorem IsProjectiveCover.exists_surjective_from_submodule_iff_exists_ne_zero {S : Type*}
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] {p : P →ₗ[R] S}
    (hp : IsProjectiveCover p) (X : Type*) [AddCommGroup X] [Module R X] :
    (∃ (N : Submodule R X) (q : N →ₗ[R] S), Function.Surjective q) ↔
      ∃ f : P →ₗ[R] X, f ≠ 0 := by
  constructor
  · rintro ⟨N, q, hq⟩
    have := hp.projective
    have := IsSimpleModule.nontrivial R S
    obtain ⟨g, hg⟩ := Module.projective_lifting_property q p hq
    refine ⟨N.subtype ∘ₗ g, fun hz ↦ ?_⟩
    have hg' : g = 0 :=
      (LinearMap.cancel_left N.injective_subtype).mp (by simpa only [LinearMap.comp_zero] using hz)
    rw [hg', LinearMap.comp_zero] at hg
    exact LinearMap.ne_zero_of_surjective hp.surjective hg.symm
  · rintro ⟨f, hf⟩
    have hker : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker p := by
      rw [LinearMap.ker_rangeRestrict]
      exact hp.le_ker_of_ne_top (fun h ↦ hf (LinearMap.ker_eq_top.mp h))
    refine ⟨LinearMap.range f,
      f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict ⟨p, hker⟩, ?_⟩
    intro s
    obtain ⟨x, rfl⟩ := hp.surjective s
    exact ⟨f.rangeRestrict x, LinearMap.equivOfSurjective_apply f.surjective_rangeRestrict hker⟩

/-- The kernel of a projective cover lies in the radical of the covering module, being
superfluous. -/
theorem IsProjectiveCover.ker_le_jacobson {f : P →ₗ[R] M} (hf : IsProjectiveCover f) :
    LinearMap.ker f ≤ Module.jacobson R P :=
  hf.isSuperfluous_ker.le_jacobson

/-! ### Quotients

The quotient maps of a projective module are the source of concrete projective covers. Since `R` is
free, hence projective, `R ⧸ I` is covered by `R` exactly when the left ideal `I` is small in `R`,
that is contained in the Jacobson radical; over a local ring this covers the residue field by
`R`. -/

/-- **When the quotient map of a projective module is a projective cover.** The quotient map
`P →ₗ[R] P ⧸ N` of a projective module is a projective cover precisely when `N` is superfluous. -/
@[simp]
theorem isProjectiveCover_mkQ_iff [Module.Projective R P] {N : Submodule R P} :
    IsProjectiveCover N.mkQ ↔ IsSuperfluous N := by
  refine ⟨fun h => Submodule.ker_mkQ N ▸ h.isSuperfluous_ker, fun hN => ?_⟩
  exact
    { projective := ‹_›
      surjective := N.mkQ_surjective
      isSuperfluous_ker := by rwa [Submodule.ker_mkQ] }

/-- Over a module with coatomic submodule lattice the quotient map of a projective module is a
projective cover precisely when the submodule divided out lies in the radical. For the regular
module this says that `R →ₗ[R] R ⧸ I` is a projective cover precisely when `I ≤ Ring.jacobson R`. -/
theorem isProjectiveCover_mkQ_iff_le_jacobson [Module.Projective R P]
    [IsCoatomic (Submodule R P)] {N : Submodule R P} :
    IsProjectiveCover N.mkQ ↔ N ≤ Module.jacobson R P :=
  isProjectiveCover_mkQ_iff.trans isSuperfluous_iff_le_jacobson

/-- **The top of a projective module modulo a nilpotent ideal.** If `I` is nilpotent, the quotient
map `P →ₗ[R] P ⧸ I • P` of a projective module is a projective cover. Over a semiprimary ring this
covers the radical top `P ⧸ J • P` by `P`. -/
theorem isProjectiveCover_mkQ_smul_top_of_isNilpotent [Module.Projective R P] {I : Ideal R}
    (hI : IsNilpotent I) : IsProjectiveCover (I • (⊤ : Submodule R P)).mkQ :=
  isProjectiveCover_mkQ_iff.mpr (isSuperfluous_smul_top_of_isNilpotent hI)

/-! ### A projective cover is invisible to a semisimple target -/

section Semisimple

variable {T : Type*} [AddCommGroup T] [Module R T] [IsSemisimpleModule R T]

/-- Every map from the source of a projective cover into a semisimple module factors through the
cover: the kernel of the cover is superfluous, hence contained in the radical of the source, which
the map annihilates. -/
theorem IsProjectiveCover.exists_comp_eq {f : P →ₗ[R] M} (hf : IsProjectiveCover f)
    (φ : P →ₗ[R] T) : ∃ ψ : M →ₗ[R] T, ψ ∘ₗ f = φ := by
  have hle : LinearMap.ker f ≤ LinearMap.ker φ :=
    hf.ker_le_jacobson.trans (IsSemisimpleModule.jacobson_le_ker R R P T φ)
  refine ⟨f.liftOfSurjective hf.surjective ⟨φ, hle⟩, ?_⟩
  ext p
  simp

variable (k : Type*) [Semiring k] [Module k T] [SMulCommClass R k T]

/-- **A projective cover is invisible to a semisimple target.** Precomposition with a projective
cover `f : P →ₗ[R] M` is a `k`-linear isomorphism from `Hom_R(M, T)` to `Hom_R(P, T)` for every
semisimple `R`-module `T` with commuting `R`- and `k`-actions. In particular, `k` can be the
endomorphism ring `Module.End R T`, acting by postcomposition. The map is injective because `f` is
onto, and surjective by
`TauCeti.IsProjectiveCover.exists_comp_eq`.

Compare `LinearEquiv.homCongrRight`, which transports a hom space along an isomorphism of its
target: here the map on the source side is only a cover. The semisimplicity of `T` makes the
induced map on hom spaces invertible. -/
noncomputable def IsProjectiveCover.homEquivOfIsSemisimpleModule {f : P →ₗ[R] M}
    (hf : IsProjectiveCover f) : (M →ₗ[R] T) ≃ₗ[k] (P →ₗ[R] T) :=
  LinearEquiv.ofBijective (LinearMap.lcomp k T f)
    ⟨LinearMap.lcomp_injective_of_surjective f hf.surjective, fun φ => hf.exists_comp_eq φ⟩

variable {k}

@[simp]
theorem IsProjectiveCover.homEquivOfIsSemisimpleModule_apply {f : P →ₗ[R] M}
    (hf : IsProjectiveCover f) (ψ : M →ₗ[R] T) : hf.homEquivOfIsSemisimpleModule k ψ = ψ ∘ₗ f :=
  (rfl)

/-- The inverse of `TauCeti.IsProjectiveCover.homEquivOfIsSemisimpleModule` is the factorization
through the cover. -/
@[simp]
theorem IsProjectiveCover.homEquivOfIsSemisimpleModule_symm_comp {f : P →ₗ[R] M}
    (hf : IsProjectiveCover f) (φ : P →ₗ[R] T) :
    ((hf.homEquivOfIsSemisimpleModule k).symm φ) ∘ₗ f = φ := by
  simpa only [IsProjectiveCover.homEquivOfIsSemisimpleModule_apply] using
    (hf.homEquivOfIsSemisimpleModule k).apply_symm_apply φ

end Semisimple

end Ring

end TauCeti
