/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Ideal.Colon
import TauCeti.Algebra.Module.Submodule.Saturation

/-!
# Submodules over a localization

This file proves the following facts about submodules and localized modules:

* `IsLocalizedModule.mk'_mem_iff`: a fraction `f x / s` lies in a submodule over the localization
  exactly when `f x` does.
* `Submodule.localized'_one`: the localization of the image of `A` in an algebra `B` is the image
  of the localized base ring `A'` in the localized algebra `B'`.
* `Submodule.map_mem_span_image_iff`: the image of an element `m` in the localization lies in the
  span of the image of a submodule exactly when a denominator multiple of `m` lies in the submodule.
* `Submodule.isTorsion'_quotient_iff_localized'_eq_top`: a submodule spans after localization
  exactly when its quotient is torsion for the denominators.
* `Submodule.isTorsion'_quotient_sup_iff`: the corresponding criterion for the sum of two
  submodules, as used for the integral old/new index in level change.
* `Submodule.isTorsion'_quotient_comap_sup_comap_iff`,
  `Submodule.isTorsion_quotient_comap_sup_comap_iff`: for the preimages of two submodules of the
  localized module, the quotient is torsion exactly when those two submodules span. Over a domain
  this is the finite torsion of the quotient of a lattice by the sum of its intersections with two
  complementary subspaces.
* `LinearMap.localizedMap_injective_iff_subsingleton_localized_ker`: a localized linear map is
  injective exactly when the localization of its kernel vanishes, the companion of Mathlib's
  `LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker`.
* `Submodule.FG.exists_smul_mem_of_le_span`: clearing denominators uniformly. When `F` is the
  localization of `R` at `S`, every finitely generated `R`-submodule of the `F`-span of an
  `R`-submodule `M` is carried into `M` by a single element of `S`. This is the uniform version of
  Mathlib's `multiple_mem_span_of_mem_localization_span`. In particular, a single element of `S`
  carries a finitely generated `R`-submodule into the `R`-span of any `F`-basis
  (`Submodule.FG.exists_smul_mem_span_range_basis`).
* `Submodule.span_eq_top_iff_forall_exists_smul_mem`: over the localization of `R` at `S`, an
  `R`-submodule spans exactly when every vector has a multiple by an element of `S` in it.
* `Submodule.span_comap_eq_top_of_isLocalization`: the preimage of a spanning submodule along a
  linear map over the localization also spans.
* `Submodule.span_inf_restrictScalars_of_isLocalization`: over a localization `F` of `R`, taking
  `F`-spans of `R`-submodules commutes with intersecting with an `F`-submodule.
* `Submodule.localized'_comap_of_commutes`: localization commutes with preimages in a
  commuting square of linear maps. The case of a submodule inclusion is
  `Submodule.localized'_comap_subtype`.
* `Submodule.localized'_map_of_commutes`: localization commutes with images in a commuting square
  of linear maps.
* `Submodule.localized'_fg_iff`: the localization of a submodule `N` is finitely generated exactly
  when it is the localization of a finitely generated submodule of `N`.
* `IsLocalizedModule.finite_iff_exists_fg_isTorsion'_quotient`: a localization of `M` at `S` is
  finite over the localized ring exactly when `M` has a finitely generated submodule whose
  quotient is torsion for the denominators.
* `Submodule.isLocalizedModule_subtype_of_span_eq_top`: when `F` is the localization of `R` at
  `S`, the inclusion of an `R`-submodule spanning an `F`-module is a localization at `S`.
* `Submodule.isBaseChange_subtype_of_span_eq_top`: the same inclusion exhibits the ambient
  module as the scalar extension of the submodule to `F`.
-/

public section

open scoped nonZeroDivisors

/-- Localization carries a containment of kernels to the corresponding localized maps. -/
theorem LinearMap.ker_localizedMap_le_ker_localizedMap {R M M' N N' P P' : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P']
    (l : M →ₗ[R] M') (T : Submonoid R) [IsLocalizedModule T l]
    (u : N →ₗ[R] N') [IsLocalizedModule T u]
    (v : P →ₗ[R] P') [IsLocalizedModule T v]
    {f : M →ₗ[R] N} {g : M →ₗ[R] P} (h : LinearMap.ker f ≤ LinearMap.ker g) :
    LinearMap.ker (IsLocalizedModule.map T l u f) ≤
      LinearMap.ker (IsLocalizedModule.map T l v g) := by
  rw [LinearMap.ker_localizedMap_eq_localized₀_ker, LinearMap.ker_localizedMap_eq_localized₀_ker]
  simpa only [Submodule.IsLocalizedModule.localized₀FrameHom_apply] using
    OrderHomClass.monotone (Submodule.localized₀FrameHom T l) h

/-- Let `A` be the localization of `R` at `S`, and `f : M → M'` a localization map at `S` into an
`A`-module. Then `f x / s` lies in an `A`-submodule `L` of `M'` exactly when `f x` does. -/
@[simp]
theorem IsLocalizedModule.mk'_mem_iff {R : Type*} [CommSemiring R] {S : Submonoid R}
    {A : Type*} [CommSemiring A] [Algebra R A] [IsLocalization S A]
    {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M'] [Module A M']
    [IsScalarTower R A M'] (f : M →ₗ[R] M') [IsLocalizedModule S f] {L : Submodule A M'}
    {x : M} {s : S} : IsLocalizedModule.mk' f x s ∈ L ↔ f x ∈ L := by
  rw [← IsLocalization.smul_mem_iff (s := s), IsLocalizedModule.mk'_cancel']

namespace Submodule

variable {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B] (S : Submonoid A)
  (A' B' : Type*) [CommSemiring A'] [CommSemiring B'] [Algebra A A'] [IsLocalization S A']
  [Algebra B B'] [IsLocalization (Algebra.algebraMapSubmonoid B S) B'] [Algebra A' B']
  [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']

/-- The localization of the image `(1 : Submodule A B)` of `A` in `B` is the image of `A'` in
`B'`, where `A'` and `B'` are the localizations of `A` at `S` and of `B` at the image of `S`. -/
@[simp]
theorem localized'_one :
    (1 : Submodule A B).localized' A' S (IsScalarTower.toAlgHom A B B').toLinearMap =
      (1 : Submodule A' B') := by
  rw [localized'_eq_span]
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := mem_one.mp hb
    rw [AlgHom.toLinearMap_apply, AlgHom.commutes, IsScalarTower.algebraMap_apply A A' B']
    exact mem_one.mpr ⟨_, rfl⟩
  · rw [one_eq_span, span_le, Set.singleton_subset_iff]
    exact subset_span ⟨1, mem_one.mpr ⟨1, map_one _⟩, by simp⟩

section ClearDenominators

variable {R F E : Type*} [CommSemiring R] [CommSemiring F] [AddCommMonoid E] [Algebra R F]
  (S : Submonoid R) [IsLocalization S F] [Module F E] [Module R E] [IsScalarTower R F E]
  {M : Submodule R E}

/-- **Clearing denominators uniformly.** If `F` is the localization of `R` at `S`, a finitely
generated `R`-submodule `N` contained in the `F`-span of an `R`-submodule `M` is carried into `M` by
multiplication by a single element of `S`. -/
theorem FG.exists_smul_mem_of_le_span {N : Submodule R E} (hN : N.FG)
    (hle : (N : Set E) ⊆ span F (M : Set E)) : ∃ r ∈ S, ∀ v ∈ N, r • v ∈ M := by
  refine hN.exists_smul_mem_of_le_saturation fun x hx ↦ ?_
  obtain ⟨⟨r, hr⟩, hrx⟩ := multiple_mem_span_of_mem_localization_span S F (M : Set E) x (hle hx)
  rw [Submonoid.mk_smul, span_eq] at hrx
  exact mem_saturation_iff.2 ⟨r, hr, hrx⟩

/-- Over the localization `F` of `R` at `S`, an `R`-submodule `M` spans the ambient `F`-module
exactly when every vector has a multiple by an element of `S` in `M`. -/
theorem span_eq_top_iff_forall_exists_smul_mem :
    span F (M : Set E) = ⊤ ↔ ∀ x, ∃ r ∈ S, r • x ∈ M := by
  refine ⟨fun h x ↦ ?_, fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  · obtain ⟨r, hr, hx⟩ := (fg_span_singleton (R := R) x).exists_smul_mem_of_le_span (F := F) S
      (M := M) (by simp [h])
    exact ⟨r, hr, hx x (mem_span_singleton_self x)⟩
  · obtain ⟨r, hr, hx⟩ := h x
    exact (IsLocalization.smul_mem_iff (s := (⟨r, hr⟩ : S))).mp (subset_span hx)

/-- Over a localization `F` of `R`, the preimage along an `F`-linear map of an `R`-submodule
spanning its ambient `F`-module also spans. -/
theorem span_comap_eq_top_of_isLocalization {D : Type*} [AddCommMonoid D]
    [Module F D] [Module R D] [IsScalarTower R F D]
    (S : Submonoid R) [IsLocalization S F] (f : D →ₗ[F] E) (hM : span F (M : Set E) = ⊤) :
    span F (M.comap (f.restrictScalars R) : Set D) = ⊤ := by
  refine (span_eq_top_iff_forall_exists_smul_mem S).mpr fun x ↦ ?_
  obtain ⟨r, hr, hx⟩ := (span_eq_top_iff_forall_exists_smul_mem S).mp hM (f x)
  exact ⟨r, hr, by simpa only [mem_comap, LinearMap.restrictScalars_apply,
    LinearMap.map_smul_of_tower] using hx⟩

/-- **Clearing denominators against a basis.** If `F` is the localization of `R` at `S` and `b` is
an `F`-basis of `E`, a single element of `S` carries a finitely generated `R`-submodule `N` into the
`R`-span of `b`. -/
theorem FG.exists_smul_mem_span_range_basis {ι : Type*} {N : Submodule R E} (hN : N.FG)
    (b : Module.Basis ι F E) : ∃ r ∈ S, ∀ v ∈ N, r • v ∈ span R (Set.range b) := by
  refine hN.exists_smul_mem_of_le_span (F := F) S fun x _ => ?_
  rw [span_span_of_tower, b.span_eq]
  exact mem_top

variable (M) in
/-- **Spans and intersections with a submodule.** If `F` is the localization of `R` at `S`, the
`F`-span of the intersection of an `R`-submodule `M` with an `F`-submodule `P` is the intersection
of the `F`-span of `M` with `P`. -/
theorem span_inf_restrictScalars_of_isLocalization (S : Submonoid R) [IsLocalization S F]
    (P : Submodule F E) :
    span F ((M ⊓ P.restrictScalars R : Submodule R E) : Set E) = span F (M : Set E) ⊓ P := by
  have := isLocalizedModule_id S E F
  have h (N : Submodule R E) : span F (N : Set E) = N.localized' F S LinearMap.id := by
    simp [localized'_eq_span]
  rw [h, localized'_inf, ← h, ← h, coe_restrictScalars, span_eq]

variable (M) in
/-- If `F` is the localization of `R` at `S`, the inclusion of an `R`-submodule spanning the
ambient `F`-module, such as a full lattice, is a localization of `R`-modules at `S`. -/
theorem isLocalizedModule_subtype_of_span_eq_top (hM : span F (M : Set E) = ⊤) :
    IsLocalizedModule S M.subtype := by
  have := isLocalizedModule_id S E F
  let e := (LinearEquiv.ofTop (M.localized' F S LinearMap.id)
    (by simpa [localized'_eq_span] using hM)).restrictScalars R
  have h : e.toLinearMap ∘ₗ M.toLocalized' F S LinearMap.id = M.subtype := by ext; simp [e]
  exact h ▸ IsLocalizedModule.of_linearEquiv S _ e

variable (M) in
/-- Over a localization `F` of `R`, a spanning submodule exhibits the ambient module
as its scalar extension to `F`. -/
theorem isBaseChange_subtype_of_span_eq_top (S : Submonoid R) [IsLocalization S F]
    (hM : span F (M : Set E) = ⊤) :
    IsBaseChange F M.subtype :=
  have := M.isLocalizedModule_subtype_of_span_eq_top S hM
  IsLocalizedModule.isBaseChange S F M.subtype

end ClearDenominators

end Submodule

section QuotientTorsion

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

/-- The quotient by a submodule is killed elementwise by denominators if and only if the
submodule spans the localized module. -/
theorem Submodule.isTorsion'_quotient_iff_localized'_eq_top (P : Submodule R M) (S : Submonoid R)
    [IsLocalization S A] (f : M →ₗ[R] N) [IsLocalizedModule S f] :
    Module.IsTorsion' (M ⧸ P) S ↔ P.localized' A S f = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff,
    IsLocalizedModule.subsingleton_iff S (P.toLocalizedQuotient' A S f)]
  simp [Module.IsTorsion']

/-- The quotient by the sum of two submodules is torsion for the denominators exactly when
the localized submodules span. For a finite module over a domain, taking the nonzero elements as
denominators gives a finitely generated torsion quotient whenever the localizations are
complementary. -/
theorem Submodule.isTorsion'_quotient_sup_iff (P Q : Submodule R M) (S : Submonoid R)
    [IsLocalization S A] (f : M →ₗ[R] N) [IsLocalizedModule S f] :
    Module.IsTorsion' (M ⧸ (P ⊔ Q)) S ↔ P.localized' A S f ⊔ Q.localized' A S f = ⊤ := by
  rw [(P ⊔ Q).isTorsion'_quotient_iff_localized'_eq_top (A := A) S f,
    (Submodule.localized'gi A S f).gc.l_sup]

/-- **Gluing quotients of saturated submodules.** Let `f : M → N` be a localization at `S`. For
`A`-submodules `P` and `Q` of `N`, the quotient of `M` by the sum of the preimages `f⁻¹(P)` and
`f⁻¹(Q)` is `S`-torsion exactly when `P ⊔ Q = ⊤`.

When `M` is a lattice in `N`, these preimages are the saturated intersections `M ∩ P` and `M ∩ Q`,
and the quotient measures the failure of `M` to split along a decomposition `N = P ⊕ Q`
(Ribet, *Report on mod ℓ representations of Gal(Qbar/Q)*, §5). See
`Submodule.isTorsion_quotient_comap_sup_comap_iff` for the nonzerodivisors of `R`. -/
theorem Submodule.isTorsion'_quotient_comap_sup_comap_iff (P Q : Submodule A N) (S : Submonoid R)
    [IsLocalization S A] (f : M →ₗ[R] N) [IsLocalizedModule S f] :
    Module.IsTorsion' (M ⧸ ((P.restrictScalars R).comap f ⊔ (Q.restrictScalars R).comap f)) S ↔
      P ⊔ Q = ⊤ := by
  rw [isTorsion'_quotient_sup_iff (A := A) _ _ S f, (localized'gi A S f).l_u_eq,
    (localized'gi A S f).l_u_eq]

/-- **The gluing quotient of saturated submodules is torsion.** Let `f : M → N` be a localization at
the nonzerodivisors of `R`, such as the inclusion of a finite free module over a domain into its
extension to the fraction field. For `A`-submodules `P` and `Q` of `N`, the quotient of `M` by the
sum of the preimages `f⁻¹(P)` and `f⁻¹(Q)` is a torsion `R`-module exactly when `P ⊔ Q = ⊤`, in
particular when `P` and `Q` are complementary. By `Module.Finite.quotient` it is finitely
generated when `M` is. -/
theorem Submodule.isTorsion_quotient_comap_sup_comap_iff (P Q : Submodule A N)
    [IsLocalization R⁰ A] (f : M →ₗ[R] N) [IsLocalizedModule R⁰ f] :
    Module.IsTorsion R (M ⧸ ((P.restrictScalars R).comap f ⊔ (Q.restrictScalars R).comap f)) ↔
      P ⊔ Q = ⊤ :=
  isTorsion'_quotient_comap_sup_comap_iff P Q R⁰ f

end QuotientTorsion

/-- A localized linear map is injective iff the localization of its kernel vanishes. This is the
kernel counterpart of `LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker`. -/
theorem LinearMap.localizedMap_injective_iff_subsingleton_localized_ker {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (S : Submonoid R)
    (φ : M →ₗ[R] N) :
    Function.Injective (LocalizedModule.map S φ) ↔
      Subsingleton (LocalizedModule S (LinearMap.ker φ)) := by
  have := LinearMap.toKerLocalized_isLocalizedModule (Localization S) S
    (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S N) φ
  rw [(IsLocalizedModule.iso S (LinearMap.toKerIsLocalized S (LocalizedModule.mkLinearMap S M)
      (LocalizedModule.mkLinearMap S N) φ)).subsingleton_congr, Submodule.subsingleton_iff_eq_bot,
    LinearMap.ker_eq_bot, IsLocalizedModule.map_injective_iff_localizedModuleMap_injective]

namespace Submodule

variable {R M M' : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

/-- A localized fraction lies in the localization of a submodule exactly when a multiple of
its numerator by an element of the denominator monoid lies in the original submodule. -/
theorem mk'_mem_localized₀_iff (N : Submodule R M) (p : Submonoid R)
    (f : M →ₗ[R] M') [IsLocalizedModule p f] (m : M) (s : p) :
    IsLocalizedModule.mk' f m s ∈ N.localized₀ p f ↔ ∃ t : p, (t : R) • m ∈ N := by
  constructor
  · rintro ⟨n, hn, t, h⟩
    obtain ⟨c, hc⟩ := (IsLocalizedModule.mk'_eq_mk'_iff f n m t s).mp h
    simp only [Submonoid.smul_def] at hc
    refine ⟨c * t, ?_⟩
    have hN := N.smul_mem (c : R) (N.smul_mem (s : R) hn)
    rw [← hc] at hN
    simpa only [Submonoid.coe_mul, mul_smul] using hN
  · rintro ⟨t, ht⟩
    exact ⟨(t : R) • m, ht, t * s, IsLocalizedModule.mk'_cancel_left f m t s⟩

variable (S : Type*) [CommSemiring S] [Algebra R S] [Module S M']
  [IsScalarTower R S M']

/-- A localized fraction belongs to a localized submodule exactly when a denominator multiple
of its numerator belongs to the original submodule. -/
theorem mk'_mem_localized'_iff (N : Submodule R M) (p : Submonoid R)
    [IsLocalization p S] (f : M →ₗ[R] M') [IsLocalizedModule p f] (m : M) (s : p) :
    IsLocalizedModule.mk' f m s ∈ N.localized' S p f ↔ ∃ t : p, (t : R) • m ∈ N :=
  mk'_mem_localized₀_iff N p f m s

/-- The image of a numerator belongs to a localized submodule exactly when a denominator
multiple belongs to the original submodule. -/
@[simp]
theorem map_mem_localized'_iff (N : Submodule R M) (p : Submonoid R)
    [IsLocalization p S] (f : M →ₗ[R] M') [IsLocalizedModule p f] (m : M) :
    f m ∈ N.localized' S p f ↔ ∃ t : p, (t : R) • m ∈ N := by
  rw [← IsLocalizedModule.mk'_one p f m, mk'_mem_localized'_iff S]

/-- **Clearing denominators in a span.** The image of `m` in the localization `M'` is an `S`-linear
combination of images of elements of `N` if and only if an element of `p` multiplies `m` into
`N`. -/
theorem map_mem_span_image_iff (N : Submodule R M) (p : Submonoid R)
    [IsLocalization p S] (f : M →ₗ[R] M') [IsLocalizedModule p f] {m : M} :
    f m ∈ span S (f '' N) ↔ ∃ t : p, (t : R) • m ∈ N := by
  rw [← localized'_eq_span S p f, map_mem_localized'_iff]

section Comap

variable {R : Type*} (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  {M M' N N' : Type*} [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N]
  [AddCommMonoid N'] [Module R M] [Module R M'] [Module R N] [Module R N']
  [Module A M'] [Module A N'] [IsScalarTower R A M'] [IsScalarTower R A N']
  (S : Submonoid R) [IsLocalization S A]
  (f : M →ₗ[R] M') [IsLocalizedModule S f] (g : N →ₗ[R] N') [IsLocalizedModule S g]

/-- Pulling a submodule back along a linear map commutes with localization, for any
commuting square whose vertical arrows are localization maps. -/
theorem localized'_comap_of_commutes (u : M →ₗ[R] N) (v : M' →ₗ[A] N')
    (h : ∀ x, v (f x) = g (u x)) (Q : Submodule R N) :
    (Q.comap u).localized' A S f = (Q.localized' A S g).comap v := by
  ext x
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f x
  rw [Function.uncurry_apply_pair, IsLocalizedModule.mk'_mem_iff,
    IsLocalizedModule.mk'_mem_iff, mem_comap, h, map_mem_localized'_iff, map_mem_localized'_iff]
  simp only [mem_comap, map_smul]

/-- The image of a submodule under a linear map commutes with localization, for any
commuting square whose vertical arrows are localization maps. -/
theorem localized'_map_of_commutes (u : M →ₗ[R] N) (v : M' →ₗ[A] N')
    (h : ∀ x, v (f x) = g (u x)) (P : Submodule R M) :
    (P.map u).localized' A S g = (P.localized' A S f).map v := by
  simp only [localized'_eq_span, map_span, map_coe, Set.image_image, h]

/-- Localizing the intersection inside `P` gives the intersection of the localized
submodules inside the localization of `P`. -/
theorem localized'_comap_subtype (P Q : Submodule R M) :
    (Q.comap P.subtype).localized' A S (P.toLocalized' A S f) =
      (Q.localized' A S f).comap (P.localized' A S f).subtype :=
  localized'_comap_of_commutes A S _ f _ _ (fun _ ↦ rfl) Q

end Comap

/-- Localization commutes with the colon ideal of a submodule by a single element. -/
theorem map_colon_singleton_localized' (N : Submodule R M) (p : Submonoid R)
    [IsLocalization p S] (f : M →ₗ[R] M') [IsLocalizedModule p f] (m : M) :
    (N.colon {m}).map (algebraMap R S) = (N.localized' S p f).colon {f m} := by
  ext x
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p x
  rw [IsLocalization.mk'_mem_map_algebraMap_iff p S,
    Submodule.mem_colon_singleton, ← IsLocalizedModule.mk'_one p f m,
    IsLocalizedModule.mk'_smul_mk' S, mul_one, mk'_mem_localized'_iff S]
  simp only [Submodule.mem_colon_singleton, mul_smul, Subtype.exists,
    exists_prop]

/-- Localization commutes with the colon ideal of a submodule by a finitely generated submodule.
No finite-generation assumption on the numerator submodule is needed. -/
theorem map_colon_localized' (N P : Submodule R M) (hP : P.FG) (p : Submonoid R)
    [IsLocalization p S] (f : M →ₗ[R] M') [IsLocalizedModule p f] :
    (N.colon (P : Set M)).map (algebraMap R S) =
      (N.localized' S p f).colon (P.localized' S p f : Set M') := by
  classical
  obtain ⟨t, rfl⟩ := hP
  rw [Submodule.colon_span, Submodule.localized'_span, Submodule.colon_span]
  induction t using Finset.induction_on with
  | empty => simp [Ideal.map_top]
  | @insert m t _ ih =>
    simp only [Finset.coe_insert, Set.insert_eq, Set.image_union, Set.image_singleton,
      Submodule.colon_union, IsLocalization.map_inf p S, ih]
    rw [map_colon_singleton_localized' S N p f m]

end Submodule

namespace Submodule

variable {R M M' : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  (S : Type*) [CommSemiring S] [Algebra R S] [Module S M'] [IsScalarTower R S M']

/-- The localization of a submodule `N` is finitely generated exactly when it is the localization
of a finitely generated submodule of `N`. Together with `Submodule.map_mem_localized'_iff`, the
forward direction finds a finitely generated `N₀ ≤ N` such that every element of `N` has a
denominator multiple in `N₀`. -/
theorem localized'_fg_iff (N : Submodule R M) (p : Submonoid R) [IsLocalization p S]
    (f : M →ₗ[R] M') [IsLocalizedModule p f] :
    (N.localized' S p f).FG ↔
      ∃ N₀ ≤ N, N₀.FG ∧ N₀.localized' S p f = N.localized' S p f := by
  classical
  constructor
  · rintro ⟨G, hG⟩
    -- Write each generator of the localization as a fraction with numerator in `N`.
    have key (g : M') (hg : g ∈ G) : ∃ m ∈ N, ∃ t : p, IsLocalizedModule.mk' f m t = g :=
      (mem_localized' S p f N g).mp (hG ▸ subset_span hg)
    choose! m hm t ht using key
    refine ⟨span R (m '' G), span_le.mpr (Set.image_subset_iff.mpr hm),
      fg_span ((G.finite_toSet).image m), le_antisymm ((localized'gi S p f).gc.monotone_l
        (span_le.mpr (Set.image_subset_iff.mpr hm))) ?_⟩
    rw [← hG, span_le]
    intro g hg
    rw [SetLike.mem_coe, ← ht g hg, mk'_mem_localized'_iff]
    exact ⟨1, by simpa using subset_span (Set.mem_image_of_mem m hg)⟩
  · rintro ⟨N₀, -, hN₀, hN₀eq⟩
    exact hN₀eq ▸ localized'_fg S p f hN₀

end Submodule

section QuotientTorsionFinite

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

/-- Let `f : M → N` be a localization at `S`, with `A` the localization of `R` at `S`. Then `N`
is finite over `A` exactly when `M` has a finitely generated submodule `P` such that the
quotient `M ⧸ P` is `S`-torsion. -/
theorem IsLocalizedModule.finite_iff_exists_fg_isTorsion'_quotient (S : Submonoid R)
    [IsLocalization S A] (f : M →ₗ[R] N) [IsLocalizedModule S f] :
    Module.Finite A N ↔ ∃ P : Submodule R M, P.FG ∧ Module.IsTorsion' (M ⧸ P) S := by
  rw [Module.finite_def, ← Submodule.localized'_top A S f, Submodule.localized'_fg_iff]
  simp only [le_top, true_and, Submodule.localized'_top,
    Submodule.isTorsion'_quotient_iff_localized'_eq_top (A := A) _ S f]

end QuotientTorsionFinite
