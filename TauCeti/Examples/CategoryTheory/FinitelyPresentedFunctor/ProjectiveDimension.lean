/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.WeakKernels
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension
public import TauCeti.CategoryTheory.Functor.LocalEnd
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Tests: a finitely presented functor of infinite projective dimension

Let `R` be a commutative Noetherian local ring and `ε ∈ R` nonzero with `ε² = 0` whose annihilator
is `εR`, such as `ε` in `B = k[ε]/(ε²)`. The category `proj R` of finitely generated projective
modules has weak kernels, so the finitely presented functors on it form an abelian category
`mod (proj R)`. In it, the cokernel of `(-, ε) : (-, R) ⟶ (-, R)` has infinite projective
dimension: `(-, R) ⟶ (-, R) ⟶ (-, R)` is exact, since a map `Q ⟶ R` from a projective module
killed by `ε` lands in `εR` and lifts along `ε`, and `End (-, R) = Rᵐᵒᵖ` is local
(`CategoryTheory.not_hasProjectiveDimensionLT_cokernel_of_exact`). Hence `proj R` has no kernels,
and the bound `pd ≤ 2` of `TauCeti.hasKernels_iff_forall_hasProjectiveDimensionLE_two` fails.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **The cokernel of `(-, ε)` has infinite projective dimension** in `mod (proj R)`, for `ε` with
`ε² = 0` whose annihilator is `εR` (so `ε ≠ 0`). -/
theorem not_hasProjectiveDimensionLT_cokernel_modYoneda_lsmul {ε : R} (hε : ε * ε = 0)
    (hann : ∀ b, ε * b = 0 → ∃ c, ε * c = b) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (cokernel (modYoneda.map (ObjectProperty.homMk
      (ModuleCat.ofHom (LinearMap.lsmul R R ε)) :
        FiniteProjectiveModules.of R R ⟶ FiniteProjectiveModules.of R R))) n := by
  set f : FiniteProjectiveModules.of R R ⟶ FiniteProjectiveModules.of R R :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.lsmul R R ε))
  have : IsLocalRing (End (modYoneda.obj (FiniteProjectiveModules.of R R))) :=
    (modYoneda.isLocalRing_end_obj_iff _).2 inferInstance
  -- `ε ≠ 0`, as the annihilator of `0` is `R ≠ 0`.
  have hε₀ : ε ≠ 0 := fun h ↦ by
    obtain ⟨c, hc⟩ := hann 1 (by rw [h, zero_mul])
    exact zero_ne_one (by rwa [h, zero_mul] at hc)
  have hff : f ≫ f = 0 := by ext; simp [f, hε]
  have hf : f ≠ 0 := fun h ↦ hε₀ (by simpa [f] using congr(($(h)).hom.hom 1))
  have hee : modYoneda.map f ≫ modYoneda.map f = 0 := by
    rw [← Functor.map_comp, hff, Functor.map_zero]
  refine not_hasProjectiveDimensionLT_cokernel_of_exact
    (fun _ hq ↦ IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hq)
    (fun h ↦ hf (modYoneda.map_injective (by rw [h, Functor.map_zero]))) hee ?_ n
  -- Exactness is tested on the underlying functors, objectwise.
  rw [← ShortComplex.exact_map_iff_of_faithful _
    (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).ι]
  refine ShortComplex.exact_of_forall_evaluation _ fun X ↦ (ShortComplex.ab_exact_iff _).2 ?_
  -- By definition of `preadditiveYoneda`, an element of `(-, R)` at `Q` is a morphism `Q ⟶ R`,
  -- and `(-, f)` sends it to its composite with `f`.
  intro (x : X.unop ⟶ FiniteProjectiveModules.of R R) (hx : x ≫ f = 0)
  -- `x` lands in the annihilator `εR` of `ε`, and lifts along `R ⟶ εR` as its source is
  -- projective.
  have : Module.Projective R X.unop.obj := (finiteProjectiveModules_iff.1 X.unop.property).2
  have hmem (q : X.unop.obj) : x.hom.hom q ∈ LinearMap.range (LinearMap.lsmul R R ε) := by
    obtain ⟨c, hc⟩ := hann _ (by simpa [f] using congr(($(hx)).hom.hom q))
    exact ⟨c, hc⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property
    (LinearMap.lsmul R R ε).rangeRestrict (x.hom.hom.codRestrict _ hmem)
    (LinearMap.surjective_rangeRestrict _)
  refine ⟨(ObjectProperty.homMk (ModuleCat.ofHom h) : X.unop ⟶ FiniteProjectiveModules.of R R),
    ?_⟩
  -- As above, the value of `(-, f)` at the lift `h` is the composite `h ≫ f`.
  change _ ≫ f = x
  ext q
  simpa [f] using congr(($(hh) q : R))

/-- **For `B = k[ε]/(ε²)`, the cokernel of `(-, ε) : (-, B) ⟶ (-, B)` has infinite projective
dimension** in `mod (proj B)`. -/
example (k : Type u) [Field k] (n : ℕ) :=
  not_hasProjectiveDimensionLT_cokernel_modYoneda_lsmul (R := DualNumber k)
    DualNumber.eps_mul_eps
    (fun b hb ↦ ⟨TrivSqZeroExt.inl b.snd, by
      have h0 : b.fst = 0 := by simpa using congr(TrivSqZeroExt.snd $hb)
      ext <;> simp [h0]⟩) n

end TauCeti
