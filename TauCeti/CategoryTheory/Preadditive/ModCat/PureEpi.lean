/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.CardinalPure
public import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree
public import TauCeti.CategoryTheory.Projective.Cover

import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
import TauCeti.CategoryTheory.Preadditive.ModCat.Projective

/-!
# Pure epimorphisms of modules over a preadditive category

A morphism `p : L ⟶ M` of modules over a preadditive category is a *pure epimorphism*
(`TauCeti.ModCat.IsPureEpi`) if every morphism from a finitely presented module to `M` lifts
along `p`. Since representables are finitely presented and separate morphisms, a pure
epimorphism is an epimorphism. This is Stenström's notion of a pure short exact sequence: every
finitely presented module is projective relative to it.

In a short exact sequence `0 ⟶ K ⟶ L ⟶ M ⟶ 0`, the epimorphism `L ⟶ M` is pure exactly when
the monomorphism `K ⟶ L` is `ℵ₀`-pure in the sense of Mathlib's `CategoryTheory.IsCardinalPure`
(`TauCeti.ModCat.isPureEpi_iff_isCardinalPure`). One direction lifts maps from finite free
presentations and needs no smallness. The other uses finite presentability of the cokernel of a
map between finitely presentable modules, which requires an essentially small source category to
identify finitely presentable modules with finitely presented ones.

Finally, a pure epimorphism from a projective module which is an essential epimorphism is an
isomorphism (`TauCeti.ModCat.IsPureEpi.isIso_of_isEssentialEpi`). This is the morphism form of
the vanishing of pure superfluous subobjects of projective modules.

## Main definitions

* `TauCeti.ModCat.IsPureEpi p`: every map from a finitely presented module lifts along `p`.

## Main results

* `TauCeti.ModCat.IsPureEpi.epi`: pure epimorphisms are epimorphisms.
* `TauCeti.ModCat.isPureEpi_iff_isCardinalPure`: in a short exact sequence, the epimorphism is
  pure iff the monomorphism is `ℵ₀`-pure.
* `TauCeti.ModCat.IsPureEpi.isIso_of_isEssentialEpi`: a pure projective cover is an isomorphism.

## References

* B. Stenström, *Purity in functor categories*, J. Algebra 8 (1968), 352–361, §2, Definition
  of pure sequences, p. 353.
* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach (1991), 36.3 and
  36.4 (1), p. 306, for pure superfluous submodules of projective modules.
-/

public section

universe v u

open CategoryTheory Limits Preadditive

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism `p : L ⟶ M` of modules is a *pure epimorphism* if every morphism from a finitely
presented module to `M` lifts along `p`. It is an epimorphism by `TauCeti.ModCat.IsPureEpi.epi`.
-/
class IsPureEpi {L M : ModCat.{v} C} (p : L ⟶ M) : Prop where
  /-- Every morphism from a finitely presented module lifts along a pure epimorphism. -/
  exists_lift {P : ModCat.{v} C} (hP : IsFinitelyPresentedFunctor P.obj) (φ : P ⟶ M) :
    ∃ ψ : P ⟶ L, ψ ≫ p = φ

variable {L M N : ModCat.{v} C}

/-- A pure epimorphism is an epimorphism, since representables are finitely presented and
separate morphisms. -/
instance (priority := 100) IsPureEpi.epi (p : L ⟶ M) [IsPureEpi p] : Epi p := by
  refine epi_of_cancel_zero _ fun {Z} g hg ↦ isSeparating_yoneda _ _ ?_
  rintro _ ⟨Y⟩ x
  obtain ⟨ψ, rfl⟩ := IsPureEpi.exists_lift (p := p)
    (isFinitelyPresentedFunctor_of_isFiniteFree (isFiniteFree_yoneda_obj Y)) x
  simp only [Category.assoc, hg, comp_zero]

instance (p : L ⟶ M) [IsSplitEpi p] : IsPureEpi p where
  exists_lift _ φ := ⟨φ ≫ section_ p, by simp⟩

instance (f : L ⟶ M) (g : M ⟶ N) [IsPureEpi f] [IsPureEpi g] : IsPureEpi (f ≫ g) where
  exists_lift hP φ := by
    obtain ⟨ψ, rfl⟩ := IsPureEpi.exists_lift (p := g) hP φ
    obtain ⟨χ, rfl⟩ := IsPureEpi.exists_lift (p := f) hP ψ
    exact ⟨χ, by simp⟩

/-- If a composite is a pure epimorphism, so is its second factor. -/
theorem IsPureEpi.of_comp (f : L ⟶ M) (g : M ⟶ N) [IsPureEpi (f ≫ g)] : IsPureEpi g where
  exists_lift hP φ := by
    obtain ⟨ψ, hψ⟩ := IsPureEpi.exists_lift (p := f ≫ g) hP φ
    exact ⟨ψ ≫ f, by simpa using hψ⟩

section CardinalPure

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {S : ShortComplex (ModCat.{v} C)}

/-- In a short exact sequence of modules, if the monomorphism is `ℵ₀`-pure then the epimorphism
is a pure epimorphism. -/
theorem isPureEpi_of_isCardinalPure (hS : S.ShortExact)
    [IsCardinalPure Cardinal.aleph0.{v} S.f] : IsPureEpi S.g where
  exists_lift {P} hP φ := by
    have := hS.mono_f
    have := hS.epi_g
    obtain ⟨U, V, hU, hV, d, π, hπ, ⟨hc⟩⟩ :=
      isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.mp hP
    have := projective_of_isFiniteFree hV
    have := isFinitelyPresentable_of_isFiniteFree hU
    have := isFinitelyPresentable_of_isFiniteFree hV
    -- Lift the generators of `P` to `L`; the relations then land in `K`.
    let r : V ⟶ S.X₂ := Projective.factorThru (π ≫ φ) S.g
    have hr : r ≫ S.g = π ≫ φ := Projective.factorThru_comp _ _
    let l : U ⟶ S.X₁ := hS.exact.lift (d ≫ r) (by simp only [Category.assoc, hr,
      reassoc_of% hπ, zero_comp])
    have hl : l ≫ S.f = d ≫ r := hS.exact.lift_f _ _
    -- Purity of `K ⟶ L` corrects the lift so that it kills the relations.
    obtain ⟨ρ, hρ⟩ := IsCardinalPure.exists_of_commSq Cardinal.aleph0.{v}
      (CommSq.mk hl.symm : CommSq d l r S.f)
    obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' hc (r - ρ ≫ S.f) (by
      rw [comp_sub, reassoc_of% hρ, hl, sub_self])
    have hψ' : π ≫ ψ = r - ρ ≫ S.f := by simpa only [CokernelCofork.π_ofπ] using hψ
    have : Epi π := Cofork.IsColimit.epi hc
    refine ⟨ψ, (cancel_epi π).mp ?_⟩
    rw [reassoc_of% hψ', sub_comp, Category.assoc, S.zero, comp_zero, sub_zero, hr]

/-- Over an essentially small preadditive category, in a short exact sequence of modules, if the
epimorphism is a pure epimorphism then the monomorphism is `ℵ₀`-pure. -/
theorem isCardinalPure_of_isPureEpi [EssentiallySmall.{v} C] (hS : S.ShortExact)
    [IsPureEpi S.g] : IsCardinalPure Cardinal.aleph0.{v} S.f where
  exists_of_commSq {X' Y' t l r} _ _ sq := by
    have := hS.mono_f
    have hX' := (isFinitelyPresentable_iff_isFinitelyPresentedFunctor X').mp ‹_›
    have hY' := (isFinitelyPresentable_iff_isFinitelyPresentedFunctor Y').mp ‹_›
    -- The composite `Y' ⟶ L ⟶ M` factors through the finitely presented cokernel of `t`.
    have hZ := isFinitelyPresentedFunctor_of_isColimit_cokernelCofork (cokernelIsCokernel t)
      hX'.isFinitelyGeneratedFunctor hY'
    obtain ⟨ψ, hψ⟩ := IsPureEpi.exists_lift (p := S.g) hZ (cokernel.desc t (r ≫ S.g)
      (by rw [← Category.assoc, sq.w, Category.assoc, S.zero, comp_zero]))
    let ρ : Y' ⟶ S.X₁ := hS.exact.lift (r - cokernel.π t ≫ ψ) (by
      simp only [sub_comp, Category.assoc, hψ, cokernel.π_desc, sub_self])
    refine ⟨ρ, (cancel_mono S.f).mp ?_⟩
    simp only [ρ, Category.assoc, ShortComplex.Exact.lift_f, comp_sub, cokernel.condition_assoc,
      zero_comp, sub_zero, sq.w]

/-- Over an essentially small preadditive category, in a short exact sequence of modules
`0 ⟶ K ⟶ L ⟶ M ⟶ 0`, the epimorphism `L ⟶ M` is pure iff the monomorphism `K ⟶ L` is
`ℵ₀`-pure. -/
theorem isPureEpi_iff_isCardinalPure [EssentiallySmall.{v} C] (hS : S.ShortExact) :
    IsPureEpi S.g ↔ IsCardinalPure Cardinal.aleph0.{v} S.f :=
  ⟨fun _ ↦ isCardinalPure_of_isPureEpi hS, fun _ ↦ isPureEpi_of_isCardinalPure hS⟩

end CardinalPure

/-- Over an essentially small preadditive category, an essential epimorphism from a projective
module which is a pure epimorphism is an isomorphism. Equivalently, a superfluous submodule of a
projective module with pure quotient map vanishes. -/
theorem IsPureEpi.isIso_of_isEssentialEpi [EssentiallySmall.{v} C] {P M : ModCat.{v} C}
    [Projective P] {q : P ⟶ M} [IsPureEpi q] (hq : IsEssentialEpi q) : IsIso q := by
  have : Mono q := by
    apply (isSeparating_yoneda.mono_iff q).2
    rintro _ ⟨Y⟩ f g hfg
    let d := f - g
    have hd : d ≫ q = 0 := by simp [d, sub_comp, hfg]
    have hY := isFinitelyGeneratedFunctor_preadditiveYoneda_obj Y
    obtain ⟨V, hV, s, r, hr⟩ := exists_finiteFree_factorization_fixing_map_of_projective hY d
    -- The map `r ≫ q` kills `d ≫ s`, so it factors through the finitely presented cokernel,
    -- and purity lifts the factorization to `P`.
    have hZ := isFinitelyPresentedFunctor_of_isColimit_cokernelCofork
      (cokernelIsCokernel (d ≫ s)) hY (isFinitelyPresentedFunctor_of_isFiniteFree hV)
    obtain ⟨g', hg'⟩ := IsPureEpi.exists_lift (p := q) hZ (cokernel.desc (d ≫ s) (r ≫ q)
      (by simp only [Category.assoc, reassoc_of% hr, hd]))
    let l := cokernel.π (d ≫ s) ≫ g'
    have hl : l ≫ q = r ≫ q := by simp only [l, Category.assoc, hg', cokernel.π_desc]
    let θ := s ≫ (r - l)
    have hθ : θ ≫ q = 0 := by simp only [θ, Category.assoc, sub_comp, hl, sub_self, comp_zero]
    have hdθ : d ≫ θ = d := by
      have hzero : d ≫ s ≫ l = 0 := by
        simp only [l, ← Category.assoc, cokernel.condition, zero_comp]
      simp only [θ, comp_sub, hr, hzero, sub_zero]
    let e : P ⟶ P := 𝟙 P - θ
    have he : e ≫ q = q := by simp [e, sub_comp, hθ]
    have : IsIso e := hq.isIso_of_comp_eq hq he
    have dz : d = 0 := (cancel_mono e).1 (by simp [e, comp_sub, hdθ])
    exact sub_eq_zero.mp dz
  have := IsPureEpi.epi q
  exact isIso_of_mono_of_epi q

end TauCeti.ModCat
