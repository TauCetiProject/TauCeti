/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.CardinalPure
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lazard
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable

/-!
# Pure epimorphisms and the Lazard–Govorov characterization of flat modules

A morphism `p : L ⟶ M` of modules over a preadditive category is a pure epimorphism
(`TauCeti.ModCat.IsPureEpi`) if every morphism from a finitely presented module to `M` lifts
along `p`. Lifting from representables makes `p` an epimorphism. A pure epimorphism with flat
source has flat target, and every epimorphism onto a flat module is pure, because maps from
finitely presented modules into a flat module factor through finite free modules. Over an
essentially small source this characterizes flatness, using an epimorphism from a projective
module.

For a short exact sequence `0 ⟶ K ⟶ L ⟶ M ⟶ 0`, the map `L ⟶ M` is a pure epimorphism exactly
when `K ⟶ L` is `ℵ₀`-pure in the sense of Mathlib's `IsCardinalPure`. Over an essentially small
source the finitely presentable modules are those with a finite presentation by representables,
so both conditions are lifting conditions against finite presentations.

Since finite presentability is a categorical property, an equivalence of module categories
carries pure epimorphisms to pure epimorphisms
(`CategoryTheory.Equivalence.isPureEpi_functor_map`), so the characterization of flatness through
an epimorphism from a projective module shows that it preserves and reflects flatness
(`CategoryTheory.Equivalence.flat_functor_obj_iff`).

Finally, `TauCeti.ModCat.flat_lazard_tfae` collects the characterizations of flatness by
finite-free factorization, filteredness of `FiniteFreeOver F`, small filtered colimits of finite
free modules, and purity of epimorphisms.

## References

* D. Lazard, *Autour de la platitude*, Bull. Soc. Math. France 97 (1969), 81–128, Chapter I,
  Théorème 1.2 and Corollaire 1.3, pp. 84–85 (finite-free factorization, filtered colimits and
  purity of surjections onto a flat module), and Lemme 2.2 and Théorème 2.3 (i) ⇔ (ii),
  pp. 86–87 (purity of the injection and lifting from finitely presented modules).
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Corollary (4.33), p. 134 (flatness through lifting from finitely presented modules), and §18A,
  p. 481 (flatness is preserved by equivalences of module categories, since finite presentation
  is).
* B. Stenström, *Purity in functor categories*, J. Algebra 8 (1968), 352–361, §2, Definition of
  pure sequences and flat objects and Lemma 8 (a) ⇔ (c), p. 354.
* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22 (1994),
  1641–1674, §1.3, p. 1646.
-/

public section

universe v u u'

open CategoryTheory Limits

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism `p : L ⟶ M` of modules is a *pure epimorphism* if every morphism from a finitely
presented module to `M` lifts along `p`. Such a morphism is an epimorphism
(`TauCeti.ModCat.IsPureEpi.epi`). -/
structure IsPureEpi {L M : ModCat.{v} C} (p : L ⟶ M) : Prop where
  /-- Every morphism from a finitely presented module lifts along `p`. -/
  exists_lift ⦃P : ModCat.{v} C⦄ (hP : IsFinitelyPresentedFunctor P.obj) (φ : P ⟶ M) :
    ∃ ψ : P ⟶ L, ψ ≫ p = φ

namespace IsPureEpi

variable {L M : ModCat.{v} C} {p : L ⟶ M}

/-- A pure epimorphism is an epimorphism. -/
theorem epi (hp : IsPureEpi p) : Epi p := by
  refine ⟨fun {N} g h hgh ↦ isSeparating_yoneda g h ?_⟩
  rintro _ ⟨X⟩ f
  obtain ⟨ψ, rfl⟩ := hp.exists_lift
    (isFinitelyPresentedFunctor_of_isFiniteFree (isFiniteFree_yoneda_obj X)) f
  simp only [Category.assoc, hgh]

/-- A split epimorphism is pure. -/
theorem of_isSplitEpi [IsSplitEpi p] : IsPureEpi p :=
  ⟨fun _ _ φ ↦ ⟨φ ≫ section_ p, by simp⟩⟩

/-- A morphism `φ` from a finitely presented module that vanishes on a morphism `t` from a
finitely generated module lifts along a pure epimorphism to a morphism that still vanishes on
`t`. -/
theorem exists_lift_of_comp_eq_zero (hp : IsPureEpi p) {X Y : ModCat.{v} C}
    (hX : IsFinitelyGeneratedFunctor X.obj) (hY : IsFinitelyPresentedFunctor Y.obj) (t : X ⟶ Y)
    (φ : Y ⟶ M) (h : t ≫ φ = 0) : ∃ ψ : Y ⟶ L, ψ ≫ p = φ ∧ t ≫ ψ = 0 := by
  obtain ⟨ψ, hψ⟩ := hp.exists_lift
    (isFinitelyPresentedFunctor_of_isColimit_cokernelCofork (cokernelIsCokernel t) hX hY)
    (cokernel.desc t φ h)
  exact ⟨cokernel.π t ≫ ψ, by simp [hψ], by simp⟩

/-- The target of a pure epimorphism with flat source is flat. -/
theorem flat (hp : IsPureEpi p) [L.Flat] : M.Flat := by
  refine flat_iff_forall_exists_factorization.mpr fun P hP φ ↦ ?_
  obtain ⟨ψ, rfl⟩ := hp.exists_lift hP φ
  obtain ⟨Q, hQ, a, b, rfl⟩ := Flat.exists_factorization_of_isFinitelyPresentedFunctor hP ψ
  exact ⟨Q, hQ, a, b ≫ p, by simp⟩

end IsPureEpi

/-- Every epimorphism onto a flat module is pure. -/
theorem Flat.isPureEpi {L F : ModCat.{v} C} [F.Flat] (p : L ⟶ F) [Epi p] : IsPureEpi p := by
  refine ⟨fun P hP φ ↦ ?_⟩
  obtain ⟨Q, hQ, a, b, rfl⟩ := Flat.exists_factorization_of_isFinitelyPresentedFunctor hP φ
  have := projective_of_isFiniteFree hQ
  exact ⟨a ≫ Projective.factorThru b p, by simp⟩

/-- Over an essentially small preadditive category, a module is flat exactly when every
epimorphism onto it is pure. -/
theorem flat_iff_forall_isPureEpi [EssentiallySmall.{v} C] {F : ModCat.{v} C} :
    F.Flat ↔ ∀ ⦃L : ModCat.{v} C⦄ (p : L ⟶ F), Epi p → IsPureEpi p :=
  ⟨fun _ _ p _ ↦ Flat.isPureEpi p, fun h ↦ (h (Projective.π F) inferInstance).flat⟩

section CardinalPure

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {S : ShortComplex (ModCat.{v} C)}

/-- In a short exact sequence over an essentially small preadditive category, if the second map
is a pure epimorphism, then the first map is `ℵ₀`-pure. -/
theorem IsPureEpi.isCardinalPure [EssentiallySmall.{v} C] (hS : S.ShortExact)
    (hp : IsPureEpi S.g) : IsCardinalPure Cardinal.aleph0.{v} S.f where
  exists_of_commSq {X' Y' t l r} hX' hY' sq := by
    obtain ⟨ψ, hψ, htψ⟩ := hp.exists_lift_of_comp_eq_zero
      ((isFinitelyPresentable_iff_isFinitelyPresentedFunctor X').mp hX').isFinitelyGeneratedFunctor
      ((isFinitelyPresentable_iff_isFinitelyPresentedFunctor Y').mp hY') t (r ≫ S.g)
      (by simp [reassoc_of% sq.w])
    have := hS.mono_f
    refine ⟨hS.exact.lift (r - ψ) (by simp [hψ]), (cancel_mono S.f).mp ?_⟩
    simp [sq.w, htψ]

/-- If the first map of an exact sequence with epimorphic second map is `ℵ₀`-pure, then the
second map is a pure epimorphism. -/
theorem isPureEpi_of_isCardinalPure (hS : S.Exact) [Epi S.g]
    [IsCardinalPure Cardinal.aleph0.{v} S.f] : IsPureEpi S.g := by
  refine ⟨fun P hP φ ↦ ?_⟩
  obtain ⟨U, V, hU, hV, d, π, hπ, ⟨hc⟩⟩ :=
    isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.mp hP
  have := projective_of_isFiniteFree hU
  have := projective_of_isFiniteFree hV
  have := isFinitelyPresentable_of_isFiniteFree hU
  have := isFinitelyPresentable_of_isFiniteFree hV
  let r := Projective.factorThru (π ≫ φ) S.g
  have hr : r ≫ S.g = π ≫ φ := Projective.factorThru_comp _ _
  have hdr : (d ≫ r) ≫ S.g = 0 := by rw [Category.assoc, hr, reassoc_of% hπ, zero_comp]
  obtain ⟨ρ, hρ⟩ := IsCardinalPure.exists_of_commSq Cardinal.aleph0.{v}
    (CommSq.mk (hS.liftFromProjective_comp (d ≫ r) hdr).symm)
  obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' hc (r - ρ ≫ S.f) (by
    rw [Preadditive.comp_sub, reassoc_of% hρ, hS.liftFromProjective_comp, sub_self])
  have hψ' : π ≫ ψ = r - ρ ≫ S.f := by simpa only [CokernelCofork.π_ofπ] using hψ
  refine ⟨ψ, Cofork.IsColimit.hom_ext hc ?_⟩
  simp only [CokernelCofork.π_ofπ, reassoc_of% hψ', Preadditive.sub_comp, hr, Category.assoc,
    S.zero, comp_zero, sub_zero]

/-- In a short exact sequence over an essentially small preadditive category, the second map is a
pure epimorphism exactly when the first map is `ℵ₀`-pure. -/
theorem isPureEpi_iff_isCardinalPure [EssentiallySmall.{v} C] (hS : S.ShortExact) :
    IsPureEpi S.g ↔ IsCardinalPure Cardinal.aleph0.{v} S.f := by
  have := hS.epi_g
  exact ⟨IsPureEpi.isCardinalPure hS, fun _ ↦ isPureEpi_of_isCardinalPure hS.exact⟩

end CardinalPure

/-- **Lazard–Govorov theorem and purity.** Over an essentially small preadditive category, the
following conditions on a module `F` are equivalent: `F` is flat; every morphism from a finitely
presented module to `F` factors through a finite free module; the category of finite free modules
over `F` is filtered; `F` is a small filtered colimit of finite free modules; and every
epimorphism onto `F` is pure. -/
theorem flat_lazard_tfae [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    List.TFAE
      [F.Flat,
        ∀ ⦃P : ModCat.{v} C⦄, IsFinitelyPresentedFunctor P.obj → ∀ φ : P ⟶ F,
          ∃ (Q : ModCat.{v} C) (_ : isFiniteFree C Q) (a : P ⟶ Q) (b : Q ⟶ F), a ≫ b = φ,
        IsFiltered (FiniteFreeOver F),
        (isFiniteFree C).ind.{v} F,
        ∀ ⦃L : ModCat.{v} C⦄ (p : L ⟶ F), Epi p → IsPureEpi p] := by
  tfae_have 1 ↔ 2 := flat_iff_forall_exists_factorization
  tfae_have 1 ↔ 3 := flat_iff_isFiltered_finiteFreeOver
  tfae_have 1 ↔ 4 := flat_iff_ind_isFiniteFree
  tfae_have 1 ↔ 5 := flat_iff_forall_isPureEpi
  tfae_finish

end TauCeti.ModCat

namespace CategoryTheory.Equivalence

open TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
  {S : Type u'} [Category.{v} S] [Preadditive S] [EssentiallySmall.{v} S]
  (E : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} S)

/-- An equivalence of module categories over essentially small preadditive categories carries
pure epimorphisms to pure epimorphisms, since it preserves finite presentability. -/
theorem isPureEpi_functor_map {L M : TauCeti.ModCat.{v} C} {p : L ⟶ M} (hp : IsPureEpi p) :
    IsPureEpi (E.functor.map p) := by
  refine ⟨fun P hP φ ↦ ?_⟩
  have := (isFinitelyPresentable_iff_isFinitelyPresentedFunctor P).2 hP
  obtain ⟨ψ, hψ⟩ := hp.exists_lift
    ((isFinitelyPresentable_iff_isFinitelyPresentedFunctor (E.inverse.obj P)).1 inferInstance)
    ((E.symm.toAdjunction.homEquiv P M).symm φ)
  refine ⟨E.symm.toAdjunction.homEquiv P L ψ, ?_⟩
  simpa [hψ] using (E.symm.toAdjunction.homEquiv_naturality_right ψ p).symm

/-- An equivalence of module categories over essentially small preadditive categories preserves
flatness. -/
private theorem flat_functor_obj (F : TauCeti.ModCat.{v} C) [F.Flat] : (E.functor.obj F).Flat := by
  have : Projective (E.functor.obj (Projective.over F)) :=
    (E.map_projective_iff _).2 inferInstance
  exact (E.isPureEpi_functor_map (Flat.isPureEpi (Projective.π F))).flat

/-- **Flatness is a categorical property.** An equivalence of module categories over essentially
small preadditive categories preserves and reflects flatness. -/
@[simp]
theorem flat_functor_obj_iff (F : TauCeti.ModCat.{v} C) : (E.functor.obj F).Flat ↔ F.Flat :=
  ⟨fun _ ↦ (flat_iff_of_iso (E.unitIso.app F)).2 (E.symm.flat_functor_obj (E.functor.obj F)),
    fun _ ↦ E.flat_functor_obj F⟩

end CategoryTheory.Equivalence
