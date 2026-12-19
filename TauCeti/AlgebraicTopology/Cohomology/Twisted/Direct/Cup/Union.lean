/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.MayerVietoris
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The relative cup product into the union, with values in local systems

Let `U` and `V` be subsets of a space `X`, `L`, `K` and `N` local systems of modules over a
commutative ring `R` on `X`, and `μ : L ⊗ K ⟶ N` a pairing. The cup product of cochains with values
in local systems (`TauCeti.LocalCoefficientSystem.cupCochain`) pairs the value of its first factor
on the front face of a simplex with the value of its second factor on the back face. So the cup
product of a cochain vanishing on the simplices of `U` with a cochain vanishing on the simplices of
`V` vanishes on every simplex lying in `U` and on every simplex lying in `V`, but not in general on
the simplices of `U ∪ V`, which need lie in neither.

The cochains of `X` vanishing on the simplices of `U` and on those of `V` form the complex
`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`: the kernel of the restriction of
cochains to the cochains on `U ∪ V` subordinate to its cover by `U` and `V`
(`TauCeti.LocalCoefficientSystem.cochainComplexToSmallUnion`). It contains the relative cochains
of `(X, U ∪ V)` (`TauCeti.LocalCoefficientSystem.directCochainComplexToSmallRelative`), and when
`U` and `V` are open in `U ∪ V` this inclusion is a quasi-isomorphism
(`TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative`): it maps the cochain
sequence of the pair `(X, U ∪ V)` to the sequence

`0 ⟶ C*(X; U, V; N) ⟶ C*(X; N) ⟶ C*_{U,V}(U ∪ V; N) ⟶ 0`

by the identity of `C*(X; N)` and the restriction to the small cochains of `U ∪ V`, a
quasi-isomorphism by the small-cochain theorem
(`TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall`), so by the five lemma it is a
quasi-isomorphism on the first terms. Its inverse on cohomology turns the cup product into the
**relative cup product**

`Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)`

for `p + q = n` (`TauCeti.LocalCoefficientSystem.relativeCup`). Some hypothesis on `U` and `V` is
needed: for arbitrary subsets the cochains vanishing on the simplices of `U ∪ V` need not compute
the cohomology of the cochains vanishing on those of `U` and on those of `V`.

* **Absolute cup product.** The map `Hⁿ(X, U ∪ V; N) ⟶ Hⁿ(X; N)` carries the relative cup product
  to the cup product of the images in absolute cohomology
  (`TauCeti.LocalCoefficientSystem.directCohomologyπ_relativeCup`). So the cup product of classes
  coming from `Hᵖ(X, U; L)` and `H^q(X, V; K)` comes from `Hⁿ(X, U ∪ V; N)`
  (`TauCeti.LocalCoefficientSystem.cup_mem_range_directCohomologyπ`), and classes restricting to
  zero on the two sets of an open cover of `X` have zero cup product
  (`TauCeti.LocalCoefficientSystem.cup_eq_zero_of_union_eq_univ`).
* **Coefficients.** It is natural in the local systems, for morphisms compatible with the pairings
  (`TauCeti.LocalCoefficientSystem.relativeCup_coefficient_naturality`).

This is the local-coefficient form of the constant-coefficient relative cup product
`TopCat.singularRelativeCup`, under the same hypothesis on `U` and `V`. Relative cohomology with
values in a local system, such as the cohomology of a base pair with values in the fibre cohomology
of a fibration, pairs through it into the relative cohomology of the union.

## Main definitions

* `TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`: the cochains vanishing on the
  simplices of `U` and on those of `V`.
* `TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexLift`: the lift into them of a morphism
  into the cochains of `X` restricting to zero on the small cochains of `U ∪ V`.
* `TauCeti.LocalCoefficientSystem.directCochainComplexToSmallRelative`: the inclusion into it of the
  relative cochains of `(X, U ∪ V)`.
* `TauCeti.LocalCoefficientSystem.relativeCupCochain`: the cup product of relative cochains of
  `(X, U)` and `(X, V)`, as a cochain vanishing on the simplices of `U` and of `V`.
* `TauCeti.LocalCoefficientSystem.relativeCup`: the relative cup product on cohomology.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2, the relative cup product
  `Hᵏ(X, A) × Hˡ(X, B) ⟶ Hᵏ⁺ˡ(X, A ∪ B)` for `A` and `B` open, and Section 3.H, local
  coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {X : TopCat.{v}}

section Small

variable {R : Type u} [Ring R] (N : LocalCoefficientSystem.{u, v, max v w} R X) (U V : Set X)

/-- The restriction of the cochains of `X` with values in `N` to the cochains on `U ∪ V` subordinate
to its cover by `U` and `V`: a cochain goes to its restrictions to the simplices of `U` and of `V`,
read as simplices of `U ∪ V`. -/
def cochainComplexToSmallUnion :
    N.cochainComplex ⟶ smallCochainComplex ((TopPair.ofSubset (U ∪ V)).subspaceSystem N)
      ((↑) ⁻¹' U : Set ↥(U ∪ V)) ((↑) ⁻¹' V : Set ↥(U ∪ V)) :=
  cochainComplexPullback (TopPair.ofSubset (U ∪ V)).map N ≫ cochainComplexToSmall _ _ _

/-- The restriction to the small cochains of `U ∪ V` restricts first to `U ∪ V`. -/
lemma cochainComplexToSmallUnion_def :
    cochainComplexToSmallUnion N U V =
      cochainComplexPullback (TopPair.ofSubset (U ∪ V)).map N ≫ cochainComplexToSmall _ _ _ :=
  (rfl)

/-- The restriction to the small cochains of `U ∪ V` is surjective: so are the restriction to
`U ∪ V` and the restriction from `U ∪ V` to its small cochains. -/
instance epi_cochainComplexToSmallUnion : Epi (cochainComplexToSmallUnion N U V) := by
  have : Mono (TopPair.ofSubset (U ∪ V)).map :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have : Epi (cochainComplexToSmall ((TopPair.ofSubset (U ∪ V)).subspaceSystem N)
      ((↑) ⁻¹' U : Set ↥(U ∪ V)) ((↑) ⁻¹' V : Set ↥(U ∪ V))) :=
    HomologicalComplex.epi_of_epi_f _ fun n ↦
      (ModuleCat.epi_iff_surjective _).2 (cochainComplexToSmall_f_surjective _ _ _ n)
  rw [cochainComplexToSmallUnion_def]
  infer_instance

/-- The restriction to the small cochains of `U ∪ V`, as a pair of cochains, is the pair of
restrictions from `U ∪ V` to its points lying in `U` and to those lying in `V`. -/
@[reassoc]
lemma cochainComplexToSmallUnion_comp_smallCochainComplexι :
    cochainComplexToSmallUnion N U V ≫ smallCochainComplexι _ _ _ =
      cochainComplexPullback (TopPair.ofSubset (U ∪ V)).map N ≫
        biprod.lift
          (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal
            ((↑) ⁻¹' U : Set ↥(U ∪ V)))) ((TopPair.ofSubset (U ∪ V)).subspaceSystem N))
          (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal
            ((↑) ⁻¹' V : Set ↥(U ∪ V)))) ((TopPair.ofSubset (U ∪ V)).subspaceSystem N)) := by
  rw [cochainComplexToSmallUnion_def, Category.assoc, cochainComplexToSmall_smallCochainComplexι]

/-- The restriction of a cochain to the small cochains of `U ∪ V`, as a pair of cochains, is the
pair of its restrictions from `U ∪ V` to the points lying in `U` and to those lying in `V`. -/
lemma cochainComplexToSmallUnion_comp_smallCochainComplexι_f_apply {n : ℕ}
    (c : N.cochainComplex.X n) :
    (smallCochainComplexι _ _ _).f n ((cochainComplexToSmallUnion N U V).f n c) =
      (biprod.lift
          (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal
            ((↑) ⁻¹' U : Set ↥(U ∪ V)))) ((TopPair.ofSubset (U ∪ V)).subspaceSystem N))
          (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal
            ((↑) ⁻¹' V : Set ↥(U ∪ V)))) ((TopPair.ofSubset (U ∪ V)).subspaceSystem N))).f n
        ((cochainComplexPullback (TopPair.ofSubset (U ∪ V)).map N).f n c) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, cochainComplexToSmallUnion_comp_smallCochainComplexι]

/-- **The cochains of `X` with values in `N` vanishing on the simplices of `U` and on those of
`V`**: the kernel of the restriction to the small cochains of `U ∪ V`. They contain the relative
cochains of `(X, U ∪ V)`, which vanish on all simplices of `U ∪ V`, and compute the same cohomology
when `U` and `V` are open in `U ∪ V`
(`TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative`). -/
def smallRelativeCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  kernel (cochainComplexToSmallUnion N U V)

/-- The inclusion of the cochains vanishing on the simplices of `U` and of `V` into all cochains. -/
def smallRelativeCochainComplexι : smallRelativeCochainComplex N U V ⟶ N.cochainComplex :=
  kernel.ι _

instance mono_smallRelativeCochainComplexι : Mono (smallRelativeCochainComplexι N U V) :=
  inferInstanceAs (Mono (kernel.ι _))

/-- The cochains vanishing on the simplices of `U` and of `V` restrict to zero on the small cochains
of `U ∪ V`. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexι_comp_cochainComplexToSmallUnion :
    smallRelativeCochainComplexι N U V ≫ cochainComplexToSmallUnion N U V = 0 :=
  kernel.condition _

variable {N U V} in
/-- A morphism into the cochains of `X` whose restriction to the small cochains of `U ∪ V` is zero
lifts to the cochains vanishing on the simplices of `U` and of `V`. -/
def smallRelativeCochainComplexLift {C : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (f : C ⟶ N.cochainComplex) (hf : f ≫ cochainComplexToSmallUnion N U V = 0) :
    C ⟶ smallRelativeCochainComplex N U V :=
  kernel.lift _ f hf

variable {N U V} in
/-- The lift to the cochains vanishing on the simplices of `U` and of `V`, read in the cochains of
`X`, is the original morphism. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexLift_ι {C : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (f : C ⟶ N.cochainComplex) (hf : f ≫ cochainComplexToSmallUnion N U V = 0) :
    smallRelativeCochainComplexLift f hf ≫ smallRelativeCochainComplexι N U V = f :=
  kernel.lift_ι _ _ _

/-- The cochain sequence `C*(X; U, V; N) ⟶ C*(X; N) ⟶ C*_{U,V}(U ∪ V; N)`. -/
abbrev smallRelativeCochainComplexShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (smallRelativeCochainComplexι_comp_cochainComplexToSmallUnion N U V)

/-- The cochain sequence `0 ⟶ C*(X; U, V; N) ⟶ C*(X; N) ⟶ C*_{U,V}(U ∪ V; N) ⟶ 0` is short
exact. -/
lemma shortExact_smallRelativeCochainComplexShortComplex :
    (smallRelativeCochainComplexShortComplex N U V).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

/-- The inclusion of the cochains vanishing on the simplices of `U` and of `V` is injective in every
degree. -/
theorem smallRelativeCochainComplexι_f_injective (n : ℕ) :
    Function.Injective ((smallRelativeCochainComplexι N U V).f n).hom :=
  (ModuleCat.mono_iff_injective _).1
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (shortExact_smallRelativeCochainComplexShortComplex N U V) n).mono_f

/-- A cochain of `X` comes from the cochains vanishing on the simplices of `U` and of `V` exactly
when its restriction to the small cochains of `U ∪ V` is zero. -/
theorem exists_smallRelativeCochainComplexι_f_apply_eq_iff (n : ℕ) (c : N.cochainComplex.X n) :
    (∃ c', (smallRelativeCochainComplexι N U V).f n c' = c) ↔
      (cochainComplexToSmallUnion N U V).f n c = 0 := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨c', rfl⟩
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      smallRelativeCochainComplexι_comp_cochainComplexToSmallUnion]
    simp
  · have h := (ShortComplex.moduleCat_exact_iff _).1
      (((HomologicalComplex.exact_iff_degreewise_exact _).1
        (shortExact_smallRelativeCochainComplexShortComplex N U V).exact) n)
    simp only [ShortComplex.map_f, ShortComplex.map_g, HomologicalComplex.eval_map] at h
    exact h c hc

/-- **The cochains vanishing on the simplices of `U` and of `V`**: a cochain of `X` restricts to
zero on the small cochains of `U ∪ V` exactly when it restricts to zero on the points of `U ∪ V`
lying in `U` and on those lying in `V`. -/
theorem cochainComplexToSmallUnion_f_eq_zero_iff {n : ℕ} (c : N.cochainComplex.X n) :
    (cochainComplexToSmallUnion N U V).f n c = 0 ↔
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' U : Set ↥(U ∪ V))))
          ((TopPair.ofSubset (U ∪ V)).subspaceSystem N)).f n
        ((cochainComplexPullback (TopPair.ofSubset (U ∪ V)).map N).f n c) = 0 ∧
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' V : Set ↥(U ∪ V))))
          ((TopPair.ofSubset (U ∪ V)).subspaceSystem N)).f n
        ((cochainComplexPullback (TopPair.ofSubset (U ∪ V)).map N).f n c) = 0 := by
  -- The small cochains are pairs of cochains on the two sets.
  constructor
  · intro h
    -- The summands of `biprod.lift` are pulled back along `(TopCat.ofHom f).hom`, those of
    -- `smallCochainComplexι` along `f`: equal only definitionally, so `rw` and `simp` cannot use
    -- `biprod.lift_fst` and `biprod.lift_snd` here, and they are applied through `Eq.trans`.
    have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      ((cochainComplexToSmallUnion_comp_smallCochainComplexι_assoc N U V biprod.fst).trans
        (congrArg (_ ≫ ·) (biprod.lift_fst _ _))) n) c
    have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      ((cochainComplexToSmallUnion_comp_smallCochainComplexι_assoc N U V biprod.snd).trans
        (congrArg (_ ≫ ·) (biprod.lift_snd _ _))) n) c
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, h, map_zero] at h₁ h₂
    exact ⟨h₁.symm, h₂.symm⟩
  · rintro ⟨hU, hV⟩
    refine (ModuleCat.mono_iff_injective _).1
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
        (shortExact_mayerVietorisCochainShortComplex _ _ _) n).mono_f ?_
    rw [ShortComplex.map_f, HomologicalComplex.eval_map,
      cochainComplexToSmallUnion_comp_smallCochainComplexι_f_apply,
      HomologicalComplex.biprod_lift_f_apply, hU, hV]
    simp

/-- **A cochain vanishing on the simplices of `U` and of `V`**: a cochain of `X` whose restrictions
to `U` and to `V` vanish restricts to zero on the small cochains of `U ∪ V`. -/
theorem cochainComplexToSmallUnion_f_eq_zero {n : ℕ} (c : N.cochainComplex.X n)
    (hU : (cochainComplexPullback (TopPair.ofSubset U).map N).f n c = 0)
    (hV : (cochainComplexPullback (TopPair.ofSubset V).map N).f n c = 0) :
    (cochainComplexToSmallUnion N U V).f n c = 0 :=
  (cochainComplexToSmallUnion_f_eq_zero_iff N U V c).2
    ⟨TopPair.cochainComplexPullback_f_cochainComplexPullback_f_eq_zero N (U ∪ V) U c hU,
      TopPair.cochainComplexPullback_f_cochainComplexPullback_f_eq_zero N (U ∪ V) V c hV⟩

/-- The relative cochains of `(X, U ∪ V)` vanish on the simplices of `U` and of `V`: their inclusion
into the cochains of `X` lifts to the cochains vanishing on those simplices. -/
def directCochainComplexToSmallRelative :
    (TopPair.ofSubset (U ∪ V)).directCochainComplex N ⟶ smallRelativeCochainComplex N U V :=
  smallRelativeCochainComplexLift ((TopPair.ofSubset (U ∪ V)).directCochainComplexι N) (by
    rw [cochainComplexToSmallUnion_def,
      TopPair.directCochainComplexι_comp_cochainComplexPullback_assoc, zero_comp])

/-- A relative cochain of `(X, U ∪ V)`, as a cochain vanishing on the simplices of `U` and of `V`,
is the same cochain of `X`. -/
@[reassoc (attr := simp)]
lemma directCochainComplexToSmallRelative_smallRelativeCochainComplexι :
    directCochainComplexToSmallRelative N U V ≫ smallRelativeCochainComplexι N U V =
      (TopPair.ofSubset (U ∪ V)).directCochainComplexι N :=
  smallRelativeCochainComplexLift_ι _ _

/-- The map from the cochain sequence of the pair `(X, U ∪ V)` to that of the cochains vanishing on
the simplices of `U` and of `V`: the inclusion of relative cochains, the identity of the cochains
of `X`, and the restriction from `U ∪ V` to its small cochains. -/
private def directCochainComplexShortComplexToSmallRelative :
    (TopPair.ofSubset (U ∪ V)).directCochainComplexShortComplex N ⟶
      smallRelativeCochainComplexShortComplex N U V where
  τ₁ := directCochainComplexToSmallRelative N U V
  τ₂ := 𝟙 _
  τ₃ := cochainComplexToSmall _ _ _
  comm₁₂ := by simp
  comm₂₃ := by simp [cochainComplexToSmallUnion_def]

/-- The inclusion of the relative cochains of `(X, U ∪ V)` into the cochains vanishing on the
simplices of `U` and of `V` is a quasi-isomorphism as soon as the restriction from `U ∪ V` to its
cochains subordinate to `{U, V}` is one: the two cochain sequences agree on the cochains of `X`. -/
theorem quasiIso_directCochainComplexToSmallRelative_of_quasiIso
    (h : QuasiIso (cochainComplexToSmall ((TopPair.ofSubset (U ∪ V)).subspaceSystem N)
      ((↑) ⁻¹' U : Set ↥(U ∪ V)) ((↑) ⁻¹' V : Set ↥(U ∪ V)))) :
    QuasiIso (directCochainComplexToSmallRelative N U V) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₁
    (directCochainComplexShortComplexToSmallRelative N U V)
    ((TopPair.ofSubset (U ∪ V)).shortExact_directCochainComplexShortComplex N)
    (shortExact_smallRelativeCochainComplexShortComplex N U V)
    (inferInstanceAs (QuasiIso (𝟙 N.cochainComplex))) h

end Small

section SmallQuasiIso

variable {R : Type u} [Ring R] (N : LocalCoefficientSystem.{u, v, max u v w} R X) (U V : Set X)

/-- **Small relative cochains compute relative cohomology.** If `U` and `V` are open in `U ∪ V`,
the inclusion of the relative cochains of `(X, U ∪ V)` into the cochains vanishing on the simplices
of `U` and of `V` is a quasi-isomorphism. -/
theorem quasiIso_directCochainComplexToSmallRelative
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) :
    QuasiIso (directCochainComplexToSmallRelative.{u, v, max u w} N U V) :=
  quasiIso_directCochainComplexToSmallRelative_of_quasiIso.{u, v, max u w} N U V
    (quasiIso_cochainComplexToSmall ((TopPair.ofSubset (U ∪ V)).subspaceSystem.{u, v, max u w} N)
      hU hV (Set.eq_univ_of_forall fun x ↦ x.property))

end SmallQuasiIso

section SmallQuasiIsoSameUniverse

variable {R : Type (max v w)} [Ring R] (N : LocalCoefficientSystem.{max v w, v, max v w} R X)
  (U V : Set X)

/-- `TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative` for a ring and
local systems in the same universe `max v w`, as for the cup product. There the inclusion is
`directCochainComplexToSmallRelative.{max v w, v, w}`, a different constant from the inclusion
`directCochainComplexToSmallRelative.{max v w, v, max v w}` of the general statement. -/
theorem quasiIso_directCochainComplexToSmallRelative'
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) :
    QuasiIso (directCochainComplexToSmallRelative N U V) :=
  quasiIso_directCochainComplexToSmallRelative_of_quasiIso N U V
    (quasiIso_cochainComplexToSmall _ hU hV (Set.eq_univ_of_forall fun x ↦ x.property))

end SmallQuasiIsoSameUniverse

section SmallCoefficients

variable {R : Type u} [Ring R] {N N' N'' : LocalCoefficientSystem.{u, v, max v w} R X}
  (U V : Set X)

/-- Restricting a cochain to the points of `U ∪ V` lying in `W` commutes with a change of
coefficients `ζ`, read on the restricted systems. -/
private lemma cochainComplexPullback_f_cochainComplexPullback_f_coefficientMap (W : Set X)
    (ζ : N ⟶ N') {n : ℕ} (c : N.cochainComplex.X n) :
    (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' W : Set ↥(U ∪ V))))
        ((TopPair.ofSubset (U ∪ V)).subspaceSystem N')).f n
      ((cochainComplexPullback (TopPair.ofSubset (U ∪ V)).map N').f n
        ((cochainComplexCoefficientMap ζ).f n c)) =
      (cochainComplexCoefficientMap ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal
          ((↑) ⁻¹' W : Set ↥(U ∪ V)))).hom).map
            ((pullback (TopPair.ofSubset (U ∪ V)).map.hom).map ζ))).f n
        ((cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal
            ((↑) ⁻¹' W : Set ↥(U ∪ V)))) ((TopPair.ofSubset (U ∪ V)).subspaceSystem N)).f n
          ((cochainComplexPullback (TopPair.ofSubset (U ∪ V)).map N).f n c)) := by
  rw [cochainComplexPullback_coefficient_naturality_f_apply,
    cochainComplexPullback_coefficient_naturality_f_apply]

/-- **Change of coefficients on the cochains vanishing on the simplices of `U` and of `V`**: a
morphism `ζ : N ⟶ N'` of local systems keeps a cochain vanishing on those simplices. -/
def smallRelativeCochainComplexCoefficientMap (ζ : N ⟶ N') :
    smallRelativeCochainComplex N U V ⟶ smallRelativeCochainComplex N' U V :=
  smallRelativeCochainComplexLift
    (smallRelativeCochainComplexι N U V ≫ cochainComplexCoefficientMap ζ) (by
    ext n c : 3
    have hc := (cochainComplexToSmallUnion_f_eq_zero_iff N U V
      ((smallRelativeCochainComplexι N U V).f n c)).1
        ((exists_smallRelativeCochainComplexι_f_apply_eq_iff N U V n _).1 ⟨c, rfl⟩)
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
    refine (cochainComplexToSmallUnion_f_eq_zero_iff N' U V _).2 ⟨?_, ?_⟩
    · rw [cochainComplexPullback_f_cochainComplexPullback_f_coefficientMap, hc.1, map_zero]
    · rw [cochainComplexPullback_f_cochainComplexPullback_f_coefficientMap, hc.2, map_zero])

/-- Change of coefficients on the cochains vanishing on the simplices of `U` and of `V` is change of
coefficients on the cochains of `X`. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexCoefficientMap_comp_smallRelativeCochainComplexι (ζ : N ⟶ N') :
    smallRelativeCochainComplexCoefficientMap U V ζ ≫ smallRelativeCochainComplexι N' U V =
      smallRelativeCochainComplexι N U V ≫ cochainComplexCoefficientMap ζ :=
  smallRelativeCochainComplexLift_ι _ _

/-- In each degree, the inclusion into the cochains of `X` commutes with change of coefficients. -/
@[reassoc, elementwise (attr := simp)]
lemma smallRelativeCochainComplexCoefficientMap_f_comp_smallRelativeCochainComplexι_f (ζ : N ⟶ N')
    (n : ℕ) :
    (smallRelativeCochainComplexCoefficientMap U V ζ).f n ≫
        (smallRelativeCochainComplexι N' U V).f n =
      (smallRelativeCochainComplexι N U V).f n ≫ (cochainComplexCoefficientMap ζ).f n :=
  HomologicalComplex.congr_hom
    (smallRelativeCochainComplexCoefficientMap_comp_smallRelativeCochainComplexι U V ζ) n

/-- The identity of a local system induces the identity on the cochains vanishing on the simplices
of `U` and of `V`. -/
@[simp]
lemma smallRelativeCochainComplexCoefficientMap_id
    (N : LocalCoefficientSystem.{u, v, max v w} R X) :
    smallRelativeCochainComplexCoefficientMap U V (𝟙 N) = 𝟙 _ := by
  rw [← cancel_mono (smallRelativeCochainComplexι N U V)]
  simp

/-- Change of coefficients on the cochains vanishing on the simplices of `U` and of `V` is
functorial. -/
@[reassoc]
lemma smallRelativeCochainComplexCoefficientMap_comp (ζ : N ⟶ N') (ζ' : N' ⟶ N'') :
    smallRelativeCochainComplexCoefficientMap U V (ζ ≫ ζ') =
      smallRelativeCochainComplexCoefficientMap U V ζ ≫
        smallRelativeCochainComplexCoefficientMap U V ζ' := by
  rw [← cancel_mono (smallRelativeCochainComplexι N'' U V)]
  simp [cochainComplexCoefficientMap_comp]

/-- The inclusion of the relative cochains of `(X, U ∪ V)` into the cochains vanishing on the
simplices of `U` and of `V` is natural in the local system. -/
@[reassoc]
lemma directCochainComplexToSmallRelative_naturality (ζ : N ⟶ N') :
    directCochainComplexToSmallRelative N U V ≫ smallRelativeCochainComplexCoefficientMap U V ζ =
      (TopPair.ofSubset (U ∪ V)).directCochainComplexCoefficientMap ζ ≫
        directCochainComplexToSmallRelative N' U V := by
  rw [← cancel_mono (smallRelativeCochainComplexι N' U V)]
  simp

end SmallCoefficients

variable {R : Type (max v w)} [CommRing R]

section Cochain

variable {L K N : LocalCoefficientSystem.{max v w, v, max v w} R X} (μ : L ⊗ K ⟶ N) (U V : Set X)

/-- The cup product of a relative cochain of `(X, U)` with a relative cochain of `(X, V)` vanishes
on the simplices of `U` and on those of `V`. -/
private lemma cupCochain_mem_range_smallRelativeCochainComplexι (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    cupCochain μ p q n h (((TopPair.ofSubset U).directCochainComplexι L).f p a)
        (((TopPair.ofSubset V).directCochainComplexι K).f q b) ∈
      LinearMap.range ((smallRelativeCochainComplexι N U V).f n).hom := by
  have ha := (TopPair.exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback
    (TopPair.ofSubset U) L p _).1 ⟨a, rfl⟩
  have hb := (TopPair.exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback
    (TopPair.ofSubset V) K q _).1 ⟨b, rfl⟩
  refine (exists_smallRelativeCochainComplexι_f_apply_eq_iff N U V n _).2
    (cochainComplexToSmallUnion_f_eq_zero N U V _ ?_ ?_)
  · rw [cochainComplexPullback_f_cupCochain, ha, map_zero, LinearMap.zero_apply]
  · rw [cochainComplexPullback_f_cupCochain, hb, map_zero]

/-- **The cup product of relative cochains of `(X, U)` and `(X, V)`**, as a cochain vanishing on the
simplices of `U` and of `V`: `C^p(X, U; L) × C^q(X, V; K) ⟶ C^n(X; U, V; N)` for `p + q = n`,
through `μ : L ⊗ K ⟶ N`. Its image in the cochains of `X` is the cup product
(`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexι_f_relativeCupCochain`). -/
def relativeCupCochain (p q n : ℕ) (h : p + q = n) :
    ((TopPair.ofSubset U).directCochainComplex L).X p →ₗ[R]
      ((TopPair.ofSubset V).directCochainComplex K).X q →ₗ[R]
        (smallRelativeCochainComplex N U V).X n :=
  LinearMap.codRestrict₂
    ((cupCochain μ p q n h).compl₁₂ (((TopPair.ofSubset U).directCochainComplexι L).f p).hom
      (((TopPair.ofSubset V).directCochainComplexι K).f q).hom)
    ((smallRelativeCochainComplexι N U V).f n).hom
    (smallRelativeCochainComplexι_f_injective N U V n)
    (cupCochain_mem_range_smallRelativeCochainComplexι μ U V p q n h)

/-- In the cochains of `X`, the relative cup product `a ⌣ b` is the cup product. -/
@[simp]
lemma smallRelativeCochainComplexι_f_relativeCupCochain (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplexι N U V).f n).hom (relativeCupCochain μ U V p q n h a b) =
      cupCochain μ p q n h (((TopPair.ofSubset U).directCochainComplexι L).f p a)
        (((TopPair.ofSubset V).directCochainComplexι K).f q b) :=
  LinearMap.codRestrict₂_apply _ _ _ _ a b

/-- **The Leibniz rule for the relative cup product of cochains**:
`δ(a ⌣ b) = δa ⌣ b + (-1)^p a ⌣ δb` for `a` of degree `p`. -/
theorem d_relativeCupCochain (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplex N U V).d n (n + 1)).hom (relativeCupCochain μ U V p q n h a b) =
      relativeCupCochain μ U V (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((TopPair.ofSubset U).directCochainComplex L).d p (p + 1) a) b +
        (-1 : ℤ) ^ p • relativeCupCochain μ U V p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          (((TopPair.ofSubset V).directCochainComplex K).d q (q + 1) b) := by
  refine smallRelativeCochainComplexι_f_injective N U V (n + 1) ?_
  -- The inclusions commute with the differentials; then use the absolute Leibniz rule.
  simp only [map_add, map_zsmul, smallRelativeCochainComplexι_f_relativeCupCochain,
    ← Hom.comm_apply, d_cupCochain]

end Cochain

section Cohomology

variable {L K N : LocalCoefficientSystem.{max v w, v, max v w} R X} (μ : L ⊗ K ⟶ N) {U V : Set X}
  (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))

/-- **The relative cup product** `Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)` for subsets `U` and
`V` of `X` which are open in `U ∪ V`, and `p + q = n`, through a pairing `μ : L ⊗ K ⟶ N`: the class
of the cup product of representing cocycles, which vanishes on the simplices of `U` and of `V`,
followed by the inverse of the isomorphism with the cohomology of `(X, U ∪ V)`
(`TauCeti.LocalCoefficientSystem.homologyMap_directCochainComplexToSmallRelative_relativeCup`). -/
def relativeCup (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset U).directCohomology L p →ₗ[R]
      (TopPair.ofSubset V).directCohomology K q →ₗ[R]
        (TopPair.ofSubset (U ∪ V)).directCohomology N n :=
  have := quasiIso_directCochainComplexToSmallRelative' N U V hU hV
  (TauCeti.CochainComplex.moduleCatHomologyMap₂ (relativeCupCochain μ U V)
    (d_relativeCupCochain μ U V) p q n h).compr₂
      (inv (homologyMap (directCochainComplexToSmallRelative N U V) n)).hom

/-- The relative cup product is characterized by its image in the cohomology of the cochains
vanishing on the simplices of `U` and of `V`: the class of the cup product of representing
cocycles. -/
@[simp]
lemma homologyMap_directCochainComplexToSmallRelative_relativeCup (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    (homologyMap (directCochainComplexToSmallRelative N U V) n).hom
        (relativeCup μ hU hV p q n h x y) =
      TauCeti.CochainComplex.moduleCatHomologyMap₂ (relativeCupCochain μ U V)
        (d_relativeCupCochain μ U V) p q n h x y := by
  have := quasiIso_directCochainComplexToSmallRelative' N U V hU hV
  simp [relativeCup]

/-- **The relative cup product in absolute cohomology**: the image of `x ⌣ y` under
`Hⁿ(X, U ∪ V; N) ⟶ Hⁿ(X; N)` is the cup product of the images of `x` and `y`. -/
@[simp]
theorem directCohomologyπ_relativeCup (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    ((TopPair.ofSubset (U ∪ V)).directCohomologyπ N n).hom (relativeCup μ hU hV p q n h x y) =
      cup μ p q n h (((TopPair.ofSubset U).directCohomologyπ L p).hom x)
        (((TopPair.ofSubset V).directCohomologyπ K q).hom y) := by
  -- The map to absolute cohomology factors through the cochains vanishing on `U` and on `V`.
  have hπ : (TopPair.ofSubset (U ∪ V)).directCohomologyπ N n =
      homologyMap (directCochainComplexToSmallRelative N U V) n ≫
        homologyMap (smallRelativeCochainComplexι N U V) n := by
    rw [← homologyMap_comp, directCochainComplexToSmallRelative_smallRelativeCochainComplexι]
  rw [hπ, ModuleCat.comp_apply, homologyMap_directCochainComplexToSmallRelative_relativeCup,
    cup_eq_moduleCatHomologyMap₂]
  exact TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (smallRelativeCochainComplexι_f_relativeCupCochain μ U V) p q n h x y

include hU hV in
/-- The cup product of a class of `Hᵖ(X; L)` coming from `Hᵖ(X, U; L)` and a class of `H^q(X; K)`
coming from `H^q(X, V; K)`, for subsets `U` and `V` open in `U ∪ V`, comes from
`Hⁿ(X, U ∪ V; N)`: it is the image of their relative cup product. -/
theorem cup_mem_range_directCohomologyπ {p q n : ℕ} (h : p + q = n) {α : L.cohomology p}
    {β : K.cohomology q} (hα : α ∈ Set.range ((TopPair.ofSubset U).directCohomologyπ L p).hom)
    (hβ : β ∈ Set.range ((TopPair.ofSubset V).directCohomologyπ K q).hom) :
    cup μ p q n h α β ∈ Set.range ((TopPair.ofSubset (U ∪ V)).directCohomologyπ N n).hom := by
  obtain ⟨x, rfl⟩ := hα
  obtain ⟨y, rfl⟩ := hβ
  exact ⟨_, directCohomologyπ_relativeCup μ hU hV p q n h x y⟩

/-- **Classes vanishing on the two sets of an open cover have zero cup product.** If `α ∈ Hᵖ(X; L)`
restricts to `0` on an open set `U` and `β ∈ H^q(X; K)` restricts to `0` on an open set `V`, with
`U ∪ V = X`, then `α ⌣ β = 0`: by the long exact sequences of the pairs, `α` and `β` come from
`Hᵖ(X, U; L)` and `H^q(X, V; K)`, so `α ⌣ β` comes from `Hⁿ(X, U ∪ V; N) = Hⁿ(X, X; N)`, whose
image in `Hⁿ(X; N)` is `0`. -/
theorem cup_eq_zero_of_union_eq_univ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {p q n : ℕ} (h : p + q = n) {α : L.cohomology p} {β : K.cohomology q}
    (hα : (cohomologyPullback (TopPair.ofSubset U).map L p).hom α = 0)
    (hβ : (cohomologyPullback (TopPair.ofSubset V).map K q).hom β = 0) :
    cup μ p q n h α β = 0 := by
  obtain ⟨z, hz⟩ := cup_mem_range_directCohomologyπ μ
    (hU.preimage continuous_subtypeVal) (hV.preimage continuous_subtypeVal) h
    ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
      ((TopPair.ofSubset U).directCohomology_exact_space L p) hα)
    ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
      ((TopPair.ofSubset V).directCohomology_exact_space K q) hβ)
  rw [← hz, TopPair.directCohomologyπ_ofSubset_eq_zero_of_eq_univ N hUV, ModuleCat.hom_zero,
    LinearMap.zero_apply]

end Cohomology

section Coefficients

variable {L K L' K' N N' : LocalCoefficientSystem.{max v w, v, max v w} R X} (U V : Set X)
  {μ : L ⊗ K ⟶ N} {μ' : L' ⊗ K' ⟶ N'} {η : L ⟶ L'} {θ : K ⟶ K'} {ζ : N ⟶ N'}

/-- **Naturality of the relative cup product of cochains in the coefficients**: for morphisms `η`,
`θ` and `ζ` of local systems compatible with the pairings, `μ ≫ ζ = (η ⊗ θ) ≫ μ'`, the image under
`ζ` of `a ⌣ b` is `η a ⌣ θ b`. -/
lemma smallRelativeCochainComplexCoefficientMap_f_relativeCupCochain
    (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ') (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplexCoefficientMap U V ζ).f n).hom
        (relativeCupCochain μ U V p q n h a b) =
      relativeCupCochain μ' U V p q n h
        (((TopPair.ofSubset U).directCochainComplexCoefficientMap η).f p a)
        (((TopPair.ofSubset V).directCochainComplexCoefficientMap θ).f q b) := by
  refine smallRelativeCochainComplexι_f_injective N' U V n ?_
  simp [cochainComplexCoefficientMap_f_cupCochain hμ]

/-- **Naturality of the relative cup product in the coefficients**: for morphisms `η`, `θ` and `ζ`
of local systems compatible with the pairings, `μ ≫ ζ = (η ⊗ θ) ≫ μ'`, the image under `ζ` of
`x ⌣ y` is `η x ⌣ θ y`. -/
theorem relativeCup_coefficient_naturality (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ')
    {U V : Set X} (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    ((TopPair.ofSubset (U ∪ V)).directCohomologyCoefficientMap ζ n).hom
        (relativeCup μ hU hV p q n h x y) =
      relativeCup μ' hU hV p q n h (((TopPair.ofSubset U).directCohomologyCoefficientMap η p).hom x)
        (((TopPair.ofSubset V).directCohomologyCoefficientMap θ q).hom y) := by
  have := quasiIso_directCochainComplexToSmallRelative' N' U V hU hV
  refine (ModuleCat.mono_iff_injective
    (homologyMap (directCochainComplexToSmallRelative N' U V) n)).1 inferInstance ?_
  -- The inclusion into the cochains vanishing on `U` and on `V` commutes with `ζ` in cohomology.
  have e := homologyMap_comp (directCochainComplexToSmallRelative N U V)
    (smallRelativeCochainComplexCoefficientMap U V ζ) n
  rw [directCochainComplexToSmallRelative_naturality, homologyMap_comp] at e
  rw [← ModuleCat.comp_apply, TopPair.directCohomologyCoefficientMap, e, ModuleCat.comp_apply,
    homologyMap_directCochainComplexToSmallRelative_relativeCup,
    homologyMap_directCochainComplexToSmallRelative_relativeCup]
  exact TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (smallRelativeCochainComplexCoefficientMap_f_relativeCupCochain U V hμ) p q n h x y

end Coefficients

end TauCeti.LocalCoefficientSystem
