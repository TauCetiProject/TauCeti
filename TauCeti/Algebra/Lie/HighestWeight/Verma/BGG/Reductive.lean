/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Lie.HighestWeight.Verma.BGG
public import TauCeti.Algebra.Lie.HighestWeight.Verma.Reductive.RestrictScalars

/-!
# The Bernstein–Gelfand–Gelfand complex of a reductive Lie algebra

Let `L` be a finite-dimensional reductive Lie algebra over a field `K` of characteristic zero, such
as `gl n K`, so that `L = z(L) ⊕ [L, L]` and the derived ideal `[L, L]` has non-degenerate Killing
form. Fix a splitting Cartan subalgebra `H` of `[L, L]`, a base `b` of its root system, a dominant
integral weight `lam ∈ H^*`, balanced signs `ε` on the Bruhat graph and a central weight
`ζ ∈ z(L)^*`, so that `(ζ, lam)` is a weight of the Cartan subalgebra `z(L) ⊕ H` of `L`.

The Bernstein–Gelfand–Gelfand complex of `(ζ, lam)` is the complex of `U(L)`-modules with, in
degree `i`, the direct sum of the Verma modules `M(ζ, w·lam)` over the elements `w` of length `i` of
the Weyl group, augmented onto the irreducible quotient `L(ζ, lam)`. The dot action of the Weyl
group does not change the central weight, so the centre acts through `ζ` on every term.

It is not a second construction. It is the complex `TauCeti.IsDominantIntegral.bggComplex` of the
derived ideal with scalars restricted along the algebra homomorphism
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ : U(L) → U([L, L])`, which sends a central
element `z` to `ζ z`. Restriction of scalars along `centralWeightHom ζ` is the passage from a
`[L, L]`-module `M` to `TauCeti.WithCentralWeight ζ M`
(`TauCeti.WithCentralWeight.restrictScalarsIso`), so the terms are the direct sums of the Verma
modules `M(ζ, w·lam) = TauCeti.ReductiveVermaModule b ζ (w·lam)` and the augmentation lands in
`L(ζ, lam) = TauCeti.ReductiveIrreducibleQuotient b ζ lam`. Restriction of scalars does not change
the underlying maps, so the complex of `L` is exact in a degree exactly when the complex of the
derived ideal is (`TauCeti.IsDominantIntegral.exactAt_reductiveBGGComplex_iff`); in particular the
augmented complex is exact in degree zero.

## Main definitions

* `TauCeti.IsDominantIntegral.reductiveBGGComplex`: the complex of `U(L)`-modules, with its terms
  and differentials `TauCeti.IsDominantIntegral.reductiveBGGComplex_X` and
  `TauCeti.IsDominantIntegral.reductiveBGGComplex_d`.
* `TauCeti.IsDominantIntegral.reductiveBGGAugmentation`: its augmentation.
* `TauCeti.IsDominantIntegral.reductiveBGGComplexXIso`: its term of degree `i` is the direct sum of
  the `M(ζ, w·lam)` over the `w` of length `i`, with its values
  `TauCeti.IsDominantIntegral.reductiveBGGComplexXIso_hom_apply` and
  `TauCeti.IsDominantIntegral.reductiveBGGComplexXIso_inv_apply` on components.

The target of the augmentation is `L(ζ, lam)` by `TauCeti.reductiveIrreducibleQuotientIso`.

## Main results

* `TauCeti.IsDominantIntegral.exactAt_reductiveBGGComplex_iff`: the complex of `L` is exact in a
  degree exactly when the complex of `[L, L]` is.
* `TauCeti.IsDominantIntegral.exact_reductiveBGGComplex_d_reductiveBGGAugmentation` and
  `TauCeti.IsDominantIntegral.surjective_reductiveBGGAugmentation`: **the augmented complex is exact
  in degree zero**.
* `TauCeti.IsDominantIntegral.reductiveBGGComplex_ι_center_smul`: the centre acts through `ζ` on
  every term.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§1.1–1.3 and 6.1–6.3.
* S. Orlik and M. Strauch, *On Jordan–Hölder series of some locally analytic representations*,
  J. Amer. Math. Soc. 28 (2015), §2.5.
-/

public section

namespace TauCeti

open CategoryTheory LieAlgebra _root_.LieModule Module TauCeti.UniversalEnvelopingAlgebra
open scoped DirectSum

universe u v

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]
  {H : LieSubalgebra K (derivedSeries K L 1)} [H.IsCartanSubalgebra]
  [IsTriangularizable K H (derivedSeries K L 1)]
  {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} (ζ : Dual K (center K L))

local notation "UL" => _root_.UniversalEnvelopingAlgebra K L
local notation "UD" => _root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)

/-! ### The complex -/

variable {ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ}

/-- **The Bernstein–Gelfand–Gelfand complex of a reductive Lie algebra**, for `lam` dominant
integral, a central weight `ζ` and balanced signs `ε`: the complex of `U(L)`-modules obtained from
the complex `TauCeti.IsDominantIntegral.bggComplex` of the derived ideal by restriction of scalars
along `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`. In degree `i` it is the direct sum of
the Verma modules `M(ζ, w·lam)` over the elements `w` of length `i` of the Weyl group
(`TauCeti.IsDominantIntegral.reductiveBGGComplexXIso`). -/
noncomputable def IsDominantIntegral.reductiveBGGComplex (hlam : IsDominantIntegral b lam)
    (ζ : Dual K (center K L))
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) :
    ChainComplex (ModuleCat.{max u v} UL) ℕ :=
  ((ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD)).mapHomologicalComplex
    _).obj (hlam.bggComplex hε)

variable {ζ}

/-- The terms of the BGG complex of `L` are those of the derived ideal with scalars restricted along
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`. -/
@[simp]
theorem IsDominantIntegral.reductiveBGGComplex_X (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i : ℕ) :
    (hlam.reductiveBGGComplex ζ hε).X i =
      (ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD)).obj
        ((hlam.bggComplex hε).X i) :=
  (rfl)

/-- The differentials of the BGG complex of `L` are those of the derived ideal, with scalars
restricted along `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`, between the terms of
`TauCeti.IsDominantIntegral.reductiveBGGComplex_X`. -/
theorem IsDominantIntegral.reductiveBGGComplex_d (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i j : ℕ) :
    (hlam.reductiveBGGComplex ζ hε).d i j = eqToHom (hlam.reductiveBGGComplex_X hε i) ≫
      (ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD)).map
        ((hlam.bggComplex hε).d i j) ≫ eqToHom (hlam.reductiveBGGComplex_X hε j).symm :=
  (conj_eqToHom_iff_heq _ _ (hlam.reductiveBGGComplex_X hε i) (hlam.reductiveBGGComplex_X hε j)).mpr
    (heq_of_eq (by simp only [reductiveBGGComplex, Functor.mapHomologicalComplex_obj_d]))

/-- **The BGG complex of `L` is exact in a degree exactly when the BGG complex of the derived ideal
is**, since restriction of scalars does not change the underlying maps. -/
theorem IsDominantIntegral.exactAt_reductiveBGGComplex_iff (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i : ℕ) :
    (hlam.reductiveBGGComplex ζ hε).ExactAt i ↔ (hlam.bggComplex hε).ExactAt i := by
  -- The short complex at `i` of a complex mapped by a functor is, by definition, the image under
  -- that functor of the short complex at `i`.
  unfold reductiveBGGComplex
  exact ((hlam.bggComplex hε).sc i).exact_map_iff_of_faithful
    (ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD))

/-- **The centre acts through `ζ` on every term of the BGG complex of `L`**: a central element `z`
acts as the scalar `ζ z`. -/
theorem IsDominantIntegral.reductiveBGGComplex_ι_center_smul (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) {i : ℕ}
    (z : center K L) (x : (hlam.reductiveBGGComplex ζ hε).X i) :
    (_root_.UniversalEnvelopingAlgebra.ι K (z : L) : UL) • x = algebraMap K UL (ζ z) • x :=
  restrictScalars_centralWeightHom_ι_center_smul ζ z x

/-- **The term of degree `i` of the BGG complex of `L` is the direct sum of the Verma modules
`M(ζ, w·lam)`** over the elements `w` of length `i` of the Weyl group, for the canonical
`U(L)`-module structures of the `M(ζ, w·lam)`. -/
noncomputable def IsDominantIntegral.reductiveBGGComplexXIso (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i : ℕ) :
    letI (μ : Dual K H) := asModule K L (ReductiveVermaModule b ζ μ)
    (hlam.reductiveBGGComplex ζ hε).X i ≅
      ModuleCat.of UL (⨁ w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i},
        ReductiveVermaModule b ζ (dotAction (IsKilling.rootSystem H) b w lam)) :=
  (ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD)).mapIso
      (eqToIso (hlam.bggComplex_X hε i)) ≪≫
    WithCentralWeight.restrictScalarsDirectSumIso ζ _ fun _ ↦ cyclicModule_ι_smul _

/-- `TauCeti.IsDominantIntegral.reductiveBGGComplexXIso` is `TauCeti.WithCentralWeight.of` on each
component, after the identifications `TauCeti.IsDominantIntegral.reductiveBGGComplex_X` and
`TauCeti.IsDominantIntegral.bggComplex_X` of the terms. -/
@[simp]
theorem IsDominantIntegral.reductiveBGGComplexXIso_hom_apply (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i : ℕ)
    (x : (hlam.reductiveBGGComplex ζ hε).X i)
    (w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i}) :
    letI (μ : Dual K H) := asModule K L (ReductiveVermaModule b ζ μ)
    (hlam.reductiveBGGComplexXIso hε i).hom x w =
      WithCentralWeight.of ζ ((eqToHom (hlam.bggComplex_X hε i)).hom
        ((eqToHom (hlam.reductiveBGGComplex_X hε i)).hom x) w) := by
  -- The term of `reductiveBGGComplex` is the restriction of scalars of the term of `bggComplex`, so
  -- its `eqToHom` is the identity, and restriction of scalars does not change the underlying map of
  -- the `eqToHom` of `bggComplex_X`.
  unfold reductiveBGGComplexXIso reductiveBGGComplex
  exact WithCentralWeight.restrictScalarsDirectSumIso_hom_apply ζ _ _ _ w

/-- The inverse of `TauCeti.IsDominantIntegral.reductiveBGGComplexXIso` is the inverse of
`TauCeti.WithCentralWeight.of` on each component, after the identifications
`TauCeti.IsDominantIntegral.reductiveBGGComplex_X` and `TauCeti.IsDominantIntegral.bggComplex_X` of
the terms. -/
@[simp]
theorem IsDominantIntegral.reductiveBGGComplexXIso_inv_apply (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i : ℕ)
    (x : ⨁ w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i},
      ReductiveVermaModule b ζ (dotAction (IsKilling.rootSystem H) b w lam))
    (w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i}) :
    letI (μ : Dual K H) := asModule K L (ReductiveVermaModule b ζ μ)
    (eqToHom (hlam.bggComplex_X hε i)).hom ((eqToHom (hlam.reductiveBGGComplex_X hε i)).hom
        ((hlam.reductiveBGGComplexXIso hε i).inv x)) w =
      (WithCentralWeight.of ζ).symm (x w) := by
  let (μ : Dual K H) := asModule K L (ReductiveVermaModule b ζ μ)
  rw [LinearEquiv.eq_symm_apply, ← hlam.reductiveBGGComplexXIso_hom_apply hε i,
    Iso.inv_hom_id_apply]

/-! ### The augmentation -/

/-- **The augmentation of the BGG complex of `L`**, from its term of degree zero onto `L(lam)` with
scalars restricted along `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`, which is
`L(ζ, lam)` (`TauCeti.reductiveIrreducibleQuotientIso`): the augmentation
`TauCeti.IsDominantIntegral.bggAugmentation` of the derived ideal, with scalars restricted. -/
noncomputable def IsDominantIntegral.reductiveBGGAugmentation (hlam : IsDominantIntegral b lam)
    (ζ : Dual K (center K L))
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) :
    (hlam.reductiveBGGComplex ζ hε).X 0 ⟶
      (ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD)).obj
        (ModuleCat.of UD (irreducibleQuotient b lam)) :=
  (ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD)).map
    (hlam.bggAugmentation hε)

/-- The augmentation of the BGG complex of `L` is that of the derived ideal, with scalars
restricted along `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`, on the term of
`TauCeti.IsDominantIntegral.reductiveBGGComplex_X`. -/
theorem IsDominantIntegral.reductiveBGGAugmentation_eq (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) :
    hlam.reductiveBGGAugmentation ζ hε = eqToHom (hlam.reductiveBGGComplex_X hε 0) ≫
      (ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD)).map
        (hlam.bggAugmentation hε) :=
  eq_of_heq ((heq_of_eq (by rw [reductiveBGGAugmentation])).trans
    (eqToHom_comp_heq _ (hlam.reductiveBGGComplex_X hε 0)).symm)

/-- The augmentation of the BGG complex of `L` vanishes on the image of the differential out of
degree one, so that the augmented complex `ChainComplex.augment` can be formed. -/
@[reassoc (attr := simp)]
theorem IsDominantIntegral.reductiveBGGComplex_d_comp_reductiveBGGAugmentation
    (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) :
    (hlam.reductiveBGGComplex ζ hε).d 1 0 ≫ hlam.reductiveBGGAugmentation ζ hε = 0 := by
  unfold reductiveBGGComplex reductiveBGGAugmentation
  simp only [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp,
    bggComplex_d_comp_bggAugmentation, Functor.map_zero]

/-- **The augmented BGG complex of `L` is exact in degree zero**: for `lam` dominant integral, the
kernel of the augmentation onto `L(ζ, lam)` is the image of the differential out of degree one. -/
theorem IsDominantIntegral.exact_reductiveBGGComplex_d_reductiveBGGAugmentation
    (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) :
    Function.Exact ((hlam.reductiveBGGComplex ζ hε).d 1 0).hom
      (hlam.reductiveBGGAugmentation ζ hε).hom := by
  -- Restriction of scalars does not change the underlying functions.
  unfold reductiveBGGComplex reductiveBGGAugmentation
  exact hlam.exact_bggComplex_d_bggAugmentation hε

/-- The augmentation of the BGG complex of `L` is surjective. -/
theorem IsDominantIntegral.surjective_reductiveBGGAugmentation (hlam : IsDominantIntegral b lam)
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) :
    Function.Surjective (hlam.reductiveBGGAugmentation ζ hε).hom := by
  -- Restriction of scalars does not change the underlying function.
  unfold reductiveBGGAugmentation
  exact hlam.surjective_bggAugmentation hε

end TauCeti
