/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.RingTheory.Regular.Category
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.Singular.Basic

/-!
# The coefficient long exact sequence in singular homology

Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short exact sequence of coefficients in an abelian category `C`
with exact coproducts (`AB4`), for instance `ModuleCat k`. The singular `n`-chains of a space are a
coproduct of copies of the coefficient object, one for each singular `n`-simplex, so they give a
short exact sequence of singular chain complexes

`0 ⟶ C(X; M₁) ⟶ C(X; M₂) ⟶ C(X; M₃) ⟶ 0`

(`TopCat.shortExact_singularChainComplexCoefficientShortComplex`). Its connecting morphism is the
**Bockstein homomorphism** `Hₙ(X; M₃) ⟶ Hₘ(X; M₁)`, for `m + 1 = n`
(`TopCat.singularHomologyBockstein`), and its long exact homology sequence is the coefficient long
exact sequence

`⋯ ⟶ Hₙ(X; M₁) ⟶ Hₙ(X; M₂) ⟶ Hₙ(X; M₃) ⟶ Hₙ₋₁(X; M₁) ⟶ ⋯`,

whose maps between homology groups of the same degree are induced by the coefficient maps. The
Bockstein homomorphism is natural in continuous maps and in morphisms of short exact sequences of
coefficients.

For `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2 ⟶ 0`, with first map multiplication by two, this is the sequence relating
integral and mod-two homology; see `TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo`.
The cohomological counterpart is `TopCat.singularCohomologyBockstein`.

Singular homology is linear in the coefficient map
(`AlgebraicTopology.singularHomologyFunctor_linear`). So for an element `r` of a commutative ring
that is regular on a module `M`, the Bockstein homomorphism `Hₙ(X; M/rM) ⟶ Hₘ(X; M)` of the
sequence `0 ⟶ M ⟶ M ⟶ M/rM ⟶ 0`, with first map multiplication by `r`, takes values in the classes
killed by `r` (`TopCat.smul_singularHomologyBockstein_smulShortComplex_eq_zero`).

## Main declarations

* `TopCat.singularChainComplexCoefficientShortComplex` and
  `TopCat.shortExact_singularChainComplexCoefficientShortComplex`: the short exact sequence of
  singular chain complexes induced by a short exact sequence of coefficients.
* `TopCat.singularHomologyBockstein`: the Bockstein homomorphism `Hₙ(X; M₃) ⟶ Hₘ(X; M₁)`.
* `TopCat.singularHomology_exact_coefficient₁`, `TopCat.singularHomology_exact_coefficient₂`,
  `TopCat.singularHomology_exact_coefficient₃`: exactness at the three kinds of terms.
* `TopCat.singularHomologyBockstein_naturality`,
  `TopCat.singularHomologyBockstein_naturality_coefficients`: naturality.
* `TopCat.smul_singularHomologyBockstein_smulShortComplex_eq_zero`: the Bockstein homomorphism of
  multiplication by `r` is killed by `r`.
* `TopCat.singularHomologyBocksteinOfRegular`: the Bockstein homomorphism of a regular element as a
  linear map; it vanishes exactly on the reductions of classes with coefficients in `M`
  (`TopCat.singularHomologyBocksteinOfRegular_eq_zero_iff`) and is natural in the space
  (`TopCat.singularHomologyFunctor_map_singularHomologyBocksteinOfRegular`).
* `TopCat.singularHomologyBocksteinOfRegular_eq_δ`: the same homomorphism as the connecting map of a
  sequence of singular chain complexes whose first map is multiplication by `r`
  (`TopCat.singularChainComplexCoefficientShortComplex_smulShortComplex_f`).
* `TopCat.exact_singularHomologyBocksteinOfRegular_lsmul` and
  `TopCat.exact_lsmul_singularHomologyReduction`: exactness on both sides of multiplication by a
  regular element `r` on `Hₙ(X; M)`.
* `TopCat.singularHomologyBocksteinPow`: the Bockstein homomorphism `Hₙ₊₁(X; M/ϖ^s M) → Hₙ(X; M)` of
  a power of a regular element.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.E (Bockstein homomorphisms) and Section 2.1, Theorem 2.16 (the long exact sequence
  of a short exact sequence of chain complexes).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- The sequence of singular chain complexes `C(X; S.X₁) ⟶ C(X; S.X₂) ⟶ C(X; S.X₃)` induced by a
short complex `S` of coefficients: its maps are the chain maps induced by the maps of `S`. -/
abbrev singularChainComplexCoefficientShortComplex (X : TopCat.{w}) (S : ShortComplex C) :
    ShortComplex (ChainComplex C ℕ) :=
  S.map ((singularChainComplexFunctor C).flip.obj X)

/-- The morphism from the coefficient chain sequence of `X` to that of `Y` induced by a continuous
map `f : X ⟶ Y`: its components are the chain maps induced by `f`. -/
abbrev singularChainComplexCoefficientShortComplexMap {X Y : TopCat.{w}} (f : X ⟶ Y)
    (S : ShortComplex C) :
    X.singularChainComplexCoefficientShortComplex S ⟶
      Y.singularChainComplexCoefficientShortComplex S :=
  S.mapNatTrans ((singularChainComplexFunctor C).flip.map f)

variable [AB4OfSize.{w} C]

/-- A short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of coefficients induces a short exact sequence
`0 ⟶ C(X; M₁) ⟶ C(X; M₂) ⟶ C(X; M₃) ⟶ 0` of singular chain complexes. -/
lemma shortExact_singularChainComplexCoefficientShortComplex (X : TopCat.{w})
    {S : ShortComplex C} (hS : S.ShortExact) :
    (X.singularChainComplexCoefficientShortComplex S).ShortExact :=
  hS.map_simplicialChains (toSSet.obj X)

variable [CategoryWithHomology C]

/-- The Bockstein homomorphism `Hₙ(X; M₃) ⟶ Hₘ(X; M₁)`, for `m + 1 = n`, of a short exact sequence
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of coefficients: the connecting morphism of the long exact homology
sequence of the short exact sequence of singular chain complexes. -/
def singularHomologyBockstein (X : TopCat.{w}) {S : ShortComplex C} (hS : S.ShortExact)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    ((singularHomologyFunctor C n).obj S.X₃).obj X ⟶
      ((singularHomologyFunctor C m).obj S.X₁).obj X :=
  (X.shortExact_singularChainComplexCoefficientShortComplex hS).δ n m (by simpa)

/-- The Bockstein homomorphism is, by definition, the connecting morphism of the short exact
sequence `0 ⟶ C(X; M₁) ⟶ C(X; M₂) ⟶ C(X; M₃) ⟶ 0` of singular chain complexes. -/
lemma singularHomologyBockstein_eq_δ (X : TopCat.{w}) {S : ShortComplex C} (hS : S.ShortExact)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    X.singularHomologyBockstein hS n m h =
      (X.shortExact_singularChainComplexCoefficientShortComplex hS).δ n m (by simpa) :=
  (rfl)

section Exactness

variable (X : TopCat.{w}) {S : ShortComplex C} (hS : S.ShortExact)

@[reassoc (attr := simp)]
lemma comp_singularHomologyBockstein (n m : ℕ) (h : m + 1 = n := by lia) :
    ((singularHomologyFunctor C n).map S.g).app X ≫ X.singularHomologyBockstein hS n m h = 0 :=
  (X.shortExact_singularChainComplexCoefficientShortComplex hS).comp_δ n m (by simpa)

@[reassoc (attr := simp)]
lemma singularHomologyBockstein_comp (n m : ℕ) (h : m + 1 = n := by lia) :
    X.singularHomologyBockstein hS n m h ≫ ((singularHomologyFunctor C m).map S.f).app X = 0 :=
  (X.shortExact_singularChainComplexCoefficientShortComplex hS).δ_comp n m (by simpa)

/-- Exactness at `Hₘ(X; M₁)`: `Hₙ(X; M₃) ⟶ Hₘ(X; M₁) ⟶ Hₘ(X; M₂)` is exact for `m + 1 = n`. -/
lemma singularHomology_exact_coefficient₁ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (X.singularHomologyBockstein_comp hS n m h)).Exact :=
  (X.shortExact_singularChainComplexCoefficientShortComplex hS).homology_exact₁ n m (by simpa)

include hS in
/-- Exactness at `Hₙ(X; M₂)`: `Hₙ(X; M₁) ⟶ Hₙ(X; M₂) ⟶ Hₙ(X; M₃)` is exact. -/
lemma singularHomology_exact_coefficient₂ (n : ℕ) :
    ((X.singularChainComplexCoefficientShortComplex S).map
      (HomologicalComplex.homologyFunctor _ _ n)).Exact :=
  (X.shortExact_singularChainComplexCoefficientShortComplex hS).homology_exact₂ n

/-- Exactness at `Hₙ(X; M₃)`: `Hₙ(X; M₂) ⟶ Hₙ(X; M₃) ⟶ Hₘ(X; M₁)` is exact for `m + 1 = n`. -/
lemma singularHomology_exact_coefficient₃ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (X.comp_singularHomologyBockstein hS n m h)).Exact :=
  (X.shortExact_singularChainComplexCoefficientShortComplex hS).homology_exact₃ n m (by simpa)

end Exactness

section Naturality

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- The Bockstein homomorphism is natural in the space: for a continuous map `f : X ⟶ Y`, following
`Hₙ(X; M₃) ⟶ Hₘ(X; M₁)` by the map induced by `f` agrees with following the map induced by `f` by
`Hₙ(Y; M₃) ⟶ Hₘ(Y; M₁)`. -/
@[reassoc]
lemma singularHomologyBockstein_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    X.singularHomologyBockstein hS n m h ≫ ((singularHomologyFunctor C m).obj S.X₁).map f =
      ((singularHomologyFunctor C n).obj S.X₃).map f ≫ Y.singularHomologyBockstein hS n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    (singularChainComplexCoefficientShortComplexMap f S)
    (X.shortExact_singularChainComplexCoefficientShortComplex hS)
    (Y.shortExact_singularChainComplexCoefficientShortComplex hS) n m (by simpa)

/-- The Bockstein homomorphism is natural in the short exact sequence of coefficients: a morphism
`φ : S ⟶ S'` of short exact sequences of coefficients commutes with the Bockstein homomorphisms of
`S` and `S'` and the maps on singular homology induced by its components. -/
@[reassoc]
lemma singularHomologyBockstein_naturality_coefficients (X : TopCat.{w}) {S' : ShortComplex C}
    (hS' : S'.ShortExact) (φ : S ⟶ S') (n m : ℕ) (h : m + 1 = n := by lia) :
    X.singularHomologyBockstein hS n m h ≫ ((singularHomologyFunctor C m).map φ.τ₁).app X =
      ((singularHomologyFunctor C n).map φ.τ₃).app X ≫
        X.singularHomologyBockstein hS' n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    (((singularChainComplexFunctor C).flip.obj X).mapShortComplex.map φ)
    (X.shortExact_singularChainComplexCoefficientShortComplex hS)
    (X.shortExact_singularChainComplexCoefficientShortComplex hS') n m (by simpa)

end Naturality

section Smul

/-- Multiplication by `r` on the coefficients `M` induces multiplication by `r` on the singular
chains `C(X; M)`. -/
lemma singularChainComplexCoefficientShortComplex_smulShortComplex_f {k : Type u} [CommRing k]
    (X : TopCat.{w}) (M : ModuleCat.{w} k) (r : k) :
    (X.singularChainComplexCoefficientShortComplex (M.smulShortComplex r)).f =
      r • 𝟙 ((toSSet.obj X).chainComplex M) := by
  have hf : (M.smulShortComplex r).f = r • 𝟙 M := M.smulShortComplex_f_eq_smul_id r
  -- the maps of the coefficient sequence are by definition those of `SSet.chainComplexFunctor`
  refine (congrArg (fun f ↦ ((SSet.chainComplexFunctor _).map f).app (toSSet.obj X)) hf).trans ?_
  rw [Functor.map_smul, NatTrans.app_smul]
  exact congrArg (r • ·) (NatTrans.congr_app ((SSet.chainComplexFunctor _).map_id M) _)

/-- For the coefficient sequence `0 ⟶ M ⟶ M ⟶ M/rM ⟶ 0`, the map `Hₙ(X; M) ⟶ Hₙ(X; M)` induced by
the first map is multiplication by `r`. -/
theorem singularHomologyFunctor_map_smulShortComplex_f_app {k : Type u} [CommRing k]
    (M : ModuleCat.{w} k) (r : k) (X : TopCat.{w}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).map (M.smulShortComplex r).f).app X =
      r • 𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj X) := by
  rw [ModuleCat.smulShortComplex_f_eq_smul_id, Functor.map_smul, NatTrans.app_smul]
  have hid : ((singularHomologyFunctor (ModuleCat.{w} k) n).map (𝟙 M)).app X = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  -- the first two objects of `M.smulShortComplex r` are `M` by definition
  exact congrArg (r • ·) hid

/-- The Bockstein homomorphism `Hₙ(X; M/rM) ⟶ Hₘ(X; M)` of `0 ⟶ M ⟶ M ⟶ M/rM ⟶ 0`, with first map
multiplication by an element `r` that is regular on `M`, takes values in the classes killed
by `r`. -/
@[simp]
theorem smul_singularHomologyBockstein_smulShortComplex_eq_zero {k : Type u} [CommRing k]
    {M : ModuleCat.{w} k} {r : k} (hr : IsSMulRegular M r) (X : TopCat.{w}) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    r • X.singularHomologyBockstein hr.smulShortComplex_shortExact n m h = 0 := by
  have hz := X.singularHomologyBockstein_comp hr.smulShortComplex_shortExact n m h
  rw [singularHomologyFunctor_map_smulShortComplex_f_app, Linear.comp_smul] at hz
  -- the first two objects of `M.smulShortComplex r` are `M` by definition
  exact (congrArg (r • ·) (Category.comp_id _)).symm.trans hz

end Smul

section Regular

variable {k : Type u} [CommRing k] {M : ModuleCat.{w} k} {r : k} (hr : IsSMulRegular M r)

open scoped Pointwise

/-- **The Bockstein homomorphism of a regular element** `r` of a module `M`,
`Hₙ(X; M/rM) → Hₘ(X; M)` for `m + 1 = n`, as a linear map: the connecting homomorphism of the
coefficient sequence `0 ⟶ M ⟶ M ⟶ M/rM ⟶ 0` whose first map is multiplication by `r`. For
`M = k = ℤ_p` and `r = p ^ s` it is the Bockstein homomorphism `Hₙ(X; ℤ/p^s) → Hₘ(X; ℤ_p)`. -/
def singularHomologyBocksteinOfRegular (X : TopCat.{w}) (n m : ℕ) (h : m + 1 = n := by lia) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k (QuotSMulTop r M))).obj X
      →ₗ[k] ((singularHomologyFunctor (ModuleCat.{w} k) m).obj M).obj X :=
  (X.singularHomologyBockstein hr.smulShortComplex_shortExact n m h).hom

/-- The Bockstein homomorphism of a regular element `r` is the linear map underlying the Bockstein
homomorphism `TopCat.singularHomologyBockstein` of `0 ⟶ M ⟶ M ⟶ M/rM ⟶ 0`. -/
lemma singularHomologyBocksteinOfRegular_def (X : TopCat.{w}) (n m : ℕ) (h : m + 1 = n := by lia) :
    X.singularHomologyBocksteinOfRegular hr n m h =
      (X.singularHomologyBockstein hr.smulShortComplex_shortExact n m h).hom :=
  (rfl)

/-- The Bockstein homomorphism of a regular element `r` is the connecting morphism of the short
exact sequence `0 ⟶ C(X; M) ⟶ C(X; M) ⟶ C(X; M/rM) ⟶ 0` of singular chain complexes, whose first
map is multiplication by `r`
(`TopCat.singularChainComplexCoefficientShortComplex_smulShortComplex_f`). -/
lemma singularHomologyBocksteinOfRegular_eq_δ (X : TopCat.{w}) (n m : ℕ) (h : m + 1 = n := by lia) :
    X.singularHomologyBocksteinOfRegular hr n m h =
      ((X.shortExact_singularChainComplexCoefficientShortComplex hr.smulShortComplex_shortExact).δ
        n m (by simpa)).hom :=
  (singularHomologyBocksteinOfRegular_def hr X n m h).trans
    (congrArg ModuleCat.Hom.hom (singularHomologyBockstein_eq_δ X _ n m h))

/-- The Bockstein homomorphism `Hₙ₊₁(X; M/ϖ^s M) → Hₙ(X; M)` of the power `ϖ ^ s` of an element `ϖ`
that is regular on `M`. -/
abbrev singularHomologyBocksteinPow {ϖ : k} (hϖ : IsSMulRegular M ϖ) (X : TopCat.{w}) (s n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
        (ModuleCat.of k (QuotSMulTop (ϖ ^ s) M))).obj X →ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj X :=
  X.singularHomologyBocksteinOfRegular (hϖ.pow s) (n + 1) n rfl

/-- The reduction `Hₙ(X; M) → Hₙ(X; M/rM)` of coefficients. -/
abbrev singularHomologyReduction (X : TopCat.{w}) (M : ModuleCat.{w} k) (r : k) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj X →ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
        (ModuleCat.of k (QuotSMulTop r M))).obj X :=
  (((singularHomologyFunctor (ModuleCat.{w} k) n).map (M.smulShortComplex r).g).app X).hom

/-- The Bockstein homomorphism of a regular element `r` takes values in the classes killed
by `r`. -/
@[simp]
theorem smul_singularHomologyBocksteinOfRegular_eq_zero (X : TopCat.{w}) (n m : ℕ) (h : m + 1 = n)
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k (QuotSMulTop r M))).obj X) :
    r • X.singularHomologyBocksteinOfRegular hr n m h y = 0 := by
  rw [singularHomologyBocksteinOfRegular_def hr X n m h, ← LinearMap.smul_apply,
    ← ModuleCat.hom_smul]
  -- the third object of `M.smulShortComplex r` is `M/rM` by definition
  exact ConcreteCategory.congr_hom
    (smul_singularHomologyBockstein_smulShortComplex_eq_zero hr X n m h) y

/-- The values of the Bockstein homomorphism of a regular element `r` are `r`-torsion classes. -/
theorem singularHomologyBocksteinOfRegular_mem_torsionBy (X : TopCat.{w}) (n m : ℕ)
    (h : m + 1 = n) (y : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k (QuotSMulTop r M))).obj X) :
    X.singularHomologyBocksteinOfRegular hr n m h y ∈ Submodule.torsionBy k _ r :=
  (Submodule.mem_torsionBy_iff _ _).mpr
    (X.smul_singularHomologyBocksteinOfRegular_eq_zero hr n m h y)

/-- A linear map to a module without `r`-torsion vanishes on the values of the Bockstein
homomorphism of a regular element `r`, since `r` kills them. -/
theorem map_singularHomologyBocksteinOfRegular_eq_zero {N : Type*} [AddCommGroup N] [Module k N]
    (hN : IsSMulRegular N r) (X : TopCat.{w}) (n m : ℕ) (h : m + 1 = n)
    (φ : ((singularHomologyFunctor (ModuleCat.{w} k) m).obj M).obj X →ₗ[k] N)
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k (QuotSMulTop r M))).obj X) :
    φ (X.singularHomologyBocksteinOfRegular hr n m h y) = 0 :=
  IsSMulRegular.right_eq_zero_of_smul hN <| by
    rw [← map_smul, smul_singularHomologyBocksteinOfRegular_eq_zero, map_zero]

/-- The Bockstein homomorphism of a regular element `r` vanishes exactly on the reductions of
classes with coefficients in `M`. -/
theorem singularHomologyBocksteinOfRegular_eq_zero_iff (X : TopCat.{w}) (n m : ℕ) (h : m + 1 = n)
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k (QuotSMulTop r M))).obj X) :
    X.singularHomologyBocksteinOfRegular hr n m h y = 0 ↔
      ∃ x, X.singularHomologyReduction M r n x = y := by
  rw [singularHomologyBocksteinOfRegular_def hr X n m h]
  -- the last two objects of `M.smulShortComplex r` are `M` and `M/rM` by definition
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (X.singularHomology_exact_coefficient₃ hr.smulShortComplex_shortExact n m h) y

/-- The Bockstein homomorphism of a regular element `r` is zero on reductions. -/
@[simp]
theorem singularHomologyBocksteinOfRegular_singularHomologyReduction_eq_zero (X : TopCat.{w})
    (n m : ℕ) (h : m + 1 = n) (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj X) :
    X.singularHomologyBocksteinOfRegular hr n m h (X.singularHomologyReduction M r n x) = 0 :=
  (X.singularHomologyBocksteinOfRegular_eq_zero_iff hr n m h _).2 ⟨x, rfl⟩

/-- Exactness of `Hₙ(X; M/rM) → Hₘ(X; M) → Hₘ(X; M)`, for `m + 1 = n`: the classes killed by a
regular element `r` are the values of the Bockstein homomorphism. -/
theorem exact_singularHomologyBocksteinOfRegular_lsmul (X : TopCat.{w}) (n m : ℕ)
    (h : m + 1 = n) :
    Function.Exact (X.singularHomologyBocksteinOfRegular hr n m h)
      (LinearMap.lsmul k (((singularHomologyFunctor (ModuleCat.{w} k) m).obj M).obj X) r) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (X.singularHomology_exact_coefficient₁ hr.smulShortComplex_shortExact n m h)
  intro x
  rw [singularHomologyBocksteinOfRegular_def hr X n m h]
  -- the first two objects of `M.smulShortComplex r` are `M` by definition
  exact (iff_of_eq (congrArg (· = 0) (ConcreteCategory.congr_hom
    (singularHomologyFunctor_map_smulShortComplex_f_app M r X m) x))).symm.trans (hex x)

include hr in
/-- Exactness of `Hₙ(X; M) → Hₙ(X; M) → Hₙ(X; M/rM)`: for a regular element `r`, a class reduces to
zero modulo `r` exactly when it is `r` times a class. -/
theorem exact_lsmul_singularHomologyReduction (X : TopCat.{w}) (n : ℕ) :
    Function.Exact
      (LinearMap.lsmul k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj X) r)
      (X.singularHomologyReduction M r n) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (X.singularHomology_exact_coefficient₂ hr.smulShortComplex_shortExact n)
  intro x
  -- the first two objects of `M.smulShortComplex r` are `M` by definition
  exact (hex x).trans (exists_congr fun y ↦ iff_of_eq (congrArg (· = x) (ConcreteCategory.congr_hom
    (singularHomologyFunctor_map_smulShortComplex_f_app M r X n) y)))

/-- **Naturality of the reduction of coefficients** `Hₙ(X; M) → Hₙ(X; M/rM)` in the space. -/
theorem singularHomologyFunctor_map_singularHomologyReduction {X Y : TopCat.{w}} (f : X ⟶ Y)
    (M : ModuleCat.{w} k) (r : k) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj X) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k (QuotSMulTop r M))).map f
        (X.singularHomologyReduction M r n x) =
      Y.singularHomologyReduction M r n
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map f x) :=
  -- the last two objects of `M.smulShortComplex r` are `M` and `M/rM` by definition
  (ConcreteCategory.congr_hom (((singularHomologyFunctor (ModuleCat.{w} k) n).map
    (M.smulShortComplex r).g).naturality f) x).symm

/-- **Naturality of the Bockstein homomorphism of a regular element** in the space:
`f_* (β y) = β (f_* y)` for a continuous map `f`. -/
theorem singularHomologyFunctor_map_singularHomologyBocksteinOfRegular {X Y : TopCat.{w}}
    (f : X ⟶ Y) (n m : ℕ) (h : m + 1 = n)
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k (QuotSMulTop r M))).obj X) :
    ((singularHomologyFunctor (ModuleCat.{w} k) m).obj M).map f
        (X.singularHomologyBocksteinOfRegular hr n m h y) =
      Y.singularHomologyBocksteinOfRegular hr n m h
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
          (ModuleCat.of k (QuotSMulTop r M))).map f y) := by
  rw [singularHomologyBocksteinOfRegular_def hr X n m h,
    singularHomologyBocksteinOfRegular_def hr Y n m h]
  -- the outer objects of `M.smulShortComplex r` are `M` and `M/rM` by definition
  exact ConcreteCategory.congr_hom
    (singularHomologyBockstein_naturality hr.smulShortComplex_shortExact f n m h) y

end Regular

end TopCat
