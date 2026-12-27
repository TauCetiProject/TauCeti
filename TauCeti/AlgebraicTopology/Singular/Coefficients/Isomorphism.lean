/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Module.Torsion.Domain
import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange
import TauCeti.RingTheory.QuotSMulTop

/-!
# Isomorphisms on homology and change of coefficients

Let `f : X ⟶ Y` be a continuous map. This file compares the statements that `f` induces isomorphisms
on singular homology for different coefficients.

**From universal coefficients to all others.** If `f` induces isomorphisms on `H_*(-; M)` in all
degrees, for a projective coefficient object `M`, then it does so on `H_*(-; F M)` for every
additive functor `F` that preserves coproducts
(`CategoryTheory.Functor.isIso_singularHomologyMap_obj`): the chain map induced by `f` is a
quasi-isomorphism of complexes of projective objects, so a homotopy equivalence, and `F` preserves
homotopy equivalences. In particular isomorphisms on `H_*(-; R)` give isomorphisms on `H_*(-; S)`
for every ring homomorphism `R → S` (`RingHom.isIso_singularHomologyMap`).

**From fields to the integers.** Let `R` be a unique factorization domain with fraction field `K`,
or more generally a commutative ring with unique factorization and its total ring of fractions. Then
`f` induces isomorphisms on `H_*(-; R)` if and only if it does so on `H_*(-; K)` and on
`H_*(-; R/(p))` for every prime element `p`
(`TopCat.isIso_singularHomologyMap_iff_isFractionRing_and_quotient_prime`). For `R = ℤ` the fields
`ℚ` and `𝔽_p` can be replaced by any commutative ring of characteristic zero and any commutative
rings of characteristic `p`, one for each prime `p`
(`TopCat.isIso_singularHomologyMap_iff_charZero_and_charP`). So the homology of a space with field
coefficients, which is often easier to compute because the Künneth formula has no `Tor` term,
detects integral homology isomorphisms.

An isomorphism on `Hₙ(-; R)` needs only a range of degrees: isomorphisms on `H_m(-; K)` for
`m = n, n + 1` and on `H_m(-; R/(p))` for `m = n, n + 1, n + 2` suffice
(`TopCat.isIso_singularHomologyMap_of_isFractionRing_of_quotient_prime`).

## Proof

Isomorphisms on `Hₙ(-; K)` make the kernel and the cokernel of `Hₙ(f; R)` torsion modules. The
coefficient sequence `0 ⟶ R ⟶ R ⟶ R/(p) ⟶ 0` gives a ladder

```text
Hₙ₊₁(X; R) ⟶ Hₙ₊₁(X; R/(p)) ⟶ Hₙ(X; R) --p--> Hₙ(X; R) ⟶ Hₙ(X; R/(p))
     |              |              |              |              |
Hₙ₊₁(Y; R) ⟶ Hₙ₊₁(Y; R/(p)) ⟶ Hₙ(Y; R) --p--> Hₙ(Y; R) ⟶ Hₙ(Y; R/(p))
```

for `p` regular on `R`, in which a diagram chase shows that `p` is regular on the cokernel of
`Hₙ(f; R)` (`IsSMulRegular.mem_range_singularHomologyMap_of_smul_mem`). So this cokernel is
torsion-free, hence zero, and `Hₙ(f; R)` is onto, for every `n`. Using this in degree `n + 1`, a
second chase shows that `p` is regular on the kernel of `Hₙ(f; R)`
(`IsSMulRegular.eq_zero_of_singularHomologyMap_eq_zero`), which therefore vanishes as well.

## Main results

* `CategoryTheory.Functor.isIso_singularHomologyMap_obj`, `RingHom.isIso_singularHomologyMap`:
  isomorphisms on homology are preserved by changes of coefficients.
* `TopCat.isIso_singularHomologyMap_iff_isFractionRing_and_quotient_prime`: detection of
  isomorphisms on `H_*(-; R)` by the fraction field and the quotients by prime elements.
* `TopCat.isIso_singularHomologyMap_iff_charZero_and_charP`,
  `TopCat.isIso_singularHomologyMap_iff_forall_field`: **homology with field coefficients detects
  integral homology isomorphisms**.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A, Corollary 3A.7.
-/

public section

open CategoryTheory Limits AlgebraicTopology TensorProduct

universe w v v' u u'

/-! ### Changes of coefficients preserve isomorphisms on homology -/

/-- **Changes of coefficients preserve isomorphisms on homology.** If a continuous map `f` induces
isomorphisms on singular homology with coefficients in a projective object `M` in all degrees, then
it does so with coefficients in `F M`, for every additive functor `F` that preserves coproducts.
Since `F` need not be exact, an isomorphism on `Hₙ(-; M)` for a single `n` does not give one on
`Hₙ(-; F M)`. -/
theorem CategoryTheory.Functor.isIso_singularHomologyMap_obj {C : Type u} [Category.{v} C]
    [Abelian C] [HasCoproducts.{w} C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [CategoryWithHomology D] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
    [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] {M : C} [Projective M]
    {X Y : TopCat.{w}} {f : X ⟶ Y}
    (h : ∀ n, IsIso (((singularHomologyFunctor C n).obj M).map f)) (n : ℕ) :
    IsIso (((singularHomologyFunctor D n).obj (F.obj M)).map f) := by
  let φ := ((singularChainComplexFunctor C).obj M).map f
  have (Z : TopCat.{w}) (m : ℕ) :
      Projective ((((singularChainComplexFunctor C).obj M).obj Z).X m) :=
    SSet.projective_chainComplex_X_of_projective (TopCat.toSSet.obj Z) M m
  -- `Hₘ(f; M)` is by definition the map induced on homology by the chain map `φ`
  have : QuasiIso φ := ⟨fun m ↦ (quasiIsoAt_iff_isIso_homologyMap φ m).2 (h m)⟩
  have h₁ : QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map φ) := by
    simpa using (F.mapHomotopyEquiv (HomotopyEquiv.ofQuasiIsoOfProjective φ)).quasiIso_hom
  have h₂ : QuasiIso (((singularChainComplexFunctor D).obj (F.obj M)).map f) := by
    rw [← NatIso.naturality_1 (F.singularChainComplexFunctorObjCompMapIso M) f, Functor.comp_map]
    infer_instance
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (h₂.quasiIsoAt n)

/-- If a continuous map induces isomorphisms on singular homology with coefficients in a commutative
ring `R` in all degrees, then it does so with coefficients in `S`, for every ring homomorphism
`R → S`. -/
theorem RingHom.isIso_singularHomologyMap {R S : Type w} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : TopCat.{w}} {f : X ⟶ Y}
    (h : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f))
    (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f) := by
  algebraize [φ]
  have : Projective (ModuleCat.of R R) := (IsProjective.iff_projective R).1 inferInstance
  -- the extension of scalars of `R` is `S ⊗[R] R ≅ S`
  let e : (ModuleCat.extendScalars.{w, w, w} (algebraMap R S)).obj (ModuleCat.of R R) ≅
      ModuleCat.of S S :=
    ModuleCat.extendScalarsAlgebraMapIso _ ≪≫
      (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso
  exact (NatIso.isIso_map_iff ((singularHomologyFunctor (ModuleCat.{w} S) n).mapIso e) f).1
    (Functor.isIso_singularHomologyMap_obj _ h n)

/-! ### Multiplication by a regular element on the kernel and the cokernel -/

section Regular

variable {k : Type u} [CommRing k] {M : ModuleCat.{w} k} {r : k} {X Y : TopCat.{w}} {f : X ⟶ Y}
  {n : ℕ}

/-- Let `r` be regular on `M`, and let `f` be onto on `Hₙ₊₁(-; M/rM)` and injective on
`Hₙ(-; M/rM)`. Then `r` is regular on the cokernel of `Hₙ(f; M)`: a class `y` lies in the image of
`f` as soon as `r • y` does. -/
theorem IsSMulRegular.mem_range_singularHomologyMap_of_smul_mem (hr : IsSMulRegular M r)
    (h₁ : Function.Surjective (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
      (ModuleCat.of k (QuotSMulTop r M))).map f))
    (h₀ : Function.Injective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k (QuotSMulTop r M))).map f))
    {y : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj Y}
    (hy : r • y ∈
      LinearMap.range (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map f).hom) :
    y ∈ LinearMap.range (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map f).hom :=
  let φ := (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map f).hom
  Function.Exact.mem_range_of_surjective_of_injective
    (f := (X.singularHomologyBocksteinOfRegular hr (n + 1) n rfl).toAddMonoidHom)
    (f' := (Y.singularHomologyBocksteinOfRegular hr (n + 1) n rfl).toAddMonoidHom)
    (g := (LinearMap.lsmul k _ r).toAddMonoidHom) (g' := (LinearMap.lsmul k _ r).toAddMonoidHom)
    (h := (X.singularHomologyReduction M r n).toAddMonoidHom)
    (h' := (Y.singularHomologyReduction M r n).toAddMonoidHom)
    (α := (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
      (ModuleCat.of k (QuotSMulTop r M))).map f).hom.toAddMonoidHom)
    (β := φ.toAddMonoidHom) (γ := φ.toAddMonoidHom)
    (δ := (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k (QuotSMulTop r M))).map f).hom.toAddMonoidHom)
    (X.exact_lsmul_singularHomologyReduction hr n)
    (Y.exact_singularHomologyBocksteinOfRegular_lsmul hr (n + 1) n rfl)
    (Y.exact_lsmul_singularHomologyReduction hr n).apply_apply_eq_zero h₁ h₀
    (TopCat.singularHomologyFunctor_map_singularHomologyBocksteinOfRegular hr f (n + 1) n rfl)
    (φ.map_smul r) (TopCat.singularHomologyFunctor_map_singularHomologyReduction f M r n) hy

/-- Let `r` be regular on `M`, and let `f` be injective on `Hₙ₊₁(-; M/rM)` and onto on
`Hₙ₊₁(-; M)`. Then `r` is regular on the kernel of `Hₙ(f; M)`: a class of the kernel that is killed
by `r` is zero. -/
theorem IsSMulRegular.eq_zero_of_singularHomologyMap_eq_zero (hr : IsSMulRegular M r)
    (h₁ : Function.Injective (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
      (ModuleCat.of k (QuotSMulTop r M))).map f))
    (h₀ : Function.Surjective (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj M).map f))
    {x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj X} (hx : r • x = 0)
    (hfx : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map f x = 0) : x = 0 :=
  Function.Exact.eq_zero_of_surjective_of_injective
    (f := (X.singularHomologyReduction M r (n + 1)).toAddMonoidHom)
    (f' := (Y.singularHomologyReduction M r (n + 1)).toAddMonoidHom)
    (g := (X.singularHomologyBocksteinOfRegular hr (n + 1) n rfl).toAddMonoidHom)
    (g' := (Y.singularHomologyBocksteinOfRegular hr (n + 1) n rfl).toAddMonoidHom)
    (h := (LinearMap.lsmul k _ r).toAddMonoidHom)
    (α := (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj M).map f).hom.toAddMonoidHom)
    (β := (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
      (ModuleCat.of k (QuotSMulTop r M))).map f).hom.toAddMonoidHom)
    (γ := (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map f).hom.toAddMonoidHom)
    (X.exact_singularHomologyBocksteinOfRegular_lsmul hr (n + 1) n rfl)
    (X.singularHomologyBocksteinOfRegular_singularHomologyReduction_eq_zero hr (n + 1) n rfl)
    (Y.singularHomologyBocksteinOfRegular_eq_zero_iff hr (n + 1) n rfl) h₀ h₁
    (TopCat.singularHomologyFunctor_map_singularHomologyReduction f M r (n + 1))
    (TopCat.singularHomologyFunctor_map_singularHomologyBocksteinOfRegular hr f (n + 1) n rfl)
    hx hfx

end Regular

namespace TopCat

/-- Let `R → S` be a ring homomorphism. A continuous map induces an isomorphism on homology with
coefficients in the `R`-module `S`, or an `R`-module isomorphic to it, if and only if it induces one
on homology with coefficients in the ring `S`. -/
theorem isIso_singularHomologyMap_iff_of_iso_restrictScalars {R : Type u} {S : Type w} [Ring R]
    [Ring S] {φ : R →+* S} {M : ModuleCat.{w} R}
    (e : M ≅ (ModuleCat.restrictScalars φ).obj (ModuleCat.of S S))
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map f) ↔
      IsIso (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f) := by
  rw [NatIso.isIso_map_iff ((singularHomologyFunctor (ModuleCat.{w} R) n).mapIso e) f,
    ← NatIso.isIso_map_iff ((ModuleCat.restrictScalars φ).singularHomologyFunctorObjCompIso
      (ModuleCat.of S S) n) f]
  exact isIso_iff_of_reflects_iso _ (ModuleCat.restrictScalars _)

/-- A continuous map induces an isomorphism on homology with coefficients in the `R`-module `R/rR`
if and only if it induces one on homology with coefficients in the ring `R/(r)`. -/
theorem isIso_singularHomologyMap_quotSMulTop_iff {R : Type w} [CommRing R] (r : R)
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{w} R) n).obj
        (ModuleCat.of R (QuotSMulTop r R))).map f) ↔
      IsIso (((singularHomologyFunctor (ModuleCat.{w} (R ⧸ Ideal.span {r})) n).obj
        (ModuleCat.of (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}))).map f) :=
  isIso_singularHomologyMap_iff_of_iso_restrictScalars
    ((QuotSMulTop.equivQuotSpanSingleton r).toModuleIso ≪≫
      (ModuleCat.restrictScalarsAlgebraMapIso (R ⧸ Ideal.span {r})).symm) f n

/-! ### Detection by the fraction field and the quotients by primes -/

section UniqueFactorizationMonoid

variable {R : Type u} [CommRing R] [UniqueFactorizationMonoid R] (K : Type u) [CommRing K]
  [Algebra R K] [IsFractionRing R K] {X Y : TopCat.{u}} (f : X ⟶ Y)

include K

/-- Let `R` be a unique factorization domain with fraction field `K`, or more generally a ring with
unique factorization and its total ring of fractions. If `f` induces an isomorphism on `Hₙ(-; K)`,
and isomorphisms on `Hₙ(-; R/(p))` and `Hₙ₊₁(-; R/(p))` for every prime element `p`, then it is onto
on `Hₙ(-; R)`. -/
theorem surjective_singularHomologyMap_of_isFractionRing_of_quotient_prime (n : ℕ)
    (hK : IsIso (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).map f))
    (h : ∀ p : R, Prime p → ∀ m, n ≤ m → m ≤ n + 1 →
      IsIso (((singularHomologyFunctor (ModuleCat.{u} (R ⧸ Ideal.span {p})) m).obj
        (ModuleCat.of (R ⧸ Ideal.span {p}) (R ⧸ Ideal.span {p}))).map f)) :
    Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f) := by
  let φ := (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f).hom
  -- the cokernel of `Hₙ(f; R)` is torsion-free by the chase in the coefficient sequence
  have : Module.IsTorsionFree R (_ ⧸ LinearMap.range φ) :=
    Module.isTorsionFree_of_forall_prime_isSMulRegular fun p hp hpr ↦
      (isSMulRegular_quotient_iff_mem_of_smul_mem _ p).2 fun y hy ↦ by
        have h₀ := (isIso_singularHomologyMap_quotSMulTop_iff p f n).2 (h p hp n le_rfl n.le_succ)
        have h₁ := (isIso_singularHomologyMap_quotSMulTop_iff p f (n + 1)).2
          (h p hp (n + 1) n.le_succ le_rfl)
        exact IsSMulRegular.mem_range_singularHomologyMap_of_smul_mem (M := ModuleCat.of R R)
          hpr.left.isSMulRegular ((ConcreteCategory.isIso_iff_bijective _).1 h₁).2
          ((ConcreteCategory.isIso_iff_bijective _).1 h₀).1 hy
  -- and it is torsion because `Hₙ(f; K)` is onto; `Hₙ(f; R)` is by definition the map induced on
  -- homology by the map of singular chains
  have htors : Module.IsTorsion' (_ ⧸ LinearMap.range φ) (nonZeroDivisors R) :=
    ((TauCeti.isIso_singularHomologyMap_localization_iff (nonZeroDivisors R) K f n).1 hK).2
  intro y
  obtain ⟨a, ha⟩ := @htors (Submodule.Quotient.mk y)
  rw [Submonoid.smul_def, (isRegular_iff_mem_nonZeroDivisors.2 a.property).smul_eq_zero_iff_right]
    at ha
  exact (Submodule.Quotient.mk_eq_zero _).1 ha

/-- Let `R` be a unique factorization domain with fraction field `K`, or more generally a ring with
unique factorization and its total ring of fractions. If `f` induces an isomorphism on `Hₙ(-; K)`,
an isomorphism on `Hₙ₊₁(-; R/(p))` for every prime element `p`, and a surjection on `Hₙ₊₁(-; R)`,
then it is injective on `Hₙ(-; R)`. -/
theorem injective_singularHomologyMap_of_isFractionRing_of_quotient_prime (n : ℕ)
    (hK : IsIso (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).map f))
    (h : ∀ p : R, Prime p →
      IsIso (((singularHomologyFunctor (ModuleCat.{u} (R ⧸ Ideal.span {p})) (n + 1)).obj
        (ModuleCat.of (R ⧸ Ideal.span {p}) (R ⧸ Ideal.span {p}))).map f))
    (hs : Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj (ModuleCat.of R R)).map f)) :
    Function.Injective
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f) := by
  let φ := (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f).hom
  -- the kernel of `Hₙ(f; R)` is torsion-free by the chase in the coefficient sequence
  have : Module.IsTorsionFree R (LinearMap.ker φ) :=
    Module.isTorsionFree_of_forall_prime_isSMulRegular fun p hp hpr ↦
      isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx ↦ Subtype.ext <|
        IsSMulRegular.eq_zero_of_singularHomologyMap_eq_zero (M := ModuleCat.of R R)
          hpr.left.isSMulRegular ((ConcreteCategory.isIso_iff_bijective _).1
            ((isIso_singularHomologyMap_quotSMulTop_iff p f (n + 1)).2 (h p hp))).1 hs
          (congrArg Subtype.val hx) x.property
  -- and it is torsion because `Hₙ(f; K)` is injective; `Hₙ(f; R)` is by definition the map induced
  -- on homology by the map of singular chains
  have htors : Module.IsTorsion' (LinearMap.ker φ) (nonZeroDivisors R) :=
    ((TauCeti.isIso_singularHomologyMap_localization_iff (nonZeroDivisors R) K f n).1 hK).1
  refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun x hx ↦ ?_)
  obtain ⟨a, ha⟩ := @htors ⟨x, hx⟩
  rw [Submonoid.smul_def, (isRegular_iff_mem_nonZeroDivisors.2 a.property).smul_eq_zero_iff_right]
    at ha
  exact congrArg Subtype.val ha

/-- **Detection of isomorphisms in a range.** Let `R` be a unique factorization domain with fraction
field `K`. If `f` induces isomorphisms on `H_m(-; K)` for `m = n, n + 1`, and on `H_m(-; R/(p))` for
every prime element `p` and `m = n, n + 1, n + 2`, then it induces an isomorphism on `Hₙ(-; R)`. -/
theorem isIso_singularHomologyMap_of_isFractionRing_of_quotient_prime (n : ℕ)
    (hK : ∀ m, n ≤ m → m ≤ n + 1 →
      IsIso (((singularHomologyFunctor (ModuleCat.{u} K) m).obj (ModuleCat.of K K)).map f))
    (h : ∀ p : R, Prime p → ∀ m, n ≤ m → m ≤ n + 2 →
      IsIso (((singularHomologyFunctor (ModuleCat.{u} (R ⧸ Ideal.span {p})) m).obj
        (ModuleCat.of (R ⧸ Ideal.span {p}) (R ⧸ Ideal.span {p}))).map f)) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨injective_singularHomologyMap_of_isFractionRing_of_quotient_prime K f n
      (hK n le_rfl n.le_succ) (fun p hp ↦ h p hp _ (by lia) (by lia)) ?_, ?_⟩
  · exact surjective_singularHomologyMap_of_isFractionRing_of_quotient_prime K f (n + 1)
      (hK _ n.le_succ le_rfl) fun p hp m hm hm' ↦ h p hp m (by lia) (by lia)
  · exact surjective_singularHomologyMap_of_isFractionRing_of_quotient_prime K f n
      (hK n le_rfl n.le_succ) fun p hp m hm hm' ↦ h p hp m (by lia) (by lia)

/-- **Detection of homology isomorphisms by the fraction field and the quotients by primes.** Let
`R` be a unique factorization domain with fraction field `K`. A continuous map induces isomorphisms
on `H_*(-; R)` if and only if it induces isomorphisms on `H_*(-; K)` and on `H_*(-; R/(p))` for
every prime element `p`. When `R` is a principal ideal domain, `K` and the rings `R/(p)` are
fields. -/
theorem isIso_singularHomologyMap_iff_isFractionRing_and_quotient_prime :
    (∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f)) ↔
      (∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).map f)) ∧
        ∀ p : R, Prime p → ∀ n,
          IsIso (((singularHomologyFunctor (ModuleCat.{u} (R ⧸ Ideal.span {p})) n).obj
            (ModuleCat.of (R ⧸ Ideal.span {p}) (R ⧸ Ideal.span {p}))).map f) :=
  ⟨fun h ↦ ⟨(algebraMap R K).isIso_singularHomologyMap h,
      fun p _ ↦ (Ideal.Quotient.mk (Ideal.span {p})).isIso_singularHomologyMap h⟩,
    fun h n ↦ isIso_singularHomologyMap_of_isFractionRing_of_quotient_prime K f n
      (fun m _ _ ↦ h.1 m) fun p hp m _ _ ↦ h.2 p hp m⟩

end UniqueFactorizationMonoid

/-! ### Detection of integral homology isomorphisms by fields -/

section Int

variable {k : Type u} [CommRing k] (e : k ≃+* ℤ) {X Y : TopCat.{u}} (f : X ⟶ Y)

include e

/-- Over the fraction field of `k ≅ ℤ`, a continuous map induces isomorphisms on homology as soon as
it does so over some commutative ring of characteristic zero. -/
private theorem isIso_singularHomologyMap_fractionRing_of_charZero (Q : Type u) [CommRing Q]
    [CharZero Q]
    (h : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} Q) n).obj (ModuleCat.of Q Q)).map f))
    (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} (FractionRing k)) n).obj
      (ModuleCat.of (FractionRing k) (FractionRing k))).map f) := by
  have : IsDomain k := e.toMulEquiv.isDomain ℤ
  let : Algebra k Q := ((Int.castRingHom Q).comp e.toRingHom).toAlgebra
  have hQ : Function.Injective (algebraMap k Q) :=
    (Int.castRingHom Q).injective_int.comp e.injective
  -- `Frac k ⊗ Q` is a nonzero algebra over `Frac k` and an algebra over `Q`
  have : Nontrivial (FractionRing k ⊗[k] Q) :=
    (Algebra.TensorProduct.includeLeft_injective (S := k) hQ).nontrivial
  exact (TauCeti.isIso_singularHomologyMap_iff_of_faithfullyFlat (FractionRing k)
    (FractionRing k ⊗[k] Q) f n).1 <| RingHom.isIso_singularHomologyMap
      (Algebra.TensorProduct.includeRight : Q →ₐ[k] FractionRing k ⊗[k] Q).toRingHom h n

/-- Over the residue field of `k ≅ ℤ` at a prime element `p`, a continuous map induces an
isomorphism on homology as soon as it does so over some commutative ring whose characteristic is the
prime number `|p|`. -/
private theorem isIso_singularHomologyMap_quotient_of_charP {p : k} (hp : Prime p)
    (F : Type u) [CommRing F] [CharP F (e p).natAbs] (n : ℕ)
    (h : IsIso (((singularHomologyFunctor (ModuleCat.{u} F) n).obj (ModuleCat.of F F)).map f)) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} (k ⧸ Ideal.span {p})) n).obj
      (ModuleCat.of (k ⧸ Ideal.span {p}) (k ⧸ Ideal.span {p}))).map f) := by
  have : IsDomain k := e.toMulEquiv.isDomain ℤ
  have : IsPrincipalIdealRing k := .of_surjective e.symm.toRingHom e.symm.surjective
  have := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let := Ideal.Quotient.field (Ideal.span {p})
  have : Nontrivial F := CharP.nontrivial_of_char_ne_one (v := (e p).natAbs)
    (Int.prime_iff_natAbs_prime.1 ((MulEquiv.prime_iff e).2 hp)).ne_one
  let φ : k →+* F := (Int.castRingHom F).comp e.toRingHom
  have hφ : φ p = 0 := (CharP.intCast_eq_zero_iff F (e p).natAbs (e p)).2 (Int.natAbs_dvd.2 dvd_rfl)
  let : Algebra (k ⧸ Ideal.span {p}) F :=
    (Ideal.Quotient.lift _ φ ((Ideal.span_singleton_le_iff_mem (RingHom.ker φ)).2 hφ)).toAlgebra
  exact (TauCeti.isIso_singularHomologyMap_iff_of_faithfullyFlat _ F f n).1 h

/-- **Homology with field coefficients detects integral homology isomorphisms.** Let `Q` be a
commutative ring of characteristic zero and, for every prime number `p`, let `F p` be a commutative
ring of characteristic `p`; for instance the fields `ℚ` and `𝔽_p`. A continuous map induces
isomorphisms on integral singular homology if and only if it induces isomorphisms on homology with
coefficients in `Q` and in every `F p`. The integers may be replaced by any ring `k ≅ ℤ`, such as a
universe lift of `ℤ`. -/
theorem isIso_singularHomologyMap_iff_charZero_and_charP (Q : Type u) [CommRing Q]
    [CharZero Q] (F : Nat.Primes → Type u) [∀ p, CommRing (F p)] [∀ p, CharP (F p) p] :
    (∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map f)) ↔
      (∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} Q) n).obj (ModuleCat.of Q Q)).map f)) ∧
        ∀ p n, IsIso (((singularHomologyFunctor (ModuleCat.{u} (F p)) n).obj
          (ModuleCat.of (F p) (F p))).map f) := by
  refine ⟨fun h ↦ ⟨((Int.castRingHom Q).comp e.toRingHom).isIso_singularHomologyMap h,
    fun p ↦ ((Int.castRingHom (F p)).comp e.toRingHom).isIso_singularHomologyMap h⟩, fun h ↦ ?_⟩
  have : IsDomain k := e.toMulEquiv.isDomain ℤ
  have : IsPrincipalIdealRing k := .of_surjective e.symm.toRingHom e.symm.surjective
  refine (isIso_singularHomologyMap_iff_isFractionRing_and_quotient_prime (FractionRing k) f).2
    ⟨fun n ↦ isIso_singularHomologyMap_fractionRing_of_charZero e f Q h.1 n, fun p hp n ↦ ?_⟩
  let q : Nat.Primes := ⟨_, Int.prime_iff_natAbs_prime.1 ((MulEquiv.prime_iff e).2 hp)⟩
  have : CharP (F q) (e p).natAbs := inferInstanceAs (CharP (F q) q)
  exact isIso_singularHomologyMap_quotient_of_charP e f hp (F q) n (h.2 q n)

/-- **Homology with all field coefficients detects integral homology isomorphisms.** A continuous
map induces isomorphisms on integral singular homology if and only if it does so on homology with
coefficients in every field. By `TopCat.isIso_singularHomologyMap_iff_charZero_and_charP`, one field
of each characteristic is enough. -/
theorem isIso_singularHomologyMap_iff_forall_field :
    (∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map f)) ↔
      ∀ (F : Type u) [Field F] (n : ℕ),
        IsIso (((singularHomologyFunctor (ModuleCat.{u} F) n).obj (ModuleCat.of F F)).map f) := by
  refine ⟨fun h F _ ↦ ((Int.castRingHom F).comp e.toRingHom).isIso_singularHomologyMap h,
    fun h ↦ ?_⟩
  have (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩
  have : CharZero (ULift.{u} ℚ) := CharP.charP_to_charZero _
  exact (isIso_singularHomologyMap_iff_charZero_and_charP e f (ULift.{u} ℚ)
    fun p ↦ ULift.{u} (ZMod p)).2 ⟨h _, fun p ↦ h _⟩

end Int

end TopCat
