/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-!
# Base-linear coherent cohomology in integer degrees

In a duality statement with complementary degrees `i` and `d - i`, either index may
be negative. For a sheaf in degree zero these groups must vanish. We extend
scheme-module cohomology by the zero functor in negative degrees, keeping the
base ring action even when the base is a finite coefficient ring.

* `integerCoherentCohomologyFunctor` packages the coefficient maps as an additive
  functor to modules over the base. Its value `integerCoherentCohomology` at a
  natural degree reduces to the usual cohomology module.
* `integerCoherentCohomologyδ` extends the connecting maps. The three exactness
  results apply uniformly in every degree, including the step from −1 to 0
  where exactness expresses left exactness of global sections.

No coherence, properness or finiteness hypothesis is required.
-/

public section

open scoped ZeroObject
open CategoryTheory Limits AlgebraicGeometry Scheme.Modules

noncomputable section

universe u

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  {M N : X.Modules}

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

/-- The base-linear cohomology functor in integer degree, extended by zero below
degree zero. Reduction at a natural degree lets clients use the native module
and its linear maps directly, without transports along object equalities. -/
@[expose]
def integerCoherentCohomologyFunctor : ℤ → X.Modules ⥤ ModuleCat.{u} R
  | .ofNat n =>
    { obj := fun M ↦ ModuleCat.of R (Cohomology M n)
      map := fun f ↦ ModuleCat.ofHom (cohomologyMapBaseLinear R X f n)
      map_id := by intro M; rw [cohomologyMapBaseLinear_id, ModuleCat.ofHom_id]
      map_comp := by
        intro M N P f g
        rw [cohomologyMapBaseLinear_comp, ModuleCat.ofHom_comp] }
  | .negSucc _ => 0

/-- The base module of degree-`i` coherent cohomology of a coefficient sheaf. -/
abbrev _root_.AlgebraicGeometry.Scheme.Modules.integerCoherentCohomology
    (M : X.Modules) (i : ℤ) : ModuleCat.{u} R :=
  (integerCoherentCohomologyFunctor R X i).obj M

-- Keep the natural-degree comparisons as named equations. Simplifying the object
-- in isolation changes the dependent types of linear maps before their rules fire.
theorem _root_.AlgebraicGeometry.Scheme.Modules.integerCoherentCohomology_natCast
    (M : X.Modules) (n : ℕ) :
    integerCoherentCohomology R X M n = ModuleCat.of R (Cohomology M n) :=
  rfl

theorem integerCoherentCohomologyFunctor_map_hom_natCast (f : M ⟶ N) (n : ℕ) :
    ((integerCoherentCohomologyFunctor R X n).map f).hom = cohomologyMapBaseLinear R X f n :=
  rfl

/-- In negative degrees the entire coefficient functor vanishes. -/
theorem integerCoherentCohomologyFunctor_eq_zero {i : ℤ} (hi : i < 0) :
    integerCoherentCohomologyFunctor R X i = 0 := by
  cases i with
  | ofNat n => exact (Int.not_lt.mpr (Int.natCast_nonneg n) hi).elim
  | negSucc => rfl

/-- All negative-degree classes vanish, including for nonzero coefficients. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_integerCoherentCohomology
    (M : X.Modules) {i : ℤ} (hi : i < 0) :
    Subsingleton (integerCoherentCohomology R X M i) := by
  unfold integerCoherentCohomology
  rw [integerCoherentCohomologyFunctor_eq_zero R X hi]
  exact ModuleCat.isZero_iff_subsingleton.mp (Functor.zero_obj M)

instance (i : ℤ) : (integerCoherentCohomologyFunctor R X i).Additive := by
  cases i with
  | negSucc => exact inferInstanceAs (0 : X.Modules ⥤ ModuleCat.{u} R).Additive
  | ofNat n =>
    constructor
    intro M N f g
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add]
    exact cohomologyMapBaseLinear_add R X f g n

variable {S T : ShortComplex X.Modules}

/-- The connecting map of a short exact sequence, including the zero map
from degree −1 to degree zero. -/
def integerCoherentCohomologyδ (hS : S.ShortExact) (i : ℤ) :
    integerCoherentCohomology R X S.X₃ i →ₗ[R]
      integerCoherentCohomology R X S.X₁ (i + 1) :=
  match i with
  | .ofNat n => cohomologyδBaseLinear R X hS n (n + 1) rfl
  | .negSucc _ => 0

theorem integerCoherentCohomologyδ_natCast (hS : S.ShortExact) (n : ℕ) :
    integerCoherentCohomologyδ R X hS n = cohomologyδBaseLinear R X hS n (n + 1) rfl :=
  (rfl)

@[simp]
theorem integerCoherentCohomologyδ_of_neg (hS : S.ShortExact) {i : ℤ} (hi : i < 0) :
    integerCoherentCohomologyδ R X hS i = 0 := by
  cases i with
  | ofNat n => exact (Int.not_lt.mpr (Int.natCast_nonneg n) hi).elim
  | negSucc => rfl

/-- Naturality of the integer-degree connecting maps under maps of short exact sequences. -/
theorem integerCoherentCohomologyδ_naturality (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (i : ℤ) (x : integerCoherentCohomology R X S.X₃ i) :
    ((integerCoherentCohomologyFunctor R X (i + 1)).map φ.τ₁).hom
        (integerCoherentCohomologyδ R X hS i x) =
      integerCoherentCohomologyδ R X hT i
        (((integerCoherentCohomologyFunctor R X i).map φ.τ₃).hom x) := by
  cases i with
  | ofNat n =>
    revert x
    rw [Int.ofNat_eq_natCast]
    intro x
    -- The connecting map fixes the target degree, so match ↑n + 1 with ↑(n + 1)
    -- by definitional equality instead of rewriting the dependent index alone.
    erw [integerCoherentCohomologyFunctor_map_hom_natCast R X φ.τ₁ (n + 1)]
    rw [integerCoherentCohomologyδ_natCast, integerCoherentCohomologyδ_natCast,
      integerCoherentCohomologyFunctor_map_hom_natCast]
    have h := cohomologyδ_naturality hS hT φ n (n + 1) rfl x
    simp only [← coe_cohomologyMapBaseLinear R X, ← coe_cohomologyδBaseLinear R X] at h
    exact h
  | negSucc n => simp

/-- Exactness at the cohomology of the middle coefficient in every degree. -/
theorem exact_integerCoherentCohomologyFunctor_map_integerCoherentCohomologyFunctor_map
    (hS : S.ShortExact) (i : ℤ) :
    Function.Exact ((integerCoherentCohomologyFunctor R X i).map S.f).hom
      ((integerCoherentCohomologyFunctor R X i).map S.g).hom := by
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, integerCoherentCohomologyFunctor_map_hom_natCast,
      integerCoherentCohomologyFunctor_map_hom_natCast]
    have h := exact_cohomologyMap_cohomologyMap hS n
    rw [← coe_cohomologyMapBaseLinear R X, ← coe_cohomologyMapBaseLinear R X] at h
    exact h
  | negSucc n =>
    have := subsingleton_integerCoherentCohomology R X S.X₂ (Int.negSucc_lt_zero n)
    exact LinearMap.exact_iff.mpr (Subsingleton.elim _ _)

/-- Exactness at the cohomology of the quotient coefficient in every degree. -/
theorem exact_integerCoherentCohomologyFunctor_map_integerCoherentCohomologyδ
    (hS : S.ShortExact) (i : ℤ) :
    Function.Exact ((integerCoherentCohomologyFunctor R X i).map S.g).hom
      (integerCoherentCohomologyδ R X hS i) := by
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, integerCoherentCohomologyFunctor_map_hom_natCast,
      integerCoherentCohomologyδ_natCast]
    exact exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS n
  | negSucc n =>
    have := subsingleton_integerCoherentCohomology R X S.X₃ (Int.negSucc_lt_zero n)
    exact LinearMap.exact_iff.mpr (Subsingleton.elim _ _)

/-- Exactness at the cohomology of the subobject coefficient. At `i = -1`
this says that the map on degree-zero cohomology is injective. -/
theorem exact_integerCoherentCohomologyδ_integerCoherentCohomologyFunctor_map
    (hS : S.ShortExact) (i : ℤ) :
    Function.Exact (integerCoherentCohomologyδ R X hS i)
      ((integerCoherentCohomologyFunctor R X (i + 1)).map S.f).hom := by
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, integerCoherentCohomologyδ_natCast]
    -- As in naturality, ↑n + 1 reduces to the cast of the natural successor.
    erw [integerCoherentCohomologyFunctor_map_hom_natCast R X S.f (n + 1)]
    have h := exact_cohomologyδ_cohomologyMap hS n (n + 1) rfl
    rw [← coe_cohomologyδBaseLinear R X, ← coe_cohomologyMapBaseLinear R X] at h
    exact h
  | negSucc n =>
    rw [integerCoherentCohomologyδ_of_neg R X hS (Int.negSucc_lt_zero n),
      LinearMap.exact_zero_iff_injective]
    cases n with
    | zero =>
      have := hS.mono_f
      rw [show Int.negSucc 0 + 1 = ((0 : ℕ) : ℤ) from rfl,
        integerCoherentCohomologyFunctor_map_hom_natCast]
      have hinj : Function.Injective (cohomologyMapBaseLinear R X S.f 0) := by
        rw [coe_cohomologyMapBaseLinear]
        exact cohomologyMap_injective S.f
      exact hinj
    | succ n =>
      have := subsingleton_integerCoherentCohomology R X S.X₁
        (i := Int.negSucc (n + 1) + 1) (by omega)
      exact Function.injective_of_subsingleton _

end TauCeti.AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

/-- The coefficient endomorphism given by a base scalar acts by that scalar
on every cohomology module. -/
@[simp↓]
theorem integerCoherentCohomologyFunctor_map_globalSectionsSmul
    (M : X.Modules) (i : ℤ) (r : R) :
    (integerCoherentCohomologyFunctor R X i).map
      (M.globalSectionsSmul (baseRingToGlobalSections R X r)) =
        r • 𝟙 (integerCoherentCohomology R X M i) := by
  cases i with
  | negSucc n =>
    exact (ModuleCat.isZero_iff_subsingleton.mpr
      (subsingleton_integerCoherentCohomology R X M (Int.negSucc_lt_zero n))).eq_of_src _ _
  | ofNat n =>
    apply ModuleCat.hom_ext
    rw [Int.ofNat_eq_natCast, integerCoherentCohomologyFunctor_map_hom_natCast,
      ModuleCat.hom_smul, ModuleCat.hom_id]
    apply LinearMap.ext
    intro x
    rw [cohomologyMapBaseLinear_apply]
    exact ((base_smul_cohomology R X M n r x).trans (cohomology_smul M n _ x)).symm

end AlgebraicGeometry.Scheme.Modules

end
