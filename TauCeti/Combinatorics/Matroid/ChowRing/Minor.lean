/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.Combinatorics.Matroid.ChowRing.Augmented
public import TauCeti.Combinatorics.Matroid.ChowRing.Basic
public import TauCeti.Combinatorics.Matroid.Flat.Interval
public import TauCeti.LinearAlgebra.Graded.LinearMap
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The pullback and pushforward of augmented Chow rings attached to a flat

Let `M` be a matroid with finitely many flats, `R` a commutative ring and `F` a flat of `M`. The
flats of the restriction `M ↾ F` are the flats of `M` below `F` (`Matroid.Flat.iicOrderIso`), and
the flats of the contraction `M ／ F` are the sets `G \ F` for the flats `G` of `M` above `F`
(`Matroid.Flat.iciOrderIso`). This file builds the two maps between the augmented Chow ring
`C(M)` and the tensor product `A(M ／ F) ⊗ C(M ↾ F)` of the Chow ring of the contraction and the
augmented Chow ring of the restriction attached to `F`.

The *pullback* `φ = Matroid.AugmentedChowRing.minorPullback R F` is the algebra map
`C(M) → A(M ／ F) ⊗ C(M ↾ F)` sending
* `x_G` to `1 ⊗ x_G` when `G < F`;
* `x_G` to `x_{G \ F} ⊗ 1` when `F < G`;
* `x_G` to `0` when `G` and `F` are incomparable;
* `x_F` to `-β ⊗ 1 - 1 ⊗ ∑_{G < F} x_G` when `F` is a proper flat, where `β` is the class
  `Matroid.ChowRing.beta` of `M ／ F`;
* `y_e` to `1 ⊗ y_e`, which is `0` unless `e ∈ F`.
The value at `x_F` is forced by the linear relation `y_e = ∑_{e ∉ G} x_G` for an element
`e ∉ F`, which `φ` sends to `0`. The pullback is surjective and preserves degrees, for the
grading of the tensor product by total degree.

The *pushforward* `ψ = Matroid.AugmentedChowRing.minorPushforward R F` is the `R`-linear map
`A(M ／ F) ⊗ C(M ↾ F) → C(M)` that lifts a class along the pullback and multiplies the lift by
`x_F`. It is well defined because `x_F` kills every `x_G` with `G` incomparable to `F` and every
`y_e` with `e ∉ F`, and modulo these classes the pullback has a section. It raises degrees by
one, and it satisfies:
* `ψ(φ(a)) = x_F a`, which characterizes it since `φ` is surjective;
* the projection formula `ψ(φ(a) b) = a ψ(b)`, making it `C(M)`-linear for the module structure
  on `A(M ／ F) ⊗ C(M ↾ F)` given by the pullback;
* `φ(ψ(b)) = φ(x_F) b`.

No looplessness is needed. These are the pullback and Gysin pushforward attached to a proper flat
by Braden–Huh–Matherne–Proudfoot–Wang, through which the Chow rings of the contraction and the
augmented Chow rings of the restriction, and later the intersection cohomology modules of these
minors, enter the inductive arguments about `C(M)`. The pushforward is injective once both
factors satisfy Poincaré duality, and it is adjoint to the pullback for the degree maps; neither
statement is proved here. When `F` is the ground set, `x_F = 0` and the pushforward vanishes.

## Main definitions

* `Matroid.AugmentedChowRing.minorPullback R F`: the algebra map
  `C(M) → A(M ／ F) ⊗ C(M ↾ F)`.
* `Matroid.AugmentedChowRing.minorPushforward R F`: the linear map
  `A(M ／ F) ⊗ C(M ↾ F) → C(M)`.

## Main results

* `Matroid.AugmentedChowRing.minorPullback_x_of_lt`,
  `Matroid.AugmentedChowRing.minorPullback_x_of_gt`,
  `Matroid.AugmentedChowRing.minorPullback_x_eq_zero_of_not_le_of_not_le`,
  `Matroid.AugmentedChowRing.minorPullback_x_self` and
  `Matroid.AugmentedChowRing.minorPullback_y`: the values of the pullback on generators.
* `Matroid.AugmentedChowRing.minorPullback_surjective`: the pullback is surjective.
* `Matroid.AugmentedChowRing.isHomogeneous_minorPullback`: the pullback preserves degrees.
* `Matroid.AugmentedChowRing.minorPushforward_minorPullback`: `ψ(φ(a)) = x_F a`, and
  `Matroid.AugmentedChowRing.minorPushforward_unique`: this characterizes the pushforward.
* `Matroid.AugmentedChowRing.minorPushforward_mk_tmul_mk`: on a lifted monomial, the pushforward
  is multiplication by `x_F`.
* `Matroid.AugmentedChowRing.minorPushforward_minorPullback_mul`: the projection formula.
* `Matroid.AugmentedChowRing.minorPullback_minorPushforward`: `φ(ψ(b)) = φ(x_F) b`.
* `Matroid.AugmentedChowRing.isHomogeneous_minorPushforward`: the pushforward raises degrees by
  one.

## References

* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small decomposition of
  the Chow ring of a matroid*, arXiv:2002.03341, §2 (the pullback and pushforward attached to a
  proper flat).
* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *Singular Hodge theory for
  combinatorial geometries*, arXiv:2010.06088, §2.
-/

public section

open MvPolynomial Set
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Matroid

namespace AugmentedChowRing

open Flat (iciOrderIso iicOrderIso finsum_mem_eq_finsum_mem_contract
  finsum_mem_eq_finsum_mem_restrict)
open TauCeti (InternalGrading)

variable {α : Type*} {M : Matroid α} {R : Type*} [CommRing R] (F : M.Flat)

/-! ### The pullback -/

open scoped Classical in
/-- The contraction factor of the value of the pullback on `x_G`: the class `x_{G \ F}` of the
Chow ring of `M ／ F` when `F ≤ G`, and `0` otherwise. -/
private noncomputable def contractPart (G : M.Flat) : (M ／ (F : Set α)).ChowRing R :=
  if h : F ≤ G then ChowRing.x (iciOrderIso F ⟨G, h⟩) else 0

open scoped Classical in
/-- The restriction factor of the value of the pullback on `x_G`: the class `x_G` of the augmented
Chow ring of `M ↾ F` when `G ≤ F`, and `0` otherwise. -/
private noncomputable def restrictPart (G : M.Flat) : (M ↾ (F : Set α)).AugmentedChowRing R :=
  if h : G ≤ F then x (iicOrderIso F ⟨G, h⟩) else 0

private theorem contractPart_of_le {G : M.Flat} (h : F ≤ G) :
    (contractPart F G : (M ／ (F : Set α)).ChowRing R) = ChowRing.x (iciOrderIso F ⟨G, h⟩) :=
  dite_eq_left h

private theorem contractPart_of_not_le {G : M.Flat} (h : ¬F ≤ G) :
    (contractPart F G : (M ／ (F : Set α)).ChowRing R) = 0 :=
  dite_eq_right h

private theorem restrictPart_of_le {G : M.Flat} (h : G ≤ F) :
    (restrictPart F G : (M ↾ (F : Set α)).AugmentedChowRing R) = x (iicOrderIso F ⟨G, h⟩) :=
  dite_eq_left h

private theorem restrictPart_of_not_le {G : M.Flat} (h : ¬G ≤ F) :
    (restrictPart F G : (M ↾ (F : Set α)).AugmentedChowRing R) = 0 :=
  dite_eq_right h

private theorem contractPart_self : (contractPart F F : (M ／ (F : Set α)).ChowRing R) = 0 := by
  rw [contractPart_of_le F le_rfl, Flat.iciOrderIso_mk_self, ChowRing.x_bot]

private theorem restrictPart_self :
    (restrictPart F F : (M ↾ (F : Set α)).AugmentedChowRing R) = 0 := by
  rw [restrictPart_of_le F le_rfl, Flat.iicOrderIso_mk_self, x_top]

/-- The value of the pullback on `x_F`: `-β ⊗ 1 - 1 ⊗ ∑_{G < F} x_G`. -/
private noncomputable def selfValue :
    (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R :=
  -(ChowRing.beta ⊗ₜ[R] 1) - 1 ⊗ₜ[R] ∑ᶠ G : (M ↾ (F : Set α)).Flat, x G

open scoped Classical in
/-- The value of the pullback on `x_G`. -/
private noncomputable def pullbackX (G : M.Flat) :
    (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R :=
  contractPart F G ⊗ₜ[R] 1 + 1 ⊗ₜ[R] restrictPart F G + if G = F then selfValue F else 0

private theorem pullbackX_of_lt {G : M.Flat} (h : G < F) :
    (pullbackX F G : (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R) =
      1 ⊗ₜ x (iicOrderIso F ⟨G, h.le⟩) := by
  rw [pullbackX, contractPart_of_not_le F h.not_ge, restrictPart_of_le F h.le, ite_eq_right h.ne,
    TensorProduct.zero_tmul, zero_add, add_zero]

private theorem pullbackX_of_gt {G : M.Flat} (h : F < G) :
    (pullbackX F G : (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R) =
      ChowRing.x (iciOrderIso F ⟨G, h.le⟩) ⊗ₜ 1 := by
  rw [pullbackX, contractPart_of_le F h.le, restrictPart_of_not_le F h.not_ge, ite_eq_right h.ne',
    TensorProduct.tmul_zero, add_zero, add_zero]

private theorem pullbackX_of_not_le_of_not_le {G : M.Flat} (hFG : ¬F ≤ G) (hGF : ¬G ≤ F) :
    (pullbackX F G : (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R) =
      0 := by
  rw [pullbackX, contractPart_of_not_le F hFG, restrictPart_of_not_le F hGF,
    ite_eq_right fun h ↦ hGF h.le, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
    add_zero]

private theorem pullbackX_self :
    (pullbackX F F : (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R) =
      selfValue F := by
  rw [pullbackX, contractPart_self, restrictPart_self, ite_eq_left rfl, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, zero_add, zero_add]

private theorem mem_ground_restrict {e : α} : e ∈ (M ↾ (F : Set α)).E ↔ e ∈ F := by
  rw [restrict_ground_eq, SetLike.mem_coe]

/-- The monomial relations `x_G x_{G'} = 0` hold for the values of the pullback. -/
private theorem pullbackX_mul_pullbackX {G G' : M.Flat} (hGG' : ¬G ≤ G') (hG'G : ¬G' ≤ G) :
    pullbackX (R := R) F G * pullbackX F G' = 0 := by
  -- Below, the zero produced by `TensorProduct.zero_tmul` is that of the additive structure of the
  -- tensor product, which is not syntactically the zero of its ring structure; `rw [mul_zero]`
  -- therefore does not fire, and `mul_zero` is applied with its argument given explicitly.
  by_cases h₁ : F ≤ G
  · by_cases h₂ : F ≤ G'
    · -- Both flats lie above `F`, and neither is `F`.
      have hG : F < G := lt_of_le_of_ne h₁ (by rintro rfl; exact hGG' h₂)
      have hG' : F < G' := lt_of_le_of_ne h₂ (by rintro rfl; exact hG'G h₁)
      rw [pullbackX_of_gt F hG, pullbackX_of_gt F hG', Algebra.TensorProduct.tmul_mul_tmul,
        ChowRing.x_mul_x_eq_zero_of_not_le_of_not_le (R := R) (by simpa) (by simpa),
        TensorProduct.zero_tmul]
    · by_cases h₃ : G' ≤ F
      · exact absurd (h₃.trans h₁) hG'G
      · rw [pullbackX_of_not_le_of_not_le F h₂ h₃]
        exact mul_zero (pullbackX (R := R) F G)
  · by_cases h₄ : G ≤ F
    · by_cases h₅ : G' ≤ F
      · -- Both flats lie below `F`, and neither is `F`.
        have hG : G < F := lt_of_le_of_ne h₄ (by rintro rfl; exact h₁ le_rfl)
        have hG' : G' < F := lt_of_le_of_ne h₅ (by rintro rfl; exact hGG' h₄)
        rw [pullbackX_of_lt F hG, pullbackX_of_lt F hG', Algebra.TensorProduct.tmul_mul_tmul,
          x_mul_x_eq_zero_of_not_le_of_not_le (by simpa) (by simpa), TensorProduct.tmul_zero]
      · by_cases h₆ : F ≤ G'
        · exact absurd (h₄.trans h₆) hGG'
        · rw [pullbackX_of_not_le_of_not_le F h₆ h₅]
          exact mul_zero (pullbackX (R := R) F G)
    · rw [pullbackX_of_not_le_of_not_le F h₁ h₄]
      exact zero_mul (pullbackX (R := R) F G')

/-- The monomial relations `y_e x_G = 0` for `e ∉ G` hold for the values of the pullback. -/
private theorem one_tmul_y_mul_pullbackX {e : α} {G : M.Flat} (heG : e ∉ G) :
    (1 ⊗ₜ[R] y e) * pullbackX (R := R) F G = 0 := by
  -- As in `pullbackX_mul_pullbackX`, the zeros produced by `TensorProduct.zero_tmul` and
  -- `TensorProduct.tmul_zero` are not syntactically the zero of the ring structure, so `mul_zero`
  -- and `zero_mul` are applied with their arguments given explicitly.
  by_cases heF : e ∈ F
  · have hFG : ¬F ≤ G := fun h ↦ heG (h heF)
    by_cases hGF : G ≤ F
    · rw [pullbackX_of_lt F (lt_of_le_of_ne hGF (by rintro rfl; exact heG heF)),
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, y_mul_x_eq_zero_of_notMem
          (by rwa [← Flat.mem_iicOrderIso_symm, OrderIso.symm_apply_apply]),
        TensorProduct.tmul_zero]
    · rw [pullbackX_of_not_le_of_not_le F hFG hGF]
      exact mul_zero ((1 : (M ／ (F : Set α)).ChowRing R) ⊗ₜ[R]
        (y e : (M ↾ (F : Set α)).AugmentedChowRing R))
  · rw [y_of_notMem fun h ↦ heF ((mem_ground_restrict F).1 h), TensorProduct.tmul_zero]
    exact zero_mul (pullbackX (R := R) F G)

variable [Finite M.Flat]

/-- The linear relation of `C(M)` holds for the values of the pullback. -/
private theorem finsum_pullbackX {e : α} (he : e ∈ M.E) :
    ∑ᶠ G ∈ {G : M.Flat | e ∉ G}, pullbackX (R := R) F G = 1 ⊗ₜ[R] y e := by
  classical
  have hs : {G : M.Flat | e ∉ G}.Finite := toFinite _
  have hl := TauCeti.map_finsum_mem (Algebra.TensorProduct.includeLeft (R := R) (S := R)
    (A := (M ／ (F : Set α)).ChowRing R) (B := (M ↾ (F : Set α)).AugmentedChowRing R))
    (contractPart F) hs
  have hr := TauCeti.map_finsum_mem (Algebra.TensorProduct.includeRight (R := R)
    (A := (M ／ (F : Set α)).ChowRing R) (B := (M ↾ (F : Set α)).AugmentedChowRing R))
    (restrictPart F) hs
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    at hl hr
  simp only [pullbackX]
  rw [finsum_mem_add_distrib hs, finsum_mem_add_distrib hs, ← hl, ← hr]
  by_cases heF : e ∈ F
  · -- Only the flats below `F` contribute, and they give the linear relation of `C(M ↾ F)`.
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun G (hG : e ∉ G) ↦
        contractPart_of_not_le F fun hFG ↦ hG (hFG heF),
      finsum_mem_eq_zero_of_forall_eq_zero fun G (hG : e ∉ G) ↦
        ite_eq_right (by rintro rfl; exact hG heF),
      finsum_mem_eq_finsum_mem_restrict F _ _ fun G _ ↦ restrictPart_of_not_le F,
      y_eq_finsum ((mem_ground_restrict F).2 heF)]
    simp [restrictPart_of_le F ((iicOrderIso F).symm _).property]
  · -- The flats above `F` give `β`, those below give `∑_{G < F} x_G`, and `F` gives the rest.
    have hβ : ∑ᶠ G ∈ {G : M.Flat | e ∉ G}, contractPart F G =
        (ChowRing.beta : (M ／ (F : Set α)).ChowRing R) := by
      have : (M ／ (F : Set α)).Loopless := F.isFlat.contract_loopless
      rw [finsum_mem_eq_finsum_mem_contract F _ _ fun G _ ↦ contractPart_of_not_le F,
        ChowRing.beta_eq_finsum (isNonloop_of_loopless (by simpa using ⟨he, heF⟩))]
      simp [contractPart_of_le F ((iciOrderIso F).symm _).property, Flat.mem_iciOrderIso_symm,
        heF]
    have hsum : ∑ᶠ G ∈ {G : M.Flat | e ∉ G}, restrictPart F G =
        ∑ᶠ G : (M ↾ (F : Set α)).Flat, (x G : (M ↾ (F : Set α)).AugmentedChowRing R) := by
      rw [finsum_mem_eq_finsum_mem_restrict F _ _ fun G _ ↦ restrictPart_of_not_le F]
      have huniv : {G : (M ↾ (F : Set α)).Flat |
          ((iicOrderIso F).symm G : M.Flat) ∈ {G : M.Flat | e ∉ G}} = univ :=
        eq_univ_of_forall fun G (hG : e ∈ ((iicOrderIso F).symm G : M.Flat)) ↦
          heF (((iicOrderIso F).symm G).property hG)
      rw [huniv, finsum_mem_univ]
      exact finsum_congr fun G ↦ by simp [restrictPart_of_le F ((iicOrderIso F).symm G).property]
    have hF : ∑ᶠ G ∈ {G : M.Flat | e ∉ G}, (if G = F then selfValue (R := R) F else 0) =
        selfValue F := by
      rw [← finsum_mem_add_sdiff (singleton_subset_iff.2 (show F ∈ {G : M.Flat | e ∉ G} from heF))
        hs, finsum_mem_singleton, ite_eq_left rfl, add_eq_left]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun G hG ↦ ite_eq_right hG.2
    rw [hβ, hsum, hF, selfValue, y_of_notMem fun h ↦ heF ((mem_ground_restrict F).1 h),
      TensorProduct.tmul_zero]
    abel

variable (R) in
/-- The pullback attached to a flat `F`: the algebra map `C(M) → A(M ／ F) ⊗ C(M ↾ F)` sending
`x_G` to `1 ⊗ x_G` for `G < F`, to `x_{G \ F} ⊗ 1` for `F < G` and to `0` for `G` incomparable
to `F`, `x_F` to `-β ⊗ 1 - 1 ⊗ ∑_{G < F} x_G` when `F` is proper, and `y_e` to `1 ⊗ y_e`. -/
noncomputable def minorPullback :
    M.AugmentedChowRing R →ₐ[R]
      (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R :=
  lift (pullbackX F) (fun e ↦ 1 ⊗ₜ[R] y e) (fun _ he ↦ (finsum_pullbackX F he).symm)
    (fun _ _ ↦ pullbackX_mul_pullbackX F) fun _ _ _ ↦ one_tmul_y_mul_pullbackX F

private theorem minorPullback_x_of_ne_top {G : M.Flat} (hG : G ≠ ⊤) :
    minorPullback R F (x G) = pullbackX F G :=
  lift_x hG

/-- For a flat `G < F`, the pullback sends `x_G` to `1 ⊗ x_G`. -/
@[simp]
theorem minorPullback_x_of_lt {G : M.Flat} (h : G < F) :
    minorPullback R F (x G) = 1 ⊗ₜ x (iicOrderIso F ⟨G, h.le⟩) := by
  rw [minorPullback_x_of_ne_top F (h.trans_le le_top).ne, pullbackX_of_lt F h]

/-- For a flat `G > F`, the pullback sends `x_G` to `x_{G \ F} ⊗ 1`. -/
@[simp]
theorem minorPullback_x_of_gt {G : M.Flat} (h : F < G) :
    minorPullback R F (x G) = ChowRing.x (iciOrderIso F ⟨G, h.le⟩) ⊗ₜ 1 := by
  by_cases hG : G = ⊤
  · subst hG
    rw [x_top, map_zero, Flat.iciOrderIso_mk_top, ChowRing.x_top, TensorProduct.zero_tmul]
  · rw [minorPullback_x_of_ne_top F hG, pullbackX_of_gt F h]

/-- For a flat `G` incomparable to `F`, the pullback kills `x_G`. -/
@[simp]
theorem minorPullback_x_eq_zero_of_not_le_of_not_le {G : M.Flat} (hFG : ¬F ≤ G) (hGF : ¬G ≤ F) :
    minorPullback R F (x G) = 0 := by
  rw [minorPullback_x_of_ne_top F (by rintro rfl; exact hFG le_top),
    pullbackX_of_not_le_of_not_le F hFG hGF]

/-- For a proper flat `F`, the pullback sends `x_F` to `-β ⊗ 1 - 1 ⊗ ∑_{G < F} x_G`, the sum
running over the flats of `M ↾ F`, whose class at the top flat `F` is `0`. -/
theorem minorPullback_x_self (hF : F ≠ ⊤) :
    minorPullback R F (x F) =
      -(ChowRing.beta ⊗ₜ[R] 1) - 1 ⊗ₜ[R] ∑ᶠ G : (M ↾ (F : Set α)).Flat, x G := by
  rw [minorPullback_x_of_ne_top F hF, pullbackX_self, selfValue]

/-- The pullback sends `y_e` to `1 ⊗ y_e`, which is `0` unless `e ∈ F`. -/
@[simp]
theorem minorPullback_y (e : α) : minorPullback R F (y e) = 1 ⊗ₜ y e := by
  by_cases he : e ∈ M.E
  · exact lift_y he
  · rw [y_of_notMem he, map_zero,
      y_of_notMem fun h ↦ he (F.coe_subset_ground ((mem_ground_restrict F).1 h)),
      TensorProduct.tmul_zero]

/-- The pullback sends the class of the flat of `M` corresponding to a flat `G` of `M ↾ F` other
than its top flat to `1 ⊗ x_G`. -/
@[simp]
theorem minorPullback_x_iicOrderIso_symm {G : (M ↾ (F : Set α)).Flat} (hG : G ≠ ⊤) :
    minorPullback R F (x ((iicOrderIso F).symm G : M.Flat)) = 1 ⊗ₜ x G := by
  have h : ((iicOrderIso F).symm G : M.Flat) < F :=
    lt_of_le_of_ne ((iicOrderIso F).symm G).property fun h ↦ hG <|
      (iicOrderIso F).symm.injective (Subtype.ext (h.trans (Flat.coe_iicOrderIso_symm_top F).symm))
  rw [minorPullback_x_of_lt F h]
  simp

/-- The pullback sends the class `x_{H ∪ F}` of the flat of `M` corresponding to a flat `H` of
`M ／ F` other than its flat of loops to `x_H ⊗ 1`. -/
@[simp]
theorem minorPullback_x_iciOrderIso_symm {H : (M ／ (F : Set α)).Flat} (hH : H ≠ ⊥) :
    minorPullback R F (x ((iciOrderIso F).symm H : M.Flat)) = ChowRing.x H ⊗ₜ 1 := by
  have h : F < ((iciOrderIso F).symm H : M.Flat) :=
    lt_of_le_of_ne ((iciOrderIso F).symm H).property fun h ↦ hH <|
      (iciOrderIso F).symm.injective
        (Subtype.ext (h.symm.trans (Flat.coe_iciOrderIso_symm_bot F).symm))
  rw [minorPullback_x_of_gt F h]
  simp

/-- The algebra map from the polynomial ring presenting `A(M ／ F)` to `C(M)` sending `x_H` to
`x_{H ∪ F}`; through the pullback, it lifts the first tensor factor. -/
private noncomputable def contractLift :
    MvPolynomial {H : (M ／ (F : Set α)).Flat // H ≠ ⊥ ∧ H ≠ ⊤} R →ₐ[R] M.AugmentedChowRing R :=
  aeval fun H ↦ x ((iciOrderIso F).symm H.val : M.Flat)

/-- The algebra map from the polynomial ring presenting `C(M ↾ F)` to `C(M)` sending `x_G` to
`x_G` and `y_e` to `y_e`; through the pullback, it lifts the second tensor factor. -/
private noncomputable def restrictLift :
    MvPolynomial ({G : (M ↾ (F : Set α)).Flat // G ≠ ⊤} ⊕ (M ↾ (F : Set α)).E) R →ₐ[R]
      M.AugmentedChowRing R :=
  aeval (Sum.elim (fun G ↦ x ((iicOrderIso F).symm G.val : M.Flat)) fun e ↦ y e.val)

private theorem minorPullback_contractLift
    (p : MvPolynomial {H : (M ／ (F : Set α)).Flat // H ≠ ⊥ ∧ H ≠ ⊤} R) :
    minorPullback R F (contractLift F p) = Ideal.Quotient.mk _ p ⊗ₜ 1 := by
  have : (minorPullback R F).comp (contractLift F) =
      Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ R _) :=
    MvPolynomial.algHom_ext fun H ↦ by
      simp [contractLift, minorPullback_x_iciOrderIso_symm F H.property.1, ChowRing.mk_X]
  simpa using DFunLike.congr_fun this p

private theorem minorPullback_restrictLift
    (p : MvPolynomial ({G : (M ↾ (F : Set α)).Flat // G ≠ ⊤} ⊕ (M ↾ (F : Set α)).E) R) :
    minorPullback R F (restrictLift F p) = 1 ⊗ₜ Ideal.Quotient.mk _ p := by
  have : (minorPullback R F).comp (restrictLift F) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ R _) :=
    MvPolynomial.algHom_ext fun v ↦ by
      rcases v with G | e
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictLift, aeval_X, Sum.elim_inl,
          minorPullback_x_iicOrderIso_symm F G.property, Ideal.Quotient.mkₐ_eq_mk, mk_X_inl,
          Algebra.TensorProduct.includeRight_apply]
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictLift, aeval_X, Sum.elim_inr,
          minorPullback_y, Ideal.Quotient.mkₐ_eq_mk, mk_X_inr,
          Algebra.TensorProduct.includeRight_apply]
  have h := DFunLike.congr_fun this p
  rwa [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Algebra.TensorProduct.includeRight_apply] at h

/-- The pullback of the product of the two lifts of polynomials `p` and `q` is the pure tensor of
their classes. -/
private theorem minorPullback_contractLift_mul_restrictLift
    (p : MvPolynomial {H : (M ／ (F : Set α)).Flat // H ≠ ⊥ ∧ H ≠ ⊤} R)
    (q : MvPolynomial ({G : (M ↾ (F : Set α)).Flat // G ≠ ⊤} ⊕ (M ↾ (F : Set α)).E) R) :
    minorPullback R F (contractLift F p * restrictLift F q) =
      Ideal.Quotient.mk _ p ⊗ₜ Ideal.Quotient.mk _ q := by
  rw [map_mul, minorPullback_contractLift, minorPullback_restrictLift,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The pullback attached to a flat is surjective. -/
theorem minorPullback_surjective : Function.Surjective (minorPullback R F) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨_, minorPullback_contractLift_mul_restrictLift F p q⟩
  | add s t hs ht =>
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := ht
    exact ⟨a + b, map_add _ _ _⟩

/-- The pullback attached to a flat preserves degrees, for the grading of
`A(M ／ F) ⊗ C(M ↾ F)` by total degree. -/
theorem isHomogeneous_minorPullback :
    (minorPullback R F).toLinearMap.IsHomogeneous (M.augmentedChowGrading R)
      ((InternalGrading.ofDecomposition ((M ／ (F : Set α)).chowGrading R)).tensorProduct
        (InternalGrading.ofDecomposition ((M ↾ (F : Set α)).augmentedChowGrading R))).piece 0 := by
  have h10 : ∀ {a : (M ／ (F : Set α)).ChowRing R}, a ∈ (M ／ (F : Set α)).chowGrading R 1 →
      a ⊗ₜ[R] (1 : (M ↾ (F : Set α)).AugmentedChowRing R) ∈
        ((InternalGrading.ofDecomposition ((M ／ (F : Set α)).chowGrading R)).tensorProduct
          (InternalGrading.ofDecomposition ((M ↾ (F : Set α)).augmentedChowGrading R))).piece 1 :=
    fun ha ↦ TauCeti.InternalGrading.tmul_mem_tensorProduct_ofDecomposition (p := 1) (q := 0) _ _
      ha (SetLike.one_mem_graded _)
  have h01 : ∀ {b : (M ↾ (F : Set α)).AugmentedChowRing R},
      b ∈ (M ↾ (F : Set α)).augmentedChowGrading R 1 →
      (1 : (M ／ (F : Set α)).ChowRing R) ⊗ₜ[R] b ∈
        ((InternalGrading.ofDecomposition ((M ／ (F : Set α)).chowGrading R)).tensorProduct
          (InternalGrading.ofDecomposition ((M ↾ (F : Set α)).augmentedChowGrading R))).piece 1 :=
    fun hb ↦ TauCeti.InternalGrading.tmul_mem_tensorProduct_ofDecomposition (p := 0) (q := 1) _ _
      (SetLike.one_mem_graded _) hb
  refine LinearMap.isHomogeneous_def.2 fun k c hc ↦ ?_
  rw [add_zero]
  refine map_mem_of_x_mem_of_y_mem (𝒜 := ((InternalGrading.ofDecomposition
    ((M ／ (F : Set α)).chowGrading R)).tensorProduct (InternalGrading.ofDecomposition
      ((M ↾ (F : Set α)).augmentedChowGrading R))).piece) (minorPullback R F) (fun G ↦ ?_)
    (fun e ↦ ?_) hc
  · by_cases hG : G = ⊤
    · rw [hG, x_top, map_zero]
      exact zero_mem _
    rw [minorPullback_x_of_ne_top F hG, pullbackX]
    refine add_mem (add_mem (h10 ?_) (h01 ?_)) ?_
    · rw [contractPart]
      split_ifs
      exacts [ChowRing.x_mem_chowGrading _, zero_mem _]
    · rw [restrictPart]
      split_ifs
      exacts [x_mem_augmentedChowGrading _, zero_mem _]
    · split_ifs
      · refine sub_mem (neg_mem (h10 (ChowRing.beta_mem_chowGrading))) (h01 ?_)
        exact finsum_induction (· ∈ _) (zero_mem _) (fun _ _ ↦ add_mem) fun G ↦
          x_mem_augmentedChowGrading G
      · exact zero_mem _
  · rw [minorPullback_y]
    exact h01 (y_mem_augmentedChowGrading e)

/-! ### The pushforward -/

/-- The ideal of classes killed by `x_F`. -/
private noncomputable abbrev annX : Ideal (M.AugmentedChowRing R) :=
  LinearMap.ker (LinearMap.mulLeft (M.AugmentedChowRing R) (x F))

omit [Finite M.Flat] in
private theorem mk_x_eq_zero_of_not_le_of_not_le {G : M.Flat} (hFG : ¬F ≤ G) (hGF : ¬G ≤ F) :
    Ideal.Quotient.mk (annX (R := R) F) (x G) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 <| LinearMap.mem_ker.2 <| by
    rw [LinearMap.mulLeft_apply]
    exact x_mul_x_eq_zero_of_not_le_of_not_le hFG hGF

omit [Finite M.Flat] in
private theorem mk_y_eq_zero_of_notMem {e : α} (he : e ∉ F) :
    Ideal.Quotient.mk (annX (R := R) F) (y e) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 <| LinearMap.mem_ker.2 <| by
    rw [LinearMap.mulLeft_apply, mul_comm]
    exact y_mul_x_eq_zero_of_notMem he

/-- Modulo the classes killed by `x_F`, for a nonloop `i` of `M ／ F`, the sum of the classes
`x_{H ∪ F}` over the flats `H` of `M ／ F` containing `i` is the sum of all the classes `x_G`. -/
private theorem finsum_mem_mk_x_eq_finsum {i : α} (hi : (M ／ (F : Set α)).IsNonloop i) :
    ∑ᶠ H ∈ {H : (M ／ (F : Set α)).Flat | i ∈ H},
        Ideal.Quotient.mk (annX (R := R) F) (x ((iciOrderIso F).symm H : M.Flat)) =
      ∑ᶠ G : M.Flat, Ideal.Quotient.mk (annX (R := R) F) (x G) := by
  obtain ⟨hiE, hiF⟩ : i ∈ M.E ∧ i ∉ F := by simpa using hi.mem_ground
  have h₁ : ∑ᶠ G ∈ {G : M.Flat | i ∈ G}, Ideal.Quotient.mk (annX (R := R) F) (x G) =
      ∑ᶠ H ∈ {H : (M ／ (F : Set α)).Flat | i ∈ H},
        Ideal.Quotient.mk (annX (R := R) F) (x ((iciOrderIso F).symm H : M.Flat)) := by
    rw [finsum_mem_eq_finsum_mem_contract F _ _ fun G hG hFG ↦
      mk_x_eq_zero_of_not_le_of_not_le F hFG fun hGF ↦ hiF (hGF hG)]
    simp [Flat.mem_iciOrderIso_symm, hiF]
  have h₂ : ∑ᶠ G ∈ {G : M.Flat | i ∈ G}ᶜ, Ideal.Quotient.mk (annX (R := R) F) (x G) = 0 := by
    rw [compl_ofPred, ← TauCeti.map_finsum_mem _ _ (toFinite _), ← y_eq_finsum hiE,
      mk_y_eq_zero_of_notMem F hiF]
  rw [← h₁, ← TauCeti.finsum_mem_add_finsum_mem_compl
    (f := fun G ↦ Ideal.Quotient.mk (annX (R := R) F) (x G)) (toFinite _) {G : M.Flat | i ∈ G},
    h₂, add_zero]

/-- The algebra map `A(M ／ F) → C(M) / ann(x_F)` sending `x_H` to the class of `x_{H ∪ F}`. -/
private noncomputable def contractSection :
    (M ／ (F : Set α)).ChowRing R →ₐ[R] M.AugmentedChowRing R ⧸ annX (R := R) F :=
  ChowRing.lift (fun H ↦ Ideal.Quotient.mk _ (x ((iciOrderIso F).symm H : M.Flat)))
    (fun H H' hHH' hH'H ↦ by
      rw [← map_mul, x_mul_x_eq_zero_of_not_le_of_not_le, map_zero] <;>
        rwa [Subtype.coe_le_coe, OrderIso.le_iff_le])
    fun i j hi hj ↦ by
      rw [finsum_mem_mk_x_eq_finsum F hi, finsum_mem_mk_x_eq_finsum F hj]

/-- The algebra map `C(M ↾ F) → C(M) / ann(x_F)` sending `x_G` to the class of `x_G` and `y_e` to
the class of `y_e`. -/
private noncomputable def restrictSection :
    (M ↾ (F : Set α)).AugmentedChowRing R →ₐ[R] M.AugmentedChowRing R ⧸ annX (R := R) F :=
  lift (fun G ↦ Ideal.Quotient.mk _ (x ((iicOrderIso F).symm G : M.Flat)))
    (fun e ↦ Ideal.Quotient.mk _ (y e))
    (fun e he ↦ by
      have heF := (mem_ground_restrict F).1 he
      rw [y_eq_finsum (F.coe_subset_ground heF), TauCeti.map_finsum_mem _ _ (toFinite _),
        finsum_mem_eq_finsum_mem_restrict F _ _ fun G (hG : e ∉ G) hGF ↦
          mk_x_eq_zero_of_not_le_of_not_le F (fun hFG ↦ hG (hFG heF)) hGF]
      simp)
    (fun G G' hGG' hG'G ↦ by
      rw [← map_mul, x_mul_x_eq_zero_of_not_le_of_not_le, map_zero] <;>
        rwa [Subtype.coe_le_coe, OrderIso.le_iff_le])
    fun e _ G heG ↦ by
      rw [← map_mul, y_mul_x_eq_zero_of_notMem (by simpa), map_zero]

private theorem contractSection_x {H : (M ／ (F : Set α)).Flat} (hH : H ≠ ⊥) :
    contractSection F (ChowRing.x H) =
      Ideal.Quotient.mk (annX (R := R) F) (x ((iciOrderIso F).symm H : M.Flat)) := by
  by_cases hH' : H = ⊤
  · subst hH'
    rw [ChowRing.x_top, map_zero, Flat.coe_iciOrderIso_symm_top, x_top, map_zero]
  · exact ChowRing.lift_x hH hH'

private theorem restrictSection_x {G : (M ↾ (F : Set α)).Flat} (hG : G ≠ ⊤) :
    restrictSection F (x G) =
      Ideal.Quotient.mk (annX (R := R) F) (x ((iicOrderIso F).symm G : M.Flat)) :=
  lift_x hG

private theorem restrictSection_y (e : α) :
    restrictSection F (y e) = Ideal.Quotient.mk (annX (R := R) F) (y e) := by
  by_cases heF : e ∈ F
  · exact lift_y ((mem_ground_restrict F).2 heF)
  · rw [y_of_notMem fun h ↦ heF ((mem_ground_restrict F).1 h), map_zero,
      mk_y_eq_zero_of_notMem F heF]

/-- The algebra map `A(M ／ F) ⊗ C(M ↾ F) → C(M) / ann(x_F)` induced by the two sections. -/
private noncomputable def minorSection :
    (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R →ₐ[R]
      M.AugmentedChowRing R ⧸ annX (R := R) F :=
  Algebra.TensorProduct.lift (contractSection F) (restrictSection F) fun a b ↦
    Commute.all (contractSection F a) (restrictSection F b)

/-- For a proper flat `F`, two algebra maps out of `C(M)` agree as soon as they agree on the
classes `x_G` for `G ≠ F` and on the classes `y_e`: the linear relation of an element outside `F`
expresses `x_F` through these. -/
private theorem algHom_ext_of_ne_top (hF : F ≠ ⊤) {A : Type*} [Ring A] [Algebra R A]
    {f g : M.AugmentedChowRing R →ₐ[R] A} (hx : ∀ G, G ≠ F → f (x G) = g (x G))
    (hy : ∀ e, f (y e) = g (y e)) : f = g := by
  refine algHom_ext fun G ↦ ?_
  rcases eq_or_ne G F with rfl | hG
  · obtain ⟨i, hiE, hiG⟩ : ∃ i ∈ M.E, i ∉ G := by
      by_contra! h
      exact hF (le_antisymm le_top fun i hi ↦ h i hi)
    have hs : {G' : M.Flat | i ∉ G'}.Finite := toFinite _
    have key : x G =
        y i - ∑ᶠ G' ∈ {G' : M.Flat | i ∉ G'} \ {G}, (x G' : M.AugmentedChowRing R) := by
      rw [y_eq_finsum hiE, ← finsum_mem_add_sdiff (singleton_subset_iff.2
        (show G ∈ {G' : M.Flat | i ∉ G'} from hiG)) hs, finsum_mem_singleton, add_sub_cancel_right]
    rw [key, map_sub, map_sub, TauCeti.map_finsum_mem _ _ (hs.subset sdiff_subset),
      TauCeti.map_finsum_mem _ _ (hs.subset sdiff_subset), hy]
    exact congrArg _ (finsum_mem_congr rfl fun G' hG' ↦ hx G' hG'.2)
  · exact hx G hG

private theorem minorSection_minorPullback (a : M.AugmentedChowRing R) :
    minorSection F (minorPullback R F a) = Ideal.Quotient.mk _ a := by
  -- The `1` produced by `map_one` for `contractSection` and `restrictSection` is not syntactically
  -- the `1` of the multiplication in the quotient, so neither `rw [one_mul]` nor
  -- `simp only [one_mul]` fires; `one_mul` and `mul_one` are applied with their arguments given.
  by_cases hF : F = ⊤
  · -- For the top flat, `x_F = 0` and the quotient is trivial.
    subst hF
    have : annX (R := R) (⊤ : M.Flat) = ⊤ :=
      eq_top_iff.2 fun a _ ↦ by simp
    have := Ideal.Quotient.subsingleton_iff.2 this
    exact Subsingleton.elim _ _
  have : (minorSection F).comp (minorPullback R F) = Ideal.Quotient.mkₐ R (annX (R := R) F) := by
    refine algHom_ext_of_ne_top F hF (fun G hG ↦ ?_) fun e ↦ ?_
    · by_cases hGF : G ≤ F
      · have h : G < F := lt_of_le_of_ne hGF hG
        rw [AlgHom.comp_apply, minorPullback_x_of_lt F h, minorSection,
          Algebra.TensorProduct.lift_tmul, map_one]
        refine (one_mul (restrictSection F (x (iicOrderIso F ⟨G, h.le⟩)))).trans ?_
        rw [restrictSection_x F fun h' ↦ h.ne (congrArg Subtype.val
          ((iicOrderIso F).injective (h'.trans (Flat.iicOrderIso_mk_self F).symm)))]
        simp
      by_cases hFG : F ≤ G
      · have h : F < G := lt_of_le_of_ne hFG hG.symm
        rw [AlgHom.comp_apply, minorPullback_x_of_gt F h, minorSection,
          Algebra.TensorProduct.lift_tmul, map_one]
        refine (mul_one (contractSection F (ChowRing.x (iciOrderIso F ⟨G, h.le⟩)))).trans ?_
        rw [contractSection_x F fun h' ↦ h.ne' (congrArg Subtype.val
          ((iciOrderIso F).injective (h'.trans Flat.iciOrderIso_mk_self.symm)))]
        simp
      · rw [AlgHom.comp_apply, minorPullback_x_eq_zero_of_not_le_of_not_le F hFG hGF, map_zero,
          Ideal.Quotient.mkₐ_eq_mk, mk_x_eq_zero_of_not_le_of_not_le F hFG hGF]
    · rw [AlgHom.comp_apply, minorPullback_y, minorSection,
        Algebra.TensorProduct.lift_tmul, map_one]
      refine (one_mul (restrictSection F (y e))).trans ?_
      rw [restrictSection_y, Ideal.Quotient.mkₐ_eq_mk]
  exact DFunLike.congr_fun this a

variable (R) in
/-- The pushforward attached to a flat `F`: the linear map `A(M ／ F) ⊗ C(M ↾ F) → C(M)` sending
the pullback `φ(a)` of a class `a` to `x_F a`
(`Matroid.AugmentedChowRing.minorPushforward_minorPullback`). On a lifted monomial it is
multiplication by `x_F`. -/
noncomputable def minorPushforward :
    (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R →ₗ[R]
      M.AugmentedChowRing R :=
  ((annX F).liftQ (LinearMap.mulLeft (M.AugmentedChowRing R) (x F)) le_rfl).restrictScalars
    R ∘ₗ (minorSection F).toLinearMap

/-- The pushforward of the pullback of `a` is `x_F a`. Since the pullback is surjective, this
characterizes the pushforward. -/
@[simp]
theorem minorPushforward_minorPullback (a : M.AugmentedChowRing R) :
    minorPushforward R F (minorPullback R F a) = x F * a := by
  simp only [minorPushforward, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    minorSection_minorPullback, LinearMap.restrictScalars_apply, ← Ideal.Quotient.mk_eq_mk,
    Submodule.liftQ_apply, LinearMap.mulLeft_apply]

/-- The lifted monomial formula: on the pure tensor of the classes of polynomials `p` and `q`, the
pushforward is `x_F` times the product of their lifts to `C(M)`, obtained by sending `x_H` to
`x_{H ∪ F}` in `p`, and `x_G` to `x_G` and `y_e` to `y_e` in `q`. -/
theorem minorPushforward_mk_tmul_mk
    (p : MvPolynomial {H : (M ／ (F : Set α)).Flat // H ≠ ⊥ ∧ H ≠ ⊤} R)
    (q : MvPolynomial ({G : (M ↾ (F : Set α)).Flat // G ≠ ⊤} ⊕ (M ↾ (F : Set α)).E) R) :
    minorPushforward R F (Ideal.Quotient.mk ((M ／ (F : Set α)).chowIdeal R).toIdeal p ⊗ₜ
        Ideal.Quotient.mk ((M ↾ (F : Set α)).augmentedChowIdeal R).toIdeal q) =
      x F * (aeval (fun H ↦ x ((iciOrderIso F).symm H.val : M.Flat)) p *
        aeval (Sum.elim (fun G ↦ x ((iicOrderIso F).symm G.val : M.Flat)) fun e ↦ y e.val) q) := by
  rw [← minorPullback_contractLift_mul_restrictLift, minorPushforward_minorPullback]
  rfl

/-- The pushforward is the only linear map sending the pullback of each class `a` to `x_F a`. -/
theorem minorPushforward_unique
    {f : (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R →ₗ[R]
      M.AugmentedChowRing R}
    (hf : ∀ a, f (minorPullback R F a) = x F * a) : f = minorPushforward R F :=
  LinearMap.ext fun b ↦ by
    obtain ⟨a, rfl⟩ := minorPullback_surjective F b
    rw [hf, minorPushforward_minorPullback]

@[simp]
theorem minorPushforward_one : minorPushforward R F 1 = (x F : M.AugmentedChowRing R) := by
  -- `map_one` cannot be used for `φ(1) = 1`: instance synthesis finds `RingHomClass` but not
  -- `OneHomClass` for `minorPullback`, whose target's `One` instance comes from the tensor
  -- product rather than from its semiring structure. The underlying ring map is used instead.
  rw [← mul_one (x F), ← minorPushforward_minorPullback]
  exact congrArg _ (minorPullback R F).toRingHom.map_one.symm

/-- The projection formula: the pushforward is linear over `C(M)`, acting on
`A(M ／ F) ⊗ C(M ↾ F)` through the pullback. -/
theorem minorPushforward_minorPullback_mul (a : M.AugmentedChowRing R)
    (b : (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R) :
    minorPushforward R F (minorPullback R F a * b) = a * minorPushforward R F b := by
  obtain ⟨b, rfl⟩ := minorPullback_surjective F b
  rw [← map_mul, minorPushforward_minorPullback, minorPushforward_minorPullback, mul_left_comm]

/-- The pullback of the pushforward of `b` is `φ(x_F) b`. -/
theorem minorPullback_minorPushforward
    (b : (M ／ (F : Set α)).ChowRing R ⊗[R] (M ↾ (F : Set α)).AugmentedChowRing R) :
    minorPullback R F (minorPushforward R F b) = minorPullback R F (x F) * b := by
  obtain ⟨a, rfl⟩ := minorPullback_surjective F b
  rw [minorPushforward_minorPullback, map_mul]

/-- The pushforward raises degrees by one, for the grading of `A(M ／ F) ⊗ C(M ↾ F)` by total
degree. -/
theorem isHomogeneous_minorPushforward :
    (minorPushforward R F).IsHomogeneous
      ((InternalGrading.ofDecomposition ((M ／ (F : Set α)).chowGrading R)).tensorProduct
        (InternalGrading.ofDecomposition ((M ↾ (F : Set α)).augmentedChowGrading R))).piece
      (M.augmentedChowGrading R) 1 := by
  refine LinearMap.isHomogeneous_def.2 fun k b hb ↦ ?_
  refine TauCeti.InternalGrading.tensorProduct_piece_le_of_add_eq _ _
    (C := (M.augmentedChowGrading R (k + 1)).comap (minorPushforward R F))
    (fun p q hpq a ha b hb ↦ ?_) hb
  rw [TauCeti.InternalGrading.ofDecomposition_piece] at ha hb
  obtain ⟨p', hp', rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).1 ha
  obtain ⟨q', hq', rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).1 hb
  rw [Submodule.mem_comap, ← minorPullback_contractLift_mul_restrictLift,
    minorPushforward_minorPullback, ← hpq, ← mul_assoc, show p + q + 1 = 1 + p + q by omega]
  refine SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (x_mem_augmentedChowGrading F) ?_) ?_
  · refine ((mem_homogeneousSubmodule _ _).1 hp').aeval_mem fun H ↦ ?_
    exact x_mem_augmentedChowGrading _
  · refine ((mem_homogeneousSubmodule _ _).1 hq').aeval_mem fun v ↦ ?_
    rcases v with G | e
    exacts [x_mem_augmentedChowGrading _, y_mem_augmentedChowGrading _]

end AugmentedChowRing

end Matroid
