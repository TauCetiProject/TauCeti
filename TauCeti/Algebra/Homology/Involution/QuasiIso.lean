/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.Involution.HomotopyFixedPoints
public import TauCeti.Algebra.Homology.Involution.HomotopyOrbits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.Algebra.Homology.Embedding.Regrade
import TauCeti.Algebra.Homology.HomologicalComplex.Refinements
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Opposite
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Products

/-!
# Homotopy fixed points and homotopy orbits preserve quasi-isomorphisms

Let `f : X ⟶ Y` be a chain map between complexes with involutions which commutes with the
involutions. If `f` is a quasi-isomorphism of the underlying complexes, then so is the induced map
`X^{hC₂} ⟶ Y^{hC₂}` of homotopy fixed points
(`ChainComplex.quasiIso_homotopyFixedPointsMap`). No homotopy inverse of `f` commuting with the
involutions is needed.

This holds one degree at a time: `X^{hC₂} ⟶ Y^{hC₂}` is a quasi-isomorphism in degree `n` as soon
as `f` is one in all degrees at least `n` (`ChainComplex.quasiIsoAt_homotopyFixedPointsMap`). In
particular the homology of `X^{hC₂}` vanishes in degree `n` when that of `X` vanishes in all degrees
at least `n` (`ChainComplex.exactAt_homotopyFixedPoints`).

For the complex `Hom_R(DC, C)` of a complex `C` of finitely generated projective modules, with the
involution transposing a map, the homology groups of the homotopy fixed points are Ranicki's groups
of symmetric structures on `C`. A homotopy equivalence `C ⟶ C'` induces a quasi-isomorphism
`Hom_R(DC, C) ⟶ Hom_R(DC', C')` commuting with transposition, which in general has no inverse up
to homotopies commuting with transposition. The theorem of this file applies nevertheless, and
gives the invariance of the groups of symmetric structures under homotopy equivalences.

For homotopy fixed points the complexes take values in an abelian category with exact countable
products (`CategoryTheory.Limits.CountableAB4Star`), such as modules over a ring or abelian groups.

**Homotopy orbits.** The same holds for the homotopy orbits `X_{hC₂} ⟶ Y_{hC₂}`
(`ChainComplex.quasiIso_homotopyOrbitsMap`), now in an abelian category with exact countable
coproducts (`CategoryTheory.Limits.CountableAB4`). Here the homology in degree `n` only depends on
the degrees at most `n`: the map is a quasi-isomorphism in degree `n` as soon as `f` is one in all
degrees at most `n` (`ChainComplex.quasiIsoAt_homotopyOrbitsMap`). Applied to `Hom_R(DC, C)`, this
gives the invariance of Ranicki's groups of quadratic structures under homotopy equivalences.

## Main results

* `ChainComplex.quasiIsoAt_homotopyFixedPointsMap`: if `f` is a quasi-isomorphism in all degrees at
  least `n`, then `X^{hC₂} ⟶ Y^{hC₂}` is a quasi-isomorphism in degree `n`.
* `ChainComplex.mono_homologyMap_homotopyFixedPointsMap`: it is a monomorphism on `H_n` when `f` is
  a quasi-isomorphism in all degrees above `n` and a monomorphism on `H_n`.
* `ChainComplex.quasiIso_homotopyFixedPointsMap`: homotopy fixed points preserve
  quasi-isomorphisms.
* `ChainComplex.exactAt_homotopyFixedPoints`, `ChainComplex.acyclic_homotopyFixedPoints`: vanishing
  of the homology of the homotopy fixed points.
* `ChainComplex.quasiIsoAt_homotopyOrbitsMap`, `ChainComplex.quasiIso_homotopyOrbitsMap`,
  `ChainComplex.exactAt_homotopyOrbits`, `ChainComplex.acyclic_homotopyOrbits`: the analogues for
  homotopy orbits.

## Implementation notes

Both parts of the statement about `H_n` say that a pair `(x, y)`, of elements of `X^{hC₂}` and
`Y^{hC₂}` with `d x = 0` and `f x = d y`, is of the form `x = d u`, `y = f u + d v` up to a
refinement. The coefficients of `u` and `v` in positions below `k` are found by induction on `k`,
since the coefficient of `d u` in position `k` is `d u_k` up to terms in `u_{k - 1}`. This needs a
new refinement for every `k`. Exactness of countable products gives a common refinement
(`CategoryTheory.Limits.exists_common_refinement`), over which the solutions for different `k` need
not be compatible; but their differences solve the same problem one degree higher, so they can be
corrected by boundaries, again over a common refinement, and then have a limit.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104 (the `Q`-groups and their homotopy invariance).
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite

universe v u

namespace ChainComplex

section Coefficients

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasProductsOfShape ℕ C]
  {X : ChainComplex C ℤ} {T : X ⟶ X} {hT : T ≫ T = 𝟙 X}

/-- If the coefficients of `φ` in positions below `k` vanish, then the coefficient of `d φ` in
position `k` is `d φ_k`. -/
private lemma comp_d_coeff_of_forall_lt {n m : ℤ} (h : m + 1 = n) {A : C}
    {φ : A ⟶ (X.homotopyFixedPoints T hT).X n} {k : ℕ}
    (hφ : ∀ s < k, φ ≫ X.homotopyFixedPointsCoeff T hT n s = 0) :
    φ ≫ (X.homotopyFixedPoints T hT).d n m ≫ X.homotopyFixedPointsCoeff T hT m k =
      φ ≫ X.homotopyFixedPointsCoeff T hT n k ≫ X.d (n + k) (m + k) := by
  rcases k with _ | k
  · rw [homotopyFixedPoints_d_coeff_zero]
  · rw [homotopyFixedPoints_d_coeff_succ _ _ _ h, Preadditive.comp_add, Linear.comp_units_smul,
      reassoc_of% (hφ k k.lt_succ_self), zero_comp, smul_zero, add_zero]

/-- If the coefficients of `φ` in positions below `k` vanish, then so do those of `d φ`. -/
private lemma comp_d_coeff_eq_zero_of_forall_lt {n m : ℤ} (h : m + 1 = n) {A : C}
    {φ : A ⟶ (X.homotopyFixedPoints T hT).X n} {k : ℕ}
    (hφ : ∀ s < k, φ ≫ X.homotopyFixedPointsCoeff T hT n s = 0) {s : ℕ} (hs : s < k) :
    φ ≫ (X.homotopyFixedPoints T hT).d n m ≫ X.homotopyFixedPointsCoeff T hT m s = 0 := by
  rw [comp_d_coeff_of_forall_lt h fun t ht ↦ hφ t (ht.trans hs), reassoc_of% (hφ s hs), zero_comp]

/-- A sequence `φ_k` of elements of `X^{hC₂}` such that `φ_{k + 1}` and `φ_k` have the same
coefficients in positions below `k` has a limit. -/
private lemma exists_forall_lt_coeff_eq_zero {n : ℤ} {A : C}
    (φ : ℕ → (A ⟶ (X.homotopyFixedPoints T hT).X n))
    (hφ : ∀ k, ∀ s < k, (φ (k + 1) - φ k) ≫ X.homotopyFixedPointsCoeff T hT n s = 0) :
    ∃ ψ : A ⟶ (X.homotopyFixedPoints T hT).X n,
      ∀ k, ∀ s < k, (φ k - ψ) ≫ X.homotopyFixedPointsCoeff T hT n s = 0 := by
  refine ⟨X.homotopyFixedPointsLift T hT n fun s ↦
    φ (s + 1) ≫ X.homotopyFixedPointsCoeff T hT n s, fun k s hs ↦ ?_⟩
  rw [Preadditive.sub_comp, homotopyFixedPointsLift_coeff, sub_eq_zero]
  induction k, hs using Nat.le_induction with
  | base => rfl
  | succ k hs ih => rw [← ih, ← sub_eq_zero, ← Preadditive.sub_comp, hφ k s hs]

end Coefficients

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  {X Y : ChainComplex C ℤ} {T : X ⟶ X} {T' : Y ⟶ Y} (hT : T ≫ T = 𝟙 X) (hT' : T' ≫ T' = 𝟙 Y)
  (f : X ⟶ Y) (hf : T ≫ f = f ≫ T')

/-- One step of the construction. Let `(x, y)` be a pair whose coefficients in positions below `k`
vanish, and which satisfies `d x = 0` and `f x = d y` in position `k`. Up to a refinement, there is
a pair `(u, v)` such that the coefficients of `x - d u` and `y - f u - d v` vanish in all positions
up to `k`. When `x_k = 0`, this does not need `H(f)` to be a monomorphism in the degree of `x_k`. -/
private lemma exists_correction {i l m n : ℤ} (him : i + 1 = m) (hmn : m + 1 = n)
    (hnl : n + 1 = l) (k : ℕ) (he : Epi (homologyMap f (n + k))) {A : C}
    (x : A ⟶ (X.homotopyFixedPoints T hT).X m) (y : A ⟶ (Y.homotopyFixedPoints T' hT').X n)
    (hm : Mono (homologyMap f (m + k)) ∨ x ≫ X.homotopyFixedPointsCoeff T hT m k = 0)
    (hx : (x ≫ (X.homotopyFixedPoints T hT).d m i) ≫
      X.homotopyFixedPointsCoeff T hT i k = 0)
    (hxy : (x ≫ (homotopyFixedPointsMap hT hT' f hf).f m -
      y ≫ (Y.homotopyFixedPoints T' hT').d n m) ≫ Y.homotopyFixedPointsCoeff T' hT' m k = 0)
    (hx₀ : ∀ s < k, x ≫ X.homotopyFixedPointsCoeff T hT m s = 0)
    (hy₀ : ∀ s < k, y ≫ Y.homotopyFixedPointsCoeff T' hT' n s = 0) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (u : A' ⟶ (X.homotopyFixedPoints T hT).X n)
      (v : A' ⟶ (Y.homotopyFixedPoints T' hT').X l), ∀ s < k + 1,
      (π ≫ x - u ≫ (X.homotopyFixedPoints T hT).d n m) ≫
        X.homotopyFixedPointsCoeff T hT m s = 0 ∧
      (π ≫ y - u ≫ (homotopyFixedPointsMap hT hT' f hf).f n -
        v ≫ (Y.homotopyFixedPoints T' hT').d l n) ≫
          Y.homotopyFixedPointsCoeff T' hT' n s = 0 := by
  rw [Category.assoc, comp_d_coeff_of_forall_lt him hx₀, ← Category.assoc] at hx
  rw [Preadditive.sub_comp, Category.assoc, Category.assoc, homotopyFixedPointsMap_f_coeff,
    comp_d_coeff_of_forall_lt hmn hy₀, sub_eq_zero, ← Category.assoc, ← Category.assoc] at hxy
  -- The coefficients in position `k` satisfy the same equations, in `X` and `Y`.
  obtain ⟨A', π, _, u, v, hu, hv⟩ : ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π)
      (u : A' ⟶ X.X (n + k)) (v : A' ⟶ Y.X (l + k)),
      π ≫ x ≫ X.homotopyFixedPointsCoeff T hT m k = u ≫ X.d (n + k) (m + k) ∧
      π ≫ y ≫ Y.homotopyFixedPointsCoeff T' hT' n k =
        u ≫ f.f (n + k) + v ≫ Y.d (l + k) (n + k) := by
    have hl : (ComplexShape.down ℤ).prev (n + k) = l + k :=
      (ComplexShape.down ℤ).prev_eq' (by simp; omega)
    have hn : (ComplexShape.down ℤ).next (n + k) = m + k :=
      (ComplexShape.down ℤ).next_eq' (by simp; omega)
    rcases hm with hm | hx₁
    · exact (epi_and_mono_homologyMap_iff_up_to_refinements f _ _ _ (i + k) hl hn
        ((ComplexShape.down ℤ).prev_eq' (by simp; omega))
        ((ComplexShape.down ℤ).next_eq' (by simp; omega))).1 ⟨he, hm⟩ _ hx _ hxy
    · obtain ⟨A', π, hπ, u, hu, v, hv⟩ :=
        (epi_homologyMap_iff_up_to_refinements f _ _ _ hl hn).1 he _
          (by rw [← hxy, hx₁, zero_comp])
      exact ⟨A', π, hπ, u, v, by rw [hx₁, hu, comp_zero], hv⟩
  have hu₀ : ∀ s < k,
      X.homotopyFixedPointsSingle T hT n k u ≫ X.homotopyFixedPointsCoeff T hT n s = 0 :=
    fun s hs ↦ X.homotopyFixedPointsSingle_coeff_of_ne T hT n hs.ne u
  have hv₀ : ∀ s < k,
      Y.homotopyFixedPointsSingle T' hT' l k v ≫ Y.homotopyFixedPointsCoeff T' hT' l s = 0 :=
    fun s hs ↦ Y.homotopyFixedPointsSingle_coeff_of_ne T' hT' l hs.ne v
  refine ⟨A', π, inferInstance, X.homotopyFixedPointsSingle T hT n k u,
    Y.homotopyFixedPointsSingle T' hT' l k v, fun s hs ↦ ?_⟩
  simp only [Preadditive.sub_comp, Category.assoc, homotopyFixedPointsMap_f_coeff]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
  · rw [hx₀ s hs, comp_d_coeff_eq_zero_of_forall_lt hmn hu₀ hs, hy₀ s hs,
      comp_d_coeff_eq_zero_of_forall_lt hnl hv₀ hs, reassoc_of% (hu₀ s hs)]
    simp
  · rw [comp_d_coeff_of_forall_lt hmn hu₀, comp_d_coeff_of_forall_lt hnl hv₀,
      homotopyFixedPointsSingle_coeff_self_assoc, homotopyFixedPointsSingle_coeff_self_assoc,
      homotopyFixedPointsSingle_coeff_self_assoc, hu, hv]
    simp

/-- A pair `(x, y)` satisfying `d x = 0` and `f x = d y` in positions below `k` is, up to a
refinement, of the form `x = d u`, `y = f u + d v` in positions below `k`. -/
private lemma exists_lift_below {i l m n : ℤ} (him : i + 1 = m) (hmn : m + 1 = n) (hnl : n + 1 = l)
    (he : ∀ j, n ≤ j → Epi (homologyMap f j)) (hm : ∀ j, n ≤ j → Mono (homologyMap f j)) (k : ℕ)
    {A : C} (x : A ⟶ (X.homotopyFixedPoints T hT).X m) (y : A ⟶ (Y.homotopyFixedPoints T' hT').X n)
    (hm₀ : Mono (homologyMap f m) ∨ x ≫ X.homotopyFixedPointsCoeff T hT m 0 = 0)
    (hx : ∀ s < k, (x ≫ (X.homotopyFixedPoints T hT).d m i) ≫
      X.homotopyFixedPointsCoeff T hT i s = 0)
    (hxy : ∀ s < k, (x ≫ (homotopyFixedPointsMap hT hT' f hf).f m -
      y ≫ (Y.homotopyFixedPoints T' hT').d n m) ≫ Y.homotopyFixedPointsCoeff T' hT' m s = 0) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (u : A' ⟶ (X.homotopyFixedPoints T hT).X n)
      (v : A' ⟶ (Y.homotopyFixedPoints T' hT').X l), ∀ s < k,
      (π ≫ x - u ≫ (X.homotopyFixedPoints T hT).d n m) ≫
        X.homotopyFixedPointsCoeff T hT m s = 0 ∧
      (π ≫ y - u ≫ (homotopyFixedPointsMap hT hT' f hf).f n -
        v ≫ (Y.homotopyFixedPoints T' hT').d l n) ≫ Y.homotopyFixedPointsCoeff T' hT' n s = 0 := by
  rcases k with _ | k
  · exact ⟨A, 𝟙 A, inferInstance, 0, 0, by simp⟩
  induction k with
  | zero =>
    obtain ⟨A₁, π₁, _, u₁, v₁, h₁⟩ := exists_correction hT hT' f hf him hmn hnl 0 (he _ (by simp))
      x y (hm₀.imp_left fun h ↦ by rwa [Nat.cast_zero, add_zero]) (hx 0 one_pos) (hxy 0 one_pos)
      (by simp) (by simp)
    exact ⟨A₁, π₁, inferInstance, u₁, v₁, h₁⟩
  | succ k ih =>
    obtain ⟨A₁, π₁, _, u₁, v₁, h₁⟩ :=
      ih (fun s hs ↦ hx s (by omega)) fun s hs ↦ hxy s (by omega)
    -- Correct the error of the solution `(u₁, v₁)` below `k + 1` in position `k + 1`.
    obtain ⟨A₂, π₂, _, u₂, v₂, h₂⟩ := exists_correction hT hT' f hf him hmn hnl (k + 1)
      (he _ (by omega))
      (π₁ ≫ x - u₁ ≫ (X.homotopyFixedPoints T hT).d n m)
      (π₁ ≫ y - u₁ ≫ (homotopyFixedPointsMap hT hT' f hf).f n -
        v₁ ≫ (Y.homotopyFixedPoints T' hT').d l n)
      (.inl (hm _ (by omega)))
      (by simpa [Preadditive.sub_comp] using π₁ ≫= hx (k + 1) (by omega))
      (by simpa [Preadditive.sub_comp, Preadditive.comp_sub] using π₁ ≫= hxy (k + 1) (by omega))
      (fun s hs ↦ (h₁ s hs).1) fun s hs ↦ (h₁ s hs).2
    refine ⟨A₂, π₂ ≫ π₁, inferInstance, π₂ ≫ u₁ + u₂, π₂ ≫ v₁ + v₂, fun s hs ↦ ?_⟩
    rw [← (h₂ s hs).1, ← (h₂ s hs).2]
    constructor <;> congr 1 <;>
      simp only [Preadditive.comp_sub, Preadditive.add_comp, Category.assoc] <;> abel

variable [CountableAB4Star C]

/-- The solutions of `exists_lift_below` for all `k` at once, over a single refinement. -/
private lemma exists_lift_below_forall {i l m n : ℤ} (him : i + 1 = m) (hmn : m + 1 = n)
    (hnl : n + 1 = l)
    (he : ∀ j, n ≤ j → Epi (homologyMap f j)) (hm : ∀ j, n ≤ j → Mono (homologyMap f j))
    {A : C} (x : ℕ → (A ⟶ (X.homotopyFixedPoints T hT).X m))
    (y : ℕ → (A ⟶ (Y.homotopyFixedPoints T' hT').X n))
    (hm₀ : Mono (homologyMap f m) ∨ ∀ k, x k ≫ X.homotopyFixedPointsCoeff T hT m 0 = 0)
    (hx : ∀ k, ∀ s < k, (x k ≫ (X.homotopyFixedPoints T hT).d m i) ≫
      X.homotopyFixedPointsCoeff T hT i s = 0)
    (hxy : ∀ k, ∀ s < k, (x k ≫ (homotopyFixedPointsMap hT hT' f hf).f m -
      y k ≫ (Y.homotopyFixedPoints T' hT').d n m) ≫ Y.homotopyFixedPointsCoeff T' hT' m s = 0) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (u : ℕ → (A' ⟶ (X.homotopyFixedPoints T hT).X n))
      (v : ℕ → (A' ⟶ (Y.homotopyFixedPoints T' hT').X l)), ∀ k, ∀ s < k,
      (π ≫ x k - u k ≫ (X.homotopyFixedPoints T hT).d n m) ≫
        X.homotopyFixedPointsCoeff T hT m s = 0 ∧
      (π ≫ y k - u k ≫ (homotopyFixedPointsMap hT hT' f hf).f n -
        v k ≫ (Y.homotopyFixedPoints T' hT').d l n) ≫
          Y.homotopyFixedPointsCoeff T' hT' n s = 0 := by
  choose B π hπ u v h using fun k ↦
    exists_lift_below hT hT' f hf him hmn hnl he hm k (x k) (y k)
      (hm₀.imp_right fun h ↦ h k) (hx k) (hxy k)
  obtain ⟨A', ρ, _, p, hp⟩ := exists_common_refinement π (𝟙 A)
  simp only [Category.comp_id] at hp
  refine ⟨A', ρ, inferInstance, fun k ↦ p k ≫ u k, fun k ↦ p k ≫ v k, fun k s hs ↦ ⟨?_, ?_⟩⟩
  · simpa [Preadditive.comp_sub, Preadditive.sub_comp, reassoc_of% (hp k)]
      using p k ≫= (h k s hs).1
  · simpa [Preadditive.comp_sub, Preadditive.sub_comp, reassoc_of% (hp k)]
      using p k ≫= (h k s hs).2

/-- The solutions of `exists_lift_below` can be chosen so that those for `k + 1` and `k` have the
same coefficients in positions below `k`. -/
private lemma exists_compatible_lift_below {i m n : ℤ} (him : i + 1 = m) (hmn : m + 1 = n)
    (he : ∀ j, n ≤ j → Epi (homologyMap f j)) (hm : ∀ j, n ≤ j → Mono (homologyMap f j))
    {A : C} (x : A ⟶ (X.homotopyFixedPoints T hT).X m) (y : A ⟶ (Y.homotopyFixedPoints T' hT').X n)
    (hm₀ : Mono (homologyMap f m) ∨ x ≫ X.homotopyFixedPointsCoeff T hT m 0 = 0)
    (hx : x ≫ (X.homotopyFixedPoints T hT).d m i = 0)
    (hxy : x ≫ (homotopyFixedPointsMap hT hT' f hf).f m =
      y ≫ (Y.homotopyFixedPoints T' hT').d n m) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (u : ℕ → (A' ⟶ (X.homotopyFixedPoints T hT).X n))
      (v : ℕ → (A' ⟶ (Y.homotopyFixedPoints T' hT').X (n + 1))), ∀ k, ∀ s < k,
      (π ≫ x - u k ≫ (X.homotopyFixedPoints T hT).d n m) ≫
        X.homotopyFixedPointsCoeff T hT m s = 0 ∧
      (π ≫ y - u k ≫ (homotopyFixedPointsMap hT hT' f hf).f n -
        v k ≫ (Y.homotopyFixedPoints T' hT').d (n + 1) n) ≫
          Y.homotopyFixedPointsCoeff T' hT' n s = 0 ∧
      (u (k + 1) - u k) ≫ X.homotopyFixedPointsCoeff T hT n s = 0 ∧
      (v (k + 1) - v k) ≫ Y.homotopyFixedPointsCoeff T' hT' (n + 1) s = 0 := by
  -- Let `(u k, v k)` be a solution in positions below `k`, for every `k`.
  obtain ⟨A₁, π₁, _, u, v, h₁⟩ := exists_lift_below_forall hT hT' f hf him hmn rfl he hm
    (fun _ ↦ x) (fun _ ↦ y) (hm₀.imp_right fun h _ ↦ h) (fun _ _ _ ↦ by rw [hx, zero_comp])
    fun _ _ _ ↦ by rw [hxy, sub_self, zero_comp]
  -- The differences of consecutive solutions satisfy the hypotheses of the lifting problem one
  -- degree higher, so they are given by `d (a k)` and `f (a k) + d (b k)` in positions below `k`.
  obtain ⟨A₂, π₂, _, a, b, h₂⟩ := exists_lift_below_forall hT hT' f hf hmn rfl rfl
    (fun j hj ↦ he j (by omega)) (fun j hj ↦ hm j (by omega))
    (fun k ↦ u (k + 1) - u k) (fun k ↦ v k - v (k + 1)) (.inl (hm n le_rfl))
    (fun k s hs ↦ by
      have h := (h₁ k s hs).1
      have h' := (h₁ (k + 1) s (by omega)).1
      simp only [Preadditive.sub_comp] at h h' ⊢
      grind)
    fun k s hs ↦ by
      have h := (h₁ k s hs).2
      have h' := (h₁ (k + 1) s (by omega)).2
      simp only [Preadditive.sub_comp] at h h' ⊢
      grind
  -- Subtract these boundaries, summed over all smaller positions.
  refine ⟨A₂, π₂ ≫ π₁, inferInstance,
    fun k ↦ π₂ ≫ u k - ∑ j ∈ Finset.range k, a j ≫ (X.homotopyFixedPoints T hT).d (n + 1) n,
    fun k ↦ π₂ ≫ v k + ∑ j ∈ Finset.range k, (a j ≫ (homotopyFixedPointsMap hT hT' f hf).f (n + 1) +
      b j ≫ (Y.homotopyFixedPoints T' hT').d (n + 1 + 1) (n + 1)), fun k s hs ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.sum_comp]
      using π₂ ≫= (h₁ k s hs).1
  · have h := π₂ ≫= (h₁ k s hs).2
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp,
      Preadditive.sum_comp, Category.assoc, Hom.comm, d_comp_d, comp_zero, add_zero] at h ⊢
    grind
  · have h := (h₂ k s hs).1
    simp only [Finset.sum_range_succ, Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.add_comp] at h ⊢
    grind
  · have h := (h₂ k s hs).2
    simp only [Finset.sum_range_succ, Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.add_comp] at h ⊢
    grind

/-- A pair `(x, y)` satisfying `d x = 0` and `f x = d y` is, up to a refinement, of the form
`x = d u`, `y = f u + d v`. -/
private lemma exists_lift {i m n : ℤ} (him : i + 1 = m) (hmn : m + 1 = n)
    (he : ∀ j, n ≤ j → Epi (homologyMap f j)) (hm : ∀ j, n ≤ j → Mono (homologyMap f j))
    {A : C} (x : A ⟶ (X.homotopyFixedPoints T hT).X m) (y : A ⟶ (Y.homotopyFixedPoints T' hT').X n)
    (hm₀ : Mono (homologyMap f m) ∨ x ≫ X.homotopyFixedPointsCoeff T hT m 0 = 0)
    (hx : x ≫ (X.homotopyFixedPoints T hT).d m i = 0)
    (hxy : x ≫ (homotopyFixedPointsMap hT hT' f hf).f m =
      y ≫ (Y.homotopyFixedPoints T' hT').d n m) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (u : A' ⟶ (X.homotopyFixedPoints T hT).X n)
      (v : A' ⟶ (Y.homotopyFixedPoints T' hT').X (n + 1)),
      π ≫ x = u ≫ (X.homotopyFixedPoints T hT).d n m ∧
      π ≫ y = u ≫ (homotopyFixedPointsMap hT hT' f hf).f n +
        v ≫ (Y.homotopyFixedPoints T' hT').d (n + 1) n := by
  obtain ⟨A', π, _, u, v, h⟩ :=
    exists_compatible_lift_below hT hT' f hf him hmn he hm x y hm₀ hx hxy
  -- The compatible solutions `(u k, v k)` have a limit `(u', v')`.
  obtain ⟨u', hu'⟩ := exists_forall_lt_coeff_eq_zero u fun k s hs ↦ (h k s hs).2.2.1
  obtain ⟨v', hv'⟩ := exists_forall_lt_coeff_eq_zero v fun k s hs ↦ (h k s hs).2.2.2
  refine ⟨A', π, inferInstance, u', v', homotopyFixedPoints_hom_ext fun s ↦ ?_,
    homotopyFixedPoints_hom_ext fun s ↦ ?_⟩
  · have h₁ := (h (s + 1) s s.lt_succ_self).1
    have h₂ := comp_d_coeff_eq_zero_of_forall_lt hmn (hu' (s + 1)) s.lt_succ_self
    simp only [Preadditive.sub_comp, Category.assoc] at h₁ h₂ ⊢
    grind
  · have h₁ := (h (s + 1) s s.lt_succ_self).2.1
    have h₂ := comp_d_coeff_eq_zero_of_forall_lt rfl (hv' (s + 1)) s.lt_succ_self
    have h₃ := hu' (s + 1) s s.lt_succ_self =≫ f.f _
    simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, zero_comp,
      homotopyFixedPointsMap_f_coeff] at h₁ h₂ h₃ ⊢
    grind

/-- Let `f : X ⟶ Y` be a chain map commuting with the involutions. If `H_n(f)` is a monomorphism and
`f` is a quasi-isomorphism in all degrees above `n`, then the map `X^{hC₂} ⟶ Y^{hC₂}` induces a
monomorphism on `H_n`. -/
theorem mono_homologyMap_homotopyFixedPointsMap {n : ℤ} [Mono (homologyMap f n)]
    (h : ∀ j, n < j → QuasiIsoAt f j) :
    Mono (homologyMap (homotopyFixedPointsMap hT hT' f hf) n) := by
  rw [mono_homologyMap_iff_up_to_refinements _ (n + 1) n (n - 1)
    ((ComplexShape.down ℤ).prev_eq' (by simp)) ((ComplexShape.down ℤ).next_eq' (by simp))]
  intro A x hx y hxy
  obtain ⟨A', π, hπ, u, -, hu, -⟩ := exists_lift hT hT' f hf (sub_add_cancel n 1) rfl
    (fun j hj ↦ have := h j (by omega); inferInstance)
    (fun j hj ↦ have := h j (by omega); inferInstance) x y (.inl inferInstance) hx hxy
  exact ⟨A', π, hπ, u, hu⟩

/-- **Homotopy fixed points and homology, one degree at a time.** Let `f : X ⟶ Y` be a chain map
commuting with the involutions. If `f` is a quasi-isomorphism in all degrees at least `n`, then the
induced map `X^{hC₂} ⟶ Y^{hC₂}` is a quasi-isomorphism in degree `n`. -/
theorem quasiIsoAt_homotopyFixedPointsMap {n : ℤ} (h : ∀ j, n ≤ j → QuasiIsoAt f j) :
    QuasiIsoAt (homotopyFixedPointsMap hT hT' f hf) n := by
  have := h n le_rfl
  have := mono_homologyMap_homotopyFixedPointsMap hT hT' f hf fun j hj ↦ h j hj.le
  have : Epi (homologyMap (homotopyFixedPointsMap hT hT' f hf) n) := by
    rw [epi_homologyMap_iff_up_to_refinements _ (n + 1) n (n - 1)
      ((ComplexShape.down ℤ).prev_eq' (by simp)) ((ComplexShape.down ℤ).next_eq' (by simp))]
    intro A y hy
    obtain ⟨A', π, hπ, u, v, hu, hv⟩ := exists_lift hT hT' f hf (sub_add_cancel (n - 1) 1)
      (sub_add_cancel n 1) (fun j hj ↦ have := h j hj; inferInstance)
      (fun j hj ↦ have := h j hj; inferInstance) 0 y (.inr zero_comp) zero_comp
      (by rw [hy, zero_comp])
    exact ⟨A', π, hπ, u, by rw [← hu, comp_zero], v, hv⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_of_mono_of_epi _

/-- **Homotopy fixed points preserve quasi-isomorphisms.** A quasi-isomorphism `f : X ⟶ Y`
commuting with the involutions induces a quasi-isomorphism `X^{hC₂} ⟶ Y^{hC₂}`. -/
instance quasiIso_homotopyFixedPointsMap [QuasiIso f] :
    QuasiIso (homotopyFixedPointsMap hT hT' f hf) where
  quasiIsoAt _ := quasiIsoAt_homotopyFixedPointsMap hT hT' f hf fun _ _ ↦ inferInstance

/-- The homology of `X^{hC₂}` vanishes in degree `n` when that of `X` vanishes in all degrees at
least `n`. -/
theorem exactAt_homotopyFixedPoints {n : ℤ} (h : ∀ j, n ≤ j → X.ExactAt j) :
    (X.homotopyFixedPoints T hT).ExactAt n := by
  -- The zero endomorphism of `X` is a quasi-isomorphism in degrees at least `n`, hence so is the
  -- zero endomorphism of `X^{hC₂}` in degree `n`.
  have := quasiIsoAt_homotopyFixedPointsMap hT hT (0 : X ⟶ X) (by simp) fun j hj ↦
    (quasiIsoAt_iff_exactAt _ j (h j hj)).2 (h j hj)
  rw [homotopyFixedPointsMap_zero] at this
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_mono (homologyMap (0 : X.homotopyFixedPoints T hT ⟶ X.homotopyFixedPoints T hT) n),
    homologyMap_zero, comp_zero, comp_zero]

/-- The homotopy fixed points of an acyclic complex are acyclic. -/
theorem acyclic_homotopyFixedPoints (h : X.Acyclic) : (X.homotopyFixedPoints T hT).Acyclic :=
  fun _ ↦ exactAt_homotopyFixedPoints hT fun _ _ ↦ h _

/-! ### Homotopy orbits

The opposite of the homotopy orbits of an involution is the complex of homotopy fixed points of the
opposite involution, so the statements for homotopy orbits follow from those above in the opposite
category. -/

section Opposite

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The opposite of a chain complex, regraded as a chain complex. -/
private abbrev opChain (X : ChainComplex C ℤ) : ChainComplex Cᵒᵖ ℤ :=
  restriction (c' := ComplexShape.up ℤ) X.op ComplexShape.embeddingDownIntUpInt

/-- The chain map between the regraded opposite complexes induced by a chain map. -/
private abbrev opChainMap {X Y : ChainComplex C ℤ} (f : X ⟶ Y) : opChain Y ⟶ opChain X :=
  restrictionMap (c' := ComplexShape.up ℤ)
    ((opFunctor C (ComplexShape.down ℤ)).map f.op) ComplexShape.embeddingDownIntUpInt

variable {X Y : ChainComplex C ℤ} {T : X ⟶ X} {T' : Y ⟶ Y}

/-- The opposite of an involution is an involution. -/
private lemma opChainMap_self (hT : T ≫ T = 𝟙 X) :
    opChainMap T ≫ opChainMap T = 𝟙 (opChain X) := by
  ext i : 1
  exact congr((Hom.f $hT (-i)).op)

/-- The opposite of a chain map commuting with the involutions commutes with their opposites. -/
private lemma opChainMap_comm {f : X ⟶ Y} (hf : T ≫ f = f ≫ T') :
    opChainMap T' ≫ opChainMap f = opChainMap f ≫ opChainMap T := by
  ext i : 1
  exact congr((Hom.f $hf (-i)).op).symm

variable [HasCoproductsOfShape ℕ C] (hT : T ≫ T = 𝟙 X) (hT' : T' ≫ T' = 𝟙 Y)

/-- The inclusions of the summands of `X_{hC₂}` are compatible with identifications of degrees. -/
private lemma homotopyOrbitsIncl_op_comp_XIsoOfEq {n a b : ℤ} (s : ℕ) (hab : a = b)
    (h : -a + s = -n) :
    (X.homotopyOrbitsIncl T hT s h).op ≫ ((opChain X).XIsoOfEq hab).hom =
      (X.homotopyOrbitsIncl T hT s (hab ▸ h)).op := by
  subst hab
  exact Category.comp_id _

/-- The comparison between the opposite of the homotopy orbits of `T` and the homotopy fixed points
of the opposite of `T`: the coefficient in position `s` is the opposite of the inclusion
`x ↦ x ⊗ e_s`. -/
private noncomputable def opOrbitsHom : opChain (X.homotopyOrbits T hT) ⟶
    (opChain X).homotopyFixedPoints (opChainMap T) (opChainMap_self hT) where
  f n := (opChain X).homotopyFixedPointsLift _ _ n fun s ↦
    (X.homotopyOrbitsIncl T hT s (show -(n + s) + s = -n by omega)).op
  comm' n m h := by
    simp only [ComplexShape.down_Rel] at h
    ext s
    -- Terms and differentials of the opposite complex are those of `X` by definition, so both sides
    -- are the opposites of the two sides of the formulas for the differential of `X_{hC₂}`.
    rcases s with _ | s
    · rw [Category.assoc, homotopyFixedPoints_d_coeff_zero, homotopyFixedPointsLift_coeff_assoc,
        Category.assoc, homotopyFixedPointsLift_coeff]
      exact (X.homotopyOrbitsIncl_zero_d T hT (p := -(m + (0 : ℕ))) (q := -(n + (0 : ℕ)))
        (by omega) (by omega)).symm
    · rw [Category.assoc, homotopyFixedPoints_d_coeff_succ _ _ _ h, Preadditive.comp_add,
        homotopyFixedPointsLift_coeff_assoc, Category.assoc, homotopyFixedPointsLift_coeff,
        Linear.comp_units_smul, homotopyFixedPointsLift_coeff_assoc,
        reassoc_of% homotopyOrbitsIncl_op_comp_XIsoOfEq hT s
          (show n + s = m + (s + 1 : ℕ) by push_cast; omega)]
      refine Eq.trans ?_ (X.homotopyOrbitsIncl_succ_d T hT (n := -m) (m := -n) s
        (p := -(m + (s + 1 : ℕ))) (q := -(n + (s + 1 : ℕ))) (by omega) (by omega)
        (by push_cast; omega)).symm
      have hs : (m + (s + 1 : ℕ)).negOnePow = (n + s).negOnePow := by
        congr 1; push_cast; omega
      rw [Int.negOnePow_neg, hs]
      rfl

@[reassoc]
private lemma opOrbitsHom_f_coeff (n : ℤ) (s : ℕ) (h : -(n + s) + s = -n) :
    (opOrbitsHom hT).f n ≫ (opChain X).homotopyFixedPointsCoeff (opChainMap T)
        (opChainMap_self hT) n s =
      (X.homotopyOrbitsIncl T hT s h).op :=
  (opChain X).homotopyFixedPointsLift_coeff _ _ n _ s

/-- The comparison is an isomorphism in each degree, because the opposite of a coproduct is a
product. -/
private lemma isIso_opOrbitsHom_f (n : ℤ) : IsIso ((opOrbitsHom hT).f n) := by
  let g : (X.homotopyOrbits T hT).X (-n) ⟶
      ((opChain X).homotopyFixedPoints (opChainMap T) (opChainMap_self hT)).X n |>.unop :=
    X.homotopyOrbitsDesc T hT fun s p h ↦ (X.XIsoOfEq (show p = -(n + s) by omega)).hom ≫
      ((opChain X).homotopyFixedPointsCoeff (opChainMap T) (opChainMap_self hT) n s).unop
  have hg (s : ℕ) (h : -(n + s) + s = -n) : X.homotopyOrbitsIncl T hT s h ≫ g =
      ((opChain X).homotopyFixedPointsCoeff (opChainMap T) (opChainMap_self hT) n s).unop :=
    (X.homotopyOrbitsIncl_desc T hT _ s h).trans (Category.id_comp _)
  refine ⟨g.op, ?_, homotopyFixedPoints_hom_ext fun s ↦ ?_⟩
  · apply Quiver.Hom.unop_inj
    refine homotopyOrbits_hom_ext (hT := hT) fun s p h ↦ ?_
    have h' : p + s = -n := h
    obtain rfl : p = -(n + s) := by omega
    refine (Category.assoc _ _ _).symm.trans ((hg s h =≫ _).trans ?_)
    exact congr(($(opOrbitsHom_f_coeff hT n s h)).unop).trans (Category.comp_id _).symm
  · rw [Category.assoc, opOrbitsHom_f_coeff hT n s (by omega), Category.id_comp]
    exact congr(($(hg s (by omega))).op)

/-- The comparison is natural. -/
private lemma opOrbitsHom_naturality (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    opChainMap (homotopyOrbitsMap hT hT' f hf) ≫ opOrbitsHom hT =
      opOrbitsHom hT' ≫ homotopyFixedPointsMap (opChainMap_self hT') (opChainMap_self hT)
        (opChainMap f) (opChainMap_comm hf) := by
  ext n : 1
  refine homotopyFixedPoints_hom_ext fun s ↦ ?_
  have h : -(n + s) + s = -n := by omega
  rw [comp_f, comp_f, Category.assoc, Category.assoc,
    homotopyFixedPointsMap_f_coeff, opOrbitsHom_f_coeff hT n s h,
    opOrbitsHom_f_coeff_assoc hT' n s h]
  exact congr(($(homotopyOrbitsIncl_map_f (hT := hT) (hT' := hT') f hf s h)).op)

end Opposite

section Orbits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableCoproducts C]
  {X Y : ChainComplex C ℤ} {T : X ⟶ X} {T' : Y ⟶ Y} (hT : T ≫ T = 𝟙 X) (hT' : T' ≫ T' = 𝟙 Y)
  (f : X ⟶ Y) (hf : T ≫ f = f ≫ T')

omit [HasCountableCoproducts C] in
/-- A chain map is a quasi-isomorphism in degree `m` if and only if the induced map of regraded
opposite complexes is one in degree `-m`. -/
private lemma quasiIsoAt_opChainMap_iff (f : X ⟶ Y) {n m : ℤ} (h : n + m = 0) :
    QuasiIsoAt (opChainMap f) n ↔ QuasiIsoAt f m := by
  rw [← quasiIsoAt_opFunctor_map_iff f, quasiIsoAt_iff_isIso_homologyMap,
    quasiIsoAt_iff_isIso_homologyMap]
  exact (MorphismProperty.isomorphisms Cᵒᵖ).arrow_mk_iso_iff (Arrow.isoMk
    (CochainComplex.restrictionDownIntUpIntHomologyIso Y.op n m h)
    (CochainComplex.restrictionDownIntUpIntHomologyIso X.op n m h)
    (CochainComplex.restrictionDownIntUpIntHomologyIso_hom_naturality _ n m h
      ((opFunctor C (ComplexShape.down ℤ)).map f.op)).symm)

variable [CountableAB4 C]

/-- **Homotopy orbits and homology, one degree at a time.** Let `f : X ⟶ Y` be a chain map commuting
with the involutions. If `f` is a quasi-isomorphism in all degrees at most `n`, then the induced map
`X_{hC₂} ⟶ Y_{hC₂}` is a quasi-isomorphism in degree `n`. -/
theorem quasiIsoAt_homotopyOrbitsMap {n : ℤ} (h : ∀ j ≤ n, QuasiIsoAt f j) :
    QuasiIsoAt (homotopyOrbitsMap hT hT' f hf) n := by
  have := quasiIsoAt_homotopyFixedPointsMap (opChainMap_self hT') (opChainMap_self hT)
    (opChainMap f) (opChainMap_comm hf) (n := -n)
    fun j hj ↦ (quasiIsoAt_opChainMap_iff f (add_neg_cancel j)).2 (h _ (by omega))
  have (n : ℤ) := isIso_opOrbitsHom_f hT n
  have (n : ℤ) := isIso_opOrbitsHom_f hT' n
  have : IsIso (opOrbitsHom hT) := Hom.isIso_of_components _
  have : IsIso (opOrbitsHom hT') := Hom.isIso_of_components _
  rw [← quasiIsoAt_opChainMap_iff _ (neg_add_cancel n),
    ← quasiIsoAt_iff_comp_right _ (opOrbitsHom hT), opOrbitsHom_naturality hT hT' f hf]
  exact quasiIsoAt_comp _ _ _

/-- **Homotopy orbits preserve quasi-isomorphisms.** A quasi-isomorphism `f : X ⟶ Y` commuting with
the involutions induces a quasi-isomorphism `X_{hC₂} ⟶ Y_{hC₂}`. -/
instance quasiIso_homotopyOrbitsMap [QuasiIso f] : QuasiIso (homotopyOrbitsMap hT hT' f hf) where
  quasiIsoAt _ := quasiIsoAt_homotopyOrbitsMap hT hT' f hf fun _ _ ↦ inferInstance

/-- The homology of `X_{hC₂}` vanishes in degree `n` when that of `X` vanishes in all degrees at
most `n`. -/
theorem exactAt_homotopyOrbits {n : ℤ} (h : ∀ j ≤ n, X.ExactAt j) :
    (X.homotopyOrbits T hT).ExactAt n := by
  -- The zero endomorphism of `X` is a quasi-isomorphism in degrees at most `n`, hence so is the
  -- zero endomorphism of `X_{hC₂}` in degree `n`.
  have := quasiIsoAt_homotopyOrbitsMap hT hT (0 : X ⟶ X) (by simp) fun j hj ↦
    (quasiIsoAt_iff_exactAt _ j (h j hj)).2 (h j hj)
  rw [homotopyOrbitsMap_zero] at this
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_mono (homologyMap (0 : X.homotopyOrbits T hT ⟶ X.homotopyOrbits T hT) n),
    homologyMap_zero, comp_zero, comp_zero]

/-- The homotopy orbits of an acyclic complex are acyclic. -/
theorem acyclic_homotopyOrbits (h : X.Acyclic) : (X.homotopyOrbits T hT).Acyclic :=
  fun _ ↦ exactAt_homotopyOrbits hT fun _ _ ↦ h _

end Orbits

end ChainComplex
