/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Exterior
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The integral cohomology of a torus is the exterior algebra on its first cohomology

For `p > 0` and `n : ℕ`, let `Tⁿ = Fin n → ℝ / pℤ` be the torus of `n` additive circles, and write
`H^q(Tⁿ)` for its singular cohomology with coefficients in `ℤ`. This file proves that the cup
product of classes of degree one identifies `H^*(Tⁿ)` with the exterior algebra on `H¹(Tⁿ)`:

* the cup square of every class of degree one vanishes (`AddCircle.singularCup_self_pi`), so the
  iterated cup product `a₀ ⌣ (a₁ ⌣ (⋯ ⌣ a_(q-1)))` of `q` classes of degree one induces a linear
  map `⋀^q H¹(Tⁿ) → H^q(Tⁿ)` (`TopCat.singularCupExteriorPower`);
* `H^q(Tⁿ)` is free of rank `n choose q` (`AddCircle.finrank_singularCohomology_pi`);
* the map `⋀^q H¹(Tⁿ) → H^q(Tⁿ)` is bijective (`AddCircle.bijective_singularCupExteriorPower_pi`),
  which gives the isomorphism `AddCircle.singularCohomologyPiExteriorPowerEquiv`.

The proof is by induction on `n`, splitting `Tⁿ⁺¹` as `(ℝ / pℤ) × Tⁿ` by `x ↦ (x 0, Fin.tail x)`.
On a product with a circle every class of degree `q + 1` is `pr₂^* b + pr₁^* θ_p ⌣ pr₂^* c` for
classes `b` and `c` of `Tⁿ` and the angular class `θ_p` of the circle, and the classes
`pr₂^* (b i)` and `pr₁^* θ_p ⌣ pr₂^* (c j)` form a basis when `b` and `c` run over bases
(`TopCat.singularCohomologyAddCircleProdBasis`). This gives the rank
`(n + 1 choose q + 1) = (n choose q + 1) + (n choose q)`, and it shows that the iterated cup
products of classes of degree one span `H^q(Tⁿ⁺¹)`, since `pr₂^*` and the cup product with
`pr₁^* θ_p` send such products to such products. A surjection between free modules of the same
finite rank is bijective. The vanishing of the squares uses the same decomposition in degree one,
where `c` is a multiple of the unit class, together with `θ_p ⌣ θ_p = 0`.

The even part of the exterior algebra on a free `ℤ`-module carries divided powers
(`TauCeti.ExteriorAlgebra.evenDividedPowers`). Through the isomorphisms here, the divided power
`u^k / k!` of a class `u ∈ ⋀² H¹(Tⁿ; ℤ)` is an integral class of `H^(2k)(Tⁿ; ℤ)`.

## Main results

* `AddCircle.singularCup_self_pi`: `a ⌣ a = 0` for every `a ∈ H¹(Tⁿ; ℤ)`.
* `AddCircle.span_range_singularCupMultilinear_pi`: the iterated cup products of classes of degree
  one span `H^q(Tⁿ; ℤ)`.
* `AddCircle.nonempty_basis_singularCohomology_pi`, `AddCircle.free_singularCohomology_pi`,
  `AddCircle.finite_singularCohomology_pi`, `AddCircle.finrank_singularCohomology_pi`:
  `H^q(Tⁿ; ℤ)` is free of rank `n choose q`.
* `AddCircle.bijective_singularCupExteriorPower_pi`,
  `AddCircle.singularCohomologyPiExteriorPowerEquiv`: the cup product identifies `⋀^q H¹(Tⁿ; ℤ)`
  with `H^q(Tⁿ; ℤ)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 3.16 (the cohomology ring of a torus is an exterior algebra) and Theorem 3.15 (the
  Künneth formula).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopCat

-- The cohomology of products with circles is developed over a commutative ring `k`, with the
-- linear structure of `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the
-- `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

namespace AddCircle

variable (p : ℝ)

section Split

/-! ### Splitting off the first circle factor -/

/-- Splitting off the first circle factor of the torus, `x ↦ (x 0, Fin.tail x)`. -/
private def piSplit (n : ℕ) :
    TopCat.of (Fin (n + 1) → AddCircle p) ⟶
      TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p) :=
  ofHom ⟨fun x ↦ (x 0, Fin.tail x),
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)⟩

/-- Inserting the first circle factor of the torus, `(a, x) ↦ Fin.cons a x`. -/
private def piCons (n : ℕ) :
    TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p) ⟶
      TopCat.of (Fin (n + 1) → AddCircle p) :=
  ofHom (⟨fun x ↦ Fin.cons x.1 x.2, by fun_prop⟩ :
    C(AddCircle p × (Fin n → AddCircle p), Fin (n + 1) → AddCircle p))

private lemma piSplit_piCons (n : ℕ) : piSplit p n ≫ piCons p n = 𝟙 _ := by
  ext x i
  change Fin.cons (α := fun _ ↦ AddCircle p) (x 0) (Fin.tail x) i = x i
  rw [Fin.cons_self_tail]

private lemma piCons_piSplit (n : ℕ) : piCons p n ≫ piSplit p n = 𝟙 _ := by
  ext x
  · change Fin.cons (α := fun _ ↦ AddCircle p) x.1 x.2 0 = x.1
    exact Fin.cons_zero _ _
  · rename_i j
    change Fin.tail (Fin.cons (α := fun _ ↦ AddCircle p) x.1 x.2) j = x.2 j
    rw [Fin.tail_cons]

/-- Splitting off the first circle factor identifies the cohomology of `(ℝ / pℤ) × Tⁿ` with that
of `Tⁿ⁺¹`. -/
private def piSplitEquiv (n q : ℕ) :
    (TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q ≃ₗ[ℤ]
      (TopCat.of (Fin (n + 1) → AddCircle p)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q :=
  LinearEquiv.ofLinearMap (TopCat.singularCohomologyMap (piSplit p n) q).hom
    (TopCat.singularCohomologyMap (piCons p n) q).hom
    (by
      ext φ
      change TopCat.singularCohomologyMap (piSplit p n) q
          (TopCat.singularCohomologyMap (piCons p n) q φ) = φ
      rw [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp, piSplit_piCons,
        TopCat.singularCohomologyMap_id, ModuleCat.id_apply])
    (by
      ext φ
      change TopCat.singularCohomologyMap (piCons p n) q
          (TopCat.singularCohomologyMap (piSplit p n) q φ) = φ
      rw [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp, piCons_piSplit,
        TopCat.singularCohomologyMap_id, ModuleCat.id_apply])

private lemma piSplitEquiv_apply (n q : ℕ)
    (φ : (TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) :
    piSplitEquiv p n q φ = TopCat.singularCohomologyMap (piSplit p n) q φ :=
  (rfl)

/-- The torus `Fin 0 → ℝ / pℤ` is a point, so its cohomology vanishes in positive degrees. -/
private lemma subsingleton_singularCohomology_pi_zero (q : ℕ) :
    Subsingleton ((TopCat.of (Fin 0 → AddCircle p)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (q + 1)) :=
  haveI : Unique (TopCat.of (Fin 0 → AddCircle p)) := Pi.uniqueOfIsEmpty _
  ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_point _ _ _ _ q.succ_ne_zero)

end Split

variable [Fact (0 < p)]

section Square

/-! ### The squares of classes of degree one -/

/-- **The cup square of a class of degree one on a torus vanishes**: `a ⌣ a = 0` for every
`a ∈ H¹(Tⁿ; ℤ)`, where `Tⁿ = Fin n → ℝ / pℤ`. -/
theorem singularCup_self_pi (n : ℕ)
    (a : (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    (TopCat.of (Fin n → AddCircle p)).singularCup ℤ (λ_ _).inv (λ_ _).hom 1 1 2 rfl a a = 0 := by
  induction n with
  | zero =>
    have := subsingleton_singularCohomology_pi_zero p 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    -- `a` is pulled back from `(ℝ / pℤ) × Tⁿ`, where it decomposes as `pr₂^* b + pr₁^* θ ⌣ pr₂^* c`
    obtain ⟨ψ, rfl⟩ := (piSplitEquiv p n 1).surjective a
    rw [piSplitEquiv_apply, singularCup_naturality]
    obtain ⟨b, c, rfl⟩ : ∃ b c, ψ = TopCat.singularCohomologyMap (snd _ _) 1 b +
        (TopCat.of (AddCircle p) ⊗ TopCat.of (Fin n → AddCircle p)).singularCup ℤ (λ_ _).inv
          (λ_ _).hom 1 0 1 (add_comm 1 0)
          (TopCat.singularCohomologyMap (fst _ _) 1 (angularClass p))
          (TopCat.singularCohomologyMap (snd _ _) 0 c) :=
      ⟨_, _, (singularCohomologyMap_snd_add_singularCup_addCircle (𝟙_ (ModuleCat.{0} ℤ)) _
        (0 : AddCircle p) ψ).symm⟩
    -- `c` is a multiple of the unit class, since the torus is path-connected
    rw [TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (0 : Fin n → AddCircle p) c]
    rw [singularCup_singularCohomologyMap_snd_add_singularCup (m := 1) (m' := 1) (n := 2) (s := 1)
      (add_comm 1 0) (add_comm 1 0) rfl rfl (angularClass p) (singularCup_angularClass_self p),
      ih b]
    simp

end Square

section Span

/-! ### The cup products of classes of degree one span -/

/-- **The cohomology of a torus is generated by classes of degree one**: the iterated cup products
of `q` classes of degree one span `H^q(Tⁿ; ℤ)`, where `Tⁿ = Fin n → ℝ / pℤ`. -/
theorem span_range_singularCupMultilinear_pi (n q : ℕ) :
    Submodule.span ℤ (Set.range
      ((TopCat.of (Fin n → AddCircle p)).singularCupMultilinear ℤ q)) = ⊤ := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero =>
      refine eq_top_iff.2 fun u _ ↦ ?_
      rw [TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
        (0 : Fin 0 → AddCircle p) u]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Fin.elim0, TopCat.singularCupMultilinear_zero_apply _ _⟩)
    | succ q =>
      have := subsingleton_singularCohomology_pi_zero p q
      exact eq_top_iff.2 fun u _ ↦ (Subsingleton.elim u 0).symm ▸ Submodule.zero_mem _
  | succ n ih =>
    cases q with
    | zero =>
      refine eq_top_iff.2 fun u _ ↦ ?_
      rw [TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
        (0 : Fin (n + 1) → AddCircle p) u]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Fin.elim0, TopCat.singularCupMultilinear_zero_apply _ _⟩)
    | succ q =>
      refine eq_top_iff.2 fun φ _ ↦ ?_
      obtain ⟨ψ, rfl⟩ := (piSplitEquiv p n (q + 1)).surjective φ
      rw [piSplitEquiv_apply]
      refine TopCat.singularCohomologyMap_mem_span_range_singularCupMultilinear _ _ ?_
      rw [← singularCohomologyMap_snd_add_singularCup_addCircle (𝟙_ (ModuleCat.{0} ℤ)) _
        (0 : AddCircle p) ψ]
      refine Submodule.add_mem _
        (TopCat.singularCohomologyMap_mem_span_range_singularCupMultilinear _ _ ?_)
        (TopCat.singularCup_mem_span_range_singularCupMultilinear _ _
          (TopCat.singularCohomologyMap_mem_span_range_singularCupMultilinear _ _ ?_))
      · rw [ih]; exact Submodule.mem_top
      · rw [ih]; exact Submodule.mem_top

/-- The cup product map `⋀^q H¹(Tⁿ; ℤ) → H^q(Tⁿ; ℤ)` is surjective, where
`Tⁿ = Fin n → ℝ / pℤ`. -/
theorem surjective_singularCupExteriorPower_pi (n q : ℕ) :
    Function.Surjective (TopCat.singularCupExteriorPower ℤ (singularCup_self_pi p n) q) := by
  rw [← LinearMap.range_eq_top, TopCat.range_singularCupExteriorPower,
    span_range_singularCupMultilinear_pi]

end Span

section Rank

/-! ### Bases and ranks -/

-- Instance search finds `AddCommGroup.toIntModule` on a product of `ℤ`-modules before
-- `Prod.instModule`, the structure of the product basis `Module.Basis.prod`.
attribute [local instance 1100] Prod.instModule

/-- **The cohomology of a torus is free of rank `n choose q`**: `H^q(Tⁿ; ℤ)` has a basis indexed
by `Fin (n choose q)`, where `Tⁿ = Fin n → ℝ / pℤ`. -/
theorem nonempty_basis_singularCohomology_pi (n q : ℕ) :
    Nonempty (Module.Basis (Fin (n.choose q)) ℤ
      ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) q)) := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero =>
      rw [Nat.choose_zero_right]
      exact ⟨(Module.Basis.singleton (Fin 1) ℤ).map
        (TauCeti.singularCohomologyZeroEvalEquiv (0 : Fin 0 → AddCircle p)).symm⟩
    | succ q =>
      have := subsingleton_singularCohomology_pi_zero p q
      rw [Nat.choose_zero_succ]
      exact ⟨Module.Basis.empty _⟩
  | succ n ih =>
    cases q with
    | zero =>
      rw [Nat.choose_zero_right]
      exact ⟨(Module.Basis.singleton (Fin 1) ℤ).map
        (TauCeti.singularCohomologyZeroEvalEquiv (0 : Fin (n + 1) → AddCircle p)).symm⟩
    | succ q =>
      -- the basis `(pr₂^* (b i), pr₁^* θ ⌣ pr₂^* (c j))` of `H^(q+1)((ℝ / pℤ) × Tⁿ)`
      obtain ⟨b⟩ := ih (q + 1)
      obtain ⟨c⟩ := ih q
      exact ⟨((singularCohomologyAddCircleProdBasis (𝟙_ (ModuleCat.{0} ℤ)) _ (0 : AddCircle p) q
        b c).map (piSplitEquiv p n (q + 1))).reindex
          (finSumFinEquiv.trans (finCongr (by rw [Nat.choose_succ_succ', add_comm])))⟩

instance free_singularCohomology_pi (n q : ℕ) :
    Module.Free ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) q) :=
  .of_basis (nonempty_basis_singularCohomology_pi p n q).some

instance finite_singularCohomology_pi (n q : ℕ) :
    Module.Finite ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ))
      ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) :=
  .of_basis (nonempty_basis_singularCohomology_pi p n q).some

/-- `H^q(Tⁿ; ℤ)` has rank `n choose q`, where `Tⁿ = Fin n → ℝ / pℤ`. -/
@[simp]
theorem finrank_singularCohomology_pi (n q : ℕ) :
    Module.finrank ℤ ((TopCat.of (Fin n → AddCircle p)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) = n.choose q := by
  rw [Module.finrank_eq_card_basis (nonempty_basis_singularCohomology_pi p n q).some,
    Fintype.card_fin]

end Rank

section ExteriorPower

/-! ### The exterior algebra -/

/-- **The cohomology of a torus is the exterior algebra on its first cohomology**: the cup product
map `⋀^q H¹(Tⁿ; ℤ) → H^q(Tⁿ; ℤ)`, sending `a₀ ∧ ⋯ ∧ a_(q-1)` to `a₀ ⌣ (a₁ ⌣ (⋯ ⌣ a_(q-1)))`, is
bijective, where `Tⁿ = Fin n → ℝ / pℤ`. -/
theorem bijective_singularCupExteriorPower_pi (n q : ℕ) :
    Function.Bijective (TopCat.singularCupExteriorPower ℤ (singularCup_self_pi p n) q) := by
  refine OrzechProperty.bijective_of_surjective_of_finrank_le _
    (surjective_singularCupExteriorPower_pi p n q) ?_
  rw [exteriorPower.finrank_eq, finrank_singularCohomology_pi, finrank_singularCohomology_pi,
    Nat.choose_one_right]

/-- **The cohomology of a torus is the exterior algebra on its first cohomology**: the linear
equivalence `⋀^q H¹(Tⁿ; ℤ) ≃ H^q(Tⁿ; ℤ)` induced by the cup product, where `Tⁿ = Fin n → ℝ / pℤ`. -/
def singularCohomologyPiExteriorPowerEquiv (n q : ℕ) :
    ⋀[ℤ]^q ((TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) 1) ≃ₗ[ℤ]
      (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) q :=
  LinearEquiv.ofBijective _ (bijective_singularCupExteriorPower_pi p n q)

/-- The equivalence `⋀^q H¹(Tⁿ; ℤ) ≃ H^q(Tⁿ; ℤ)` sends `a₀ ∧ ⋯ ∧ a_(q-1)` to the iterated cup
product `a₀ ⌣ (a₁ ⌣ (⋯ ⌣ a_(q-1)))`. -/
@[simp]
theorem singularCohomologyPiExteriorPowerEquiv_ιMulti (n q : ℕ)
    (v : Fin q → (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    singularCohomologyPiExteriorPowerEquiv p n q (exteriorPower.ιMulti ℤ q v) =
      (TopCat.of (Fin n → AddCircle p)).singularCupMultilinear ℤ q v :=
  TopCat.singularCupExteriorPower_ιMulti _ q v

end ExteriorPower

end AddCircle
