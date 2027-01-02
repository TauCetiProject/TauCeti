/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import TauCeti.Analysis.Convex.Gauge.Hull
public import TauCeti.Analysis.Convex.L1Ball
public import TauCeti.Geometry.Convex.Cone.LatticePoints
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.FilteredAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Convex.Gauge.Polytope
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

/-!
# The Newton polytope and the Newton filtration of a Laurent polynomial

Let `φ = ∑ a_m x^m` be a Laurent polynomial in the variables `K`, an element of
`TauCeti.LaurentRing R K`. Its exponents `m` are points of the lattice `ℤ^(K)`, which sits in the
real vector space `K → ℝ` through `TauCeti.LaurentRing.latticePoint`. The **Newton polytope at
the origin** is the lattice polytope
`Δ(φ) = conv({0} ∪ supp φ) ⊆ K → ℝ` (`TauCeti.LaurentRing.newtonPolytope`). It is a compact convex
set containing `0`, but `0` need not be an interior point, so `Δ(φ)` is in general not
absorbent.

The cone `C_Δ` over `Δ(φ)` is `ConvexCone.hull ℝ (newtonPolytope φ)`, and the **Newton height**
`h(m) = inf {a > 0 | m ∈ a Δ(φ)}` is the gauge `gauge (newtonPolytope φ)`, which is meaningful
on `C_Δ`. On `C_Δ` it is subadditive (`TauCeti.gauge_add_le_of_mem_hull`), positively
homogeneous (`gauge_smul_of_nonneg`), at most `1` on `Δ(φ)`, and its sublevel sets are the
dilates of the polytope: a point lies in `C_Δ` with height at most `a` exactly when `0 ≤ a` and it
lies in `a Δ(φ)` (`TauCeti.LaurentRing.mem_hull_newtonPolytope_and_gauge_le_iff`).

The **Newton filtration** `F_a`, for real `a`, is the span of the monomials `x^m` with `m ∈ C_Δ`
and `h(m) ≤ a` (`TauCeti.LaurentRing.newtonFiltration`). It is an increasing ring filtration
(`TauCeti.LaurentRing.newtonFiltration.isRingFiltration`): `F_a F_b ⊆ F_{a+b}`, because the
cone is closed under addition and the height is subadditive. It vanishes for `a < 0`, `F_0`
consists of the constants, `φ` itself lies in `F_1`, and the union of all `F_a` is the cone
algebra, spanned by the monomials with exponent in `C_Δ`.

The Newton filtration of the twisted de Rham complex `d + dφ ∧` of the torus, whose associated
graded complex Kouchnirenko's theorem computes, is built from this one: in degree `q` and index
`λ` it consists of the forms `∑_I f_I dlog x_I` with every `f_I ∈ F_{q-λ}`. That the
differential preserves it rests on `φ ∈ F_1` and `F_a F_b ⊆ F_{a+b}`, proved here, together with
the fact that the Euler derivations `x_i ∂/∂x_i` act diagonally on monomials.

The lattice points of the cone form a submonoid `C_Δ ∩ ℤ^(K)` of the exponent lattice
(`TauCeti.LaurentRing.newtonConeMonoid`), whose monoid algebra is the cone algebra. The pairs
`(m, s)` with `m ∈ C_Δ` and `h(m) ≤ s` form a submonoid of `ℤ^(K) × ℝ`
(`TauCeti.LaurentRing.newtonReesMonoid`), because the height is subadditive on the cone; its monoid
algebra is the Rees algebra `⨁_s F_s t^s` of the Newton filtration.

`φ` is **convenient** (`TauCeti.LaurentRing.IsConvenient`) if the origin is an interior point of
`Δ(φ)`. Then the cone over `Δ(φ)` is the whole space
(`TauCeti.LaurentRing.IsConvenient.hull_newtonPolytope_eq_top`), so every exponent has a finite
Newton height, and for finitely many variables `Δ(φ)` is full dimensional
(`TauCeti.LaurentRing.IsConvenient.affineSpan_newtonPolytope_eq_top`).

For `φ = ∑ᵢ (x_i + x_i⁻¹)` with finitely many variables, the Newton polytope is the
cross-polytope `TauCeti.l1Ball K` (`TauCeti.LaurentRing.newtonPolytope_sum_X_add_inv`), the cone
is the whole space, and the Newton height of `m` is `∑ᵢ |m_i|`, so the Newton filtration is the
filtration by the ℓ¹ degree (`TauCeti.LaurentRing.mem_newtonFiltration_sum_X_add_inv_iff`).

## Main definitions

* `TauCeti.LaurentRing.latticePoint`: the inclusion of exponents `ℤ^(K) → (K → ℝ)`.
* `TauCeti.LaurentRing.newtonPolytope φ`: the Newton polytope `conv({0} ∪ supp φ)`.
* `TauCeti.LaurentRing.newtonFiltration φ a`: the span of the monomials `x^m` with `m` in the
  cone over the Newton polytope and of Newton height at most `a`.
* `TauCeti.LaurentRing.newtonFiltrationLT φ a`: the union `F_{<a}` of the `F_b` with `b < a`.
* `TauCeti.LaurentRing.newtonConeMonoid φ`: the lattice points `C_Δ ∩ ℤ^(K)` of the Newton cone.
* `TauCeti.LaurentRing.newtonReesMonoid φ`: the pairs `(m, s)` with `m ∈ C_Δ` and `h(m) ≤ s`, the
  exponents of the Rees algebra of the Newton filtration.
* `TauCeti.LaurentRing.IsConvenient φ`: the origin is an interior point of `Δ(φ)`.

## Main results

* `Set.finrank_span_image_latticePoint`: the real span of a set of exponents has dimension the
  rank of the subgroup they generate.
* `TauCeti.LaurentRing.mem_hull_newtonPolytope_and_gauge_le_iff`: the sublevel sets of the
  Newton height on the cone are the dilates of the Newton polytope.
* `TauCeti.LaurentRing.gauge_newtonPolytope_nsmul`: the Newton height is homogeneous.
* `TauCeti.LaurentRing.exists_dual_apply_eq_gauge_newtonPolytope`: the Newton height of a point of
  the cone is the value there of a linear functional which is at most `1` on the exponents of `φ`.
* `TauCeti.LaurentRing.apply_le_gauge_newtonPolytope`: such functionals are at most the Newton
  height on the whole cone.
* `TauCeti.LaurentRing.mem_newtonFiltration_iff` and
  `TauCeti.LaurentRing.mem_newtonFiltration_iff_mem_smul`: membership in the Newton filtration,
  through the height and through the dilates of the polytope.
* `TauCeti.LaurentRing.mem_newtonFiltrationLT_iff`: membership in `F_{<a}`, through the strict
  sublevels of the height.
* `TauCeti.LaurentRing.mul_mem_newtonFiltration`: `F_a F_b ⊆ F_{a+b}`.
* `TauCeti.LaurentRing.newtonFiltration_eq_bot_of_neg`: `F_a = 0` for `a < 0`.
* `TauCeti.LaurentRing.self_mem_newtonFiltration_one`: `φ ∈ F_1`.
* `TauCeti.LaurentRing.newtonFiltration_zero`: `F_0` is spanned by `1`.
* `TauCeti.LaurentRing.iSup_newtonFiltration`: the filtration exhausts the cone algebra, and
  `TauCeti.LaurentRing.mem_iSup_newtonFiltration_iff`: each element of the cone algebra lies in
  some `F_a`; for a convenient `φ` the cone algebra is the whole Laurent ring
  (`TauCeti.LaurentRing.IsConvenient.iSup_newtonFiltration_eq_top`).
* `TauCeti.LaurentRing.mem_newtonFiltrationLT_iff_exists_lt`: `F_{<a}` is the union of the `F_b`
  with `b < a`.
* `TauCeti.LaurentRing.IsConvenient.hull_newtonPolytope_eq_top` and
  `TauCeti.LaurentRing.IsConvenient.affineSpan_newtonPolytope_eq_top`: a convenient Laurent
  polynomial has the whole space as Newton cone and a full-dimensional Newton polytope.
* `TauCeti.LaurentRing.newtonPolytope_sum_X_add_inv` and
  `TauCeti.LaurentRing.gauge_newtonPolytope_sum_X_add_inv`: the Newton polytope and the Newton
  height of `∑ᵢ (x_i + x_i⁻¹)`, which is convenient
  (`TauCeti.LaurentRing.isConvenient_sum_X_add_inv`).

## References

* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §2;
  §1, for convenient (*commode*) series.
* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997), for
  the Newton polytope at the origin, its cone and the weight function of a Laurent polynomial.
* J.-D. Yu, *Irregular Hodge filtration on twisted de Rham cohomology*, Manuscripta Math. 144
  (2014), §4(a), for the Newton filtration of the twisted de Rham complex of a torus.
-/

public section

open AddMonoidAlgebra
open scoped Pointwise

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-- The point of `K → ℝ` underlying an exponent `m ∈ ℤ^(K)` of a Laurent monomial. -/
noncomputable def latticePoint : (K →₀ ℤ) →+ (K → ℝ) :=
  (FunLike.coeAddMonoidHom (K →₀ ℝ)).comp
    (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ))

@[simp]
theorem latticePoint_apply (m : K →₀ ℤ) (i : K) : latticePoint m i = m i := by
  simp [latticePoint]

theorem latticePoint_injective : Function.Injective (latticePoint (K := K)) := fun m m' h => by
  ext i
  simpa using congr_fun h i

/-- The lattice point of the exponent `n e_i` is `n e_i`. -/
@[simp]
theorem latticePoint_single [DecidableEq K] (i : K) (n : ℤ) :
    latticePoint (Finsupp.single i n) = Pi.single i (n : ℝ) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp]
theorem latticePoint_eq_zero_iff {m : K →₀ ℤ} : latticePoint m = 0 ↔ m = 0 :=
  latticePoint_injective.eq_iff' (map_zero _)

/-- The lattice points of a set `s` of exponents span a real vector space of dimension the rank of
the subgroup generated by `s`. -/
theorem _root_.Set.finrank_span_image_latticePoint [Finite K] (s : Set (K →₀ ℤ)) :
    Module.finrank ℝ (Submodule.span ℝ (latticePoint '' s)) =
      Module.finrank ℤ (Submodule.span ℤ s) := by
  classical
  have h : Toric.IsIntegralLattice (latticePoint (K := K)) :=
    Toric.isIntegralLattice_of_basis Finsupp.basisSingleOne (Pi.basisFun ℝ K) fun i ↦ by simp
  have hmap : latticePoint '' (Submodule.span ℤ s : Set (K →₀ ℤ)) =
      (Submodule.span ℤ (latticePoint '' s) : Set (K → ℝ)) :=
    congrArg SetLike.coe (Submodule.map_span latticePoint.toIntLinearMap s)
  rw [← h.finrank_span_image, hmap, Submodule.span_span_of_tower]

section Polytope

variable [Semiring R]

/-- The **Newton polytope at the origin** of a Laurent polynomial `φ`,
`Δ(φ) = conv({0} ∪ supp φ)`: the convex hull in `K → ℝ` of the origin and of the exponents of
the monomials occurring in `φ`. -/
noncomputable def newtonPolytope (φ : LaurentRing R K) : Set (K → ℝ) :=
  convexHull ℝ (insert 0 (latticePoint '' φ.coeff.support))

theorem newtonPolytope_def (φ : LaurentRing R K) :
    newtonPolytope φ = convexHull ℝ (insert 0 (latticePoint '' φ.coeff.support)) := (rfl)

theorem convex_newtonPolytope (φ : LaurentRing R K) : Convex ℝ (newtonPolytope φ) :=
  convex_convexHull ℝ _

theorem zero_mem_newtonPolytope (φ : LaurentRing R K) : (0 : K → ℝ) ∈ newtonPolytope φ :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

/-- Every exponent of `φ` lies in its Newton polytope. -/
theorem latticePoint_mem_newtonPolytope {φ : LaurentRing R K} {m : K →₀ ℤ}
    (hm : m ∈ φ.coeff.support) : latticePoint m ∈ newtonPolytope φ :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hm))

/-- The Newton polytope lies in every convex set containing the origin and every exponent
of `φ`. -/
theorem newtonPolytope_subset_of_convex {φ : LaurentRing R K} {s : Set (K → ℝ)}
    (hs : Convex ℝ s) (h0 : 0 ∈ s) (h : ∀ m ∈ φ.coeff.support, latticePoint m ∈ s) :
    newtonPolytope φ ⊆ s :=
  convexHull_min (Set.insert_subset_iff.2 ⟨h0, Set.image_subset_iff.2 fun m hm ↦ h m hm⟩) hs

theorem isCompact_newtonPolytope (φ : LaurentRing R K) : IsCompact (newtonPolytope φ) :=
  ((φ.coeff.support.finite_toSet.image _).insert 0).isCompact_convexHull ℝ

theorem isClosed_newtonPolytope (φ : LaurentRing R K) : IsClosed (newtonPolytope φ) :=
  (isCompact_newtonPolytope φ).isClosed

@[simp]
theorem newtonPolytope_zero : newtonPolytope (0 : LaurentRing R K) = {0} := by
  simp [newtonPolytope_def]

/-- The Newton polytope of a monomial `r x^m` with `r ≠ 0` is the segment from `0` to `m`. -/
theorem newtonPolytope_single {m : K →₀ ℤ} {r : R} (hr : r ≠ 0) :
    newtonPolytope (single m r : LaurentRing R K) = segment ℝ 0 (latticePoint m) := by
  rw [newtonPolytope_def, coeff_single, Finsupp.support_single _ hr, Finset.coe_singleton,
    Set.image_singleton, convexHull_pair]

/-- On the cone over the Newton polytope, the sublevel sets of the Newton height
`gauge (newtonPolytope φ)` are the dilates of the polytope: a point lies in the cone and has
height at most `a` exactly when `0 ≤ a` and it lies in `a • newtonPolytope φ`. -/
theorem mem_hull_newtonPolytope_and_gauge_le_iff (φ : LaurentRing R K) {x : K → ℝ} {a : ℝ} :
    x ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧ gauge (newtonPolytope φ) x ≤ a ↔
      0 ≤ a ∧ x ∈ a • newtonPolytope φ :=
  mem_hull_and_gauge_le_iff (convex_newtonPolytope φ) (zero_mem_newtonPolytope φ)
    (isClosed_newtonPolytope φ) ((isCompact_newtonPolytope φ).isVonNBounded ℝ)

/-- The only point of the cone over the Newton polytope with Newton height `0` is the origin. -/
theorem eq_zero_of_mem_hull_newtonPolytope_of_gauge_le_zero {φ : LaurentRing R K} {x : K → ℝ}
    (hx : x ∈ ConvexCone.hull ℝ (newtonPolytope φ)) (h : gauge (newtonPolytope φ) x ≤ 0) :
    x = 0 := by
  have := ((mem_hull_newtonPolytope_and_gauge_le_iff φ).1 ⟨hx, h⟩).2
  rwa [Set.zero_smul_set ⟨0, zero_mem_newtonPolytope φ⟩, Set.mem_zero] at this

/-- A coordinate which vanishes on every exponent of `φ` vanishes on the cone over the Newton
polytope. -/
theorem apply_eq_zero_of_mem_hull_newtonPolytope {φ : LaurentRing R K} {i : K}
    (h : ∀ m ∈ φ.coeff.support, m i = 0) {x : K → ℝ}
    (hx : x ∈ ConvexCone.hull ℝ (newtonPolytope φ)) : x i = 0 := by
  obtain ⟨-, y, hy, hyx⟩ := (mem_hull_newtonPolytope_and_gauge_le_iff φ).1 ⟨hx, le_rfl⟩
  have hy0 : y i = 0 := newtonPolytope_subset_of_convex
    (LinearMap.ker (LinearMap.proj i : (K → ℝ) →ₗ[ℝ] ℝ)).convex (zero_mem _)
    (fun m hm ↦ by simp [h m hm]) hy
  rw [← hyx]
  simp [hy0]

/-- The Newton height is homogeneous on the exponent lattice: `h(n m) = n h(m)` for `n : ℕ`. -/
theorem gauge_newtonPolytope_nsmul (φ : LaurentRing R K) (m : K →₀ ℤ) (n : ℕ) :
    gauge (newtonPolytope φ) (latticePoint (n • m)) =
      n • gauge (newtonPolytope φ) (latticePoint m) := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, gauge_smul_of_nonneg n.cast_nonneg,
    Nat.cast_smul_eq_nsmul]

/-- **Duality for the Newton height.** For a point `p` of the cone over the Newton polytope there
are a linear functional `l`, at most `1` on the exponents of `φ`, whose value at `p` is the Newton
height of `p`, and a nonnegative combination `p = ∑ b_t t` of exponents of `φ` with `∑ b_t` the
Newton height of `p`, such that `b_t > 0` for every exponent `t` with `l t = 1`. -/
theorem exists_dual_apply_eq_gauge_newtonPolytope {φ : LaurentRing R K} {p : K → ℝ}
    (hp : p ∈ ConvexCone.hull ℝ (newtonPolytope φ)) :
    ∃ (l : Module.Dual ℝ (K → ℝ)) (b : (K →₀ ℤ) → ℝ),
      (∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1) ∧ l p = gauge (newtonPolytope φ) p ∧
      (∀ t ∈ φ.coeff.support, 0 ≤ b t) ∧ ∑ t ∈ φ.coeff.support, b t • latticePoint t = p ∧
      ∑ t ∈ φ.coeff.support, b t = gauge (newtonPolytope φ) p ∧
      ∀ t ∈ φ.coeff.support, l (latticePoint t) = 1 → 0 < b t := by
  rw [newtonPolytope_def] at hp ⊢
  exact exists_dual_apply_eq_gauge_and_sum_smul_eq hp

/-- A linear functional which is at most `1` on the exponents of `φ` is at most the Newton height
on the cone over the Newton polytope. -/
theorem apply_le_gauge_newtonPolytope {φ : LaurentRing R K} {l : Module.Dual ℝ (K → ℝ)}
    (hl : ∀ t ∈ φ.coeff.support, l (latticePoint t) ≤ 1) {p : K → ℝ}
    (hp : p ∈ ConvexCone.hull ℝ (newtonPolytope φ)) : l p ≤ gauge (newtonPolytope φ) p := by
  rw [newtonPolytope_def] at hp ⊢
  simpa using l.apply_le_mul_gauge_convexHull_insert_zero hl hp

end Polytope

/-! ### Convenience -/

section Convenient

variable [Semiring R] {φ : LaurentRing R K}

/-- A Laurent polynomial is **convenient** if the origin is an interior point of its Newton
polytope `Δ(φ)`. -/
def IsConvenient (φ : LaurentRing R K) : Prop :=
  (0 : K → ℝ) ∈ interior (newtonPolytope φ)

theorem isConvenient_iff : IsConvenient φ ↔ (0 : K → ℝ) ∈ interior (newtonPolytope φ) :=
  Iff.rfl

/-- The cone over the Newton polytope of a convenient Laurent polynomial is the whole space, so
every exponent has a finite Newton height. -/
theorem IsConvenient.hull_newtonPolytope_eq_top (h : IsConvenient φ) :
    ConvexCone.hull ℝ (newtonPolytope φ) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ (ConvexCone.mem_hull_of_convex (convex_newtonPolytope φ)).2
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h)).gauge_set_nonempty

/-- The Newton polytope of a convenient Laurent polynomial in finitely many variables is full
dimensional. -/
theorem IsConvenient.affineSpan_newtonPolytope_eq_top [Finite K] (h : IsConvenient φ) :
    affineSpan ℝ (newtonPolytope φ) = ⊤ := by
  have := Fintype.ofFinite K
  rw [isConvenient_iff, newtonPolytope_def] at h
  rw [newtonPolytope_def, affineSpan_convexHull]
  exact affineSpan_eq_top_of_nonempty_interior ⟨0, h⟩

end Convenient

/-! ### The Newton filtration -/

section Filtration

variable [Semiring R]

/-- The **Newton filtration** of the Laurent ring attached to `φ`: for real `a`, the span of the
monomials `x^m` whose exponent `m` lies in the cone over the Newton polytope `Δ(φ)` and has Newton
height `gauge (newtonPolytope φ) m ≤ a`. -/
noncomputable def newtonFiltration (φ : LaurentRing R K) (a : ℝ) : Submodule R (LaurentRing R K) :=
  supported R R {m | latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
    gauge (newtonPolytope φ) (latticePoint m) ≤ a}

theorem newtonFiltration_def (φ : LaurentRing R K) (a : ℝ) :
    newtonFiltration φ a = supported R R {m | latticePoint m ∈
      ConvexCone.hull ℝ (newtonPolytope φ) ∧ gauge (newtonPolytope φ) (latticePoint m) ≤ a} :=
  (rfl)

/-- The strict sublevels `F_{<a}` of the Newton filtration: the union of the `F_b` with `b < a`.
They form the second family of the `IsRingFiltration` instance, and `F_a / F_{<a}` is the
degree-`a` piece of the associated graded ring. -/
noncomputable def newtonFiltrationLT (φ : LaurentRing R K) (a : ℝ) :
    Submodule R (LaurentRing R K) :=
  ⨆ b < a, newtonFiltration φ b

theorem newtonFiltrationLT_def (φ : LaurentRing R K) (a : ℝ) :
    newtonFiltrationLT φ a = ⨆ b < a, newtonFiltration φ b := (rfl)

variable {φ f g : LaurentRing R K} {a b : ℝ}

/-- A Laurent polynomial lies in `F_a` exactly when each of its exponents lies in the cone over
the Newton polytope and has Newton height at most `a`. -/
theorem mem_newtonFiltration_iff :
    f ∈ newtonFiltration φ a ↔ ∀ m ∈ f.coeff.support,
      latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
        gauge (newtonPolytope φ) (latticePoint m) ≤ a := by
  rw [newtonFiltration, mem_supported]
  exact ⟨fun h m hm => h hm, fun h m hm => h m hm⟩

/-- A Laurent polynomial lies in `F_a` exactly when each of its exponents `m` satisfies `0 ≤ a`
and lies in the dilate `a • Δ(φ)` of the Newton polytope. -/
theorem mem_newtonFiltration_iff_mem_smul :
    f ∈ newtonFiltration φ a ↔
      ∀ m ∈ f.coeff.support, 0 ≤ a ∧ latticePoint m ∈ a • newtonPolytope φ := by
  simp_rw [mem_newtonFiltration_iff, mem_hull_newtonPolytope_and_gauge_le_iff]

/-- A monomial `r x^m` with `r ≠ 0` lies in `F_a` exactly when `m` lies in the cone over the
Newton polytope and has Newton height at most `a`. -/
theorem single_mem_newtonFiltration_iff {m : K →₀ ℤ} {r : R} (hr : r ≠ 0) :
    single m r ∈ newtonFiltration φ a ↔
      latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
        gauge (newtonPolytope φ) (latticePoint m) ≤ a := by
  simp [mem_newtonFiltration_iff, coeff_single, Finsupp.support_single _ hr]

/-- A Laurent polynomial lies in `F_{<a}` exactly when each of its exponents lies in the cone over
the Newton polytope and has Newton height less than `a`. -/
theorem mem_newtonFiltrationLT_iff :
    f ∈ newtonFiltrationLT φ a ↔ ∀ m ∈ f.coeff.support,
      latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
        gauge (newtonPolytope φ) (latticePoint m) < a := by
  refine ⟨fun hf => ?_, fun h => ?_⟩
  · have hle : newtonFiltrationLT φ a ≤ supported R R {m | latticePoint m ∈
        ConvexCone.hull ℝ (newtonPolytope φ) ∧ gauge (newtonPolytope φ) (latticePoint m) < a} :=
      iSup₂_le fun b hb => supported_mono fun _ hm => ⟨hm.1, hm.2.trans_lt hb⟩
    exact fun m hm => mem_supported.1 (hle hf) hm
  · -- the support is finite, so the largest height `b` of an exponent is still less than `a`
    rw [newtonFiltrationLT_def]
    rcases f.coeff.support.eq_empty_or_nonempty with h₀ | hne
    · refine Submodule.mem_iSup_of_mem (a - 1) (Submodule.mem_iSup_of_mem (by linarith) ?_)
      simp [mem_newtonFiltration_iff, h₀]
    · let b := f.coeff.support.sup' hne fun m => gauge (newtonPolytope φ) (latticePoint m)
      refine Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem
        ((Finset.sup'_lt_iff hne).2 fun m hm => (h m hm).2) ?_)
      exact mem_newtonFiltration_iff.2 fun m hm =>
        ⟨(h m hm).1, Finset.le_sup' (fun m => gauge (newtonPolytope φ) (latticePoint m)) hm⟩

theorem single_mem_newtonFiltration {m : K →₀ ℤ} (r : R)
    (hm : latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ))
    (ha : gauge (newtonPolytope φ) (latticePoint m) ≤ a) : single m r ∈ newtonFiltration φ a := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · exact (single_mem_newtonFiltration_iff hr).2 ⟨hm, ha⟩

theorem newtonFiltration_mono (φ : LaurentRing R K) : Monotone (newtonFiltration φ) :=
  fun _ _ hab => supported_mono fun _ hm => ⟨hm.1, hm.2.trans hab⟩

/-- `F_a = 0` for `a < 0`: the Newton height is nonnegative. -/
theorem newtonFiltration_eq_bot_of_neg (ha : a < 0) : newtonFiltration φ a = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  ext m
  by_contra hm
  exact ha.not_ge ((gauge_nonneg _).trans ((mem_newtonFiltration_iff.1 hf) m
    (Finsupp.mem_support_iff.2 hm)).2)

/-- `F_0` consists of the constants: the origin is the only point of the cone of height `0`. -/
theorem newtonFiltration_zero (φ : LaurentRing R K) :
    newtonFiltration φ 0 = supported R R {0} := by
  ext f
  rw [mem_newtonFiltration_iff, mem_supported]
  refine ⟨fun h m hm => ?_, fun h m hm => ?_⟩
  · obtain ⟨hc, hg⟩ := h m hm
    exact latticePoint_eq_zero_iff.1 (eq_zero_of_mem_hull_newtonPolytope_of_gauge_le_zero hc hg)
  · obtain rfl : m = 0 := h hm
    simpa using ConvexCone.subset_hull (zero_mem_newtonPolytope φ)

/-- `φ` lies in `F_1`: every exponent of `φ` lies in the Newton polytope, so it has Newton
height at most `1`. -/
theorem self_mem_newtonFiltration_one (φ : LaurentRing R K) : φ ∈ newtonFiltration φ 1 :=
  mem_newtonFiltration_iff.2 fun _ hm =>
    ⟨ConvexCone.subset_hull (latticePoint_mem_newtonPolytope hm),
      gauge_le_one_of_mem (latticePoint_mem_newtonPolytope hm)⟩

theorem one_mem_newtonFiltration_zero (φ : LaurentRing R K) : 1 ∈ newtonFiltration φ 0 := by
  rw [newtonFiltration_zero, mem_supported]
  exact (Finset.coe_subset.2 (support_coeff_one_subset (k := R) (G := K →₀ ℤ))).trans (by simp)

/-- The Newton filtration is multiplicative: `F_a F_b ⊆ F_{a+b}`. -/
theorem mul_mem_newtonFiltration (hf : f ∈ newtonFiltration φ a) (hg : g ∈ newtonFiltration φ b) :
    f * g ∈ newtonFiltration φ (a + b) := by
  classical
  rw [mem_newtonFiltration_iff] at hf hg ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset f g hm)
  obtain ⟨hc₁, hg₁⟩ := hf m₁ hm₁
  obtain ⟨hc₂, hg₂⟩ := hg m₂ hm₂
  rw [map_add]
  exact ⟨add_mem hc₁ hc₂, (gauge_add_le_of_mem_hull (convex_newtonPolytope φ) hc₁ hc₂).trans
    (add_le_add hg₁ hg₂)⟩

/-- The Newton filtration is multiplicative and contains `1` in degree `0`. -/
instance newtonFiltration.gradedMonoid (φ : LaurentRing R K) :
    SetLike.GradedMonoid (newtonFiltration φ) where
  one_mem := one_mem_newtonFiltration_zero φ
  mul_mem _ _ _ _ := mul_mem_newtonFiltration

/-- The Newton filtration is an increasing ring filtration indexed by `ℝ`. -/
instance newtonFiltration.isRingFiltration (φ : LaurentRing R K) :
    IsRingFiltration (newtonFiltration φ) (newtonFiltrationLT φ) where
  mono := newtonFiltration_mono φ
  is_le hab := le_iSup₂_of_le _ hab le_rfl
  is_sup _ _ h := iSup₂_le h

/-- The Newton filtration exhausts the cone algebra: the union of the `F_a` is spanned by the
monomials whose exponent lies in the cone over the Newton polytope. -/
theorem iSup_newtonFiltration (φ : LaurentRing R K) :
    ⨆ a, newtonFiltration φ a =
      supported R R {m | latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ)} := by
  refine le_antisymm (iSup_le fun a => supported_mono fun _ hm => hm.1) fun f hf => ?_
  rw [mem_supported] at hf
  refine Submodule.mem_iSup_of_mem
    (∑ m ∈ f.coeff.support, gauge (newtonPolytope φ) (latticePoint m))
    (mem_newtonFiltration_iff.2 fun m hm => ⟨hf hm, ?_⟩)
  exact Finset.single_le_sum (f := fun m => gauge (newtonPolytope φ) (latticePoint m))
    (fun _ _ => gauge_nonneg _) hm

/-- An element of the cone algebra `⋃_a F_a` lies in some step of the Newton filtration. -/
theorem mem_iSup_newtonFiltration_iff :
    f ∈ ⨆ a, newtonFiltration φ a ↔ ∃ a, f ∈ newtonFiltration φ a :=
  Submodule.mem_iSup_of_directed _ (newtonFiltration_mono φ).directed_le

/-- A finite family in the cone algebra `⋃_a F_a` lies in a common step of the Newton
filtration. -/
theorem exists_forall_mem_newtonFiltration_of_mem_iSup {ι : Type*} [Finite ι]
    {x : ι → LaurentRing R K} (hx : ∀ i, x i ∈ ⨆ a, newtonFiltration φ a) :
    ∃ b, ∀ i, x i ∈ newtonFiltration φ b := by
  choose c hc using fun i ↦ mem_iSup_newtonFiltration_iff.1 (hx i)
  obtain ⟨b, hb⟩ := Finite.exists_le c
  exact ⟨b, fun i ↦ newtonFiltration_mono φ (hb i) (hc i)⟩

/-- An element lies in `F_{<a}` exactly when it lies in some `F_b` with `b < a`. -/
theorem mem_newtonFiltrationLT_iff_exists_lt :
    f ∈ newtonFiltrationLT φ a ↔ ∃ b < a, f ∈ newtonFiltration φ b := by
  -- `F_{<a}` is the union of the directed family `F_b`, `b < a`
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by linarith⟩⟩
  rw [newtonFiltrationLT_def, iSup_subtype', Submodule.mem_iSup_of_directed
    (fun b : {b // b < a} ↦ newtonFiltration φ b)
    ((newtonFiltration_mono φ).comp (Subtype.val_monotone _)).directed_le, Subtype.exists]
  simp only [exists_prop]

/-- A finite family in `F_{<a}` lies in a common `F_b` with `b < a`. -/
theorem exists_lt_forall_mem_newtonFiltration {ι : Type*} [Finite ι] {x : ι → LaurentRing R K}
    (hx : ∀ i, x i ∈ newtonFiltrationLT φ a) : ∃ b < a, ∀ i, x i ∈ newtonFiltration φ b := by
  choose c hca hc using fun i ↦ mem_newtonFiltrationLT_iff_exists_lt.1 (hx i)
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨a - 1, by linarith, fun i ↦ isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max c
    exact ⟨c i₀, hca i₀, fun i ↦ newtonFiltration_mono φ (hi₀ i) (hc i)⟩

/-- For a convenient Laurent polynomial, the Newton filtration exhausts the whole Laurent ring:
every exponent lies in the cone over the Newton polytope. -/
theorem IsConvenient.iSup_newtonFiltration_eq_top (hφ : IsConvenient φ) :
    ⨆ a, newtonFiltration φ a = ⊤ := by
  rw [iSup_newtonFiltration, hφ.hull_newtonPolytope_eq_top]
  exact eq_top_iff.2 fun f _ ↦ mem_supported.2 fun _ _ ↦ Set.mem_ofPred.2 ConvexCone.mem_top

end Filtration

/-! ### The cone monoid and the Rees monoid -/

section Monoids

variable [Semiring R] (φ : LaurentRing R K)

/-- The lattice points `C_Δ ∩ ℤ^(K)` of the cone over the Newton polytope `Δ(φ)`: the exponents
`m` whose lattice point lies in `ConvexCone.hull ℝ (newtonPolytope φ)`. They form a submonoid of
the exponent lattice, whose monoid algebra is the cone algebra. -/
noncomputable def newtonConeMonoid : AddSubmonoid (K →₀ ℤ) :=
  ((ConvexCone.hull ℝ (newtonPolytope φ)).toPointedCone
    (ConvexCone.subset_hull (zero_mem_newtonPolytope φ))).latticePoints latticePoint

variable {φ} in
@[simp]
theorem mem_newtonConeMonoid {m : K →₀ ℤ} :
    m ∈ newtonConeMonoid φ ↔ latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) :=
  PointedCone.mem_latticePoints.trans (ConvexCone.mem_toPointedCone _ _)

variable {φ} in
/-- The exponents of `φ` lie in the lattice points of its Newton cone. -/
theorem mem_newtonConeMonoid_of_mem_support {m : K →₀ ℤ} (hm : m ∈ φ.coeff.support) :
    m ∈ newtonConeMonoid φ :=
  mem_newtonConeMonoid.2 (ConvexCone.subset_hull (latticePoint_mem_newtonPolytope hm))

/-- The **Newton–Rees monoid**: the pairs `(m, s) ∈ ℤ^(K) × ℝ` with `m` in the Newton cone and
Newton height `h(m) ≤ s`. Its monoid algebra is the Rees algebra `⨁_s F_s t^s` of the Newton
filtration, the pair `(m, s)` standing for `x^m t^s`. It is closed under addition because the
Newton height is subadditive on the cone. -/
noncomputable def newtonReesMonoid : AddSubmonoid ((K →₀ ℤ) × ℝ) where
  carrier := {p | p.1 ∈ newtonConeMonoid φ ∧ gauge (newtonPolytope φ) (latticePoint p.1) ≤ p.2}
  add_mem' {p q} hp hq := by
    refine ⟨add_mem hp.1 hq.1, ?_⟩
    rw [Prod.fst_add, Prod.snd_add, map_add]
    exact (gauge_add_le_of_mem_hull (convex_newtonPolytope φ) (mem_newtonConeMonoid.1 hp.1)
      (mem_newtonConeMonoid.1 hq.1)).trans
      (add_le_add hp.2 hq.2)
  zero_mem' := ⟨zero_mem _, by simp⟩

variable {φ} in
@[simp]
theorem mem_newtonReesMonoid {p : (K →₀ ℤ) × ℝ} :
    p ∈ newtonReesMonoid φ ↔
      p.1 ∈ newtonConeMonoid φ ∧ gauge (newtonPolytope φ) (latticePoint p.1) ≤ p.2 :=
  Iff.rfl

end Monoids

/-! ### The cross-polytope: `φ = ∑ᵢ (x_i + x_i⁻¹)` -/

section CrossPolytope

variable [Semiring R] [Fintype K]

/-- The exponents of `∑ᵢ (x_i + x_i⁻¹)` are the unit vectors `eᵢ` and their opposites `-eᵢ`. -/
theorem support_coeff_sum_X_add_inv [DecidableEq K] [Nontrivial R] :
    (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)) :
      LaurentRing R K).coeff.support =
      Finset.univ.image (fun i => Finsupp.single i 1) ∪
        Finset.univ.image (fun i => -Finsupp.single i 1) := by
  have hne (i j : K) : -Finsupp.single i (1 : ℤ) ≠ Finsupp.single j 1 := fun h => by
    have := DFunLike.congr_fun h j
    by_cases hij : i = j <;> simp [hij] at this
  have hinj (i j : K) : Finsupp.single i (1 : ℤ) = Finsupp.single j 1 ↔ i = j :=
    Finsupp.single_left_inj one_ne_zero
  ext m
  simp only [coeff_sum, coeff_add, X_def, val_inv_unitX, coeff_single, Finsupp.single_neg,
    Finsupp.mem_support_iff, sum_apply, add_apply, Finsupp.single_apply,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  by_cases h₁ : ∃ j, Finsupp.single j 1 = m
  · obtain ⟨j, rfl⟩ := h₁
    simp [fun i => (hne i j).symm, hinj]
  by_cases h₂ : ∃ j, -Finsupp.single j 1 = m
  · obtain ⟨j, rfl⟩ := h₂
    simp [hne, hinj]
  push Not at h₁ h₂
  simp [h₁, h₂, fun j => (h₁ j).symm, fun j => (h₂ j).symm]

variable (R K) in
/-- The Newton polytope of `∑ᵢ (x_i + x_i⁻¹)` is the cross-polytope, the ℓ¹ unit ball. -/
theorem newtonPolytope_sum_X_add_inv [Nontrivial R] :
    newtonPolytope (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)) :
      LaurentRing R K) = l1Ball K := by
  classical
  rw [newtonPolytope_def, support_coeff_sum_X_add_inv, l1Ball_eq_convexHull]
  simp [Set.image_union, ← Set.range_comp, Function.comp_def, latticePoint_single]

variable (R) in
/-- The Newton height of `∑ᵢ (x_i + x_i⁻¹)` is the ℓ¹ norm of the exponent. -/
theorem gauge_newtonPolytope_sum_X_add_inv [Nontrivial R] (m : K →₀ ℤ) :
    gauge (newtonPolytope (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)) :
      LaurentRing R K)) (latticePoint m) = ∑ i, |(m i : ℝ)| := by
  rw [newtonPolytope_sum_X_add_inv, gauge_l1Ball]
  simp

/-- `∑ᵢ (x_i + x_i⁻¹)` is convenient: its Newton polytope is the cross-polytope. -/
theorem isConvenient_sum_X_add_inv [Nontrivial R] :
    IsConvenient (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K))) := by
  rw [isConvenient_iff, newtonPolytope_sum_X_add_inv]
  exact zero_mem_interior_l1Ball K

variable (R K) in
/-- The cone over the Newton polytope of `∑ᵢ (x_i + x_i⁻¹)` is the whole space. -/
theorem hull_newtonPolytope_sum_X_add_inv [Nontrivial R] :
    ConvexCone.hull ℝ (newtonPolytope (∑ i, (X i +
      (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)) : LaurentRing R K)) = ⊤ :=
  isConvenient_sum_X_add_inv.hull_newtonPolytope_eq_top

/-- For `φ = ∑ᵢ (x_i + x_i⁻¹)`, the Newton filtration is the filtration by the ℓ¹ degree: a
Laurent polynomial lies in `F_a` exactly when each of its exponents has ℓ¹ norm at most `a`. -/
theorem mem_newtonFiltration_sum_X_add_inv_iff [Nontrivial R] {f : LaurentRing R K} {a : ℝ} :
    f ∈ newtonFiltration (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K))) a ↔
      ∀ m ∈ f.coeff.support, ∑ i, |(m i : ℝ)| ≤ a := by
  rw [mem_newtonFiltration_iff, hull_newtonPolytope_sum_X_add_inv]
  simp only [gauge_newtonPolytope_sum_X_add_inv, ConvexCone.mem_top, true_and]

end CrossPolytope

end TauCeti.LaurentRing
