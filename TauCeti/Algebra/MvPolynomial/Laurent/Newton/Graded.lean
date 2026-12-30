/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.Polytope
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.MonoidAlgebra.Ideal
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# The associated graded ring of the Newton filtration

Let `φ` be a Laurent polynomial in the variables `K`, with Newton polytope `Δ = Δ(φ)`, cone
`C_Δ` and Newton height `h = gauge Δ`. The lattice points of the cone form a submonoid
`C_Δ ∩ ℤ^(K)` of the exponent lattice (`TauCeti.LaurentRing.newtonConeMonoid`), and the Newton
filtration `F_a` (`TauCeti.LaurentRing.newtonFiltration`) is a multiplicative filtration of its
monoid algebra, the cone algebra. This file constructs the associated graded ring
`gr = ⨁_a F_a / F_{<a}` (`TauCeti.LaurentRing.NewtonGraded`). This is the ring of Kouchnirenko's
theorem: over `ℂ`, when `φ` is Newton-nondegenerate and `Δ` is full dimensional, the leading forms
of the Euler derivatives `θ_1 φ, …, θ_n φ` form a regular sequence in `gr`.

The construction is the Rees construction for a filtration indexed by `ℝ`. The pairs `(m, s)` with
`m ∈ C_Δ` and `h(m) ≤ s` form a submonoid of `ℤ^(K) × ℝ`
(`TauCeti.LaurentRing.newtonReesMonoid`), because `h` is subadditive on the cone; its monoid
algebra is the Rees algebra `⨁_s F_s t^s`. The pairs with `h(m) < s` form a monoid ideal in it,
spanning the ideal `⨁_s F_{<s} t^s`, and `gr` is the quotient. The classes of `x^m t^{h(m)}`,
for `m ∈ C_Δ`, form an `R`-basis of `gr` (`TauCeti.LaurentRing.NewtonGraded.basis`), the basis
vector `x^m` being homogeneous of degree `h(m)`: the degree-`a` part of `gr`
(`TauCeti.LaurentRing.newtonGradedPiece`) is the span of the basis vectors of height `a`, and these
parts make `gr` an `ℝ`-graded `R`-algebra (`GradedAlgebra`). Multiplication is the one
Kouchnirenko describes: `x^m · x^{m'}` is `x^{m+m'}` when `h(m + m') = h(m) + h(m')`
(geometrically, when `m` and `m'` lie in the cone over a common face of `Δ` not containing the
origin), and `0` otherwise (`TauCeti.LaurentRing.NewtonGraded.basis_mul`).

The *symbol* map `σ_a : F_a → gr` (`TauCeti.LaurentRing.newtonSymbol`) keeps the monomials of
height exactly `a`. Its kernel is `F_{<a}` (`TauCeti.LaurentRing.ker_newtonSymbol`) and its image
is the degree-`a` part of `gr` (`TauCeti.LaurentRing.range_newtonSymbol`), so it
identifies `F_a / F_{<a}` with the degree-`a` part of `gr`
(`TauCeti.LaurentRing.newtonGradedPieceEquiv`), and symbols multiply:
`σ_a(f) σ_b(g) = σ_{a+b}(f g)` (`TauCeti.LaurentRing.newtonSymbol_mul`). The leading form of an
element of `F_1`, such as `θ_i φ`, is its symbol in degree `1`, whose coordinates
`TauCeti.LaurentRing.NewtonGraded.basis_repr_newtonSymbol` computes.

The graded ring need not be isomorphic to the cone algebra: for `φ = ∑ᵢ (x_i + x_i⁻¹)` the cone
is the whole space and the height is the ℓ¹ norm, so `x_i · x_i⁻¹ = 0` in `gr`, the product `1`
having height `0 < 2`
(`TauCeti.LaurentRing.NewtonGraded.basis_single_mul_basis_neg_single_sum_X_add_inv`), so `gr` is
not a domain.

## Main definitions

* `TauCeti.LaurentRing.NewtonGraded φ`: the associated graded ring of the Newton filtration of
  the cone algebra.
* `TauCeti.LaurentRing.NewtonGraded.basis φ`: its monomial basis, indexed by `C_Δ ∩ ℤ^(K)`.
* `TauCeti.LaurentRing.newtonGradedPiece φ a`: the degree-`a` part of `gr`, the span of the basis
  vectors of Newton height `a`; these parts form the `GradedAlgebra` instance on `gr`.
* `TauCeti.LaurentRing.newtonSymbol φ a`: the symbol map `F_a → gr`.
* `TauCeti.LaurentRing.newtonGradedPieceEquiv φ a`: `F_a / F_{<a}` is the degree-`a` part of
  `gr`.
* `TauCeti.LaurentRing.NewtonGraded.toGr φ` and `TauCeti.LaurentRing.NewtonGraded.ofGr φ`: the
  coefficient map from the Laurent ring to `gr`, which drops the monomials outside the cone, and
  the monomial lift from `gr` back to the Laurent ring.

## Main results

* `TauCeti.LaurentRing.NewtonGraded.basis_nsmul`: `x^{nm} = (x^m)^n`.
* `TauCeti.LaurentRing.NewtonGraded.basis_mul` and `TauCeti.LaurentRing.NewtonGraded.basis_zero`:
  the multiplication table of the monomial basis, with unit `x^0`.
* `TauCeti.LaurentRing.NewtonGraded.basis_repr_newtonSymbol`: the coordinates of a symbol.
* `TauCeti.LaurentRing.newtonSymbol_mul`: symbols are multiplicative.
* `TauCeti.LaurentRing.ker_newtonSymbol` and `TauCeti.LaurentRing.range_newtonSymbol`: the kernel
  of `σ_a` is `F_{<a}`, and its image is the degree-`a` part of `gr`.
* `TauCeti.LaurentRing.isInternal_newtonGradedPiece`: `gr` is the internal direct sum of its
  homogeneous parts.
* `TauCeti.LaurentRing.NewtonGraded.basis_repr_proj` and
  `TauCeti.LaurentRing.NewtonGraded.proj_basis`: the coordinates of a homogeneous component, and
  the homogeneous components of a basis vector.
* `TauCeti.LaurentRing.NewtonGraded.newtonSymbol_eq_proj_toGr`: the symbol of `f ∈ F_a` is the
  degree-`a` component of its image under the coefficient map.
* `TauCeti.LaurentRing.NewtonGraded.toGr_ofGr` and `TauCeti.LaurentRing.NewtonGraded.ofGr_toGr`:
  the coefficient map and the monomial lift are mutually inverse between the cone algebra
  `⋃_a F_a` and `gr`.

## Implementation notes

The monomial basis is the basis `AddMonoidAlgebra.quotientSpanOf'ImageBasis` of the quotient of a
monoid algebra by a translation-stable monomial ideal, reindexed from the exponents `(m, h(m))` of
the Rees monoid to the lattice points `m` of the cone.

## References

* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §2,
  for the graded ring of the Newton filtration and its multiplication rule.
* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997), §2
  and (4.3), for the graded ring associated with the weight filtration of the cone algebra.
-/

public section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### The associated graded ring -/

variable [CommRing R] (φ : LaurentRing R K)

/-- The **associated graded ring of the Newton filtration** of the cone algebra,
`gr = ⨁_a F_a / F_{<a}`, built as the quotient of the Rees algebra `⨁_s F_s t^s` by its ideal
`⨁_s F_{<s} t^s`, spanned by the monomials `x^m t^s` with `h(m) < s`. It has the monomial basis
`TauCeti.LaurentRing.NewtonGraded.basis`, indexed by the lattice points of the Newton cone, with
the multiplication of `TauCeti.LaurentRing.NewtonGraded.basis_mul`. -/
def NewtonGraded : Type _ :=
  AddMonoidAlgebra R (newtonReesMonoid φ) ⧸ Ideal.span (of' R (newtonReesMonoid φ) ''
    {p | gauge (newtonPolytope φ) (latticePoint p.val.1) < p.val.2})

noncomputable instance : CommRing (NewtonGraded φ) :=
  inferInstanceAs (CommRing (AddMonoidAlgebra R (newtonReesMonoid φ) ⧸
    Ideal.span (of' R (newtonReesMonoid φ) ''
      {p | gauge (newtonPolytope φ) (latticePoint p.val.1) < p.val.2})))

noncomputable instance : Algebra R (NewtonGraded φ) :=
  inferInstanceAs (Algebra R (AddMonoidAlgebra R (newtonReesMonoid φ) ⧸
    Ideal.span (of' R (newtonReesMonoid φ) ''
      {p | gauge (newtonPolytope φ) (latticePoint p.val.1) < p.val.2})))

namespace NewtonGraded

variable {φ}

/-- The exponents `(m, s)` of the Rees monoid with `h(m) < s`, those of `⨁_s F_{<s} t^s`. -/
private def strict (φ : LaurentRing R K) : Set (newtonReesMonoid φ) :=
  {p | gauge (newtonPolytope φ) (latticePoint p.val.1) < p.val.2}

/-- The exponents of positive excess form a monoid ideal: the Newton height is subadditive. -/
private theorem add_mem_strict (d p : newtonReesMonoid φ) (hp : p ∈ strict φ) :
    d + p ∈ strict φ := by
  have hd := d.property
  rw [mem_newtonReesMonoid] at hd
  simp only [strict, Set.mem_ofPred_eq, AddMemClass.coe_add, Prod.fst_add, Prod.snd_add,
    map_add] at hp ⊢
  exact (gauge_add_le_of_mem_hull (convex_newtonPolytope φ) (mem_newtonConeMonoid.1 hd.1)
    (mem_newtonConeMonoid.1 (mem_newtonReesMonoid.1 p.property).1)).trans_lt
    (add_lt_add_of_le_of_lt hd.2 hp)

/-- The quotient map from the Rees algebra. -/
private noncomputable def mk : AddMonoidAlgebra R (newtonReesMonoid φ) →ₐ[R] NewtonGraded φ :=
  Ideal.Quotient.mkₐ R (Ideal.span (of' R (newtonReesMonoid φ) '' strict φ))

private theorem mk_single_of_lt (p : newtonReesMonoid φ)
    (hp : gauge (newtonPolytope φ) (latticePoint p.val.1) < p.val.2) (r : R) :
    mk (single p r) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 <| (mem_ideal_span_of'_image_iff add_mem_strict).2
    fun q hq ↦ by rw [coeff_single, Finsupp.single_eq_of_ne (by rintro rfl; exact hq hp)]

/-- The exponent `(m, h(m))` of the Rees algebra, standing for `x^m t^{h(m)}`. -/
private noncomputable def diag (m : newtonConeMonoid φ) : newtonReesMonoid φ :=
  ⟨(m, gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ))),
    mem_newtonReesMonoid.2 ⟨m.property, le_rfl⟩⟩

/-- The exponents of the Rees monoid off the ideal of positive excess are the `(m, h(m))`. -/
private noncomputable def complStrictEquiv : ↥(strict φ)ᶜ ≃ newtonConeMonoid φ where
  toFun p := ⟨p.val.val.1, (mem_newtonReesMonoid.1 p.val.property).1⟩
  invFun m := ⟨diag m, by simp [strict, diag]⟩
  left_inv p := Subtype.ext <| Subtype.ext <| Prod.ext rfl
    (le_antisymm (mem_newtonReesMonoid.1 p.val.property).2 (not_lt.1 p.property))
  right_inv _ := rfl

variable (φ) in
/-- The monomial basis of the associated graded ring of the Newton filtration: the basis vector
indexed by `m ∈ C_Δ ∩ ℤ^(K)` is the class of `x^m` in `F_{h(m)} / F_{<h(m)}`. -/
noncomputable def basis : Module.Basis (newtonConeMonoid φ) R (NewtonGraded φ) :=
  (quotientSpanOf'ImageBasis R add_mem_strict).reindex complStrictEquiv

-- `basis φ` is the reindexed monomial basis of the quotient defining `NewtonGraded φ`, and `mk`
-- is that quotient map, so the two lemmas below apply after unfolding `NewtonGraded φ`.
private theorem basis_eq_mk (m : newtonConeMonoid φ) : basis φ m = mk (single (diag m) 1) :=
  (Module.Basis.reindex_apply (quotientSpanOf'ImageBasis R add_mem_strict) complStrictEquiv
    m).trans (quotientSpanOf'ImageBasis_apply add_mem_strict _)

/-- Every monomial of the Rees algebra is, in `gr`, either a multiple of a basis vector or zero. -/
private theorem mk_single_eq (p : newtonReesMonoid φ) (r : R) :
    mk (single p r) = if gauge (newtonPolytope φ) (latticePoint p.val.1) = p.val.2 then
      r • basis φ ⟨p.val.1, (mem_newtonReesMonoid.1 p.property).1⟩ else 0 := by
  split_ifs with h
  · have hp : p = diag ⟨p.val.1, (mem_newtonReesMonoid.1 p.property).1⟩ :=
      Subtype.ext (Prod.ext rfl h.symm)
    rw [basis_eq_mk, ← map_smul, smul_single, smul_eq_mul, mul_one, ← hp]
  · exact mk_single_of_lt p (lt_of_le_of_ne (mem_newtonReesMonoid.1 p.property).2 h) r

/-- The monomial basis vector of the origin is the unit of `gr`. -/
@[simp]
theorem basis_zero : basis φ 0 = 1 := by
  have h0 : diag (0 : newtonConeMonoid φ) = 0 := Subtype.ext (Prod.ext rfl (by simp [diag]))
  rw [basis_eq_mk, h0, ← one_def, map_one]

/-- **The multiplication of the Newton graded ring** (Kouchnirenko): `x^m · x^{m'}` is
`x^{m+m'}` when the Newton height is additive on `m` and `m'`, and `0` when
`h(m + m') < h(m) + h(m')`. -/
theorem basis_mul (m m' : newtonConeMonoid φ) :
    basis φ m * basis φ m' =
      if gauge (newtonPolytope φ) (latticePoint ((m + m' : newtonConeMonoid φ) : K →₀ ℤ)) =
          gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) +
            gauge (newtonPolytope φ) (latticePoint (m' : K →₀ ℤ)) then
        basis φ (m + m')
      else 0 := by
  have hadd : ((diag m + diag m' : newtonReesMonoid φ) : (K →₀ ℤ) × ℝ) =
      (((m + m' : newtonConeMonoid φ) : K →₀ ℤ), gauge (newtonPolytope φ)
        (latticePoint (m : K →₀ ℤ)) + gauge (newtonPolytope φ) (latticePoint (m' : K →₀ ℤ))) := by
    simp [diag]
  rw [basis_eq_mk, basis_eq_mk, ← map_mul, single_mul_single, mul_one, mk_single_eq, one_smul]
  simp only [hadd, Subtype.coe_eta]

/-- The powers of a monomial of the Newton graded ring are the monomials of the multiples of its
exponent: the Newton height is additive on them. -/
theorem basis_nsmul (n : ℕ) (m : newtonConeMonoid φ) : basis φ (n • m) = basis φ m ^ n := by
  induction n with
  | zero => rw [zero_nsmul, basis_zero, pow_zero]
  | succ n ih =>
    have h : ((n • m + m : newtonConeMonoid φ) : K →₀ ℤ) = (n + 1) • (m : K →₀ ℤ) := by
      rw [← succ_nsmul, AddSubmonoidClass.coe_nsmul]
    rw [pow_succ, ← ih, succ_nsmul, basis_mul, ite_eq_left]
    rw [h, AddSubmonoidClass.coe_nsmul, gauge_newtonPolytope_nsmul, gauge_newtonPolytope_nsmul,
      succ_nsmul]

end NewtonGraded

/-! ### The homogeneous parts -/

open NewtonGraded

/-- The **degree-`a` part** of the associated graded ring of the Newton filtration: the span of the
basis vectors `x^m` of Newton height `h(m) = a`. The symbol map identifies it with `F_a / F_{<a}`
(`TauCeti.LaurentRing.newtonGradedPieceEquiv`), and these parts make `gr` an `ℝ`-graded algebra. -/
noncomputable def newtonGradedPiece (a : ℝ) : Submodule R (NewtonGraded φ) :=
  Submodule.span R (basis φ '' {m | gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a})

variable {φ} in
/-- The basis vector `x^m` is homogeneous of degree `h(m)`. -/
theorem NewtonGraded.basis_mem_newtonGradedPiece (m : newtonConeMonoid φ) :
    basis φ m ∈ newtonGradedPiece φ (gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ))) :=
  Submodule.subset_span ⟨m, rfl, rfl⟩

variable {φ} in
/-- An element of `gr` lies in the degree-`a` part exactly when every basis vector `x^m` in its
support has Newton height `h(m) = a`. -/
theorem mem_newtonGradedPiece_iff {a : ℝ} {x : NewtonGraded φ} :
    x ∈ newtonGradedPiece φ a ↔
      ∀ m, (basis φ).repr x m ≠ 0 → gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a := by
  rw [newtonGradedPiece, Module.Basis.mem_span_image]
  exact ⟨fun h m hm ↦ h (Finsupp.mem_support_iff.2 hm),
    fun h m hm ↦ h m (Finsupp.mem_support_iff.1 hm)⟩

/-- The associated graded ring of the Newton filtration is the internal direct sum of its
homogeneous parts. -/
theorem isInternal_newtonGradedPiece : DirectSum.IsInternal (newtonGradedPiece φ) :=
  (basis φ).isInternal_span_image_fiber _

/-! ### The symbol map -/

open scoped Classical in
/-- The degree-`a` symbol of an arbitrary Laurent polynomial: the class in `gr` of its monomials
of height exactly `a` lying in the cone. -/
private noncomputable def symbolAux (a : ℝ) : LaurentRing R K →ₗ[R] NewtonGraded φ :=
  Finsupp.linearCombination R (fun m ↦ if h : m ∈ newtonConeMonoid φ ∧
      gauge (newtonPolytope φ) (latticePoint m) = a then basis φ ⟨m, h.1⟩ else 0) ∘ₗ
    (coeffLinearEquiv R).toLinearMap

/-- The **symbol map** `σ_a : F_a → gr` of the Newton filtration, sending `f ∈ F_a` to its class
in `F_a / F_{<a}`, the degree-`a` part of the associated graded ring: the monomials of `f` of
Newton height exactly `a` are kept, the others, of height less than `a`, are dropped. -/
noncomputable def newtonSymbol (a : ℝ) : newtonFiltration φ a →ₗ[R] NewtonGraded φ :=
  (symbolAux φ a).domRestrict (newtonFiltration φ a)

variable {φ}

private theorem newtonSymbol_apply (a : ℝ) (f : newtonFiltration φ a) :
    newtonSymbol φ a f = symbolAux φ a f := by
  rw [newtonSymbol, LinearMap.domRestrict_apply]

open scoped Classical in
private theorem symbolAux_single (a : ℝ) (m : K →₀ ℤ) (r : R) :
    symbolAux φ a (single m r) = if h : m ∈ newtonConeMonoid φ ∧
      gauge (newtonPolytope φ) (latticePoint m) = a then r • basis φ ⟨m, h.1⟩ else 0 := by
  rw [symbolAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply,
    coeff_single, Finsupp.linearCombination_single]
  split_ifs <;> simp

/-- On a monomial whose exponent lies in the cone, the symbol keeps it exactly when its height is
`a`. -/
private theorem symbolAux_single_of_mem (a : ℝ) {m : K →₀ ℤ} (hm : m ∈ newtonConeMonoid φ)
    (r : R) : symbolAux φ a (single m r) =
      if gauge (newtonPolytope φ) (latticePoint m) = a then r • basis φ ⟨m, hm⟩ else 0 := by
  rw [symbolAux_single]
  by_cases ha : gauge (newtonPolytope φ) (latticePoint m) = a
  · rw [dite_eq_left ⟨hm, ha⟩, ite_eq_left ha]
  · rw [dite_eq_right fun h ↦ ha h.2, ite_eq_right ha]

private theorem basis_repr_symbolAux (a : ℝ) (f : LaurentRing R K) (m : newtonConeMonoid φ) :
    (basis φ).repr (symbolAux φ a f) m =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a then f.coeff m else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_apply, hf, hg, coeff_add, add_apply]
    split_ifs <;> simp
  | single m' r =>
    rw [symbolAux_single, coeff_single]
    by_cases hm' : m' = m
    · subst hm'
      by_cases ha : gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a <;> simp [ha]
    · have hne : ∀ h : m' ∈ newtonConeMonoid φ, (⟨m', h⟩ : newtonConeMonoid φ) ≠ m :=
        fun _ h ↦ hm' (congrArg Subtype.val h)
      split_ifs <;> simp [hm', hne]

/-- The coordinates of a symbol in the monomial basis: the coordinate of `σ_a(f)` on `x^m` is
the coefficient of `x^m` in `f` when `h(m) = a`, and `0` otherwise. -/
@[simp]
theorem NewtonGraded.basis_repr_newtonSymbol {a : ℝ} (f : newtonFiltration φ a)
    (m : newtonConeMonoid φ) :
    (basis φ).repr (newtonSymbol φ a f) m =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a then
        (f : LaurentRing R K).coeff m else 0 := by
  rw [newtonSymbol_apply, basis_repr_symbolAux]

/-- The symbol of a monomial `r x^m` of `F_a` is `r x^m` if `h(m) = a`, and `0` if
`h(m) < a`. -/
theorem newtonSymbol_single {a : ℝ} {m : K →₀ ℤ} (hm : m ∈ newtonConeMonoid φ)
    (ha : gauge (newtonPolytope φ) (latticePoint m) ≤ a) (r : R) :
    newtonSymbol φ a ⟨single m r, single_mem_newtonFiltration r (mem_newtonConeMonoid.1 hm) ha⟩ =
      if gauge (newtonPolytope φ) (latticePoint m) = a then r • basis φ ⟨m, hm⟩ else 0 := by
  rw [newtonSymbol_apply, symbolAux_single_of_mem a hm]

/-- The symbols of two monomials multiply as the monomials do. -/
private theorem symbolAux_single_mul_single {a b : ℝ} {m m' : K →₀ ℤ}
    (hm : m ∈ newtonConeMonoid φ) (ha : gauge (newtonPolytope φ) (latticePoint m) ≤ a)
    (hm' : m' ∈ newtonConeMonoid φ) (hb : gauge (newtonPolytope φ) (latticePoint m') ≤ b) :
    symbolAux φ (a + b) (single m 1 * single m' 1) =
      symbolAux φ a (single m 1) * symbolAux φ b (single m' 1) := by
  have hle := gauge_add_le_of_mem_hull (convex_newtonPolytope φ) (mem_newtonConeMonoid.1 hm)
    (mem_newtonConeMonoid.1 hm')
  rw [← map_add] at hle
  rw [single_mul_single, mul_one, symbolAux_single_of_mem _ (add_mem hm hm'),
    symbolAux_single_of_mem _ hm, symbolAux_single_of_mem _ hm']
  by_cases hab : gauge (newtonPolytope φ) (latticePoint m) = a ∧
      gauge (newtonPolytope φ) (latticePoint m') = b
  · -- both monomials have the exact degree, so their symbols multiply as basis vectors
    obtain ⟨rfl, rfl⟩ := hab
    rw [ite_eq_left rfl, ite_eq_left rfl, one_smul, one_smul, one_smul, basis_mul,
      AddMemClass.mk_add_mk]
  · -- one symbol vanishes, and the product has height less than `a + b`
    rcases not_and_or.1 hab with h | h
    · rw [ite_eq_right h, zero_mul, ite_eq_right (hle.trans_lt
        (add_lt_add_of_lt_of_le (lt_of_le_of_ne ha h) hb)).ne]
    · rw [ite_eq_right h, mul_zero, ite_eq_right (hle.trans_lt
        (add_lt_add_of_le_of_lt ha (lt_of_le_of_ne hb h))).ne]

/-- **Symbols are multiplicative**: for `f ∈ F_a` and `g ∈ F_b`,
`σ_{a+b}(f g) = σ_a(f) σ_b(g)`. This is what makes `gr` the associated graded ring of the Newton
filtration. -/
theorem newtonSymbol_mul {a b : ℝ} (f : newtonFiltration φ a) (g : newtonFiltration φ b) :
    newtonSymbol φ (a + b) ⟨f * g, mul_mem_newtonFiltration f.property g.property⟩ =
      newtonSymbol φ a f * newtonSymbol φ b g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  rw [newtonSymbol_apply, newtonSymbol_apply, newtonSymbol_apply]
  rw [newtonFiltration_def, supported_eq_span_single] at hf hg
  -- both sides are linear in `f` and in `g`, so it suffices to compare them on monomials
  refine LinearMap.eqOn_span (f := symbolAux φ (a + b) ∘ₗ LinearMap.mulRight R g)
    (g := LinearMap.mulRight R (symbolAux φ b g) ∘ₗ symbolAux φ a) ?_ hf
  rintro _ ⟨m, ⟨hm, ha⟩, rfl⟩
  refine LinearMap.eqOn_span (f := symbolAux φ (a + b) ∘ₗ LinearMap.mulLeft R (single m 1))
    (g := LinearMap.mulLeft R (symbolAux φ a (single m 1)) ∘ₗ symbolAux φ b) ?_ hg
  rintro _ ⟨m', ⟨hm', hb⟩, rfl⟩
  exact symbolAux_single_mul_single (mem_newtonConeMonoid.2 hm) ha
    (mem_newtonConeMonoid.2 hm') hb

/-- The symbol map does not depend on how the degree is written. -/
theorem newtonSymbol_congr {a b : ℝ} (h : a = b) (f : LaurentRing R K)
    (ha : f ∈ newtonFiltration φ a) (hb : f ∈ newtonFiltration φ b) :
    newtonSymbol φ a ⟨f, ha⟩ = newtonSymbol φ b ⟨f, hb⟩ := by
  subst h
  rfl

/-- The kernel of the symbol map `σ_a : F_a → gr` is `F_{<a}`. -/
theorem ker_newtonSymbol (a : ℝ) :
    LinearMap.ker (newtonSymbol φ a) =
      (newtonFiltrationLT φ a).comap (newtonFiltration φ a).subtype := by
  ext ⟨f, hf⟩
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_newtonFiltrationLT_iff,
    ← (basis φ).repr.injective.eq_iff, map_zero]
  rw [mem_newtonFiltration_iff] at hf
  refine ⟨fun h m hm ↦ ⟨(hf m hm).1, lt_of_le_of_ne (hf m hm).2 fun hma ↦ ?_⟩,
    fun h ↦ Finsupp.ext fun m ↦ ?_⟩
  · have := DFunLike.congr_fun h ⟨m, mem_newtonConeMonoid.2 (hf m hm).1⟩
    rw [basis_repr_newtonSymbol, ite_eq_left hma, zero_apply] at this
    exact Finsupp.mem_support_iff.1 hm this
  · rw [basis_repr_newtonSymbol, zero_apply]
    split_ifs with hma
    · by_contra hne
      exact (h m (Finsupp.mem_support_iff.2 hne)).2.ne hma
    · rfl

/-- The image of the symbol map `σ_a : F_a → gr` is the degree-`a` part of `gr`, the span of the
basis vectors `x^m` with `h(m) = a`. -/
theorem range_newtonSymbol (a : ℝ) :
    LinearMap.range (newtonSymbol φ a) = newtonGradedPiece φ a := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    refine mem_newtonGradedPiece_iff.2 fun m hm ↦ ?_
    rw [basis_repr_newtonSymbol] at hm
    by_contra h
    exact hm (ite_eq_right h)
  · rw [newtonGradedPiece, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hm : gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a := hm
    refine ⟨⟨single m 1, single_mem_newtonFiltration 1 (mem_newtonConeMonoid.1 m.property)
      (le_of_eq hm)⟩, ?_⟩
    rw [newtonSymbol_single m.property (le_of_eq hm), ite_eq_left hm, one_smul]

/-- Multiplication adds Newton degrees: symbols multiply (`TauCeti.LaurentRing.newtonSymbol_mul`),
and the degree-`a` part of `gr` is the image of `σ_a`. -/
instance : SetLike.GradedMonoid (newtonGradedPiece φ) where
  one_mem := by
    simpa [basis_zero] using basis_mem_newtonGradedPiece (0 : newtonConeMonoid φ)
  mul_mem {a b} x y hx hy := by
    rw [← range_newtonSymbol] at hx hy ⊢
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨_, newtonSymbol_mul f g⟩

/-- The associated graded ring of the Newton filtration is an `ℝ`-graded `R`-algebra, graded by
the Newton height of its basis vectors. -/
noncomputable instance : GradedAlgebra (newtonGradedPiece φ) :=
  { (isInternal_newtonGradedPiece φ).chooseDecomposition with }

/-- The degree-`a` component of a basis vector `x^m` is `x^m` itself if `x^m` has Newton height
`h(m) = a`, and `0` otherwise. -/
theorem NewtonGraded.proj_basis (a : ℝ) (m : newtonConeMonoid φ) :
    GradedAlgebra.proj (newtonGradedPiece φ) a (basis φ m) =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a then basis φ m else 0 := by
  split_ifs with h
  · exact TauCeti.GradedAlgebra.proj_of_mem_same (h ▸ basis_mem_newtonGradedPiece m)
  · exact TauCeti.GradedAlgebra.proj_of_mem_ne (basis_mem_newtonGradedPiece m) h

/-- The coordinates of the degree-`a` component of an element of `gr`: it keeps the coordinates
on the basis vectors `x^m` of Newton height `h(m) = a` and drops the others. -/
theorem NewtonGraded.basis_repr_proj (a : ℝ) (x : NewtonGraded φ) (m : newtonConeMonoid φ) :
    (basis φ).repr (GradedAlgebra.proj (newtonGradedPiece φ) a x) m =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a then (basis φ).repr x m
      else 0 := by
  classical
  -- both sides are linear in `x`, so it suffices to compare them on the basis vectors
  have hx : x ∈ Submodule.span R (Set.range (basis φ)) := (basis φ).span_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m', rfl⟩ := hy
    rw [proj_basis]
    by_cases hmm : m' = m
    · subst hmm
      split_ifs <;> simp
    · split_ifs <;> simp [hmm]
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [map_add, add_apply, hy, hz]
    split_ifs <;> simp
  | smul r y _ hy =>
    simp only [map_smul, smul_apply, hy]
    split_ifs <;> simp

/-- `TauCeti.LaurentRing.NewtonGraded.proj_basis` in simp-normal form: the degree-`a` component of
a basis vector `x^m`, written through `DirectSum.decompose`, is `x^m` if `h(m) = a` and `0`
otherwise. -/
@[simp]
theorem NewtonGraded.coe_decompose_basis (a : ℝ) (m : newtonConeMonoid φ) :
    (DirectSum.decompose (newtonGradedPiece φ) (basis φ m) a : NewtonGraded φ) =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a then basis φ m else 0 :=
  proj_basis a m

/-- `TauCeti.LaurentRing.NewtonGraded.basis_repr_proj` in simp-normal form: the coordinates of the
degree-`a` component, written through `DirectSum.decompose`, are those of `x` on the basis vectors
of Newton height `a` and `0` on the others. -/
@[simp]
theorem NewtonGraded.basis_repr_coe_decompose (a : ℝ) (x : NewtonGraded φ)
    (m : newtonConeMonoid φ) :
    (basis φ).repr (DirectSum.decompose (newtonGradedPiece φ) x a : NewtonGraded φ) m =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a then (basis φ).repr x m
      else 0 :=
  basis_repr_proj a x m

variable (φ) in
/-- The symbol map identifies `F_a / F_{<a}` with the degree-`a` part of the associated graded
ring, the span of the basis vectors of Newton height `a`. -/
noncomputable def newtonGradedPieceEquiv (a : ℝ) :
    (newtonFiltration φ a ⧸ (newtonFiltrationLT φ a).comap (newtonFiltration φ a).subtype) ≃ₗ[R]
      newtonGradedPiece φ a :=
  (Submodule.quotEquivOfEq _ _ (ker_newtonSymbol a).symm).trans
    ((newtonSymbol φ a).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_newtonSymbol a)))

@[simp]
theorem coe_newtonGradedPieceEquiv_mk {a : ℝ} (f : newtonFiltration φ a) :
    (newtonGradedPieceEquiv φ a (Submodule.Quotient.mk f) : NewtonGraded φ) =
      newtonSymbol φ a f := by
  simp only [newtonGradedPieceEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearEquiv.coe_ofEq_apply, LinearMap.quotKerEquivRange_apply_mk]

/-! ### Coefficients in the associated graded ring -/

namespace NewtonGraded

variable (φ) in
/-- The coefficient map from the Laurent ring to `gr`: the monomial `x^m` goes to the basis vector
`x^m` if `m` lies in the Newton cone, and to `0` otherwise. On `F_b` its degree-`b` component is
the symbol (`TauCeti.LaurentRing.NewtonGraded.newtonSymbol_eq_proj_toGr`). -/
noncomputable def toGr : LaurentRing R K →ₗ[R] NewtonGraded φ :=
  (basis φ).repr.symm.toLinearMap ∘ₗ
    Finsupp.lcomapDomain (Subtype.val : newtonConeMonoid φ → K →₀ ℤ) Subtype.val_injective ∘ₗ
    (coeffLinearEquiv R).toLinearMap

variable (φ) in
/-- The lift from `gr` to the Laurent ring sending the basis vector `x^m` to the monomial `x^m`, a
right inverse of `TauCeti.LaurentRing.NewtonGraded.toGr`. Its values lie in the cone algebra, where
it is also a left inverse (`TauCeti.LaurentRing.NewtonGraded.ofGr_toGr`). -/
noncomputable def ofGr : NewtonGraded φ →ₗ[R] LaurentRing R K :=
  (coeffLinearEquiv R).symm.toLinearMap ∘ₗ Finsupp.lmapDomain R R Subtype.val ∘ₗ
    (basis φ).repr.toLinearMap

@[simp]
theorem basis_repr_toGr (f : LaurentRing R K) (m : newtonConeMonoid φ) :
    (basis φ).repr (toGr φ f) m = f.coeff m := by
  simp [toGr]

@[simp]
theorem coeff_ofGr (x : NewtonGraded φ) (m : newtonConeMonoid φ) :
    (ofGr φ x).coeff m = (basis φ).repr x m := by
  simp [ofGr, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

/-- The lift of an element of `gr` has no monomials outside the Newton cone. -/
theorem coeff_ofGr_of_notMem (x : NewtonGraded φ) {m : K →₀ ℤ}
    (hm : m ∉ newtonConeMonoid φ) : (ofGr φ x).coeff m = 0 := by
  simp only [ofGr, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    coeffLinearEquiv_symm_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨m', rfl⟩; exact hm m'.property)

@[simp]
theorem toGr_ofGr (x : NewtonGraded φ) : toGr φ (ofGr φ x) = x :=
  (basis φ).repr.injective <| Finsupp.ext fun m ↦ by rw [basis_repr_toGr, coeff_ofGr]

/-- The lift of the basis vector `x^m` of `gr` is the monomial `x^m`. -/
@[simp]
theorem ofGr_basis (m : newtonConeMonoid φ) : ofGr φ (basis φ m) = single (m : K →₀ ℤ) 1 := by
  simp [ofGr]

/-- The coefficient map sends a monomial `r x^m` with `m` in the Newton cone to `r` times the basis
vector `x^m`. -/
theorem toGr_single_of_mem {m : K →₀ ℤ} (hm : m ∈ newtonConeMonoid φ) (r : R) :
    toGr φ (single m r) = r • basis φ ⟨m, hm⟩ := by
  rw [← toGr_ofGr (r • basis φ ⟨m, hm⟩), map_smul, ofGr_basis, smul_single, smul_eq_mul, mul_one]

/-- The coefficient map kills the monomials outside the Newton cone. -/
theorem toGr_single_of_notMem {m : K →₀ ℤ} (hm : m ∉ newtonConeMonoid φ) (r : R) :
    toGr φ (single m r) = 0 :=
  (basis φ).repr.injective <| Finsupp.ext fun m' ↦ by
    have hne : m ≠ m' := fun h ↦ hm (h ▸ m'.property)
    simp [coeff_single, hne]

theorem ofGr_injective : Function.Injective (ofGr φ) :=
  Function.LeftInverse.injective toGr_ofGr

/-- A homogeneous element of degree `b` of `gr` lifts into `F_b`. -/
theorem ofGr_mem_newtonFiltration {x : NewtonGraded φ} {b : ℝ}
    (hx : x ∈ newtonGradedPiece φ b) : ofGr φ x ∈ newtonFiltration φ b := by
  refine mem_newtonFiltration_iff.2 fun m hm ↦ ?_
  by_cases hmc : m ∈ newtonConeMonoid φ
  · refine ⟨mem_newtonConeMonoid.1 hmc, (mem_newtonGradedPiece_iff.1 hx ⟨m, hmc⟩ ?_).le⟩
    rw [← coeff_ofGr]
    exact Finsupp.mem_support_iff.1 hm
  · exact absurd (coeff_ofGr_of_notMem x hmc) (Finsupp.mem_support_iff.1 hm)

/-- The lift of an element of `gr` lies in the cone algebra `⋃_a F_a`. -/
theorem ofGr_mem_iSup_newtonFiltration (x : NewtonGraded φ) :
    ofGr φ x ∈ ⨆ a, newtonFiltration φ a := by
  rw [iSup_newtonFiltration, mem_supported]
  refine fun m hm ↦ mem_newtonConeMonoid.1 ?_
  by_contra hmc
  exact Finsupp.mem_support_iff.1 hm (coeff_ofGr_of_notMem x hmc)

/-- On the cone algebra `⋃_a F_a`, the lift `ofGr` is also a left inverse of the coefficient map
`toGr`. With `TauCeti.LaurentRing.NewtonGraded.toGr_ofGr`, the two maps are mutually inverse between
`gr` and the cone algebra. -/
theorem ofGr_toGr {f : LaurentRing R K} (hf : f ∈ ⨆ a, newtonFiltration φ a) :
    ofGr φ (toGr φ f) = f := by
  rw [iSup_newtonFiltration, mem_supported] at hf
  ext m
  by_cases hm : m ∈ newtonConeMonoid φ
  · rw [coeff_ofGr _ ⟨m, hm⟩, basis_repr_toGr]
  · rw [coeff_ofGr_of_notMem _ hm]
    by_contra h
    exact hm (mem_newtonConeMonoid.2 (hf (Finsupp.mem_support_iff.2 (Ne.symm h))))

/-- The symbol of `f ∈ F_b` is the degree-`b` component of its coefficients. -/
theorem newtonSymbol_eq_proj_toGr {b : ℝ} (f : newtonFiltration φ b) :
    newtonSymbol φ b f = GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ f) :=
  (basis φ).repr.injective <| Finsupp.ext fun m ↦ by
    rw [basis_repr_newtonSymbol, basis_repr_proj, basis_repr_toGr]

/-- An element of `F_b` lies in `F_{<b}` exactly when the degree-`b` component of its
coefficients vanishes. -/
theorem mem_newtonFiltrationLT_iff_proj_toGr_eq_zero {b : ℝ} {f : LaurentRing R K}
    (hf : f ∈ newtonFiltration φ b) :
    f ∈ newtonFiltrationLT φ b ↔ GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ f) = 0 := by
  rw [← newtonSymbol_eq_proj_toGr ⟨f, hf⟩, ← LinearMap.mem_ker, ker_newtonSymbol,
    Submodule.mem_comap, Submodule.subtype_apply]

end NewtonGraded

/-! ### The cross-polytope: `φ = ∑ᵢ (x_i + x_i⁻¹)` -/

section CrossPolytope

variable [Nontrivial R] [Fintype K]

/-- In the Newton graded ring of `∑ᵢ (x_i + x_i⁻¹)`, `x_i · x_i⁻¹ = 0`: both factors have Newton
height `1`, while their product in the Laurent ring is `1`, of height `0`. In particular the graded
ring is not a domain. -/
theorem NewtonGraded.basis_single_mul_basis_neg_single_sum_X_add_inv (i : K) :
    basis (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)))
        ⟨Finsupp.single i 1, by
          rw [mem_newtonConeMonoid, hull_newtonPolytope_sum_X_add_inv]
          exact ConvexCone.mem_top⟩ *
      basis (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)))
        ⟨-Finsupp.single i 1, by
          rw [mem_newtonConeMonoid, hull_newtonPolytope_sum_X_add_inv]
          exact ConvexCone.mem_top⟩ = 0 := by
  classical
  have h1 : ∑ j, |((Finsupp.single i (1 : ℤ) j : ℤ) : ℝ)| = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (by simp)]
    simp
  rw [basis_mul, ite_eq_right]
  simp only [AddMemClass.mk_add_mk, add_neg_cancel, gauge_newtonPolytope_sum_X_add_inv,
    FunLike.coe_neg, Pi.neg_apply, Int.cast_neg, abs_neg, h1]
  norm_num

end CrossPolytope

end TauCeti.LaurentRing
