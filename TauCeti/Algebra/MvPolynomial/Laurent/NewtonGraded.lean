/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.TwistedDeRham
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.MonoidAlgebra.Ideal

/-!
# The associated graded ring of the Newton filtration

Let `φ` be a Laurent polynomial in the variables `K`, with Newton polytope `Δ = Δ(φ)`, cone
`C_Δ` and Newton height `h = gauge Δ`. The lattice points of the cone form a submonoid
`C_Δ ∩ ℤ^(K)` of the exponent lattice (`TauCeti.LaurentRing.newtonConeMonoid`), and the Newton
filtration `F_a` (`TauCeti.LaurentRing.newtonFiltration`) is a multiplicative filtration of its
monoid algebra, the cone algebra. This file constructs the associated graded ring
`gr = ⨁_a F_a / F_{<a}` (`TauCeti.LaurentRing.NewtonGraded`), the ring on which Kouchnirenko's
theorem says that the leading forms of the Euler derivatives `θ_1 φ, …, θ_n φ` form a regular
sequence.

The construction is the Rees construction for a filtration indexed by `ℝ`. The pairs `(m, s)` with
`m ∈ C_Δ` and `h(m) ≤ s` form a submonoid of `ℤ^(K) × ℝ`
(`TauCeti.LaurentRing.newtonReesMonoid`), because `h` is subadditive on the cone; its monoid
algebra is the Rees algebra `⨁_s F_s t^s`. The pairs with `h(m) < s` form a monoid ideal in it,
spanning the ideal `⨁_s F_{<s} t^s`, and `gr` is the quotient. The classes of `x^m t^{h(m)}`,
for `m ∈ C_Δ`, form an `R`-basis of `gr` (`TauCeti.LaurentRing.NewtonGraded.basis`), the basis
vector `x^m` being homogeneous of degree `h(m)`. Multiplication is the one Kouchnirenko describes:
`x^m · x^{m'}` is `x^{m+m'}` when `h(m + m') = h(m) + h(m')` (geometrically, when `m` and `m'` lie
in the cone over a common face of `Δ` not containing the origin), and `0` otherwise
(`TauCeti.LaurentRing.NewtonGraded.basis_mul`).

The *symbol* map `σ_a : F_a → gr` (`TauCeti.LaurentRing.newtonSymbol`) keeps the monomials of
height exactly `a`. Its kernel is `F_{<a}` (`TauCeti.LaurentRing.ker_newtonSymbol`) and its image
is the span of the basis vectors of degree `a` (`TauCeti.LaurentRing.range_newtonSymbol`), so it
identifies `F_a / F_{<a}` with the degree-`a` part of `gr`
(`TauCeti.LaurentRing.newtonGradedPieceEquiv`), and symbols multiply:
`σ_a(f) σ_b(g) = σ_{a+b}(f g)` (`TauCeti.LaurentRing.newtonSymbol_mul`). The leading form of
`θ_i φ` is its symbol in degree `1`; its coordinate on `x^m` is `m_i a_m` when `h(m) = 1` and
`0` otherwise (`TauCeti.LaurentRing.NewtonGraded.basis_repr_newtonSymbol_eulerDerivation`).

The graded ring is not the cone algebra: for `φ = ∑ᵢ (x_i + x_i⁻¹)` the cone is the whole space
and the height is the ℓ¹ norm, so `x_i · x_i⁻¹ = 0` in `gr`, the product `1` having height `0 < 2`
(`TauCeti.LaurentRing.NewtonGraded.basis_single_mul_basis_neg_single_sum_X_add_inv`).

## Main definitions

* `TauCeti.LaurentRing.newtonConeMonoid φ`: the lattice points `C_Δ ∩ ℤ^(K)` of the Newton cone.
* `TauCeti.LaurentRing.newtonReesMonoid φ`: the pairs `(m, s)` with `m ∈ C_Δ` and `h(m) ≤ s`, the
  exponents of the Rees algebra of the Newton filtration.
* `TauCeti.LaurentRing.NewtonGraded φ`: the associated graded ring of the Newton filtration of
  the cone algebra.
* `TauCeti.LaurentRing.NewtonGraded.basis φ`: its monomial basis, indexed by `C_Δ ∩ ℤ^(K)`.
* `TauCeti.LaurentRing.newtonSymbol φ a`: the symbol map `F_a → gr`.
* `TauCeti.LaurentRing.newtonGradedPieceEquiv φ a`: `F_a / F_{<a}` is the degree-`a` part of
  `gr`.

## Main results

* `TauCeti.LaurentRing.NewtonGraded.basis_mul` and `TauCeti.LaurentRing.NewtonGraded.basis_zero`:
  the multiplication table of the monomial basis, with unit `x^0`.
* `TauCeti.LaurentRing.NewtonGraded.basis_repr_newtonSymbol`: the coordinates of a symbol.
* `TauCeti.LaurentRing.newtonSymbol_mul`: symbols are multiplicative.
* `TauCeti.LaurentRing.ker_newtonSymbol` and `TauCeti.LaurentRing.range_newtonSymbol`: the kernel
  of `σ_a` is `F_{<a}`, and its image is spanned by the basis vectors of degree `a`.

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

/-! ### The cone monoid and the Rees monoid -/

section Monoids

variable [Semiring R] (φ : LaurentRing R K)

/-- The lattice points `C_Δ ∩ ℤ^(K)` of the cone over the Newton polytope `Δ(φ)`: the exponents
`m` whose lattice point lies in `ConvexCone.hull ℝ (newtonPolytope φ)`. They form a submonoid of
the exponent lattice, whose monoid algebra is the cone algebra. -/
def newtonConeMonoid : AddSubmonoid (K →₀ ℤ) where
  carrier := {m | latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ)}
  add_mem' {m m'} hm hm' := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (ConvexCone.hull ℝ (newtonPolytope φ)).add_mem hm hm'
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact ConvexCone.subset_hull (zero_mem_newtonPolytope φ)

variable {φ} in
@[simp]
theorem mem_newtonConeMonoid {m : K →₀ ℤ} :
    m ∈ newtonConeMonoid φ ↔ latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) :=
  Iff.rfl

/-- The **Newton–Rees monoid**: the pairs `(m, s) ∈ ℤ^(K) × ℝ` with `m` in the Newton cone and
Newton height `h(m) ≤ s`. Its monoid algebra is the Rees algebra `⨁_s F_s t^s` of the Newton
filtration, the pair `(m, s)` standing for `x^m t^s`. It is closed under addition because the
Newton height is subadditive on the cone. -/
def newtonReesMonoid : AddSubmonoid ((K →₀ ℤ) × ℝ) where
  carrier := {p | p.1 ∈ newtonConeMonoid φ ∧ gauge (newtonPolytope φ) (latticePoint p.1) ≤ p.2}
  add_mem' {p q} hp hq := by
    refine ⟨add_mem hp.1 hq.1, ?_⟩
    rw [Prod.fst_add, Prod.snd_add, map_add]
    exact (gauge_add_le_of_mem_hull (convex_newtonPolytope φ) hp.1 hq.1).trans
      (add_le_add hp.2 hq.2)
  zero_mem' := ⟨zero_mem _, by simp⟩

variable {φ} in
@[simp]
theorem mem_newtonReesMonoid {p : (K →₀ ℤ) × ℝ} :
    p ∈ newtonReesMonoid φ ↔
      p.1 ∈ newtonConeMonoid φ ∧ gauge (newtonPolytope φ) (latticePoint p.1) ≤ p.2 :=
  Iff.rfl

end Monoids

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
  exact (gauge_add_le_of_mem_hull (convex_newtonPolytope φ) hd.1 p.property.1).trans_lt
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
  ⟨(m, gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ))), m.property, le_rfl⟩

/-- The exponents of the Rees monoid off the ideal of positive excess are the `(m, h(m))`. -/
private noncomputable def complStrictEquiv : ↥(strict φ)ᶜ ≃ newtonConeMonoid φ where
  toFun p := ⟨p.val.val.1, p.val.property.1⟩
  invFun m := ⟨diag m, by simp [strict, diag]⟩
  left_inv p := Subtype.ext <| Subtype.ext <| Prod.ext rfl
    (le_antisymm p.val.property.2 (not_lt.1 p.property))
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
      r • basis φ ⟨p.val.1, p.property.1⟩ else 0 := by
  split_ifs with h
  · have hp : p = diag ⟨p.val.1, p.property.1⟩ := Subtype.ext (Prod.ext rfl h.symm)
    rw [basis_eq_mk, ← map_smul, smul_single, smul_eq_mul, mul_one, ← hp]
  · exact mk_single_of_lt p (lt_of_le_of_ne p.property.2 h) r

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

end NewtonGraded

/-! ### The symbol map -/

open NewtonGraded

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
    newtonSymbol φ a f = symbolAux φ a f :=
  rfl

open scoped Classical in
private theorem symbolAux_single (a : ℝ) (m : K →₀ ℤ) (r : R) :
    symbolAux φ a (single m r) = if h : m ∈ newtonConeMonoid φ ∧
      gauge (newtonPolytope φ) (latticePoint m) = a then r • basis φ ⟨m, h.1⟩ else 0 := by
  rw [symbolAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply,
    coeff_single, Finsupp.linearCombination_single]
  split_ifs <;> simp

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
        (f : LaurentRing R K).coeff m else 0 :=
  basis_repr_symbolAux a _ m

/-- The symbol of a monomial `r x^m` of `F_a` is `r x^m` if `h(m) = a`, and `0` if
`h(m) < a`. -/
theorem newtonSymbol_single {a : ℝ} {m : K →₀ ℤ} (hm : m ∈ newtonConeMonoid φ)
    (ha : gauge (newtonPolytope φ) (latticePoint m) ≤ a) (r : R) :
    newtonSymbol φ a ⟨single m r, single_mem_newtonFiltration r (mem_newtonConeMonoid.1 hm) ha⟩ =
      if gauge (newtonPolytope φ) (latticePoint m) = a then r • basis φ ⟨m, hm⟩ else 0 := by
  rw [newtonSymbol_apply, symbolAux_single]
  by_cases ha' : gauge (newtonPolytope φ) (latticePoint m) = a
  · rw [dite_eq_left ⟨hm, ha'⟩, ite_eq_left ha']
  · rw [dite_eq_right fun h ↦ ha' h.2, ite_eq_right ha']

/-- The symbols of two monomials multiply as the monomials do. -/
private theorem symbolAux_single_mul_single {a b : ℝ} {m m' : K →₀ ℤ}
    (hm : m ∈ newtonConeMonoid φ) (ha : gauge (newtonPolytope φ) (latticePoint m) ≤ a)
    (hm' : m' ∈ newtonConeMonoid φ) (hb : gauge (newtonPolytope φ) (latticePoint m') ≤ b) :
    symbolAux φ (a + b) (single m 1 * single m' 1) =
      symbolAux φ a (single m 1) * symbolAux φ b (single m' 1) := by
  have hle := gauge_add_le_of_mem_hull (convex_newtonPolytope φ) (mem_newtonConeMonoid.1 hm)
    (mem_newtonConeMonoid.1 hm')
  rw [← map_add] at hle
  rw [single_mul_single, mul_one, symbolAux_single, symbolAux_single, symbolAux_single]
  by_cases hab : gauge (newtonPolytope φ) (latticePoint m) = a ∧
      gauge (newtonPolytope φ) (latticePoint m') = b
  · -- both monomials have the exact degree, so their symbols multiply as basis vectors
    obtain ⟨rfl, rfl⟩ := hab
    rw [dite_eq_left (c := m ∈ newtonConeMonoid φ ∧ _) ⟨hm, rfl⟩,
      dite_eq_left (c := m' ∈ newtonConeMonoid φ ∧ _) ⟨hm', rfl⟩, one_smul, one_smul, basis_mul,
      AddMemClass.mk_add_mk]
    simp only [one_smul]
    by_cases he : gauge (newtonPolytope φ) (latticePoint (m + m')) =
        gauge (newtonPolytope φ) (latticePoint m) + gauge (newtonPolytope φ) (latticePoint m')
    · rw [dite_eq_left ⟨add_mem hm hm', he⟩, ite_eq_left he]
    · rw [dite_eq_right fun h ↦ he h.2, ite_eq_right he]
  · -- one symbol vanishes, and the product has height less than `a + b`
    rcases not_and_or.1 hab with h | h
    · rw [dite_eq_right (c := m ∈ newtonConeMonoid φ ∧ _) fun h' ↦ h h'.2, zero_mul,
        dite_eq_right fun h' ↦ (hle.trans_lt
          (add_lt_add_of_lt_of_le (lt_of_le_of_ne ha h) hb)).ne h'.2]
    · rw [dite_eq_right (c := m' ∈ newtonConeMonoid φ ∧ _) fun h' ↦ h h'.2, mul_zero,
        dite_eq_right fun h' ↦ (hle.trans_lt
          (add_lt_add_of_le_of_lt ha (lt_of_le_of_ne hb h))).ne h'.2]

/-- **Symbols are multiplicative**: for `f ∈ F_a` and `g ∈ F_b`,
`σ_{a+b}(f g) = σ_a(f) σ_b(g)`. This is what makes `gr` the associated graded ring of the Newton
filtration. -/
theorem newtonSymbol_mul {a b : ℝ} (f : newtonFiltration φ a) (g : newtonFiltration φ b) :
    newtonSymbol φ (a + b) ⟨f * g, mul_mem_newtonFiltration f.property g.property⟩ =
      newtonSymbol φ a f * newtonSymbol φ b g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  simp only [newtonSymbol_apply]
  rw [newtonFiltration_def, supported_eq_span_single] at hf hg
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f f' _ _ hf hf' => rw [add_mul, map_add, map_add, hf, hf', add_mul]
  | smul r f _ hf => rw [smul_mul_assoc, map_smul, map_smul, hf, smul_mul_assoc]
  | mem f hf =>
    obtain ⟨m, ⟨hm, ha⟩, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | zero => simp
    | add g g' _ _ hg hg' => rw [mul_add, map_add, map_add, hg, hg', mul_add]
    | smul r g _ hg => rw [mul_smul_comm, map_smul, map_smul, hg, mul_smul_comm]
    | mem g hg =>
      obtain ⟨m', ⟨hm', hb⟩, rfl⟩ := hg
      exact symbolAux_single_mul_single hm ha hm' hb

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
  · have := DFunLike.congr_fun h ⟨m, (hf m hm).1⟩
    rw [basis_repr_newtonSymbol, ite_eq_left hma, zero_apply] at this
    exact Finsupp.mem_support_iff.1 hm this
  · rw [basis_repr_newtonSymbol, zero_apply]
    split_ifs with hma
    · by_contra hne
      exact (h m (Finsupp.mem_support_iff.2 hne)).2.ne hma
    · rfl

/-- The image of the symbol map `σ_a : F_a → gr` is the degree-`a` part of `gr`: the span of the
basis vectors `x^m` with `h(m) = a`. -/
theorem range_newtonSymbol (a : ℝ) :
    LinearMap.range (newtonSymbol φ a) = Submodule.span R
      (basis φ '' {m | gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨f, rfl⟩
    rw [Module.Basis.mem_span_image]
    intro m hm
    rw [Finset.mem_coe, Finsupp.mem_support_iff, basis_repr_newtonSymbol] at hm
    by_contra h
    exact hm (ite_eq_right h)
  · rintro _ ⟨m, hm, rfl⟩
    have hm : gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a := hm
    refine ⟨⟨single m 1, single_mem_newtonFiltration 1 (mem_newtonConeMonoid.1 m.property)
      (le_of_eq hm)⟩, ?_⟩
    rw [newtonSymbol_single m.property (le_of_eq hm), ite_eq_left hm, one_smul]

variable (φ) in
/-- The symbol map identifies `F_a / F_{<a}` with the degree-`a` part of the associated graded
ring, the span of the basis vectors of Newton height `a`. -/
noncomputable def newtonGradedPieceEquiv (a : ℝ) :
    (newtonFiltration φ a ⧸ (newtonFiltrationLT φ a).comap (newtonFiltration φ a).subtype) ≃ₗ[R]
      Submodule.span R
        (basis φ '' {m | gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a}) :=
  (Submodule.quotEquivOfEq _ _ (ker_newtonSymbol a).symm).trans
    ((newtonSymbol φ a).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_newtonSymbol a)))

@[simp]
theorem coe_newtonGradedPieceEquiv_mk {a : ℝ} (f : newtonFiltration φ a) :
    (newtonGradedPieceEquiv φ a (Submodule.Quotient.mk f) : NewtonGraded φ) =
      newtonSymbol φ a f :=
  (rfl)

/-- The **leading form of the Euler derivative** `θ_i φ`, its symbol in degree `1`: its coordinate
on `x^m` is `m_i a_m` when `h(m) = 1`, and `0` otherwise. On a face `σ` of `Δ(φ)` not containing
the origin these are the coefficients of the face derivative `θ_i φ_σ`. -/
theorem NewtonGraded.basis_repr_newtonSymbol_eulerDerivation (i : K) (m : newtonConeMonoid φ) :
    (basis φ).repr (newtonSymbol φ 1
      ⟨eulerDerivation i φ, eulerDerivation_self_mem_newtonFiltration_one φ i⟩) m =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = 1 then
        ((m : K →₀ ℤ) i : R) * φ.coeff m else 0 := by
  rw [basis_repr_newtonSymbol, coeff_eulerDerivation]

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
