/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.Octonion.Basic
import TauCeti.Algebra.Algebra.NonUnitalSubalgebra
import TauCeti.LinearAlgebra.Matrix.CrossProduct
import Mathlib.Tactic.LinearCombination

/-!
# The automorphism group of the split octonions

An **automorphism** of the split octonions `𝕆 = TauCeti.Octonion R` over a commutative ring `R` is
an `R`-linear equivalence `g : 𝕆 ≃ₗ[R] 𝕆` with `g (x * y) = g x * g y`. These form a subgroup
`TauCeti.Octonion.automorphismGroup R` of the linear automorphisms of `𝕆`: this is the group of
`R`-points of the split group `G₂ = Aut(𝕆)`, and its standard seven-dimensional representation is
the action on the imaginary octonions. Since the Zorn model is defined over every commutative
ring, `automorphismGroup A` makes sense for every commutative `R`-algebra `A`, nonreduced ones
included; its comparison with the automorphisms of the base change `𝕆 ⊗[R] A` is not made here.

The file proves the structural facts that make this group the automorphism group of a composition
algebra, over every commutative ring and without any hypothesis on `2` or `3`:

* an automorphism fixes `1` (the unit law follows from multiplicativity and bijectivity);
* it preserves the trace and the norm, commutes with conjugation, and maps the imaginary
  octonions onto themselves;
* it is determined by its values on a set generating `𝕆` as a non-unital algebra, for instance on
  the three upper Zorn vectors.

The long-root `SL₃` sits inside `G₂`: a matrix `M ∈ SL₃(R)` acts on Zorn vector matrices by
`⟨a, b, v, w⟩ ↦ ⟨a, b, M v, (M⁻¹)ᵀ w⟩`, and the Cauchy--Binet identity
`Matrix.mulVec_cross_mulVec` for the cross product shows that this is an automorphism. This gives
an injective homomorphism `TauCeti.Octonion.automorphismGroup.specialLinear` from `SL₃(R)` into
the automorphism group, whose image fixes the split diagonal subalgebra `R × R` pointwise. Its
infinitesimal form is the homomorphism `TauCeti.Octonion.slDerivation : 𝔰𝔩₃ → Der 𝕆`.

## Main definitions

* `TauCeti.Octonion.automorphismGroup R`: the automorphisms of the split octonions, as a subgroup
  of `Octonion R ≃ₗ[R] Octonion R`.
* `TauCeti.Octonion.automorphismGroup.toNonUnitalAlgHom`: an automorphism as a non-unital algebra
  homomorphism.
* `TauCeti.Octonion.automorphismGroup.restrictImaginary`: the seven-dimensional representation
  `automorphismGroup R →* (imaginary R ≃ₗ[R] imaginary R)`.
* `TauCeti.Octonion.automorphismGroup.specialLinear`: the long-root embedding
  `SL₃(R) →* automorphismGroup R`.

## Main results

* `TauCeti.Octonion.automorphismGroup.map_one`: an automorphism fixes `1`.
* `TauCeti.Octonion.automorphismGroup.trace_map` and
  `TauCeti.Octonion.automorphismGroup.norm_map`: automorphisms preserve the trace and the norm.
* `TauCeti.Octonion.automorphismGroup.map_conj`: automorphisms commute with conjugation.
* `TauCeti.Octonion.automorphismGroup.map_imaginary`: automorphisms map the imaginary octonions
  onto themselves.
* `TauCeti.Octonion.automorphismGroup.coe_map_one` and its siblings: the same preservation laws for
  an element `g : automorphismGroup R`, as `simp` lemmas (and a `grind` rule for the trace).
* `TauCeti.Octonion.automorphismGroup.ext_of_adjoin_eq_top`: two automorphisms agreeing on a set
  that generates `𝕆` as a non-unital algebra are equal.
* `TauCeti.Octonion.adjoin_range_upper_eq_top`: the three upper Zorn vectors generate `𝕆`, so
  `TauCeti.Octonion.automorphismGroup.ext_upper`: an automorphism is determined by its values on
  them.
* `TauCeti.Octonion.automorphismGroup.specialLinear_apply`: the action of `SL₃` in coordinates.
* `TauCeti.Octonion.automorphismGroup.specialLinear_injective` and
  `TauCeti.Octonion.automorphismGroup.specialLinear_apply_diagonal`: the long-root embedding of
  `SL₃` is injective and fixes the split diagonal subalgebra pointwise.
* `TauCeti.Octonion.automorphismGroup.toLinearMap_ne_conj`: over a nontrivial ring, octonion
  conjugation fixes `1` and the norm but is not an automorphism.

## Implementation notes

Mathlib has no equivalence type for non-unital non-associative algebras (`AlgEquiv` asks for an
associative semiring), so the multiplicativity condition is unbundled, exactly as for
`TauCeti.derivationLieAlgebraCongr`: `automorphismGroup R` is a `Subgroup` of the group of linear
equivalences, and its group structure, inverses and lattice API come from Mathlib's `Subgroup`.

Preservation of the trace uses no dimension count and no division. By the rank-two equation
`TauCeti.Octonion.mul_self`, applying an automorphism `g` to `x * x` gives
`(trace (g x) - trace x) • x = (norm (g x) - norm x) • 1`. Comparing the two diagonal entries,
`δ x = trace (g x) - trace x` satisfies `δ x * (x.a - x.b) = 0` for every `x`; as `δ` is additive
and vanishes on the diagonal idempotent `⟨1, 0, 0, 0⟩`, replacing `x` by `x + ⟨1, 0, 0, 0⟩` gives
`δ x = 0`. The same equation then gives preservation of the norm.

## References

* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372v1 (2021), §§2.1–2.3 for `G₂ = Aut(𝕆)` and §2.5 for its long-root `SL₃`.
* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Chapter 2.
-/

public section

namespace TauCeti

namespace Octonion

open Matrix

variable {R : Type*} [CommRing R]

variable (R) in
/-- **The automorphism group of the split octonions**, the group `G₂(R) = Aut(𝕆)`: the
`R`-linear equivalences `g` of `Octonion R` with `g (x * y) = g x * g y` for all `x`, `y`. Such a
`g` also fixes `1` (`TauCeti.Octonion.automorphismGroup.map_one`), so this is the group of linear
equivalences preserving the unit and the product. -/
def automorphismGroup : Subgroup (Octonion R ≃ₗ[R] Octonion R) where
  carrier := {g | ∀ x y, g (x * y) = g x * g y}
  mul_mem' {g h} hg hh x y := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hh, hg]
  one_mem' x y := rfl
  inv_mem' {g} hg x y := by
    simpa using congrArg g.symm (hg (g.symm x) (g.symm y)).symm

@[simp]
theorem mem_automorphismGroup {g : Octonion R ≃ₗ[R] Octonion R} :
    g ∈ automorphismGroup R ↔ ∀ x y, g (x * y) = g x * g y :=
  Iff.rfl

namespace automorphismGroup

variable {g : Octonion R ≃ₗ[R] Octonion R}

/-- An automorphism of the octonions is multiplicative. -/
theorem map_mul (hg : g ∈ automorphismGroup R) (x y : Octonion R) : g (x * y) = g x * g y :=
  hg x y

/-- **An automorphism of the octonions fixes `1`**, as every multiplicative bijection of unital
magmas does. -/
theorem map_one (hg : g ∈ automorphismGroup R) : g 1 = 1 :=
  _root_.map_one (MulEquiv.mk' g.toEquiv hg)

/-- The rank-two equation `x * x = trace x • x - norm x • 1`, transported along an automorphism:
the discrepancy of the trace multiplies `x` into the discrepancy of the norm times `1`. -/
private theorem trace_sub_smul_eq_norm_sub_smul_one (hg : g ∈ automorphismGroup R)
    (x : Octonion R) :
    (trace (g x) - trace x) • x = (norm (g x) - norm x) • (1 : Octonion R) := by
  have h := hg x x
  rw [mul_self, mul_self, map_sub, map_smul, map_smul, map_one hg] at h
  apply g.injective
  rw [map_smul, map_smul, map_one hg, sub_smul, sub_smul, sub_eq_sub_iff_sub_eq_sub, ← h]

/-- The discrepancy of the trace annihilates the difference of the two diagonal entries. -/
private theorem trace_sub_mul_sub_eq_zero (hg : g ∈ automorphismGroup R) (x : Octonion R) :
    (trace (g x) - trace x) * (x.a - x.b) = 0 := by
  have h := trace_sub_smul_eq_norm_sub_smul_one hg x
  have ha := congrArg Octonion.a h
  have hb := congrArg Octonion.b h
  simp only [smul_a, smul_b, one_a, one_b, smul_eq_mul, mul_one] at ha hb
  rw [mul_sub, ha, hb, sub_self]

/-- **Automorphisms of the octonions preserve the trace.** Not a `simp` lemma, since
`TauCeti.Octonion.trace_apply` unfolds the trace into the two diagonal entries. -/
theorem trace_map (hg : g ∈ automorphismGroup R) (x : Octonion R) : trace (g x) = trace x := by
  -- The trace discrepancy `δ` is additive, kills the idempotent `e = ⟨1, 0, 0, 0⟩` (whose diagonal
  -- entries differ by `1`), and `δ y * (y.a - y.b) = 0` at both `y = x` and `y = x + e`.
  set e : Octonion R := ⟨1, 0, 0, 0⟩
  have he := trace_sub_mul_sub_eq_zero hg e
  have hx := trace_sub_mul_sub_eq_zero hg x
  have hxe := trace_sub_mul_sub_eq_zero hg (x + e)
  simp only [e, map_add, add_a, add_b, sub_zero, mul_one, add_zero] at he hxe
  rw [← sub_eq_zero]
  linear_combination hxe - hx - (x.a - x.b + 1) * he

/-- **Automorphisms of the octonions preserve the norm.** -/
theorem norm_map (hg : g ∈ automorphismGroup R) (x : Octonion R) : norm (g x) = norm x := by
  have h := congrArg Octonion.a (trace_sub_smul_eq_norm_sub_smul_one hg x)
  simp only [trace_map hg, sub_self, zero_smul, zero_a, smul_a, one_a, smul_eq_mul, mul_one] at h
  exact sub_eq_zero.mp h.symm

/-- **Automorphisms of the octonions commute with conjugation**, since
`conj x = trace x • 1 - x`. -/
theorem map_conj (hg : g ∈ automorphismGroup R) (x : Octonion R) : g (conj x) = conj (g x) := by
  rw [conj_eq_trace_smul_one_sub, conj_eq_trace_smul_one_sub, map_sub, map_smul, map_one hg,
    trace_map hg]

/-- An automorphism maps an octonion into the imaginary octonions exactly when that octonion is
imaginary. -/
theorem apply_mem_imaginary_iff (hg : g ∈ automorphismGroup R) {x : Octonion R} :
    g x ∈ imaginary R ↔ x ∈ imaginary R := by
  simp [trace_map hg]

/-- **Automorphisms of the octonions map the imaginary octonions onto themselves**; the
restriction is the seven-dimensional representation of `G₂`. -/
theorem map_imaginary (hg : g ∈ automorphismGroup R) :
    (imaginary R).map (g : Octonion R →ₗ[R] Octonion R) = imaginary R := by
  ext y
  rw [Submodule.mem_map_equiv, ← apply_mem_imaginary_iff hg, LinearEquiv.apply_symm_apply]

/-- An automorphism of the octonions, regarded as a non-unital algebra homomorphism, for instance
to map or pull back non-unital subalgebras. -/
def toNonUnitalAlgHom (hg : g ∈ automorphismGroup R) : Octonion R →ₙₐ[R] Octonion R :=
  { (g : Octonion R →ₗ[R] Octonion R) with map_zero' := map_zero g, map_mul' := hg }

@[simp]
theorem coe_toNonUnitalAlgHom (hg : g ∈ automorphismGroup R) : ⇑(toNonUnitalAlgHom hg) = g :=
  (rfl)

/-- **An automorphism of the octonions is determined by its values on generators**: two
automorphisms agreeing on a set `s` that generates `Octonion R` as a non-unital `R`-algebra are
equal, by `NonUnitalAlgHom.ext_of_adjoin_eq_top`. (For a linearly spanning set this is plain
linearity, `LinearMap.ext_on`.) -/
theorem ext_of_adjoin_eq_top {g h : Octonion R ≃ₗ[R] Octonion R} (hg : g ∈ automorphismGroup R)
    (hh : h ∈ automorphismGroup R) {s : Set (Octonion R)}
    (hs : NonUnitalAlgebra.adjoin R s = ⊤) (hgh : Set.EqOn g h s) : g = h :=
  LinearEquiv.ext fun x => DFunLike.congr_fun (NonUnitalAlgHom.ext_of_adjoin_eq_top hs
    (φ₁ := toNonUnitalAlgHom hg) (φ₂ := toNonUnitalAlgHom hh) hgh) x

/-! ### The preservation laws for bundled automorphisms

The lemmas above take the membership `hg : g ∈ automorphismGroup R` as a hypothesis, so they are
not `simp` lemmas; their forms for an element `g : automorphismGroup R` are. -/

@[simp]
theorem coe_map_mul (g : automorphismGroup R) (x y : Octonion R) :
    (g : Octonion R ≃ₗ[R] Octonion R) (x * y) =
      (g : Octonion R ≃ₗ[R] Octonion R) x * (g : Octonion R ≃ₗ[R] Octonion R) y :=
  map_mul g.property x y

@[simp]
theorem coe_map_one (g : automorphismGroup R) : (g : Octonion R ≃ₗ[R] Octonion R) 1 = 1 :=
  map_one g.property

/-- Not a `simp` lemma, since `TauCeti.Octonion.trace_apply` unfolds the trace into the two
diagonal entries; it is a `grind` rule instead. -/
@[grind =]
theorem coe_trace_map (g : automorphismGroup R) (x : Octonion R) :
    trace ((g : Octonion R ≃ₗ[R] Octonion R) x) = trace x :=
  trace_map g.property x

@[simp]
theorem coe_norm_map (g : automorphismGroup R) (x : Octonion R) :
    norm ((g : Octonion R ≃ₗ[R] Octonion R) x) = norm x :=
  norm_map g.property x

@[simp]
theorem coe_map_conj (g : automorphismGroup R) (x : Octonion R) :
    (g : Octonion R ≃ₗ[R] Octonion R) (conj x) = conj ((g : Octonion R ≃ₗ[R] Octonion R) x) :=
  map_conj g.property x

/-- A `simp` lemma of high priority, so that it applies before `TauCeti.Octonion.mem_imaginary`
takes the membership apart. -/
@[simp high]
theorem coe_apply_mem_imaginary_iff (g : automorphismGroup R) {x : Octonion R} :
    (g : Octonion R ≃ₗ[R] Octonion R) x ∈ imaginary R ↔ x ∈ imaginary R :=
  apply_mem_imaginary_iff g.property

@[simp]
theorem coe_map_imaginary (g : automorphismGroup R) :
    (imaginary R).map ((g : Octonion R ≃ₗ[R] Octonion R) : Octonion R →ₗ[R] Octonion R) =
      imaginary R :=
  map_imaginary g.property

/-! ### The seven-dimensional representation -/

/-- **The seven-dimensional representation of `G₂`**: an automorphism of the octonions restricts
to a linear automorphism of the imaginary octonions, by
`TauCeti.Octonion.automorphismGroup.map_imaginary`. -/
def restrictImaginary : automorphismGroup R →* (imaginary R ≃ₗ[R] imaginary R) where
  toFun g := (g : Octonion R ≃ₗ[R] Octonion R).ofSubmodules _ _ (map_imaginary g.property)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_restrictImaginary_apply (g : automorphismGroup R) (x : imaginary R) :
    (restrictImaginary g x : Octonion R) = (g : Octonion R ≃ₗ[R] Octonion R) x :=
  (rfl)

end automorphismGroup

/-! ### The three upper Zorn vectors generate the octonions -/

/-- The product of two upper Zorn vectors is the lower Zorn vector of their cross product. -/
private theorem upper_mul_upper (u u' : Fin 3 → R) :
    (⟨0, 0, u, 0⟩ * ⟨0, 0, u', 0⟩ : Octonion R) = ⟨0, 0, 0, u ⨯₃ u'⟩ := by
  ext <;> simp

/-- The product of an upper and a lower Zorn vector with the same index is the diagonal idempotent
`⟨1, 0, 0, 0⟩`. -/
private theorem upper_mul_lower (i : Fin 3) :
    (⟨0, 0, Pi.single i 1, 0⟩ * ⟨0, 0, 0, Pi.single i 1⟩ : Octonion R) = ⟨1, 0, 0, 0⟩ := by
  ext <;> simp

/-- The product of a lower and an upper Zorn vector with the same index is the diagonal idempotent
`⟨0, 1, 0, 0⟩`. -/
private theorem lower_mul_upper (i : Fin 3) :
    (⟨0, 0, 0, Pi.single i 1⟩ * ⟨0, 0, Pi.single i 1, 0⟩ : Octonion R) = ⟨0, 1, 0, 0⟩ := by
  ext <;> simp

/-- Every lower Zorn basis vector is a product of two upper ones: `e_{i+1} ⨯₃ e_{i+2} = eᵢ`. -/
private theorem lower_single_eq (i : Fin 3) :
    (⟨0, 0, 0, Pi.single i 1⟩ : Octonion R) =
      ⟨0, 0, Pi.single (i + 1) 1, 0⟩ * ⟨0, 0, Pi.single (i + 2) 1, 0⟩ := by
  rw [upper_mul_upper]
  congr 1
  fin_cases i <;> ext j <;> fin_cases j <;> simp [cross_apply]

/-- **The three upper Zorn vectors generate the split octonions** as a non-unital algebra: their
pairwise products are the three lower Zorn vectors, and an upper vector times the lower vector with
the same index is a diagonal idempotent. -/
theorem adjoin_range_upper_eq_top :
    NonUnitalAlgebra.adjoin R
      (Set.range fun i : Fin 3 => (⟨0, 0, Pi.single i 1, 0⟩ : Octonion R)) = ⊤ := by
  set S := NonUnitalAlgebra.adjoin R
    (Set.range fun i : Fin 3 => (⟨0, 0, Pi.single i 1, 0⟩ : Octonion R))
  have hu (i : Fin 3) : (⟨0, 0, Pi.single i 1, 0⟩ : Octonion R) ∈ S :=
    NonUnitalAlgebra.subset_adjoin R ⟨i, rfl⟩
  have hw (i : Fin 3) : (⟨0, 0, 0, Pi.single i 1⟩ : Octonion R) ∈ S := by
    rw [lower_single_eq]
    exact mul_mem (hu _) (hu _)
  have ha : (⟨1, 0, 0, 0⟩ : Octonion R) ∈ S := upper_mul_lower (R := R) 0 ▸ mul_mem (hu 0) (hw 0)
  have hb : (⟨0, 1, 0, 0⟩ : Octonion R) ∈ S := lower_mul_upper (R := R) 0 ▸ mul_mem (hw 0) (hu 0)
  refine eq_top_iff.mpr fun x _ => ?_
  -- Expand `x` along the eight Zorn basis vectors.
  have hx : x = x.a • (⟨1, 0, 0, 0⟩ : Octonion R) + x.b • ⟨0, 1, 0, 0⟩ +
      ∑ i, x.v i • (⟨0, 0, Pi.single i 1, 0⟩ : Octonion R) +
      ∑ i, x.w i • (⟨0, 0, 0, Pi.single i 1⟩ : Octonion R) := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
    · fin_cases i <;> simp [Fin.sum_univ_three]
    · fin_cases i <;> simp [Fin.sum_univ_three]
  rw [hx]
  exact add_mem (add_mem (add_mem (SMulMemClass.smul_mem _ ha) (SMulMemClass.smul_mem _ hb))
    (sum_mem fun i _ => SMulMemClass.smul_mem _ (hu i)))
    (sum_mem fun i _ => SMulMemClass.smul_mem _ (hw i))

namespace automorphismGroup

/-- **An automorphism of the octonions is determined by the images of the three upper Zorn
vectors.** -/
theorem ext_upper {g h : Octonion R ≃ₗ[R] Octonion R} (hg : g ∈ automorphismGroup R)
    (hh : h ∈ automorphismGroup R)
    (hgh : ∀ i : Fin 3, g ⟨0, 0, Pi.single i 1, 0⟩ = h ⟨0, 0, Pi.single i 1, 0⟩) : g = h :=
  ext_of_adjoin_eq_top hg hh adjoin_range_upper_eq_top <| by
    rintro _ ⟨i, rfl⟩
    exact hgh i

/-! ### Conjugation is not an automorphism -/

/-- **Octonion conjugation is not an automorphism** over a nontrivial ring, although it is a linear
involution fixing `1` and the norm: it reverses products (`TauCeti.Octonion.conj_mul`), and the
diagonal idempotent `⟨1, 0, 0, 0⟩` fixes the upper vector `⟨0, 0, e₀, 0⟩` on the left while its
conjugate `⟨0, 1, 0, 0⟩` kills it. -/
theorem toLinearMap_ne_conj [Nontrivial R] (hg : g ∈ automorphismGroup R) :
    (g : Octonion R →ₗ[R] Octonion R) ≠ conj := by
  intro h
  have h₀ := congrArg (fun x : Octonion R => x.v 0)
    (hg (⟨1, 0, 0, 0⟩ : Octonion R) ⟨0, 0, Pi.single 0 1, 0⟩)
  simp only [← LinearEquiv.coe_coe, h] at h₀
  simp at h₀

/-! ### The long-root `SL₃` -/

/-- The action of a matrix `M ∈ SL₃(R)` on Zorn vector matrices,
`⟨a, b, v, w⟩ ↦ ⟨a, b, M v, (adj M)ᵀ w⟩`, as a linear map; the adjugate of `M` is its inverse. -/
private def specialLinearAux (M : SpecialLinearGroup (Fin 3) R) :
    Octonion R →ₗ[R] Octonion R where
  toFun x := ⟨x.a, x.b, (M : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v,
    (M : Matrix (Fin 3) (Fin 3) R).adjugateᵀ *ᵥ x.w⟩
  map_add' x y := by ext <;> simp [mulVec_add]
  map_smul' r x := by ext <;> simp [mulVec_smul]

private theorem specialLinearAux_mul (M N : SpecialLinearGroup (Fin 3) R) (x : Octonion R) :
    specialLinearAux M (specialLinearAux N x) = specialLinearAux (M * N) x := by
  ext <;> simp [specialLinearAux, mulVec_mulVec, ← transpose_mul, ← adjugate_mul_distrib]

private theorem specialLinearAux_one (x : Octonion R) : specialLinearAux 1 x = x := by
  ext <;> simp [specialLinearAux]

/-- The linear equivalence of `Octonion R` attached to `M ∈ SL₃(R)`, with inverse the action of
`M⁻¹`. -/
private def specialLinearEquiv (M : SpecialLinearGroup (Fin 3) R) :
    Octonion R ≃ₗ[R] Octonion R :=
  { specialLinearAux M with
    invFun := specialLinearAux M⁻¹
    left_inv x := by
      simp only [LinearMap.toFun_eq_coe, specialLinearAux_mul, inv_mul_cancel,
        specialLinearAux_one]
    right_inv x := by
      simp only [LinearMap.toFun_eq_coe, specialLinearAux_mul, mul_inv_cancel,
        specialLinearAux_one] }

private theorem specialLinearEquiv_apply (M : SpecialLinearGroup (Fin 3) R) (x : Octonion R) :
    specialLinearEquiv M x = ⟨x.a, x.b, (M : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v,
      (M : Matrix (Fin 3) (Fin 3) R).adjugateᵀ *ᵥ x.w⟩ := (rfl)

/-- The action of `M ∈ SL₃(R)` is multiplicative: the dot products are preserved because
`(adj M)ᵀ` is the inverse transpose of `M`, and the cross products are transported by the
Cauchy--Binet identity `Matrix.mulVec_cross_mulVec`, using `(adj (adj M)ᵀ)ᵀ = M` for
`det M = 1`. -/
private theorem specialLinearEquiv_mem (M : SpecialLinearGroup (Fin 3) R) :
    specialLinearEquiv M ∈ automorphismGroup R := by
  have hdot (v w : Fin 3 → R) :
      ((M : Matrix (Fin 3) (Fin 3) R) *ᵥ v) ⬝ᵥ ((M : Matrix (Fin 3) (Fin 3) R).adjugateᵀ *ᵥ w) =
        v ⬝ᵥ w := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, adjugate_mul, M.det_coe, one_smul,
      one_mulVec]
  have hdot' (v w : Fin 3 → R) :
      ((M : Matrix (Fin 3) (Fin 3) R).adjugateᵀ *ᵥ w) ⬝ᵥ ((M : Matrix (Fin 3) (Fin 3) R) *ᵥ v) =
        w ⬝ᵥ v := by
    rw [dotProduct_comm, hdot, dotProduct_comm]
  have hadj : (M : Matrix (Fin 3) (Fin 3) R).adjugateᵀ.adjugateᵀ = M := by
    rw [adjugate_transpose, transpose_transpose, adjugate_adjugate _ (by norm_num), M.det_coe,
      one_pow, one_smul]
  intro x y
  simp only [specialLinearEquiv_apply]
  ext
  · simp [hdot]
  · simp [hdot']
  · simp [mulVec_add, mulVec_sub, mulVec_smul, mulVec_cross_mulVec, hadj]
  · simp [mulVec_add, mulVec_smul, mulVec_cross_mulVec]

/-- **The long-root `SL₃` inside `G₂`**: a matrix `M ∈ SL₃(R)` acts on the split octonions by
`⟨a, b, v, w⟩ ↦ ⟨a, b, M v, (M⁻¹)ᵀ w⟩`, an automorphism by the Cauchy--Binet identity for the
cross product. This is an injective group homomorphism
(`TauCeti.Octonion.automorphismGroup.specialLinear_injective`) whose image fixes the split
diagonal subalgebra `{⟨a, b, 0, 0⟩}` pointwise. Its derivative is
`TauCeti.Octonion.slDerivation : 𝔰𝔩₃ → Der 𝕆`. -/
def specialLinear : SpecialLinearGroup (Fin 3) R →* automorphismGroup R where
  toFun M := ⟨specialLinearEquiv M, specialLinearEquiv_mem M⟩
  map_one' := Subtype.ext <| LinearEquiv.ext specialLinearAux_one
  map_mul' M N := Subtype.ext <| LinearEquiv.ext fun x => (specialLinearAux_mul M N x).symm

@[simp]
theorem specialLinear_apply_a (M : SpecialLinearGroup (Fin 3) R) (x : Octonion R) :
    ((specialLinear M : Octonion R ≃ₗ[R] Octonion R) x).a = x.a := (rfl)

@[simp]
theorem specialLinear_apply_b (M : SpecialLinearGroup (Fin 3) R) (x : Octonion R) :
    ((specialLinear M : Octonion R ≃ₗ[R] Octonion R) x).b = x.b := (rfl)

@[simp]
theorem specialLinear_apply_v (M : SpecialLinearGroup (Fin 3) R) (x : Octonion R) :
    ((specialLinear M : Octonion R ≃ₗ[R] Octonion R) x).v =
      (M : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v := (rfl)

/-- The action of `M ∈ SL₃(R)` on a Zorn vector matrix. Not a `simp` lemma: the projection lemmas
`TauCeti.Octonion.automorphismGroup.specialLinear_apply_a` and its siblings are the normal form. -/
theorem specialLinear_apply (M : SpecialLinearGroup (Fin 3) R) (x : Octonion R) :
    (specialLinear M : Octonion R ≃ₗ[R] Octonion R) x = ⟨x.a, x.b,
      (M : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v, (M : Matrix (Fin 3) (Fin 3) R).adjugateᵀ *ᵥ x.w⟩ :=
  (rfl)

/-- The lower vector entry is acted on by the inverse transpose `(M⁻¹)ᵀ = (adj M)ᵀ`, written with
the adjugate because `Matrix.SpecialLinearGroup.coe_inv` is the `simp` normal form of `M⁻¹`. -/
@[simp]
theorem specialLinear_apply_w (M : SpecialLinearGroup (Fin 3) R) (x : Octonion R) :
    ((specialLinear M : Octonion R ≃ₗ[R] Octonion R) x).w =
      (M : Matrix (Fin 3) (Fin 3) R).adjugateᵀ *ᵥ x.w := (rfl)

/-- **The long-root embedding of `SL₃` is injective**: `M` is recovered from its action on the
upper Zorn vectors. -/
theorem specialLinear_injective :
    Function.Injective (specialLinear : SpecialLinearGroup (Fin 3) R →* automorphismGroup R) := by
  intro M N h
  refine Subtype.ext <| ext_of_mulVec_single fun i => ?_
  have := congrArg (fun g : automorphismGroup R =>
    ((g : Octonion R ≃ₗ[R] Octonion R) ⟨0, 0, Pi.single i 1, 0⟩).v) h
  simpa using this

/-- **The long-root `SL₃` fixes the split diagonal subalgebra** `R × R = {⟨a, b, 0, 0⟩}`
pointwise; in particular it fixes the two diagonal idempotents. -/
@[simp]
theorem specialLinear_apply_diagonal (M : SpecialLinearGroup (Fin 3) R) (a b : R) :
    (specialLinear M : Octonion R ≃ₗ[R] Octonion R) ⟨a, b, 0, 0⟩ = ⟨a, b, 0, 0⟩ := by
  ext <;> simp

end automorphismGroup

end Octonion

end TauCeti
