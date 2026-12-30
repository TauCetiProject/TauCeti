/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.Algebra.AutomorphismGroup
public import TauCeti.Algebra.Octonion.Basic
public import TauCeti.RepresentationTheory.Intertwining.Transport
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Automorphisms of the split octonions

An **automorphism** of the split octonions `𝕆 = TauCeti.Octonion R` over a commutative ring `R` is
an `R`-linear equivalence of `𝕆` that fixes `1` and preserves the (nonassociative) product. These
form the subgroup `TauCeti.automorphismGroup R (Octonion R)` of the linear automorphisms of `𝕆`
(`TauCeti/Algebra/Algebra/AutomorphismGroup.lean`); over a field of characteristic zero it is the
group of rational points of the split group of type `G₂` (Springer--Veldkamp, Chapter 2).
The definition makes sense over every commutative ring, nonreduced ones included, as the functor
of points of that group requires, and nothing here assumes `R` is a field or reduced. The
comparison of this group with the Chevalley group of type `G₂` is not made here.

The basic invariance properties follow from the rank-two equation
`x * x = trace x • x - norm x • 1` (`TauCeti.Octonion.mul_self`). Applying an automorphism `g` to
it and comparing with the rank-two equation of `g x` gives
`(trace (g x) - trace x) • g x = (norm (g x) - norm x) • 1`. A linear functional `f` with
`f y • y` a multiple of `1` for every `y` vanishes
(`TauCeti.Octonion.eq_zero_of_forall_smul_self_eq_smul_one`), with no field or characteristic
hypothesis. So automorphisms preserve the trace and then the norm, commute with conjugation, and
map the imaginary octonions onto themselves.

Automorphisms are determined by their values on any set generating `𝕆` as a (nonunital,
nonassociative) algebra (`TauCeti.eq_of_adjoin_eq_top_of_eqOn`). The imaginary octonions are such
a set: the diagonal idempotents `⟨1, 0, 0, 0⟩` and `⟨0, 1, 0, 0⟩` are products of two imaginary
vector matrices. Hence restriction to the imaginary octonions is an injective homomorphism from the
automorphism group to the linear automorphisms of the `7`-dimensional module
`TauCeti.Octonion.imaginary R`.

Finally, `SL₃(R)` acts on Zorn vector matrices by `⟨a, b, v, w⟩ ↦ ⟨a, b, A v, (Aᵀ)⁻¹ w⟩`; by the
Cauchy--Binet identity for the cross product (`Matrix.mulVec_cross_mulVec`) this action preserves
the product, giving an injective homomorphism `SL₃(R) → Aut(𝕆)`, the long-root `SL₃` inside `G₂`.
The corresponding action of `𝔰𝔩₃` by derivations is `TauCeti.Octonion.slDerivation`.

The derivations `TauCeti.Octonion.upperDerivation u` and `TauCeti.Octonion.lowerDerivation t`
exchanging the vector entries are nilpotent of order three, with square divisible by `2`, so their
exponentials `1 + D + D ∘ D / 2` are automorphisms over every commutative ring:
`TauCeti.Octonion.upperAut u` and `TauCeti.Octonion.lowerAut t`. They move the idempotent
`⟨1, 0, 0, 0⟩` to `⟨1, 0, u, 0⟩` and `⟨1, 0, 0, t⟩`, which is what moves the diagonal idempotents
off the split quadratic subalgebra.

## Main definitions

* `TauCeti.Octonion.octonionRep`: the representation of an automorphism-valued parameter on the
  split octonions.
* `TauCeti.Octonion.octonionRepConjEquiv`: an octonion automorphism as an equivalence between
  the actions of a parameter and its conjugate. Its forward and inverse maps compute by
  `octonionRepConjEquiv_apply` and `octonionRepConjEquiv_symm_apply`.
* `TauCeti.Octonion.restrictImaginary`: restriction of automorphisms to the imaginary octonions.
* `TauCeti.Octonion.specialLinearAut`: the long-root homomorphism `SL₃(R) → Aut(𝕆)`.
* `TauCeti.Octonion.upperAut` and `TauCeti.Octonion.lowerAut`: the upper and lower vector
  automorphisms, exponentials of the upper and lower vector derivations.

## Main results

* `upperAut_injective` and `lowerAut_injective`: each family determines its parameter.
* `upperAut_add` and `lowerAut_add`: parameters with zero cross product add under composition.
* `specialLinearAut_mul_upperAut` and `specialLinearAut_mul_lowerAut`: conjugation acts by
  the standard and dual representations.

* `TauCeti.Octonion.octonionRep_conj`: the action of the conjugate parameter is the transport
  of `octonionRep` along the octonion automorphism.
* `TauCeti.Octonion.trace_map_of_mem_automorphismGroup` and
  `TauCeti.Octonion.norm_map_of_mem_automorphismGroup`: automorphisms preserve the trace and the
  norm, hence also its polar form (`TauCeti.Octonion.polar_map_of_mem_automorphismGroup`).
* `TauCeti.Octonion.map_conj_of_mem_automorphismGroup`: automorphisms commute with conjugation.
* `TauCeti.Octonion.map_imaginary_of_mem_automorphismGroup`: automorphisms map the imaginary
  octonions onto themselves.
* `TauCeti.Octonion.adjoin_imaginary_eq_top`: the imaginary octonions generate `𝕆`.
* `TauCeti.Octonion.restrictImaginary_injective` and `TauCeti.Octonion.specialLinearAut_injective`.

## References

* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Chapter 2, for the automorphism group of an octonion algebra.
* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372, §§2.1–2.5, for `G₂` as the automorphism group of the split octonions and its
  long-root subgroup `SL₃`.
-/

public section

namespace TauCeti

namespace Octonion

open Matrix

variable {R : Type*} [CommRing R]

section Representation

variable {Γ : Type*} [Monoid Γ]

/-- A monoid homomorphism `ρ` into the split octonion automorphism group defines a
representation on the split octonion module. -/
def octonionRep (ρ : Γ →* automorphismGroup R (Octonion R)) : Representation R Γ (Octonion R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((automorphismGroup R (Octonion R)).subtype.comp ρ)

/-- The action of `octonionRep ρ` at `γ` evaluates the automorphism `ρ γ`. -/
@[simp] theorem octonionRep_apply (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ)
    (x : Octonion R) : octonionRep ρ γ x = (ρ γ).val x := by
  rw [octonionRep]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, LinearEquiv.coe_toLinearMap]

/-- Conjugating an octonion automorphism-valued parameter by `g` gives the same action as
transporting its representation along the underlying linear equivalence of `g`. -/
theorem octonionRep_conj (ρ : Γ →* automorphismGroup R (Octonion R))
    (g : automorphismGroup R (Octonion R)) :
    octonionRep ((MulAut.conj g).toMonoidHom.comp ρ) = (octonionRep ρ).transport g.val := by
  rw [octonionRep, octonionRep, Representation.transport_toLinearMapMonoidHom_comp]
  apply MonoidHom.ext
  intro γ
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]

/-- An octonion automorphism `g` intertwines the action of `ρ` with the action of the
parameter conjugated by `g`. -/
def octonionRepConjEquiv (ρ : Γ →* automorphismGroup R (Octonion R))
    (g : automorphismGroup R (Octonion R)) :
    (octonionRep ρ).Equiv (octonionRep ((MulAut.conj g : _ →* _).comp ρ)) :=
  Representation.Equiv.mk g.val (by
    rw [← MulEquiv.toMonoidHom_eq_coe, octonionRep_conj]
    intro γ
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Representation.transport_apply,
      LinearEquiv.symm_apply_apply])

/-- The linear equivalence underlying `octonionRepConjEquiv ρ g` is `g.val`. -/
@[simp] theorem toLinearEquiv_octonionRepConjEquiv (ρ : Γ →* automorphismGroup R (Octonion R))
    (g : automorphismGroup R (Octonion R)) :
    (octonionRepConjEquiv ρ g).toLinearEquiv = g.val := by
  rw [octonionRepConjEquiv, Representation.Equiv.toLinearEquiv_mk']

/-- The forward map of `octonionRepConjEquiv ρ g` acts by the automorphism `g`. -/
@[simp] theorem octonionRepConjEquiv_apply (ρ : Γ →* automorphismGroup R (Octonion R))
    (g : automorphismGroup R (Octonion R)) (x : Octonion R) :
    octonionRepConjEquiv ρ g x = g.val x := by
  rw [octonionRepConjEquiv, Representation.Equiv.mk_apply]

/-- The inverse of `octonionRepConjEquiv ρ g` acts by the inverse of `g`. -/
@[simp] theorem octonionRepConjEquiv_symm_apply (ρ : Γ →* automorphismGroup R (Octonion R))
    (g : automorphismGroup R (Octonion R)) (x : Octonion R) :
    (octonionRepConjEquiv ρ g).symm x = g.val.symm x := by
  rw [← Representation.Equiv.coe_symm, toLinearEquiv_octonionRepConjEquiv]

end Representation

variable {g : Octonion R ≃ₗ[R] Octonion R}

/-! ### Trace, norm and conjugation -/

/-- The rank-two equation transported by an automorphism: for `y = g x`,
`(trace y - trace x) • y = (norm y - norm x) • 1`. -/
private theorem trace_smul_map_eq_of_mem_automorphismGroup
    (hg : g ∈ automorphismGroup R (Octonion R)) (x : Octonion R) :
    (trace (g x) - trace x) • g x = (norm (g x) - norm x) • 1 := by
  have hx := congrArg g (mul_self x)
  rw [map_mul_of_mem_automorphismGroup hg, mul_self, map_sub, _root_.map_smul, _root_.map_smul,
    map_one_of_mem_automorphismGroup hg] at hx
  rw [sub_smul, sub_smul]
  linear_combination (norm := module) hx

/-- **Automorphisms of `𝕆` preserve the trace.** Not a `simp` lemma, because
`TauCeti.Octonion.trace_apply` already takes its left-hand side apart. -/
theorem trace_map_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R (Octonion R))
    (x : Octonion R) :
    trace (g x) = trace x := by
  have key := LinearMap.congr_fun (eq_zero_of_forall_smul_self_eq_smul_one
    (f := trace - trace ∘ₗ g.symm.toLinearMap) (c := fun y => norm y - norm (g.symm y)) fun y => by
      simpa using trace_smul_map_eq_of_mem_automorphismGroup hg (g.symm y)) (g x)
  simpa [sub_eq_zero] using key

/-- **Automorphisms of `𝕆` preserve the norm.** -/
@[simp]
theorem norm_map_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R (Octonion R))
    (x : Octonion R) :
    norm (g x) = norm x := by
  have h := congrArg Octonion.a (trace_smul_map_eq_of_mem_automorphismGroup hg x)
  simp [trace_map_of_mem_automorphismGroup hg] at h
  linear_combination -h

/-- **Automorphisms of `𝕆` preserve the polar form of the norm**, since they preserve the norm and
are additive. -/
theorem polar_map_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R (Octonion R))
    (x y : Octonion R) :
    QuadraticMap.polar (normQuadraticForm R) (g x) (g y) =
      QuadraticMap.polar (normQuadraticForm R) x y := by
  simp only [QuadraticMap.polar, normQuadraticForm_apply, ← map_add,
    norm_map_of_mem_automorphismGroup hg]

/-- **Automorphisms of `𝕆` commute with conjugation**, since `conj x = trace x • 1 - x`. -/
@[simp]
theorem map_conj_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R (Octonion R))
    (x : Octonion R) :
    g (conj x) = conj (g x) := by
  rw [conj_eq_trace_smul_one_sub, conj_eq_trace_smul_one_sub, map_sub, _root_.map_smul,
    map_one_of_mem_automorphismGroup hg, trace_map_of_mem_automorphismGroup hg]

/-- An automorphism of `𝕆` maps an octonion into the imaginary octonions exactly when the octonion
is imaginary. Not a `simp` lemma, because `TauCeti.Octonion.mem_imaginary` already takes its
left-hand side apart. -/
theorem map_mem_imaginary_iff_of_mem_automorphismGroup
    (hg : g ∈ automorphismGroup R (Octonion R)) {x : Octonion R} :
    g x ∈ imaginary R ↔ x ∈ imaginary R := by
  rw [mem_imaginary, mem_imaginary, trace_map_of_mem_automorphismGroup hg]

/-- **Automorphisms of `𝕆` map the imaginary octonions onto themselves.** -/
theorem map_imaginary_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R (Octonion R)) :
    (imaginary R).map (g : Octonion R →ₗ[R] Octonion R) = imaginary R := by
  ext y
  rw [Submodule.mem_map_equiv, ← map_mem_imaginary_iff_of_mem_automorphismGroup hg,
    LinearEquiv.apply_symm_apply]

/-! ### Generating sets and the imaginary octonions -/

/-- **The imaginary octonions generate `𝕆`** as a nonunital algebra, over every commutative ring.
-/
theorem adjoin_imaginary_eq_top :
    NonUnitalAlgebra.adjoin R (imaginary R : Set (Octonion R)) = ⊤ := by
  -- The diagonal idempotents `⟨1, 0, 0, 0⟩` and `⟨0, 1, 0, 0⟩` are the two products of the
  -- imaginary vector matrices `u` and `v` with upper, respectively lower, entry the first basis
  -- vector, and every octonion is a combination of them and an imaginary vector matrix.
  set S := NonUnitalAlgebra.adjoin R (imaginary R : Set (Octonion R))
  have hmem {x : Octonion R} (hx : x ∈ imaginary R) : x ∈ S := NonUnitalAlgebra.subset_adjoin R hx
  set u : Octonion R := ⟨0, 0, Pi.single 0 1, 0⟩
  set v : Octonion R := ⟨0, 0, 0, Pi.single 0 1⟩
  have hu : u ∈ S := hmem (by simp [u])
  have hv : v ∈ S := hmem (by simp [v])
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = x.a • (u * v) + x.b • (v * u) + ⟨0, 0, x.v, x.w⟩ := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [u, v]
  rw [hx]
  refine add_mem (add_mem (SMulMemClass.smul_mem _ (mul_mem hu hv))
    (SMulMemClass.smul_mem _ (mul_mem hv hu))) (hmem ?_)
  simp

/-- **Restriction to the imaginary octonions**: an automorphism of `𝕆` maps the `7`-dimensional
module `TauCeti.Octonion.imaginary R` onto itself, and restricting gives a homomorphism of groups,
injective by `TauCeti.Octonion.restrictImaginary_injective`. -/
def restrictImaginary :
    automorphismGroup R (Octonion R) →* (imaginary R ≃ₗ[R] imaginary R) where
  toFun g := LinearEquiv.ofSubmodules _ _ _ (map_imaginary_of_mem_automorphismGroup g.property)
  map_one' := LinearEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => Subtype.ext rfl

@[simp]
theorem coe_restrictImaginary_apply (g : automorphismGroup R (Octonion R))
    (x : imaginary R) :
    (restrictImaginary g x : Octonion R) = (g : Octonion R ≃ₗ[R] Octonion R) x :=
  (rfl)

/-- **`Aut(𝕆)` acts faithfully on the imaginary octonions**, over every commutative ring. -/
theorem restrictImaginary_injective :
    Function.Injective (restrictImaginary (R := R)) := by
  intro g h hgh
  refine Subtype.ext (eq_of_adjoin_eq_top_of_eqOn g.property h.property adjoin_imaginary_eq_top
    fun x hx => ?_)
  simpa using congrArg Subtype.val (LinearEquiv.congr_fun hgh ⟨x, hx⟩)

/-! ### The long-root `SL₃` -/

/-- The linear equivalence of `𝕆` given by an element `A` of `SL₃(R)`, acting by `A` on the upper
vector entry and by `(Aᵀ)⁻¹ = (adj A)ᵀ` on the lower one. -/
private def specialLinearEquiv (A : SpecialLinearGroup (Fin 3) R) :
    Octonion R ≃ₗ[R] Octonion R where
  toFun x := ⟨x.a, x.b, (A : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v,
    (A : Matrix (Fin 3) (Fin 3) R).adjugateᵀ *ᵥ x.w⟩
  invFun x := ⟨x.a, x.b, (A : Matrix (Fin 3) (Fin 3) R).adjugate *ᵥ x.v,
    (A : Matrix (Fin 3) (Fin 3) R)ᵀ *ᵥ x.w⟩
  map_add' x y := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [mulVec_add]
  map_smul' r x := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [mulVec_smul]
  left_inv x := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;>
      simp [mulVec_mulVec, ← transpose_mul, adjugate_mul]
  right_inv x := by
    refine Octonion.ext ?_ ?_ ?_ ?_ <;>
      simp [mulVec_mulVec, ← transpose_mul, mul_adjugate]

private theorem dot_mulVec_adjugate_transpose (A : SpecialLinearGroup (Fin 3) R)
    (u w : Fin 3 → R) : A.val *ᵥ u ⬝ᵥ A.val.adjugateᵀ *ᵥ w = u ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, adjugate_mul, A.det_coe, one_smul,
    one_mulVec]

private theorem adjugate_transpose_twice (A : SpecialLinearGroup (Fin 3) R) :
    A.val.adjugateᵀ.adjugateᵀ = A.val := by
  rw [adjugate_transpose, transpose_transpose, adjugate_adjugate _ (by simp), A.det_coe,
    one_pow, one_smul]

private theorem specialLinearEquiv_mem_automorphismGroup (A : SpecialLinearGroup (Fin 3) R) :
    specialLinearEquiv A ∈ automorphismGroup R (Octonion R) := by
  set M : Matrix (Fin 3) (Fin 3) R := (A : Matrix (Fin 3) (Fin 3) R)
  -- The Cauchy--Binet identity on the lower entries, using `adj (adj M) = det M • M = M`.
  have hcross (u w : Fin 3 → R) :
      (M.adjugateᵀ *ᵥ u) ⨯₃ (M.adjugateᵀ *ᵥ w) = M *ᵥ (u ⨯₃ w) := by
    rw [mulVec_cross_mulVec, adjugate_transpose_twice A]
  refine mem_automorphismGroup_iff_map_mul.2 fun x y => ?_
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [specialLinearEquiv, dot_mulVec_adjugate_transpose A]
  · simp only [specialLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_b]
    rw [dotProduct_comm (_ *ᵥ x.w), dot_mulVec_adjugate_transpose A, dotProduct_comm]
  · simp [specialLinearEquiv, M, hcross, mulVec_sub, mulVec_add, mulVec_smul]
  · simp [specialLinearEquiv, mulVec_cross_mulVec, mulVec_add, mulVec_smul]

/-- **The long-root `SL₃` in `Aut(𝕆)`**: an element `A` of `SL₃(R)` acts on the split octonions by
`⟨a, b, v, w⟩ ↦ ⟨a, b, A v, (Aᵀ)⁻¹ w⟩`. This homomorphism is injective
(`TauCeti.Octonion.specialLinearAut_injective`). The corresponding action of `𝔰𝔩₃` by derivations,
by `M` and `-Mᵀ` on the two vector entries, is `TauCeti.Octonion.slDerivation`. -/
def specialLinearAut : SpecialLinearGroup (Fin 3) R →* automorphismGroup R (Octonion R) where
  toFun A := ⟨specialLinearEquiv A, specialLinearEquiv_mem_automorphismGroup A⟩
  map_one' := by
    ext x <;> simp [specialLinearEquiv]
  map_mul' A B := by
    ext x <;> simp [specialLinearEquiv, mulVec_mulVec, ← transpose_mul, adjugate_mul_distrib]

section specialLinearAut

variable (A : SpecialLinearGroup (Fin 3) R) (x : Octonion R)

@[simp]
theorem specialLinearAut_apply_a :
    ((specialLinearAut A : Octonion R ≃ₗ[R] Octonion R) x).a = x.a :=
  (rfl)

@[simp]
theorem specialLinearAut_apply_b :
    ((specialLinearAut A : Octonion R ≃ₗ[R] Octonion R) x).b = x.b :=
  (rfl)

@[simp]
theorem specialLinearAut_apply_v :
    ((specialLinearAut A : Octonion R ≃ₗ[R] Octonion R) x).v =
      (A : Matrix (Fin 3) (Fin 3) R) *ᵥ x.v :=
  (rfl)

@[simp]
theorem specialLinearAut_apply_w :
    ((specialLinearAut A : Octonion R ≃ₗ[R] Octonion R) x).w =
      (A : Matrix (Fin 3) (Fin 3) R).adjugateᵀ *ᵥ x.w :=
  (rfl)

end specialLinearAut

/-- **The long-root `SL₃` embeds in `Aut(𝕆)`**: `A` is recovered from its action on the upper vector
entries. -/
theorem specialLinearAut_injective :
    Function.Injective (specialLinearAut (R := R)) := by
  intro A B hAB
  refine Subtype.ext (ext_of_mulVec_single fun i => ?_)
  have := congrArg Octonion.v
    (LinearEquiv.congr_fun (congrArg Subtype.val hAB) ⟨0, 0, Pi.single i 1, 0⟩)
  simpa using this

/-! ### The upper and lower vector automorphisms

The automorphisms `TauCeti.Octonion.upperAut u` and `TauCeti.Octonion.lowerAut t` are the
exponentials of the derivations `TauCeti.Octonion.upperDerivation u` and
`TauCeti.Octonion.lowerDerivation t`. Such a derivation `D` has `D ∘ D` divisible by `2` and
`D ∘ D ∘ D = 0`, so `1 + D + D ∘ D / 2` is defined over every commutative ring, and it is written
out in coordinates below. -/

section VectorAut

/- The vector simp set of `TauCeti.Algebra.Octonion.Derivation`: dot and cross products are pushed
through the linear combinations that make up an entry, and the iterated products are reduced by
Mathlib's identities. The triple products that remain are rotated by
`TauCeti.dotProduct_cross_eq_neg`. -/
attribute [local simp] LinearMap.map_add₂ LinearMap.map_sub₂ LinearMap.map_smul₂
  dotProduct_comm cross_dot_cross cross_cross_eq_smul_sub_smul cross_cross_eq_smul_sub_smul'

/-- The linear equivalence underlying `TauCeti.Octonion.upperAut u`. Its inverse is the same
formula for `-u`. -/
private def upperEquiv (u : Fin 3 → R) : Octonion R ≃ₗ[R] Octonion R where
  toFun x := ⟨x.a - u ⬝ᵥ x.w, x.b + u ⬝ᵥ x.w, x.v + (x.a - x.b) • u - (u ⬝ᵥ x.w) • u,
    x.w + u ⨯₃ x.v⟩
  invFun x := ⟨x.a + u ⬝ᵥ x.w, x.b - u ⬝ᵥ x.w, x.v - (x.a - x.b) • u - (u ⬝ᵥ x.w) • u,
    x.w - u ⨯₃ x.v⟩
  map_add' x y := by
    ext <;> simp <;> ring
  map_smul' c x := by
    ext <;> simp <;> ring
  left_inv x := by
    ext <;> simp
    ring
  right_inv x := by
    ext <;> simp
    ring

private theorem upperEquiv_mem_automorphismGroup (u : Fin 3 → R) :
    upperEquiv u ∈ automorphismGroup R (Octonion R) := by
  refine mem_automorphismGroup_iff_map_mul.2 fun x y => ?_
  have hdot := dotProduct_cross_eq_neg x.v u y.v
  have hdot' := triple_product_permutation y.v u x.v
  -- The rotations enter through `linear_combination`: as `simp` lemmas they would fight
  -- `dotProduct_comm` and `Matrix.cross_anticomm`.
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [upperEquiv]
    linear_combination -hdot
  · simp [upperEquiv]
    linear_combination -hdot'
  · simp [upperEquiv]
    linear_combination (norm := module) -(hdot • u)
  · simp [upperEquiv]
    linear_combination (norm := module) (y.b - y.a + u ⬝ᵥ y.w) • cross_anticomm' u x.v

/-- **The upper vector automorphism** attached to `u : Fin 3 → R`:
`⟨a, b, v, w⟩ ↦ ⟨a - u ⬝ᵥ w, b + u ⬝ᵥ w, v + (a - b) • u - (u ⬝ᵥ w) • u, w + u ⨯₃ v⟩`, the
exponential of the derivation `TauCeti.Octonion.upperDerivation u`. It sends the idempotent
`⟨1, 0, 0, 0⟩` to `⟨1, 0, u, 0⟩` (`TauCeti.Octonion.upperAut_apply_diagIdempotent`). -/
def upperAut (u : Fin 3 → R) : automorphismGroup R (Octonion R) :=
  ⟨upperEquiv u, upperEquiv_mem_automorphismGroup u⟩

section upperAut

variable (u : Fin 3 → R) (x : Octonion R)

@[simp]
theorem upperAut_apply_a : ((upperAut u : Octonion R ≃ₗ[R] Octonion R) x).a = x.a - u ⬝ᵥ x.w :=
  (rfl)

@[simp]
theorem upperAut_apply_b : ((upperAut u : Octonion R ≃ₗ[R] Octonion R) x).b = x.b + u ⬝ᵥ x.w :=
  (rfl)

@[simp]
theorem upperAut_apply_v : ((upperAut u : Octonion R ≃ₗ[R] Octonion R) x).v =
    x.v + (x.a - x.b) • u - (u ⬝ᵥ x.w) • u :=
  (rfl)

@[simp]
theorem upperAut_apply_w :
    ((upperAut u : Octonion R ≃ₗ[R] Octonion R) x).w = x.w + u ⨯₃ x.v :=
  (rfl)

/-- The upper vector automorphism attached to `u` moves the idempotent `⟨1, 0, 0, 0⟩` along `u`.
-/
theorem upperAut_apply_diagIdempotent :
    (upperAut u : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ = ⟨1, 0, u, 0⟩ := by
  ext <;> simp

@[simp]
theorem upperAut_zero : upperAut (0 : Fin 3 → R) = 1 := by
  ext <;> simp

/-- The inverse of the upper vector automorphism attached to `u` is the one attached to `-u`. -/
@[simp]
theorem inv_upperAut : (upperAut u)⁻¹ = upperAut (-u) := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [upperAut, upperEquiv, sub_eq_add_neg]

end upperAut

/-- The linear equivalence underlying `TauCeti.Octonion.lowerAut t`. Its inverse is the same
formula for `-t`. -/
private def lowerEquiv (t : Fin 3 → R) : Octonion R ≃ₗ[R] Octonion R where
  toFun x := ⟨x.a - t ⬝ᵥ x.v, x.b + t ⬝ᵥ x.v, x.v + t ⨯₃ x.w,
    x.w + (x.a - x.b) • t - (t ⬝ᵥ x.v) • t⟩
  invFun x := ⟨x.a + t ⬝ᵥ x.v, x.b - t ⬝ᵥ x.v, x.v - t ⨯₃ x.w,
    x.w - (x.a - x.b) • t - (t ⬝ᵥ x.v) • t⟩
  map_add' x y := by
    ext <;> simp <;> ring
  map_smul' c x := by
    ext <;> simp <;> ring
  left_inv x := by
    ext <;> simp
    ring
  right_inv x := by
    ext <;> simp
    ring

private theorem lowerEquiv_mem_automorphismGroup (t : Fin 3 → R) :
    lowerEquiv t ∈ automorphismGroup R (Octonion R) := by
  refine mem_automorphismGroup_iff_map_mul.2 fun x y => ?_
  have hdot := dotProduct_cross_eq_neg x.w t y.w
  have hdot' := triple_product_permutation y.w t x.w
  -- As for `upperEquiv`, the rotations enter through `linear_combination`.
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [lowerEquiv]
    linear_combination -hdot'
  · simp [lowerEquiv]
    linear_combination -hdot
  · simp [lowerEquiv]
    linear_combination (norm := module) (y.a - y.b - t ⬝ᵥ y.v) • cross_anticomm' t x.w
  · simp [lowerEquiv]
    linear_combination (norm := module) hdot • t

/-- **The lower vector automorphism** attached to `t : Fin 3 → R`:
`⟨a, b, v, w⟩ ↦ ⟨a - t ⬝ᵥ v, b + t ⬝ᵥ v, v + t ⨯₃ w, w + (a - b) • t - (t ⬝ᵥ v) • t⟩`, the
exponential of the derivation `TauCeti.Octonion.lowerDerivation t`. It sends the idempotent
`⟨1, 0, 0, 0⟩` to `⟨1, 0, 0, t⟩` (`TauCeti.Octonion.lowerAut_apply_diagIdempotent`). -/
def lowerAut (t : Fin 3 → R) : automorphismGroup R (Octonion R) :=
  ⟨lowerEquiv t, lowerEquiv_mem_automorphismGroup t⟩

section lowerAut

variable (t : Fin 3 → R) (x : Octonion R)

@[simp]
theorem lowerAut_apply_a : ((lowerAut t : Octonion R ≃ₗ[R] Octonion R) x).a = x.a - t ⬝ᵥ x.v :=
  (rfl)

@[simp]
theorem lowerAut_apply_b : ((lowerAut t : Octonion R ≃ₗ[R] Octonion R) x).b = x.b + t ⬝ᵥ x.v :=
  (rfl)

@[simp]
theorem lowerAut_apply_v :
    ((lowerAut t : Octonion R ≃ₗ[R] Octonion R) x).v = x.v + t ⨯₃ x.w :=
  (rfl)

@[simp]
theorem lowerAut_apply_w : ((lowerAut t : Octonion R ≃ₗ[R] Octonion R) x).w =
    x.w + (x.a - x.b) • t - (t ⬝ᵥ x.v) • t :=
  (rfl)

/-- The lower vector automorphism attached to `t` moves the idempotent `⟨1, 0, 0, 0⟩` along `t`.
-/
theorem lowerAut_apply_diagIdempotent :
    (lowerAut t : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, t⟩ := by
  ext <;> simp

@[simp]
theorem lowerAut_zero : lowerAut (0 : Fin 3 → R) = 1 := by
  ext <;> simp

/-- The inverse of the lower vector automorphism attached to `t` is the one attached to `-t`. -/
@[simp]
theorem inv_lowerAut : (lowerAut t)⁻¹ = lowerAut (-t) := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [lowerAut, lowerEquiv, sub_eq_add_neg]

end lowerAut

end VectorAut

/-- The map `u ↦ upperAut u` is injective. -/
theorem upperAut_injective : Function.Injective (upperAut (R := R)) := by
  intro u v h
  simpa only [upperAut_apply_diagIdempotent] using
    congrArg (fun g : automorphismGroup R (Octonion R) =>
      ((g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩).v) h

/-- The map `u ↦ lowerAut u` is injective. -/
theorem lowerAut_injective : Function.Injective (lowerAut (R := R)) := by
  intro u v h
  simpa only [lowerAut_apply_diagIdempotent] using
    congrArg (fun g : automorphismGroup R (Octonion R) =>
      ((g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩).w) h

private theorem cross_zero_identities {u v : Fin 3 → R} (h : u ⨯₃ v = 0) (x y : Fin 3 → R) :
    u ⬝ᵥ v ⨯₃ x = 0 ∧ 0 = (u ⬝ᵥ y) • v - (v ⬝ᵥ y) • u := by
  constructor
  · rw [← triple_product_permutation, h, dotProduct_zero]
  · rw [← cross_cross_eq_smul_sub_smul, h, map_zero, LinearMap.zero_apply]

/-- The upper vector automorphisms compose additively when the cross product vanishes. -/
theorem upperAut_add {u v : Fin 3 → R} (h : u ⨯₃ v = 0) :
    upperAut (u + v) = upperAut u * upperAut v := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  obtain ⟨hd, hs⟩ := cross_zero_identities h x.v x.w
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [hd, h]
  · ring
  · ring
  · linear_combination (norm := module) hs
  · module

/-- The lower vector automorphisms compose additively when the cross product vanishes. -/
theorem lowerAut_add {u v : Fin 3 → R} (h : u ⨯₃ v = 0) :
    lowerAut (u + v) = lowerAut u * lowerAut v := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  obtain ⟨hd, hs⟩ := cross_zero_identities h x.w x.v
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [hd, h]
  · ring
  · ring
  · module
  · linear_combination (norm := module) hs

section Conjugation

variable (A : SpecialLinearGroup (Fin 3) R) (u : Fin 3 → R)

/-- Conjugation by the long-root SL₃ acts on upper parameters by the standard action. -/
theorem specialLinearAut_mul_upperAut :
    specialLinearAut A * upperAut u = upperAut (A.val *ᵥ u) * specialLinearAut A := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  refine Octonion.ext ?_ ?_ ?_ ?_ <;>
    simp [dot_mulVec_adjugate_transpose A, mulVec_add, mulVec_sub, mulVec_smul,
      mulVec_cross_mulVec]

/-- Conjugation by the long-root SL₃ acts on lower parameters by the dual action. -/
theorem specialLinearAut_mul_lowerAut :
    specialLinearAut A * lowerAut u = lowerAut (A.val.adjugateᵀ *ᵥ u) * specialLinearAut A := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  have hd : A.val.adjugateᵀ *ᵥ u ⬝ᵥ A.val *ᵥ x.v = u ⬝ᵥ x.v := by
    rw [dotProduct_comm, dot_mulVec_adjugate_transpose A, dotProduct_comm]
  refine Octonion.ext ?_ ?_ ?_ ?_ <;>
    simp [hd, mulVec_add, mulVec_sub, mulVec_smul, mulVec_cross_mulVec,
      adjugate_transpose_twice A]

end Conjugation

/-! ### Examples -/

/-- Conjugation fixes `1` and the norm but is not an automorphism over any nontrivial ring: it
reverses products, and the imaginary vector matrices `u` and `v` with upper, respectively lower,
entry the first basis vector do not commute, since `u * v = ⟨1, 0, 0, 0⟩` while
`v * u = ⟨0, 1, 0, 0⟩`. -/
example [Nontrivial R] (hg : g ∈ automorphismGroup R (Octonion R)) :
    (g : Octonion R →ₗ[R] Octonion R) ≠ conj := by
  intro hconj
  set u : Octonion R := ⟨0, 0, Pi.single 0 1, 0⟩
  set v : Octonion R := ⟨0, 0, 0, Pi.single 0 1⟩
  have h := map_mul_of_mem_automorphismGroup hg u v
  simp only [← LinearEquiv.coe_toLinearMap, hconj, conj_mul] at h
  have ha := congrArg Octonion.a h
  simp [u, v] at ha

/-- The diagonal element `diag(2, 1/2, 1)` of `SL₃(ℚ)` acts on the split octonions by scaling the
first upper vector entry by `2` and the first lower vector entry by `1/2`. -/
example :
    let A : SpecialLinearGroup (Fin 3) ℚ :=
      ⟨diagonal ![2, 1 / 2, 1], by rw [det_diagonal, Fin.prod_univ_three]; norm_num⟩
    (specialLinearAut A : Octonion ℚ ≃ₗ[ℚ] Octonion ℚ) ⟨0, 0, Pi.single 0 1, Pi.single 0 1⟩ =
      ⟨0, 0, Pi.single 0 2, Pi.single 0 (1 / 2)⟩ := by
  intro A
  refine Octonion.ext rfl rfl ?_ ?_
  · rw [specialLinearAut_apply_v]
    ext i
    fin_cases i <;> simp [A]
  · rw [specialLinearAut_apply_w]
    ext i
    -- the adjugate of a diagonal matrix has the products of the other diagonal entries
    have h : (Finset.univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
    fin_cases i <;> simp [A, h]

end Octonion

end TauCeti
