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

## Main definitions

* `TauCeti.Octonion.octonionRep`: the representation of an automorphism-valued parameter on the
  split octonions.
* `TauCeti.Octonion.octonionRepConjEquiv`: an octonion automorphism as an equivalence between
  the actions of a parameter and its conjugate. Its forward and inverse maps compute by
  `octonionRepConjEquiv_apply` and `octonionRepConjEquiv_symm_apply`.
* `TauCeti.Octonion.restrictImaginary`: restriction of automorphisms to the imaginary octonions.
* `TauCeti.Octonion.specialLinearAut`: the long-root homomorphism `SL₃(R) → Aut(𝕆)`.

## Main results

* `TauCeti.Octonion.octonionRep_conj`: the action of the conjugate parameter is the transport
  of `octonionRep` along the octonion automorphism.
* `TauCeti.Octonion.trace_map_of_mem_automorphismGroup` and
  `TauCeti.Octonion.norm_map_of_mem_automorphismGroup`: automorphisms preserve the trace and the
  norm.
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

private theorem specialLinearEquiv_mem_automorphismGroup (A : SpecialLinearGroup (Fin 3) R) :
    specialLinearEquiv A ∈ automorphismGroup R (Octonion R) := by
  set M : Matrix (Fin 3) (Fin 3) R := (A : Matrix (Fin 3) (Fin 3) R)
  -- The two matrices `M` and `(adj M)ᵀ` are adjoint for the dot product, since `adj M * M = 1`.
  have hdot (u w : Fin 3 → R) : M *ᵥ u ⬝ᵥ M.adjugateᵀ *ᵥ w = u ⬝ᵥ w := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, adjugate_mul, A.det_coe, one_smul,
      one_mulVec]
  -- The Cauchy--Binet identity on the lower entries, using `adj (adj M) = det M • M = M`.
  have hcross (u w : Fin 3 → R) :
      (M.adjugateᵀ *ᵥ u) ⨯₃ (M.adjugateᵀ *ᵥ w) = M *ᵥ (u ⨯₃ w) := by
    rw [mulVec_cross_mulVec, adjugate_transpose, transpose_transpose,
      adjugate_adjugate _ (by simp), A.det_coe, one_pow, one_smul]
  refine mem_automorphismGroup_iff_map_mul.2 fun x y => ?_
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [specialLinearEquiv, M, hdot]
  · simp only [specialLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_b]
    rw [dotProduct_comm (_ *ᵥ x.w), hdot, dotProduct_comm]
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
