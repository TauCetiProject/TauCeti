/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.StandardAut
public import TauCeti.RepresentationTheory.OddSupported
import TauCeti.Algebra.Module.ZMod.Span.Basic
import TauCeti.Data.Set.Card
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Irreducible

/-!
# The short elements of Conway's group `Q_x` and the module `98280_x`

Conway's construction of the Monster realizes the centralizer `G_x0` of an involution, of shape
`2^{1+24}.Co₁`, on a space of dimension `196884 = 300 + 98280 + 98304`. Its normal subgroup is
the extraspecial group `Q_x` of order `2 ^ 25`, the diagonal extension
`TauCeti.BinaryCode.CodeLoop.DiagonalExtension` of the Parker loop, whose quotient by the centre
`{1, x_{-1}}` is the Leech lattice modulo two
(`TauCeti.BinaryGolay.leechModTwoHom`). This file constructs the middle summand `98280_x`.

An element of `Q_x` is *short* when its image in `Λ / 2Λ` is the class of a minimal vector of the
Leech lattice. There are `196560` short elements (`TauCeti.BinaryGolay.ncard_shortElements`),
two above each of the `98280` classes of minimal vectors, and they are permuted by the inner
automorphisms of `Q_x` and by the standard automorphisms of the Parker loop.

The module `98280_x` has one vector `X_r` for each short element `r`, with `X_{x_{-1} r} = -X_r`.
It is realized here as the module `TauCeti.BinaryGolay.shortModule` of the functions `f` on `Q_x`
that vanish outside the short elements and satisfy `f (x_{-1} * r) = -f r`; the vector `X_r` is
the function `TauCeti.oddSingle` with value `1` at `r` and `-1` at `x_{-1} * r`. It is free of
rank `98280` (`TauCeti.BinaryGolay.finrank_shortModule`), not `196560`: the vectors of a pair
`{r, x_{-1} r}` are proportional.

The automorphisms of `Q_x` preserving the short elements form the group
`TauCeti.BinaryGolay.shortAut`. It acts on `98280_x` by `X_r ↦ X_{α r}`
(`TauCeti.BinaryGolay.shortRep`, `TauCeti.BinaryGolay.shortRep_apply_oddSingle`). The inner
automorphisms belong to it, and conjugation by `y` multiplies `X_r` by the sign
`(-1) ^ ⟨v, w⟩`, for the inner product modulo two of the images `v` of `r` and `w` of `y` in
`Λ / 2Λ` (`TauCeti.BinaryGolay.shortRep_conj_apply`): the group `Q_x` acts diagonally. The
standard automorphisms of the Parker loop belong to it as well
(`TauCeti.BinaryGolay.toMulAut_mem_shortAut`).

The elements of `Q_x` commuting with an element `r` act on `98280_x` by signs, and for every
short element `x` other than `r` and `x_{-1} r` one of them negates `X_x`. So, when
multiplication by `2` is injective on the ring of coefficients, the vectors of `98280_x` fixed by
a set of automorphisms that fix a short element `r` and include the conjugations by the elements
commuting with `r` are the vectors `c X_r`, the functions `TauCeti.oddSingle` at `r` with value
`c` (`TauCeti.BinaryGolay.forall_shortRep_apply_eq_iff_exists_oddSingle`). The theorem is stated
for every element `r` of `Q_x`; when `r` is not short, a function `TauCeti.oddSingle` at `r`
belongs to `98280_x` only if it is zero, so zero is the only fixed vector. This is the part in
`98280_x` of Lemma 2.1 of Höhn and Seysen, which describes the vectors fixed by the centralizer
of `x_r` in `G_x0` for a short element `r`.

## Main definitions

* `TauCeti.BinaryGolay.shortElements`: the short elements of `Q_x`.
* `TauCeti.BinaryGolay.shortModule`: the module `98280_x`.
* `TauCeti.BinaryGolay.shortVector`: Conway's vector `X_r` of a short element `r`.
* `TauCeti.BinaryGolay.shortAut`: the automorphisms of `Q_x` preserving the short elements.
* `TauCeti.BinaryGolay.shortRep`: the representation of these automorphisms on `98280_x`.

## Main results

* `TauCeti.BinaryGolay.ncard_shortElements`: there are `196560` short elements.
* `TauCeti.BinaryGolay.mul_self_eq_one_of_mem_shortElements`,
  `TauCeti.BinaryGolay.one_notMem_shortElements`: a short element `x` satisfies `x * x = 1`, and
  the identity is not short, so the short elements have order two.
* `TauCeti.BinaryGolay.mul_comm_of_mem_shortElements_of_mul_mem`: two short elements whose
  product is short commute.
* `TauCeti.BinaryGolay.notMem_center_of_mem_shortElements`: a short element is not central.
* `TauCeti.BinaryGolay.closure_shortElements`,
  `TauCeti.BinaryGolay.centralizer_shortElements`: the short elements generate `Q_x`, so the
  elements commuting with all of them are central.
* `TauCeti.BinaryGolay.finrank_shortModule`: the module `98280_x` is free of rank `98280`.
* `TauCeti.BinaryGolay.conj_mem_shortAut`, `TauCeti.BinaryGolay.toMulAut_mem_shortAut`: the inner
  automorphisms of `Q_x` and the standard automorphisms of the Parker loop preserve the short
  elements.
* `TauCeti.BinaryGolay.shortVector_ofLoop_neg_one_mul`,
  `TauCeti.BinaryGolay.shortRep_apply_shortVector`: Conway's vectors satisfy
  `X_{x_{-1} r} = -X_r`, and an automorphism `α` preserving the short elements carries `X_r` to
  `X_{α r}`.
* `TauCeti.BinaryGolay.shortRep_conj_apply`: the group `Q_x` acts on `98280_x` by the signs
  `(-1) ^ ⟨v, w⟩`.
* `TauCeti.BinaryGolay.shortRep_conj_apply_eq_neg_iff`,
  `TauCeti.BinaryGolay.shortRep_conj_apply_eq_self_iff`: conjugation by an element `y` of `Q_x`
  negates the functions of `98280_x` that vanish at the elements commuting with `y`, and fixes
  those that vanish at the elements not commuting with `y`, when multiplication by `2` is
  injective on the ring of coefficients.
* `TauCeti.BinaryGolay.forall_shortRep_apply_eq_iff_exists_oddSingle`: the vectors of `98280_x`
  fixed by the centralizer of a short element `r` of `Q_x` are the vectors `c X_r`, when
  multiplication by `2` is injective on the ring of coefficients; when `r` is not short, zero is
  the only one.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §§4–6.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic
open scoped Pointwise

variable {R : Type*} [Ring R] {θ : LoopFactorSet code}

/-! ### The short elements -/

variable (θ) in
/-- The **short elements** of Conway's group `Q_x`: the elements whose image in the Leech lattice
modulo two is the class of a minimal vector, a vector of norm `4`. -/
def shortElements : Set (DiagonalExtension θ) :=
  {x | (leechModTwoHom θ x).toAdd ∈ leechLattice.normClassesModTwo 4}

/-- An element of `Q_x` is short exactly when its image in the Leech lattice modulo two is the
class of a minimal vector. -/
theorem mem_shortElements_iff {x : DiagonalExtension θ} :
    x ∈ shortElements θ ↔ (leechModTwoHom θ x).toAdd ∈ leechLattice.normClassesModTwo 4 :=
  Iff.rfl

variable (θ) in
/-- The short elements of `Q_x` are the preimage of the classes of the minimal vectors under the
homomorphism from `Q_x` onto the Leech lattice modulo two. -/
theorem shortElements_eq_preimage :
    shortElements θ =
      leechModTwoHom θ ⁻¹' (Multiplicative.toAdd ⁻¹' leechLattice.normClassesModTwo 4) :=
  (rfl)

/-- The product of the central element `x_{-1}` with `x` is short exactly when `x` is. -/
@[simp]
theorem ofLoop_neg_one_mul_mem_shortElements_iff {x : DiagonalExtension θ} :
    DiagonalExtension.ofLoop (-1) * x ∈ shortElements θ ↔ x ∈ shortElements θ := by
  rw [mem_shortElements_iff, mem_shortElements_iff, (leechModTwoHom_eq_iff θ).mpr (Or.inr rfl)]

/-- A conjugate of `x` in `Q_x` is short exactly when `x` is: the two have the same image in the
Leech lattice modulo two. -/
@[simp]
theorem mul_mul_inv_mem_shortElements_iff {x y : DiagonalExtension θ} :
    y * x * y⁻¹ ∈ shortElements θ ↔ x ∈ shortElements θ := by
  rw [mem_shortElements_iff, mem_shortElements_iff, map_mul (leechModTwoHom θ),
    map_mul (leechModTwoHom θ), map_inv (leechModTwoHom θ), mul_inv_cancel_comm]

/-- The element `y⁻¹ * x * y` of `Q_x` is short exactly when `x` is. -/
@[simp]
theorem inv_mul_mul_mem_shortElements_iff {x y : DiagonalExtension θ} :
    y⁻¹ * x * y ∈ shortElements θ ↔ x ∈ shortElements θ := by
  simpa using mul_mul_inv_mem_shortElements_iff (x := x) (y := y⁻¹)

/-- The image of `x` under a standard automorphism of the loop is short exactly when `x` is: the
standard automorphism acts on the Leech lattice modulo two through `Co₁`, which preserves the
classes of the minimal vectors. -/
@[simp]
theorem smul_mem_shortElements_iff (p : standardAut θ) {x : DiagonalExtension θ} :
    p • x ∈ shortElements θ ↔ x ∈ shortElements θ := by
  rw [mem_shortElements_iff, leechModTwoHom_smul, toAdd_ofAdd,
    Co1.smul_mem_normClassesModTwo_four_iff, mem_shortElements_iff]

/-- **A short element `x` of `Q_x` satisfies `x * x = 1`**: the square of `x` is `x_{-1} ^ q(v)`,
for the quadratic form `q` of the Leech lattice modulo two and the image `v` of `x`, and `q`
vanishes on the classes of the minimal vectors, whose norm `4` is twice an even number. Since the
identity is not short (`TauCeti.BinaryGolay.one_notMem_shortElements`), the short elements have
order two. -/
theorem mul_self_eq_one_of_mem_shortElements {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    x * x = 1 := by
  have h : (leechModTwoHom θ x).toAdd ∈ leechLattice.normClassesModTwo ((4 : ℤ) : ℚ) := by
    simpa using mem_shortElements_iff.mp hx
  have h2 : ((4 / 2 : ℤ) : ZMod 2) = 0 := by decide
  rw [mul_self_eq_ofLoop_ofSign_reduceModTwo,
    IntegralLattice.reduceModTwo_quadraticForm_of_mem_normClassesModTwo isEven_leechLattice h,
    h2, ofSign_zero, DiagonalExtension.ofLoop_one]

/-- A short element of `Q_x` is its own inverse. -/
theorem inv_eq_self_of_mem_shortElements {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (mul_self_eq_one_of_mem_shortElements hx)

/-- The inverse of `x` is short exactly when `x` is. -/
@[simp]
theorem inv_mem_shortElements_iff {x : DiagonalExtension θ} :
    x⁻¹ ∈ shortElements θ ↔ x ∈ shortElements θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [inv_eq_self_of_mem_shortElements h]⟩
  have hx := inv_eq_self_of_mem_shortElements h
  rw [inv_inv] at hx
  rwa [hx]

/-- Two short elements of `Q_x` whose product is short commute: each of the three elements is
its own inverse. -/
theorem mul_comm_of_mem_shortElements_of_mul_mem {x y : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) (hy : y ∈ shortElements θ) (hxy : x * y ∈ shortElements θ) :
    x * y = y * x :=
  calc x * y = (x * y)⁻¹ := (inv_eq_self_of_mem_shortElements hxy).symm
    _ = y * x := by
      rw [mul_inv_rev, inv_eq_self_of_mem_shortElements hx, inv_eq_self_of_mem_shortElements hy]

variable (θ) in
/-- The identity of `Q_x` is not short: its image in the Leech lattice modulo two is zero, and
the class of a minimal vector is not zero. -/
@[simp]
theorem one_notMem_shortElements : (1 : DiagonalExtension θ) ∉ shortElements θ := fun h ↦ by
  rw [mem_shortElements_iff, map_one, toAdd_one] at h
  exact zero_notMem_normClassesModTwo_leechLattice (by norm_num) (by norm_num) h

/-- **A short element of `Q_x` is not central**: the centre of `Q_x` is the kernel of the
homomorphism onto the Leech lattice modulo two, and the class of a minimal vector is not zero. -/
theorem notMem_center_of_mem_shortElements {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    x ∉ Subgroup.center (DiagonalExtension θ) := fun hc ↦ by
  rw [← ker_leechModTwoHom, MonoidHom.mem_ker] at hc
  refine one_notMem_shortElements θ ?_
  rwa [mem_shortElements_iff, map_one, ← hc]

variable (θ) in
/-- **Conway's group `Q_x` has `196560` short elements**, two above each of the `98280` classes
of minimal vectors of the Leech lattice modulo two. -/
theorem ncard_shortElements : (shortElements θ).ncard = 196560 := by
  rw [shortElements_eq_preimage,
    Set.ncard_preimage_eq_two_mul_ncard (σ := (DiagonalExtension.ofLoop (-1) * ·))
      (fun _ _ ↦ leechModTwoHom_eq_iff θ)
      (fun _ ↦ mul_ne_right.mpr DiagonalExtension.ofLoop_neg_one_ne_one)
      fun b _ ↦ leechModTwoHom_surjective θ b,
    Set.ncard_preimage_of_injective_subset_range Multiplicative.toAdd.injective
      fun b _ ↦ Multiplicative.toAdd.surjective b,
    ncard_normClassesModTwo_four_leechLattice]

variable (θ) in
/-- **The short elements generate Conway's group `Q_x`.** -/
theorem closure_shortElements : Subgroup.closure (shortElements θ) = ⊤ := by
  -- The classes of the minimal vectors generate the additive group of `Λ / 2Λ`.
  have hS : AddSubgroup.closure (leechLattice.normClassesModTwo 4) = ⊤ := by
    rw [← Set.span_zmod_eq_addSubgroupClosure (n := 2), span_normClassesModTwo_four_leechLattice,
      Submodule.top_toAddSubgroup]
  -- So the subgroup generated by the short elements maps onto `Λ / 2Λ`.
  have hmap : (Subgroup.closure (shortElements θ)).map (leechModTwoHom θ) = ⊤ := by
    rw [MonoidHom.map_closure, shortElements_eq_preimage,
      Set.image_preimage_eq _ (leechModTwoHom_surjective θ), ← AddSubgroup.toSubgroup_closure, hS]
    exact map_top _
  -- The kernel of this map is the centre of `Q_x`, which consists of non-generators.
  refine (isExtraspecial_diagonalExtension_codeLoop θ).eq_top_of_sup_center_eq_top ?_
  rw [← ker_leechModTwoHom, ← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]

variable (θ) in
/-- **The elements of `Q_x` commuting with every short element are central.** -/
theorem centralizer_shortElements :
    Subgroup.centralizer (shortElements θ) = Subgroup.center (DiagonalExtension θ) := by
  rw [← Subgroup.centralizer_closure, closure_shortElements, Subgroup.coe_top,
    Subgroup.centralizer_univ]

/-! ### The module `98280_x` -/

section Module

variable (R θ) in
/-- **The module `98280_x` of Conway's construction of the Monster**: the functions `f` on
Conway's group `Q_x` that vanish outside the short elements and change sign under multiplication
by the central element, `f (x_{-1} * r) = -f r`. Conway's vector `X_r`, for a short element `r`,
is the function `TauCeti.oddSingle` with value `1` at `r` and `-1` at `x_{-1} * r`. -/
abbrev shortModule : Submodule R (DiagonalExtension θ → R) :=
  oddSupported R R (DiagonalExtension.ofLoop (-1) * ·) (shortElements θ)

/-- A function in the module `98280_x` takes the sign `(-1) ^ a` under multiplication of its
argument by the central element `x_{-1} ^ a`. -/
theorem apply_ofLoop_ofSign_mul_of_mem_shortModule {f : DiagonalExtension θ → R}
    (hf : f ∈ shortModule R θ) (a : ZMod 2) (x : DiagonalExtension θ) :
    f (DiagonalExtension.ofLoop (ofSign a) * x) = (-1 : ℤˣ) ^ a • f x := by
  obtain rfl | rfl := ZMod.eq_zero_or_eq_one a
  · simp
  · simpa [ofSign_one] using apply_map_of_mem_oddSupported hf x

/-- A function in the module `98280_x` takes the same value at `x` and at `x⁻¹`: a short element
is its own inverse, and the inverse of an element that is not short is not short. -/
theorem apply_inv_of_mem_shortModule {f : DiagonalExtension θ → R} (hf : f ∈ shortModule R θ)
    (x : DiagonalExtension θ) : f x⁻¹ = f x := by
  by_cases hx : x ∈ shortElements θ
  · rw [inv_eq_self_of_mem_shortElements hx]
  · rw [apply_eq_zero_of_mem_oddSupported hf hx,
      apply_eq_zero_of_mem_oddSupported hf (inv_mem_shortElements_iff.not.mpr hx)]

/-- A function in the module `98280_x` takes the same value at the two products `x * y` and
`y * x` of short elements: the products are equal when they are short, and neither is short
otherwise. -/
theorem apply_mul_comm_of_mem_shortModule_of_mem_shortElements {f : DiagonalExtension θ → R}
    (hf : f ∈ shortModule R θ) {x y : DiagonalExtension θ} (hx : x ∈ shortElements θ)
    (hy : y ∈ shortElements θ) : f (x * y) = f (y * x) := by
  by_cases hxy : x * y ∈ shortElements θ
  · rw [mul_comm_of_mem_shortElements_of_mul_mem hx hy hxy]
  · have hyx : y * x ∉ shortElements θ := fun h ↦ hxy <| by
      simpa [mul_assoc] using
        (mul_mul_inv_mem_shortElements_iff (x := y * x) (y := x)).mpr h
    rw [apply_eq_zero_of_mem_oddSupported hf hxy, apply_eq_zero_of_mem_oddSupported hf hyx]

variable (R θ) in
/-- The module `98280_x` is isomorphic to the functions on the classes of the minimal vectors of
the Leech lattice modulo two, by restriction to a set of short elements with one element above
each class. -/
theorem nonempty_shortModule_linearEquiv :
    Nonempty (shortModule R θ ≃ₗ[R] (leechLattice.normClassesModTwo 4 → R)) := by
  obtain ⟨e⟩ := nonempty_oddSupported_preimage_linearEquiv R R
    (B := Multiplicative.toAdd ⁻¹' leechLattice.normClassesModTwo 4)
    (fun _ _ ↦ leechModTwoHom_eq_iff θ)
    (fun _ ↦ mul_ne_right.mpr DiagonalExtension.ofLoop_neg_one_ne_one)
    fun b _ ↦ leechModTwoHom_surjective θ b
  rw [← shortElements_eq_preimage] at e
  exact ⟨e.trans (LinearEquiv.funCongrLeft R R
    (Multiplicative.ofAdd.subtypeEquiv fun _ ↦ by simp))⟩

instance instFreeShortModule : Module.Free R (shortModule R θ) :=
  (nonempty_shortModule_linearEquiv R θ).elim fun e ↦ Module.Free.of_equiv e.symm

instance instFiniteShortModule : Module.Finite R (shortModule R θ) :=
  (nonempty_shortModule_linearEquiv R θ).elim fun e ↦ Module.Finite.equiv e.symm

variable (R θ) in
/-- **The module `98280_x` has rank `98280`**, the number of antipodal pairs of minimal vectors
of the Leech lattice, and half the number of short elements of `Q_x`. -/
theorem finrank_shortModule [StrongRankCondition R] :
    Module.finrank R (shortModule R θ) = 98280 := by
  obtain ⟨e⟩ := nonempty_shortModule_linearEquiv R θ
  have : Fintype (leechLattice.normClassesModTwo 4) := Fintype.ofFinite _
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, ncard_normClassesModTwo_four_leechLattice]

end Module

/-! ### The automorphisms preserving the short elements -/

variable (θ) in
/-- The group of the automorphisms of Conway's group `Q_x` that preserve the set of short
elements. It contains the inner automorphisms and the standard automorphisms of the loop. -/
def shortAut : Subgroup (MulAut (DiagonalExtension θ)) :=
  MulAction.stabilizer (MulAut (DiagonalExtension θ)) (shortElements θ)

/-- An automorphism of `Q_x` belongs to `TauCeti.BinaryGolay.shortAut` exactly when it preserves
the short elements. -/
theorem mem_shortAut_iff {α : MulAut (DiagonalExtension θ)} :
    α ∈ shortAut θ ↔ ∀ x, α x ∈ shortElements θ ↔ x ∈ shortElements θ :=
  MulAction.mem_stabilizer_set

variable (θ) in
/-- **The inner automorphisms of `Q_x` preserve the short elements.** -/
theorem conj_mem_shortAut (y : DiagonalExtension θ) : MulAut.conj y ∈ shortAut θ :=
  mem_shortAut_iff.mpr fun _ ↦ mul_mul_inv_mem_shortElements_iff

/-- **The standard automorphisms of the loop preserve the short elements of `Q_x`.** -/
theorem toMulAut_mem_shortAut (p : standardAut θ) :
    MulDistribMulAction.toMulAut (standardAut θ) (DiagonalExtension θ) p ∈ shortAut θ :=
  mem_shortAut_iff.mpr fun _ ↦ smul_mem_shortElements_iff p

/-! ### The representation on `98280_x` -/

section Representation

variable (R θ) in
/-- **The representation on `98280_x` of the automorphisms of `Q_x` preserving the short
elements**, by translation of functions: `(α • f) r = f (α⁻¹ r)`. It carries Conway's vector
`X_r` to `X_{α r}`. -/
def shortRep : Representation R (shortAut θ) (shortModule R θ) :=
  oddSupportedRep R R (fun (α : shortAut θ) x ↦ by simp [Subgroup.smul_def])
    fun (α : shortAut θ) x hx ↦ (mem_shortAut_iff.mp α.property x).mpr hx

/-- The representation on `98280_x`: `(α • f) r = f (α⁻¹ r)`. -/
@[simp]
theorem shortRep_apply (α : shortAut θ) (f : shortModule R θ) (x : DiagonalExtension θ) :
    (shortRep R θ α f : DiagonalExtension θ → R) x =
      (f : DiagonalExtension θ → R) ((α : MulAut (DiagonalExtension θ))⁻¹ x) := by
  simp [shortRep, Subgroup.smul_def]

/-- Conway's vector `X_r` of a short element `r`, scaled by `c`, lies in the module
`98280_x`. -/
theorem oddSingle_mem_shortModule [DecidableEq (DiagonalExtension θ)] {x : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) (c : R) :
    oddSingle (DiagonalExtension.ofLoop (-1) * ·) x c ∈ shortModule R θ :=
  oddSingle_mem_oddSupported DiagonalExtension.ofLoop_neg_one_mul_ofLoop_neg_one_mul hx
    (ofLoop_neg_one_mul_mem_shortElements_iff.mpr hx) c

open Classical in
variable (R θ) in
/-- **Conway's vector `X_r`** of a short element `r` of `Q_x`, in the module `98280_x`: the
function with value `1` at `r`, value `-1` at `x_{-1} * r` and zero elsewhere. -/
def shortVector (r : shortElements θ) : shortModule R θ :=
  ⟨oddSingle (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ) 1,
    oddSingle_mem_shortModule r.property 1⟩

/-- Conway's vector `X_r` is the function `TauCeti.oddSingle` with value `1` at `r` and `-1` at
`x_{-1} * r`. -/
theorem coe_shortVector [DecidableEq (DiagonalExtension θ)] (r : shortElements θ) :
    (shortVector R θ r : DiagonalExtension θ → R) =
      oddSingle (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ) 1 := by
  unfold shortVector
  congr!

/-- Conway's vector `X_r` has the value `1` at `r`. -/
@[simp]
theorem shortVector_apply_self (r : shortElements θ) :
    (shortVector R θ r : DiagonalExtension θ → R) r = 1 := by
  classical
  rw [coe_shortVector]
  exact oddSingle_apply_self (mul_ne_right.mpr DiagonalExtension.ofLoop_neg_one_ne_one) 1

/-- Conway's vectors of the two short elements `r` and `x_{-1} * r` above a class of minimal
vectors are opposite: `X_{x_{-1} r} = -X_r`. -/
@[simp]
theorem shortVector_ofLoop_neg_one_mul (r : shortElements θ) :
    shortVector R θ ⟨DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ),
      ofLoop_neg_one_mul_mem_shortElements_iff.mpr r.property⟩ = -shortVector R θ r := by
  classical
  refine Subtype.ext ?_
  rw [Submodule.coe_neg, coe_shortVector, coe_shortVector]
  exact oddSingle_map DiagonalExtension.ofLoop_neg_one_mul_ofLoop_neg_one_mul _ 1

/-- Conway's vectors of distinct short elements are distinct, over a ring in which `2 ≠ 0`. -/
theorem shortVector_injective [NeZero (2 : R)] : Function.Injective (shortVector R θ) := by
  classical
  intro r s h
  have h1 : (shortVector R θ s : DiagonalExtension θ → R) r = 1 := by
    rw [← h, shortVector_apply_self]
  rw [coe_shortVector, oddSingle_apply] at h1
  by_contra hrs
  rw [Pi.single_eq_of_ne fun h' ↦ hrs (Subtype.ext h'), zero_sub] at h1
  refine two_ne_zero (α := R) ?_
  by_cases h2 : (r : DiagonalExtension θ) =
      DiagonalExtension.ofLoop (-1) * (s : DiagonalExtension θ)
  · rw [h2, Pi.single_eq_same] at h1
    exact one_add_one_eq_two.symm.trans (neg_eq_iff_add_eq_zero.mp h1)
  · rw [Pi.single_eq_of_ne h2, neg_zero] at h1
    exact eq_of_zero_eq_one h1 2 0

/-- Conway's vectors `X_r` and `X_s` are equal exactly when `r = s`, over a ring in which
`2 ≠ 0`. -/
@[simp]
theorem shortVector_inj [NeZero (2 : R)] {r s : shortElements θ} :
    shortVector R θ r = shortVector R θ s ↔ r = s :=
  shortVector_injective.eq_iff

/-- **The automorphisms of `Q_x` preserving the short elements permute Conway's vectors**: the
automorphism `α` carries the vector `X_r` to `X_{α r}`. -/
theorem shortRep_apply_oddSingle [DecidableEq (DiagonalExtension θ)] (α : shortAut θ)
    {x : DiagonalExtension θ} {c : R}
    (h : oddSingle (DiagonalExtension.ofLoop (-1) * ·) x c ∈ shortModule R θ) :
    (shortRep R θ α ⟨_, h⟩ : DiagonalExtension θ → R) =
      oddSingle (DiagonalExtension.ofLoop (-1) * ·) ((α : MulAut (DiagonalExtension θ)) x) c :=
  oddSupportedRep_apply_oddSingle _ _ α h

/-- An automorphism `α` of `Q_x` preserving the short elements carries Conway's vector `X_r` to
`X_{α r}`. -/
@[simp]
theorem shortRep_apply_shortVector (α : shortAut θ) (r : shortElements θ) :
    shortRep R θ α (shortVector R θ r) =
      shortVector R θ ⟨(α : MulAut (DiagonalExtension θ)) r,
        (mem_shortAut_iff.mp α.property r).mpr r.property⟩ := by
  classical
  have h : shortVector R θ r = ⟨_, oddSingle_mem_shortModule r.property 1⟩ :=
    Subtype.ext (coe_shortVector r)
  refine Subtype.ext ?_
  rw [h, shortRep_apply_oddSingle, coe_shortVector]

end Representation

section Conj

/-- **Conway's group `Q_x` acts diagonally on `98280_x`**: conjugation by `y` multiplies the
value at `x` of a function in `98280_x` by the sign `(-1) ^ ⟨v, w⟩`, for the inner product
modulo two of the images `v` of `x` and `w` of `y` in the Leech lattice modulo two. -/
theorem shortRep_conj_apply (y : DiagonalExtension θ) (f : shortModule R θ)
    (x : DiagonalExtension θ) :
    (shortRep R θ ⟨MulAut.conj y, conj_mem_shortAut θ y⟩ f : DiagonalExtension θ → R) x =
      (-1 : ℤˣ) ^ QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
        (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd •
          (f : DiagonalExtension θ → R) x := by
  rw [shortRep_apply, MulAut.conj_inv_apply, DiagonalExtension.inv_mul_mul_eq_ofLoop_ofSign_mul,
    ← polar_reduceModTwo_leechModTwoHom, apply_ofLoop_ofSign_mul_of_mem_shortModule f.property]

/-- Conjugation by an element of `Q_x` acts on `98280_x` as an involution: it multiplies each
value of a function by a sign. -/
@[simp]
theorem shortRep_conj_apply_shortRep_conj_apply (y : DiagonalExtension θ) (f : shortModule R θ) :
    shortRep R θ ⟨MulAut.conj y, conj_mem_shortAut θ y⟩
      (shortRep R θ ⟨MulAut.conj y, conj_mem_shortAut θ y⟩ f) = f := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [shortRep_conj_apply, shortRep_conj_apply, smul_smul, Int.units_mul_self, one_smul]

/-- **The functions of `98280_x` negated by an element of `Q_x`**: when multiplication by `2` is
injective on `R`, conjugation by `y` negates a function of `98280_x` exactly when the function
vanishes at the elements of `Q_x` commuting with `y`. -/
theorem shortRep_conj_apply_eq_neg_iff (h2 : IsLeftRegular (2 : R)) (y : DiagonalExtension θ)
    (f : shortModule R θ) :
    shortRep R θ ⟨MulAut.conj y, conj_mem_shortAut θ y⟩ f = -f ↔
      ∀ x, Commute x y → (f : DiagonalExtension θ → R) x = 0 := by
  simp only [Subtype.ext_iff, funext_iff, shortRep_conj_apply, Submodule.coe_neg, Pi.neg_apply,
    commute_iff_polar_reduceModTwo_leechModTwoHom_eq_zero]
  refine forall_congr' fun x ↦ ?_
  -- The sign of the conjugation at `x` is `1` when `x` commutes with `y`, and `-1` otherwise.
  obtain h | h := ZMod.eq_zero_or_eq_one (QuadraticMap.polar
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
    (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd)
  · simp [h, eq_neg_iff_add_eq_zero, ← two_mul, h2.mul_left_eq_zero_iff]
  · simp [h]

/-- **The functions of `98280_x` fixed by an element of `Q_x`**: when multiplication by `2` is
injective on `R`, conjugation by `y` fixes a function of `98280_x` exactly when the function
vanishes at the elements of `Q_x` that do not commute with `y`. -/
theorem shortRep_conj_apply_eq_self_iff (h2 : IsLeftRegular (2 : R)) (y : DiagonalExtension θ)
    (f : shortModule R θ) :
    shortRep R θ ⟨MulAut.conj y, conj_mem_shortAut θ y⟩ f = f ↔
      ∀ x, ¬Commute x y → (f : DiagonalExtension θ → R) x = 0 := by
  simp only [Subtype.ext_iff, funext_iff, shortRep_conj_apply,
    commute_iff_polar_reduceModTwo_leechModTwoHom_eq_zero]
  refine forall_congr' fun x ↦ ?_
  obtain h | h := ZMod.eq_zero_or_eq_one (QuadraticMap.polar
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
    (leechModTwoHom θ x).toAdd (leechModTwoHom θ y).toAdd)
  · simp [h]
  · simp [h, neg_eq_iff_add_eq_zero, ← two_mul, h2.mul_left_eq_zero_iff]

/-- A standard automorphism `p` of the loop acts on `98280_x` by translation of functions by the
action of `p` on `Q_x`. -/
theorem shortRep_toMulAut_apply (p : standardAut θ) (f : shortModule R θ)
    (x : DiagonalExtension θ) :
    (shortRep R θ ⟨MulDistribMulAction.toMulAut (standardAut θ) (DiagonalExtension θ) p,
      toMulAut_mem_shortAut p⟩ f : DiagonalExtension θ → R) x =
      (f : DiagonalExtension θ → R) (p⁻¹ • x) := by
  rw [shortRep_apply, ← map_inv, MulDistribMulAction.toMulAut_apply,
    MulDistribMulAction.toMulEquiv_apply]

end Conj

/-! ### The vectors fixed by the centralizer of an element -/

section Fixed

variable [DecidableEq (DiagonalExtension θ)]

/-- **The vectors of `98280_x` fixed by the centralizer of an element of `Q_x`.** Let `r` be an
element of `Q_x` and let `T` be a set of automorphisms of `Q_x` preserving the short elements,
all of which fix `r`, and among which are the conjugations by the elements of `Q_x` commuting
with `r`. When multiplication by `2` is injective on `R`, the vectors of `98280_x` fixed by every
automorphism in `T` are exactly Conway's vector `X_r` scaled by the elements `c` of `R`, the
functions `TauCeti.oddSingle` at `r` with value `c`; when `r` is not short, only the zero
function among them lies in `98280_x`. For a short element `r` this is the part in `98280_x` of
the description of the vectors fixed by the centralizer of `x_r` in Conway's group
`2^{1+24}.Co₁` (Höhn–Seysen, Lemma 2.1). -/
theorem forall_shortRep_apply_eq_iff_exists_oddSingle
    {r : DiagonalExtension θ} {T : Set (shortAut θ)}
    (hT : ∀ y, Commute y r → (⟨MulAut.conj y, conj_mem_shortAut θ y⟩ : shortAut θ) ∈ T)
    (hfix : ∀ α ∈ T, (α : MulAut (DiagonalExtension θ)) r = r) (h2 : IsLeftRegular (2 : R))
    (f : shortModule R θ) :
    (∀ α ∈ T, shortRep R θ α f = f) ↔
      ∃ c : R, (f : DiagonalExtension θ → R) =
        oddSingle (DiagonalExtension.ofLoop (-1) * ·) r c := by
  simp only [shortRep]
  refine forall_oddSupportedRep_apply_eq_iff_exists_oddSingle _ _ h2.isSMulRegular
    (fun α hα ↦ by simpa [Subgroup.smul_def] using hfix α hα) (fun x hx hxr hxr' ↦ ?_) f
  -- A short element is not central, so some element commuting with `r` conjugates `x` to
  -- `x_{-1} * x`.
  obtain ⟨y, hy, hyx⟩ :=
    DiagonalExtension.exists_commute_and_mul_mul_inv_eq_ofLoop_neg_one_mul
      (notMem_center_of_mem_shortElements hx) hxr hxr'
  exact ⟨_, hT y hy, by simpa [Subgroup.smul_def] using hyx⟩

end Fixed

end TauCeti.BinaryGolay
